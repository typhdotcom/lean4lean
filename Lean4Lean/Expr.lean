module

public import Lean.Environment
public import Std.Data.HashSet


@[expose] public section

namespace Lean
namespace Expr

def prop : Expr := .sort .zero

def arrow (d b : Expr) : Expr := .forallE `a d b .default

def lam0 (ty e : Expr) : Expr := .lam `_ ty e default

/-- Whether a subterm of `e` satisfies `p`, searching each distinct compound subterm once: the set
holds compound subterms already searched without a match. `p` should not tell apart terms that are
`==`. This is `Expr.find?` for the kernel's purposes, without native code. -/
def anySubterm (p : Expr → Bool) (e : Expr) : Bool := (go p e {}).1
where
  go (p : Expr → Bool) (e : Expr) (S : Std.HashSet Expr) : Bool × Std.HashSet Expr :=
    match e with
    | .app f a => visit p e S fun S => let r := go p f S; if r.1 then r else go p a r.2
    | .lam _ t b _ | .forallE _ t b _ =>
      visit p e S fun S => let r := go p t S; if r.1 then r else go p b r.2
    | .letE _ t v b _ => visit p e S fun S =>
      let r := go p t S; if r.1 then r else let r := go p v r.2; if r.1 then r else go p b r.2
    | .mdata _ b | .proj _ _ b => visit p e S fun S => go p b S
    | _ => (p e, S)
  @[inline] visit (p : Expr → Bool) (e : Expr) (S : Std.HashSet Expr)
      (k : Std.HashSet Expr → Bool × Std.HashSet Expr) : Bool × Std.HashSet Expr :=
    if S.contains e then (false, S) else if p e then (true, S) else
    let r := k S
    if r.1 then r else (false, r.2.insert e)

/-- `e` with every `let` replaced by its body at its value, structurally. -/
def zeta : Expr → Expr
  | .letE _ _ v b _ => (zeta b).instantiate1 (zeta v)
  | .app f a => .app (zeta f) (zeta a)
  | .lam n t b bi => .lam n (zeta t) (zeta b) bi
  | .forallE n t b bi => .forallE n (zeta t) (zeta b) bi
  | .mdata d b => .mdata d (zeta b)
  | .proj s i b => .proj s i (zeta b)
  | e => e

namespace ReplaceImpl

unsafe abbrev ReplaceT := StateT (PtrMap Expr Expr)

@[inline]
unsafe def cacheT [Monad m] (key : Expr) (result : Expr) : ReplaceT m Expr := do
  modify (·.insert key result)
  pure result

@[specialize]
unsafe def replaceUnsafeT [Monad m] (f? : Expr → m (Option Expr)) (e : Expr) : ReplaceT m Expr := do
  let rec @[specialize] visit (e : Expr) := do
    if let some result := (← get).find? e then
      return result
    match ← f? e with
    | some eNew => cacheT e eNew
    | none      => match e with
      | Expr.forallE _ d b _   => cacheT e <| e.updateForallE! (← visit d) (← visit b)
      | Expr.lam _ d b _       => cacheT e <| e.updateLambdaE! (← visit d) (← visit b)
      | Expr.mdata _ b         => cacheT e <| e.updateMData! (← visit b)
      | Expr.letE _ t v b nd   => cacheT e <| e.updateLet! (← visit t) (← visit v) (← visit b) nd
      | Expr.app f a           => cacheT e <| e.updateApp! (← visit f) (← visit a)
      | Expr.proj _ _ b        => cacheT e <| e.updateProj! (← visit b)
      | e                      => pure e
  visit e

@[inline]
unsafe def replaceUnsafe' [Monad m] (f? : Expr → m (Option Expr)) (e : Expr) : m Expr :=
  (replaceUnsafeT f? e).run' mkPtrMap

end ReplaceImpl

/- TODO: use withPtrAddr, withPtrEq to avoid unsafe tricks above.
   We also need an invariant at `State` and proofs for the `uget` operations. -/

@[specialize]
def replaceNoCacheT [Monad m] (f? : Expr → m (Option Expr)) (e : Expr) : m Expr := do
  match ← f? e with
  | some eNew => pure eNew
  | none => match e with
    | .forallE _ d b _ =>
      return e.updateForallE! (← replaceNoCacheT f? d) (← replaceNoCacheT f? b)
    | .lam _ d b _ =>
      return e.updateLambdaE! (← replaceNoCacheT f? d) (← replaceNoCacheT f? b)
    | .mdata _ b =>
      return e.updateMData! (← replaceNoCacheT f? b)
    | .letE _ t v b nd =>
      return e.updateLet!
        (← replaceNoCacheT f? t) (← replaceNoCacheT f? v) (← replaceNoCacheT f? b) nd
    | .app f a =>
      return e.updateApp! (← replaceNoCacheT f? f) (← replaceNoCacheT f? a)
    | .proj _ _ b =>
      return e.updateProj! (← replaceNoCacheT f? b)
    | e => return e

@[implemented_by ReplaceImpl.replaceUnsafe']
def replaceM [Monad m] (f? : Expr → m (Option Expr)) (e : Expr) : m Expr :=
  e.replaceNoCacheT f?

def natZero : Expr := .const ``Nat.zero []
def natSucc : Expr := .const ``Nat.succ []

def isConstructorApp?' (env : Kernel.Environment) (e : Expr) : Option Name := do
  let .const fn _ := e.getAppFn | none
  let .ctorInfo _ ← env.find? fn | none
  return fn

def natLitToConstructor : Nat → Expr
  | 0 => natZero
  | n+1 => .app natSucc (.lit (.natVal n))

def strLitToConstructor (s : String) : Expr :=
  let char := .const ``Char []
  let listNil := .app (.const ``List.nil [.zero]) char
  let listCons := .app (.const ``List.cons [.zero]) char
  let stringMk := .const ``String.ofList []
  let charOfNat := .const ``Char.ofNat []
  .app stringMk <| s.toList.foldr (init := listNil) fun c e => -- TODO: use String.foldr
    .app (.app listCons <| .app charOfNat (.lit (.natVal c.toNat))) e

end Expr

namespace Literal

def toConstructor : Literal → Expr
  | .natVal n => .natLitToConstructor n
  | .strVal s => .strLitToConstructor s

/-- Return the type of a literal value. -/
def typeName : Literal → Name
  | .natVal _ => ``Nat
  | .strVal _ => ``String

end Literal
