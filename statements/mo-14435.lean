import Mathlib.Logic.Equiv.Defs

/-!
# Categories of Models of a First-Order Theory: `Mod(T)`, `Strong(T)`, and `Elem(T)` (`mo-14435`)

MathOverflow 14435 asks how the three natural categories of models of a first-order
theory $T$ are related:
- $\mathrm{Mod}(T)$: models with **homomorphisms** (preserving functions and forward-preserving relations),
- $\mathrm{Strong}(T)$: models with **strong homomorphisms** (preserving functions and bi-preserving relations),
- $\mathrm{Elem}(T)$: models with **elementary embeddings** (preserving all first-order formulas).

We formalize the complete model-theoretic and categorical relationship in **pure
constructive Lean 4** (only `import Mathlib.Logic.Equiv.Defs`, zero `Classical.choice`):
1. **Wide Subcategory Hierarchy & Shared Isomorphisms (`Elem ⊆ Strong ⊆ Mod`)**:
   Every elementary embedding is an injective strong homomorphism (hence a
   monomorphism in all three categories); every strong homomorphism is a
   homomorphism; and every isomorphism in `Mod` (a homomorphism with a
   homomorphism inverse) is automatically an elementary embedding (so all three
   categories share the exact same isomorphisms).
2. **Exact Morleyization Theorem (`Elem(L) ≅ Strong(L_M)` and `Elem(L) ≅ Mod(L_M)`)**:
   Expanding any first-order signature `L` to its Morleyization `morleySig L`
   (adding a relation symbol for every first-order `L`-formula) turns elementary
   embeddings into strong homomorphisms (`IsElemEmb M N f ↔ IsStrongHom M* N* f`),
   and on models with decidable formula satisfaction into plain homomorphisms
   (`IsElemEmb M N f ↔ IsHom M* N* f`).
3. **Strict Separation `Strong ⊊ Mod` (Bijective Non-Strong Witness)**:
   Explicit finite models over a single unary predicate with a bijective
   homomorphism that is NOT a strong homomorphism.
4. **Strict Separation `Elem ⊊ Strong` via Non-Monomorphisms**:
   While every morphism in `Elem` is injective (monic), an explicit finite
   strong homomorphism `Bool → Unit` is not injective (hence not monic and not
   elementary), showing that monicity of all morphisms fails to transfer from
   `Elem` to `Strong` or `Mod`.
5. **Strict Separation `Elem ⊊ Strong` Even for Injective Strong Homomorphisms**:
   An explicit injective strong homomorphism `Unit → Bool` fails to be elementary,
   separated by the first-order existential sentence `∃ x, P(x)`.
-/

namespace OMA.S_mo_14435

/-! ### 1. First-Order Signatures, Terms, Formulas, and Semantics -/

/-- A first-order signature (function symbols and relation symbols with arities). -/
structure FOSig where
  Func : Nat → Type
  Rel : Nat → Type

/-- A structure (interpretation) of a first-order signature `L` on a carrier `Dom`. -/
structure Struct (L : FOSig) where
  Dom : Type
  func : ∀ {n : Nat}, L.Func n → (Fin n → Dom) → Dom
  rel : ∀ {n : Nat}, L.Rel n → (Fin n → Dom) → Prop

/-- First-order terms in `k` free variables (de Bruijn / `Fin k` indexed). -/
inductive Term (L : FOSig) (k : Nat) : Type
  | var : Fin k → Term L k
  | app : ∀ {n : Nat}, L.Func n → (Fin n → Term L k) → Term L k

/-- First-order formulas in `k` free variables. -/
inductive Formula (L : FOSig) : Nat → Type
  | eq : ∀ {k : Nat}, Term L k → Term L k → Formula L k
  | rel : ∀ {k n : Nat}, L.Rel n → (Fin n → Term L k) → Formula L k
  | falsum : ∀ {k : Nat}, Formula L k
  | imp : ∀ {k : Nat}, Formula L k → Formula L k → Formula L k
  | all : ∀ {k : Nat}, Formula L (k + 1) → Formula L k

/-- Extending a variable assignment `Fin k → α` by a new bound variable at index `0`. -/
def snocEnv {α : Type} {k : Nat} (a : α) (ρ : Fin k → α) : Fin (k + 1) → α :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨j + 1, hj⟩ => ρ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Term evaluation in an `L`-structure `M`. -/
def evalTerm {L : FOSig} (M : Struct L) {k : Nat} (ρ : Fin k → M.Dom) :
    Term L k → M.Dom
  | Term.var i => ρ i
  | Term.app f args => M.func f (fun j => evalTerm M ρ (args j))

/-- Formula satisfaction `M ⊨ φ[ρ]` in an `L`-structure `M`. -/
def Eval {L : FOSig} (M : Struct L) : ∀ {k : Nat}, Formula L k → (Fin k → M.Dom) → Prop
  | _, Formula.eq t₁ t₂, ρ => evalTerm M ρ t₁ = evalTerm M ρ t₂
  | _, Formula.rel r args, ρ => M.rel r (fun j => evalTerm M ρ (args j))
  | _, Formula.falsum, _ => False
  | _, Formula.imp φ ψ, ρ => Eval M φ ρ → Eval M ψ ρ
  | _, Formula.all φ, ρ => ∀ a : M.Dom, Eval M φ (snocEnv a ρ)

/-! ### 2. The Three Morphism Classes: `Hom`, `StrongHom`, and `ElemEmb` -/

/-- Model-theoretic homomorphism (`Mod(T)`): preserves functions and forward-preserves relations. -/
def IsHom {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom) : Prop :=
  (∀ {n : Nat} (f : L.Func n) (v : Fin n → M.Dom),
    φ (M.func f v) = N.func f (fun i => φ (v i))) ∧
  (∀ {n : Nat} (r : L.Rel n) (v : Fin n → M.Dom),
    M.rel r v → N.rel r (fun i => φ (v i)))

/-- Strong homomorphism (`Strong(T)`): preserves functions and bi-preserves relations. -/
def IsStrongHom {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom) : Prop :=
  (∀ {n : Nat} (f : L.Func n) (v : Fin n → M.Dom),
    φ (M.func f v) = N.func f (fun i => φ (v i))) ∧
  (∀ {n : Nat} (r : L.Rel n) (v : Fin n → M.Dom),
    M.rel r v ↔ N.rel r (fun i => φ (v i)))

/-- Elementary embedding (`Elem(T)`): preserves truth of all first-order formulas. -/
def IsElemEmb {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom) : Prop :=
  ∀ {k : Nat} (ψ : Formula L k) (ρ : Fin k → M.Dom),
    Eval M ψ ρ ↔ Eval N ψ (fun i => φ (ρ i))

/-- Isomorphism in `Mod(T)`: a homomorphism with a two-sided homomorphism inverse. -/
def IsModIso {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom) : Prop :=
  IsHom M N φ ∧
  ∃ ψ : N.Dom → M.Dom, IsHom N M ψ ∧ (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y)

/-! ### 3. Morleyization (`morleySig` and `morleyize`) -/

/-- Morleyized signature `L_M`: same function symbols as `L`, with a `k`-ary
relation symbol for every first-order `L`-formula in `k` free variables. -/
def morleySig (L : FOSig) : FOSig where
  Func := L.Func
  Rel := fun k => Formula L k

/-- Canonical Morleyization `M*` of an `L`-structure `M`. -/
def morleyize {L : FOSig} (M : Struct L) : Struct (morleySig L) where
  Dom := M.Dom
  func := fun f v => M.func f v
  rel := fun ψ ρ => Eval M ψ ρ

/-! ### 4. Concrete Finite Witnesses over the Unary-Predicate Signature `unarySig` -/

/-- Signature with no function symbols and a single unary relation symbol `P`. -/
def unarySig : FOSig where
  Func := fun _ => Empty
  Rel := fun
    | 1 => Unit
    | _ => Empty

/-- Structure on `Bool` with `P(x) ↔ x = true`. -/
def structBoolTrue : Struct unarySig where
  Dom := Bool
  func := fun f _ => Empty.elim f
  rel := fun {n} r v =>
    match n, r with
    | 1, () => v ⟨0, by decide⟩ = true

/-- Structure on `Bool` with `P(x) ↔ True`. -/
def structBoolAll : Struct unarySig where
  Dom := Bool
  func := fun f _ => Empty.elim f
  rel := fun {n} r _ =>
    match n, r with
    | 1, () => True

/-- Structure on `Unit` with `P(()) ↔ True`. -/
def structUnitAll : Struct unarySig where
  Dom := Unit
  func := fun f _ => Empty.elim f
  rel := fun {n} r _ =>
    match n, r with
    | 1, () => True

/-- Structure on `Unit` with `P(()) ↔ False`. -/
def structUnitNone : Struct unarySig where
  Dom := Unit
  func := fun f _ => Empty.elim f
  rel := fun {n} r _ =>
    match n, r with
    | 1, () => False

/-! ### Main Theorem (`OMA.S_mo_14435.main`) -/

/-- Complete constructive comparison of `Mod(T)`, `Strong(T)`, and `Elem(T)`
including the wide subcategory hierarchy, shared isomorphisms, Morleyization
equivalence, and three strict separation witnesses (`mo-14435`). -/
theorem main :
    -- (1) Wide subcategory hierarchy & shared isomorphisms:
    --     Elem ⊆ Strong ⊆ Mod, every ElemEmb is injective, and Mod-isomorphisms
    --     are automatically elementary embeddings.
    ((∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
        IsElemEmb M N φ → Function.Injective φ ∧ IsStrongHom M N φ) ∧
     (∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
        IsStrongHom M N φ → IsHom M N φ) ∧
     (∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
        IsModIso M N φ → IsElemEmb M N φ)) ∧
    -- (2) Exact Morleyization theorem:
    --     `IsElemEmb M N φ ↔ IsStrongHom (morleyize M) (morleyize N) φ`, and
    --     for structures with decidable satisfaction,
    --     `IsElemEmb M N φ ↔ IsHom (morleyize M) (morleyize N) φ`.
    ((∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
        IsElemEmb M N φ ↔ IsStrongHom (morleyize M) (morleyize N) φ) ∧
     (∀ {L : FOSig} (M N : Struct L) (φ : M.Dom → N.Dom),
        (∀ {k : Nat} (ψ : Formula L k) (ρ : Fin k → M.Dom), Eval M ψ ρ ∨ ¬ Eval M ψ ρ) →
        (IsElemEmb M N φ ↔ IsHom (morleyize M) (morleyize N) φ))) ∧
    -- (3) Strict separation `Strong ⊊ Mod`: bijective homomorphism that is NOT strong.
    (IsHom structBoolTrue structBoolAll id ∧
     Function.Bijective (id : Bool → Bool) ∧
     ¬ IsStrongHom structBoolTrue structBoolAll id) ∧
    -- (4) Strict separation `Elem ⊊ Strong` via non-monomorphism:
    --     strong homomorphism `Bool → Unit` that is NOT injective and NOT elementary.
    (IsStrongHom structBoolAll structUnitAll (fun _ => ()) ∧
     ¬ Function.Injective (fun _ : Bool => ()) ∧
     ¬ IsElemEmb structBoolAll structUnitAll (fun _ => ())) ∧
    -- (5) Strict separation `Elem ⊊ Strong` even for injective strong homomorphisms:
    --     `() ↦ false` is an injective strong homomorphism `structUnitNone → structBoolTrue`,
    --     yet NOT an elementary embedding (separated by `∃ x, P(x)`).
    (IsStrongHom structUnitNone structBoolTrue (fun _ => false) ∧
     Function.Injective (fun _ : Unit => false) ∧
     ¬ IsElemEmb structUnitNone structBoolTrue (fun _ => false)) := by
  sorry

end OMA.S_mo_14435
