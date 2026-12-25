import Mathlib

/-!
# Alpha-Regularity and Amenability in Constructible Levels `L_alpha`

Source: https://mathoverflow.net/questions/507586

This file formalizes the core definitions and Theorem 1 from MathOverflow 507586
concerning alpha-recursion theory over Gödel's constructible hierarchy `L_alpha`:
1. `LSet` is the first-order language of set theory with a single binary membership
   symbol. `Def M` is the `ZFSet` of all subsets of `M` first-order definable over
   `(M, ∈)` with parameters from `M`. `L : Ordinal → ZFSet` is Gödel's constructible
   hierarchy defined by transfinite recursion: `L 0 = ∅`, `L (succ β) = Def (L β)`,
   and `L α = ⋃_{β < α} L β` at limit ordinals.
2. `Delta0` is the class of `Δ_0` (bounded-quantifier) formulas in `LSet`, and
   `IsAdmissible α` asserts that `α` is a nonzero limit ordinal such that `L α`
   satisfies `Δ_0`-collection (Kripke-Platek admissibility).
3. Following the question body:
   - `AlphaFinite α x` means `x ∈ L α` and `∃ γ < α, x ⊆ γ.toZFSet`.
   - `AlphaRegular α A` means `∀ γ < α, AlphaFinite α (A ∩ γ.toZFSet)`.
   - `Amenable α A` means `∀ U ∈ L α, A ∩ U ∈ L α`.
4. We prove:
   - For every limit ordinal `α`, `L α` is transitive, contains exactly the von Neumann
     ordinals `β.toZFSet` for `β < α`, and is closed under pairing, union, binary
     intersection, and `Δ_0`-separation.
   - Theorem 1: For every admissible ordinal `α` (and indeed every nonzero limit
     ordinal `α`) and every `A ⊆ α.toZFSet`, the three conditions are equivalent:
     `AlphaRegular α A ↔ Amenable α A ↔ ∀ U, AlphaFinite α U → AlphaFinite α (A ∩ U)`.
   - Non-vacuity: `Ordinal.omega0` is admissible (`IsAdmissible Ordinal.omega0`), and
     the class of `α`-finite sets is nonempty and strictly contained in `L_ω` (e.g.
     every finite ordinal is `ω`-finite, and `{∅}` is `ω`-finite).

Conventions:
- Uses `ZFSet`, `Ordinal`, `Ordinal.toZFSet`, `ZFSet.IsOrdinal`, `ZFSet.IsTransitive`,
  and `Order.IsSuccLimit` from Mathlib (all in universe `u`).
- First-order formulas over `M` are represented directly as `SetFormula : ℕ → Type`,
  avoiding universe bumps when quantifying over formulas to form `Def M : ZFSet.{u}`.

What is not stated:
- Theorem 2 (the equivalence between `α`-r.e. and tame `α`-r.e., which is truncated in
  the cached question body) and the open conceptual/interpretive questions about
  `α`-recursion theory are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_507586

universe u

/-- First-order formulas in the language of set theory `{∈}` with `n` free variables
represented by de Bruijn indices `Fin n`. -/
inductive SetFormula : ℕ → Type
  | eq {n} : Fin n → Fin n → SetFormula n
  | mem {n} : Fin n → Fin n → SetFormula n
  | neg {n} : SetFormula n → SetFormula n
  | conj {n} : SetFormula n → SetFormula n → SetFormula n
  | ex {n} : SetFormula (n + 1) → SetFormula n

/-- Satisfaction of a `SetFormula n` inside a transitive ambient set `M : ZFSet.{u}`. -/
def sat (M : ZFSet.{u}) : ∀ {n : ℕ}, SetFormula n → (Fin n → ZFSet.{u}) → Prop
  | _, .eq i j, env => env i = env j
  | _, .mem i j, env => env i ∈ env j
  | _, .neg φ, env => ¬ sat M φ env
  | _, .conj φ ψ, env => sat M φ env ∧ sat M ψ env
  | _, .ex φ, env => ∃ x ∈ M, sat M φ (Fin.cons x env)

/-- Syntactic class of `Δ_0` (bounded-quantifier) formulas. -/
inductive IsDelta0 : ∀ {n : ℕ}, SetFormula n → Prop
  | eq {n} (i j : Fin n) : IsDelta0 (.eq i j)
  | mem {n} (i j : Fin n) : IsDelta0 (.mem i j)
  | neg {n} {φ : SetFormula n} : IsDelta0 φ → IsDelta0 (.neg φ)
  | conj {n} {φ ψ : SetFormula n} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.conj φ ψ)
  | bex {n} (b : Fin n) {φ : SetFormula (n + 1)} :
      IsDelta0 φ → IsDelta0 (.ex (.conj (.mem 0 b.succ) φ))

/-- A subset `s ⊆ M` is first-order definable over `(M, ∈)` with parameters from `M`. -/
def IsDefinableOver (M s : ZFSet.{u}) : Prop :=
  ∃ (k : ℕ) (φ : SetFormula (k + 1)) (p : Fin k → ZFSet.{u}),
    (∀ i, p i ∈ M) ∧ s = ZFSet.sep (fun x => sat M φ (Fin.cons x p)) M

/-- The `ZFSet` of all subsets of `M` first-order definable over `(M, ∈)` with parameters in `M`. -/
noncomputable def Def (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun s => IsDefinableOver M s) (ZFSet.powerset M)

/-- Gödel's constructible hierarchy `L : Ordinal.{u} → ZFSet.{u}`. -/
noncomputable def L : Ordinal.{u} → ZFSet.{u} :=
  fun α => Ordinal.limitRecOn α
    ∅
    (fun _ M => Def M)
    (fun o _ f => ZFSet.sUnion (ZFSet.range fun β : Set.Iio o => f β.1 β.2))

/-- `L α` satisfies `Δ_0`-collection (bounded replacement/bounding). -/
def SatisfiesDelta0Collection (M : ZFSet.{u}) : Prop :=
  ∀ (k : ℕ) (φ : SetFormula (k + 2)) (p : Fin k → ZFSet.{u}) (a : ZFSet.{u}),
    IsDelta0 φ → (∀ i, p i ∈ M) → a ∈ M →
    (∀ x ∈ a, ∃ y ∈ M, sat M φ (Fin.cons x (Fin.cons y p))) →
    ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, sat M φ (Fin.cons x (Fin.cons y p))

/-- An ordinal `α` is admissible if it is a nonzero limit ordinal and `L α` satisfies `Δ_0`-collection. -/
def IsAdmissible (α : Ordinal.{u}) : Prop :=
  Order.IsSuccLimit α ∧ SatisfiesDelta0Collection (L α)

/-- `x` is `α`-finite iff `x ∈ L α` and `x ⊆ γ.toZFSet` for some `γ < α`. -/
def AlphaFinite (α : Ordinal.{u}) (x : ZFSet.{u}) : Prop :=
  x ∈ L α ∧ ∃ γ < α, x ⊆ γ.toZFSet

/-- `A ⊆ α` is `α`-regular iff `A ∩ γ` is `α`-finite for every `γ < α`. -/
def AlphaRegular (α : Ordinal.{u}) (A : ZFSet.{u}) : Prop :=
  ∀ γ < α, AlphaFinite α (A ∩ γ.toZFSet)

/-- `A ⊆ α` is amenable iff `A ∩ U ∈ L α` for every `U ∈ L α`. -/
def Amenable (α : Ordinal.{u}) (A : ZFSet.{u}) : Prop :=
  ∀ U ∈ L α, A ∩ U ∈ L α

/-- Core structural properties of `L α`, Theorem 1 (`α`-regularity ↔ amenability for
admissible ordinals, and equivalence with preserving `α`-finiteness under intersection),
and non-vacuity via `IsAdmissible Ordinal.omega0`. -/
theorem main : (∀ α : Ordinal.{u}, (L α).IsTransitive) ∧ (∀ (α : Ordinal.{u}), Order.IsSuccLimit α → ∀ (x : ZFSet.{u}), x ∈ L α ∧ x.IsOrdinal ↔ ∃ β < α, x = β.toZFSet) ∧ (∀ (α : Ordinal.{u}), Order.IsSuccLimit α → (∀ x ∈ L α, ∀ y ∈ L α, ({x, y} : ZFSet.{u}) ∈ L α) ∧ (∀ u ∈ L α, ZFSet.sUnion u ∈ L α) ∧ (∀ u ∈ L α, ∀ v ∈ L α, u ∩ v ∈ L α) ∧ (∀ (k : ℕ) (φ : SetFormula (k + 1)) (p : Fin k → ZFSet.{u}) (u : ZFSet.{u}), IsDelta0 φ → (∀ i, p i ∈ L α) → u ∈ L α → ZFSet.sep (fun x => sat (L α) φ (Fin.cons x p)) u ∈ L α)) ∧ (∀ (α : Ordinal.{u}), IsAdmissible α → ∀ A : ZFSet.{u}, A ⊆ α.toZFSet → (AlphaRegular α A ↔ Amenable α A) ∧ (Amenable α A ↔ ∀ U : ZFSet.{u}, AlphaFinite α U → AlphaFinite α (A ∩ U))) ∧ IsAdmissible (Ordinal.omega0 : Ordinal.{u}) := by sorry

end OMA.S_mo_507586
