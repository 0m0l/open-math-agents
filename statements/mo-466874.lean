import Mathlib.SetTheory.Ordinal.Exponential

/-!
# The first pair of monadic second-order equivalent ordinals

Alexey Slizkov, MathOverflow 466874
https://mathoverflow.net/questions/466874

This states the answer to the monadic second-order question in the signature with just
strict order. Büchi's classification of the monadic theories of countable ordinals
gives the first pair ω^ω and ω^ω · 2. See Theorem 4.9 in "The monadic second order theory
of ω₁" (1973), https://doi.org/10.1007/BFb0082721, or Theorem 3.4.2 in Laurent Braud's
thesis.

The two indices of a formula count its available element and set variables. Set
quantification ranges over all subsets of the underlying order.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_466874

universe u

inductive Formula : ℕ → ℕ → Type
  | equal {n m : ℕ} : Fin n → Fin n → Formula n m
  | less {n m : ℕ} : Fin n → Fin n → Formula n m
  | member {n m : ℕ} : Fin n → Fin m → Formula n m
  | neg {n m : ℕ} : Formula n m → Formula n m
  | conj {n m : ℕ} : Formula n m → Formula n m → Formula n m
  | allElem {n m : ℕ} : Formula (n + 1) m → Formula n m
  | allSet {n m : ℕ} : Formula n (m + 1) → Formula n m

def Formula.holds {A : Type u} [LT A] :
    {n m : ℕ} → Formula n m → (Fin n → A) → (Fin m → Set A) → Prop
  | _, _, .equal i j, elems, _ => elems i = elems j
  | _, _, .less i j, elems, _ => elems i < elems j
  | _, _, .member i j, elems, sets => elems i ∈ sets j
  | _, _, .neg φ, elems, sets => ¬ φ.holds elems sets
  | _, _, .conj φ ψ, elems, sets => φ.holds elems sets ∧ ψ.holds elems sets
  | _, _, .allElem φ, elems, sets => ∀ x : A, φ.holds (Fin.cases x elems) sets
  | _, _, .allSet φ, elems, sets => ∀ s : Set A, φ.holds elems (Fin.cases s sets)

def MonadicEquivalent (α β : Ordinal.{u}) : Prop :=
  ∀ φ : Formula 0 0,
    φ.holds (A := α.ToType) Fin.elim0 Fin.elim0 ↔
      φ.holds (A := β.ToType) Fin.elim0 Fin.elim0

noncomputable def omegaToOmega : Ordinal.{u} :=
  Ordinal.omega0 ^ Ordinal.omega0

theorem main : MonadicEquivalent omegaToOmega.{u} (omegaToOmega * 2) ∧
    ∀ α β : Ordinal.{u}, α < β → β ≤ omegaToOmega * 2 → MonadicEquivalent α β →
      α = omegaToOmega ∧ β = omegaToOmega * 2 := by
  sorry

end OMA.S_mo_466874
