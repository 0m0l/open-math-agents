import Mathlib

/-!
# Density of overlapping tensor copies of a subgroup of a special linear group

Source https://mathoverflow.net/questions/495775

Density is in the usual complex topology. Monomial action allows an arbitrary
change of basis. The first assertion answers the proposed dichotomy even
after excluding monomial actions. The second gives a sufficient condition
for density, using density of the two-factor group in the complex topology.
-/

namespace OMA.S_mo_495775

open Matrix
open scoped Kronecker

abbrev SL (ι : Type) [Fintype ι] [DecidableEq ι] := Matrix.SpecialLinearGroup ι ℂ

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Triple (n : ℕ) := (Fin n × Fin n) × Fin n

def left {n : ℕ} (g : SL (Pair n)) : SL (Triple n) :=
  ⟨(g : Matrix _ _ ℂ) ⊗ₖ 1, by rw [det_kronecker, g.property, det_one, one_pow, one_pow, one_mul]⟩

def right {n : ℕ} (g : SL (Pair n)) : SL (Triple n) :=
  ⟨reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (g : Matrix _ _ ℂ)),
    by rw [det_reindex_self, det_kronecker, g.property, det_one, one_pow, one_pow, one_mul]⟩

def generated {n : ℕ} (G : Subgroup (SL (Pair n))) : Subgroup (SL (Triple n)) :=
  Subgroup.closure (left '' (G : Set _) ∪ right '' (G : Set _))

def Monomializable {n : ℕ} (G : Subgroup (SL (Pair n))) : Prop :=
  ∃ P Q : Matrix (Pair n) (Pair n) ℂ, P * Q = 1 ∧ Q * P = 1 ∧
    ∀ g ∈ G, ∀ i j k, j ≠ k →
      let A : Matrix (Pair n) (Pair n) ℂ := P * (g : Matrix (Pair n) (Pair n) ℂ) * Q
      A i j = 0 ∨ A i k = 0

def LocalTensor {n : ℕ} (g : SL (Pair n)) : Prop :=
  ∃ a b : SL (Fin n), (g : Matrix _ _ ℂ) = (a : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
      (b : Matrix (Fin n) (Fin n) ℂ)

def Irreducible {n : ℕ} (H : Subgroup (SL (Pair n))) : Prop :=
  ∀ U : Submodule ℂ (Pair n → ℂ),
    (∀ h ∈ H, ∀ u ∈ U, (h : Matrix _ _ ℂ) *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤

def Normalizes {n : ℕ} (G H : Subgroup (SL (Pair n))) : Prop :=
  ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H

theorem main :
    (∃ n : ℕ, 2 ≤ n ∧ ∃ G : Subgroup (SL (Pair n)),
      ¬ Monomializable G ∧
      (¬ ∃ H : Subgroup (SL (Pair n)), (∀ h ∈ H, LocalTensor h) ∧
        Irreducible H ∧ Normalizes G H) ∧
      ¬ Dense (generated G : Set (SL (Triple n)))) ∧
    (∀ (n : ℕ) (_ : 3 ≤ n) (G : Subgroup (SL (Pair n))),
      Dense (G : Set (SL (Pair n))) → Dense (generated G : Set (SL (Triple n)))) := by
  sorry

end OMA.S_mo_495775
