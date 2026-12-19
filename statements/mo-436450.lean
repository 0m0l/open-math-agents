import Mathlib

/- Source: https://mathoverflow.net/questions/436450
   This is the coefficientwise relation P(x) = 1 + M(x P(x)), where P
   and M are the ordinary generating series of weightCount m and m
   (with M starting in degree 1). It determines the exponential series
   requested in the post by dividing each coefficient by its factorial. -/

namespace OMA.S_mo_436450

def permitted {n : ℕ} (P : Finset (Finset (Fin n))) : Prop :=
  (∀ a : Fin n, ∃! B, B ∈ P ∧ a ∈ B) ∧
  (∀ B ∈ P, B.Nonempty) ∧
  ∀ B ∈ P, ∀ C ∈ P, B ≠ C →
    ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ a ∈ B ∧ c ∈ B ∧ b ∈ C ∧ d ∈ C
noncomputable def weightCount (m : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∑ P ∈ Finset.univ.filter (@permitted n), ∏ B ∈ P, m B.card

theorem main :
    ∀ m : ℕ → ℕ, weightCount m 0 = 1 ∧ ∀ n : ℕ,
  weightCount m (n+1) =
    ∑ k ∈ Finset.Icc 1 (n+1), m k *
      ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin (n+1) => (∑ j, (g j).val) = n+1-k),
        ∏ j, weightCount m (g j).val := by
  sorry

end OMA.S_mo_436450
