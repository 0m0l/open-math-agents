import OMAStatements.S_mo_462360

/-!
Credit: @bigdegenenergy.
Below the two-large-block threshold the polynomial is affine. The remaining
case starts at the first size for which two disjoint large blocks can occur.
-/

namespace OMA.R_mo_462360_R2

open Polynomial
open OMA.S_mo_462360 (T)

/-- Below the two-large-block threshold, the counting polynomial is affine. -/
def H1 : Prop :=
  ∀ n j : ℕ, 1 ≤ j → n < 2 * j → (T n j).natDegree ≤ 1

/-- Real-rootedness in the range where more than one large block can occur. -/
def H2 : Prop :=
  ∀ n j : ℕ, 1 ≤ j → 2 * j ≤ n →
    ∀ z ∈ ((T n j).map (algebraMap ℝ ℂ)).roots, z.im = 0

theorem affine_case : H1 := by
  classical
  intro n j _ hn
  unfold T
  apply natDegree_sum_le_of_forall_le
  intro P _
  rw [natDegree_X_pow]
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  by_contra hab
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hdisj : Disjoint a b := P.disjoint ha'.1 hb'.1 hab
  have hcard := Finset.card_le_univ (a ∪ b)
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
  omega

private theorem roots_real_of_affine {p : ℝ[X]} (hp : p.natDegree ≤ 1)
    (z : ℂ) (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) : z.im = 0 := by
  rw [(Splits.of_natDegree_le_one hp).roots_map, Multiset.mem_map] at hz
  obtain ⟨r, _, rfl⟩ := hz
  simp

theorem main : H1 → H2 → type_of% @OMA.S_mo_462360.main := by
  intro h1 h2 n j hj z hz
  by_cases hn : n < 2 * j
  · exact roots_real_of_affine (h1 n j hj hn) z hz
  · exact h2 n j hj (Nat.le_of_not_gt hn) z hz

end OMA.R_mo_462360_R2
