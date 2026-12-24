import OMAStatements.S_arxiv_1908_07946
import Mathlib

namespace OMA.P_arxiv_1908_07946

open OMA.S_arxiv_1908_07946

lemma l1_eq_sum {X : Type*} (x : X →₀ ℚ) {s : Finset X} (hs : x.support ⊆ s) :
    l1 x = ∑ a ∈ s, |x a| := by
  unfold l1
  exact Finsupp.sum_of_support_subset x hs (fun _ q => |q|) (fun _ _ => abs_zero)

lemma l1_nonneg {X : Type*} (x : X →₀ ℚ) : 0 ≤ l1 x := by
  rw [l1_eq_sum x (subset_refl _)]
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma l1_zero {X : Type*} : l1 (0 : X →₀ ℚ) = 0 := by
  simp [l1]

lemma l1_add_le {X : Type*} (f g : X →₀ ℚ) : l1 (f + g) ≤ l1 f + l1 g := by
  classical
  rw [l1_eq_sum (f + g) Finsupp.support_add, l1_eq_sum f Finset.subset_union_left,
    l1_eq_sum g Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [Finsupp.add_apply]
  exact abs_add_le _ _

lemma l1_smul {X : Type*} (c : ℚ) (f : X →₀ ℚ) : l1 (c • f) = |c| * l1 f := by
  rw [l1_eq_sum (c • f) (Finsupp.support_smul), l1_eq_sum f (subset_refl _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]

lemma l1_equivMapDomain {X : Type*} (e : X ≃ X) (f : X →₀ ℚ) :
    l1 (f.equivMapDomain e) = l1 f := by
  unfold l1
  rw [Finsupp.sum_equivMapDomain]

lemma l1_finset_sum {X ι : Type*} (s : Finset ι) (g : ι → X →₀ ℚ) :
    l1 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, l1 (g i) :=
  Finset.le_sum_of_subadditive l1 l1_zero.le l1_add_le s g

theorem solution_main : type_of% @OMA.S_arxiv_1908_07946.main := by
  intro G X Y _ _ _ R S hR _ φ hφ
  classical
  set M : ℚ := 1 + ∑ r ∈ R, l1 (φ (Finsupp.single r 1)) with hM
  have hsum_nonneg : 0 ≤ ∑ r ∈ R, l1 (φ (Finsupp.single r 1)) :=
    Finset.sum_nonneg (fun _ _ => l1_nonneg _)
  have hbase : ∀ a : X, l1 (φ (Finsupp.single a 1)) ≤ M := by
    intro a
    obtain ⟨r, hr, g, hg⟩ := hR a
    have h1 : Finsupp.single a (1 : ℚ) =
        (Finsupp.single r (1 : ℚ)).equivMapDomain (MulAction.toPerm g) := by
      rw [Finsupp.equivMapDomain_single, MulAction.toPerm_apply, hg]
    rw [h1, hφ, l1_equivMapDomain]
    have := Finset.single_le_sum (f := fun r => l1 (φ (Finsupp.single r 1)))
      (fun i _ => l1_nonneg _) hr
    linarith
  refine ⟨M, by linarith, ?_⟩
  intro x
  have hx : x = ∑ a ∈ x.support, (x a) • Finsupp.single a (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro a _
    rw [Finsupp.smul_single_one]
  have hφx : φ x = ∑ a ∈ x.support, φ ((x a) • Finsupp.single a (1 : ℚ)) := by
    conv_lhs => rw [hx]
    rw [map_sum]
  rw [hφx]
  refine le_trans (l1_finset_sum _ _) ?_
  rw [l1_eq_sum x (subset_refl _), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [map_smul, l1_smul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hbase a) (abs_nonneg _)

end OMA.P_arxiv_1908_07946

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main :=
  OMA.P_arxiv_1908_07946.solution_main
