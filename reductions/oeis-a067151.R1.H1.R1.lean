import OMAReductions.R_oeis_a067151_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A067151
Sweep the cells in a generic direction. Mark the first and last
vertex of each cell. Locally the unmarked incidences should be
the two rays of the level line through an interior vertex, one
at a boundary vertex, and none at the two global extrema.
-/
namespace OMA.R_oeis_a067151_R1_H1_R1
open OMA.S_oeis_a067151 Filter Finset
open scoped Classical

def H1 : Prop :=
  let F := fun n : ℕ => {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  let P := fun R : Set (ℝ × ℝ) => (closure R).extremePoints ℝ
  ∀ᶠ n : ℕ in atTop, (F n).Finite ∧ (∀ R ∈ F n, 3 ≤ (P R).ncard) ∧
    (⋃ R ∈ F n, P R).Finite ∧ Set.range (vertex n) ⊆ (⋃ R ∈ F n, P R) ∧
    (Set.range (vertex n)).ncard = n

def H2 : Prop :=
  let F := fun n : ℕ => {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  let P := fun R : Set (ℝ × ℝ) => (closure R).extremePoints ℝ
  ∀ᶠ n : ℕ in atTop, ∃ E : Set (ℝ × ℝ), E ⊆ Set.range (vertex n) ∧ E.ncard = 2 ∧
    ∃ M : Set (ℝ × ℝ) → Set (ℝ × ℝ),
      (∀ R ∈ F n, M R ⊆ P R ∧ (M R).ncard = 2) ∧
      ∀ x ∈ ⋃ R ∈ F n, P R,
        (∑ᶠ R ∈ F n, if x ∈ P R \ M R then (1:ℝ) else 0) +
          (if x ∈ Set.range (vertex n) then 1 else 0) +
          (if x ∈ E then 1 else 0) = 2

lemma count_in {V : Set (ℝ × ℝ)} (hv : V.Finite)
    (D : Set (ℝ × ℝ)) (hd : D ⊆ V) :
    (∑ x ∈ hv.toFinset, if x ∈ D then (1:ℝ) else 0) = D.ncard := by
  have e : (↑(hv.toFinset.filter fun x => x ∈ D) : Set (ℝ × ℝ)) = D := by
    ext x
    simp only [mem_coe,mem_filter,hv.mem_toFinset]
    exact and_iff_right_of_imp (fun h => hd h)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show (hv.toFinset.filter fun x => x ∈ D).card = D.ncard by
    rw [← Set.ncard_coe_finset,e])

theorem main : H1 → H2 → OMA.R_oeis_a067151_R1.H1 := by
  intro fin sweep
  let F := fun n : ℕ => {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  let P := fun R : Set (ℝ × ℝ) => (closure R).extremePoints ℝ
  filter_upwards [fin,sweep] with n hn gn
  obtain ⟨hf,deg,hv,hb,eqb⟩ := hn
  obtain ⟨E,he,eqe,M,hm,local_count⟩ := gn
  refine ⟨hf,deg,?_⟩
  let S := hf.toFinset
  let V := hv.toFinset
  let w := fun (R : Set (ℝ × ℝ)) (x : ℝ × ℝ) =>
    if x ∈ P R \ M R then (1:ℝ) else 0
  have row : (∑ R ∈ S, ((∑ x ∈ V, w R x) + 2)) =
      ∑ R ∈ S, ((P R).ncard:ℝ) := by
    apply sum_congr rfl
    intro R hR
    have hr : R ∈ F n := hf.mem_toFinset.mp hR
    have sub : P R ⊆ ⋃ R ∈ F n, P R := Set.subset_biUnion_of_mem hr
    obtain ⟨h,m⟩ := hm R hr
    have add : (∑ x ∈ V, w R x) + ∑ x ∈ V, (if x ∈ M R then (1:ℝ) else 0) =
        ∑ x ∈ V, (if x ∈ P R then (1:ℝ) else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ M R
      · have hpx : x ∈ P R := h hx
        simp [w,hx,hpx]
      simp [w,hx]
    rw [count_in hv (M R) (h.trans sub),count_in hv (P R) sub,m] at add
    norm_num at add
    exact add
  have col : (∑ x ∈ V, ((∑ R ∈ S, w R x) +
      (if x ∈ Set.range (vertex n) then 1 else 0) +
      (if x ∈ E then 1 else 0))) = ∑ _x ∈ V, (2:ℝ) := by
    apply sum_congr rfl
    intro x hx
    have e := local_count x (hv.mem_toFinset.mp hx)
    change (∑ᶠ R ∈ F n, w R x) + (if x ∈ Set.range (vertex n) then 1 else 0) +
      (if x ∈ E then 1 else 0) = 2 at e
    erw [finsum_mem_eq_finite_toFinset_sum _ hf] at e
    exact e
  rw [sum_add_distrib, sum_const,nsmul_eq_mul] at row
  have bc : (∑ x ∈ V, if x ∈ Set.range (vertex n) then (1:ℝ) else 0) = n := by
    refine Eq.trans ?_ ((count_in hv _ hb).trans (by rw [eqb]))
    apply sum_congr rfl
    intro x _
    by_cases h : x ∈ Set.range (vertex n) <;> simp [h]
  have ec : (∑ x ∈ V, if x ∈ E then (1:ℝ) else 0) = 2 := by
    exact (count_in hv _ (he.trans hb)).trans (by rw [eqe]; norm_num)
  rw [sum_add_distrib, sum_add_distrib, sum_comm, bc, ec, sum_const,nsmul_eq_mul] at col
  have sc : S.card = (F n).ncard := by erw [← Set.ncard_coe_finset,hf.coe_toFinset]
  have vc : V.card = (⋃ R ∈ F n, P R).ncard := by erw [← Set.ncard_coe_finset,hv.coe_toFinset]; rfl
  rw [sc] at row
  rw [vc] at col
  change (∑ᶠ R ∈ F n, ((P R).ncard:ℝ)) + n + 2 =
    2 * (((⋃ R ∈ F n, P R).ncard:ℝ) + (F n).ncard)
  erw [finsum_mem_eq_finite_toFinset_sum _ hf]
  change (∑ R ∈ S, ((P R).ncard:ℝ)) + n + 2 =
    2 * (((⋃ R ∈ F n, P R).ncard:ℝ) + (F n).ncard)
  norm_num at col
  linarith only [row,col]

end OMA.R_oeis_a067151_R1_H1_R1
