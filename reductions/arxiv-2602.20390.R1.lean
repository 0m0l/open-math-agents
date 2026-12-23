import OMAStatements.S_arxiv_2602_20390
import Mathlib

/-!
# Reduction to a restricted fifth-pivot upper bound

An exact rational elimination gives a growth factor greater than 4.1325.
Multiplying the recurrence by the pivot and bounding each following stage
by twice the current pivot gives a closed extension. Every maximizer in
the resulting compact box has four nonzero initial pivots and hence
satisfies the original elimination recurrence.

The fourth-pivot bound and a bound on the growth from the third to the
fifth pivot leave only the fifth pivot in an explicit restricted range.
Row signs may be chosen so that all five pivots are nonnegative.
-/

namespace SolPivotWitness

open OMA.S_arxiv_2602_20390

private def roundedEntries (i j : Fin 5) : ℚ :=
  ([[1000000, 1000000, 581691, -453225, -194706],
    [-617533, 835692, -997327, -1000000, 1000000],
    [-1000000, 453225, 854664, -1000000, -1000000],
    [-779151, 635656, 1000000, 1000000, 1000000],
    [453225, -1000000, 1000000, -1000000, 1000000]] : List (List ℚ)).getD i.val [] |>.getD j.val 0

private def scale (i : Fin 5) : ℚ := 1 - (i.val : ℚ) / 2500000

private def rationalStage : ℕ → Matrix (Fin 5) (Fin 5) ℚ
  | 0 => fun i j ↦ scale i * (roundedEntries i j / 1000000) * scale j
  | k + 1 => fun i j ↦
    if h : k < 5 then
      let p : Fin 5 := ⟨k, h⟩
      rationalStage k i j -
        rationalStage k i p * rationalStage k p j / rationalStage k p p
    else 0

private def realStage (k : Fin 5) : Stage := fun i j ↦ rationalStage k.val i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rational_pivot_properties :
    rationalStage 0 0 0 = 1 ∧
      ∀ k : Fin 5, (k.val < 4 → rationalStage k.val k k ≠ 0) ∧
        ∀ i j : Fin 5, k ≤ i → k ≤ j →
          |rationalStage k.val i j| ≤ |rationalStage k.val k k| := by
  decide +kernel

private theorem complete : CompletePivoting realStage := by
  rcases rational_pivot_properties with ⟨h0, hh⟩
  refine ⟨?_, ?_, ?_⟩
  · change (↑(rationalStage 0 0 0) : ℝ) = 1
    exact_mod_cast h0
  · intro k
    refine ⟨fun hk ↦ ?_, fun i j hi hj ↦ ?_⟩
    · change (↑(rationalStage k.val k k) : ℝ) ≠ 0
      exact_mod_cast (hh k).1 hk
    · change |(↑(rationalStage k.val i j) : ℝ)| ≤ |(↑(rationalStage k.val k k) : ℝ)|
      exact_mod_cast (hh k).2 i j hi hj
  · intro k next hnext i j _ _
    change (↑(rationalStage next.val i j) : ℝ) =
      ↑(rationalStage k.val i j) -
        ↑(rationalStage k.val i k) * ↑(rationalStage k.val k j) / ↑(rationalStage k.val k k)
    rw [hnext]
    change (↑(if _h : k.val < 5 then
      rationalStage k.val i j -
        rationalStage k.val i k * rationalStage k.val k j / rationalStage k.val k k
      else 0) : ℝ) = _
    rw [dif_pos k.isLt]
    push_cast
    rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem last_pivot_strict : (1653 / 400 : ℚ) < rationalStage 4 4 4 := by
  decide +kernel

theorem exists_complete_pivot_lower_bound :
    ∃ A : Fin 5 → Stage, CompletePivoting A ∧ (1653 / 400 : ℝ) < growth A := by
  refine ⟨realStage, complete, ?_⟩
  have hp : (1653 / 400 : ℝ) < realStage 4 4 4 := by
    change (1653 / 400 : ℝ) < (↑(rationalStage 4 4 4) : ℝ)
    have hr : (↑(1653 / 400 : ℚ) : ℝ) < ↑(rationalStage 4 4 4) :=
      Rat.cast_lt.mpr last_pivot_strict
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hr
  have ha := hp.trans_le (le_abs_self (realStage 4 4 4))
  exact ha.trans_le (Finset.le_sup' (f := fun k : Fin 5 ↦ |realStage k k k|) (Finset.mem_univ 4))

end SolPivotWitness

namespace SolPivotCompact

open OMA.S_arxiv_2602_20390

private abbrev Stages := Fin 5 → Fin 5 → Fin 5 → ℝ

private def closedPivoting (A : Stages) : Prop :=
  A 0 0 0 = 1 ∧
  (∀ k i j : Fin 5, k ≤ i → k ≤ j → |A k i j| ≤ |A k k k|) ∧
  (∀ k next : Fin 5, next.val = k.val + 1 → ∀ i j : Fin 5, next ≤ i → next ≤ j →
    A next i j * A k k k = A k i j * A k k k - A k i k * A k k j ∧
    |A next i j| ≤ 2 * |A k k k|)

private theorem abs_step_le {a b c d : ℝ} (hd : d ≠ 0)
    (ha : |a| ≤ |d|) (hb : |b| ≤ |d|) (hc : |c| ≤ |d|) :
    |a - b * c / d| ≤ 2 * |d| := by
  have hbc : |b * c / d| ≤ |d| := by
    rw [abs_div, abs_mul, div_le_iff₀ (abs_pos.mpr hd)]
    exact mul_le_mul hb hc (abs_nonneg _) (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith)

theorem closed_of_complete {A : Stages} (h : CompletePivoting A) :
    closedPivoting A := by
  refine ⟨h.1, fun k i j hi hj ↦ (h.2.1 k).2 i j hi hj, ?_⟩
  intro k next hnext i j hi hj
  have hk : k.val < 4 := by have := next.isLt; omega
  have hkn : k ≤ next := by change k.val ≤ next.val; omega
  have hki := hkn.trans hi
  have hkj := hkn.trans hj
  have hn := (h.2.1 k).1 hk
  rw [h.2.2 k next hnext i j hi hj]
  refine ⟨?_, abs_step_le hn ((h.2.1 k).2 i j hki hkj)
    ((h.2.1 k).2 i k hki le_rfl) ((h.2.1 k).2 k j le_rfl hkj)⟩
  field_simp

theorem abs_pivot_chain {A : Stages} (h : closedPivoting A) :
    |A 0 0 0| = 1 ∧ |A 1 1 1| ≤ 2 * |A 0 0 0| ∧ |A 2 2 2| ≤ 2 * |A 1 1 1| ∧
      |A 3 3 3| ≤ 2 * |A 2 2 2| ∧ |A 4 4 4| ≤ 2 * |A 3 3 3| := by
  refine ⟨by simp [h.1], ?_, ?_, ?_, ?_⟩
  · exact (h.2.2 0 1 (by decide) 1 1 le_rfl le_rfl).2
  · exact (h.2.2 1 2 (by decide) 2 2 le_rfl le_rfl).2
  · exact (h.2.2 2 3 (by decide) 3 3 le_rfl le_rfl).2
  · exact (h.2.2 3 4 (by decide) 4 4 le_rfl le_rfl).2

theorem stages_cases (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  revert k
  decide

private theorem abs_pivot_le_sixteen {A : Stages} (h : closedPivoting A) (k : Fin 5) :
    |A k k k| ≤ 16 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := abs_pivot_chain h
  rcases stages_cases k with rfl | rfl | rfl | rfl | rfl <;> linarith only [h0, h1, h2, h3, h4]

private theorem complete_of_large {A : Stages} (h : closedPivoting A) (hlarge : 4 < growth A) :
    CompletePivoting A := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := abs_pivot_chain h
  have h3pos : 0 < |A 3 3 3| := by
    by_contra! hle
    apply (not_le_of_gt hlarge)
    apply Finset.sup'_le
    intro k _
    rcases stages_cases k with rfl | rfl | rfl | rfl | rfl <;> linarith only [h0, h1, h2, h3, h4, hle]
  have hnonzero (k : Fin 5) (hk : k.val < 4) : A k k k ≠ 0 := by
    intro hz
    have hz' : |A k k k| = 0 := by rw [hz, abs_zero]
    rcases stages_cases k with rfl | rfl | rfl | rfl | rfl <;> norm_num at hk <;> linarith only [h0, h1, h2, h3, h3pos, hz']
  refine ⟨h.1, fun k ↦ ⟨hnonzero k, h.2.1 k⟩, ?_⟩
  intro k next hnext i j hi hj
  have hk : k.val < 4 := by have := next.isLt; omega
  have hn := hnonzero k hk
  have heq' : A next i j = (A k i j * A k k k - A k i k * A k k j) / A k k k :=
    (eq_div_iff hn).2 (h.2.2 k next hnext i j hi hj).1
  simpa only [sub_div, mul_div_cancel_right₀ _ hn] using heq'

private def trim (A : Stages) (k i j : Fin 5) : ℝ :=
  if k ≤ i ∧ k ≤ j then A k i j else 0

private theorem trim_entry (A : Stages) (k i j : Fin 5) (hi : k ≤ i) (hj : k ≤ j) :
    trim A k i j = A k i j := if_pos ⟨hi, hj⟩

private theorem trim_complete {A : Stages} (h : CompletePivoting A) :
    CompletePivoting (trim A) := by
  refine ⟨(trim_entry A 0 0 0 le_rfl le_rfl).trans h.1, ?_, ?_⟩
  · intro k
    simp only [trim_entry A k k k le_rfl le_rfl]
    refine ⟨(h.2.1 k).1, ?_⟩
    intro i j hi hj
    simpa only [trim_entry A k i j hi hj] using (h.2.1 k).2 i j hi hj
  · intro k next hnext i j hi hj
    have hkn : k ≤ next := by change k.val ≤ next.val; omega
    have hki := hkn.trans hi
    have hkj := hkn.trans hj
    simpa only [trim_entry A next i j hi hj, trim_entry A k i j hki hkj,
      trim_entry A k i k hki le_rfl, trim_entry A k k j le_rfl hkj,
      trim_entry A k k k le_rfl le_rfl] using h.2.2 k next hnext i j hi hj

private theorem trim_growth (A : Stages) : growth (trim A) = growth A := by
  unfold growth
  simp only [trim_entry A _ _ _ le_rfl le_rfl]

private theorem continuous_entry (k i j : Fin 5) : Continuous (fun A : Stages ↦ A k i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))

private theorem isClosed_forall_stages {ι : Sort*} (P : ι → Stages → Prop)
    (h : ∀ i, IsClosed {A | P i A}) : IsClosed {A | ∀ i, P i A} := by
  have heq : {A | ∀ i, P i A} = ⋂ i, {A | P i A} := by
    ext A
    simp
  rw [heq]
  exact isClosed_iInter h

private theorem isClosed_closedPivoting : IsClosed {A : Stages | closedPivoting A} := by
  have hzero : IsClosed {A : Stages | A 0 0 0 = 1} :=
    isClosed_eq (continuous_entry 0 0 0) continuous_const
  have hpivot : IsClosed {A : Stages |
      ∀ k i j : Fin 5, k ≤ i → k ≤ j → |A k i j| ≤ |A k k k|} := by
    apply isClosed_forall_stages
    intro k
    apply isClosed_forall_stages
    intro i
    apply isClosed_forall_stages
    intro j
    apply isClosed_forall_stages
    intro _
    apply isClosed_forall_stages
    intro _
    exact isClosed_le (continuous_entry k i j).abs (continuous_entry k k k).abs
  have hrec : IsClosed {A : Stages |
      ∀ k next : Fin 5, next.val = k.val + 1 → ∀ i j : Fin 5, next ≤ i → next ≤ j →
        A next i j * A k k k = A k i j * A k k k - A k i k * A k k j ∧
        |A next i j| ≤ 2 * |A k k k|} := by
    apply isClosed_forall_stages
    intro k
    apply isClosed_forall_stages
    intro next
    apply isClosed_forall_stages
    intro _
    apply isClosed_forall_stages
    intro i
    apply isClosed_forall_stages
    intro j
    apply isClosed_forall_stages
    intro _
    apply isClosed_forall_stages
    intro _
    exact (isClosed_eq ((continuous_entry next i j).mul (continuous_entry k k k))
      (((continuous_entry k i j).mul (continuous_entry k k k)).sub
        ((continuous_entry k i k).mul (continuous_entry k k j)))).inter
      (isClosed_le (continuous_entry next i j).abs
        (continuous_const.mul (continuous_entry k k k).abs))
  exact hzero.inter (hpivot.inter hrec)

private theorem continuous_growth : Continuous (fun A : Stages ↦ growth A) := by
  let f : Fin 5 → Stages → ℝ := fun k A ↦ |A k k k|
  have he : (fun A : Stages ↦ growth A) = (Finset.univ : Finset (Fin 5)).sup'
      Finset.univ_nonempty f := by
    funext A
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Continuous.finset_sup' Finset.univ_nonempty (fun k _ ↦ (continuous_entry k k k).abs)

private def feasible : Set Stages :=
  Set.Icc (fun _ _ _ ↦ -16) (fun _ _ _ ↦ 16) ∩ {A | closedPivoting A}

private theorem feasible_trim {A : Stages} (h : CompletePivoting A) : trim A ∈ feasible := by
  have hclose := closed_of_complete (trim_complete h)
  refine ⟨?_, hclose⟩
  have hbound (k i j : Fin 5) : |trim A k i j| ≤ 16 := by
    by_cases hi : k ≤ i ∧ k ≤ j
    · exact (hclose.2.1 k i j hi.1 hi.2).trans (abs_pivot_le_sixteen hclose k)
    · simp [trim, hi]
  exact ⟨fun k i j ↦ (abs_le.mp (hbound k i j)).1,
    fun k i j ↦ (abs_le.mp (hbound k i j)).2⟩

theorem exists_complete_pivot_maximizer :
    ∃ A : Fin 5 → Stage, CompletePivoting A ∧
      ∀ B : Fin 5 → Stage, CompletePivoting B → growth B ≤ growth A := by
  change ∃ A : Stages, CompletePivoting A ∧ ∀ B : Stages, CompletePivoting B → growth B ≤ growth A
  obtain ⟨B, hB, hBgrow⟩ : ∃ B : Stages, CompletePivoting B ∧ (1653 / 400 : ℝ) < growth B :=
    SolPivotWitness.exists_complete_pivot_lower_bound
  have hcompact : IsCompact feasible := isCompact_Icc.inter_right isClosed_closedPivoting
  obtain ⟨A, hA, hmax⟩ := hcompact.exists_isMaxOn ⟨trim B, feasible_trim hB⟩
    continuous_growth.continuousOn
  have hbig := hmax (feasible_trim hB)
  change growth (trim B) ≤ growth A at hbig
  rw [trim_growth] at hbig
  have hAcp := complete_of_large hA.2 (by linarith)
  refine ⟨A, hAcp, ?_⟩
  intro C hC
  have hc := hmax (feasible_trim hC)
  change growth (trim C) ≤ growth A at hc
  rwa [trim_growth] at hc

end SolPivotCompact

namespace OMA.R_arxiv_2602_20390_R1

open OMA.S_arxiv_2602_20390

private noncomputable def rowFactor (A : Fin 5 → Stage) (i : Fin 5) : ℝ :=
  if A i i i < 0 then -1 else 1

private noncomputable def signedRows (A : Fin 5 → Stage) (k : Fin 5) : Stage :=
  fun i j ↦ rowFactor A i * A k i j

private theorem abs_rowFactor (A : Fin 5 → Stage) (i : Fin 5) : |rowFactor A i| = 1 := by
  unfold rowFactor
  split <;> norm_num

private theorem rowFactor_ne (A : Fin 5 → Stage) (i : Fin 5) : rowFactor A i ≠ 0 := by
  unfold rowFactor
  split <;> norm_num

private theorem abs_signedRows (A : Fin 5 → Stage) (k i j : Fin 5) :
    |signedRows A k i j| = |A k i j| := by
  rw [signedRows, abs_mul, abs_rowFactor, one_mul]

private theorem signedRows_pivot (A : Fin 5 → Stage) (k : Fin 5) :
    signedRows A k k k = |A k k k| := by
  by_cases hk : A k k k < 0
  · rw [signedRows, rowFactor, if_pos hk, neg_one_mul, abs_of_neg hk]
  · rw [signedRows, rowFactor, if_neg hk, one_mul, abs_of_nonneg (le_of_not_gt hk)]

private theorem complete_signedRows {A : Fin 5 → Stage} (h : CompletePivoting A) :
    CompletePivoting (signedRows A) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [signedRows, rowFactor, h.1]
  · intro k
    refine ⟨fun hk ↦ mul_ne_zero (rowFactor_ne A k) ((h.2.1 k).1 hk), ?_⟩
    intro i j hi hj
    simpa only [abs_signedRows] using (h.2.1 k).2 i j hi hj
  · intro k next hnext i j hi hj
    have hk : k.val < 4 := by have := next.isLt; omega
    have hn := (h.2.1 k).1 hk
    simp only [signedRows, h.2.2 k next hnext i j hi hj]
    field_simp [hn, rowFactor_ne A k]

/-- The reported growth factor is the unique root isolated by the stated bracket. -/
def H1 : Prop :=
  ∃ g : ℝ, g ∈ Set.Ioo (4132517 / 1000000) (4132518 / 1000000) ∧
    pivotPolynomial g = 0 ∧
    ∀ x ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial x = 0 → x = g

/-- The fourth pivot has the exact four-step bound. The fifth is at most
nine fourths times the third and also obeys a quadratic bound. -/
def H2 : Prop :=
  ∀ A : Fin 5 → Stage, CompletePivoting A →
    |A 3 3 3| ≤ 4 ∧ |A 4 4 4| ≤ (9 / 4 : ℝ) * |A 2 2 2| ∧
      |A 4 4 4| ≤ 3 * |A 3 3 3| - |A 3 3 3| ^ 2 / |A 2 2 2|

/-- Published lower bound, stated in a form sufficient by compactness. -/
def H3 : Prop :=
  ∀ g ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial g = 0 →
    ∀ r : ℝ, r < g → ∃ A : Fin 5 → Stage, CompletePivoting A ∧ r < growth A

/-- The remaining global upper bound only concerns the fifth pivot in the
indicated range for the third and fourth pivots with all pivots nonnegative. -/
def H4 : Prop :=
  ∀ g ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial g = 0 →
    ∀ A : Fin 5 → Stage, CompletePivoting A →
      (∀ k : Fin 5, 0 ≤ A k k k) →
      (4 / 9 : ℝ) * g < A 2 2 2 → g / 2 < A 3 3 3 →
      g < 3 * A 3 3 3 - (A 3 3 3) ^ 2 / A 2 2 2 →
      A 4 4 4 ≤ g

theorem upper_from_fifth (h2 : H2) (h4 : H4) {g : ℝ}
    (hg : g ∈ Set.Icc 4 5) (hpoly : pivotPolynomial g = 0)
    {A : Fin 5 → Stage} (hA : CompletePivoting A) : growth A ≤ g := by
  have hc := SolPivotCompact.closed_of_complete hA
  obtain ⟨h0, h1, hp2, hp3, hp4⟩ := SolPivotCompact.abs_pivot_chain hc
  obtain ⟨hf4, hf5, hquad⟩ := h2 A hA
  have hlast : |A 4 4 4| ≤ g := by
    by_cases hq : g < 3 * |A 3 3 3| - |A 3 3 3| ^ 2 / |A 2 2 2|
    swap
    · exact hquad.trans (le_of_not_gt hq)
    by_cases hthird : (4 / 9 : ℝ) * g < |A 2 2 2|
    · by_cases hfourth : g / 2 < |A 3 3 3|
      · have hfixed (k : Fin 5) : 0 ≤ signedRows A k k k := by
          rw [signedRows_pivot]
          exact abs_nonneg _
        have hh := h4 g hg hpoly (signedRows A) (complete_signedRows hA) hfixed
        simpa only [signedRows_pivot] using hh
          (by simpa only [signedRows_pivot] using hthird)
          (by simpa only [signedRows_pivot] using hfourth)
          (by simpa only [signedRows_pivot] using hq)
      · push Not at hfourth
        linarith
    · push Not at hthird
      linarith
  have hmin : 4 ≤ g := hg.1
  apply Finset.sup'_le
  intro k _
  rcases SolPivotCompact.stages_cases k with rfl | rfl | rfl | rfl | rfl <;> linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2602_20390.main := by
  intro h1 h2 h3 h4
  obtain ⟨g, hg, hpoly, huniq⟩ := h1
  have hI : g ∈ Set.Icc (4 : ℝ) 5 := ⟨by linarith [hg.1], by linarith [hg.2]⟩
  obtain ⟨A, hA, hmax⟩ := SolPivotCompact.exists_complete_pivot_maximizer
  have hle : g ≤ growth A := by
    by_contra! hgt
    obtain ⟨B, hB, hBg⟩ := h3 g hI hpoly (growth A) hgt
    exact (not_lt_of_ge (hmax B hB)) hBg
  have hge := upper_from_fifth h2 h4 hI hpoly hA
  exact ⟨g, hI, hpoly, huniq, ⟨⟨A, hA, le_antisymm hle hge⟩,
    fun _ hv ↦ by
      obtain ⟨B, hB, rfl⟩ := hv
      exact upper_from_fifth h2 h4 hI hpoly hB⟩⟩

end OMA.R_arxiv_2602_20390_R1
