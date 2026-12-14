import OMAStatements.S_mo_401037
import Mathlib

namespace OMA.P_mo_401037

open MeasureTheory ENNReal Set OMA.S_mo_401037

/-- right radius -/
noncomputable def r (x δ : ℝ) : ℝ := if x = 0 then min δ (δ ^ 2) else δ

/-- the balls -/
noncomputable def Bc (x δ : ℝ) : Set ℝ := Ioo (x - δ) (x + r x δ)

theorem r_pos (x : ℝ) {δ : ℝ} (h : 0 < δ) : 0 < r x δ := by
  unfold r; split_ifs
  · exact lt_min h (by positivity)
  · exact h

theorem r_le (x : ℝ) {δ : ℝ} (_h : 0 < δ) : r x δ ≤ δ := by
  unfold r; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem r_mono (x : ℝ) {δ₁ δ₂ : ℝ} (h : 0 < δ₁) (h' : δ₁ < δ₂) : r x δ₁ ≤ r x δ₂ := by
  unfold r; split_ifs
  · exact min_le_min h'.le (pow_le_pow_left₀ h.le h'.le 2)
  · exact h'.le

theorem r_of_one_le (x : ℝ) {δ : ℝ} (h : 1 ≤ δ) : r x δ = δ := by
  unfold r; split_ifs
  · exact min_eq_left (by nlinarith [h])
  · rfl

theorem r_zero_le_sq (δ : ℝ) : r 0 δ ≤ δ ^ 2 := by
  unfold r; rw [if_pos rfl]; exact min_le_right _ _

theorem lint_eq (ε : ℝ) (S : Set ℝ) :
    ∫⁻ t in S, ‖(Set.indicator (Ioo 0 ε) (fun _ => (1 : ℝ))) t‖ₑ = volume (Ioo 0 ε ∩ S) := by
  have h : (fun t => ‖(Set.indicator (Ioo 0 ε) (fun _ => (1 : ℝ))) t‖ₑ)
      = Set.indicator (Ioo 0 ε) (fun _ => (1 : ℝ≥0∞)) := by
    ext t
    by_cases ht : t ∈ Ioo 0 ε <;> simp [Set.indicator, ht]
  rw [h, lintegral_indicator measurableSet_Ioo, setLIntegral_one,
    Measure.restrict_apply measurableSet_Ioo]

end OMA.P_mo_401037

open MeasureTheory ENNReal Set OMA.S_mo_401037 OMA.P_mo_401037 in
theorem OMA.solution : type_of% @OMA.S_mo_401037.main := by
  refine ⟨Bc, ?_, ?_, ?_, ?_, ⟨6, by norm_num, ?_⟩, ?_⟩
  · intro x δ _
    exact ⟨isOpen_Ioo, Metric.isBounded_Ioo _ _⟩
  · intro x δ₁ δ₂ h h'
    exact Ioo_subset_Ioo (by linarith) (by linarith [r_mono x h h'])
  · intro x
    ext z
    simp only [mem_iUnion, mem_univ, iff_true, mem_Ioi, exists_prop]
    refine ⟨|z - x| + 1, by positivity, ?_⟩
    unfold Bc
    rw [r_of_one_le x (by linarith [abs_nonneg (z - x)])]
    constructor <;> linarith [neg_abs_le (z - x), le_abs_self (z - x)]
  · intro x
    ext z
    simp only [mem_iInter, mem_Ioi, mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (h ((x - z) / 2) (by linarith)).1
        linarith
      · have h1 := (h ((z - x) / 2) (by linarith)).2
        have h2 := r_le x (δ := (z - x) / 2) (by linarith)
        linarith
    · rintro rfl δ hδ
      exact ⟨by linarith, by linarith [r_pos z hδ]⟩
  · intro x δ hδ
    have hsub : starBall Bc x δ ⊆ Ioo (x - 3 * δ) (x + 3 * δ) := by
      intro z hz
      simp only [starBall, mem_iUnion, exists_prop] at hz
      obtain ⟨y, ⟨w, hwx, hwy⟩, hzy⟩ := hz
      unfold Bc at hwx hwy hzy
      have hx := r_le x hδ
      have hy := r_le y hδ
      obtain ⟨a1, a2⟩ := hwx
      obtain ⟨b1, b2⟩ := hwy
      obtain ⟨c1, c2⟩ := hzy
      exact ⟨by linarith, by linarith⟩
    have hr := r_pos x hδ
    calc volume (starBall Bc x δ) ≤ volume (Ioo (x - 3 * δ) (x + 3 * δ)) := measure_mono hsub
      _ = ENNReal.ofReal (x + 3 * δ - (x - 3 * δ)) := Real.volume_Ioo
      _ ≤ ENNReal.ofReal (6 * (x + r x δ - (x - δ))) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 6 * ENNReal.ofReal (x + r x δ - (x - δ)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp
      _ = 6 * volume (Bc x δ) := by unfold Bc; rw [Real.volume_Ioo]
  · intro C hC
    set c : ℝ := C.toReal with hc
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    set s : ℝ := 1 / (4 * (c + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hcs : c * s < 1 / 2 := by
      rw [hs, mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨Set.indicator (Ioo 0 (s ^ 2)) (fun _ => (1 : ℝ)),
      (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioo, 0, ?_⟩
    have hM : M Bc (Set.indicator (Ioo 0 (s ^ 2)) (fun _ => (1 : ℝ))) 0 ≤ ENNReal.ofReal s := by
      unfold M
      refine iSup₂_le fun δ hδ => ?_
      unfold avg
      rw [lint_eq]
      apply ENNReal.div_le_of_le_mul
      have hr := r_pos 0 hδ
      have hsub : Ioo 0 (s ^ 2) ∩ Bc 0 δ ⊆ Ioo 0 (min (s ^ 2) (δ ^ 2)) := by
        rintro z ⟨⟨z1, z2⟩, z3, z4⟩
        exact ⟨z1, lt_min z2 (by linarith [r_zero_le_sq δ])⟩
      calc volume (Ioo 0 (s ^ 2) ∩ Bc 0 δ) ≤ volume (Ioo 0 (min (s ^ 2) (δ ^ 2))) :=
            measure_mono hsub
        _ = ENNReal.ofReal (min (s ^ 2) (δ ^ 2) - 0) := Real.volume_Ioo
        _ ≤ ENNReal.ofReal (s * (0 + r 0 δ - (0 - δ))) := by
            apply ENNReal.ofReal_le_ofReal
            rcases le_total δ s with h | h
            · have := min_le_right (s ^ 2) (δ ^ 2)
              nlinarith
            · have := min_le_left (s ^ 2) (δ ^ 2)
              nlinarith
        _ = ENNReal.ofReal s * volume (Bc 0 δ) := by
            unfold Bc; rw [Real.volume_Ioo, ENNReal.ofReal_mul hs0.le]
    have hMt : ENNReal.ofReal (1 / 2) ≤
        Mt Bc (Set.indicator (Ioo 0 (s ^ 2)) (fun _ => (1 : ℝ))) 0 := by
      have he : 0 < s ^ 2 := by positivity
      have hne : s ^ 2 / 2 ≠ 0 := by positivity
      have hB : Bc (s ^ 2 / 2) (s ^ 2) = Ioo (s ^ 2 / 2 - s ^ 2) (s ^ 2 / 2 + s ^ 2) := by
        unfold Bc r; rw [if_neg hne]
      have hmem : (0 : ℝ) ∈ Bc (s ^ 2 / 2) (s ^ 2) := by
        rw [hB]; exact ⟨by linarith, by linarith⟩
      unfold Mt
      refine le_iSup_of_le (s ^ 2 / 2) (le_iSup_of_le (s ^ 2) (le_iSup_of_le he
        (le_iSup_of_le hmem ?_)))
      unfold avg
      rw [lint_eq, hB, inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) (by linarith)),
        Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_div_of_pos (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc C * M Bc (Set.indicator (Ioo 0 (s ^ 2)) (fun _ => (1 : ℝ))) 0
        ≤ C * ENNReal.ofReal s := by gcongr
      _ = ENNReal.ofReal (c * s) := by
          rw [ENNReal.ofReal_mul hc0, hc, ENNReal.ofReal_toReal hC]
      _ < ENNReal.ofReal (1 / 2) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hcs
      _ ≤ _ := hMt
