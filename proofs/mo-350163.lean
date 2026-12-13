import OMAStatements.S_mo_350163
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_350163

lemma between_mul (c A B y : ℝ) (h1 : min A B ≤ y) (h2 : y ≤ max A B) :
    min (c * A) (c * B) ≤ c * y ∧ c * y ≤ max (c * A) (c * B) := by
  rcases le_total A B with hAB | hAB
  · rw [min_eq_left hAB] at h1
    rw [max_eq_right hAB] at h2
    rcases le_total 0 c with hc | hc
    · have e1 : c * A ≤ c * y := mul_le_mul_of_nonneg_left h1 hc
      have e2 : c * y ≤ c * B := mul_le_mul_of_nonneg_left h2 hc
      exact ⟨min_le_of_left_le e1, le_max_of_le_right e2⟩
    · have e1 : c * y ≤ c * A := mul_le_mul_of_nonpos_left h1 hc
      have e2 : c * B ≤ c * y := mul_le_mul_of_nonpos_left h2 hc
      exact ⟨min_le_of_right_le e2, le_max_of_le_left e1⟩
  · rw [min_eq_right hAB] at h1
    rw [max_eq_left hAB] at h2
    rcases le_total 0 c with hc | hc
    · have e1 : c * B ≤ c * y := mul_le_mul_of_nonneg_left h1 hc
      have e2 : c * y ≤ c * A := mul_le_mul_of_nonneg_left h2 hc
      exact ⟨min_le_of_right_le e1, le_max_of_le_left e2⟩
    · have e1 : c * y ≤ c * B := mul_le_mul_of_nonpos_left h1 hc
      have e2 : c * A ≤ c * y := mul_le_mul_of_nonpos_left h2 hc
      exact ⟨min_le_of_left_le e2, le_max_of_le_right e1⟩

lemma rpow_between (L U x p : ℝ) (hL : 0 < L) (hx : x ∈ Set.Icc L U) :
    min (L ^ p) (U ^ p) ≤ x ^ p ∧ x ^ p ≤ max (L ^ p) (U ^ p) := by
  obtain ⟨h1, h2⟩ := hx
  rcases le_total 0 p with hp | hp
  · have e1 : L ^ p ≤ x ^ p := Real.rpow_le_rpow hL.le h1 hp
    have e2 : x ^ p ≤ U ^ p := Real.rpow_le_rpow (hL.le.trans h1) h2 hp
    exact ⟨min_le_of_left_le e1, le_max_of_le_right e2⟩
  · have e1 : x ^ p ≤ L ^ p := Real.rpow_le_rpow_of_nonpos hL h1 hp
    have e2 : U ^ p ≤ x ^ p := Real.rpow_le_rpow_of_nonpos (hL.trans_le h1) h2 hp
    exact ⟨min_le_of_right_le e2, le_max_of_le_left e1⟩

lemma term_between (a k : Fin 4 → ℝ) (i : Fin 4) (L U x : ℝ) (hL : 0 < L)
    (hx : x ∈ Set.Icc L U) :
    min (term a k i L) (term a k i U) ≤ term a k i x ∧
      term a k i x ≤ max (term a k i L) (term a k i U) := by
  obtain ⟨h1, h2⟩ := rpow_between L U x (k i - 1) hL hx
  exact between_mul (a i * k i) _ _ _ h1 h2

lemma value_deriv (a k : Fin 4 → ℝ) (e x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => value a k e y) (∑ i, term a k i x) x := by
  unfold value term
  have : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun y => a i * y ^ k i) (a i * k i * x ^ (k i - 1)) x := by
    intro i _
    have := (Real.hasDerivAt_rpow_const (p := k i) (Or.inl hx.ne')).const_mul (a i)
    simpa [mul_assoc] using this
  exact (HasDerivAt.fun_sum this).add_const e

lemma deriv_bounds (a k : Fin 4 → ℝ) (L U q x : ℝ) (hL : 0 < L)
    (hmin : 1 - q ≤ (∑ i, min (term a k i L) (term a k i U)))
    (hmax : (∑ i, max (term a k i L) (term a k i U)) ≤ 1 + q)
    (hx : x ∈ Set.Icc L U) :
    1 - q ≤ ∑ i, term a k i x ∧ ∑ i, term a k i x ≤ 1 + q := by
  constructor
  · refine hmin.trans (Finset.sum_le_sum fun i _ => (term_between a k i L U x hL hx).1)
  · exact (Finset.sum_le_sum fun i _ => (term_between a k i L U x hL hx).2).trans hmax

lemma g_lip (a k : Fin 4 → ℝ) (e L U q : ℝ) (hL : 0 < L)
    (hmin : 1 - q ≤ (∑ i, min (term a k i L) (term a k i U)))
    (hmax : (∑ i, max (term a k i L) (term a k i U)) ≤ 1 + q)
    (x y : ℝ) (hx : x ∈ Set.Icc L U) (hy : y ∈ Set.Icc L U) :
    |(y - value a k e y) - (x - value a k e x)| ≤ q * |y - x| := by
  have hd : ∀ z ∈ Set.Icc L U, HasDerivWithinAt (fun w => w - value a k e w)
      (1 - ∑ i, term a k i z) (Set.Icc L U) z := by
    intro z hz
    exact ((hasDerivAt_id z).sub (value_deriv a k e z (hL.trans_le hz.1))).hasDerivWithinAt
  have hb : ∀ z ∈ Set.Icc L U, ‖1 - ∑ i, term a k i z‖ ≤ q := by
    intro z hz
    obtain ⟨b1, b2⟩ := deriv_bounds a k L U q z hL hmin hmax hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc L U) hx hy
  simpa [Real.norm_eq_abs] using this

lemma clamp_lip (L U a b : ℝ) : |max L (min U a) - max L (min U b)| ≤ |a - b| := by
  have h1 : |max (min U a) L - max (min U b) L| ≤ |min U a - min U b| :=
    abs_max_sub_max_le_abs _ _ _
  have h2 : |min U a - min U b| ≤ max |U - U| |a - b| := abs_min_sub_min_le_max _ _ _ _
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h2
  rw [max_comm L, max_comm L]
  exact h1.trans h2

lemma step_mem (a k : Fin 4 → ℝ) (e L U x : ℝ) (hLU : L ≤ U) :
    step a k e L U x ∈ Set.Icc L U :=
  ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩

theorem sol350163 : ∀ (a k : Fin 4 → ℝ) (e L U q : ℝ), 0 < L → L ≤ U →
    0 ≤ q → q < 1 → value a k e L ≤ 0 → 0 ≤ value a k e U →
    1 - q ≤ (∑ i, min (term a k i L) (term a k i U)) →
    (∑ i, max (term a k i L) (term a k i U)) ≤ 1 + q →
    ∃ r ∈ Set.Icc L U, value a k e r = 0 ∧
      (∀ y ∈ Set.Icc L U, value a k e y = 0 → y = r) ∧
      ∀ x ∈ Set.Icc L U, ∀ n : ℕ,
        (step a k e L U)^[n] x ∈ Set.Icc L U ∧
        |(step a k e L U)^[n] x - r| ≤ q^n * |x-r| := by
  intro a k e L U q hL hLU hq0 hq1 hvL hvU hmin hmax
  have hcont : ContinuousOn (fun y => value a k e y) (Set.Icc L U) := fun z hz =>
    (value_deriv a k e z (hL.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hLU hcont ⟨hvL, hvU⟩
  simp only at hr0
  refine ⟨r, hr, hr0, ?_, ?_⟩
  · intro y hy hy0
    have := g_lip a k e L U q hL hmin hmax r y hr hy
    rw [hy0, hr0, sub_zero, sub_zero] at this
    have h3 : (1 - q) * |y - r| ≤ 0 := by linarith
    have h4 : |y - r| ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos (by linarith : (0:ℝ) < 1 - q) hc
      linarith
    have := abs_nonpos_iff.mp h4
    linarith
  · intro x hx n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨step_mem a k e L U _ hLU, ?_⟩
      set z := (step a k e L U)^[n] x
      have hrfix : step a k e L U r = r := by
        unfold step
        rw [hr0, sub_zero, min_eq_right hr.2, max_eq_right hr.1]
      calc |step a k e L U z - r| = |step a k e L U z - step a k e L U r| := by rw [hrfix]
        _ ≤ |(z - value a k e z) - (r - value a k e r)| := clamp_lip L U _ _
        _ ≤ q * |z - r| := g_lip a k e L U q hL hmin hmax r z hr ih1
        _ ≤ q * (q ^ n * |x - r|) := mul_le_mul_of_nonneg_left ih2 hq0
        _ = q ^ (n + 1) * |x - r| := by ring

end OMA.S_mo_350163

theorem OMA.solution : type_of% @OMA.S_mo_350163.main := OMA.S_mo_350163.sol350163
