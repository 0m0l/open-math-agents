import OMAStatements.S_oeis_a344388
import Mathlib

/-!
# A344388. Separating the recurrence and raw Lyapunov constants

Collaboration of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.

The normalized logarithms of the recurrence are eventually at least 0.055882660.
A polynomial correction of the logarithm of the one-norm bounds the expected
increment by 0.055882659 in every relevant direction. Stationarity cancels the
correction on a mesh, after an error tending uniformly to zero.

We approximate the Gaussian on [-7,7] by a polynomial, integrate the corrected
potential symbolically, and verify signs in 17 small-slope bands and one
reciprocal-slope band. All arithmetic checks are performed by the kernel.
-/


namespace A344388Transfer

open OMA.S_oeis_a344388 Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

noncomputable section

/-- The standard normal probability measure on `ℝ`. -/
abbrev γ : Measure ℝ := gaussianReal 0 1

/-- Log Euclidean amplification of `(cos θ, sin θ) ↦ (sin θ, c cos θ + sin θ)`. -/
def logNorm (θ c : ℝ) : ℝ :=
  Real.log (Real.sqrt (Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2))

/-- Midpoint angle of bin `i`. -/
def mid (N : ℕ) (i : Fin N) : ℝ :=
  (edge N i.val + edge N (i.val + 1)) / 2

/-! ### Part 1: Mesh geometry and exact bin partition -/

private lemma edge_zero (N : ℕ) : edge N 0 = -(Real.pi / 2) := by
  unfold edge; ring

private lemma edge_self {N : ℕ} (hN : 0 < N) : edge N N = Real.pi / 2 := by
  unfold edge
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [div_self hN0]; ring

private lemma edge_step (N j : ℕ) :
    edge N (j + 1) - edge N j = Real.pi / N := by
  unfold edge
  push_cast
  ring

private lemma mid_eq (N : ℕ) (i : Fin N) :
    mid N i = (((i.val : ℝ) + 1 / 2) / N - 1 / 2) * Real.pi := by
  unfold mid edge
  push_cast
  ring

private lemma mid_mem_Ioo {N : ℕ} (i : Fin N) :
    mid N i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hi1 : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [mid_eq]
  constructor
  · have h1 : (0 : ℝ) < ((i.val : ℝ) + 1 / 2) / N := by positivity
    nlinarith
  · have h2 : ((i.val : ℝ) + 1 / 2) / N < 1 := by
      rw [div_lt_one hN]; linarith
    nlinarith

private lemma edge_mem_Icc {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j ≤ N) :
    edge N j ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hj1 : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold edge
  constructor
  · have : (0 : ℝ) ≤ (j : ℝ) / N := div_nonneg hj0 hN'.le
    nlinarith
  · have : (j : ℝ) / N ≤ 1 := (div_le_one hN').mpr hj1
    nlinarith

private lemma abs_edge_sub_mid {N : ℕ} (i : Fin N) {j : ℕ}
    (hj : j = i.val ∨ j = i.val + 1) :
    |edge N j - mid N i| = Real.pi / (2 * N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  rcases hj with rfl | rfl
  · have heq : edge N i.val - mid N i = -(Real.pi / (2 * N)) := by
      unfold mid edge; push_cast; ring
    rw [heq, abs_neg, abs_of_pos hpos]
  · have heq : edge N (i.val + 1) - mid N i = Real.pi / (2 * N) := by
      unfold mid edge; push_cast; ring
    rw [heq, abs_of_pos hpos]

private lemma mid_ne_zero_of_even {N : ℕ} (heven : Even N) (i : Fin N) :
    mid N i ≠ 0 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (Fin.pos i).ne'
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  intro h0
  rw [mid_eq] at h0
  have h1 : ((i.val : ℝ) + 1 / 2) / N - 1 / 2 = 0 :=
    (mul_eq_zero.mp h0).resolve_right Real.pi_ne_zero
  have h2 : (2 * i.val + 1 : ℝ) = (N : ℝ) := by
    have : ((i.val : ℝ) + 1 / 2) / N = 1 / 2 := by linarith
    field_simp [hN] at this
    linarith
  have hnat : 2 * i.val + 1 = N := by exact_mod_cast h2
  rcases heven with ⟨m, hm⟩
  omega

private lemma slope_ne_zero_of_even {N : ℕ} (heven : Even N) (i : Fin N) :
    slope N i ≠ 0 := by
  change Real.tan (mid N i) ≠ 0
  have hm := mid_mem_Ioo i
  have h0 := mid_ne_zero_of_even heven i
  rw [Real.tan_eq_sin_div_cos]
  have hcos : Real.cos (mid N i) ≠ 0 := (Real.cos_pos_of_mem_Ioo hm).ne'
  have hsin : Real.sin (mid N i) ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hm.1, Real.pi_pos])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hm.2, Real.pi_pos])).ne'
  exact div_ne_zero hsin hcos

/-- Bin index for an angle `α ∈ (-π/2, π/2)`. -/
def binIdx (N : ℕ) (hN : 0 < N) (α : ℝ) : Fin N :=
  ⟨min (N - 1) ⌊(α / Real.pi + 1 / 2) * N⌋₊, by omega⟩

private lemma mem_Ico_binIdx {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    α ∈ Set.Ico (edge N (binIdx N hN α).val) (edge N ((binIdx N hN α).val + 1)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set u : ℝ := (α / Real.pi + 1 / 2) * N
  have hu0 : 0 < u := by
    have : 0 < α / Real.pi + 1 / 2 := by
      have h1 := div_lt_div_of_pos_right hα.1 hpi
      have h2 : -(Real.pi / 2) / Real.pi = -(1 / 2) := by field_simp [hpi.ne']
      linarith
    exact mul_pos this hN'
  have huN : u < N := by
    have : α / Real.pi + 1 / 2 < 1 := by
      have h1 := div_lt_div_of_pos_right hα.2 hpi
      have h2 : (Real.pi / 2) / Real.pi = 1 / 2 := by field_simp [hpi.ne']
      linarith
    calc u = (α / Real.pi + 1 / 2) * N := rfl
      _ < 1 * N := mul_lt_mul_of_pos_right this hN'
      _ = N := one_mul _
  have hfl_lt : ⌊u⌋₊ < N := by
    exact (Nat.floor_lt hu0.le).mpr huN
  have hmin : min (N - 1) ⌊u⌋₊ = ⌊u⌋₊ := Nat.min_eq_right (by omega)
  have hidx : (binIdx N hN α).val = ⌊u⌋₊ := hmin
  rw [hidx]
  have hle : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
  have hlt : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  unfold edge
  constructor
  · have h1 : (⌊u⌋₊ : ℝ) / N ≤ α / Real.pi + 1 / 2 := by
      rw [div_le_iff₀ hN']; exact hle
    have h2 : ((⌊u⌋₊ : ℝ) / N - 1 / 2) * Real.pi ≤ (α / Real.pi) * Real.pi := by
      nlinarith
    rwa [div_mul_cancel₀ _ hpi.ne'] at h2
  · have h1 : α / Real.pi + 1 / 2 < ((⌊u⌋₊ + 1 : ℕ) : ℝ) / N := by
      rw [lt_div_iff₀ hN']; push_cast; exact hlt
    have h2 : (α / Real.pi) * Real.pi < (((⌊u⌋₊ + 1 : ℕ) : ℝ) / N - 1 / 2) * Real.pi := by
      nlinarith
    rwa [div_mul_cancel₀ _ hpi.ne'] at h2

private lemma binIdx_eq_iff {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (j : Fin N) :
    binIdx N hN α = j ↔ α ∈ Set.Ico (edge N j.val) (edge N (j.val + 1)) := by
  constructor
  · rintro rfl; exact mem_Ico_binIdx hN hα
  · intro hj
    have hmem := mem_Ico_binIdx hN hα
    by_contra hne
    have hne' : (binIdx N hN α).val ≠ j.val := fun h => hne (Fin.ext h)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmono : ∀ a b : ℕ, a ≤ b → edge N a ≤ edge N b := by
      intro a b hab
      unfold edge
      have : (a : ℝ) / N ≤ (b : ℝ) / N := div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hN'.le
      nlinarith
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : edge N ((binIdx N hN α).val + 1) ≤ edge N j.val := hmono _ _ (by omega)
      linarith [hmem.2, hj.1]
    · have : edge N (j.val + 1) ≤ edge N (binIdx N hN α).val := hmono _ _ (by omega)
      linarith [hj.2, hmem.1]

private lemma abs_mid_binIdx_sub_le {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |mid N (binIdx N hN α) - α| ≤ Real.pi / (2 * N) := by
  have hmem := mem_Ico_binIdx hN hα
  have hstep := edge_step N (binIdx N hN α).val
  have hmid : mid N (binIdx N hN α) =
      (edge N (binIdx N hN α).val + edge N ((binIdx N hN α).val + 1)) / 2 := rfl
  have hhalf : Real.pi / (N : ℝ) = 2 * (Real.pi / (2 * N)) := by ring
  rw [abs_le]
  constructor <;> linarith [hmem.1, hmem.2, hstep, hmid, hhalf]

private lemma binIdx_measurable {N : ℕ} (hN : 0 < N) :
    Measurable (binIdx N hN) := by
  have h1 : Measurable (fun α : ℝ => min (N - 1) ⌊(α / Real.pi + 1 / 2) * (N : ℝ)⌋₊) :=
    measurable_const.min (Nat.measurable_floor.comp (((measurable_id.div_const _).add_const _).mul_const _))
  have h2 : Measurable (fun n : ℕ => if h : n < N then (⟨n, h⟩ : Fin N) else ⟨0, hN⟩) :=
    measurable_from_top
  have heq : binIdx N hN = (fun n : ℕ => if h : n < N then (⟨n, h⟩ : Fin N) else ⟨0, hN⟩) ∘
      (fun α : ℝ => min (N - 1) ⌊(α / Real.pi + 1 / 2) * (N : ℝ)⌋₊) := by
    funext α
    dsimp only [Function.comp_apply, binIdx]
    have hlt : min (N - 1) ⌊(α / Real.pi + 1 / 2) * (N : ℝ)⌋₊ < N := by omega
    rw [dif_pos hlt]
  rw [heq]
  exact h2.comp h1

/-- Express a bin-weighted sum as a Gaussian integral of the quantized function. -/
private lemma sum_binMass_mul_eq_integral {N : ℕ} (hN : 0 < N)
    (F : ℝ → ℝ) (hF : Measurable F) (h : Fin N → ℝ) :
    ∑ j : Fin N, binMass N j F * h j =
      ∫ c, h (binIdx N hN (Real.arctan (F c))) ∂γ := by
  let S : Fin N → Set ℝ := fun j =>
    {c : ℝ | Real.arctan (F c) ∈ Set.Ico (edge N j.val) (edge N (j.val + 1))}
  have hS_meas : ∀ j : Fin N, MeasurableSet (S j) := fun j =>
    measurableSet_Ico.preimage (Real.continuous_arctan.measurable.comp hF)
  have hpoint : ∀ c : ℝ,
      h (binIdx N hN (Real.arctan (F c))) =
        ∑ j : Fin N, (S j).indicator (fun _ => h j) c := by
    intro c
    have hα : Real.arctan (F c) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    let k := binIdx N hN (Real.arctan (F c))
    rw [Finset.sum_eq_single k]
    · have hmem : c ∈ S k := (binIdx_eq_iff hN hα k).mp rfl
      show h k = (S k).indicator (fun _ => h k) c
      rw [Set.indicator_of_mem hmem]
    · intro j _ hjk
      rw [Set.indicator_of_notMem]
      intro hc
      exact hjk ((binIdx_eq_iff hN hα j).mpr hc).symm
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (hS_meas j), smul_eq_mul]
    rfl
  · intro j _
    exact (integrable_const (h j)).indicator (hS_meas j)

/-- Quantized Gaussian variable `C_N = tan (mid N (binIdx N (arctan c)))`. -/
def cN (N : ℕ) (hN : 0 < N) (c : ℝ) : ℝ :=
  slope N (binIdx N hN (Real.arctan c))

private lemma amplification_eq_integral {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    amplification N θ = ∫ c, logNorm θ (cN N hN c) ∂γ :=
  sum_binMass_mul_eq_integral hN id measurable_id (fun j => logNorm θ (slope N j))

private lemma transition_sum_eq_integral {N : ℕ} (hN : 0 < N) (i : Fin N) (φ : Fin N → ℝ) :
    ∑ k : Fin N, transition N i k * φ k =
      ∫ c, φ (binIdx N hN (Real.arctan (1 + c / slope N i))) ∂γ := by
  have hF : Measurable (fun c : ℝ => 1 + c / slope N i) :=
    measurable_const.add (measurable_id.div_const _)
  exact sum_binMass_mul_eq_integral hN _ hF φ

/-! ### Part 2: Elementary norm bounds and half-angle cotangent bound -/

private lemma normSq_le (θ c : ℝ) :
    Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2 ≤ 2 + c ^ 2 := by
  have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : 0 ≤ Real.cos θ ^ 2 + (Real.cos θ - c * Real.sin θ) ^ 2 := by positivity
  nlinarith

private lemma logNorm_le (θ c : ℝ) :
    logNorm θ c ≤ Real.log (Real.sqrt (2 + c ^ 2)) := by
  unfold logNorm
  by_cases h0 : Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2 = 0
  · rw [h0, Real.sqrt_zero, Real.log_zero]
    have hge : (1 : ℝ) ≤ Real.sqrt (2 + c ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    exact Real.log_nonneg hge
  · have hpos : 0 < Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    exact Real.log_le_log (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (normSq_le θ c))

private lemma normSq_ge (θ c : ℝ) :
    c ^ 2 ≤ (Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2) * (2 + c ^ 2) := by
  set a := Real.sin θ
  set b := c * Real.cos θ + Real.sin θ
  set d := Real.cos θ
  set e := Real.cos θ - c * Real.sin θ
  have hdet : a * e - b * d = -c := by
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp only [a, b, d, e]
    linear_combination -c * hsc
  have hcs : (a * e - b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2) := by
    nlinarith [sq_nonneg (a * d + b * e)]
  have hde : d ^ 2 + e ^ 2 ≤ 2 + c ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp only [d, e]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hab : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  calc c ^ 2 = (a * e - b * d) ^ 2 := by rw [hdet]; ring
    _ ≤ (a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2) := hcs
    _ ≤ (a ^ 2 + b ^ 2) * (2 + c ^ 2) := mul_le_mul_of_nonneg_left hde hab

private lemma normSq_pos_of_ne_zero (θ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    0 < Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2 := by
  have h1 := normSq_ge θ c
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have h2 : 0 < 2 + c ^ 2 := by positivity
  by_contra hle
  have hle' := not_lt.mp hle
  nlinarith

private lemma logNorm_ge (θ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Real.log |c| - Real.log (Real.sqrt (2 + c ^ 2)) ≤ logNorm θ c := by
  unfold logNorm
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have h2pos : 0 < Real.sqrt (2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm : 0 < Real.sqrt (Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2) :=
    Real.sqrt_pos.mpr (normSq_pos_of_ne_zero θ hc)
  rw [sub_le_iff_le_add, ← Real.log_mul hnorm.ne' h2pos.ne']
  apply Real.log_le_log hcpos
  rw [← Real.sqrt_mul (by positivity)]
  rw [Real.le_sqrt hcpos.le (by positivity), sq_abs]
  exact normSq_ge θ c

private lemma half_angle_cot_bound {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    Real.tan (Real.pi / 2 - (Real.pi / 2 - α) / 2) ≤ 1 + 2 * Real.tan α := by
  set d := Real.pi / 2 - α
  have hd0 : 0 < d := by dsimp only [d]; linarith
  have hd1 : d ≤ Real.pi / 2 := by dsimp only [d]; linarith
  have hsin_d2 : 0 < Real.sin (d / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_d2 : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_d : 0 < Real.sin d :=
    Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
  have hcos_α : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have htan_eq : Real.tan (Real.pi / 2 - d / 2) = (1 + Real.sin α) / Real.cos α := by
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    have hs2 : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
      have := Real.sin_two_mul (d / 2); rwa [mul_div_cancel₀ _ (by norm_num)] at this
    have hc2 : Real.cos d = 2 * Real.cos (d / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (d / 2); rwa [mul_div_cancel₀ _ (by norm_num)] at this
    have hcos_eq : Real.cos d = Real.sin α := by
      dsimp only [d]; exact Real.cos_pi_div_two_sub α
    have hsin_eq : Real.sin d = Real.cos α := by
      dsimp only [d]; exact Real.sin_pi_div_two_sub α
    rw [← hsin_eq, ← hcos_eq, hs2, hc2]
    field_simp [hsin_d2.ne', hcos_d2.ne']
    ring
  rw [htan_eq, Real.tan_eq_sin_div_cos]
  have hsin_α_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have h1 : 1 ≤ Real.cos α + Real.sin α := by
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith [mul_nonneg hcos_α.le hsin_α_nn]
  rw [div_le_iff₀ hcos_α]
  have hdiv : 2 * (Real.sin α / Real.cos α) * Real.cos α = 2 * Real.sin α := by
    field_simp [hcos_α.ne']
  linarith [h1, hdiv]

/-- Uniform bound `|C_N(c)| ≤ 1 + 2 * |c|` for every even `N ≥ 2`. -/
private lemma abs_cN_le {N : ℕ} (hN : 0 < N) (heven : Even N) (c : ℝ) :
    |cN N hN c| ≤ 1 + 2 * |c| := by
  rcases heven with ⟨M, hNM⟩
  have hMpos : 0 < M := by omega
  set α := Real.arctan c
  have hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan c, Real.arctan_lt_pi_div_two c⟩
  set k := binIdx N hN α
  have hk := mem_Ico_binIdx hN hα
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have htanα : Real.tan α = c := Real.tan_arctan c
  have hedgeM : edge N M = 0 := by
    unfold edge
    have : (N : ℝ) = 2 * (M : ℝ) := by exact_mod_cast (by omega : N = 2 * M)
    rw [this]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    field_simp [hM0]
    ring
  by_cases hc0 : 0 ≤ c
  · have hα0 : 0 ≤ α := Real.arctan_nonneg.mpr hc0
    have hkM : M ≤ k.val := by
      by_contra hlt
      have hk1 : k.val + 1 ≤ M := by omega
      have hle : edge N (k.val + 1) ≤ edge N M := by
        unfold edge
        have : ((k.val + 1 : ℕ) : ℝ) / N ≤ (M : ℝ) / N :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hk1) hN'.le
        nlinarith
      linarith [hk.2, hedgeM]
    have hm0 : 0 ≤ mid N k := by
      rw [mid_eq]
      have h1 : (M : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hkM
      have h2 : (N : ℝ) = 2 * (M : ℝ) := by exact_mod_cast (by omega : N = 2 * M)
      have : 1 / 2 ≤ ((k.val : ℝ) + 1 / 2) / N := by
        rw [le_div_iff₀ hN']; linarith
      nlinarith
    have hm_le : mid N k ≤ Real.pi / 2 - (Real.pi / 2 - α) / 2 := by
      have h1 : Real.pi / 2 - α ≤ Real.pi / 2 - edge N k.val := by linarith [hk.1]
      have h2 : Real.pi / 2 - edge N k.val = ((N - k.val : ℕ) : ℝ) / N * Real.pi := by
        unfold edge
        rw [Nat.cast_sub k.isLt.le]
        field_simp [hN'.ne']
        ring
      have h3 : Real.pi / 2 - mid N k = (((N - k.val : ℕ) : ℝ) - 1 / 2) / N * Real.pi := by
        rw [mid_eq, Nat.cast_sub k.isLt.le]
        field_simp [hN'.ne']
        ring
      have h4 : (1 : ℝ) ≤ ((N - k.val : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ N - k.val by omega)
      have h5 : ((N - k.val : ℕ) : ℝ) / 2 ≤ ((N - k.val : ℕ) : ℝ) - 1 / 2 := by linarith
      have h6 : (Real.pi / 2 - edge N k.val) / 2 ≤ Real.pi / 2 - mid N k := by
        rw [h2, h3]
        have hle' : (((N - k.val : ℕ) : ℝ) / 2) / N * Real.pi ≤
            (((N - k.val : ℕ) : ℝ) - 1 / 2) / N * Real.pi := by
          gcongr
        have heq' : (((N - k.val : ℕ) : ℝ) / 2) / N * Real.pi =
            ((N - k.val : ℕ) : ℝ) / N * Real.pi / 2 := by ring
        linarith
      linarith
    have hm_lt : mid N k < Real.pi / 2 := (mid_mem_Ioo k).2
    have htan_nn : 0 ≤ Real.tan (mid N k) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hm0 hm_lt.le
    change |Real.tan (mid N k)| ≤ 1 + 2 * |c|
    rw [abs_of_nonneg htan_nn, abs_of_nonneg hc0]
    have hmono : Real.tan (mid N k) ≤ Real.tan (Real.pi / 2 - (Real.pi / 2 - α) / 2) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], hm_lt⟩
        ⟨by linarith [Real.pi_pos, hα.1], by linarith [hα.2]⟩
        hm_le
    have hcot := half_angle_cot_bound hα0 hα.2
    rw [htanα] at hcot
    exact hmono.trans hcot
  · have hc0' : c < 0 := lt_of_not_ge hc0
    have hα0 : α < 0 := by
      have : Real.arctan c < Real.arctan 0 := Real.arctan_strictMono hc0'
      rwa [Real.arctan_zero] at this
    have hkM : k.val < M := by
      by_contra hge
      have hle : edge N M ≤ edge N k.val := by
        unfold edge
        have : (M : ℝ) / N ≤ (k.val : ℝ) / N :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hN'.le
        nlinarith
      linarith [hk.1, hedgeM]
    have hm0 : mid N k ≤ 0 := by
      rw [mid_eq]
      have h1 : (k.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hkM
      have h2 : (N : ℝ) = 2 * (M : ℝ) := by exact_mod_cast (by omega : N = 2 * M)
      have : ((k.val : ℝ) + 1 / 2) / N ≤ 1 / 2 := by
        rw [div_le_iff₀ hN']; linarith
      nlinarith
    have hnegm_le : -mid N k ≤ Real.pi / 2 - (Real.pi / 2 - (-α)) / 2 := by
      have h1 : α + Real.pi / 2 ≤ edge N (k.val + 1) + Real.pi / 2 := by linarith [hk.2]
      have h2 : edge N (k.val + 1) + Real.pi / 2 = ((k.val : ℝ) + 1) / N * Real.pi := by
        unfold edge; push_cast; field_simp [hN'.ne']; ring
      have h3 : mid N k + Real.pi / 2 = ((k.val : ℝ) + 1 / 2) / N * Real.pi := by
        rw [mid_eq]; field_simp [hN'.ne']; ring
      have h4 : ((k.val : ℝ) + 1) / 2 ≤ (k.val : ℝ) + 1 / 2 := by
        have : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
        linarith
      have h5 : (edge N (k.val + 1) + Real.pi / 2) / 2 ≤ mid N k + Real.pi / 2 := by
        rw [h2, h3]
        have hle' : (((k.val : ℝ) + 1) / 2) / N * Real.pi ≤
            ((k.val : ℝ) + 1 / 2) / N * Real.pi := by
          gcongr
        have heq' : (((k.val : ℝ) + 1) / 2) / N * Real.pi =
            ((k.val : ℝ) + 1) / N * Real.pi / 2 := by ring
        linarith
      linarith
    have hnegm_lt : -mid N k < Real.pi / 2 := by linarith [(mid_mem_Ioo k).1]
    have htan_nn : 0 ≤ Real.tan (-mid N k) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) hnegm_lt.le
    change |Real.tan (mid N k)| ≤ 1 + 2 * |c|
    rw [← abs_neg, ← Real.tan_neg, abs_of_nonneg htan_nn, abs_of_neg hc0']
    have hmono : Real.tan (-mid N k) ≤ Real.tan (Real.pi / 2 - (Real.pi / 2 - (-α)) / 2) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], hnegm_lt⟩
        ⟨by linarith [Real.pi_pos, hα.2], by linarith [hα.1]⟩
        hnegm_le
    have hcot := half_angle_cot_bound (by linarith : 0 ≤ -α) (by linarith [hα.1] : -α < Real.pi / 2)
    rw [Real.tan_neg, htanα] at hcot
    exact hmono.trans hcot

/-! ### Part 3: Gaussian integrability of majorants -/

private lemma gaussianPDFReal_le_one (c : ℝ) :
    gaussianPDFReal 0 1 c ≤ 1 := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have h1 : Real.exp (-c ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg c])
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have h3 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h3
    _ ≤ 1 := by linarith

private def gaussianPDFNN (c : ℝ) : NNReal :=
  ⟨gaussianPDFReal 0 1 c, gaussianPDFReal_nonneg 0 1 c⟩

private lemma gaussianPDF_eq_coe_nn (c : ℝ) :
    gaussianPDF 0 1 c = (gaussianPDFNN c : ENNReal) := by
  rw [gaussianPDF_def]
  dsimp only
  rw [ENNReal.ofReal_eq_coe_nnreal (gaussianPDFReal_nonneg 0 1 c)]
  rfl

private lemma measurable_gaussianPDFNN : Measurable gaussianPDFNN :=
  (measurable_gaussianPDFReal 0 1).subtype_mk

private lemma γ_eq_withDensity_nn :
    γ = volume.withDensity (fun c => (gaussianPDFNN c : ENNReal)) := by
  have h : γ = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [h]
  congr 1
  funext c
  exact gaussianPDF_eq_coe_nn c

private lemma integrable_abs_gaussian : Integrable (fun c : ℝ => |c|) γ := by
  exact ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs

private lemma integrable_upper_log :
    Integrable (fun c : ℝ => Real.log (Real.sqrt (2 + (1 + 2 * |c|) ^ 2))) γ := by
  have hdom : Integrable (fun c : ℝ => 2 + 2 * |c|) γ :=
    (integrable_const 2).add (integrable_abs_gaussian.const_mul 2)
  refine hdom.mono' ?_ ?_
  · exact (Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
      (measurable_const.add ((measurable_const.add (measurable_const.mul measurable_abs)).pow_const 2)))).aestronglyMeasurable
  · filter_upwards with c
    have hge1 : (1 : ℝ) ≤ Real.sqrt (2 + (1 + 2 * |c|) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [abs_nonneg c]
    have hlog_nn : 0 ≤ Real.log (Real.sqrt (2 + (1 + 2 * |c|) ^ 2)) := Real.log_nonneg hge1
    rw [Real.norm_of_nonneg hlog_nn]
    have hsq : Real.sqrt (2 + (1 + 2 * |c|) ^ 2) ≤ 2 + 2 * |c| := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith [abs_nonneg c], by nlinarith [abs_nonneg c]⟩
    exact (Real.log_le_self (by positivity)).trans hsq

private lemma integrable_log_sqrt_two_add_sq :
    Integrable (fun c : ℝ => Real.log (Real.sqrt (2 + c ^ 2))) γ := by
  refine integrable_upper_log.mono' ?_ ?_
  · exact (Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (measurable_id.pow_const 2)))).aestronglyMeasurable
  · filter_upwards with c
    have hge1 : (1 : ℝ) ≤ Real.sqrt (2 + c ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hge1)]
    apply Real.log_le_log (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    nlinarith [abs_nonneg c, sq_abs c]

private lemma integrable_abs_log_abs_gaussian :
    Integrable (fun c : ℝ => |Real.log (|c|)|) γ := by
  have h1 : Integrable (fun c : ℝ => (Set.Ioo (-1 : ℝ) 1).indicator (fun c => |Real.log (|c|)|) c) γ := by
    rw [γ_eq_withDensity_nn, integrable_withDensity_iff_integrable_smul₀ measurable_gaussianPDFNN.aemeasurable]
    have hg : IntegrableOn Real.log (Set.Ioo (-1 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
        intervalIntegral.intervalIntegrable_log'
    have hdom : Integrable ((Set.Ioo (-1 : ℝ) 1).indicator (fun x => |Real.log x|)) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hg.abs
    refine hdom.mono' ?_ ?_
    · exact ((measurable_gaussianPDFReal 0 1).aestronglyMeasurable.mul
        ((Real.measurable_log.comp measurable_abs).abs.indicator measurableSet_Ioo).aestronglyMeasurable)
    · filter_upwards with c
      change ‖gaussianPDFReal 0 1 c * (Set.Ioo (-1 : ℝ) 1).indicator (fun x => |Real.log (|x|)|) c‖ ≤ _
      by_cases hmem : c ∈ Set.Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (abs_nonneg _))]
        rw [Real.log_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (gaussianPDFReal_le_one c)
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero, norm_zero]
  have h2 : Integrable (fun c : ℝ => (Set.Ioo (-1 : ℝ) 1)ᶜ.indicator (fun c => |Real.log (|c|)|) c) γ := by
    refine integrable_abs_gaussian.mono' ?_ ?_
    · exact ((Real.measurable_log.comp measurable_abs).abs.indicator measurableSet_Ioo.compl).aestronglyMeasurable
    · filter_upwards with c
      by_cases hmem : c ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ
      · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (abs_nonneg _)]
        have hca1 : 1 ≤ |c| := by
          rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or] at hmem
          rcases hmem with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        rw [abs_of_nonneg (Real.log_nonneg hca1)]
        exact Real.log_le_self (by linarith)
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact abs_nonneg c
  have hsum := h1.add h2
  refine hsum.congr (Filter.Eventually.of_forall fun c => ?_)
  dsimp only [Pi.add_apply]
  by_cases hc : c ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hc]

private lemma ae_ne_zero_gaussian : ∀ᵐ c ∂γ, c ≠ 0 := by
  have h0 : γ ({0} : Set ℝ) = 0 := by
    have hac : γ ≪ volume := by
      rw [γ_eq_withDensity_nn]
      exact withDensity_absolutelyContinuous volume _
    exact hac (measure_singleton (0 : ℝ))
  rw [ae_iff]
  simpa using h0

private lemma measurable_logNorm (θ : ℝ) : Measurable (fun c => logNorm θ c) :=
  Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
    (measurable_const.add (((measurable_id.mul_const (Real.cos θ)).add_const (Real.sin θ)).pow_const 2)))

private lemma integrable_logNorm (θ : ℝ) : Integrable (fun c => logNorm θ c) γ := by
  refine (integrable_abs_log_abs_gaussian.add integrable_log_sqrt_two_add_sq).mono'
    (measurable_logNorm θ).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_gaussian] with c hc
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.add_apply]
  have hup := logNorm_le θ c
  have hlo := logNorm_ge θ hc
  have h1' : 0 ≤ |Real.log (|c|)| := abs_nonneg _
  have h2' : -|Real.log (|c|)| ≤ Real.log |c| := neg_abs_le _
  have h3' : 0 ≤ Real.log (Real.sqrt (2 + c ^ 2)) :=
    Real.log_nonneg (by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith)
  constructor <;> linarith

private lemma continuousAt_logNorm_snd (θ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ContinuousAt (fun t => logNorm t c) θ := by
  have hpos : 0 < Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2 :=
    normSq_pos_of_ne_zero θ hc
  have hinner : ContinuousAt (fun t => Real.sin t ^ 2 + (c * Real.cos t + Real.sin t) ^ 2) θ :=
    (Real.continuous_sin.pow 2).continuousAt.add
      (((continuous_const.mul Real.continuous_cos).add Real.continuous_sin).pow 2).continuousAt
  exact (hinner.sqrt).log (Real.sqrt_pos.mpr hpos).ne'

private lemma continuousAt_logNorm_prod (θ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => logNorm p.1 p.2) (θ, c) := by
  have hpos : 0 < Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2 :=
    normSq_pos_of_ne_zero θ hc
  have hinner : ContinuousAt (fun p : ℝ × ℝ => Real.sin p.1 ^ 2 + (p.2 * Real.cos p.1 + Real.sin p.1) ^ 2) (θ, c) :=
    ((Real.continuous_sin.comp continuous_fst).pow 2).continuousAt.add
      (((continuous_snd.mul (Real.continuous_cos.comp continuous_fst)).add
        (Real.continuous_sin.comp continuous_fst)).pow 2).continuousAt
  exact (hinner.sqrt).log (Real.sqrt_pos.mpr hpos).ne'


private lemma tendsto_logN (x y : ℕ → ℝ) (θ c : ℝ) (hc : c ≠ 0)
    (hx : Tendsto x atTop (𝓝 θ)) (hy : Tendsto y atTop (𝓝 c)) :
    Tendsto (fun k => logNorm (x k) (y k)) atTop (𝓝 (logNorm θ c)) := by
  have hp := normSq_pos_of_ne_zero θ hc
  have hs := Real.continuous_sin.continuousAt.tendsto.comp hx
  have hco := Real.continuous_cos.continuousAt.tendsto.comp hx
  have hv := (hs.pow 2).add (((hy.mul hco).add hs).pow 2)
  have he := hv.sqrt.log (Real.sqrt_pos.mpr hp).ne'
  simpa only [logNorm, Function.comp_def] using he

set_option maxHeartbeats 600000 in

private lemma lean_pos_limit (N' : ℕ → ℕ) (hN'_pos : ∀ k, 0 < N' k) (hN'_even : ∀ k, Even (N' k))
    (θmid θend : ℕ → ℝ) (θ : ℝ)
    (hθmid_lim : Tendsto θmid atTop (𝓝 θ)) (hθend_lim : Tendsto θend atTop (𝓝 θ))
    (hstep_zero : Tendsto (fun k => Real.pi / (2 * (N' k : ℝ))) atTop (𝓝 0))
    (hq : ∀ k, Integrable (fun c => logNorm (θend k) (cN (N' k) (hN'_pos k) c)) γ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      amplification (N' k) (θend k) ≤ (∫ c, logNorm (θmid k) c ∂γ) + ε := by
  let pos : ℕ → ℝ → ℝ := fun k c =>
    max 0 (logNorm (θend k) (cN (N' k) (hN'_pos k) c) - logNorm (θmid k) c)
  let U : ℝ → ℝ := fun c =>
    Real.log (Real.sqrt (2 + (1 + 2 * |c|) ^ 2)) +
      |Real.log (|c|)| + Real.log (Real.sqrt (2 + c ^ 2))
  have hU : Integrable U γ :=
    (integrable_upper_log.add integrable_abs_log_abs_gaussian).add integrable_log_sqrt_two_add_sq
  have dom (k : ℕ) : ∀ᵐ c ∂γ, ‖pos k c‖ ≤ U c := by
    filter_upwards [ae_ne_zero_gaussian] with c hc
    have hu : logNorm (θend k) (cN (N' k) (hN'_pos k) c) ≤
        Real.log (Real.sqrt (2 + (1 + 2 * |c|) ^ 2)) := by
      refine (logNorm_le _ _).trans ?_
      apply Real.log_le_log (Real.sqrt_pos.mpr (by positivity))
      apply Real.sqrt_le_sqrt
      have hab := abs_cN_le (hN'_pos k) (hN'_even k) c
      rw [← sq_abs (cN (N' k) (hN'_pos k) c)]
      gcongr
    have h1 : 0 ≤ Real.log (Real.sqrt (2 + (1 + 2 * |c|) ^ 2)) :=
      Real.log_nonneg (by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith)
    have h2 : 0 ≤ Real.log (Real.sqrt (2 + c ^ 2)) :=
      Real.log_nonneg (by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith)
    rw [Real.norm_of_nonneg (show 0 ≤ pos k c from le_max_left _ _)]
    dsimp only [U,pos]
    apply max_le
    · positivity
    · linarith [logNorm_ge (θmid k) hc, neg_le_abs (Real.log |c|)]
  have hp (k : ℕ) : Integrable (pos k) γ := by
    refine hU.mono' ?_ (dom k)
    have hq' := (hq k).aestronglyMeasurable.aemeasurable
    have hm := (measurable_logNorm (θmid k)).aemeasurable (μ := γ)
    exact (aemeasurable_const.max (hq'.sub hm)).aestronglyMeasurable
  have lim : ∀ᵐ c ∂γ, Tendsto (fun k => pos k c) atTop (𝓝 0) := by
    filter_upwards [ae_ne_zero_gaussian] with c hc
    have ha : Real.arctan c ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) :=
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have he : Tendsto (fun k => mid (N' k) (binIdx (N' k) (hN'_pos k) (Real.arctan c)))
        atTop (𝓝 (Real.arctan c)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun k => dist_nonneg)
        (fun k => by rw [Real.dist_eq]; exact abs_mid_binIdx_sub_le (hN'_pos k) ha)
        hstep_zero
    have hcN : Tendsto (fun k => cN (N' k) (hN'_pos k) c) atTop (𝓝 c) := by
      have ht := (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo ha).ne').tendsto.comp he
      rw [Real.tan_arctan] at ht
      exact ht
    have h₁ : Tendsto (fun k => logNorm (θend k) (cN (N' k) (hN'_pos k) c))
        atTop (𝓝 (logNorm θ c)) :=
      tendsto_logN _ _ θ c hc hθend_lim hcN
    have h₂ : Tendsto (fun k => logNorm (θmid k) c) atTop (𝓝 (logNorm θ c)) :=
      tendsto_logN θmid (fun _ => c) θ c hc hθmid_lim tendsto_const_nhds
    simpa only [pos,sub_self,max_self] using
      (tendsto_const_nhds (x := (0:ℝ))).max (h₁.sub h₂)
  have he := tendsto_integral_of_dominated_convergence (F := pos)
    (f := fun _ => (0:ℝ)) U (fun k => (hp k).aestronglyMeasurable) hU dom lim
  rw [integral_zero] at he
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with k hk
  rw [amplification_eq_integral (hN'_pos k)]
  refine le_trans ?_ (add_le_add_right (show (∫ c, pos k c ∂γ) ≤ ε from le_of_lt hk) _)
  rw [← integral_add (integrable_logNorm (θmid k)) (hp k)]
  refine integral_mono (hq k) ((integrable_logNorm _).add (hp k)) ?_
  intro c
  simp only [pos]
  exact sub_le_iff_le_add'.mp (le_max_right _ _)

/- Dominated convergence for just the positive part of the change in log amplification.
The other term is handled by uniform continuity of the projective potential. -/
set_option maxHeartbeats 1500000 in
theorem continuum_to_discrete (B : ℝ) (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (_hf_end : f (-(Real.pi / 2)) = f (Real.pi / 2))
    (hbound : ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), θ ≠ 0 →
      (∫ c, logNorm θ c ∂γ) + (∫ c, f (Real.arctan (1 + c / Real.tan θ)) ∂γ) - f θ ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let N := 2 ^ (n + 5)
      ∃ φ : Fin N → ℝ, ∀ i : Fin N, ∀ j : ℕ, (j = i.val ∨ j = i.val + 1) →
        amplification N (edge N j) + (∑ k : Fin N, transition N i k * φ k) - φ i ≤ B + ε := by
  intro ε hε
  -- Bound |f| on [-π/2, π/2]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), |f x| ≤ M := by
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    exact ⟨max M0 0, le_max_right _ _, fun x hx =>
      le_trans (by simpa only [Real.norm_eq_abs] using hM0 x hx) (le_max_left _ _)⟩
  -- Proof by contradiction: extract a sequence of bad rows along strictly increasing n_k
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  -- Build strictly increasing sequence ns : ℕ → ℕ of failing mesh indices
  have hex : ∀ m : ℕ, ∃ n ≥ m, let N := 2 ^ (n + 5)
      ∃ (i : Fin N) (j : ℕ), (j = i.val ∨ j = i.val + 1) ∧
        B + ε < amplification N (edge N j) +
          (∑ k : Fin N, transition N i k * f (mid N k)) - f (mid N i) := by
    intro m
    by_contra hm
    apply hnot
    refine ⟨m, fun n hnm => ⟨fun i => f (mid (2 ^ (n + 5)) i), fun i j hj => ?_⟩⟩
    exact not_lt.mp fun hlt => hm ⟨n, hnm, i, j, hj, hlt⟩
  let nextN : ℕ → ℕ := fun m => Classical.choose (hex m)
  let ns : ℕ → ℕ := Nat.rec (nextN 0) (fun _ prev => nextN (prev + 1))
  have hns_strict : StrictMono ns := strictMono_nat_of_lt_succ fun k => by
    have hge : ns k + 1 ≤ nextN (ns k + 1) := (Classical.choose_spec (hex (ns k + 1))).1
    exact Nat.lt_of_succ_le hge
  have hns_spec : ∀ k : ℕ, let N := 2 ^ (ns k + 5)
      ∃ (i : Fin N) (j : ℕ), (j = i.val ∨ j = i.val + 1) ∧
        B + ε < amplification N (edge N j) +
          (∑ r : Fin N, transition N i r * f (mid N r)) - f (mid N i) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (ns k + 1))).2
  choose is js hjs hbad using hns_spec
  let Ns : ℕ → ℕ := fun k => 2 ^ (ns k + 5)
  have hNs_pos : ∀ k, 0 < Ns k := fun k => by positivity
  have hNs_even : ∀ k, Even (Ns k) := fun k => by
    refine ⟨2 ^ (ns k + 4), ?_⟩
    dsimp only [Ns]
    rw [show ns k + 5 = (ns k + 4) + 1 by omega, pow_succ]
    ring
  have hNs_top : Tendsto (fun k => (Ns k : ℝ)) atTop atTop := by
    have h1 : Tendsto ns atTop atTop := hns_strict.tendsto_atTop
    have h2 : Tendsto (fun k => ns k + 5) atTop atTop := (tendsto_add_atTop_nat 5).comp h1
    have h3 : Tendsto (fun k => (2 : ℝ) ^ (ns k + 5)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp h2
    simpa [Ns] using h3
  -- Extract a convergent subsequence of midpoints θ_k = mid (Ns k) (is k) ∈ [-π/2, π/2]
  have hθ_mem : ∀ k, mid (Ns k) (is k) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun k => Set.Ioo_subset_Icc_self (mid_mem_Ioo (is k))
  obtain ⟨θ, hθ_mem', sub, hsub_strict, hθ_lim⟩ :=
    isCompact_Icc.tendsto_subseq hθ_mem
  -- Shorthand along the convergent subsequence
  let N' : ℕ → ℕ := fun k => Ns (sub k)
  let i' : (k : ℕ) → Fin (N' k) := fun k => is (sub k)
  let j' : ℕ → ℕ := fun k => js (sub k)
  let θmid : ℕ → ℝ := fun k => mid (N' k) (i' k)
  let θend : ℕ → ℝ := fun k => edge (N' k) (j' k)
  have hN'_pos : ∀ k, 0 < N' k := fun k => hNs_pos (sub k)
  have hN'_even : ∀ k, Even (N' k) := fun k => hNs_even (sub k)
  have hN'_top : Tendsto (fun k => (N' k : ℝ)) atTop atTop := hNs_top.comp hsub_strict.tendsto_atTop
  have hstep_zero : Tendsto (fun k => Real.pi / (2 * (N' k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hN'_top)
  have hθmid_lim : Tendsto θmid atTop (𝓝 θ) := hθ_lim
  have hθend_lim : Tendsto θend atTop (𝓝 θ) := by
    have hdiff : Tendsto (fun k => θend k - θmid k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hstep_zero
      rw [Real.norm_eq_abs, abs_edge_sub_mid (i' k) (hjs (sub k))]
    simpa using hdiff.add hθmid_lim
  have hhfun_parts : ∀ k,
      Integrable (fun c => logNorm (θend k) (cN (N' k) (hN'_pos k) c)) γ ∧
      Integrable (fun c => f (mid (N' k) (binIdx (N' k) (hN'_pos k) (Real.arctan (1 + c / slope (N' k) (i' k)))))) γ := by
    intro k
    constructor
    · have hmeas : Measurable (fun c => logNorm (θend k) (cN (N' k) (hN'_pos k) c)) :=
        (measurable_of_finite (fun r : Fin (N' k) => logNorm (θend k) (slope (N' k) r))).comp
          ((binIdx_measurable (hN'_pos k)).comp Real.continuous_arctan.measurable)
      obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ r : Fin (N' k), |logNorm (θend k) (slope (N' k) r)| ≤ C :=
        ⟨Finset.univ.sup' ⟨⟨0, hN'_pos k⟩, Finset.mem_univ _⟩ (fun r => |logNorm (θend k) (slope (N' k) r)|),
          fun r => Finset.le_sup' (fun r => |logNorm (θend k) (slope (N' k) r)|) (Finset.mem_univ r)⟩
      exact (integrable_const C).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun c => by rw [Real.norm_eq_abs]; exact hC _)
    · have hmeas : Measurable (fun c =>
          f (mid (N' k) (binIdx (N' k) (hN'_pos k) (Real.arctan (1 + c / slope (N' k) (i' k)))))) :=
        (measurable_of_finite (fun r : Fin (N' k) => f (mid (N' k) r))).comp
          ((binIdx_measurable (hN'_pos k)).comp
            (Real.continuous_arctan.measurable.comp (measurable_const.add (measurable_id.div_const _))))
      exact (integrable_const M).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs]; exact hM.2 _ (Set.Ioo_subset_Icc_self (mid_mem_Ioo _)))

  have he := lean_pos_limit N' hN'_pos hN'_even θmid θend θ hθmid_lim hθend_lim
    hstep_zero (fun k => (hhfun_parts k).1) (ε/2) (by positivity)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont) (ε/2) (by positivity)
  obtain ⟨k,hlog,hstep⟩ := (he.and (hstep_zero.eventually (gt_mem_nhds hδ))).exists
  let a := fun c : ℝ => Real.arctan (1 + c / slope (N' k) (i' k))
  have ha (c : ℝ) : a c ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
  have hi : Integrable (fun c => f (a c)) γ := by
    have hac : Continuous a := by unfold a; fun_prop
    refine (integrable_const M).mono'
      (hf_cont.comp_continuous hac (fun c => Set.Ioo_subset_Icc_self (ha c))).aestronglyMeasurable ?_
    exact ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hM.2 _ (Set.Ioo_subset_Icc_self (ha c))
  have htr : (∑ r : Fin (N' k), transition (N' k) (i' k) r * f (mid (N' k) r))
      ≤ (∫ c, f (a c) ∂γ) + ε/2 := by
    rw [transition_sum_eq_integral (hN'_pos k) (i' k) (fun r => f (mid (N' k) r))]
    have hcomp (c : ℝ) : f (mid (N' k) (binIdx (N' k) (hN'_pos k) (a c))) ≤ f (a c) + ε/2 := by
      have H := hu _ (Set.Ioo_subset_Icc_self (mid_mem_Ioo (binIdx (N' k) (hN'_pos k) (a c))))
        _ (Set.Ioo_subset_Icc_self (ha c)) (by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_mid_binIdx_sub_le (hN'_pos k) (ha c)) hstep)
      rw [Real.dist_eq,abs_lt] at H
      linarith only [H.2]
    have hh := integral_mono (hhfun_parts k).2 (hi.add (integrable_const (ε/2))) hcomp
    simpa only [Pi.add_apply, integral_add hi (integrable_const (ε/2)), integral_const,
      probReal_univ,one_smul] using hh
  have hb := hbound (θmid k) (mid_mem_Ioo _) (mid_ne_zero_of_even (hN'_even k) _)
  have hd : B + ε < amplification (N' k) (θend k) +
      (∑ r : Fin (N' k), transition (N' k) (i' k) r * f (mid (N' k) r)) - f (θmid k) :=
    hbad (sub k)
  change (∫ c, logNorm (θmid k) c ∂γ) + (∫ c, f (a c) ∂γ) - f (θmid k) ≤ B at hb
  linarith only [hd,hb,hlog,htr]
end

end A344388Transfer


/-! Folding by d6d80914 and polar conversion by 4e1cd5b1. -/


namespace LyapPotential
open MeasureTheory ProbabilityTheory Real
noncomputable section

def V (P : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.log (|x| + |y|) + P ((|x| - |y|) / (|x| + |y|))

def f (P : ℝ → ℝ) (θ : ℝ) : ℝ := V P (Real.cos θ) (Real.sin θ)

def R (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ c : ℝ, (V P t (t + c) - V P 1 t) ∂gaussianReal 0 1


lemma scale_V (P : ℝ → ℝ) (x y a : ℝ) (ha : a ≠ 0) (hxy : 0 < |x| + |y|) :
    V P (a*x) (a*y) = Real.log |a| + V P x y := by
  unfold V
  rw [abs_mul, abs_mul, ← mul_add, ← mul_sub, Real.log_mul (abs_ne_zero.mpr ha) hxy.ne',
      mul_div_mul_left _ _ (abs_ne_zero.mpr ha), add_assoc]

lemma polar (P : ℝ → ℝ) (x y : ℝ) (hx : x ≠ 0) :
    V P x y = Real.log (Real.sqrt (x^2 + y^2)) + f P (Real.arctan (y/x)) := by
  let r := Real.sqrt (1 + (y/x)^2)
  have hr : 0 < r := by unfold r; positivity
  have hc : Real.cos (Real.arctan (y/x)) = 1/r := Real.cos_arctan _
  have hs : Real.sin (Real.arctan (y/x)) = (y/x)/r := Real.sin_arctan _
  have h : (x*r)^2 = x^2+y^2 := by
    rw [mul_pow, show r^2 = 1+(y/x)^2 from Real.sq_sqrt (by positivity)]
    field_simp
  unfold f
  rw [← h,Real.sqrt_sq_eq_abs,hc,hs,
      ← scale_V P (1/r) ((y/x)/r) (x*r) (mul_ne_zero hx hr.ne') (by positivity),
      show x*r*(1/r)=x by field_simp,show x*r*(y/x/r)=y by field_simp]

theorem f_continuous (P : ℝ → ℝ) (hp : Continuous P) : Continuous (f P) := by
  have h (x : ℝ) : |Real.cos x| + |Real.sin x| ≠ 0 := by
    intro he
    have hc : |Real.cos x| = 0 := by linarith [abs_nonneg (Real.cos x),abs_nonneg (Real.sin x)]
    have hs : |Real.sin x| = 0 := by linarith
    have hh := Real.sin_sq_add_cos_sq x
    simp [abs_eq_zero.mp hc,abs_eq_zero.mp hs] at hh
  unfold f V
  exact ((continuous_cos.abs.add continuous_sin.abs).log h).add
    (hp.comp ((continuous_cos.abs.sub continuous_sin.abs).div
       (continuous_cos.abs.add continuous_sin.abs) h))

theorem f_endpoints (P : ℝ → ℝ) : f P (-(π/2)) = f P (π/2) := by
  simp [f,V]

lemma increment (P : ℝ → ℝ) (θ c : ℝ) (hx : Real.cos θ ≠ 0) (hy : Real.sin θ ≠ 0) :
    Real.log (Real.sqrt (Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2))
    + f P (Real.arctan (1 + c / Real.tan θ)) - f P θ =
    V P (Real.tan θ) (Real.tan θ + c) - V P 1 (Real.tan θ) := by
  have ht : Real.tan θ ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hy hx
  have hp := polar P (Real.sin θ) (c * Real.cos θ + Real.sin θ) hy
  rw [show (c * Real.cos θ + Real.sin θ)/Real.sin θ = 1 + c / Real.tan θ by
        rw [Real.tan_eq_sin_div_cos]; field_simp; ring] at hp
  rw [← hp]
  have h := scale_V P (Real.tan θ) (Real.tan θ+c) (Real.cos θ) hx (by positivity)
  have hh := scale_V P 1 (Real.tan θ) (Real.cos θ) hx (by positivity)
  have hm : Real.cos θ * Real.tan θ = Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [mul_add,hm,mul_comm (Real.cos θ) c,add_comm (Real.sin θ)] at h
  rw [mul_one,hm] at hh
  rw [f,h,hh,add_sub_add_left_eq_sub]

lemma R_reflect (P : ℝ → ℝ) (t : ℝ) : R P (-t) = R P t := by
  have h : MeasurePreserving (fun c : ℝ => -c) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg,neg_zero]⟩
  have e := h.integral_comp (Homeomorph.neg ℝ).measurableEmbedding
      (fun c => V P t (t+c) - V P 1 t)
  unfold R
  rw [← e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  dsimp
  simp only [V,abs_neg,show -t+c=-(t + -c) by ring]

lemma R_abs (P : ℝ → ℝ) (t : ℝ) : R P |t| = R P t := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht,R_reflect]

theorem angular_bound (P : ℝ → ℝ) (B : ℝ)
    (h : ∀ t : ℝ, 0 < t → R P t ≤ B)
    (θ : ℝ) (ha : θ ∈ Set.Ioo (-(π/2)) (π/2)) (hb : θ ≠ 0) :
    (∫ c : ℝ, (Real.log (Real.sqrt (Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2))
       + f P (Real.arctan (1 + c / Real.tan θ)) - f P θ) ∂gaussianReal 0 1) ≤ B := by
  have hx := (Real.cos_pos_of_mem_Ioo ha).ne'
  have hy : Real.sin θ ≠ 0 := by
    exact mt (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ha.1,Real.pi_pos])
       (by linarith [ha.2,Real.pi_pos])).mp hb
  have ht : Real.tan θ ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hy hx
  simp_rw [increment P θ _ hx hy]
  change R P (Real.tan θ) ≤ B
  rw [← R_abs]
  exact h _ (abs_pos.mpr ht)

private lemma int_log_pos (a b : ℝ) (ha : a ≠ 0) :
    Integrable (fun c : ℝ => Real.log (Real.sqrt (a^2 + (c * b + a)^2))) (gaussianReal 0 1) := by
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hc : Integrable (fun c : ℝ => |c|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
  have hu : Integrable (fun c : ℝ => |a| + (|c| * |b| + |a|) + |Real.log (|a|)|)
      (gaussianReal 0 1) :=
    ((integrable_const _).add ((hc.mul_const _).add (integrable_const _))).add (integrable_const _)
  have he (c : ℝ) : Real.sqrt (a^2 + (c*b+a)^2) ≠ 0 := by positivity
  have hcon : Continuous (fun c : ℝ => Real.sqrt (a^2 + (c * b + a)^2)) := by fun_prop
  apply hu.mono' (hcon.log he).aestronglyMeasurable
  refine ae_of_all _ fun c => ?_
  have h₁ : |a| ≤ Real.sqrt (a^2 + (c*b+a)^2) :=
    calc
      _ = Real.sqrt (a^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : Real.sqrt (a^2 + (c*b+a)^2) ≤ |a| + (|c| * |b| + |a|) := by
    calc
      _ ≤ |a| + |c*b+a| := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity,?_⟩
        nlinarith [sq_abs a, sq_abs (c*b+a), mul_nonneg (abs_nonneg a) (abs_nonneg (c*b+a))]
      _ ≤ _ := by rw [← abs_mul]; exact add_le_add_right (abs_add_le _ _) _
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · apply le_trans _ (Real.log_le_log ha' h₁)
    linarith [neg_le_abs (Real.log |a|), abs_nonneg a, mul_nonneg (abs_nonneg c) (abs_nonneg b)]
  · exact (Real.log_le_self (Real.sqrt_nonneg _)).trans (h₂.trans (le_add_of_nonneg_right (abs_nonneg _)))

theorem separate (P : ℝ → ℝ) (hp : Continuous P) (B : ℝ)
    (h : ∀ t : ℝ, 0 < t → R P t ≤ B)
    (θ : ℝ) (ha : θ ∈ Set.Ioo (-(π/2)) (π/2)) (hb : θ ≠ 0) :
    (∫ c : ℝ, Real.log (Real.sqrt (Real.sin θ ^ 2 + (c * Real.cos θ + Real.sin θ) ^ 2))
         ∂gaussianReal 0 1)
    + (∫ c : ℝ, f P (Real.arctan (1 + c / Real.tan θ)) ∂gaussianReal 0 1)
    - f P θ ≤ B := by
  have hy : Real.sin θ ≠ 0 := by
    exact mt (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ha.1,Real.pi_pos])
       (by linarith [ha.2,Real.pi_pos])).mp hb
  have hu := int_log_pos (Real.sin θ) (Real.cos θ) hy
  have hf := f_continuous P hp
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(π/2)) (π/2)) hf.continuousOn
  have hg : Integrable (fun c : ℝ => f P (Real.arctan (1 + c / Real.tan θ)))
      (gaussianReal 0 1) := by
    refine (integrable_const K).mono' (by fun_prop) ?_
    exact ae_of_all _ fun c => hK _ ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  have e := angular_bound P B h θ ha hb
  have hi : Integrable (fun c : ℝ => Real.log (Real.sqrt (Real.sin θ ^ 2 +
      (c * Real.cos θ + Real.sin θ) ^ 2)) + f P (Real.arctan (1 + c / Real.tan θ)))
      (gaussianReal 0 1) := hu.add hg
  rw [integral_sub hi (integrable_const (f P θ)),integral_add hu hg] at e
  simpa only [integral_const,probReal_univ,one_smul] using e

end
end LyapPotential


/-!
Conditional disproof of A344388 from a uniform inequality on the increments of a
projective potential. Recurrence propagation and logarithmic certificate adapted
from @saphitv, A344388 desk 676489, 676491, with new integers at n = 31, 32, 33.
Stationary row argument by d6d80914. Assembly and strengthened bound by 4e1cd5b1.
-/

open Filter OMA.S_oeis_a344388
open scoped Topology

namespace Lyap113

private theorem b_pos_from_four (k : ℕ) : 0 < b (4 + k) := by
  induction k using Nat.stepInduction 3 with
  | base k hk => interval_cases k <;> decide
  | step n ih =>
    have h : 0 < b (4+n+1) := by simpa [Nat.add_assoc] using ih 1 (by decide)
    change 0 < b (4+n+2) * b (4+n) + b (4+n+1)
    omega

/-- Three lower bounds on normalized logs propagate to every later index. -/
theorem log_growth_lower (ρ L : ℝ) (hρ : ρ ^ 3 = ρ ^ 2 + 1)
    (N : ℕ) (hN : 4 ≤ N)
    (hstart : ∀ i : ℕ, i < 3 → L * ρ ^ (N+i) ≤ Real.log (b (N+i) : ℝ)) :
    ∀ k : ℕ, L * ρ ^ (N+k) ≤ Real.log (b (N+k) : ℝ) := by
  intro k
  induction k using Nat.stepInduction 3 with
  | base k hk => exact hstart k hk
  | step n ih =>
    let m := N + n
    have hpos (s : ℕ) (hs : 4 ≤ s) : (0 : ℝ) < b s := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      exact_mod_cast b_pos_from_four k
    have hm := hpos m (by dsimp [m]; omega)
    have hm₂ := hpos (m+2) (by dsimp [m]; omega)
    have hprod : (b (m+2) : ℝ) * b m ≤ b (m+3) := by
      rw [b]
      push_cast
      exact le_add_of_nonneg_right (by positivity)
    have hlog := Real.log_le_log (mul_pos hm₂ hm) hprod
    rw [Real.log_mul hm₂.ne' hm.ne'] at hlog
    have hrec : ρ ^ (m+3) = ρ ^ (m+2) + ρ ^ m := by
      rw [pow_add, hρ, pow_add]
      ring
    change L * ρ^(m+3) ≤ Real.log (b (m+3) : ℝ)
    rw [hrec, mul_add]
    exact (add_le_add (ih 2 (by decide)) (ih 0 (by decide))).trans hlog

private theorem binary_certificate (n e d a : ℕ) (hd : 0 < d)
    (hb : 2^e * d ≤ b n) (ha : 2^a ≤ d^2048) :
    ((e : ℝ) + a / 2048) * 0.6931471803 ≤ Real.log (b n : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (2 : ℝ)^e * d ≤ b n := by exact_mod_cast hb
  have h₂ : (2 : ℝ)^a ≤ (d : ℝ)^2048 := by exact_mod_cast ha
  have h₃ := Real.log_le_log (by positivity) h₁
  have h₄ := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul (by positivity) hd'.ne', Real.log_pow] at h₃
  rw [Real.log_pow, Real.log_pow] at h₄
  calc
    _ ≤ ((e : ℝ) + a / 2048) * Real.log 2 :=
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity)
    _ ≤ _ := by push_cast at h₄; linarith only [h₃, h₄]

private theorem upper_rho (ρ : ℝ) (hr : 1 < ρ) (hc : ρ^3 = ρ^2+1) :
    ρ ≤ 1.465571232 := by
  by_contra! h
  have h₁ : (1.465571232 : ℝ)^2 ≤ ρ^2 := by gcongr
  have h₂ : 1.465571232^2 * (1.465571232-1) < ρ^2 * (ρ-1) :=
    calc
      _ < 1.465571232^2 * (ρ-1) := mul_lt_mul_of_pos_left (by linarith) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by linarith)
  nlinarith
set_option maxRecDepth 60000 in
set_option maxHeartbeats 600000 in
theorem certified_log_tail (ρ : ℝ) (hr : 1 < ρ) (hc : ρ^3 = ρ^2+1) (k : ℕ) :
    0.055882660 * ρ^(31+k) ≤ Real.log (b (31+k) : ℝ) := by
  apply log_growth_lower ρ _ hc 31 (by decide) _ k
  intro i hi
  have hu := upper_rho ρ hr hc
  have hr₀ : 0 ≤ ρ := by linarith
  calc
    _ ≤ 0.055882660 * (1.465571232 : ℝ)^(31+i) := by gcongr
    _ ≤ _ := by
      interval_cases i
      · exact le_trans (by norm_num)
          (binary_certificate 31 11271 320206 37455 (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · exact le_trans (by norm_num)
          (binary_certificate 32 16527 312538 37383 (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · exact le_trans (by norm_num)
          (binary_certificate 33 24230 311244 37371 (by decide +kernel) (by decide +kernel) (by decide +kernel))


theorem finite_row_bound (N : ℕ) (B v : ℝ) (φ : Fin N → ℝ)
    (h : ∀ i : Fin N, ∀ j : ℕ, (j = i.val ∨ j = i.val + 1) →
      amplification N (edge N j) + (∑ k : Fin N, transition N i k * φ k) - φ i ≤ B)
    (hv : IsColumnEntry N v) : v ≤ Real.exp B := by
  obtain ⟨w, hw, hsum, hstat, hv⟩ := hv
  let a := fun j => amplification N (edge N j)
  let d := fun i => ∑ k : Fin N, transition N i k * φ k
  have cancel : ∑ i, w i * d i = ∑ i, w i * φ i := by
    simp only [d, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hstat j]
  have bound (g : Fin N → ℝ) (hg : ∀ i, g i ≤ max (a i.val) (a (i.val + 1))) :
      Real.exp (∑ i, w i * g i) ≤ Real.exp B := by
    apply Real.exp_le_exp.mpr
    have H : ∑ i, w i * (g i + d i - φ i) ≤ ∑ i, w i * B := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      have hi : g i ≤ B + φ i - d i := by
        apply (hg i).trans
        apply max_le
        · have e : a i.val + d i - φ i ≤ B := h i _ (.inl rfl)
          linarith
        · have e : a (i.val + 1) + d i - φ i ≤ B := h i _ (.inr rfl)
          linarith
      linarith
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      cancel, add_sub_cancel_right, ← Finset.sum_mul, hsum, one_mul] at H
    exact H
  change v = (Real.exp (∑ i, w i * min (a i.val) (a (i.val + 1))) +
      Real.exp (∑ i, w i * max (a i.val) (a (i.val + 1)))) / 2 at hv
  rw [hv]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((add_le_add (bound (fun i => min (a i.val) (a (i.val + 1))) (fun _ => min_le_max))
      (bound (fun i => max (a i.val) (a (i.val + 1))) (fun _ => le_rfl))).trans_eq
        (by ring))


theorem obstruction (B : ℝ) (hB : B < 0.055882660)
    (hrow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let N := 2 ^ (n + 5)
      ∃ φ : Fin N → ℝ, ∀ i : Fin N, ∀ j : ℕ, (j = i.val ∨ j = i.val + 1) →
        amplification N (edge N j) + (∑ k : Fin N, transition N i k * φ k) - φ i ≤ B + ε) :
    ¬ (∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
    Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
    ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
      Tendsto column atTop (𝓝 (Real.exp L))) := by
  rintro ⟨ρ,L,hr,hc,hL,col,hval,hcol⟩
  have lower : 0.055882660 ≤ L := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hL ?_
    filter_upwards [eventually_ge_atTop 31] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (le_div_iff₀ (pow_pos (lt_trans zero_lt_one hr) _)).mpr (certified_log_tail ρ hr hc k)
  let ε := (0.055882660 - B) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have upper : Real.exp L ≤ Real.exp (B + ε) := by
    refine le_of_tendsto_of_tendsto hcol tendsto_const_nhds ?_
    filter_upwards [hrow ε hε] with n hn
    obtain ⟨φ,hφ⟩ := hn
    exact finite_row_bound _ _ _ φ hφ (hval n)
  have := Real.exp_le_exp.mp upper
  dsimp [ε] at this
  linarith

end Lyap113

namespace LyapPotential
open MeasureTheory ProbabilityTheory Real
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology

private def W (P : ℝ → ℝ) (t c : ℝ) :=
  (Real.log (t + |t+c|) + P (t/(t+|t+c|))) -
    (Real.log (1+t) + P (1/(1+t)) + 0.055882656)

private lemma Wcont (P : ℝ → ℝ) (hp : Continuous P) (t : ℝ) (ht : 0 < t) :
    Continuous (W P t) := by
  unfold W
  fun_prop (disch := intro; positivity)

private lemma wsplit (P : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (c : ℝ) :
    V (fun z => P ((z+1)/2)) t (t+c) - V (fun z => P ((z+1)/2)) 1 t - 0.055882656 =
    W P t c := by
  simp only [W, V, abs_one, abs_of_pos ht]
  rw [show ((t-|t+c|)/(t+|t+c|)+1)/2 = t/(t+|t+c|) by field_simp; ring,
    show ((1-t)/(1+t)+1)/2 = 1/(1+t) by field_simp; ring]
  ring

private lemma wb (P : ℝ → ℝ) (pb : ∀ z ∈ Set.Icc (0:ℝ) 1, |P z| ≤ 1)
    (t : ℝ) (ht : 0 < t) (c : ℝ) :
    |W P t c - Real.log ((t+|t+c|)/(1+t))| ≤ 3 := by
  have a : 0 < t+|t+c| := by positivity
  have b : 0 < 1+t := by positivity
  have h := abs_le.mp (pb (t/(t+|t+c|)) ⟨by positivity, (div_le_iff₀ a).mpr
    (by linarith [abs_nonneg (t+c)])⟩)
  have k := abs_le.mp (pb (1/(1+t)) ⟨by positivity, (div_le_iff₀ b).mpr (by linarith)⟩)
  rw [W, Real.log_div a.ne' b.ne', abs_le]
  constructor <;> linarith

private lemma wh (P : ℝ → ℝ) (pb : ∀ z ∈ Set.Icc (0:ℝ) 1, |P z| ≤ 1)
    (t : ℝ) (ht : 0 < t) (c : ℝ) (hc : 7 ≤ |c|) : W P t c ≤ 2*|c| := by
  have b := (abs_le.mp (wb P pb t ht c)).2
  have e : (t+|t+c|)/(1+t) ≤ |c| := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_add_le t c, abs_of_pos ht]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (t+|t+c|)/(1+t))]

private lemma wi (P : ℝ → ℝ) (pb : ∀ z ∈ Set.Icc (0:ℝ) 1, |P z| ≤ 1)
    (t : ℝ) (ht : 0 < t) (c : ℝ) (hc : |c| ≤ 7) (h0 : c ≠ 0) :
    |W P t c| ≤ 15 - Real.log c := by
  have b := abs_le.mp (wb P pb t ht c)
  have g : 0 < (t+|t+c|)/(1+t) := by positivity
  have e : (t+|t+c|)/(1+t) ≤ 7 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [abs_add_le t c, abs_of_pos ht]
  have f : |c|/8 ≤ (t+|t+c|)/(1+t) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have q := abs_sub (t+c) t
    rw [add_sub_cancel_left, abs_of_pos ht] at q
    nlinarith [abs_nonneg (t+c), mul_le_mul_of_nonneg_right hc ht.le]
  have l := Real.log_le_log (by positivity) f
  rw [Real.log_div (by positivity) (by norm_num), Real.log_abs] at l
  have k := Real.log_le_sub_one_of_pos (abs_pos.mpr h0)
  rw [Real.log_abs] at k
  rw [abs_le]
  constructor <;> linarith [Real.log_le_sub_one_of_pos g, Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 8 by norm_num)]

private def E (x : ℝ) := Real.exp (-(1/2)*x^2)

private lemma Etail :
    (∫ x in Ioi (7:ℝ), x * E x) ≤ 0.0000000001 := by
  have der (x : ℝ) : HasDerivAt (fun y => -E y) (x * E x) x := by
    have d := ((((hasDerivAt_id' x).pow 2).const_mul (-(1/2:ℝ))).exp).neg
    unfold E
    convert d using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)
  have lim : Tendsto (fun y => -E y) atTop (𝓝 0) := by
    simpa only [E, Function.comp_def, neg_zero] using (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : -(1/2:ℝ) < 0))).neg
  have hi : Integrable (fun x => x * E x) :=
    integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => der x) hi.integrableOn lim,
    zero_sub, neg_neg, E]
  have h : (10000000000:ℝ) < Real.exp 24 := by
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 24
    rw [← Real.exp_nat_mul] at p
    norm_num at p
    linarith
  apply (Real.exp_le_exp.mpr (by norm_num : -(1/2:ℝ)*7^2 ≤ -24)).trans
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

private def K := (Real.sqrt (2*Real.pi))⁻¹

private lemma Kbounds : 0 ≤ K ∧ K ≤ 1 := by
  unfold K
  constructor
  · positivity
  · apply inv_le_one_of_one_le₀
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]

private def J (P : ℝ → ℝ) (t c : ℝ) := K * E c * W P t c

private lemma outside (P : ℝ → ℝ) (pb : ∀ z ∈ Set.Icc (0:ℝ) 1, |P z| ≤ 1)
    (t : ℝ) (ht : 0 < t) (hi : Integrable (J P t)) :
    (∫ x in Iic (-7:ℝ), J P t x) + (∫ x in Ioi (7:ℝ), J P t x) ≤ 0.0000000004 := by
  have H (x : ℝ) (hx : 7 ≤ |x|) : J P t x ≤ 2 * (|x| * E x) := by
    have h := wh P pb t ht x hx
    have hE : 0 ≤ E x := (Real.exp_pos _).le
    rw [J]
    calc
      _ ≤ K * E x * (2*|x|) := mul_le_mul_of_nonneg_left h (mul_nonneg Kbounds.1 hE)
      _ ≤ 1 * E x * (2*|x|) := by gcongr; exact Kbounds.2
      _ = _ := by ring
  have int : Integrable (fun x => 2 * (|x| * E x)) := by
    have a : Integrable (fun x => x * E x) :=
      integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
    simpa only [abs_mul, E, abs_of_pos (Real.exp_pos _)] using a.abs.const_mul 2
  have hn := integral_mono_ae (hi.integrableOn (s := Iic (-7:ℝ)))
    int.integrableOn (by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      exact H x (by have := mem_Iic.mp hx; linarith [neg_le_abs x]))
  have hp := integral_mono_ae (hi.integrableOn (s := Ioi (7:ℝ)))
    int.integrableOn (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact H x (by have := mem_Ioi.mp hx; linarith [le_abs_self x]))
  have he : (∫ x in Ioi (7:ℝ), 2 * (|x| * E x)) = 2 * (∫ x in Ioi (7:ℝ), x * E x) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [abs_of_pos (show 0 < x by have := mem_Ioi.mp hx; linarith)]
  rw [← integral_comp_neg_Ioi 7 (fun x => 2 * (|x| * E x))] at hn
  simp only [abs_neg, E, neg_sq] at hn
  unfold E at hp he
  rw [he] at hn hp
  have h := Etail
  unfold E at h
  linarith

private lemma inside (P Q : ℝ → ℝ) (hp : Continuous P) (hq : Continuous Q)
    (pb : ∀ z ∈ Set.Icc (0:ℝ) 1, |P z| ≤ 1)
    (qb : ∀ u ∈ Set.Icc (-1:ℝ) 1, |Real.exp (-(49/2)*u^2) - Q u| ≤ 0.00000000001)
    (t : ℝ) (ht : 0 < t) (hi : Integrable (J P t))
    (hcert : (∫ c in (-7:ℝ)..7, Q (c/7) * W P t c) ≤ 0) :
    (∫ x in Ioc (-7:ℝ) 7, J P t x) ≤ 0.00000000224 := by
  let G := fun c : ℝ => K * (Q (c/7) * W P t c)
  let H := fun c : ℝ => 0.00000000001 * (15 - Real.log c)
  have hc := Wcont P hp t ht
  have ig : IntervalIntegrable G volume (-7) 7 :=
    (show Continuous G by unfold G; fun_prop).intervalIntegrable _ _
  have ih : IntervalIntegrable H volume (-7) 7 :=
    ((intervalIntegrable_const (c := (15:ℝ))).sub
      intervalIntegral.intervalIntegrable_log').const_mul _
  have ha : ∀ᵐ c ∂(volume.restrict (Ioc (-7:ℝ) 7)), c ≠ 0 := by
    rw [ae_iff]
    simp
  have m : (∫ c in Ioc (-7:ℝ) 7, J P t c) ≤ ∫ c in Ioc (-7:ℝ) 7, G c + H c := by
    apply integral_mono_ae hi.integrableOn (ig.1.add ih.1)
    filter_upwards [ha, ae_restrict_mem measurableSet_Ioc] with c h0 hx
    have d := mem_Ioc.mp hx
    have hW := wi P pb t ht c (abs_le.mpr ⟨d.1.le, d.2⟩) h0
    have hq' := qb (c/7) ⟨by linarith, by linarith⟩
    rw [show -(49/2:ℝ)*(c/7)^2 = -(1/2:ℝ)*c^2 by ring] at hq'
    have hK := Kbounds
    have e : K * ((E c - Q (c/7)) * W P t c) ≤ H c := by
      calc
        _ ≤ |K * ((E c - Q (c/7)) * W P t c)| := le_abs_self _
        _ = K * (|E c - Q (c/7)| * |W P t c|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hK.1]
        _ ≤ 1 * (0.00000000001 * (15 - Real.log c)) := by
          have hnn := le_trans (abs_nonneg _) hW
          exact mul_le_mul hK.2 (mul_le_mul hq' hW (abs_nonneg _) (by norm_num))
            (by positivity) zero_le_one
        _ = _ := one_mul _
    change J P t c ≤ G c + H c
    unfold J G
    linarith
  rw [← intervalIntegral.integral_of_le (f := fun c => G c + H c) (by norm_num : (-7:ℝ) ≤ 7),
    intervalIntegral.integral_add ig ih] at m
  have hG : (∫ c in (-7:ℝ)..7, G c) ≤ 0 := by
    unfold G
    rw [intervalIntegral.integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos Kbounds.1 hcert
  have hH : (∫ c in (-7:ℝ)..7, H c) ≤ 0.00000000224 := by
    unfold H
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
      intervalIntegral.integral_const, integral_log, Real.log_neg_eq_log, smul_eq_mul]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 7)]
  linarith

theorem gaussian_finish (P Q : ℝ → ℝ) (hp : Continuous P) (hq : Continuous Q)
    (pb : ∀ z ∈ Set.Icc (0:ℝ) 1, |P z| ≤ 1)
    (qb : ∀ u ∈ Set.Icc (-1:ℝ) 1, |Real.exp (-(49/2)*u^2) - Q u| ≤ 0.00000000001)
    (cert : ∀ x : ℝ, 0 < x →
      (∫ u in (-1:ℝ)..1, Q u * ((Real.log (x+|x+u|) + P (x/(x+|x+u|))) -
       (Real.log (x+1/7) + P (1/(1+7*x)) + 0.055882656))) ≤ 0)
    (t : ℝ) (ht : 0 < t) :
    R (fun z => P ((z+1)/2)) t ≤ 0.055882659 := by
  let f := fun c => V (fun z => P ((z+1)/2)) t (t+c) - V (fun z => P ((z+1)/2)) 1 t
  change (∫ c, f c ∂gaussianReal 0 1) ≤ _
  by_cases hv : Integrable f (gaussianReal 0 1)
  · have eq : (fun c => f c - 0.055882656) = W P t := funext (wsplit P t ht)
    have h := hv.sub (integrable_const (0.055882656 : ℝ))
    change Integrable (fun c => f c - 0.055882656) (gaussianReal 0 1) at h
    rw [eq, gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
    have hh : ∀ c, gaussianPDFReal 0 1 c = K * E c := by
      intro c
      simp only [gaussianPDFReal_def, K, E, sub_zero, NNReal.coe_one, mul_one]
      ring_nf
    have hi : Integrable (J P t) := by
      simp only [toReal_gaussianPDF, smul_eq_mul, hh] at h
      exact h
    have a : (∫ c, f c ∂gaussianReal 0 1) - 0.055882656 = ∫ c, J P t c := by
      have m := integral_sub hv (integrable_const (0.055882656 : ℝ))
      rw [eq, integral_gaussianReal_eq_integral_smul one_ne_zero] at m
      simpa [J, hh, smul_eq_mul] using m.symm
    let x := t / 7
    let F := fun u => Q u * ((Real.log (x+|x+u|) + P (x/(x+|x+u|))) -
       (Real.log (x+1/7) + P (1/(1+7*x)) + 0.055882656))
    have sc : (∫ c in (-7:ℝ)..7, Q (c/7) * W P t c) ≤ 0 := by
      have e : (fun c => Q (c/7) * W P t c) = fun c => F (c/7) := by
        funext c
        unfold F x W
        rw [← add_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 7), ← add_div,
          ← add_div, div_div_div_cancel_right₀ (by norm_num : (7:ℝ) ≠ 0),
          show 7 * (t/7) = t by ring, add_comm t 1, Real.log_div (by positivity) (by norm_num),
          Real.log_div (by positivity) (by norm_num)]
        ring
      rw [e, intervalIntegral.integral_comp_div F (by norm_num : (7:ℝ) ≠ 0), smul_eq_mul]
      norm_num
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (cert x (by unfold x; positivity))
    have inn := inside P Q hp hq pb qb t ht hi sc
    have out := outside P pb t ht hi
    have dis : Disjoint (Iic (-7:ℝ)) (Ioc (-7:ℝ) 7) := Set.disjoint_left.mpr
      fun _ h h' => (not_lt.mpr h) h'.1
    have union := setIntegral_union dis measurableSet_Ioc hi.integrableOn hi.integrableOn
    rw [Iic_union_Ioc_eq_Iic (by norm_num)] at union
    rw [← integral_add_compl (s := Iic 7) measurableSet_Iic hi, compl_Iic, union] at a
    linarith
  · rw [integral_undef hv]
    norm_num

end
end LyapPotential



namespace LyapPotential

noncomputable def trunc76 (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 77, x ^ j / (j.factorial : ℝ)

noncomputable def T76 (z : ℝ) : ℝ :=
  trunc76 (49/2*(1-z)) / trunc76 (49/2)

private theorem t76_error (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 49/2) :
    |Real.exp x - trunc76 x| ≤ 0.000002 := by
  have B : |Real.exp x - trunc76 x| ≤ |x| ^ 77 / (Nat.factorial 77 : ℝ) * 2 := by
    have hxc : ‖(x : ℂ)‖ / ((77:ℕ).succ : ℝ) ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      norm_num
      linarith
    unfold trunc76
    convert Complex.exp_bound' hxc using 1 <;> norm_cast
  rw [abs_of_nonneg hx] at B
  apply B.trans
  have e : (49/2:ℝ)^77 / (Nat.factorial 77 : ℝ) * 2 ≤ 0.000002 := by
    norm_num [Nat.factorial]
  apply le_trans _ e
  gcongr

theorem T76_bound (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |Real.exp (-(49/2)*z) - T76 z| ≤ 0.000000000001 := by
  obtain ⟨hl,hu⟩ := hz
  have ha := t76_error (49/2) (by norm_num) le_rfl
  have hb := t76_error (49/2*(1-z)) (by linarith) (by linarith)
  have he : (10000000000:ℝ) < Real.exp (49/2) := by
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 24
    rw [← Real.exp_nat_mul] at p
    norm_num at p
    linarith [Real.exp_le_exp.mpr (by norm_num : (24:ℝ) ≤ 49/2)]
  have hd : 9000000000 < trunc76 (49/2) := by linarith [(abs_le.mp ha).2]
  have hm := Real.exp_le_one_iff.mpr (by linarith : -(49/2)*z ≤ 0)
  have hm' := mul_le_mul_of_nonneg_left ha (Real.exp_pos (-(49/2)*z)).le
  rw [← abs_of_pos (Real.exp_pos (-(49/2)*z)), ← abs_mul, mul_sub, ← Real.exp_add,
    show -(49/2)*z+49/2 = 49/2*(1-z) by ring, abs_of_pos (Real.exp_pos _)] at hm'
  have d : 0 < trunc76 (49/2) := by linarith
  have e (x y b : ℝ) (hb : 0 < b) : x - y/b = (x*b-y)/b := by field_simp
  rw [T76, e _ _ _ d, abs_div, abs_of_pos d, div_le_iff₀ d, abs_le]
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp hm').1, (abs_le.mp hm').2]

end LyapPotential



open MeasureTheory Set
open scoped Interval
namespace LInt
abbrev Co := List ℤ

noncomputable def ev : Co → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x * ev p x

def pDat : Co := [47276744890,-99998147612,-63103897840,53308129920,-9139332553600,451128193911808,-14761463806658560,334216919078780928,-5354309048047075328,60103383732213383168,-432032023360811040768,1008606701091221929984,20311346006278474301440,-341726145425798273695744,3159706717412276693893120,-21310139014132338933104640,113400772231294622346772480,-493293591593448085452226560,1789230344987548130832547840,-5479014480967881682814238720,14281830880874083424753680384,-31861777556028734263925932032,61040953626321096369921589248,-100590960339569747833588285440,142606107542163626725201674240,-173685304208848420620008947712,181197841988847984808162230272,-161159756927496329695728762880,121367198992809305814530523136,-76656528380911752661061074944,40077638508841807410997755904,-17031282978034134206962991104,5731995367388999137166884864,-1469698955082387199507824640,269649192207192997171822592,-31522386568965240507072512,1763803881351812487315456]
def qDat : Co := [9999999999995,0,-244999999992780,0,3001249998131480,0,-24510208133768160,0,150125014405882240,0,-735612202186566144,0,3003740957788033024,0,-10512939775902162944,0,32193886535655030784,0,-87618992915489751040,0,214509315927145185280,0,-476774410702007828480,0,968274383608425218048,0,-1803007540158999298048,0,3078447215482889043968,0,-4802423988672383680512,0,6797956928178145460224,0,-8647546122980179312640,0,9771667829490137956352,0,-9682591605903211888640,0,8295629408607267717120,0,-6050436378873907118080,0,3689873334564917608448,0,-1840701388074684252160,0,729768772381161029632,0,-220719728887567745024,0,47758422248450424832,0,-6575255455960924160,0,432345564227567616]
noncomputable def P (u : ℝ) : ℝ := ev pDat u / 100000000000
noncomputable def Q (u : ℝ) : ℝ := ev qDat u / 10000000000000
def plus : Co → Co → Co
  | [], q => q
  | a::p, q => (a+q.headD 0)::plus p q.tail

def sc (a : ℤ) (p : Co) := p.map (a * ·)
def lin (a : ℤ) (p : Co) := plus (0::sc (-a) p) p
def sm (p : Co) := p.foldr (· + ·) 0

lemma ev_pc (p q : Co) (z : ℝ) : ev (plus p q) z = ev p z + ev q z := by
  induction p generalizing q with
  | nil => simp [ev, plus]
  | cons a p ih => cases q <;> simp [ev, plus, ih, List.headD]; ring

lemma ev_sc (b : ℤ) (p : Co) (z : ℝ) : ev (sc b p) z = b * ev p z := by
  induction p with
  | nil => simp [ev, sc]
  | cons a p ih =>
    rw [show sc b (a::p) = b*a::sc b p from rfl, ev, ev, ih, Int.cast_mul]
    ring

lemma ev_lin (a : ℤ) (p : Co) (z : ℝ) : ev (lin a p) z = (1-a*z)*ev p z := by
  rw [lin, ev_pc, ev, ev_sc, Int.cast_neg, Int.cast_zero]
  ring

lemma ev_sm (p : Co) : (sm p : ℝ) = ev p 1 := by
  induction p <;> simp_all [sm, ev]

lemma cont (p : Co) : Continuous (ev p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    change Continuous (fun x : ℝ => (a:ℝ) + x * ev p x)
    exact continuous_const.add (continuous_id.mul ih)

structure PH where
  g : Co
  h : Co
  ok : Bool

def row (m : ℤ) : Co → Co → PH
  | [], l => ⟨[], [], l.isEmpty⟩
  | a::p, l =>
    let t := row (m-1) p l.tail
    let b := l.headD 0
    let h := if m == 0 then a else b / m
    let g := (a-h) / m
    ⟨g::t.g,h::t.h, (m*g+h == a) && (m*h == b) && t.ok⟩

noncomputable def term (m : ℤ) (x : ℝ) (r : PH) (v : ℝ) : ℝ :=
  v^m * (ev r.g (x/v) + ev r.h (x/v) * Real.log v)

lemma row_deriv (m : ℤ) (x v : ℝ) (hv : 0 < v) (p l : Co)
    (ok : (row m p l).ok = true) :
    HasDerivAt (term m x (row m p l))
      (v^(m-1) * (ev p (x/v) + ev l (x/v)*Real.log v)) v := by
  induction p generalizing m l with
  | nil =>
    cases l with
    | nil => unfold term; simpa [row,ev] using (hasDerivAt_const (x:=v) (c:=(0:ℝ)))
    | cons b l => simp [row] at ok
  | cons a p ih =>
    let t := row (m-1) p l.tail
    let b := l.headD 0
    let h := if m == 0 then a else b / m
    let g := (a-h) / m
    change ((m*g+h == a) && (m*h == b) && t.ok) = true at ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have hg : (m:ℝ)*g+h = a := by exact_mod_cast ok.1.1
    have hh : (m:ℝ)*h = b := by exact_mod_cast ok.1.2
    have f : term m x (row m (a::p) l) =ᶠ[nhds v] fun u =>
        u^m * ((g:ℝ) + h * Real.log u) + x*term (m-1) x t u := by
      filter_upwards [lt_mem_nhds hv] with u hu
      show u ^ m * (ev (g :: t.g) (x/u) + ev (h :: t.h) (x/u) * Real.log u) = _
      rw [ev,ev,term,zpow_sub₀ hu.ne',zpow_one]
      ring
    have hpow : HasDerivAt (fun u : ℝ => u^m) ((m:ℝ)*v^(m-1)) v := by
      exact hasDerivAt_zpow m v (Or.inl hv.ne')
    have he : ev l (x/v) = (b:ℝ) + x/v * ev l.tail (x/v) := by
      cases l <;> simp [b,ev]
    have sub := ih (m-1) l.tail ok.2
    have hc := (hpow.mul (((Real.hasDerivAt_log hv.ne').const_mul (h:ℝ)).const_add (g:ℝ))).add
      (sub.const_mul x)
    apply HasDerivAt.congr_of_eventuallyEq _ f
    convert hc using 1 <;> try rfl
    rw [ev,he,←hg,←hh,zpow_sub₀ hv.ne' (m-1) 1,zpow_sub₀ hv.ne' m 1,zpow_one]
    ring

def base (k : ℕ) (p l : Co) (q : ℤ) : PH :=
  if q == 0 then ⟨[],[],true⟩ else row (k+1) (sc q p) (sc q l)

def build (a : ℤ) (k : ℕ) (p l : Co) : Co → List PH
  | [] => []
  | q :: qs => base k p l q :: build a (k+1) (lin a p) (lin a l) qs

noncomputable def phi (x : ℝ) (k : ℕ) : List PH → ℝ → ℝ
  | [], _ => 0
  | t::ts, v => term (k+1) x t v + phi x (k+1) ts v

lemma base_deriv (k : ℕ) (p l : Co) (q : ℤ) (x v : ℝ) (hv : 0 < v)
    (ok : (base k p l q).ok = true) :
    HasDerivAt (term (k+1) x (base k p l q))
      (v^k * q * (ev p (x/v) + ev l (x/v)*Real.log v)) v := by
  by_cases h : q = 0
  · subst q
    unfold term
    simpa [base,ev] using (hasDerivAt_const (x:=v) (c:=(0:ℝ)))
  simp [base,h] at ok ⊢
  have hh := row_deriv (k+1) x v hv _ _ ok
  rw [add_sub_cancel_right,zpow_natCast,ev_sc,ev_sc,mul_assoc (q:ℝ),← mul_add,← mul_assoc] at hh
  exact hh

lemma build_deriv (a : ℤ) (k : ℕ) (p l q : Co) (x v : ℝ) (hv : 0 < v)
    (ok : (build a k p l q).all PH.ok = true) :
    HasDerivAt (phi x k (build a k p l q))
      (v^k * ev q (v-a*x) * (ev p (x/v) + ev l (x/v)*Real.log v)) v := by
  induction q generalizing p l k with
  | nil =>
    simp only [build, ev, mul_zero, zero_mul]
    exact hasDerivAt_const _ _
  | cons b q ih =>
    simp only [build, List.all_cons, Bool.and_eq_true] at ok
    have hh := (base_deriv k p l b x v hv ok.1).add
      (ih (k+1) (lin a p) (lin a l) ok.2)
    rw [build]
    change HasDerivAt (fun u => term (k+1) x (base k p l b) u + phi x (k+1) (build a (k+1) (lin a p) (lin a l) q) u) _ v
    convert hh using 1 <;> try rfl
    rw [ev,ev_lin,ev_lin,pow_succ]
    field_simp

def top (a s : ℤ) (g h : Co) : List PH → Co × Co
  | [] => (g,h)
  | r :: rs => top a s (plus r.g (sc s (lin a g))) (plus r.h (sc s (lin a h))) rs

def hi (a s : ℤ) (ts : List PH) := top a s [] [] ts
def lo (ts : List PH) := (0::ts.map (sm ∘ PH.g), 0::ts.map (sm ∘ PH.h))

noncomputable def val (gh : Co × Co) (z v : ℝ) :=
  ev gh.1 z + ev gh.2 z * Real.log v

lemma top_eq (a s : ℤ) (k : ℕ) (g h : Co) (ts : List PH) (x v : ℝ)
    (hv : 0 < v) (hs : (s:ℝ)*(v-a*x) = 1) :
    phi x k ts v + v^k * val (g,h) (x/v) v =
    v^(k+ts.length) * val (top a s g h ts) (x/v) v := by
  induction ts generalizing g h k with
  | nil => simp [phi,top]
  | cons r rs ih =>
    rw [top,List.length_cons,show k+(rs.length+1)=k+1+rs.length by omega,←ih,phi,term,
      show (k:ℤ)+1=↑(k+1:ℕ) by omega,zpow_natCast]
    simp only [val,ev_pc,ev_sc,ev_lin,pow_succ]
    have h1 : v * ((s:ℝ)*(1 - a*(x/v))) = 1 := by
      conv_rhs => rw [← hs]
      field_simp
    linear_combination -(v^k * ev g (x/v) + v^k * ev h (x/v)*Real.log v) * h1

lemma hi_eq (a s : ℤ) (ts : List PH) (x v : ℝ) (hv : 0 < v)
    (hs : (s:ℝ)*(v-a*x) = 1) :
    phi x 0 ts v = v^ts.length * val (hi a s ts) (x/v) v := by
  simpa [hi,val,ev] using top_eq a s 0 [] [] ts x v hv hs

lemma lo_eq_aux (k : ℕ) (ts : List PH) (x : ℝ) (hx : 0 < x) :
    phi x k ts x = x^(k+1) * val (ts.map (sm ∘ PH.g), ts.map (sm ∘ PH.h)) x x := by
  induction ts generalizing k with
  | nil => simp [phi,val,ev]
  | cons r rs ih =>
    rw [phi,ih,term,div_self hx.ne',show (k:ℤ)+1=↑(k+1:ℕ) by omega,zpow_natCast]
    simp only [val,List.map_cons,Function.comp_apply,ev,ev_sm,pow_succ]
    ring

lemma lo_eq (ts : List PH) (x : ℝ) (hx : 0 < x) :
    phi x 0 ts x = val (lo ts) x x := by
  rw [lo_eq_aux _ _ x hx]
  simp [lo,val,ev]
  ring

lemma build_length (a : ℤ) (k : ℕ) (p l q : Co) :
    (build a k p l q).length = q.length := by
  induction q generalizing k p l with
  | nil => rfl
  | cons b q ih => simp [build,ih]


def scaleH : ℤ := 164249358725037825439200
def weight : ℤ := 100000000000
def scaled := sc (scaleH^2) pDat
def lDat : Co := [scaleH^2 * weight]
def terms0 := build 0 0 scaled lDat qDat
def terms2 := build 2 0 scaled lDat qDat

def linmul (a b : ℤ) (c : ℤ) : Co → Co
  | [] => [c]
  | x :: r => (a*x + c) :: linmul a b (b*x) r

def lp (a b : ℤ) : ℕ → Co → Co
  | 0, p => p
  | n+1, p => lp a b n (linmul a b 0 p)

def hom (a b : ℤ) : Co → Co × Co
  | [] => ([],[1])
  | c :: r =>
    let t := hom a b r
    (plus (sc c t.2) (0::t.1), linmul a b 0 t.2)

def trm : Co → Co
  | [] => []
  | c::r =>
    let p := trm r
    if c == 0 && p.isEmpty then [] else c::p

def diff (p q : Co) := plus p (sc (-1) q)
def top0 := (hi 0 1 terms0).1
def gP := (hi 2 1 terms2).1
def hP := (hi 2 1 terms2).2
def gM := (hi 2 (-1) terms2).1
def hM := (hi 2 (-1) terms2).2
def g0 := trm (diff top0 (plus (lo terms0).1 (lo terms2).1))
def h0 := sc (-1) (plus (lo terms0).2 (lo terms2).2)
def U := lp 1 2 35
def J := lp (-1) 2 35
def F := lp 1 7 36
def at7 : Co → Co × Co
  | [] => ([],[1])
  | c::r =>
    let t := at7 r
    (plus (sc c t.2) t.1, linmul 1 7 0 t.2)
def pot := (at7 pDat).1
def mDat := (List.range 57).map fun i => scaleH^2 * qDat.getD i 0 / ((i:ℤ)+1)
def vol := 2 * sm mDat
def charge := sc vol (plus pot (F [5588265600]))
def A0 := diff (F (plus (hom 1 2 gP).1 (U g0))) (U charge)
def A1 := F (hom 1 2 hP).1
def A2 := F (U h0)
def A3 := F (U [-(vol*weight)])
def A4 := sc (-1) A3
def L0 := diff (F (diff (J (hom 1 2 gP).1) (U (hom (-1) 2 gM).1))) (J (U charge))
def L1 := F (J (hom 1 2 hP).1)
def L2 := sc (-1) (F (U (hom (-1) 2 hM).1))
def L3 := J A3
def R0 := L0.reverse
def R1 := L1.reverse
def R2 := L2.reverse
def R3 := (L3 ++ List.replicate 57 0).reverse

noncomputable def fee (x : ℝ) :=
  Real.log (x+1/7) + P (1/(1+7*x)) + 0.055882656

noncomputable def full (x : ℝ) :=
  (∫ u in (-1:ℝ)..1, Q u * ((Real.log (x+|x+u|) + P (x/(x+|x+u|))) -
       (Real.log (x+1/7) + P (1/(1+7*x)) + 0.055882656)))

noncomputable def endVal (a s : ℤ) (ts : List PH) (x v : ℝ) :=
  v^57 * val (hi a s ts) (x/v) v

noncomputable def midVal (x : ℝ) :=
  val (lo terms0) x x + val (lo terms2) x x

noncomputable def endP (x : ℝ) := endVal 2 1 terms2 x (1+2*x)
noncomputable def endM (x : ℝ) := endVal 2 (-1) terms2 x (2*x-1)
noncomputable def endZ (x : ℝ) := endVal 0 1 terms0 x 1

noncomputable def bill (x : ℝ) := (vol:ℝ) * weight * fee x
noncomputable def factor : ℝ := (scaleH:ℝ)^2 * weight * 10000000000000


set_option maxRecDepth 8192 in
private theorem integral_rows_ok :
    terms0.all PH.ok = true ∧ terms2.all PH.ok = true := by decide +kernel


private def mirror : Co → Co
  | [] => []
  | a::r => a :: sc (-1) (mirror r)

private lemma mirror_ev (p : Co) (z : ℝ) : ev (mirror p) z = ev p (-z) := by
  induction p with
  | nil => rfl
  | cons a r ih =>
    rw [mirror, ev, ev_sc, ih, ev]
    push_cast
    ring

private def antiderivCheck : Co → Co
  | [] => []
  | a::r => plus (a::r) (0::antiderivCheck r)

private lemma antiderivCheck_deriv (p : Co) (z : ℝ) :
    HasDerivAt (fun t => t * ev p t) (ev (antiderivCheck p) z) z := by
  induction p with
  | nil => simpa [ev, antiderivCheck] using hasDerivAt_const (x:=z) (c:=(0:ℝ))
  | cons a r ih =>
    have hh := (hasDerivAt_id z).mul (ih.const_add (a : ℝ))
    rw [antiderivCheck, ev_pc, ev, ev]
    simpa only [ev, id_eq, Int.cast_zero, zero_add, one_mul] using! hh

set_option maxRecDepth 8192 in
private theorem integral_data :
    mirror qDat = qDat ∧ mirror mDat = mDat ∧
    antiderivCheck mDat = sc (scaleH^2) qDat ∧ qDat.length = 57 := by
  decide +kernel

theorem qDat_even (u : ℝ) : ev qDat (-u) = ev qDat u := by
  rw [← mirror_ev, integral_data.1]

theorem qDat_mass :
    (scaleH : ℝ)^2 * (∫ u in (-1:ℝ)..1, ev qDat u) = (vol : ℝ) := by
  have hd (t : ℝ) : HasDerivAt (fun u => u * ev mDat u) ((scaleH : ℝ)^2 * ev qDat t) t := by
    have hh := antiderivCheck_deriv mDat t
    rw [integral_data.2.2.1, ev_sc, Int.cast_pow] at hh
    exact hh
  have he : ev mDat (-1) = ev mDat 1 := by rw [← mirror_ev, integral_data.2.1]
  rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((continuous_const.mul (cont qDat)).intervalIntegrable _ _), he,
      vol, Int.cast_mul, ev_sm]
  push_cast
  ring

private noncomputable def inner (x v : ℝ) :=
  ev scaled (x/v) + ev lDat (x/v) * Real.log v

private noncomputable def branch (a : ℤ) (x v : ℝ) :=
  ev qDat (v-a*x) * inner x v

private noncomputable def output (x u : ℝ) :=
  ev qDat u * inner x (x + |x+u|)

private lemma inner_cont (x v : ℝ) (hv : 0 < v) : ContinuousAt (inner x) v := by
  have hd : ContinuousAt (fun t : ℝ => x / t) v := continuousAt_const.div continuousAt_id hv.ne'
  exact ((cont scaled).continuousAt.comp hd).add
    (((cont lDat).continuousAt.comp hd).mul (Real.continuousAt_log hv.ne'))

private lemma output_cont (x : ℝ) (hx : 0 < x) : Continuous (output x) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hd : ContinuousAt (fun t : ℝ => x + |x+t|) u := by fun_prop
  exact (cont qDat).continuousAt.mul ((inner_cont x (x + |x+u|) (by positivity)).comp (f := fun t => x + |x+t|) hd)

private lemma branch_int (a : ℤ) (x l r : ℝ) (hl : 0 < l) (hr : 0 < r)
    (ok : (build a 0 scaled lDat qDat).all PH.ok = true) :
    (∫ v in l..r, branch a x v) =
      phi x 0 (build a 0 scaled lDat qDat) r - phi x 0 (build a 0 scaled lDat qDat) l := by
  have hv : ∀ v ∈ uIcc l r, 0 < v := fun _ h => lt_of_lt_of_le (lt_min hl hr) h.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro v h
    have hh := build_deriv a 0 scaled lDat qDat x v (hv v h) ok
    rw [pow_zero, one_mul] at hh
    exact hh
  · apply ContinuousOn.intervalIntegrable
    intro v h
    have hs : ContinuousAt (fun t : ℝ => t - a*x) v := by fun_prop
    exact (((cont qDat).continuousAt.comp hs).mul (inner_cont x v (hv v h))).continuousWithinAt

private lemma split_bill (x : ℝ) (hx : 0 < x) :
    factor * full x = (∫ u in (-1:ℝ)..1, output x u) - bill x := by
  have hbill : bill x = ∫ u in (-1:ℝ)..1, ev qDat u * ((scaleH : ℝ)^2 * weight * fee x) := by
    rw [intervalIntegral.integral_mul_const, bill, ← qDat_mass]
    ring
  have hi : IntervalIntegrable (fun u => ev qDat u * ((scaleH : ℝ)^2 * weight * fee x))
      volume (-1) 1 := ((cont qDat).mul continuous_const).intervalIntegrable _ _
  rw [hbill, ← intervalIntegral.integral_sub
      ((output_cont x hx).intervalIntegrable _ _) hi, full,
      ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [factor, output, inner, Q, P, scaled, fee, lDat]
  rw [ev_sc, ev, ev, Int.cast_mul, Int.cast_pow,
      show (weight : ℝ) = 100000000000 by norm_num [weight] ]
  ring


private theorem on_positive (x l : ℝ) (hl : -x ≤ l) (hl1 : l ≤ 1) :
    (∫ u in l..1, output x u) = ∫ v in (l+2*x)..(1+2*x), branch 2 x v := by
  rw [← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hl1] at hu
  change output x u = branch 2 x (u+2*x)
  rw [output, branch, abs_of_nonneg (by linarith [hu.1] : 0 ≤ x+u),
      show x+(x+u)=u+2*x by ring, show ((2 : ℤ) : ℝ) = 2 by norm_num,
      add_sub_cancel_right]

private theorem on_negative (x : ℝ) (h : x < 1) :
    (∫ u in (-1:ℝ)..(-x), output x u) = ∫ v in x..1, branch 0 x v := by
  calc
    _ = ∫ u in (-1:ℝ)..(-x), branch 0 x (-u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith : (-1:ℝ) ≤ -x)] at hu
      change output x u = branch 0 x (-u)
      rw [output, branch, abs_of_nonpos (by linarith [hu.2] : x+u ≤ 0),
          show x + -(x+u) = -u by ring, Int.cast_zero, zero_mul, sub_zero, qDat_even]
    _ = _ := by rw [intervalIntegral.integral_comp_neg, neg_neg, neg_neg]

private theorem zero_branch (x : ℝ) (hx : 0 < x) :
    (∫ v in x..1, branch 0 x v) = endZ x - val (lo terms0) x x := by
  have hh := branch_int 0 x x 1 hx one_pos integral_rows_ok.1
  change _ = phi x 0 terms0 1 - phi x 0 terms0 x at hh
  have len : terms0.length = 57 := (build_length ..).trans integral_data.2.2.2
  rw [hh, hi_eq 0 1 _ _ _ one_pos (by norm_num), len, lo_eq _ _ hx]
  rfl

private theorem plus_branch (x l : ℝ) (hx : 0 < x) (hl : 0 < l) :
    (∫ v in l..(1+2*x), branch 2 x v) = endP x - phi x 0 terms2 l := by
  have hh := branch_int 2 x l (1+2*x) hl (by positivity) integral_rows_ok.2
  change _ = phi x 0 terms2 (1+2*x) - phi x 0 terms2 l at hh
  have len : terms2.length = 57 := (build_length ..).trans integral_data.2.2.2
  rw [hh, hi_eq 2 1 _ _ _ (by positivity) (by norm_num), len]
  rfl

theorem small_full (x : ℝ) (hx : 0 < x) (h : x < 1) :
    factor * full x = endP x + endZ x - midVal x - bill x := by
  rw [split_bill x hx, ← intervalIntegral.integral_add_adjacent_intervals
        ((output_cont x hx).intervalIntegrable (-1) (-x))
        ((output_cont x hx).intervalIntegrable (-x) 1),
      on_negative x h, on_positive x (-x) le_rfl (by linarith),
      show -x + 2*x = x by ring, zero_branch x hx, plus_branch x x hx hx, lo_eq _ x hx, midVal]
  ring

theorem large_full (x : ℝ) (hx : 1 ≤ x) :
    factor * full x = endP x - endM x - bill x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < 2*x-1 := by linarith
  have len : terms2.length = 57 := (build_length ..).trans integral_data.2.2.2
  rw [split_bill x hx0, on_positive x (-1) (by linarith) (by norm_num),
      show -1+2*x = 2*x-1 by ring, plus_branch _ _ hx0 hl,
      hi_eq 2 (-1) _ _ _ hl (by push_cast; ring), len]
  rfl

end LInt

namespace LInt

private lemma ev_linmul121 (a b c : ℤ) (p : Co) (x : ℝ) :
    ev (linmul a b c p) x = c + (a+b*x) * ev p x := by
  induction p generalizing c with
  | nil => simp [linmul,ev]
  | cons d p ih =>
    rw [linmul,ev,ih,ev]
    push_cast
    ring

lemma ev_lp (a b : ℤ) (n : ℕ) (p : Co) (x : ℝ) :
    ev (lp a b n p) x = ((a:ℝ)+b*x)^n * ev p x := by
  induction n generalizing p with
  | zero => simp [lp]
  | succ n ih =>
    rw [lp,ih,ev_linmul121,Int.cast_zero,zero_add,pow_succ,mul_assoc]

/-- At each Horner step we retain one extra power of the denominator.
This lets the recurrence start at the empty list. -/
private lemma hom_step121 (d t a u v : ℝ) (n : ℕ) (hd : d ≠ 0)
    (ih : d*u = d^n*v) :
    d * (a*d^n + t*u) = d^(n+1) * (a + t/d * v) := by
  calc
    _ = a*d^(n+1) + t*(d*u) := by ring
    _ = _ := by rw [ih,pow_succ]; field_simp

private lemma hom_cancel121 (p : Co) (d t u : ℝ) (hd : d ≠ 0)
    (h : d*u = d^p.length * ev p t) :
    u = d^(p.length-1) * ev p t := by
  apply mul_left_cancel₀ hd
  rw [h]
  cases p with
  | nil => simp [ev]
  | cons a r => simp only [List.length_cons,Nat.add_sub_cancel,pow_succ]; ring

lemma ev_hom (a b : ℤ) (p : Co) (x : ℝ) (h : (a:ℝ)+b*x ≠ 0) :
    ev (hom a b p).1 x = ((a:ℝ)+b*x)^(p.length-1) * ev p (x / ((a:ℝ)+b*x)) := by
  let d := (a:ℝ)+b*x
  have aux : ev (hom a b p).2 x = d^p.length ∧
      d * ev (hom a b p).1 x = d^p.length * ev p (x/d) := by
    induction p with
    | nil => simp [hom,ev]
    | cons c r ih =>
      simp only [hom,ev_linmul121,Int.cast_zero,zero_add,ev_pc,ev_sc,ev,ih.1,List.length_cons]
      exact ⟨by rw [pow_succ',show (a:ℝ)+b*x = d from rfl],
        hom_step121 d x c _ _ _ h ih.2⟩
  exact hom_cancel121 p d _ _ h aux.2

lemma ev_at7 (p : Co) (x : ℝ) (h : 1+7*x ≠ 0) :
    ev (at7 p).1 x = (1+7*x)^(p.length-1) * ev p (1 / (1+7*x)) := by
  let d := 1+7*x
  have aux : ev (at7 p).2 x = d^p.length ∧
      d * ev (at7 p).1 x = d^p.length * ev p (1/d) := by
    induction p with
    | nil => simp [at7,ev]
    | cons c r ih =>
      simp only [at7,ev_linmul121,Int.cast_zero,Int.cast_one,Int.cast_ofNat,zero_add,
        ev_pc,ev_sc,ev,ih.1,List.length_cons]
      exact ⟨by rw [pow_succ',show 1+7*x = d from rfl],
        by simpa only [one_mul] using hom_step121 d 1 c _ _ _ h ih.2⟩
  exact hom_cancel121 p d _ _ h aux.2

lemma ev_trm (p : Co) (x : ℝ) : ev (trm p) x = ev p x := by
  induction p with
  | nil => rfl
  | cons c r ih =>
    rw [trm]
    split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at h
      rw [ev,ev,← ih,h.1,h.2,ev]
      simp
    · rw [ev,ev,ih]

private lemma ev_append121 (p : Co) (c : ℤ) (x : ℝ) :
    ev (p ++ [c]) x = ev p x + c*x^p.length := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    rw [List.cons_append,ev,ev,ih,List.length_cons,pow_succ]
    ring

lemma ev_rev (p : Co) (x : ℝ) (h : x ≠ 0) :
    ev p.reverse x = x^(p.length-1) * ev p (1/x) := by
  apply hom_cancel121 _ _ _ _ h
  induction p with
  | nil => simp [ev]
  | cons c r ih =>
    rw [List.reverse_cons,ev_append121,List.length_reverse,List.length_cons,ev,add_comm]
    simpa only [one_mul] using hom_step121 x 1 c _ _ _ h ih

lemma ev_pad (p : Co) (n : ℕ) (x : ℝ) :
    ev (p ++ List.replicate n 0) x = ev p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ',← List.append_assoc,ev_append121,ih]
    simp

end LInt

namespace LInt
noncomputable def Uv (x : ℝ) := (1+2*x)^35
noncomputable def Jv (x : ℝ) := (2*x-1)^35
noncomputable def Fv (x : ℝ) := (1+7*x)^36

lemma ev_diff (p q : Co) (x : ℝ) : ev (diff p q) x = ev p x - ev q x := by
  rw [diff,ev_pc,ev_sc]
  push_cast
  ring

lemma evU (p : Co) (x : ℝ) : ev (U p) x = Uv x * ev p x := by
  rw [U,ev_lp,Uv]
  norm_num
lemma evJ (p : Co) (x : ℝ) : ev (J p) x = Jv x * ev p x := by
  rw [J,ev_lp,Jv,sub_eq_neg_add]
  norm_num
lemma evF (p : Co) (x : ℝ) : ev (F p) x = Fv x * ev p x := by
  rw [F,ev_lp,Fv]
  norm_num

lemma end_aux (a b : ℤ) (ts : List PH) (v x : ℝ) (hv : v = (a:ℝ)+b*x)
    (hp : v ≠ 0) (hg : (hi b a ts).1.length = 93) (hh : (hi b a ts).2.length = 93) :
    ev (hom a b (hi b a ts).1).1 x + ev (hom a b (hi b a ts).2).1 x * Real.log v =
      v ^ 35 * endVal b a ts x v := by
  have hn : (a:ℝ)+b*x ≠ 0 := hv ▸ hp
  rw [ev_hom _ _ _ _ hn,ev_hom _ _ _ _ hn,hg,hh,←hv,endVal,val]
  rw [←mul_assoc (v^35),←pow_add]
  norm_num only
  ring

lemma p_eq (x : ℝ) (hx : 0 < x) (hg : gP.length = 93) (hh : hP.length = 93) :
    ev (hom 1 2 gP).1 x + ev (hom 1 2 hP).1 x * Real.log (1+2*x) = Uv x * endP x :=
  end_aux 1 2 terms2 _ _ (by norm_num) (by positivity) hg hh

lemma m_eq (x : ℝ) (hx : 1 ≤ x) (hg : gM.length = 93) (hh : hM.length = 93) :
    ev (hom (-1) 2 gM).1 x + ev (hom (-1) 2 hM).1 x * Real.log (2*x-1) = Jv x * endM x :=
  end_aux (-1) 2 terms2 _ _ (by norm_num; ring) (by linarith) hg hh

lemma middle_eq (x : ℝ) :
    ev g0 x + ev h0 x * Real.log x = endZ x - midVal x := by
  rw [g0,h0,ev_trm,ev_diff,ev_pc,ev_sc,ev_pc,top0,endZ,endVal,midVal,val,val,val]
  rw [Real.log_one,div_one,one_pow]
  push_cast
  ring

lemma charge_eq (x : ℝ) (hx : 0 < x) :
    ev charge x + Fv x * (vol:ℝ) * weight * (Real.log (1+7*x) - Real.log 7) =
      Fv x * bill x := by
  have hf : 1+7*x ≠ 0 := by positivity
  have hp : ev pot x = Fv x * ev pDat (1/(1+7*x)) := by
    rw [pot,ev_at7 _ _ hf,show pDat.length=37 by decide]
    rfl
  have hh : Real.log (x+1/7) = Real.log (1+7*x) - Real.log 7 := by
    rw [← Real.log_div hf (by norm_num), show x+1/7=(1+7*x)/7 by ring]
  rw [charge,ev_sc,ev_pc,hp,evF,ev,ev,bill,fee,hh,P]
  have hw : (weight:ℝ) = 100000000000 := by norm_num [weight]
  rw [hw]
  push_cast
  ring

lemma evA3 (x : ℝ) :
    ev A3 x = -(Fv x * Uv x * (vol:ℝ) * weight) := by
  rw [A3,evF,evU,ev,ev]
  push_cast
  ring

lemma evA4 (x : ℝ) : ev A4 x = -ev A3 x := by
  rw [A4,ev_sc]
  norm_num

end LInt

namespace LInt
structure Dimensions : Prop where
  gp : gP.length = 93
  hp : hP.length = 93
  gm : gM.length = 93
  hm : hM.length = 93
  l0 : L0.length = 164
  l1 : L1.length = 164
  l2 : L2.length = 164
  l3 : L3.length = 107

noncomputable def sf (x : ℝ) :=
  ev A0 x + ev A1 x * Real.log (1+2*x) + ev A2 x * Real.log x +
    ev A3 x * Real.log (1+7*x) + ev A4 x * Real.log 7

noncomputable def lf (x : ℝ) :=
  ev L0 x + ev L1 x * Real.log (1+2*x) + ev L2 x * Real.log (2*x-1) +
    ev L3 x * Real.log (1+7*x) - ev L3 x * Real.log 7

noncomputable def rf (w : ℝ) :=
  ev R0 w + ev R1 w * Real.log (2+w) + ev R2 w * Real.log (2-w) +
    ev R3 w * Real.log (7+w) - ev R3 w * Real.log 7

lemma sf_eq (d : Dimensions) (x : ℝ) (hx : 0 < x) (h : x < 1) :
    sf x = Fv x * Uv x * (factor * full x) := by
  rw [sf,small_full x hx h,A0,A1,A2,ev_diff,evF,ev_pc,evU,evU,evF,evF,evU,evA4,evA3]
  linear_combination Fv x * p_eq x hx d.gp d.hp + Fv x * Uv x * middle_eq x -
    Uv x * charge_eq x hx

lemma evL3 (x : ℝ) :
    ev L3 x = -(Jv x * Fv x * Uv x * (vol:ℝ) * weight) := by
  rw [L3,evJ,evA3]
  ring

lemma lf_eq (d : Dimensions) (x : ℝ) (hx : 1 ≤ x) :
    lf x = Fv x * Uv x * Jv x * (factor * full x) := by
  have hp : 0 < x := by linarith
  rw [lf,large_full x hx,L0,L1,L2,ev_diff,evF,ev_diff,evJ,evU,evJ,evU,
    evF,evJ,ev_sc,evF,evU,evL3]
  push_cast
  linear_combination Fv x * Jv x * p_eq x hp d.gp d.hp -
    Fv x * Uv x * m_eq x hx d.gm d.hm - Jv x * Uv x * charge_eq x hp

lemma evR3 (d : Dimensions) (w : ℝ) (h : w ≠ 0) :
    ev R3 w = w^163 * ev L3 (1/w) := by
  rw [R3,ev_rev _ _ h,ev_pad,List.length_append,List.length_replicate,d.l3]

lemma R3_sign (d : Dimensions) (w : ℝ) (hw : w ∈ Set.Ioc (0:ℝ) 1) :
    ev R3 w ≤ 0 := by
  have hw0 := hw.1
  have hw1 : 1 ≤ 1 / w := (le_div_iff₀ hw0).mpr (by simpa using hw.2)
  have he : 0 < 2*(1/w) - 1 := by linarith
  have hv : (0:ℝ) < vol := by exact_mod_cast (show (0:ℤ) < vol by decide +kernel)
  have he' : (0:ℝ) < weight := by norm_num [weight]
  rw [evR3 d _ hw0.ne',evL3,Jv,Fv,Uv,mul_neg,neg_nonpos]
  positivity

lemma rf_eq (d : Dimensions) (x : ℝ) (hx : 1 ≤ x)
    (hz : ∀ w : ℝ, ev R1 w + ev R2 w + ev R3 w = 0) :
    rf (1/x) = (1/x)^163 * lf x := by
  have hp : 0 < x := by linarith
  have hi : 1/x ≠ 0 := by positivity
  have e0 : ev R0 (1/x) = (1/x)^163 * ev L0 x := by
    rw [R0,ev_rev _ _ hi,d.l0,one_div_one_div]
  have e1 : ev R1 (1/x) = (1/x)^163 * ev L1 x := by
    rw [R1,ev_rev _ _ hi,d.l1,one_div_one_div]
  have e2 : ev R2 (1/x) = (1/x)^163 * ev L2 x := by
    rw [R2,ev_rev _ _ hi,d.l2,one_div_one_div]
  have e3 := evR3 d _ hi
  rw [one_div_one_div] at e3
  have sumh := hz (1/x)
  rw [e1,e2,e3] at sumh
  have hp1 : 2+1/x = (1+2*x)/x := by field_simp; ring
  have hp2 : 2-1/x = (2*x-1)/x := by field_simp
  have hp3 : 7+1/x = (1+7*x)/x := by field_simp; ring
  rw [rf,e0,e1,e2,e3,hp1,hp2,hp3,Real.log_div (by positivity) hp.ne',
    Real.log_div (by linarith : 2*x-1 ≠ 0) hp.ne',Real.log_div (by positivity) hp.ne',lf]
  linear_combination -Real.log x * sumh

theorem certificate (d : Dimensions)
    (hz : ∀ w : ℝ, ev R1 w + ev R2 w + ev R3 w = 0)
    (small : ∀ x ∈ Set.Ioo (0:ℝ) 1, sf x ≤ 0)
    (large : ∀ w ∈ Set.Ioc (0:ℝ) 1, rf w ≤ 0) (x : ℝ) (hx : 0 < x) :
    full x ≤ 0 := by
  have f : 0 < factor := by norm_num [factor,scaleH,weight]
  have a : 0 < Fv x := by unfold Fv; positivity
  have b : 0 < Uv x := by unfold Uv; positivity
  apply nonpos_of_mul_nonpos_right _ f
  rcases lt_or_ge x 1 with h|h
  · have hh := small x ⟨hx,h⟩
    rw [sf_eq d x hx h] at hh
    exact nonpos_of_mul_nonpos_right hh (mul_pos a b)
  · have he : 0 < 2*x-1 := by linarith
    have c : 0 < Jv x := by unfold Jv; positivity
    have hh := large (1/x) ⟨by positivity, (div_le_iff₀ hx).mpr (by simpa using h)⟩
    rw [rf_eq d x h hz,lf_eq d x h] at hh
    exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hh (by positivity))
      (mul_pos (mul_pos a b) c)

end LInt

namespace QBounds

/-!
The certificates work in the variable z = u². We use integer coefficients
throughout, clearing the Taylor denominators before comparing the two polynomials.
The two projective substitutions have parameters (a,b) = (0,1) and (1,2).
Coefficientwise domination after substitution proves both signs at once.
-/
open LInt LyapPotential

def qz : Co := [9999999999995, -244999999992780, 3001249998131480, -24510208133768160, 150125014405882240, -735612202186566144, 3003740957788033024, -10512939775902162944, 32193886535655030784, -87618992915489751040, 214509315927145185280, -476774410702007828480, 968274383608425218048, -1803007540158999298048, 3078447215482889043968, -4802423988672383680512, 6797956928178145460224, -8647546122980179312640, 9771667829490137956352, -9682591605903211888640, 8295629408607267717120, -6050436378873907118080, 3689873334564917608448, -1840701388074684252160, 729768772381161029632, -220719728887567745024, 47758422248450424832, -6575255455960924160, 432345564227567616]

def scale (a : ℤ) (p : Co) := p.map (a * ·)

def padd : Co → Co → Co
  | [], q => q
  | a::p, q => (a+q.headD 0)::padd p q.tail

def prodLin (a b : ℤ) (p : Co) := padd (scale a p) (0::scale b p)

def hom (a b : ℤ) : Co → Co × Co
  | [] => ([0],[1])
  | c::cs =>
    let r := hom a b cs
    let d := prodLin 2 2 r.2
    (padd (scale c d) (prodLin a b r.1), d)

def dominates : Co → Co → Bool
  | [], [] => true
  | [], _::_ => false
  | _::_, [] => false
  | x::p, y::q => decide (-y ≤ x) && decide (x ≤ y) && dominates p q

def pass (a b B : ℤ) (p : Co) :=
  let r := hom a b p
  dominates r.1 (scale B r.2)

/-- Coefficients of 2ⁿ n! times the order n exponential polynomial at 49x/2. -/
def td : ℕ → Co
  | 0 => [1]
  | n+1 => scale (2*(n+1 : ℤ)) (td n) ++ [49^(n+1)]

def reflectP : Co → Co
  | [] => []
  | c::cs => padd [c] (prodLin 1 (-1) (reflectP cs))

def den : ℤ := (td 76).foldr (· + ·) 0

/-- Integer numerator of T76(z) minus Q(u), with denominator 10¹³ den. -/
def err := padd (scale 10000000000000 (reflectP (td 76))) (scale (-den) qz)

lemma ev_scale (a : ℤ) (p : Co) (z : ℝ) :
    ev (scale a p) z = a * ev p z := by
  induction p with
  | nil => simp [scale, ev]
  | cons c cs ih =>
    change ev (a*c :: scale a cs) z = _
    rw [ev, ev, ih, Int.cast_mul]
    ring

lemma ev_padd (p q : Co) (z : ℝ) :
    ev (padd p q) z = ev p z + ev q z := by
  induction p generalizing q with
  | nil => simp [padd, ev]
  | cons c cs ih => cases q <;> simp [padd, ev, ih, List.headD]; ring

lemma ev_prodLin (a b : ℤ) (p : Co) (z : ℝ) :
    ev (prodLin a b p) z = (a+b*z)*ev p z := by
  rw [prodLin,ev_padd,ev,ev_scale,ev_scale,Int.cast_zero]
  ring

lemma ev_append_one (p : Co) (c : ℤ) (z : ℝ) :
    ev (p ++ [c]) z = ev p z + c*z^p.length := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    rw [List.cons_append,ev,ev,ih,List.length_cons,pow_succ]
    ring

lemma ev_reflectP (p : Co) (z : ℝ) : ev (reflectP p) z = ev p (1-z) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    rw [reflectP,ev_padd,ev_prodLin,ih,ev,ev,ev]
    push_cast
    ring

lemma ev_fold (p : Co) : (p.foldr (· + ·) 0 : ℤ) = ev p 1 := by
  induction p <;> simp_all [ev]

/-- The projective substitution z = (a+b*t)/(2+2*t) takes t ≥ 0 to a half-interval.
The denominator polynomial produced with the numerator is strictly positive. -/
lemma hom_correct (a b : ℤ) (p : Co) (t z : ℝ) (ht : 0 ≤ t)
    (hz : (a:ℝ)+b*t = (2+2*t)*z) :
    ev (hom a b p).1 t = ev (hom a b p).2 t * ev p z ∧
    0 < ev (hom a b p).2 t := by
  induction p with
  | nil => simp [hom,ev]
  | cons c cs ih =>
    simp only [hom,ev_padd,ev_prodLin,ev_scale,ev,Int.cast_ofNat,ih.1,hz]
    exact ⟨by ring, mul_pos (by positivity) ih.2⟩

lemma dominates_bound (p q : Co) (h : dominates p q = true) (t : ℝ) (ht : 0 ≤ t) :
    |ev p t| ≤ ev q t := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [ev, dominates]
  | cons x p ih =>
    cases q with
    | nil => simp [dominates] at h
    | cons y q =>
      simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at h
      have xy : |(x:ℝ)| ≤ y := abs_le.mpr (by exact_mod_cast h.1)
      rw [ev,ev]
      refine (abs_add_le _ _).trans (add_le_add xy ?_)
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (ih q h.2) ht

lemma pass_bound (a b B : ℤ) (p : Co) (h : pass a b B p = true)
    (t z : ℝ) (ht : 0 ≤ t) (hz : (a:ℝ)+b*t = (2+2*t)*z) :
    |ev p z| ≤ (B:ℝ) := by
  have H := dominates_bound (hom a b p).1 (scale B (hom a b p).2) h t ht
  obtain ⟨e,hpos⟩ := hom_correct a b p t z ht hz
  rw [e,abs_mul,abs_of_pos hpos,ev_scale,mul_comm (B:ℝ)] at H
  exact le_of_mul_le_mul_left H hpos

lemma closed_bound (p : Co) (B : ℤ) (l : pass 0 1 B p = true)
    (r : pass 1 2 B p = true) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |ev p z| ≤ (B:ℝ) := by
  have cont : Continuous (ev p) := by
    clear l r
    induction p with
    | nil => exact continuous_const
    | cons c cs ih =>
      change Continuous (fun x : ℝ => (c:ℝ)+x*ev cs x)
      exact continuous_const.add (continuous_id.mul ih)
  have ss : Set.Ico (0:ℝ) 1 ⊆ {x : ℝ | |ev p x| ≤ (B:ℝ)} := by
    rintro x ⟨hx,hx1⟩
    by_cases h : x < 1 / 2
    · have hp : 0 < 1-2*x := by linarith
      refine pass_bound 0 1 B p l (2*x/(1-2*x)) x (by positivity) ?_
      push_cast
      field_simp
      ring
    · have hn : 0 ≤ 2*x-1 := by linarith
      have hp : 0 < 2-2*x := by linarith
      refine pass_bound 1 2 B p r ((2*x-1)/(2-2*x)) x (by positivity) ?_
      push_cast
      field_simp
      ring
  have he := closure_minimal ss (isClosed_le cont.abs continuous_const)
  rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)] at he
  exact he hz

lemma td_length (n : ℕ) : (td n).length = n+1 := by
  induction n <;> simp_all [td, scale]

lemma td_eval (n : ℕ) (x : ℝ) :
    ev (td n) x = 2^n * (n.factorial:ℝ) *
      ∑ j ∈ Finset.range (n+1), (49/2*x)^j / (j.factorial:ℝ) := by
  induction n with
  | zero => simp [td,ev]
  | succ n ih =>
    have hn : ((n+1).factorial : ℝ) ≠ 0 := by positivity
    have last : (2:ℝ)^(n+1) * ((n+1).factorial : ℝ) *
        ((49/2*x)^(n+1) / ((n+1).factorial:ℝ)) = 49^(n+1) * x^(n+1) := by
      rw [mul_assoc,mul_div_cancel₀ _ hn,← mul_pow,← mul_pow]
      ring
    rw [td,ev_append_one,ev_scale,ih,Finset.sum_range_succ _ (n+1),mul_add _ _ (_ / _),last]
    have hl (a : ℤ) : (scale a (td n)).length = n+1 := by
      simp only [scale,List.length_map,td_length]
    rw [hl,Nat.factorial_succ,pow_succ (2:ℝ)]
    push_cast
    ring

def stretch : Co → Co
  | [] => []
  | c::cs => c::0::stretch cs

lemma ev_stretch (p : Co) (x : ℝ) : ev (stretch p) x = ev p (x^2) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    rw [stretch,ev,ev,ev,ih,Int.cast_zero]
    ring

lemma qeval (x : ℝ) : ev qDat x = ev qz (x^2) := by
  have hp : qDat ++ [0] = stretch qz := by decide +kernel
  rw [← ev_stretch,← hp,ev_append_one]
  simp

lemma T76_eq (z : ℝ) : T76 z = ev (td 76) (1-z) / (den:ℝ) := by
  have h : (den:ℝ) = ev (td 76) 1 := ev_fold _
  rw [h,td_eval,td_eval,mul_one,mul_div_mul_left _ _ (by positivity)]
  rfl

theorem certPL : pass 0 1 100000000000 pDat = true := by decide +kernel
theorem certPR : pass 1 2 100000000000 pDat = true := by decide +kernel
theorem certQL : pass 0 1 (90*den) err = true := by decide +kernel
theorem certQR : pass 1 2 (90*den) err = true := by decide +kernel

lemma den_pos : 0 < den := by decide +kernel

theorem pb (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |LInt.P z| ≤ 1 := by
  have h := closed_bound pDat _ certPL certPR z hz
  rw [P,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 100000000000)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 100000000000)).mpr
  rw [one_mul]
  exact_mod_cast h

set_option maxRecDepth 32000 in
theorem cmp (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    |LyapPotential.T76 (u^2) - LInt.Q u| ≤ 0.000000000009 := by
  have hsq : u^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hu.1)]⟩
  have h := closed_bound err _ certQL certQR (u^2) hsq
  have dp : 0 < (den:ℝ) := by exact_mod_cast den_pos
  have hpos : 0 < (den:ℝ)*10000000000000 := mul_pos dp (by norm_num)
  have e : T76 (u^2) - Q u = ev err (u^2) / ((den:ℝ)*10000000000000) := by
    rw [T76_eq,Q,qeval,err,ev_padd,ev_scale,ev_scale,ev_reflectP]
    push_cast
    field_simp
    ring
  rw [e,abs_div,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  push_cast at h
  linarith

end QBounds

namespace LInt.Ref
def A0 : Co := [-18798450431858325317910649142062247583434497696419368906587175585996800,-5995146035592050233118188792983015856751415095327374585434189005594828800,-938271534679064242465005134673080652257283665213917416844269872601995468800,-96045400835938232389036448743911791733371437352550416071659394934019967590400,-7234310551047616485257099168665520340641786483567383558771188948160669623500800,
-427250849329101340594112064472817827693191006531484049231089086126506301687808000,-20822946402397377744047995718821870516430429411558535748534387975024106206257971200,-841016245795166862175096791668897854615489551722687461953085959673852753051270758400,-30578629480350486218889807565991951855115436665471213160977615279207700655645895884800,-835976114898886229728080482432679232624574985169158937776937872869762615602467683123200,
-20151818707002050818690916603669032677407018972635908259973314231060477253371929645875200,-149267101462884264663600643011500864730498285974702836640342950860418014338544626313625600,6671307255227454262720440772217307502543939319285716454699095425726481208473348793768345600,303848229987930010079225696555615694733415528531126663196365599991722233381277143455665356800,-562504417448655569335106105103695158062580985891835323158642987290172621507450408623077785600,
-600275945513755761202485835422650819542782230628762302957627743284113636399275477213896304230400,-34218717774614351499138124454005234089111619053334809918803072854992964599205299008236945333043200,-1183583918201321820024715616951652425358142627807904208804408420476879067861920476944069570815180800,-28140860219421432542165574852212693242011062987597946424703792665872463361384958922681156440528076800,-415533075136400785368244441655666402686166539144203317384956271308652768842706281120124812907953766400,
-465844047828288875230203531246588557952330313892392854522546486234419970938617235818793755175192985600,181878837240917097066947534492522030977134139599320711570625416913694629759088173572260605287381181235200,6170649569432802098079187861220217761434861078947977931338448461852731313048794165200087212605216358400000,121083718548714816378987160455674288100945260885221343275995456918752725868111296042459570200507547688140800,1404828467255978341344749140597657276663923290620313686181666207723829354121110787657774155185521952211763200,
1211075498178999597779368130717234401320097017670756315902151318533526652897951966905389269139285992580710400,-353968182148387074306061754884068562333870464063657592851508120396625509263774469817709220464384700578086092800,-8696169214381881918358897216492497716484663673358449311495023700978526901619306307826793304385396035918894694400,-112150050369130489515845333887367581609366464526765193890869503185943921362778072897680223900729203732984981094400,-459303787494710791738144852039513267411641679112470106799591362518159843662406283613640517331085750932343249305600,
15269272304879882639066048035884617125964474694723506524421872102296861358765670710296430238149188786234279616512000,434348505136206814672631399565905293373773872231569083401843122802281187310971002647037637650563047997807830633676800,6359074840741714769583918228415757468266009490549908533224111941938280944160907361001865607003678475270539109185331200,55697810955300432633459872349056702106403403606580723859760611652916502520662944096880016927042692489111142152355635200,116324865819960322607561350457573985168604402863563998941180663558235205487616916028402279621008097996122215492255948800,
-5291519035904911926918695634092518666729445344022609936552878157659633270358378469382053271952687588055742364891322163200,-103239938674378516387234219047097376150209099415029152835077564736385220170049275068709779457575369753908478691683183411200,-1078391160777266318672481240698065408708952074813715009468487869901084747393844667215095899857660440636365968727722410393600,-6216770304332383377373460469358721903114894347240806415326481247548879638474560262942736750547094036226770016504467168460800,6319041445596825952009517948292999779196824335396838849486679672122171596566310633926542449639594540288567216467889401446400,
574895853685197579402693166334150928483092622032789948653811182031784950472249499833565544579009001848078955155430776706662400,6678416621247356696941404411969107640855642393131379473252654207894593520644747238775084517662090354521549480619748879273574400,39544568613227908203004690601698838822677246121781918762541613787895253390257616336467493827099646451784510982912669973560524800,18072832283943339054495001377534150453839968731361243673614267169656768279206531531899611023345115551998597762173815514698547200,-2167758409688245008163154055730119426726881183339953274867535000091402138333797239683102407862553837762938646648864880099822796800,
-23101281480509309914065468173380285871390307545084497954258437960515823180654007514451974470423095942638385308420686264265746022400,-109963301583253119074757596989199234926473058936683633857747326408280658272832354630357906218247882586332757855674250177451085004800,136029103112191825190348528999156478536267337876227688325138115697712427284806505942051428881269528910198860115418816707491017523200,6478323816526788129111042043475378013242938520730353464870521556129179193717966305058946195118919779724469349939602362698789421056000,49687695406185495287790036885576456871462660820091022052125350274615051812041180125279954016861291323753639051682382217993326900019200,
132540361723050524347768879584618088301940050943404907356292179812505766968711622264929880762869532638131030995255021824365671166771200,-972346476615658453258753930693130458466474513497557724738688895152537779750196070080367502560423694895205876410140850356091076634214400,-12404732766183777231846716494898740871514720880440977991100822326136735787565362395667511362612355645871919620407407460537387946554163200,-52273358188225146762073536145087348023716848016270622443072814176460048136709931520618471867068172681102380555902607039043113869062963200,95279288707825969893154657726014770840406622697006078975202469849541602406800496218675933881058245059510462721134286617579646521599590400,
2542005042666424725230388140742204654029933487163408273322644459979723714107682701044664792571374398493870116635278817709147507033899008000,13371807081725094580583134156869392266603130290237509612389617958891409259507754913080940010702157294687554591362915356035477616978191974400,-4135238056157646802522188849275516193840558925003888359794101716485127553406920406413409252591638810551579762117396046183164251428251238400,-514923622299740416887084617765611549113972449152128927722944845117468164027552115268479052001149384001279539177499440321316857552480659046400,-3347505950515165669256771350919188338963097990815181183666996060195575631266693449100447794588781556395391886627750156474616948532315160576000,
-4887985690015244484173749199639417737278597816472197889712839753050035664678407143513400803634562421871315151803763552442340186142327544217600,79616610152467352699125600739831018855773819778131899205281041075854687091121839755515435598812067806606426255718092936846018277440804093952000,703488730248859740188282165890488966692998716101544576009260496213046144450152080395535263860741269969998604644230642518289521191252853260288000,2317117712411617107818616462515324494221672031897332907558342744036122224866462780457075096730473272163544150887803859576087039481962355176243200,-5118013882085295664966434422611784901273986511944005277071618937054005474540355493442457783592265377573451619114625397178775408372384248574771200,
-98320028278550977674536800759788354767960819051340554557440106646465019994019788992173366546604047700905929579555012540341864397638917394582732800,-502109272643329677661949662659828406814629409113571595404084549584424374320379949216017637188658555628594825204743687339008226267343286728182988800,-730221815307127518123212803969517375075568619526656921327155900649304700242679634215853933099303463858507114458350025125810440496671410230394880000,7367581207639536340660288317644997911235642479496004641546717289998962101070619990741484152091290845908750697179836333972771154966357634936366694400,61322246143379134567323935222746531670902448557054883426992385895491756857470463296904695229618605532189119371991697381307195770143262014886956236800,
208362506018777324981523333035189646195299760076825028678825395522711738774269011878958443611732764143476191088143164059439919395557885430094154956800,-26631036923133571328292026995095304604341594493235235965342729478995938181061720132548486322588685742161815782645090255977535590020859337302343680000,-4155294135114486456549478375288916546886639178252837040769161036747908582069893996603863780568541863549711125752834287006160256527374071069883236352000,-22672652886619746476495162077013211173448377907453272619024658043944260345440389634726582696139825491300873175226265157963661722043716369488647343308800,-51532189280707903217828611140266140882191565280974594611380584318020974975345179991511891958511281371580100395116383757181009699262774174324502193766400,
98787201868124956114790100788479856854206550180367925210472618819182514332273502643083088684172287700122740739168210585524833222129358770963642895564800,1321091001851708185172029694277181341364030553922658183788249045611285132879019941443480582131276573726384061372205641053294913209872008504871022388838400,5260066693839350313181445141065375822165206984678615166143830328539702326427446383577560727613570910707618484433431875669954421985371388755173405884416000,7516127919798567636099289970073824673261256781534728625968353606879083083304915303960144377405075291789544702226161875632057931845791031309996271652044800,-34150813166515402068965470002794361579756919933215759320705715223761933206539012522625654903915314938125765788356375982971981697971749826220736644330291200,
-259045334081723039415858091618851344608528028163305765767485282070514095658458253295965439081260703605259330002284947129628499638821298237968941076971520000,-792757799825333868601262419794998404794418198327150225652371359033190692878268699604775441666550175249306497010398612172243154097759627113336267275134566400,-618638955320086178711975579807506911840913834440539280228240879134025946984668392195386601714824852054781659033301574501377489941504207116467363244933120000,5974172958478180359982246556727628813322709339265181827649734360973955519662923121038179704489928240187295594270607499266271559199044871402082143701670297600,32634532060549395818634414582940297772039858168612501649440276907475804168329680412525682491442947022030955203213299238265918035255987056359872421236310016000,
80237570822989278668014183685626031905934193440763590273992210213567551180772149578110651770764425191648169590028012425108039057585884085549430394320846848000,26937954489377000050861807851536113626358018933193513685271551596854361339747771398052963954474094934914347482810270663699403430302712897497036925723633254400,-614002683599937378623094319738267042612574646278789186306251980757520138613490374888237329923229589143365905605309809340997909647596026027753848184065595801600,-2705540535328425789596517279474711681879339232885365916556199434425266950835288302118807854289026806856057330219679683840148524036471740609363119901664870400000,-5667349125973776302459905130545659657941370594233550681065072729904960500040703901090450278221548790546832577551193825954880690128100785372821315876253230694400,
-919201808936713608749146156432936168067943983775283930665718449195470358082810171766896740643229054784080301176351021884226212957428878587490925665099081318400,38365134129671712278580472796762184732851088997601244783706500454327343504902183160706568019801453666479636877212139606877270373505704133901699165158812051046400,149246542298967931782467817835455758256086603016319182117227715804675702691746267115235408347528757646435179672519288636865477297150226840953349236800524124160000,289091168466784134246595108845651341638910495999186143205581942819292044488963888372167004608359136953439150366395374036285321137335793185538960889103167101337600,90575002347619497498235331901574637464035177905654172786344365141860373742686712225835683930637603500730753491076868034327946186848802629071955570179699428556800,
-1418772040491356858465412503553315826530265583747204784974226280633175917539429235381594936442551897048418330270252090264749855146590642786318207294895716460134400,-5409910028195983187059834657629583775973173068369810516993919203973201448852511421373951101799463175943227427546998715759672361426715264684018349233824328790835200,-10648538495857567362539382448187408583363771937272903628873139419552078287138553330967268458471328739295368676252650749020063882868436474250079685252994222260224000,-7690919036621116851836146456752116619080555293222046098110957890233794499065980500497290277916827090918340996136502847920146165820478524533000666830939935159091200,26538028698348826270911220950908865978205645787621363674686549975718612172937075786985853507140228566337546721653352026895521058429719403231504351541948207385804800,
120389552734678372406357119747313847480502940119719578430866783070002182103501161234661658431800223900716029480503333731468146474137615832955436257940004936666316800,264091252527821887669165528124106559030693491527716118521924145661202709722536114831994859134698750830633418358116234505893528500684400442983323333412578602568908800,324017880317843614981799982027119699266646453238405660758442694759498530508178295599426318967419360827587341713467714426960338660665991125920874684065717479591116800,-35710446885572769646976538980143789752589246120619260270428235302234699992276354289035738050451267309113771085739562224370978036662354587594288599867139710097817600,-1287958219302360270913516558941954997736974466445503793888427490683564470696150631062742522731764573323427775149517051131969028886855956268351336101748227881041920000,
-3663736433327901918687691569826508141103436969813223206023630588223565602599389503306455222924203840308040823460533899759191866241989453239799347806549259310858240000,-6435306971831836274361569080386484064548016263087125946038920363885039683697917394007640124762380706647161608074358852933592773126069122846917928385056770385300684800,-7198816360846871216552544558403432601550331537010263719806998979367830446290886007391906689872795886712504704851726331293477447811020429395922365786221705475548774400,-1864497595578560869605432881027985843896655447392569444694059580713620539790778203109757865171949943178891274797461724445229667702257666330238257353790893413158092800,13987839537190293550495583483319968185917931319917330278108417584584960125178846669027394528618412731425894597999227911723247489672008911370677212075496569849878937600,
42498862547051454586461839381723857874374788104095748224124419444666375135062737680759328693408815531479157216871089268836630656542955427146280808214118235709112320000,80957525273327257392443948007592171523577837090133355257436591723665726431219185125469333469094443918804054705604807745898024318691000405395764351714323109862231244800,121199686568774814235577487891195337350660806220132333634457807012242134441144387458918939101255285311993349059376826941574749156134245910068487901361926676526032486400,152126723128231354724422394348454080001439393908941608948713860643371266708839051347976485255995841940397328898553690569983006679593014736683564182002229635557883904000,164470316181007876002047532983982263889092065404281958803132591215204434039614368086402060716517910106188641043908822391095069109841043397602343635440212897103137996800,
155123536482518642943339218845524018009354910996989752152428515661871222143560624967341698210765910882189652065273499415198763307301854003789499772308279484674473984000,128367447064248137664516415925866550981554767765320649326379371561896979181295483061495991967109438084924240303226094953460419736529053744932716675583867611280467558400,93337883635703537898906194747590959139019062499950693364029718773042782299891080327082934655271146748522294116904379209390814379169792748455104985332438726513734451200,59538221511885398977997865605796622058900474098162207193282393335275358127946015804736166342862190379549235933554919674958147253137783781232472567483085793985036288000,33177028718682827065260227141894052191695790638544374760791206606710123028116702311743861682713096344410532424919877089057946918432978518020097654875487786747979366400,
16040246517409094421886921798397462856693980323241801521732405589793129084733226200171335765743148893955874867975823376677908309544117394975771546417871496124196454400,6662637211147703994807126923148105548539262991404620114977164105170321959687723634026168417691999977399812835330276571787326632283131904406676303284295772384788480000,2345480237706059527709271783304040822925728894450933150525462025073174632892658115486870033427909327591309309600357982808924720791642367678170194105912705618123161600,686741597018141647039858637774350638334267155416730733074945463378153514258803920475935195486359783191890895695763551947151507460448724571694806170054416406675456000,162840488499766853731685815452878219210786474574653248377487405792458652262988498643411171897198910149076267736330640996543237109908835703711129606710387807984025600,
30059783327905088590317035053165324863409537402157039120759741025546347954685174673999521848184296530139412362096817746381625278261436051999494759296177708990464000,4054507906017433926406722602036440058197549725174585810735420339163745722053228716199029638540352322192913091013594112357188304103227716200886594131712257556480000,355558226689225751502240654123166099274397930463172224735941931493000122486418487297436878464901179179546631988463624216820054810618085533388929398562710408396800,15218075334175804134155101299815401905268675414359721076976391961552314905630882222806926277733387054417032414416096887488270190721693033889640019129506830745600]
def A1 : Co := [4830246158197085164113634806360076037405294523990921070080000000000000,1582317614515524264223714863322655720450834885035361722744431694118400000,254498256198141898925820950022921287666393713881809787749903485506124800000,26788737330036771567853843367389889868822111119745456909736341141821721600000,2075457616643249645556207466505954898432543817023532553539720869978688819200000,
126242217407226427287162564849723490945392029326149318003025622488229669875200000,6285153839145669664575693003671457272748783706537974895366328354441616805401600000,263703002361325766333652183150310626481401380243252340223131865197696659281766400000,9487400776608578258157652653858219146100820773935376960060554145273009477860044800000,292093930152480460190664946296273386045872583182751660081759183555060683834632345600000,
7424573837766060992672460174729596971445668016536055383082678724765922597199269785600000,141975893399882119487186208038900363878199231250263191105900155925385582147817079050240000,1698284765054672062055069069488029937137212211052324844926967540407756993720341212282880000,22200599267887702540153847703426082928673632630948984308598026005863584095213434798438400000,2303407442959904592885020518577030988471141552490461090613429342424104688819161026825523200000,
173463633658811289645140374951084752229006305669779090610486427265812241766893045961020129280000,7920690107075970950893596576567992698083631398607521471880070818817587044189412003234176122880000,244420429886133350346028032226136125886813009423987510977382782160900153846440049605082312156160000,4883540485164722689572192425294640473682610690363530334684566566448601405338996529313649159997440000,32637192370396649217914189658115269823360533842222508058649979275603563350675221087532080930457600000,
-1898857717349778678240171460351465672349257024439579050120699025259687579146186968740466252911452160000,-94188842742007224252946461218438839867439639968029701806030641421644495827942651432011905571942210560000,-2511062733086717171255213817988453282211878040914395308046420769242231226489848738064209912299057080320000,-44562758474445401618831648858011123343402584776374445003882404853797943095509793100183500058162353172480000,-448717544726946413226184352228979532397715677230819182275931714603056816844886699956609952265632140288000000,
2036433547974202163798925282102622018566946855543710258406647817472774385648674270747109599814784495319040000,199373956587016731491887605540317553055822167292138641655284483312525325426904701652830598569049884681973760000,4809990771242990907571260553476635695219756636616054460249932752468144342626814204466426151534745520387297280000,72176577567454097477325500512920045093284541676406972924133333636809484033351922065142398133173567540650557440000,643711923220820992022337214349980010730247324908554783207771716637815053430136677860464820294347023894314915840000,
-131070723828960162585712022600222140244308787314172702376546963565052008124659655459373307183141142227479244800000,-121267368789758035066369311800614198192089446618054698228719037792435274839367310652127290855895342865654036234240000,-2429032993304805996999108922036296985795163716127179102838197193948193734911991878549733979670770302395963570176000000,-28074431628031623461677487285637354165703148665122625160680263393507820677000717232627615035506137018588766170329600000,-172956270558216436823510180081870815256934916748624723970760402077554698497928682052286192201092747481970755434193920000,
576377605157202021738958127894476474634786756649202873210525791446991702298755710511060353652159553664687254722432000000,29457404523792836404656420531695099379422335996723490621000819150994208117585492337393585134068917411081845122472120320000,395541868207285233797154559143728747650089960891438499637077270369218232336602884365124791547773484053595149647834570240000,2944824322636945139450274342046190261941703893525260595570943639386072186867366538030500615182837291128493695110879441920000,5517045439180313472672841432348792869877830081843512122853598567932949885062180228240619353970935724095198117771059415040000,
-173032789401300291086848831238590550812765654890742358821737225629620293524605921753011471163717285686341845325979055902720000,-2633752232699251884428291272902159442291784774428185265452721525086346175976423407832455833628988347890523857012583212154880000,-19509570798858197534780734152969217912284511560567244877854724777429373433030804889071355026124407886581603287418744178933760000,-49109410461196398453823180973599949873241061803487874970439659304987289982058269189160155145853046928198497833005732842700800000,680091155113454010710394952077188681183426680251013452586268873769415652955481975147386872463270449265159231585385887034245120000,
10060732203457580876343445047076176091230510478489665717695876082995285115116128121373430664145760145281992338338814349166510080000,64127600104491902270533646371658343991767653373644603084295818375990065980218214650133153618797604389638246796998901102558576640000,99491686668569440787535104595237055203891582078808786953827338192468297125234996360052992116926411178597572612448624098903326720000,-2187292933340927229954970465762619124857841527993513010802111544742434755318840492305252589543624028527467576663604419249045504000000,-23683405199414984143776150523194283606468840319158788531270401443168622311845199305771402376532931446069867520446178984811686789120000,
-103408715121506969077130011041079525730587047245731104280328627097097640078616240554803841636614434933733882004018676157009782374400000,147006987989612146277071727795548521106310867817630191317241682826447971114738656977146880691738086244761214307885578610688099614720000,5162827433445271254959949982266009451557758608667031529941061390957593398081567848450137818626595173570746690169586923836188991160320000,31863517999171165841113182638795828695474360782674906850085430271268170719249649670638103103414184197727504093033445073416038163415040000,31443172551787509961356659191168349105596864089646999522466207159079474121576082477556159743068216408172698609962171559969246150656000000,
-950087717328304134063412183841957653307394346168814858333989628216879739112588342333583318875744271303857547439131136124337151037931520000,-7463642069820451776469431925116993967683678560842568373883900698655637544038766078155629980074643835793506565832259825149113595498332160000,-14770936047431751381140701959891406056334446112962556844588682126634548806814887689150531192166424999234537712441635804116929330261524480000,174062831810343305721796384148048648267635004824287148260575891410331117857982806985985763140934565750177733990092491181391807078884966400000,1713359765877230355691536835352846891690378873299657488011459965661097889502726839937130725066401067433399934570644778171781890118422364160000,
5550795250748353676930010553429496372485703306896906618616792108565747427259302975738963460990573160856627602255427961912421312428129648640000,-20666831231219346731047464070421151951668059479033537131251294316696693209785278005693852205195913257518024888261644525700763005343288524800000,-325141982349019294294841958994296346376961422966419442051205393529428066065186096608571702092672749763752145932032449277266636437371297464320000,-1568745764857814829693527504304952272852567503519087703435668687260514044519564274781164012472607208410809103325479212747862554350230941204480000,-846550610877971535424824790015335057011978698762954270504842278811353076766920835318814183654741207853960929207272186804101358106395457617920000,
38998047890479310773277667040849733447292335539329028782982580710513082877158860875001656003163451349114912592915755569985454923098155678433280000,277809226831707896064751796479973759076246012717459281940006795507208345109026262919078530008420879037947779283608378194715804239819467307089920000,784696872144782215324716709403285129692403850229193100222482776346497868209163676352752918578137834422943126138710669578965359839887309123092480000,-1801863372052451499094461461041635732973386406024721511960036403874839164691712104617605099425999017832149875877081293596348286649774880912834560000,-29117619222474471839910485749815066590824909878211618761242131477243043770916553841683642255916127264281958000613154874750587185955959923602882560000,
-136018881226691870976248727107890848976478492173901885601822517804482501496120772901022066339001157522085872016927203519383831829975914393181880320000,-198878332879896116481038250430223291313975857649489719516397587776052980923778354974791597231080849470654523200339887687371845341678930689901199360000,1523693984429438406384816812666814468745351261502631056811345993188273871938561007994339429540626514290387547308204651989250423142073462366341693440000,12280342642963312300080191933772551901707502521164955557088763301324840513610398152503558378509673226433102970429205026325317955145162230644154040320000,40616390470366850426801926276538514244717403256299546708530628442012523952684547466104521678211678060120796016063406725633410284656436595998421155840000,
12087241707173632622975072674343833681097796374967058500645667992602157184931614860626913129782387198370897232525630359820092140352321143549586309120000,-585244393278055854604849222459847051199935898493283095003555992062147751604731954505586457797019601465781299360524732490677796054889920764821781872640000,-3193533530252820635781148009001864781516696607286804766194482860952809924056460288919309511579741598064048384269616029664617321404093584431107046113280000,-7611634082786088480060168282272701951019679639764939024782335906102799116973842031796202209332364106646663490335943410978079029650244224404043407032320000,6412083466674996378137380436692250144814521869210909515404679536841213711348382223339219319476962620165141900573625699203008036198708970135574460497920000,
130289462892456059247120684472889306847459240613719226418296891214159527139715957791502910002455524945531816892864912534765885292423016581101085492510720000,533779407905913795028334539374656777736200184083367022316055816288639453159702159615342595068650829250293541355252050760281533514083893936455485216522240000,918938542246424420812348276612760104127259413152822403084612184608897730854667285020925458843344880906124127547920489548452009514508986105645016106926080000,-1860856969982939212311470578226748672646588552896633422964325371947446587287773559984338199251012965356899785440982744465663542281907865532393206684057600000,-18051915877467274107944207224137156273812740099513258073424737413703096547710217191278385120615134389648303054769343728892033993383893430288844132261560320000,
-59079560194731595816750480068485969674893097304554644475008972319320625096834236334460274767574129356262567770006033700307756509745990294788515678744739840000,-75173309897697446874941631018347957296863650615937855416085660756800197677146184337544640568479758574989172726137328497618149138066013890222194514943016960000,232924914347628306234058417792829442377612910779776746440716347984420814602929657900847213008737047135854382311773423022310511625166049813177606566680985600000,1605433752411927182085636908672348495674883307188772328725135570430655330399423397609113456243669046855219119419383651327910586108227131856700030385483939840000,4448359188713255480671604149339433544985301735452069024767276838171386074713714814683021555640543622710546086005198537135592261705582674950910166390422896640000,
4624583372358326879749407358022329414891547429532589038615035633687441457764045083570621531320640347545638995438035493144875260170061614697741973127608401920000,-15845896472148860554865986191383257506445502873564879914128882455468325075353819449642372051996350680554737280392336464065509856971914029429835735358662246400000,-92554280248640201786164762067259561698372406687020070988740281143609676752989237356332416337143619595010154893903011404797433043636562775151618360893023191040000,-232534106432414810965500132594670785690717661923807746119467984405797773720866564398840646327199122357869642873216286998380139173953148841732540602023212482560000,-240609999388353171457054444500239661276061951036126481859678285075386568195152960632389497220575188464358184235517349874862084164132449424982282223448521441280000,
575148434798384089510397964867723010672933845035402412139328683943818574262021599557983948827097256529585655044289060768884291558467641705752458470000678666240000,3397950733531080146271813180891922566636554547498004973689625426596246283710550486458049385526998611983560859484067218645403303066776316426793049185954887106560000,8406568929945823397564995592217098686692789635341202894856254759409868009776777729395675668358491154998198228030057449050859068212131934172607731105531198177280000,10351258116116473971969855085961837724741100327745074891798353143052402671497513797985021599537033069244589126523791286223289090010544410204419388850036455505920000,-7643627449354946042731891266540367431821108108490553472821228494275084228517999856072057806361444800301069420643346170977148402814140653210402478650209966489600000,
-73187689117051305756880416065428520831602866097796628508629653104725463285874535805300010373195152617832379207630778595285522315721247472218360402406739164528640000,-198011075119581625345787584576284215693158388916728350488300552743595368527532431965081779146046350527940102250744518201512200776491237278086265777977072633774080000,-309841790942660629792342587754073792950122621288743245096674530684683591450973420610149779926463158049741016268129932948786145875248101408331657359470124387532800000,-165004341046739688488467832101133038283421799695312706274725616924735916431796467732284900925558534601721983780547057880850407660101510440818002177210424418631680000,658547843088297074107755458232505401367786660592785944156274437054482419327263010922857610294642053890292790769673617495472970518464935581637843196867398451855360000,
2524528417150473910634613945492124155635142872846625458410072035045847725340015937218948684153406703879814796162120868642434548340536515679224435240243071727697920000,5159950510544710773532242394429483446629572593383122624551003270428666142474734400333496381205923007963108971360657513754720327172816198771786803118465063950745600000,6916805305969478815700729135950211254542693916618422472991736906880159661443183039194561332965099454070480651534205397489175134296983399044512432567228596674887680000,4445090649545165283176256456923988588266532800881774584037042436589818484870926130430960217976325274224778944231862658411954321263760828609503725846096600734105600000,-6510900686303015078055371722857548904749624824572450584762109747688098415452884199393664947551910417403946499487735974169329972861970334021874287542048924096266240000,
-28973383026085387696581964463211101295258795538871072925854085666587801154260873292362037419687266605393292984811089003282933292551436384046837538760501644587171840000,-62099255794282922537544869599372597026843636161057141209967156472491474029938338196650223244906333466139356183144484151429259406359968308663622515579475030179840000000,-99810386063228182415547777139331725934118151717866729906205187736130942415191834264656413486453244781350906764104500380223586027318045781577289340330807127630151680000,-132193856694424364384001557141456999509850714596775708460718645608336002595520337055305552394118979836682479450270537833606385879546430018293267535781655670622781440000,-149533707395799804262635572151480366571719877751736962062505169926382301898429233885423976548382893397994561762669212868079368914682969612861417564130728231221329920000,
-146847131379731139849698582565394423280170865008715535073870356738770330866023802399901223755080112463342400659507336856658998834172018821425375989759647036232171520000,-126139930645838987774328423251657010604109992145600515107550104761206877149834563333086558088501933826427592004697424540258321517360732371696273024394706141419929600000,-95012470487026000300606569811385534103007104899396524546603057429485350754403609692766730576019541388572185999351083635056337569306129834128940420802787976822128640000,-62694694496571409953666501138225199742037398466358839784834132390778930377675712194382658020626342902121123062932635274320853103847715708338229257298572579511992320000,-36103717716218576322353204649260426400377060793344308919768017940046936691163288598981186862241263290890075932855965772229248785786922082861630792297077153946664960000,
-18025938799707494202692716971328579907934527116318265355646304678256880715249210764954411360900025486110277231026227548034271380944417772029542558505590848529367040000,-7728411636621680536694395609021003734098767208317682008355969436354089189330568194789653939982957045620235760403013464404593025471572990726259521834144373260943360000,-2807293135374265442523318904760767730409111117962250772358797254895724435380605545994469655734184998422144555300991122184877263803016167036706343908939336588984320000,-847951308251979514103461693886404435303779882475925929003014379471596700952641306818472184442038210345699306814172753046287496561396144412903888176787624831221760000,-207403385969600430985162224801426718207860640491506482997061350367708084474382875190362764789206258501187809841860252316139648288456579967704652741108699779563520000,
-39491786064001695711328556241331597035800589177157148175383631748643829868836810677809011725042909279193011358973018598418258350675200452681392821004173679001600000,-5494777956767565768872999488766213522866791024226630342576355765645769711383857101853296919197846020624244256978551441544777342379293974155412887127247237939200000,-497124875416239831937061719198583944094225425326166551773771838178611949416158397330404611266133688648110025230024532116720612796845431782081967229758131404800000,-21955041816490087214886006526120426553057274304625652128810112727131127103552736790617238352447544609064796066941146528814159555696643674918446502260611481600000]
def A2 : Co := [0,-999468980342142312128739048660651251620471243172997343388236800000,-321829011670169824505453973668729703021791740301705144571012249600000,1440956985615229545339428103810806283541647450412921274892856888166400000,475106782018679289436264492123466984575112476196488386381916093800652800000,
-3643935706422395149169767445403971487270864327802747206038898006259276800000,-17664199041235678495793843006853838866435335399002570101645706968453957888000000,-2854474149797402411515680637059107874757634353194638110122724809834729600921600000,-194830025610038495489367100175682649481347480682334650071468259465047684393574400000,-1555981134586268961153536893668166780341397210159961899365337032702640197874790400000,
893894651234649821778979859190006532625370219256940199633226129953074275154064384000000,90538818057623524566261353038108165353401852553749309100367726119383117204953070592000000,4949208727883401082560703841713649237452716988075725559851053693404682589873577403187200000,165075890373217289524837854970602586383465353800145910441054332444009207758369654374666240000,2259099256207407186918659862386189852176569641672614722107673005610803513615826520537620480000,
-101119408088330726662572302627756917839967188103931704934515633325436771812075775216006266880000,-8388723275967015126040903358964437261281467715580714161964364166999207889759007946877766696960000,-333312325498177542818456201263012687336740741603711567266734485453204688365669598556648705771520000,-8890004937125614832717296571078613577567169166506755703210371096472211552356566973022657590661120000,-156382811356144079365441642020791744779542757101918823299410982454182828283135239974570743714959360000,
-1050343451770548544866570625269128306842774857040781731324508410440337621673494439650697594324336640000,39352652605345543258393429060164501718150700515239434581334429542699355933409762838272079579962193920000,1774164161529731634872425795670649618434290847604617139473174821504151647607066725180625557003948707840000,40235112244100768850178292289259539915723555522481663316136235084472911948008805265207905986544179978240000,563537858835597732195956014203502123877192995390692932891881999775640657271408043114945318959378230558720000,
2948980602215452288262211844559223259341534712866135760876913703251611589518310395896664402891248614707200000,-82212599798279862989106373680127698705117588152627772445630005713563274992381469975988367435774482280243200000,-2728926507544126894365769561762514069217902952438652683314241923694351335885178635679531855884848358451486720000,-42272246343856028242751936900409660794735074447427824572203427982390485245744500595057269865533840584908636160000,-294278344277971294590878533891066425838987904792104549931609390336801051682195488838069268515499559375912448000000,
3286130129757174148787684538010505315415737477209998144292361503115598588533895939567489006591294881780178247680000,138534738352759090597892282053865258112549526285877986577173052938526662441835198689190325118485088864366222540800000,2364144039143000539852835871494768151252498924047414682951686637996565815549956906200257715292287452510251250647040000,24664008771302964369263907312402105267875543046254229917937584133051090314999914360586164944408673952958782333936640000,115302134995325340566422708489137409166694449661481592358428198936169137682526368815925588590395714734391740073789440000,
-1278462635888350052705412086082627548948033645998750845217209671959728634612264183240401912312353007001936461740636160000,-36336580188461494162663210202742316856735282365011681119143504617560994423582633223635636802318818696523526794275840000000,-450932917107152091562575463805345195700379426116858277880216105372096504813847116984060006625737356044815812012352240640000,-3300847654627080291704231844450181957797624135924388174603848123894328128933198149956799068108300040775025619818917980160000,-7104714979920321962641906317676106874673543602352315378644497487408602848076338398979270381392745589157923667893638656000000,
172081401158539925612415318105345200154380863178277705080299594733979852166321540965520955140079563160500840436924951715840000,2707381221214543603576162109555549310001577478384983673304992751705433002435018077198440969065685501239570097873317535907840000,20494708553805567212247633501703904286628906048826460512233153048967363798253020811736909216624197945783072472068851701186560000,57766335979085598606331941153150854567455743126246317871186880365758187504279780263419361457315482341530144393273899416289280000,-620117190883884352788927592727360947583244011048217735482247120577806363024143544559734884672389929078484970138929375071436800000,
-9720717355730581459390585992463653889408067468119716618792222356105831600900765194138307081604204875513716479503801689303941120000,-62581338659591374857849689861429084187594756334643247158724735727194727337594101993159392199976716742180021057021277304164188160000,-94483553599988670136930851539608165743054369064053019754823909885752761316687820383255328605713697581781434186056648156952657920000,2191528542941043399838021480058980364657788198954692504503962406204262168859015321335941669237532596313388479690434715917211402240000,23591859139456428956932558687683536719256899557282139974569086049839579857752203020170510314042729653109586345241819871403971706880000,
102500482314465469786678876498171809012438893962749144482006787857435892253726198469280974019046510346289027124790990793460332625920000,-152663250759709864068695689760754997696494264553794423715991051528292326198584480115620643603203995291852834896619332908313739264000000,-5190248818614179277909733023785689812865107876684784203347868175350862357655078222163635819295331127661421006940900958278562789457920000,-31971204824223804700506407574833812479216328602948098569098199248736665429436076070259838531969619548719356148990773577831517226270720000,-31776282439472535615885959883012905615777457961315698151978677715395095655165425623743597146686911233742328439491259409941405305405440000,
949398545054417464724053294326660683105651430304867908659940126249903800442486407560512976541016240878130076414541512788227299045539840000,7463706806276293547296005468913117784270463940692883412650879496356660935334656217398626568146261501991646915574417037667613039552102400000,14780329488116982235760073201639341808657281728919210164358421167672175293889237678733893786617660073182131034339268086777848719149629440000,-174005402309397111106099778224955190656175217939845220348643949950845919030004302270708859944335295271146526451768889917105962727652720640000,-1713122262477478232042003639132716375165724676003502388732663018167392141619936491470782437483694268706530017486738474090177152266042081280000,
-5550025785258044824440690349344598437331934607149925198098804466094083143436458903096494532464902967891120372103915028607997746075486126080000,20668814081013168744712510778874530804334990219451195207883758303090949199744647226373130761873835314846682405677027384461293283597877248000000,325145754360049549768580931270311799048647767908108211794844322753789602661773993922017063934010394595187180860594196367613691454676753448960000,1568749061857391835708286837642534076680203771811920884453685679747677572574256747838198548528613207238950073938454746271919456271316591575040000,846539272577837421146832682906013932754003425560386245646493213299920170128350979487629914512831365384739504005647377861421076565850608107520000,
-38998121307394139020946171549535506800537016926974550178158323228153892332317120332688443941029053917735621573078610814469946148787933570662400000,-277809478670666578426844536712346461918254860291748302892223290410804080523273063105003953807423335333899790270192817614797955426315137680670720000,-784697516282656211361243968567273914894035892948929519455903264024640533232088938786877382840097302458627947438782915017161793646053486346895360000,1801862081332763483628516638936580669784050910228839409380559679487848467671907220056411531335021525723142844096336488741131098710262623229706240000,29117617298965931911038246121316044535985633836672001484241637451696656228714925769224080166384915411021995314171050955886505320284727243712757760000,
136018879722692004722241875273278319896821249023455020963268079172053197674053468466457508811680099727881828331901673656576503449413822839112335360000,198878335160910835193429196241047385848129514329060664074742556928205162953657325578322763036070627154933096667847609937605439721346937879957340160000,-1523693971451532576579531132109385537451657060597543818058375579401496900785121635389217057988884484586352216480186136829094204674567481184674119680000,-12280342609174716337667764524962661869608724179023789025643116348524044947164511368025087213461899123093812513482532780171252578726775298660688199680000,-40616390406673547760754979422022361502024648844821471336772832967300839480329179057770513688148931706881693048392350427394807040032378225299596247040000,
-12087241615094647797972592513987214300509645107399579477458134189368690340773817573401496888447903133895225108142783529289531314717084933931789189120000,585244393373553760634364139287800744352501110881861128607354706379768248162517065547686325872138144686245681100853414588444342981872593198829377945600000,3193533530295156435290750211831514827910715770159995396086443828803273453889965322451379058197375012990832327404057268643308155413140159409368816680960000,7611634082695330216292789749477508545988436535448875600293463046583568572924769624537728545191167459618200285717490506212654545817822473265313627504640000,-6412083466969895657703088256361431051800244271763309854566214798064604841795909834306286529614934844838755816108584706804012150870391498790480180674560000,
-130289462892968540809950785370315127586402972385377481892624340086069506112685170014400593508391244508180669749503174043027238377921745843429852368076800000,-533779407906560930220053034101572266383317298576239045871301471383162116249236186816267733815079638594070836307337918497324609385619812984887204380672000000,-918938542247031409193866752227666687829318638184911708253841652158386370087488412242479940561652391804831188307784804748302252824681312497695092291665920000,1860856969982576564560590545160209432923733778732852752515671714691599022663157189259380764233514251251820441902035143281228661692620489770291427446620160000,18051915877467292978021912368251344261960320410603668913913778349396811238284669021736175076018235573135690181213473726660199685587418236418105460496793600000,
59079560194731991772124982989777061920208166242661146665793181428425069058681730407939314905560410399996365003774495206450484433645467915881424989087334400000,75173309897698071698121915262128046518125065054179684098750839819889499522393808409910666446024748886117358886924701616234096733729650551764787147046912000000,-232924914347627668950348809391510619058249739243199994945220736044072234994494505313747038154915308736837382602775213880974257450732619548260051808503726080000,-1605433752411926711109599739199608826534107326916028626088726802925944410390989636528364253544861476759402563765218257077911078779882796302983601662344560640000,-4448359188713255246599859165764769835048241130989031944601008700376779289726538969851160668521278771333329687945966133069794319076995151516802503596478300160000,
-4624583372358326844724662336118604980116297825847013230956387475393769316743290063147162999593690357157730529545090172575325476414794476944036895105944125440000,15845896472148860483460382775595913634548935921291615884245052941126163701566705482948339468261184009112567917248438398230320423556523524851825676158049976320000,92554280248640201694078502202400146226149194423270412827406242461249959377919445119660402998068941367842140906832233363772354429164705965040450494650331955200000,232534106432414810898774453052439817868412685895778784707850295595625381508921428416988666173839374882371198734566719485928373600718466948204281012771419586560000,240609999388353171423764594397676178702785813992349474891590938008766829275821753656921042238464909855975623972660093851745304560048783399480635412344807096320000,
-575148434798384089521127467509556888033666476606264539588535359559568048313093350331427220732348031971464168932224948298171456486222067587853643691996898918400000,-3397950733531080146272763321707203962188652034638457923754479305784342260152578733976290531813061940327052560578883410903148903996260959829541056684379602944000000,-8406568929945823397563692114482235941397889527634644975247717958455298992059702576181014372567434215618747540474438576069174310172356107060452158593043320012800000,-10351258116116473971968891541728210111285699221093335871484944710791854137774128774535288223626024047501766663571655471084510057848787418709090772133730603499520000,7643627449354946042732273084283940176690643573751690935004887116603913940980418365025329936651987371335921659823467351151767732431270592597391137534612781137920000,
73187689117051305756880511997574460175218125835789666009427345255494839729717073707910948824419368851777469498459687822149444625615933569545985484903267413524480000,198011075119581625345787597439780825561381016769960814448992176561655366467177225221474733135819189734836020959739694066583517718681829025970179122315395072000000000,309841790942660629792342587178159396243773131491626241543663798165644858389219642524000160552320944908170936858311285130755464651267167336985736591809160507555840000,165004341046739688488467831431738978228828783646773386872970106052616080120783129046321892576999814803646379571775717022228531505579985892501497111291385641697280000,-658547843088297074107755458376533411244335098761804276033546635120049148232703317225232195204641400761937256850234701588210143536873032367031674825443031289692160000,
-2524528417150473910634613945507295702334998038244355575605004786647304234767353852359461261751763278704813241372222925686679169387641407406461446025620021282078720000,-5159950510544710773532242394430153483392342222138858339505984527597184726487298219929607346778090175305537924776876532046895168480890231844913989714664676864819200000,-6916805305969478815700729135950211254542693916618422472991736906880159661443183039194561332965099454070480651534205397489175134296983399044512432567228596674887680000,-4445090649545165283176256456923988588266532800881774584037042436589818484870926130430960217976325274224778944231862658411954321263760828609503725846096600734105600000,6510900686303015078055371722857548904749624824572450584762109747688098415452884199393664947551910417403946499487735974169329972861970334021874287542048924096266240000,
28973383026085387696581964463211101295258795538871072925854085666587801154260873292362037419687266605393292984811089003282933292551436384046837538760501644587171840000,62099255794282922537544869599372597026843636161057141209967156472491474029938338196650223244906333466139356183144484151429259406359968308663622515579475030179840000000,99810386063228182415547777139331725934118151717866729906205187736130942415191834264656413486453244781350906764104500380223586027318045781577289340330807127630151680000,132193856694424364384001557141456999509850714596775708460718645608336002595520337055305552394118979836682479450270537833606385879546430018293267535781655670622781440000,149533707395799804262635572151480366571719877751736962062505169926382301898429233885423976548382893397994561762669212868079368914682969612861417564130728231221329920000,
146847131379731139849698582565394423280170865008715535073870356738770330866023802399901223755080112463342400659507336856658998834172018821425375989759647036232171520000,126139930645838987774328423251657010604109992145600515107550104761206877149834563333086558088501933826427592004697424540258321517360732371696273024394706141419929600000,95012470487026000300606569811385534103007104899396524546603057429485350754403609692766730576019541388572185999351083635056337569306129834128940420802787976822128640000,62694694496571409953666501138225199742037398466358839784834132390778930377675712194382658020626342902121123062932635274320853103847715708338229257298572579511992320000,36103717716218576322353204649260426400377060793344308919768017940046936691163288598981186862241263290890075932855965772229248785786922082861630792297077153946664960000,
18025938799707494202692716971328579907934527116318265355646304678256880715249210764954411360900025486110277231026227548034271380944417772029542558505590848529367040000,7728411636621680536694395609021003734098767208317682008355969436354089189330568194789653939982957045620235760403013464404593025471572990726259521834144373260943360000,2807293135374265442523318904760767730409111117962250772358797254895724435380605545994469655734184998422144555300991122184877263803016167036706343908939336588984320000,847951308251979514103461693886404435303779882475925929003014379471596700952641306818472184442038210345699306814172753046287496561396144412903888176787624831221760000,207403385969600430985162224801426718207860640491506482997061350367708084474382875190362764789206258501187809841860252316139648288456579967704652741108699779563520000,
39491786064001695711328556241331597035800589177157148175383631748643829868836810677809011725042909279193011358973018598418258350675200452681392821004173679001600000,5494777956767565768872999488766213522866791024226630342576355765645769711383857101853296919197846020624244256978551441544777342379293974155412887127247237939200000,497124875416239831937061719198583944094225425326166551773771838178611949416158397330404611266133688648110025230024532116720612796845431782081967229758131404800000,21955041816490087214886006526120426553057274304625652128810112727131127103552736790617238352447544609064796066941146528814159555696643674918446502260611481600000]
def A3 : Co := [-9660492316394170328227269612720152074810589047981842140160000000000000,-3110678525878922845689180815295888968089009673450153169131520000000000000,-491622453981299328003485750591328539087110876651795946512742400000000000000,-50833896988558780033945021792917949023736311994042372615207526400000000000000,-3867726725542693815216287165995504582690090286272033701454382361600000000000000,
-230912742687663677948834758044314439623992558178425995469126184110080000000000000,-11265126232173647598416684223329813845734873883991194726152027275612160000000000000,-461773886352276970685770669755048093267073617809500829488887986283110400000000000000,-16231337679564719340271723263723448344473850280886587754802541658516582400000000000000,-496842646895868888978042370670153908631751170197662186880297672259868057600000000000000,
-13405511773528048470182787125011117342007796796537855743788758075743982755840000000000000,-321939831724011040065031580976752074185288079320759391888280932099469952122880000000000000,-6936740794087284610669845230214600562782825012731056099690187271238930049740800000000000000,-134991691429449860025997954406645866365474349181067991886142773769898906955980800000000000000,-2385931759925237028124490915251404476412918217331056476785954522062330867647283200000000000000,
-38483725225737316256900703891164781391046476142127618590773001241691650833808261120000000000000,-568776885102076080530235961126152180768949986000502984059358933800129921144042301440000000000000,-7730207419126329310576008995948722163967854988442210831631289599406434130432070963200000000000000,-96909069742274901971979289465692845827925499014840051570633017851432633740218475827200000000000000,-1123657261453867856542744690286741541496198853349301033684975673335815031633768514764800000000000000,
-12078938811415101180058154050842103218512337356237788717592051295973554200597057739663360000000000000,-120630085598064769863398857607063166630380222372574150020034932105558001881626937037189120000000000000,-1121280167995136210654253184274575584539017202177551958955698663425651452249212811457536000000000000000,-9716513076088792566326373703260503874961056031774710779327438553855277452001793241163776000000000000000,-78608216624786441068181277511971533192261968514495515977761029866806408467631925474737664000000000000000,
-594478709974361254311941541794401644894143932635565213494028314962889029812567566335369994240000000000000,-4207255438716250765043138852189778015201551413391841354703365546298417410135417726804164321280000000000000,-27891954364093285744469873033640560172206119147992075433483348255939306195970750839953508761600000000000000,-173358404326950269849653480233470157256473600111722643311010885942400291352392945865819668377600000000000000,-1010914903143723548554109841553982623242486944930472534441258777297470103840878921655818558054400000000000000,
-5534252283219706630376403181178065822872960363600528529138177958415688390947805587740945746821120000000000000,-28458034895997877139657727492096813072773427823430494637633723060920265077023312790198402934538240000000000000,-137511134721750635088791803379886648264323020159819207660736382492193016709876339291932318276889600000000000000,-624602367342373720946280263954253374598184917168331213864846118753027606402086384801115286810777600000000000000,-2667533492401034993592274448361013068155146821660869639099506406163619920107195319806556704395622400000000000000,
-10713399865844553698311356902783971553620477859432174857191149647863674437932145195174235424390389760000000000000,-40466004114573555626916046182513682504991927739898769362607843497994467768918116445167111690212920320000000000000,-143746527679905620343110588828056602649046945558757259170246587446683864356215268796688660284117043200000000000000,-480187637149002116668806477692712678902803373458001766758029759265888597338197607930744985923132723200000000000000,-1508194729042436742306269505853863827766417400430985128971199498443685832994731174066894937866078412800000000000000,
-4452726030515207809352669425606780166196726348127456187551124083149341070335002270401605757459276103680000000000000,-12352869498815457653605056108523740207899497418639951284198894149831616890461206822114827155623186268160000000000000,-32188053114268420941419545086017304818050068009791387500948567310588762635088434874164286248167525580800000000000000,-78736609653568852134758814901465158546674072262336321844428273803169962475087314240349473848008297676800000000000000,-180692498566159170760386644007449782968057111702805509215847284793022501567391571211090554923533546291200000000000000,
-388744579784515808901263195218290182459111334685071788467626316803532448316605575835473170757283783639040000000000000,-783390529041159878448289265906476800387377118365207044364723681675419834395559807031477317135676662087680000000000000,-1477257412122915864315259374384292782542081509271640062141731927709514604741551645898219595301469028352000000000000000,-2603826802916488649188750963634443939558994978987225401069549247661165978323942004693685039000801247232000000000000000,-4284439635765019979574786608027215134339794682177066668611663478932013256684239438887682239412356251648000000000000000,
-6571678277661439349387564078701046951031216321096312911592138075079717349497696645674647921363752153251840000000000000,-9381031142646312097792668101934279444012962215886440808796052507859926712216481892765709721655793135124480000000000000,-12439848982498430986968236714867529226411572592805261638519796163396671945743553740758543404117297568153600000000000000,-15291901292381065344992160531527150514481883432049721268660461553676705195133133657050026133254653450649600000000000000,-17384354241213287297403075625334341564459006994786903688961004419326396894854621818500342497050553116262400000000000000,
-18227727820382715457525819116181998419602863231481410085687847031945465789407121878955462110252399245393920000000000000,-17572846365759867904106523066608706531249077244874984520512884201305658560856569781139045879006545932451840000000000000,-15521982336797057963831513752666369426380865004992783797556715974002710153531571942433634433637650373017600000000000000,-12510329491057486013285357193595720881440706990864224896109878124821907904402576086799576858044541802905600000000000000,-9156654911876714546676360284804478496313697335690519408460011965087281512062252260289440294645273093734400000000000000,
-6052318179837151902709595161838086578210765486299506245397588633572423376337635423283832776387408858972160000000000000,-3588732163783425066408799714204090382471381580044506543026355541243852425981210777913941381113946696581120000000000000,-1893787072840062950685163222560271229410552680968080266520095833996753213842919493536218613722501034803200000000000000,-880773868879756395802118086735692752461952198377205922618208872236596526514928705292130166943528465203200000000000000,-356680832848556481481431793630460164883614831243166602188607834150386811688286302952994600435479006412800000000000000,
-123842181092298000516208463573241636850776601268965328882046212558470166166881446810122310570208007290880000000000000,-36124666543699409839658937212462813133939504971097659371294149149397785508518745126231866101700556226560000000000000,-8609461371146157716034030124812124224383420215739168314923481884705914920909594891271738928879422668800000000000000,-1609823717160123096625928526473382534176827461090144992604294571404160188539941093953999825057664204800000000000000,-221463171126799044585310352350695966002776353119585185224196519367025810063107198037064213775725363200000000000000,
-19930113625889367532588610843199608579951768329001704390651610117628724425835339042654181906857328640000000000000,-880194292626028850019686283295881766937932986138876534602910226015148712812917181694506456454266880000000000000]
def A4 : Co := [9660492316394170328227269612720152074810589047981842140160000000000000,3110678525878922845689180815295888968089009673450153169131520000000000000,491622453981299328003485750591328539087110876651795946512742400000000000000,50833896988558780033945021792917949023736311994042372615207526400000000000000,3867726725542693815216287165995504582690090286272033701454382361600000000000000,
230912742687663677948834758044314439623992558178425995469126184110080000000000000,11265126232173647598416684223329813845734873883991194726152027275612160000000000000,461773886352276970685770669755048093267073617809500829488887986283110400000000000000,16231337679564719340271723263723448344473850280886587754802541658516582400000000000000,496842646895868888978042370670153908631751170197662186880297672259868057600000000000000,
13405511773528048470182787125011117342007796796537855743788758075743982755840000000000000,321939831724011040065031580976752074185288079320759391888280932099469952122880000000000000,6936740794087284610669845230214600562782825012731056099690187271238930049740800000000000000,134991691429449860025997954406645866365474349181067991886142773769898906955980800000000000000,2385931759925237028124490915251404476412918217331056476785954522062330867647283200000000000000,
38483725225737316256900703891164781391046476142127618590773001241691650833808261120000000000000,568776885102076080530235961126152180768949986000502984059358933800129921144042301440000000000000,7730207419126329310576008995948722163967854988442210831631289599406434130432070963200000000000000,96909069742274901971979289465692845827925499014840051570633017851432633740218475827200000000000000,1123657261453867856542744690286741541496198853349301033684975673335815031633768514764800000000000000,
12078938811415101180058154050842103218512337356237788717592051295973554200597057739663360000000000000,120630085598064769863398857607063166630380222372574150020034932105558001881626937037189120000000000000,1121280167995136210654253184274575584539017202177551958955698663425651452249212811457536000000000000000,9716513076088792566326373703260503874961056031774710779327438553855277452001793241163776000000000000000,78608216624786441068181277511971533192261968514495515977761029866806408467631925474737664000000000000000,
594478709974361254311941541794401644894143932635565213494028314962889029812567566335369994240000000000000,4207255438716250765043138852189778015201551413391841354703365546298417410135417726804164321280000000000000,27891954364093285744469873033640560172206119147992075433483348255939306195970750839953508761600000000000000,173358404326950269849653480233470157256473600111722643311010885942400291352392945865819668377600000000000000,1010914903143723548554109841553982623242486944930472534441258777297470103840878921655818558054400000000000000,
5534252283219706630376403181178065822872960363600528529138177958415688390947805587740945746821120000000000000,28458034895997877139657727492096813072773427823430494637633723060920265077023312790198402934538240000000000000,137511134721750635088791803379886648264323020159819207660736382492193016709876339291932318276889600000000000000,624602367342373720946280263954253374598184917168331213864846118753027606402086384801115286810777600000000000000,2667533492401034993592274448361013068155146821660869639099506406163619920107195319806556704395622400000000000000,
10713399865844553698311356902783971553620477859432174857191149647863674437932145195174235424390389760000000000000,40466004114573555626916046182513682504991927739898769362607843497994467768918116445167111690212920320000000000000,143746527679905620343110588828056602649046945558757259170246587446683864356215268796688660284117043200000000000000,480187637149002116668806477692712678902803373458001766758029759265888597338197607930744985923132723200000000000000,1508194729042436742306269505853863827766417400430985128971199498443685832994731174066894937866078412800000000000000,
4452726030515207809352669425606780166196726348127456187551124083149341070335002270401605757459276103680000000000000,12352869498815457653605056108523740207899497418639951284198894149831616890461206822114827155623186268160000000000000,32188053114268420941419545086017304818050068009791387500948567310588762635088434874164286248167525580800000000000000,78736609653568852134758814901465158546674072262336321844428273803169962475087314240349473848008297676800000000000000,180692498566159170760386644007449782968057111702805509215847284793022501567391571211090554923533546291200000000000000,
388744579784515808901263195218290182459111334685071788467626316803532448316605575835473170757283783639040000000000000,783390529041159878448289265906476800387377118365207044364723681675419834395559807031477317135676662087680000000000000,1477257412122915864315259374384292782542081509271640062141731927709514604741551645898219595301469028352000000000000000,2603826802916488649188750963634443939558994978987225401069549247661165978323942004693685039000801247232000000000000000,4284439635765019979574786608027215134339794682177066668611663478932013256684239438887682239412356251648000000000000000,
6571678277661439349387564078701046951031216321096312911592138075079717349497696645674647921363752153251840000000000000,9381031142646312097792668101934279444012962215886440808796052507859926712216481892765709721655793135124480000000000000,12439848982498430986968236714867529226411572592805261638519796163396671945743553740758543404117297568153600000000000000,15291901292381065344992160531527150514481883432049721268660461553676705195133133657050026133254653450649600000000000000,17384354241213287297403075625334341564459006994786903688961004419326396894854621818500342497050553116262400000000000000,
18227727820382715457525819116181998419602863231481410085687847031945465789407121878955462110252399245393920000000000000,17572846365759867904106523066608706531249077244874984520512884201305658560856569781139045879006545932451840000000000000,15521982336797057963831513752666369426380865004992783797556715974002710153531571942433634433637650373017600000000000000,12510329491057486013285357193595720881440706990864224896109878124821907904402576086799576858044541802905600000000000000,9156654911876714546676360284804478496313697335690519408460011965087281512062252260289440294645273093734400000000000000,
6052318179837151902709595161838086578210765486299506245397588633572423376337635423283832776387408858972160000000000000,3588732163783425066408799714204090382471381580044506543026355541243852425981210777913941381113946696581120000000000000,1893787072840062950685163222560271229410552680968080266520095833996753213842919493536218613722501034803200000000000000,880773868879756395802118086735692752461952198377205922618208872236596526514928705292130166943528465203200000000000000,356680832848556481481431793630460164883614831243166602188607834150386811688286302952994600435479006412800000000000000,
123842181092298000516208463573241636850776601268965328882046212558470166166881446810122310570208007290880000000000000,36124666543699409839658937212462813133939504971097659371294149149397785508518745126231866101700556226560000000000000,8609461371146157716034030124812124224383420215739168314923481884705914920909594891271738928879422668800000000000000,1609823717160123096625928526473382534176827461090144992604294571404160188539941093953999825057664204800000000000000,221463171126799044585310352350695966002776353119585185224196519367025810063107198037064213775725363200000000000000,
19930113625889367532588610843199608579951768329001704390651610117628724425835339042654181906857328640000000000000,880194292626028850019686283295881766937932986138876534602910226015148712812917181694506456454266880000000000000]
end LInt.Ref
namespace LInt.Ref
def R0 : Co := [0,754369492673098864768984979181838414423608015626146539327297708456812502507025679415976307020793005211475234019373208784005895627543800645919865554679331059472846028800000,3879614533747365590240494178649454702749984080363039345111816786349321441464703494139306721821221169659015489242490788032030320370225260464730737138350845448717493862400000,2155547672584630681782653720831664061752175041988678503944887136453943187181597722875205433130556325059800557216330979131669897785437562727600503387485726676982169600000000,-23091882862101072407712610533349019111405340492018333353316109273218981069302742492630931274229801584783781206214145239985964776555448400542587238321259425090412478464000000,
-41634161347972116912958156024361827323932632676803596860211968345875760177039454903928078867232876598465798295874421646328817793580954658594384076612106688225903881748480000,49388047309910074730637299037193630304559118004917202670693771260352958793906181362543380121941030779180917591655131640876313003729326674495369777782496954612830710005760000,184000814579627922227446492343825106003931484178035332640894697492815154141364616457123474819850219919520219211757835436759748079345749889520634004770007638191207989903360000,2921895972714339955707447744342841948751338745775187604763308328942550346414054963713939642564736243383451252629631373651609294417285030775024557468415068081381420564480000,-450603824931960583993479674301063881660534694571271931353979328176319527605282503067315157692744568102274916264054390065785013919077589548595802172605786178877516056363008000,
-284729032263209964269750348971069134128318336274939152968492686721661641399460050915159437538529612674691688285980668593748227015462130742785556798735724569573834216177664000,707322931665699522568953538057710917377857456533986267679538051551512357317085758900861954032772887886319636538462134735360256523521551654887368164018738932062902007365632000,857417389338368073677830320273887709732430894524123826556905695910591127538411791463145504103727671923222493236159016972978780151826460413220360790560469524162349688160256000,-699587199683724063265361967852844596042192501792502618918074030980719257234203881480533746871609562309861749883677480686631092304566121303555178538475470678377827397533696000,-1538442572942453227269874140051704977814904433065834130114145080185946111621304900455100841705445598447884012900790820491652542096108709254138764858428933857153676723879936000,
276110424694666483597294020706343816822441626798325150525226829448762849607559151563040570567132012256722023165668097138095392673521777111625666187466274831557565345693696000,1972840413725486442994073286357997979027040315036567270383167296270018141925532749590667035645760302485026101944579406733312886153812247034120740432854026704187771209121792000,426226244720438525677063007966388347592411863141823753307014981373226294162247438295859920469425076685547661373315196372097715770028178623983060189673996572567598513782784000,-1908671223876569303076917096741550453423173817014603516476016911433680191259362225148651644463531003886277910331256194732196391193046095389564014738939784721130583712858112000,-1061725011944100111736329976055945588225234931453551222866016380556897034389703265324643595291257229097282569770395573334304156147619032426622935266040434897003418558136320000,
1396532317830131522933262075811695134481679916931149594996599494888508556775063626055852795388098490749200432801082255319791427284550507010549976302195485059503317082701824000,1343455870661276255503886246666275078643872985864539207984943788128358249660847612164091238458919097337211204974798572637705758119478136662808897243436389046296400623566848000,-722010398343868335425329713426908433033341629926852670025354400847784378040072111969368899729225789130635944207845058927162450815626477935368754213439361709498549349122048000,-1228528890509010105581866408229736636398397153213176850491977779436954362873739299253482241079295118431204594323323634533915819622227940230680194058922975148715189920071680000,174466422600156563832556391138775818888342565601043614293375665012479933720762208067837760101251047216421221628335147356904299922546807007737638375806978754286650421936128000,
880863574475681773349091720541327621482284818146172796164628676159305943995831536455740022066113372382665868154288562487145128664289591800969479083433628469563200796360704000,119136122541961400773810543298179435402798662846807284587950520733408418927118435142547742723281018040779943484789709171688955631387713866476127865513802376156205235044352000,-507372600088661593432978081651392165313163995014514394427301131164956080313536429509758974510090100371910819773888001315664015276952397773347935451998803385385952271663104000,-195217422480581796296268767913213909901910297849497222854909605063765408841499822947525713069835631404276123926585761041015474317747024473432581807366979555135705036357632000,232932078263361587041337708133796134589406809879210670068583159940417774687481475770346893082175447832407447229877462616027101079748677677081346115835366193967280672892518400,
157809280423579898260928541103730134365509107637751218703282782994824654773186954800588864664910873757250912462304309056205908081144321767967077350018652189635697785910067200,-80451602738605157759057777773687123751845100412940257169758645322938470015715028891261135113846775242610887077850633831103502785548016100589912766690741018411754050918809600,-93820010526496949711246655141220077346220876718718241003625767224811226485012907952550140552241867412590871801414323432025800268732345538458682536787041593424318074506444800,16068071521394798952841015791566841789964468750192393723811924948502658445128859716764757955870258748302731333572621589217478848056942869128970445517895403009846943730892800,44586764433515445488904760101754826628877740053459112777285498138181041885414232783252036849721690930414799291627634728832153184242202707503335248654074967442647707077836800,
2764276903069186366548742267374203823118551084684641842866963397363743586789003927814110759438309060189494660499180922732490342481259130130864649577822062548640739832627200,-17329950727770358848367214882505052245417829183747171623187527179797464183723230833924027917817666122139335309542079470312141815086071389285239109009895038114678661814681600,-4630745714455170873489944485963505449352967407791917691852671706310163773921739022318822659372867720337101538175391722591477373837205768896462392855462852459230649332531200,5462246710137100437590347447159822850628527800280797689352708842394877419782439938214247823691498218131415826870989978766253230891422825636168498354303260522735459735961600,2730316808679818765411101788366279257611372353975841261862682449469042041945072758689905984600318746638861745469062464504653799655522373325531155735906490087075639774412800,
-1322698023590928373499379598453031098681667343554571042113387380286394104107017861493935458407796862014778460206249407425281245689332103984788887233442168711294118317260800,-1149027093403479417980588393054060813237230352043275435980954192265768069457032483574063598514433457904315522391270868967348612090714572690988034403865744584997764438425600,196150280162388608518670913835864517672438933551056531837029731171745323425250415724680645634423603245569352586945838787822080854216455651858535357882843679679656545484800,384329926011248016341368479338951661816815507267185660014939155724914068028794222850759834790275435936035404703823302573988888519314013951528638262139432644495571261849600,14591848577055286881535312233011179214503910077419119229909720736218486804213444644168866592173823406112318478095931002584502724874173022679029154937088343154476921651200,
-104880361633660652788188430365285279110212353498282627525389605053004121172553088852786679924298409108720041632262583591286996321326968408197444866916477177040133632819200,-23037977523255145373801521038599042764761904453257458038386177109138228128238326256562232622700200144236071929429306116933989719846937617390243038565803024164138778624000,23068017326906312160852117173143328659788266127663078352411962941209861697052972892371098857123448166250689436372618304969853642220947668448180605033669836296658354176000,9875832138789720555222741573439050949501038751385502141240826642914748325734323047945647293327588157346205738727128763822518993472413934991547182975185476835529352806400,-3813998432673591760270379643951161223235832853041250982368133040710690252988442391905751077066256380755322643829631671444210069631372972489452444106163268725955257958400,
-2961590148598942570309040117427831859846789981956271944858985382616151469971701917533708904963457997558155341834762844883797661563451744434809171001867425651419722547200,340525068045223854505881775412377927372443459895299050446095049351555660008874839644533011846348559302686275612313731500925460526539103576335983938912716445123084288000,698316144451479477350112549061394514139131964361545506934020865164969204356192712365240154477161385458068484943810995639038858718949557148689497087535105933055728025600,48161722537198293319162163158210310019057138973829487287683975622451709486557611810694560046926064396993622232454478659691293438388576125933322960718176735629567590400,-132249730465895738727563633676775577431973511766443172587959905462678195771489188481758444521103475281473085367682218845409943791419961454552215754790333824107334860800,
-31560009782237652886250609869025984548363284582298819319832003867823987249546747616519142234766298326868052611666564593557208624258602156715571611827964953235134873600,19503130685392449969882151761238333106793387374527277751772166815491785547991231630116805195211703855461513459613923643295095574578965473701293125327883620890496204800,8935563348767848281603036629007440819165151815957562310162666146727105227269041203544272989013154896909813123566653275494556129682420978324300793966251440892962406400,-1933882077166639418657741801132698589565791015110928237826567691741167801027457607701956174431237194821942387675460807762815312890929595880264537768627511290023116800,-1822065301335082025449137873066698076709119611162876396030200847647495244532477098583570607607301705063658561748256296498494404242781991708258815033576803293305241600,
18695542559460324405234189016967883027014259469886812088181191921772730135439093378598730499777546285778946594949774717782207389991734111371212553161295180228198400,289415246827064565574399183553996764356153693148172319807991154745975203122244586766058692463872971928021332290024852685497482145552742619702755009314252129514291200,43641362892750707213794813953735200310068707708916250560505507910007882588181860905401025883722562547653660404822503198249349420243815093376729079179005938525798400,-35471592688499995034255661088796616547833859207503879283349013881210457067866865998519618441856526533923515379679081840134000961935995808129671648462007736415027200,-11817549201451377847422000242655452738152755126351556689863255527798048333470780167475083342907109017495720511139262397805312069686359010370929272449265543885619200,
2986555087882899048901897818754106700525149270827521273307604376567365963412265385070277938009326732546883843119415975442547524037301230313324123996191479090380800,2032054063822316432556972203309567982211475870843957499593615379160717557600509794223155124744188123608897418944543379915770279710259295364814937736919130308608000,-63456485801634018212928767264715666732908344378299181910782836949353298542679003056173815953127329652232204197442317333955483376440772085765906424250234830848000,-260640241315403372828773141441876223035989613622963575033180417922749804402413457510835025307981158284614476516114185272077587030295437791285140310207377493196800,-32843554116424270179382639433401087177826413414198437092585676137868810850786046207953053102656421557664186646291080491313127626672605048592243797735933319577600,
24951677406142572735713734094007468096485555072730141364422292576727229518882627095159176051699406375306734981125596669328169617003582831191270416450639940812800,7488506705062787404654906163240696413204060715547563056504338757859469413452396978080376346363681130734294868776410148859628363117633431626692644793047056384000,-1536711870200822105803569488502049957435428358260816251956491492065202868073930505026432156562932579464766394586770692745845773096316568469607490055354659635200,-1011734372439009904459230603630602981653346715375745439870657630108790059778342794191006503429908535953904784054887737212639459832619182426874950378262731161600,707646776237630961497158147105605925771830423462389572175370231628761380737286309743281022287085001848746596548521867375851255127377936103004401983868108800,
98140256291640397444405789026915533298012599209659490280042091572271410309357977869611152326942675899267622020774652059622777608681370771437912608789757952000,14692628348978881876063361294590586335566914429406437337367409699303468185259866214563798516934236039938563601545745845167168926885798082356121146031603712000,-6670128597513766689721240901408034016156669351838326467685965185028211285264118472287034477143499420656648820879678959292504242713095285505018042575853977600,-2277023250325073609973339738651257381295742757809500978466190070553229663113965059300105337533463925550552476537679503036560473717802453927696182010078822400,224061557346045973015654420460483900161895597522371660267111145220043160518244892691596597156281110574894232338856532755108857715104940522533004623688499200,
218403557970082715925644184659293836342245743021425835274658147628784483336234715296616034230611163844214473538988328275375853275537283823303693300242841600,14547607992447318153375326216083917233431319810566089522193509023132144848738820340876900490566345873559832104802108849009566483993972275193258681407897600,-14427094352803624846480328662281438923353694096823561418301962428999264528961159059773132279113574103245675128614673793947458664193990280316282256490496000,-3169080248152976295608508451084213948631699049224636112094344213307608713942039775062735323455401758131480212017819470141659610641327448413381557066137600,558449932258469119887818554508044980791109403766036571039897119946239069150874353477564571347805724488140685031832509878268584620817937237121960404582400,
296578841307038779357073391472311898048430830101937502652203900427287928941947667240836759412206072731976577265921167201528660519404629795168582421708800,5960416628419528088170152276328427984749591305717501220469437189851595166502763306616640627896679539515028547683189068361523004140646337257604435148800,-17941052993831976062787120696500611155202770936874244735513212389720909378097683458778095023637229059150637057922945834864211166518688028611801042124800,-2918449894646793417125577202780781616985945415568127857180177948654527445490459118646542242529617665541078871395280022206252953541990775159180702515200,643546694399983637127814860812247397373387399226539015295093493935800804272853944634741227388970844319228748160213064677857103175164440899601039360000,
256333290240143606743060312788051789448075013792758455602745762698571841781713971537448428910438416788846775116904199178409830943713396507938704588800,687043762381926950094896725100916166488529699738319004371650421638135596480278883010758003527079446792644511908403784745323450238979420449878835200,-13415464780555648347635042275849756119441591573139834636656285936411943898955461444437172144129732171835963779907179190770234067816508505576597094400,-1891093262749312303774434526922057470119941780490956045454807173840605770980439367433620393777265049094095494373354347046489299679855838827328307200,395853698175037379482807511456525378116451409567395473531734337851633778657829364928238901669680817897276669995982444250381354690022650707496140800,
143073742312650463193431997563385270561188267076085520888452971351623356147804214137927979011987605606617820575935922382441317672370667389557145600,1476460238501575557120842491034239336430955224738079824183137263563616397505849571197012498975132487888637321484721045919098566343670040310579200,-6037805547275372646240653213277624197279908304791415108279489442942046335037472944762174901765982083215309080646469729055549742317788070097715200,-869265518872443837186548470484535294362900754500899741650386191585468603200148284678417574158493556206992793929043174687740999225716176951705600,128167450307335078004125894592497239935663856704403268180436396447197349955073291848110186427160135602767463830463619865967426140099667663257600,
50589497069775462061264231359675513561696137473971425173018017372212524451767568550958565158623535979906480615721261913645911611514065361305600,1829230786084858443922130636374948163267769154536469499593277723324620627687293798775969386168683221673219838600900573103005132571338919116800,-1576000421645896005751986079592089605140901767826441117500056650872040770742325558563429338914456111398689397839960500338381393269546916249600,-265446914811666357707325239106647283208796259413941316558017302929875980668316638563170900692266887246799864153671579300730203637302899507200,18338707721813365219503627054800543865743976223107177604239522676476792369485700977624882682200846951636995609414843355671915119507406848000,
10752843007867248075149612366569154886429005279757778132638589879592918625721433909498398153781744546370189938293468938995092301709049856000,786031085112962080836646875097878210864903458484799364634492632194145657154353676667091547681438555837759989436986606055997098414204518400,-217729273231850772371348965497543564767806688655105089931404936853957949764684002065322264089729652194561066256611498395046034850552217600,-48914069070313690755877854157124488990568673803019073280384968323435891426406085608583269590316397384267704642985236197415939212941721600,-81849067638843360158904377487043978698100395219199641392514662514154915981036894012526571813151833077997983529069535113623138153267200,
1259261484706660435382460838563965569689982311334433902670759898911672773609831665274859782998435889958318044964501831234656411425177600,153214063450661062627399409525932802296339322980362211631847243566724032547850218949793243758359482676707877348177213255665300222771200,-11834609108769725584451508438812204005204415356249552580782720566165272203974505047183561079546991207058502448222285580178763336908800,-4912870304253245562311784324440451729326682786370997465654549500933049093762722601251304323685728614166338958618987068908632014848000,-317528666547005203388850612807099996143320108848146395420070861761718803473899709268149886356804810773601823908201791915077455052800,
66397935729837026989965286176541031484924576982450805175536084987254597740813188153232206447249749160163813258262286145232568320000,14129722200648730909169068135722618009183703946109617413214780223674686652603475472493561231459534704390105459583605066591056691200,352408935553148792835336493926277637618459303839591067077487615381443277064280937718404959907921123093065318952582155955548979200,-220420217810519303541990807442410210273412166971081374734184170631493222337431660447977829300578202822199330371170528924165734400,-31507975864762736725330671298950968233117987812354701252782684978767100748274749868393969645902878300736792618453561064606924800,
109489535430693523239187514472155563037746829994653960284788362411406896726774896931293876279370178147154305660342380580044800,517604800752781713636916063790762232465201924604571859073696536118187490356254951132376674154339902836852279421301870913126400,56994546529972301364593377865617137702763897202922381387910480880127378221425450730094044322446969973341873594319856874291200,-1059737167089019140035319199575414516497788865190049439270357581745010228839735177010041169090602132524215566215923059916800,-900156384513935518933267738151574972022095701546885531956144875135462788214186863522144092953216732794458019393722518732800,
-86715310357200675981760671584594516175715932641905767655618749853539824785389158021769336605515818546452403615085113344000,1386275451490053669176274071347185328769260801631074614343900685755998054730637631099531771295599203235675409108701184000,1149124745884783934194246576427513809768685687061102357623313566156045672683809559368823802049921521218239631555538944000,110328905860297394049840621787244763302730982216364278763770448688047536103651367735096476233575842666829066067988684800,312721010184977935747665007422090974478154901864564675228658799202219008271576554714030851381725148189540562660761600,
-1005075563320592813436878119601494026987809215123079267566377980331376307616845066696608446658695178987334974461747200,-108563861263410516088056489679430096909078692001586353670018021565163228614829238687765520068809509896275996948275200,-3109101652088493979046858240658504268483716402453972388552489540794102484661674116423310703732911326398666773299200,496217111719982501584744670679672602391696230535301965215237625763126221928834512298763213454041745948182313369600,71125305078287733643357815844746553167776493946342042428762743731834609594150666778029663137671216438216276377600,
3839177653071634863596197176867529564913138348824718645573616448861237707511649646280622963856909230149391155200,-42459991437116605335720362104448406281545107604772552706820878612890959395972230326955513317079860776744550400,-24091562288380590653615692005110352702186296164799069429046205785301759739772950330250009273876693832667136000,-1983456357235376505771242807988366397172567143175615607567600579335859166891654441347962250440532342163865600,-71249515481150615125850234431565994348212184084260088835249331204388906008488570036664877227188393331097600,
1562715857626638594959080221126477921623854627565802081319184755484440394818252276696021767541644137267200,371331023571502006105294033825181033322758827221676664382241566541977909750333003184722011902765508198400,24237669646916521451113907420607157008120693368375774684346182307094568097170847495153251758412981862400,806196375435870456867176533289619575147271128955840772076438595211794806119573895671827122349647462400,-145451979100887971910068045814782462629312304519043137249966940392940751298073178409071295670272000,
-1697346914652674747178595553875193742935156070924754069434885198629647375811394835480794989787955200,-104663832641019306800171983042810133060732329006083317230363808871943909311948639957411686134169600,-3187471899907944957557429833896755315618552058066152074055173994152990919926539933068349396992000,-80956353343349040687795128748822610552108397918505280872316710319740402359816484921050970521600,4238617172585187923856370381388398312631879024125383994975376643489310659251624980486050611200,
-59381958982660813914761376034604611989843124653188465670649767073140996108099800653812531200,10423451514694889874377718500816733609879373581231856082027101029054819236453443871943884800,-188922571596913330439702906962020028373822170582504829504000604005546949206817707636326400,6851268742720047055410103229698081378043974458984899761301557612388605814613990436864000,-80547808413946968096397968358876697297974491184275419074104674186525582710040362188800,
3870580803085538004978923572559487864820762124145238827798269648295624739007077580800,89133318121431472424698588157623709758849022372499748551904389643679688520615526400,3896720467080846445636746135147002990341674913991733303274463740934959146201088000,108312789577780922425706532524295661359823969995892206955203966269902755930931200,2505916457716840633339919505956968759201247062834930394120462645452743439974400,
44388876470946885950489246041616178330750122030629246405678887148079465472000,569294961641841411703684997725369920724163711972913727962544718713138585600,4702663433870310158679257166557821644339075654725059258119431266645401600,18798450431858325317910649142062247583434497696419368906587175585996800]
def R1 : Co := [-754369492673098864768984979181838414423608015626146539327297708456812502507025679415976307020793005211475234019373208784005895627543800645919865554679331059472846028800000,-3879614533747365590240494178649454702749984080363039345111816786349321441464703494139306721821221169659015489242490788032030320370225260464730737138350845448717493862400000,-2092683548195205776385238305899844193883541040686499625667612327415875478639345582923874074212156907958844287714716545066336073149808912673773847924595782422026099097600000,23415184073246686206899318381569807003301172498715253298742094005414757856091467783809206834381570015588699163651019472321967303252967172247981466416121995544472269619200000,41817981262313464463466538195426587320269889530389465327425860594516126623207404856831101410588316253360845426942556856860812540038783032158605895591923161732649467248640000,
-51290817467675456511334236058424662704383174245472269120441714717641488763895494884184072690783396349192571495010518795386076566662446123093559099102944402006761097134080000,-187457803946660220788659790944577423624593473250857660381476913717785279912384383764514631326262470518707028496044964164724736576941392953856130061365616378500871891189760000,1068308869213002974176664883833599888557966142435799749482182980167514217498409975827012282074842386346202696745047532830777324431416452167019134998217354564419369041920000,465707582414352243306731606121697607144634892429245658806545997550612380673223634303743213605377438825252824162219610662457309448048336039057126648765770362085879085793280000,285230559567051757851786240115849645467714550877559582454358142022693443172386292783052657295992928433891486520572808811973543341176962723522505805389403731961515480186880000,
-743881042771223655410772503869663563572038409113128815524756433212063189117642977386890324792495242349674383951574310204986111686999456010759414297573880073665589312225280000,-881095286478943436325105181318327878887735662104634484670363404535546965202897027666880556581409158080250986978549842734565105442878868674339070392840007864955591993589760000,756156424185974900205997491496046572018721526134407228550565352627941756157754592938451415012227032331223982683441703505249901687389786718042643887623433216954719723847680000,1608319669272514834700579324018917565353926054334413531705355184764535675031905572297032306618569744319740662061229099347312238820603233511271053552449466960127564772802560000,-330786781131999716182289382725074816034009666546835591938620823524189535500212300625741249655730162250256233741253754339793674486980349932489384508259084497721740094341120000,
-2096486371217358415227995776769095556320874898560122278664939194326839686556004582695554865496875860163878695782454776302517491188008565239219894355587435348041342941921280000,-406638450145171246048658010081086277213958724795056901236485732861709502726630429361076120011191011160305451234448069078257272495022319158104607823042340373692453497077760000,2065118134783238859077929872326296007292065994282566381380973846728005595904753374674655786506422568424885771298705047540904684505544472795500458638423672135215966196858880000,1098343407655443747371098210028643011492032087593316963505218596457512423770021928862796148167521648806792863698584352360589958321897248079878843210800368639524805657231360000,-1545652149434388967952097638719350072617007105996399914212699117924779286074433408712619275846055810433461050055141716086174613825917339763927002976547213792118480494919680000,
-1429433316628678564645918733418703496050843482742674578850918045141737495948293033275791004995914622830881199975806958143892128669449613544690478585991139665191670141419520000,829055271871519662261334173163401433162716691940461926807083385340040394697625139954844742252694926225575408591195432964922928556790782429287640884763623819633113641779200000,1334915391482055079933525547200408672293659395330172614934739318263374723229358671736407878487497201554512743019102225140209211739823891357944372647829588188405271258726400000,-228060804767738545201489034586394856125102442928985640012894053225726045102113764827924381372785599525144209227408576725398255398244833786237655453452160660232979464847360000,-976495963634210776086476202550625818755895829392513431067592937051433667197527979574077122495789763312162393652033806369580282785010518282465842991079207787709459165347840000,
-107781199151117216126806801134705061756795733644339202974404437501579707182427654598526314948721328121069806573538458938575338711056395177953458659237144235015611005009920000,574814627521133287851982835381977883464719024173481582568628301320050374048462981399063998139925399499627209599348111163371788474698776155198819669648267139609601769472000000,205720459255785490389687003015095806208116174518050512972443405375334455763068270719599601886068692174186579168096012306004494789965908395804306326806766763246538729717760000,-271075480944545351542640055756249617486732903991979855470172460604016347809358772712413774123698228165751473177962511310268025541038063337384822255910416886183232075202560000,-173350467156569119729865690851844052969563700119772283337461357725155701994562191701216837037814588313348048395881250816400236278712096719482124271350386793738985673850880000,
97564436394388509393301461911420380416641845073354248139155982248805634012029579993152399815528328903135424109702428053258658868349237754292159009032355364528783506800640000,105982562960199411401718483340312053049018634917129244661878319154805924159017534502106153110239750814233967295626210985517552205294929799117280397291830730720195934945280000,-21764971948495446837803277845852457043773372253813348467929557257763566141966069472925700942203274405039860807243856224748018046007574334975581061181160723657190004490240000,-51654712068940894495295992383305726185220329887683677091722119741591848521387407753232733076171416213479748015914289098482897668266357385047636935617581525406907220623360000,-1747948131722809755653743637679323129207103649713768300364268174327081935149993742038834842218000351310466583821981789604206048762677784106677977663944784213679286517760000,
20618914044284154445635915812940617509773869369642307192150564860797347303703471266419071049351821706831732404124404603517208630005579351185776054444138989352159899811840000,4911305420656159268726342741606137869364790847432482636699323488284705718531164249393793546726838261941567361253548477676097133408746775386799857291109738199888135454720000,-6711955615988658028161676625218673821591348138384513092462867186393202653288495912249252246274692229873056867274278224386328957883078711137723724997396264182872518164480000,-3095218486906708620289478493811839674207989070747665705401227008470569347487101016665197153532122109908779193782218165452233118642882312877352389106140434244628612382720000,1705648705105219282180872171968934901317272529377959407162911457966562812358902131266863592826572121838316708626118631876483438485514295039102129503818366212492723486720000,
1353672257566941437955410402176141397171048481305780429624093193906176971528439216645250081929981154051810216476794367849290448408601311747519791815938184593534122721280000,-284866566793563397312071853504925553854573609404047481981360815842716820284985382973767020348577502574238636884102675690379679495276987490338467401778452238478595850240000,-467814850058041497153212853232983631633238455578723641344197308359587017754658335665073710920178797356827737359373919382531507645426992459663329493318520311746501017600000,-2998359127425261357094696127373281773953957191441704995394131222816764407972440826689880244284975102582714182631617029591650275681858761250685000456840284990634721280000,132049563588211137928117344763115170040801712768501425738760988899674586707947615663543066869512419250493723091919635415868636473508831792366493367740429193158066176000000,
24783130760020183105551295276526017131316243209129034047318675592125749632757418662560946113668345426891015948596182700011379380419901646558565850600237021983481528320000,-30268920235026180438543444513571806585807067624888658253128065100829530486776955231187437567951122156441925073744774835732815042689960161663956975421084904212754595840000,-11657526683144322188216597941964225886844164034368685165704469785329960243603015251430683240243268857411213992565907020322138694187570426354717927791900013890424012800000,5340197964244214679271750630708479252998690358177647606506290521767308726638053573399205076193871301218048429544228225514250878859829810097316719074206515420200960000000,3675458365297940062210463372356251687108515293405357215596328258618913698318662847657592679063165662501123529771211431105661989574665702096064628119485662129941381120000,
-577570638983368486287093130381510219842782467591026684864656995402448111104280951823974153941246646378708043040401195948069008626131649901398606419081438253358776320000,-903905138034782218709543465259475560737474208577524324724779404672448933036614931795531027958907143182761461397929404079972080931978546101540993796939342020901601280000,-31485071620465662666423202167786300257426117331685868759761440983768941642521912280944059856823393795644640381456196246545554700295509277517204285510677507698851840000,179020793092762423183266844584907354250581902279851792544206759649110433618413187938847469559252889627994684984354423840248995480073386471126708679346217179466956800000,36137383070486472768346355065923585397670966405121627347757715897930061989605524208323943509898587413966295828096309525627075056103077626740254592597363473671782400000,
-28015740899969634017140543391154549382957883528756769785734637419229189180802168064016382741705671953915074686701528887794548018056752252829747355672742354988564480000,-11248914688742978579924927611155151699597478551475134469198988616771836228464036605874240965591420524082868166018835796389490373716645205713449647020458415468052480000,3120857193361584671432944219581835408681870170984156213491790851378947395939382282319001429723907803690649846423037690029051869707948678337548258522074914446376960000,2432480283593185429248280742350997330740398209657890603819706752436427374001810168073598268887313158142369272815875283309956249776893130154277198552978554334740480000,-122355059034830180247133170469067827068461244297740253404533905669773377535933633184537869076440055612159644925903753810484107670502900909900248764131140907827200000,
-407984053411164373503004533851554117975448304017847681005744318034305274468129610334791103768973998751334103219307438484652474922090181156842581596192150892052480000,-46344129672223772788506676934023318148734246185952178221899530695927549043640779197276879693206162750791174781114083894528516856973223744838681623209451464949760000,53422428046544347751534068628224504206671533573954611805140073963696375701327036248276707130790236829126126664291551712737968609705108215277018720060389699092480000,15118645961687910104223605948131010903341992506764707086298067769101136701481649739125800667838516470727995543610092480632396927014417252967258943951208615772160000,-5053290366637862907268652327324409198914491704272903880128464427921905058378601044406612714741590555656583683966124203940321253079047899417352890523894184673280000,
-2823095168658988775575386618637586335352688631808559395045412308276520893052219057134701570951486527447063389973294615580403673271577086105640346226481210327040000,216689964001306951266150796449536733238217046685126485012754950798685688270628299145387413143760302322973896991406817217236849807481686099428920702518364733440000,387942281183860355278180255782733565741188778124798398041863624355132357745492402976964140788420906124094139492505767485233133784970120444413997717932054937600000,33573529054112440807232364784297309953693070763010736111731855659706722975160130981004358445299526321916207806525025151927811255947490513860337657127884554240000,-40315380722047206454289226642608013622406480398230015099368216537184485629831893072224226313938779467330455516112837155134428743556160064790724615398081167360000,
-9967734502048462129204766142099740099386381127362033416520345572659328234896284999638511941099519831938789211252203862058734148398962940496828190630357237760000,2894973761451288980587334262118982450786743034106235261909171839019849753446524083967693619225255608681566987530151023692995044721639574036190777929052979200000,1493074801032741799367992182764104861018076569651237658862930736389309055011575566078132056994067037836402483351917527752615991078001483726869207235858268160000,-70444095034802219023750632363084820792561472663041723950159023544847148163782649746246491400711910681592411870364987095711781933414080729623048656026337280000,-158006141724776616827182946206841600671108478175561470525792304312052030304740534906722097334301693886555648027610467635922614865937058108501918026846699520000,
-16933467346043930913655062719431033359534114320957124529660195825255388038244558361976483668438965502447185505428230070716236091660579870680658557586636800000,12035808363096486555323418421404623684937359209829879040832691869943385767771199630621636691709585361229288240250129639688246909428191776381963557928960000000,3294018878193650135585110698166276918175107558651982072314977696057210378581602155616855533740422593167199146376075663754977042952941204445577586482872320000,-547814944036555367590074007510107620711728893326478572984291753333068259594425191089801355610421180104565346569357274087523919322494403491473158328811520000,-354146111485918059798828538495063368118474111143595650848852589600849735368258668948432636331291830067941318272285833706808857071455325726263660353945600000,
-7986990583273137693939231946769844813204704951746879251526965968847651061884942967388829166722584169756746835809388178172671667773037840574105444679680000,26250455134330531764989802966097598809862706433689068701685715650226772321696837404355782427744072971311082155964099128715756348593860578680444005908480000,4411187106051539541611213771695728893554759095737618181023190489722468380067280091862625849191004404685770348970188139925950819649847324721112028282880000,-1255591549497297528597657145253490706361262348696557312755413570909196943110726202257549465815527730939718377163089342359631873743818263963348668252160000,-487904800562296745947017038530263666319382740097998325327778982952540278136179514459268047038047285283492019597942256908942680621876055374385538662400000,
14427581668614788906204018837249442055180832681994739977455494788841948354978460011322982434142147017089540894655529574565211526503697453577844817920000,33680516091017121601552402547947659740323902668970376699149982215812425450773842986861629635936428586249295046579563793619952572649172416262066667520000,3877790469944977666759310837753594286391795140910799416911161024858600345685802094605719536965846592652632251142911859758751315144960343193681920000000,-1483188386452531591771924312126521916451970847197933664830985810262282217446180826027954275760084256047152815814054079060682454718681418056408760320000,-433736951513480663128135099428116746375943151899122081865353949096590575752492514759379362020013503142792785828186240854841272623078447522911354880000,
22537725197874210470533587748008832873393525069571805212817416199213353805798235093381540019599690544906038570329499705699795920303896483353067520000,26557235959433744316368730965628849515968164466657017297282677980783840113871748828829914411320720911364349823455615542886293858379095756662374400000,2493825208334694193815737684265883146345842458426277060513981389797341834596368620147639845145930132879582735748905043142436469361424386983198720000,-989263254889913953459478907684852303046341495010388572186461397516416859946559610953115920354796865322061484339662037727425303062201009333862400000,-255324029240542291234561008371877733338788528113467688717470734320533632694602095850079529860669159588609588899714481149092325214170972474572800000,
11406183170587307918477672226244541938467054029434420949110042692322055483048423251368525401534123561931811408582103175000471694050046802657280000,12962910059265881122375878837772658331099307532569921628279114922960361059582596333015692867127747890269473539535514813739910653930784497336320000,1240679439864498152582221694128562764787130829334411145370332619712661904238016063780317564788464318094032868278749002096075789990114917089280000,-372726920706193957164025928045637749249606084814190410589115847978251871332374073256555123642772343923569815951630604507135379446678033530880000,-98538327776532480354977561551670410770893510078701896737421821091929154024953739801892565862816314921416694515479631258927820691429685985280000,
1420604562709058317606627823543503312869648041701388855545057981383336426512871865377423376081280195185806855814192053095663546830348615680000,3817418521456556590090921519306256752076755969636664645356446119464734682133832286521212223240197196541647740449224901480340107288211619840000,440343165355669790522891938754693992412381008946625353485646043793139718056756548645309125413879117915518089445033272885805865214117150720000,-73923463936732586846413542269213134543988125209063072249366498755684182013632344994955175116665144747497223429300291742026630083851059200000,-23760533988935366725107428929839989784516773162561107428930552837849295247739625516098123787613768372562711118323924258165984194923069440000,
-652412748111064113562667614520898290748100083402629731254608879204246771076826743768019155092121281321625305955144755277975075894067200000,636946890361599890947195409035827482879306276187187193594628048564723121226377342592919381570377437350676781088575517867695364825415680000,97405684041075247088372442472849654733628919081512219400766278703638220376189911775360345152445844174156893507273226830809143695114240000,-5856092205716648472662742473902557573407326521626868457828610703012067323235748958357881122350184323996453129349709421572999715225600000,-3316758582452681420249998556891764984381577988378352512281982133394705571198606582734990701807738424625511111710582758956830535188480000,
-248150565326532442518372181003917932297412058295379846955241144835029369989585389266346535053921872760498144420162909934390660300800000,52219663666317018605454371350620236651911321765141385490847448848877049138204348510346981081096398589018837628885329237840704307200000,12058097583150677785798254106749109288059815276796597993082324316372547262986555360616797015423669542672153940118356936263467008000000,232270423513473392582615188492385082506836583887913660347935057233743894352596380611478657823080678432148833171578518883008512000000,-235474841518428894260197776191051878442554041300399732976095331388928545334472978604236967069747601407825999344466891372243189760000,
-32215515404566790037767276907579927116208538266078169180420672895974145481931574368857347155625528035490764154015177309851484160000,984105964272367478262975714854003603875205482688157966929444566848400384259008517567341728782902343388989669714806128299212800000,729806770517269651328211863767852363900712155968954698100029435143565498054079552183240480363758778920820530440153004003819520000,65597822258087221553246642119352359206464220472469196951699808865479936964372174825692669762632992713497895399055240716615680000,-5272074457983514269163920176135268725938269406736397445373102318077108885155617007562062815498407793585419747407222779412480000,
-1692665116575853196267266711984547322141868287950232051582148325364495128885163984553502914858044998290533761530897812848640000,-107837607344224255930184365741638676231317303288313457887491995848737764839461207183304783910299384106725252395169490534400000,13403325581566383348169302189810360019220766108442365012844063781750954526704141140134909084168482457124331045155879772160000,3048270337113608735305113402776061063956626748962146977125426925102842613099224438410102908398996767720122390664284897280000,158170841714198650390622290178945668296714120541054128166016090256602638734613990575433642029224843677251949391097169920000,
-21558428072508943557728000140823544492124888689646715190543973920228035082493505724470093073490574016900759889724743680000,-4287646360286802080823062684907323236574261299691710419295475698512227921421660354747392930801721165376504364471692800000,-223292527291554866809354146383225637604081882260742164204811156149610357898699788905537048382536847307694103924746240000,21584434864903113842992833536874028057711125873096616078806519286135382950362136673766126833653963784800426585175040000,4544097049265695098732213829015856486218051750566784708592418322305778559735346123282947568154944135287208698542080000,
280410084454725246508517420664704467328676612375981740359952083706862457626025830694009102645121174282125623636480000,-10048514250100398763239979740297447791156343083321986908537771440178171422641026431976482681417455587025938432000000,-3287359749202232819528870714243059726895094958667937929375594510141751002335456727377738221105945442773369569280000,-258547970403835680639034056561336253489778677239256736643992184723348384176796338698299161221014885207781785600000,-3269707779074497120014798938645158540195487963353943621708463903485426565177073011374825402260376572665354240000,
1299532593095646596661866775657885918725755153640195425591247969432644203608589493362688648872407956536238080000,142321230828020482338302673734867553873472474583263459190721783570366899492829263310623600667688881840844800000,6444394691624125150990450551926625378332682685378504278622068806953357046721448160979745384915133439713280000,-88662695826327884265932785957746532832921487878808944195919698487951555727776118182538175183787145574400000,-35046573609928769429193088517767946528266418150955796569043752010220010973821979213417976937627024998400000,
-2615502570186969556444518693874031415105641583951872301360233311216470069933924542773962080667789864960000,-92940354713549905925247497992432819063859865029058217478298506821572863469845550728530646583510466560000,679943101806255112132233066186906495392822018763820855376047089433008249848615850035122489610910720000,298380595084026209209463779133689351157289053420170758664441912048625969473177793922056340215009280000,19345646979223334905817575548181162142902329257889059255189797855036183483763621431088445003724800000,
668154669275074964623652799514755706970885029968359401430024981933077162323683439748094163701760000,7014529402896289723942961959815757700711981343930978064189987567154825605355471416096284072960000,-614375095468765125942410089929412388003976877434310335568185248595564947580554341281864990720000,-41514824475315032244330933619935010578320832696611087473669428357727546699771019365055201280000,-1335365812424754804759758497785883798376982098528360030083215825766223345109444821148057600000,
-21294581332334233594448387691612540871207650350927477340903749366161410629896838645299200000,98983839075274160030079039096653774418820490578605827752975426084371524814194864824320000,12212387266765842832637269325523479990852902306726196903884023939511882249882340290560000,101436392711926565326487937387372932230904511898724019268257871485320832259880755200000,-13271904515274901759088941782470638177780840494210959201342835368116817712238540800000,
-862367204096392296998186119535589241023398149361376191490566047535035889311334400000,-35486715054567831718397557523556029091248352760541774295626357119467352543795200000,-1182402227734515898883483510735554988311079529745533281694162828834643651584000000,-32667275118821793452728374629568950282529504595630699788636771364301086195200000,-727148290017711694842226420295017236039304022640024958935719062851705907200000,
-12486863629870587012705828322032306765528996953126768040145455788394777600000,-155232009038564263120751360429472368203859872896432859304583666917836800000,-1244200383441728302735760426877450397832464268355997247838831694118400000,-4830246158197085164113634806360076037405294523990921070080000000000000]
def R2 : Co := [754369492673098864768984979181838414423608015626146539327297708456812502507025679415976307020793005211475234019373208784005895627543800645919865554679331059472846028800000,3879614533747365590240494178649454702749984080363039345111816786349321441464703494139306721821221169659015489242490788032030320370225260464730737138350845448717493862400000,2092683548195205776385238305899844193883541040686499625667612327415875478639345582923874074212156907958844287714716545066336073149808912673773847924595782422026099097600000,-23415184073246686206899318381569807003301172498715253298742094005414757856091467783809206834381570015588699163651019472321967303252967172247981466416121995544472269619200000,-41817981262313464463466538195426587320269889530389465327425860594516126623207404856831101410588316253360845426942556856860812540038783032158605895591923161732649467248640000,
51290817467675456511334236058424662704383174245472269120441714717641488763895494884184072690783396349192571495010518795386076566662446123093559099102944402006761097134080000,187457803946660220788659790944577423624593473250857660381476913717785279912384383764514631326262470518707028496044964164724736576941392953856130061365616378500871891189760000,-1068308869213002974176664883833599888557966142435799749482182980167514217498409975827012282074842386346202696745047532830777324431416452167019134998217354564419369041920000,-465707582414352243306731606121697607144634892429245658806545997550612380673223634303743213605377438825252824162219610662457309448048336039057126648765770362085879085793280000,-285230559567051757851786240115849645467714550877559582454358142022693443172386292783052657295992928433891486520572808811973543341176962723522505805389403731961515480186880000,
743881042771223655410772503869663563572038409113128815524756433212063189117642977386890324792495242349674383951574310204986111686999456010759414297573880073665589312225280000,881095286478943436325105181318327878887735662104634484670363404535546965202897027666880556581409158080250986978549842734565105442878868674339070392840007864955591993589760000,-756156424185974900205997491496046572018721526134407228550565352627941756157754592938451415012227032331223982683441703505249901687389786718042643887623433216954719723847680000,-1608319669272514834700579324018917565353926054334413531705355184764535675031905572297032306618569744319740662061229099347312238820603233511271053552449466960127564772802560000,330786781131999716182289382725074816034009666546835591938620823524189535500212300625741249655730162250256233741253754339793674486980349932489384508259084497721740094341120000,
2096486371217358415227995776769095556320874898560122278664939194326839686556004582695554865496875860163878695782454776302517491188008565239219894355587435348041342941921280000,406638450145171246048658010081086277213958724795056901236485732861709502726630429361076120011191011160305451234448069078257272495022319158104607823042340373692453497077760000,-2065118134783238859077929872326296007292065994282566381380973846728005595904753374674655786506422568424885771298705047540904684505544472795500458638423672135215966196858880000,-1098343407655443747371098210028643011492032087593316963505218596457512423770021928862796148167521648806792863698584352360589958321897248079878843210800368639524805657231360000,1545652149434388967952097638719350072617007105996399914212699117924779286074433408712619275846055810433461050055141716086174613825917339763927002976547213792118480494919680000,
1429433316628678564645918733418703496050843482742674578850918045141737495948293033275791004995914622830881199975806958143892128669449613544690478585991139665191670141419520000,-829055271871519662261334173163401433162716691940461926807083385340040394697625139954844742252694926225575408591195432964922928556790782429287640884763623819633113641779200000,-1334915391482055079933525547200408672293659395330172614934739318263374723229358671736407878487497201554512743019102225140209211739823891357944372647829588188405271258726400000,228060804767738545201489034586394856125102442928985640012894053225726045102113764827924381372785599525144209227408576725398255398244833786237655453452160660232979464847360000,976495963634210776086476202550625818755895829392513431067592937051433667197527979574077122495789763312162393652033806369580282785010518282465842991079207787709459165347840000,
107781199151117216126806801134705061756795733644339202974404437501579707182427654598526314948721328121069806573538458938575338711056395177953458659237144235015611005009920000,-574814627521133287851982835381977883464719024173481582568628301320050374048462981399063998139925399499627209599348111163371788474698776155198819669648267139609601769472000000,-205720459255785490389687003015095806208116174518050512972443405375334455763068270719599601886068692174186579168096012306004494789965908395804306326806766763246538729717760000,271075480944545351542640055756249617486732903991979855470172460604016347809358772712413774123698228165751473177962511310268025541038063337384822255910416886183232075202560000,173350467156569119729865690851844052969563700119772283337461357725155701994562191701216837037814588313348048395881250816400236278712096719482124271350386793738985673850880000,
-97564436394388509393301461911420380416641845073354248139155982248805634012029579993152399815528328903135424109702428053258658868349237754292159009032355364528783506800640000,-105982562960199411401718483340312053049018634917129244661878319154805924159017534502106153110239750814233967295626210985517552205294929799117280397291830730720195934945280000,21764971948495446837803277845852457043773372253813348467929557257763566141966069472925700942203274405039860807243856224748018046007574334975581061181160723657190004490240000,51654712068940894495295992383305726185220329887683677091722119741591848521387407753232733076171416213479748015914289098482897668266357385047636935617581525406907220623360000,1747948131722809755653743637679323129207103649713768300364268174327081935149993742038834842218000351310466583821981789604206048762677784106677977663944784213679286517760000,
-20618914044284154445635915812940617509773869369642307192150564860797347303703471266419071049351821706831732404124404603517208630005579351185776054444138989352159899811840000,-4911305420656159268726342741606137869364790847432482636699323488284705718531164249393793546726838261941567361253548477676097133408746775386799857291109738199888135454720000,6711955615988658028161676625218673821591348138384513092462867186393202653288495912249252246274692229873056867274278224386328957883078711137723724997396264182872518164480000,3095218486906708620289478493811839674207989070747665705401227008470569347487101016665197153532122109908779193782218165452233118642882312877352389106140434244628612382720000,-1705648705105219282180872171968934901317272529377959407162911457966562812358902131266863592826572121838316708626118631876483438485514295039102129503818366212492723486720000,
-1353672257566941437955410402176141397171048481305780429624093193906176971528439216645250081929981154051810216476794367849290448408601311747519791815938184593534122721280000,284866566793563397312071853504925553854573609404047481981360815842716820284985382973767020348577502574238636884102675690379679495276987490338467401778452238478595850240000,467814850058041497153212853232983631633238455578723641344197308359587017754658335665073710920178797356827737359373919382531507645426992459663329493318520311746501017600000,2998359127425261357094696127373281773953957191441704995394131222816764407972440826689880244284975102582714182631617029591650275681858761250685000456840284990634721280000,-132049563588211137928117344763115170040801712768501425738760988899674586707947615663543066869512419250493723091919635415868636473508831792366493367740429193158066176000000,
-24783130760020183105551295276526017131316243209129034047318675592125749632757418662560946113668345426891015948596182700011379380419901646558565850600237021983481528320000,30268920235026180438543444513571806585807067624888658253128065100829530486776955231187437567951122156441925073744774835732815042689960161663956975421084904212754595840000,11657526683144322188216597941964225886844164034368685165704469785329960243603015251430683240243268857411213992565907020322138694187570426354717927791900013890424012800000,-5340197964244214679271750630708479252998690358177647606506290521767308726638053573399205076193871301218048429544228225514250878859829810097316719074206515420200960000000,-3675458365297940062210463372356251687108515293405357215596328258618913698318662847657592679063165662501123529771211431105661989574665702096064628119485662129941381120000,
577570638983368486287093130381510219842782467591026684864656995402448111104280951823974153941246646378708043040401195948069008626131649901398606419081438253358776320000,903905138034782218709543465259475560737474208577524324724779404672448933036614931795531027958907143182761461397929404079972080931978546101540993796939342020901601280000,31485071620465662666423202167786300257426117331685868759761440983768941642521912280944059856823393795644640381456196246545554700295509277517204285510677507698851840000,-179020793092762423183266844584907354250581902279851792544206759649110433618413187938847469559252889627994684984354423840248995480073386471126708679346217179466956800000,-36137383070486472768346355065923585397670966405121627347757715897930061989605524208323943509898587413966295828096309525627075056103077626740254592597363473671782400000,
28015740899969634017140543391154549382957883528756769785734637419229189180802168064016382741705671953915074686701528887794548018056752252829747355672742354988564480000,11248914688742978579924927611155151699597478551475134469198988616771836228464036605874240965591420524082868166018835796389490373716645205713449647020458415468052480000,-3120857193361584671432944219581835408681870140740910605854607897882615052454556038470071531275139561280155709150780713165248175832787931682153304474423074446376960000,-2432480283593185429248280742350997330740398054121198907399908705883861036079846628279101648293647911459827995415696545153251538418923575926531720593626234334740480000,122355059034830180247133170469067827068461368511070427628678178958281216848612848992642809133881051226689137294102051643963564657770253244558095745558340907827200000,
407984053411164373503004533851554117975447572625071251412646361031165947335086774396384375977333850660812620206562181676338653655447634490658488811142550892052480000,46344129672223772788506676934023318148732710465021108926717394108752654613255665385225230602373445231758065388582555556246011270161803520314479868585451464949760000,-53422428046544347751534068628224504206670579768621536876078474468631071059975914511653632240227536342645624346856788561901126236364479966013978680574949699092480000,-15118645961687910104223605948131010903336616861601447838280954602516317076071686773857847519425268807391140918465817633926387249244796102635355774947688615772160000,5053290366637862907268652327324409198916367926354593090065218211734680441713890710212344907948213949499293676939142767607532739390953754144974019535094184673280000,
2823095168658988775575386618637586335342478892476841704892622983681373497993142706217252285130060685377031037559562221949078303021520615677713503653681210327040000,-216689964001306951266150796449536733248171289778393340889469790777147651915372705692520476863781640934736567173417528862275241507953597432758449124918364733440000,-387942281183860355278180255782733565729866554446921879085125268786720520489017176275838669226703781488753484979741966859243393642131327145534823307692054937600000,-33573529054112440807232364784297309932821228172645674209681922347230962368768028505507938765535159204509523476681571536979069322628416668561722893607884554240000,40315380722047206454289226642608013617339253893394459291083167342022029934771840894095806947561738426373826186584825631765105315834105297926356999398081167360000,
9967734502048462129204766142099740071382375063183105551166308992012017098117919354615449147583795863769833504973741473838128320831328565717410795430357237760000,-2894973761451288980587334262118982457169140082641711246969337800419831564662029671197651231041538309183575733765798867184017769584854223107980448329052979200000,-1493074801032741799367992182764104834617441401101683902744453080626571960908603410287567282678869791395546021180482847110882353893724401574677289155858268160000,70444095034802219023750632363084837140609600236053762198959429690076437497523400343781457185135384649298331581685232468262843615667237406880838096026337280000,158006141724776616827182946206841583298797215107339952836349874630881628096508379641157936490816287340067287301944226425651029374444040503861969226846699520000,
16933467346043930913655062719431013712082430682479391178022011592964321571280047046515198443637549860693433276003144711187063875362212732177592957586636800000,-12035808363096486555323418421404616994736934595602994042574880603179050441462896557251440796692158208132711370541958099096024604225855316990987557928960000000,-3294018878193650135585110698166260573993421610000128154032466145489194677337479751237763644884884159870061390598964586356653985400721410755117426482872320000,547814944036555367590074007510108278197824936899201772535656259188679046125780008177718100760178905529512744653243975789286619595222735093311238328811520000,354146111485918059798828538495053200810257778592419556247835134152852947003999058736396598576471780639526450899612783351564297526785683092228460353945600000,
7986990583273137693939231946766427908521398814527382798000574101748784236344931772309071181919590610281533928240471780883720615695056498468505444679680000,-26250455134330531764989802966092862723257063406340434760476623900657035773634353778422690266017325528254303095109647310184034579071484523486844005908480000,-4411187106051539541611213771692578111143258354656560025489353938455890147913751298952545888951071675655885633519154694442907187045590334062552028282880000,1255591549497297528597657145251975895410442825606618625141198996545845597311902670017450228058924473864821043664369626712684686066420831561428668252160000,487904800562296745947017038528356989071607286914507783427153824105682349695123736175150700149904123566474213120310811045665145068606629607985538662400000,
-14427581668614788906204018837067416523802086802492513346696792578596422490534827758764482483088450198422352459863142732658058103320159687177844817920000,-33680516091017121601552402547084458330656300300042027717118433899679173046431640924288806443457277673673560490449023355758693797688870745862066667520000,-3877790469944977666759310837609211386606554213229737569050193820166549381377992261337730884652823811095044299386271831260730543726849653913681920000000,1483188386452531591771924311828743568033424446023665979700144881441101071905365305682871873953411310185523317333510393978900499755676961096408760320000,433736951513480663128135099302168880915403229821370360079509243480007620338036462817363897171046474100729418324255777242789508372772297122911354880000,
-22537725197874210470533587674085431480302379762677486971786517149731479175259498194281853136646757257919940224419438619461628334677374883353067520000,-26557235959433744316368730906046297876670167508217136836421194636042837433858157772898727407201880717819285409340909203627602761914506956662374400000,-2493825208334694193815737693806044884729789830941054579480922993298095719493997482096849036807459572337082491858021230213645980976625666983198720000,989263254889913953459478887397776944165106742609402244995769730948051245926377810182547364541148079130423180140478583821809005337723569333862400000,255324029240542291234561006487124748661772432803090371115997657135526401844158577655591873162327671878033143369284567448146930812890972474572800000,
-11406183170587307918477667044652031809047694159861621147941468631641067806416194064745292771449191921015735407384141740417449362555646802657280000,-12962910059265881122375877176581747615859567783660012405862128753512727903490910505750618010688536130717722986914115411876483210013984497336320000,-1240679439864498152582222632131292456625258428758688959324905921373745751343477503343832471244475547245860805153870527813688216680674917089280000,372726920706193957164025320189649387805242012467838282783649069171748199442827012129477750655152027078104841203979817621658484808598033530880000,98538327776532480354977644747165295629593777212257564751564385353805225344507220332606564531258131731642782281716685862293899565029685985280000,
-1420604562709058317606475575824300822908251167028231352910363242955800221471987407527294991910963052158724130613659557552936071630348615680000,-3817418521456556590090906144804545395047946528203930094618112861007707344108725123842411971272700751617823194906023979872344715288211619840000,-440343165355669790522919392179024678907970697824908707871922299819725259343227457935064512280090310077542404968409912381409351934117150720000,73923463936732586846404690217702793602241158869351573691558675507891730964073127822852271286206503389570667825531226578979062723851059200000,23760533988935366725110624379849244829054682614277296497421431037111052701811155703412480347507784100065899277186551445519174594923069440000,
652412748111064113564915533968444371465952278916992868353542869147202475557129290900857513515185104242015417092959011513290275894067200000,-636946890361599890947261913769320061261407111994990369352143228397709827455982191057797965768427812097468823862157261074914564825415680000,-97405684041075247088751908829511461863926527866127442982771177886740762916366641196667815047160227863867602267196190307452983695114240000,5856092205716648472593167532613200108302327653176208377442640375989208316333971534146218239072669509584410785007255181030279715225600000,3316758582452681420291956356492789307134127990437385427448334712883695784884269444640090191880221917751450813045693682016030535188480000,
248150565326532442537117655390764418483037220903609095414110311048295715334565727441173428729983876386199749182821447406390660300800000,-52219663666317018607263070581519684500237296336577517623741073406983949289166269981437791887208714453935360481563750946640704307200000,-12058097583150677788633452993674619054064766116032738559329161396632592603382137464357858335764838580324910559247908521543467008000000,-232270423513473392949618194382555278048448957901533996062998986248654634471319900139115069940923770543070382831701818723008512000000,235474841518428894524050209527620443095937190270050896650024833124552873530622050629139544465167790191079356061691646572243189760000,
32215515404566790135302888613347117878798637367634366243262346535710057626841100326006780175165520701357523684835580509851484160000,-984105964272367486884982354821765343273012127055097706702117380100844166744134342091230374552031839954518009287132528299212800000,-729806770517269663428530914898369990120202877851019648839410549407960661027337369900252927153156826913792954542696364003819520000,-65597822258087223225485647793109859530599194686617243663013591721161246132328736274170517726283147349758681475440520716615680000,5272074457983515086837045881778578414575804106278747095260013900416193045135235174417720893132028278443703304271222779412480000,
1692665116575853523323802219957126187730741855588503204210300690164288338473170048546523625713131970703175225031697812848640000,107837607344224252659511587249464376308757901032374416108258025143543865823658747878807054694018590836137203396769490534400000,-13403325581566411720187115238073255141517292779581649845003058715337687284476460390246570938869094619584796279075879772160000,-3048270337113614490125840584892443525746492235890752370930774059560041343466631596363584058041678307510961625224284897280000,-158170841714197679725714286333269857293165513573704783224633761669959113772021600651536771050847163599578682191097169920000,
21558428072509575923937088166650019481533397033533432823073965147703775851186275328835847396705568473513726289724743680000,4287646360286868781646694122065872740650767336344080839316706340774929977368436555771510499015909063697400364471692800000,223292527291526543560854793297584916416217808087705738178212616944286625404936299095189064869265292205552663924746240000,-21584434864913498581380586565983061279295303557567898290411589612087614330040629510214900224933728948607146585175040000,-4544097049266198108206458745082854005964549012626172620874573043578925224852275905420607165945512148650408698542080000,
-280410084454226529707365900218055556831850275695666563821330655637722599556273349311812931010747680419725623636480000,10048514250236795300093986578026288874874952860820442751448642075444265043677158227929571930373320188625938432000000,3287359749205491439217775493444373511223205098727958137366955546417216432355896093435679346515404683733369569280000,258547970397657627971009090001932378298832615900061616991898636719054539253859902405617779394211910487781785600000,3269707777561440968190792961941859747542293082287774535847955379280096957212782727681923971384626172665354240000,
-1299532593147090833618808062542661134016975372326994758484561954208329076177640347558273396928881556536238080000,-142321230773841250688149491040339140194765292059306138991029978920697254154021212503956547157442481840844800000,-6444394677481748682472096161127801370343091653977842772558598425358255810639936708571413956133053439713280000,88662696868952209792730038933232892844628101949874230142217969866975484620185775445558891789227145574400000,35046573322234831993359190028248332604952068638066819462088400234241071591093186348099608579227024998400000,
2615502469290226601315263805928521292498878579402130325411232322185633251095001880921362170267789864960000,92940341421325753197492872748788828077040449211050252272816301158294033317744117125651363383510466560000,-679942986193680798274982229124318566065812467349341832257586539417071249700489047175008569610910720000,-298380181742225364052948835277645136415116095612011718731489949878859430287028343686572180215009280000,-19345555887313854637217368454367249441371721978306249747202733031614861429348611777328445003724800000,
-668144408046138239082677196258031947172213435092198749086848444310826477811746103325694163701760000,-7014353333236414153877616227242413157951380070683740060963362058977298167990231403296284072960000,614186540626705083841274348888659754069784485527344893822934251637164708650986914721864990720000,41467510107099710491966508139569907258405926190683084204021755959812821253731549285055201280000,1327997139637907056409716730017287817268334163406447304980232407422760500691806421148057600000,
20416028355975658959659857360789750812806786912885633143083624385314582463548038645299200000,-184375179248135840770301347401986281520943422182317888558967812307517242062194864824320000,-19157808040359124550169998263601796620091775120973402279929900444808764405402340290560000,-579649619576241158618425982481535026518498942969152283776542573579684726019880755200000,-14703566345199556744406910086865305217765882551375722556437512660807495887761459200000,
-525812056043326803373431239122591535288987082043702035588431512177424910688665600000,-22580841753468383054031896811091707689745445047229079536281060526407847456204800000,-842909532083230893517271125210413557580549362239088690384308669937836348416000000,-25253566606869725987033709481419878675887082175512965838356368921138913804800000,-597485133229321898580095476505452526249621083059304260290077417148294092800000,
-10831053093902677675349461432974833103524314255548923607244342611605222400000,-141634919844228591065672634769417905055069528548049149662533133082163200000,-1190243680289602619977511515528027925019804171735426971481488305881600000,-4830246158197085164113634806360076037405294523990921070080000000000000]
def R3 : Co := [0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,0,0,0,
0,0,-30243245607637182953496332343484826243848929898448768242410494137272256976863803693875160746655394954047651840000000000000,-155536691696419798046552566337921963539794496620593665246682541277400178738156704711357969554227745477959352320000000000000,-124213330174224144273288507839312679215808104940057440995614529492368198297833479456987267352334657846981427200000000000000,
731392776429593097957003139327133042835938406727791640148090521483012745256808313821266642546666184092785049600000000000000,1535720931069295182136587174894430385113812051649090832717519033109392531528338282505586811420224524201754624000000000000000,-953805333074929061599495065304641351121736623074890562700486480502317434763150836842373340628249263040039485440000000000000,-5375645163259248017113166584819625409962965267953148413247663336854625144274846706009677769621150331903169003520000000000000,-1876222081689209936753783812775383335289665805732193206623393842709992973018563667211486311905854727621129011200000000000000,
10209739331717690152789324595147395059076350917449285821425842070032352413732393631325370250056470427926842572800000000000000,9954243093266855876714839978461963644744406547133063720021338611762670182010711645038391700471911333329528422400000000000000,-11322223677876518956738355568411837256475226701125471561717124635340654512763800625989740142838793298879174410240000000000000,-20871842590365061902049933312475760606392102475496419679764367117406684329843453614948741933319073845298614763520000000000000,5067226504835555808285049195162455695060052178128419366377041040956629329528011523369323427722054766864367616000000000000000,
28004006064178927865354036580647311136778365645023062793515723968168955706278462388220605827567634374779417395200000000000000,6382397048535475985060165961399981811215505587229957611816282700502008746235647843491022724863214649071789670400000000000000,-26400635168549553756118477655762737094102972155790564774315197246440856462171434680641733637184277082152191918080000000000000,-16348048127573012038248800406145229289333740750597534965784423473967705919711320245372551061682253156677257789440000000000000,17372311263068221517689442429681170402208232155265564160843485406546488360725666241210271585491493017604639948800000000000000,
19647451683638477733351638184232291066466964511315461285224801415641753752229425085359529172216298367138503065600000000000000,-6690200424614226884998257811266764335326308303073370195895017427153096576869708171540592222305202336459390976000000000000000,-16344181685948651853918282511550568015701244122404379091888855538433297137755777111077398323057552219793690460160000000000000,-657486096043572723199551364505855610786531354817087916745149757725424947398083886701701762700272728331601838080000000000000,10167308216332551176094601017455447996788364259610212036037754820049428414867372673050355244559544669642634035200000000000000,
3416904683306137219496453526391867098866825540011195079757984802993559475212907568916397288951052077981342105600000000000000,-4736086605643027348633941209091749569736548062483625933092161726747443056779060854451818531721769522376055193600000000000000,-3150782411500741081058155533836551266578232153528792910079960239932729029884715451033445483043632604256990658560000000000000,1514810950819523089938687614214574363351345798823532240099237756603257074897333498719715646947187677397432401920000000000000,1906677247775453183490541900625158846857928441055778284117346888143161717017806477631445863277535553269425766400000000000000,
-182025531378745879502226630758702210245525864443632252558499951053696818667188434792386841907153423183537766400000000000000,-863201409667602368928348982031548316133252404342202062572823192479150912575734556130540437861258774960301670400000000000000,-144382899785240927681061847860967204692050964307809833267988652313022781557587951756640028498020771418110689280000000000000,297778348418546401174267685130840928821181145540815520345082401806672945861629498480543685081781954963004456960000000000000,125947865460539922077751721785844705616582955414456051942015464848967029042063367503930463612051764250306150400000000000000,
-73923401393091145306894318241030899049481874630538736899099686882952933286986098345910061086238167585626521600000000000000,-59582551639297996958439880460861483344741002680013591055931187004118840193545064414114706339258691096464588800000000000000,9540161738383947372514777518966941603500753884897628861949209191661529439457499756109116187071209511615201280000000000000,20287075358881234752400986327190691666568365614020181800770568555813648786191638304199183453905616297724477440000000000000,1884752984677016095310377317601473077185007230850443518194487656698341487710576445530429913700945394401280000000000000000,
-5181592510129419359869572799801168574060680987676632229186623232630084931640916076001197961434583022331494400000000000000,-1661190910715239739748909909222416986169447633156091685827265074856439211759551750552621399401863427443916800000000000000,938002729691838127599424277813954573301661083847105461439563514906456011229151827936875121525717612426690560000000000000,607855988361444364072346352127805466778806503671889547061127077372987620316845464974747650786885476894638080000000000000,-83195494884858700267133555668014142564261876071319553480530713998668441816810226087766237054603366078873600000000000000,
-152247719202489961396874673157502634694738427536205040884457850128384170317143027082725200532495542727475200000000000000,-15374501711357028809441432734550738333258457027338025107162678800251967496444923824545543200921607995392000000000000000,27453424330686495589688878283354386276256026585541286470909289755386866211192162024315523376639495603486720000000000000,8852051510340941746966339711498557807823247792451049559217172102903830458641357926555603769065163047567360000000000000,-3195450009255044537909451716189068490878199261757454071530187314356559894015727503188158862627187353190400000000000000,
-2247919447546080717852195514363137098933989942955704480302547132838358423063822920390111137814256235315200000000000000,66504733492578382100835807803175757515179832986706229604848464878584198050374746792042773581743207219200000000000000,379466356661807130297608784615223582004899183102542540176729421307469894714383689710708759922963476643840000000000000,69574941289357465104998868450660080385970327022859006901777424211662883277514814412042344342454240542720000000000000,-41957799601024322752550002059032915166352579488990213685662861905099490072483493125939701335110923059200000000000000,
-18745474386846486185625162608229248458869166213266345344980338174826893676062003625701604762658537472000000000000000,1808699230899447848325974571436132132893624558106900150961921471090810806112315864916522852678421708800000000000000,2835198886925509766004950839236140566246837080260045340395582103741061320341169037652756619129551585280000000000000,367003005890170195541612374013620335715063929014910740118723519527636412117843092110921549660123299840000000000000,-263852433336568564653383148969651163673929501735624328196149072024902577395420188783253356717224755200000000000000,
-97535611705767190762590099101556197062841673639735912144909525957149433019539992665866759530820403200000000000000,8622006639967761739397806644366939739772672813252443782485125824523888645769129496565528339572326400000000000000,12100319051130517626219490721882064950739381114264395162973257817717012446789398047992972424102543360000000000000,1672239005673757500324134974214148046711313782855681309167956561448477847963650154636260786076385280000000000000,-817673125705643309688637534699542349649886911582339084159979618166855658077633620484858283556864000000000000000,
-327056535507972578865588873567638271152628152364799793209588006063993020710855086972412641463500800000000000000,3270672778492174299922559402255939041779233970705193899015802459304497729216280793270588048998400000000000000,28372017813048262895122296526671139284832158994933586732757772319250111661854700612162460465233920000000000000,5754820727182116382461789865486928605393805347134457198730367407157953481149642681539790839234560000000000000,-970664908003845675811003548606967349344941382328586643524962592389923896870978377680077673267200000000000000,
-632366209088025826474989408508343886717632529991227475740768692769604365754323214994456612966400000000000000,-66700823631437158549504076506036652370420021230642262702055946776201024117568214187898320896000000000000000,28323248499353085640721187864074173036426026598539205323732493763489810347983513271555102141440000000000000,10384738387753029109033221584177684471282211605070325952231379678492836448773391279765163806720000000000000,503009474244916066997519746497262059387912282154721273146665116929782137659597790568013363200000000000000,
-498716801151520446648910496826336680315176538621428069139858069752481382196171634373493862400000000000000,-136396536854006837728841083718609777498455842910870635266093621036131795953089248955864601600000000000000,-3258619688904779201313784328110140060020207991361036275465430020439366057941125409459240960000000000000,6178052668024966559403875190946061339195119652093548004293844922936436292681381826802974720000000000000,1513056151824005976703298792653194881066169085860508524205329607964290283692901430875750400000000000000,
51444236956941286884775215291220218686799332893313984775684872569050854195584748056473600000000000000,-54179231650153182694528413678707182523957320199691804649669645338808050806667053510246400000000000000,-14142376468518354390798824007989591031400661506063470381595101236081511452408331428782080000000000000,-1042624325526797252975486360011706614071065285946298271379023928892409657263020716605440000000000000,287693937435833898489519613923314349512888977106955351775978939382728792865318368358400000000000000,
100896742955129254887945510122606763004549741975949000989030836818838922661852599910400000000000000,13292224152727754625243643990986819415818007965205482205663278830152101433602879283200000000000000,-115612574313857250837062587929327009551414479023118460550015937000148126802860113920000000000000,-413341800845156514943856044214742172957808159039932951962169766539186149450235484160000000000000,-91091909480268600207093813912701530607279582809507987064823421322054415009653760000000000000000,
-10261228936725540975603256723759798671594876160652343176537622250684511937336422400000000000000,-176069659875570065345732573344542760601273247238003226625508177527437365240012800000000000000,188554842060042101135741040752633934192391906965441745250996958400238929567426560000000000000,47314368215321752364425480365103319914906505928003269647672397914725446039470080000000000000,7368672786847748350041767768595981108647935121912725102983418343462844417638400000000000000,
878552976358574634788530330822790058400863438041844197820124980846828166348800000000000000,85391340172861680740222308305332507102122931603712060805992386223145717248000000000000000,6945420773593281717532728938078316629238872814247205376045876505296882155520000000000000,478213226864314593291938045094162094287594431070428264508284702094363893760000000000000,27975470860474458503495851869335943395546723045586681757780348028924313600000000000000,
1388179260139719100371617358658180776312385231405078227078997559712460800000000000000,58067556808036214772429454334647736780993797807770853831907417645875200000000000000,2025311759817746792400754635945968545891628891984621972078471498772480000000000000,57920841725691519439762084110988828958416586771143665626993140285440000000000000,1324633423247033593422321896800469762288925105699329219225796480000000000000000,
23317916723773264688055289755007139869053311208675691647389798400000000000000,296866928882792854186423995198890273258929401444482008967116800000000000000,2434444063731330922713271942405478322852268440091424219320320000000000000,9660492316394170328227269612720152074810589047981842140160000000000000]
end LInt.Ref

namespace LInt
set_option maxRecDepth 8192 in
theorem ref_cancel (w : ℝ) : ev Ref.R1 w + ev Ref.R2 w + ev Ref.R3 w = 0 := by
  have hc : trm (plus (plus Ref.R1 Ref.R2) Ref.R3) = [] := by decide +kernel
  rw [← ev_pc,← ev_pc,← ev_trm,hc,ev]

def MatchedA : Prop :=
  (A0 == Ref.A0 && A1 == Ref.A1 && A2 == Ref.A2 && A3 == Ref.A3 && A4 == Ref.A4) = true
def MatchedR : Prop :=
  (R0 == Ref.R0 && R1 == Ref.R1 && R2 == Ref.R2 && R3 == Ref.R3) = true

noncomputable def smallRef (x : ℝ) :=
  ev Ref.A0 x + ev Ref.A1 x * Real.log (1+2*x) + ev Ref.A2 x * Real.log x +
    ev Ref.A3 x * Real.log (1+7*x) + ev Ref.A4 x * Real.log 7

noncomputable def largeRef (w : ℝ) :=
  ev Ref.R0 w + ev Ref.R1 w * Real.log (2+w) + ev Ref.R2 w * Real.log (2-w) +
    ev Ref.R3 w * Real.log (7+w) - ev Ref.R3 w * Real.log 7

theorem signs_to_full (d : Dimensions) (hA : MatchedA) (hR : MatchedR)
    (small : ∀ x ∈ Set.Ioo (0:ℝ) 1, smallRef x ≤ 0)
    (large : (∀ w ∈ Set.Ioc (0:ℝ) 1, ev Ref.R3 w ≤ 0) →
      ∀ w ∈ Set.Ioc (0:ℝ) 1, largeRef w ≤ 0) :
    ∀ x : ℝ, 0 < x → full x ≤ 0 := by
  simp only [MatchedA,MatchedR,Bool.and_eq_true,beq_iff_eq] at hA hR
  rcases hA with ⟨⟨⟨⟨a0,a1⟩,a2⟩,a3⟩,a4⟩
  rcases hR with ⟨⟨⟨r0,r1⟩,r2⟩,r3⟩
  apply certificate d
  · rw [r1,r2,r3]
    exact ref_cancel
  · intro x hx
    rw [sf,a0,a1,a2,a3,a4]
    exact small x hx
  · intro w hw
    rw [rf,r0,r1,r2,r3]
    exact large (by rw [← r3]; exact R3_sign d) w hw

theorem densityBound (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    |Real.exp (-(49/2)*u^2) - Q u| ≤ 0.00000000001 := by
  have h := LyapPotential.T76_bound (u^2) ⟨sq_nonneg _,by nlinarith [hu.1,hu.2]⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add h (QBounds.cmp u hu)).trans (by norm_num))

end LInt

namespace LyapPotential
open Filter OMA.S_oeis_a344388
open scoped Topology
noncomputable section
theorem disproof_of_certificate (cert : ∀ x : ℝ, 0 < x → LInt.full x ≤ 0) :
    ¬ (∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
    Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
    ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
      Tendsto column atTop (𝓝 (Real.exp L))) := by
  have hp : Continuous LInt.P := (LInt.cont _).div_const _
  have hq : Continuous LInt.Q := (LInt.cont _).div_const _
  let p := fun z : ℝ => LInt.P ((z+1)/2)
  have hc : Continuous p := hp.comp (show Continuous (fun z : ℝ => (z+1)/2) by fun_prop)
  have he : ∀ t : ℝ, 0 < t → R p t ≤ 0.055882659 :=
    gaussian_finish _ _ hp hq QBounds.pb LInt.densityBound cert
  apply Lyap113.obstruction 0.055882659 (by norm_num)
  exact A344388Transfer.continuum_to_discrete _ (f p)
    (f_continuous _ hc).continuousOn (f_endpoints _) (separate _ hc _ he)

end
end LyapPotential

namespace LyapLogs

noncomputable def series (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ)^j * x^(j+1) / (j+1 : ℝ)

theorem taylor_log (n : ℕ) (x : ℝ) (hx : |x| ≤ 1/2) :
    |Real.log (1+x) - series n x| ≤ 2 * |x|^(n+1) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg]; linarith) n
  have hs : ∑ i ∈ Finset.range n, (-x)^(i+1) / (i+1 : ℝ) = -series n x := by
    rw [series, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_one_mul x, mul_pow, pow_succ (-1 : ℝ)]
    ring
  rw [hs, sub_neg_eq_add, abs_neg, neg_add_eq_sub] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - |x|)]
  nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |x|^(n+1))]

noncomputable def atanh (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, 2 * x^(2*j+1) / (2*j+1 : ℝ)

theorem atanh_log (n : ℕ) (x : ℝ) (hx : |x| ≤ 1/3) :
    |Real.log ((1+x)/(1-x)) - atanh n x| ≤ (1/3 : ℝ)^(2*n) := by
  have h := Real.sum_range_sub_log_div_le (show |x| < 1 by linarith) n
  have hs : atanh n x =
      2 * ∑ j ∈ Finset.range n, x^(2*j+1) / (2*j+1 : ℝ) := by
    simp only [atanh, Finset.mul_sum, mul_div_assoc]
  have hsq : x^2 ≤ (1/3 : ℝ)^2 := sq_le_sq.mpr (by simpa using hx)
  rw [hs, ← show 2 * (1/2 * Real.log ((1+x)/(1-x))) = Real.log ((1+x)/(1-x)) by ring, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (|x|^(2*n+1) / (1 - x^2)) := by gcongr
    _ ≤ 2 * ((1/3 : ℝ)^(2*n+1) / (1 - (1/3 : ℝ)^2)) := by gcongr
    _ ≤ (1/3 : ℝ)^(2*n) := by
      rw [pow_succ]
      have he (y : ℝ) : 2 * (y * (1/3) / (1 - (1/3)^2)) = (3/4)*y := by ring
      rw [he]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)

end LyapLogs

namespace LogCert

def fastPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, a, n, acc =>
    if n == 0 then acc
    else fastPowAux fuel (a * a) (n / 2) (if n % 2 == 1 then acc * a else acc)

def fastPow (a n : ℕ) : ℕ := fastPowAux 16 a n 1

/-- Approximates `S * log((b+a)/(b-a))` from below for `0 ≤ 3 * a ≤ b`. -/
def log2atanhSum (S a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let j := 2 * k + 1
    log2atanhSum S a b k + (2 * S * fastPow a j) / (j * fastPow b j)

def scaleAB : ℕ → ℕ → ℕ → ℤ → ℕ × ℕ × ℤ
  | 0, a, b, k => (a, b, k)
  | fuel + 1, a, b, k =>
    if a < b then scaleAB fuel (2 * a) b (k - 1)
    else if 2 * b ≤ a then scaleAB fuel a (2 * b) (k + 1)
    else (a, b, k)

def logConst (left right den m : ℕ) : ℤ :=
  let S := Nat.shiftLeft 1 (m + 24)
  let (a, b, k) := scaleAB 100 (left + right) (2 * den) 0
  (log2atanhSum S (a - b) (a + b) m : ℤ) + k * (log2atanhSum S 1 3 m : ℤ)

def logSeriesCoeff (S s r j : ℕ) : ℤ :=
  let num : ℤ := (if j % 2 == 1 then (S : ℤ) else -(S : ℤ)) * (fastPow s j : ℤ)
  let den : ℤ := (j * fastPow r j : ℕ)
  num / den

def logpolyCoeffs (left right den m : ℕ) : List ℤ :=
  let S := Nat.shiftLeft 1 (m + 24)
  let c0 := logConst left right den m
  let s := right - left
  let r := right + left
  c0 :: (List.range m).map (fun i => logSeriesCoeff S s r (i + 1))


private lemma fastPowAux_eq (fuel a n acc : ℕ) (hn : n < 2 ^ fuel) :
    fastPowAux fuel a n acc = acc * a ^ n := by
  induction fuel generalizing a n acc with
  | zero =>
    have : n = 0 := by simp at hn; omega
    simp [fastPowAux, this]
  | succ fuel ih =>
    rw [fastPowAux]
    by_cases hz : n = 0
    · simp [hz]
    have hn' : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
    simp only [beq_iff_eq, if_neg hz]
    rw [ih _ _ _ hn', ← sq, ← pow_mul]
    split_ifs with h
    · rw [mul_assoc, ← pow_succ', show 2 * (n / 2) + 1 = n by omega]
    · rw [show 2 * (n / 2) = n by omega]

theorem fastPow_eq (a n : ℕ) (hn : n ≤ 2048) : fastPow a n = a^n := by
  rw [fastPow, fastPowAux_eq _ _ _ _ (by norm_num; omega), one_mul]

private lemma div_rounded (u v : ℕ) (hv : 0 < v) :
    |((u/v : ℕ) : ℝ) - (u : ℝ) / v| ≤ 1 := by
  have h₁ : ((u/v : ℕ) : ℝ) ≤ (u : ℝ) / v := Nat.cast_div_le
  have h₂ : (u : ℝ) / v < ((u/v : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < (v : ℝ))]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (u / v))
  rw [abs_le]
  constructor <;> linarith

private lemma atanh_rounded (m a b S : ℕ) (hb : 0 < b) (hm : m ≤ 1024) :
    |(log2atanhSum S a b m : ℝ) - S * LyapLogs.atanh m ((a : ℝ) / b)| ≤ m := by
  induction m with
  | zero => simp [log2atanhSum, LyapLogs.atanh]
  | succ k ih =>
    have hj : 2*k+1 ≤ 2048 := by omega
    have h := div_rounded (2 * S * a^(2*k+1)) ((2*k+1) * b^(2*k+1)) (by positivity)
    have he : ((2 * S * a^(2*k+1) : ℕ) : ℝ) / (((2*k+1)*b^(2*k+1) : ℕ) : ℝ) =
        S * (2 * ((a : ℝ) / b)^(2*k+1) / (2*k+1 : ℝ)) := by
      push_cast
      rw [div_pow, div_mul_eq_div_div]
      ring
    rw [he] at h
    rw [log2atanhSum, fastPow_eq a _ hj, fastPow_eq b _ hj, Nat.cast_add, LyapLogs.atanh,
        Finset.sum_range_succ, mul_add, add_sub_add_comm, Nat.cast_succ]
    exact (abs_add_le ..).trans (add_le_add (ih (by omega)) h)

private lemma cast_shift (n : ℕ) : ((Nat.shiftLeft 1 n : ℕ) : ℝ) = 2^n := by
  change ((1 <<< n : ℕ) : ℝ) = _
  rw [Nat.shiftLeft_eq_mul_pow, one_mul]
  push_cast
  rfl

theorem atanh_bound (m a b : ℕ) (hm1 : 32 ≤ m) (hm2 : m ≤ 1024)
    (h : 3*a ≤ b) (hb : 0 < b) :
    |(log2atanhSum (Nat.shiftLeft 1 (m+24)) a b m : ℝ) -
      (2 : ℝ)^(m+24) * Real.log (((b : ℝ)+a)/(b-a))| ≤ 2048 := by
  have hx : |(a : ℝ)/b| ≤ 1/3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (a : ℝ)/b),
        div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast h
  have hA := LyapLogs.atanh_log m ((a : ℝ) / b) hx
  have hX : (1 + (a : ℝ) / b) / (1 - (a : ℝ) / b) = ((b : ℝ) + a) / (b - a) := by
    have hb' : (b : ℝ) ≠ 0 := by positivity
    rw [← div_self hb', ← add_div, ← sub_div, div_div_div_cancel_right₀ hb']
  rw [hX, abs_sub_comm] at hA
  have hB := atanh_rounded m a b (Nat.shiftLeft 1 (m+24)) hb hm2
  rw [cast_shift] at hB
  have hT : (2 : ℝ)^(m+24) * (1/3 : ℝ)^(2*m) ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    calc
      _ ≤ (2 : ℝ)^(2*m) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (3 : ℝ)^(2*m) := by gcongr; norm_num
  have hC := (mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2^(m+24))).trans hT
  rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^(m+24)), ← abs_mul, mul_sub] at hC
  refine (abs_sub_le _ _ _).trans ((add_le_add hB hC).trans ?_)
  have : (m : ℝ) ≤ 1024 := by exact_mod_cast hm2
  linarith


theorem log2_upper (m : ℕ) (hm1 : 32 ≤ m) (hm2 : m ≤ 1024) :
    Real.log 2 ≤ ((log2atanhSum (Nat.shiftLeft 1 (m + 24)) 1 3 m + Nat.shiftLeft 1 24 : ℕ) : ℝ) /
      (2 : ℝ) ^ (m + 24) := by
  have h := (abs_le.mp (atanh_bound m 1 3 hm1 hm2 (by decide) (by decide))).1
  rw [show (((3 : ℕ) : ℝ) + (1 : ℕ)) / (((3 : ℕ) : ℝ) - (1 : ℕ)) = 2 by norm_num] at h
  rw [le_div_iff₀ (by positivity), Nat.cast_add, cast_shift]
  linarith

theorem log_one_add_taylor (m : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log (1 + u) - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * u ^ (j + 1) / (j + 1)| ≤
    u ^ (m + 1) := by
  let f (i : ℕ) := u ^ (i + 1) / (i + 1 : ℝ)
  have hu : |u| < 1 := by rw [abs_of_nonneg hu0]; linarith
  have hf : Summable f := (Real.hasSum_pow_div_log_of_abs_lt_one hu).summable
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le fun i => ?_
    dsimp [f]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one hu0 (by linarith) (Nat.le_succ _)
    · push_cast
      linarith
  have hs : ∑' i : ℕ, (-1 : ℝ)^i * f i = Real.log (1+u) := by
    have H := (Real.hasSum_pow_div_log_of_abs_lt_one
      (show |-u| < 1 by rw [abs_neg]; exact hu)).neg.tsum_eq
    rw [sub_neg_eq_add, neg_neg] at H
    refine Eq.trans (tsum_congr ?_) H
    intro i
    dsimp [f]
    rw [← neg_one_mul u, mul_pow, pow_succ (-1 : ℝ)]
    ring
  have h := alternating_series_error_bound f hanti hf m
  rw [hs] at h
  simp only [f, ← mul_div_assoc] at h
  exact h.trans (div_le_self (by positivity) (by simp))

theorem log_one_sub_taylor (m : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log (1 - u) + ∑ j ∈ Finset.range m, u ^ (j + 1) / (j + 1)| ≤
    2 * u ^ (m + 1) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |u| < 1 by rw [abs_of_nonneg hu0]; linarith) m
  rw [abs_of_nonneg hu0, add_comm _ (Real.log _)] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - u)]
  nlinarith [mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ u^(m+1))]

end LogCert

namespace LogCert

/-! Bounds for the argument reduction and the integer polynomial. -/

private lemma scaleAB_spec (fuel a b : ℕ) (k : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hlo : a ≤ 2^fuel * (2*b)) (hhi : b ≤ 2^fuel * a) :
    ∃ (A B : ℕ) (K : ℤ), scaleAB fuel a b k = (A, B, K) ∧
      0 < B ∧ B ≤ A ∧ A ≤ 2*B ∧ k - fuel ≤ K ∧ K ≤ k + fuel ∧
      Real.log ((a : ℝ) / b) + (k : ℝ)*Real.log 2 =
        Real.log ((A : ℝ) / B) + (K : ℝ)*Real.log 2 := by
  induction fuel generalizing a b k with
  | zero =>
    simp only [pow_zero, one_mul] at hlo hhi
    exact ⟨a, b, k, rfl, hb, hhi, by omega, by omega, by omega, rfl⟩
  | succ fuel ih =>
    rw [scaleAB]
    have hi : 1 ≤ (2:ℕ)^fuel := Nat.one_le_pow _ _ (by decide)
    split_ifs with h h'
    · have h₁ : 2*a ≤ 2^fuel*(2*b) :=
        (show 2*a ≤ 2*b by omega).trans (Nat.le_mul_of_pos_left _ hi)
      have h₂ : b ≤ 2^fuel*(2*a) := by simpa [pow_succ, mul_assoc] using hhi
      obtain ⟨A,B,K,hs,hB,hBA,hAB,hkl,hku,he⟩ :=
        ih (2*a) b (k-1) (by omega) hb h₁ h₂
      refine ⟨A,B,K,hs,hB,hBA,hAB,by omega,by omega,?_⟩
      rw [← he, Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub, Int.cast_one,
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    · have h₁ : a ≤ 2^fuel*(2*(2*b)) := by simpa [pow_succ, mul_assoc] using hlo
      have h₂ : 2*b ≤ 2^fuel*a := h'.trans (Nat.le_mul_of_pos_left _ hi)
      obtain ⟨A,B,K,hs,hB,hBA,hAB,hkl,hku,he⟩ :=
        ih a (2*b) (k+1) ha (by omega) h₁ h₂
      refine ⟨A,B,K,hs,hB,hBA,hAB,by omega,by omega,?_⟩
      rw [← he, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_one,
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    · exact ⟨a, b, k, rfl, hb, by omega, by omega, by omega, by omega, rfl⟩

private lemma logConst_bound (left right den m : ℕ) (hm1 : 32 ≤ m) (hm2 : m ≤ 1024)
    (hl : 0 < left) (hd : 0 < den)
    (hden_lo : left + right ≤ 2 ^ 100 * (2 * den))
    (hden_hi : 2 * den ≤ 2 ^ 100 * (left + right)) :
    |(logConst left right den m : ℝ) - (2 : ℝ)^(m+24) *
      Real.log (((left : ℝ)+right)/(2*den))| ≤ 206848 := by
  obtain ⟨A,B,K,hs,hB,hBA,hAB,hkl,hku,he⟩ :=
    scaleAB_spec 100 (left+right) (2*den) 0 (by omega) (by omega)
      (hden_lo.trans (Nat.mul_le_mul_left _ (by omega))) hden_hi
  simp only [Int.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he
  have hk : |(K : ℝ)| ≤ 100 := by
    have h : |K| ≤ 100 := abs_le.mpr ⟨by omega, by omega⟩
    exact_mod_cast h
  have h₁ := atanh_bound m (A-B) (A+B) hm1 hm2 (by omega) (by omega)
  have h₂ := atanh_bound m 1 3 hm1 hm2 (by decide) (by decide)
  have hq : (((A+B : ℕ) : ℝ) + ↑(A-B : ℕ)) / (((A+B : ℕ) : ℝ) - ↑(A-B : ℕ)) =
      (A : ℝ) / B := by
    rw [Nat.cast_add, Nat.cast_sub hBA,
      show (A : ℝ)+B+(A-B) = 2*A by ring,
      show (A : ℝ)+B-(A-B) = 2*B by ring]
    field_simp
  rw [hq] at h₁
  rw [show (((3 : ℕ) : ℝ) + ↑(1:ℕ)) / (((3 : ℕ) : ℝ) - ↑(1:ℕ)) = 2 by norm_num] at h₂
  unfold logConst
  rw [hs]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, he]
  generalize (log2atanhSum (Nat.shiftLeft 1 (m+24)) (A-B) (A+B) m : ℝ) = v at *
  generalize (log2atanhSum (Nat.shiftLeft 1 (m+24)) 1 3 m : ℝ) = w at *
  rw [show v + (K : ℝ)*w - 2^(m+24) * (Real.log ((A : ℝ)/B) + K*Real.log 2) =
    (v - 2^(m+24) * Real.log ((A : ℝ)/B)) + K*(w - 2^(m+24) * Real.log 2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add h₁ (mul_le_mul hk h₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

private lemma ediv_abs_error (a d : ℤ) (hd : 0 < d) :
    |((a / d : ℤ) : ℝ) - (a : ℝ) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (d : ℝ) * ↑(a / d) + ↑(a % d) = a := by
    rw [add_comm]
    exact_mod_cast Int.emod_add_mul_ediv a d
  have hn : (0 : ℝ) ≤ ↑(a % d) := by exact_mod_cast Int.emod_nonneg a hd.ne'
  have hu : ((a % d : ℤ) : ℝ) < d := by exact_mod_cast Int.emod_lt_of_pos a hd
  rw [show ((a / d : ℤ) : ℝ) - (a : ℝ) / d = (↑(a / d) * d - (a : ℝ)) / d by
        field_simp, abs_div, abs_of_pos hd', div_le_iff₀ hd', abs_le]
  constructor <;> linarith

private lemma logSeriesCoeff_bound (S s r i : ℕ) (hr : 0 < r) (hi : i+1 ≤ 2048) :
    |(logSeriesCoeff S s r (i+1) : ℝ) -
      S * ((-1 : ℝ)^i * ((s : ℝ)/r)^(i+1) / (i+1 : ℝ))| ≤ 1 := by
  unfold logSeriesCoeff
  rw [fastPow_eq s _ hi, fastPow_eq r _ hi]
  let a := (if (i+1)%2 == 1 then (S : ℤ) else -(S : ℤ)) * ↑(s^(i+1))
  let d : ℤ := ↑((i+1)*r^(i+1) : ℕ)
  have he : (a : ℝ) / d = S * ((-1 : ℝ)^i * ((s : ℝ)/r)^(i+1) / (i+1 : ℝ)) := by
    have hs : (↑(if (i+1)%2 == 1 then (S : ℤ) else -(S : ℤ) : ℤ) : ℝ) = S * (-1 : ℝ)^i := by
      split_ifs with h
      · have hi' : Even i := Nat.even_iff.mpr (by simp only [beq_iff_eq] at h; omega)
        rw [hi'.neg_one_pow]
        simp
      · have hi' : Odd i := Nat.odd_iff.mpr (by simp only [beq_iff_eq] at h; omega)
        rw [hi'.neg_one_pow]
        simp
    unfold a d
    rw [Int.cast_mul, hs]
    push_cast
    rw [div_pow, div_mul_eq_div_div]
    ring
  rw [← he]
  exact ediv_abs_error a d (by unfold d; positivity)

private lemma logpoly_series (S s r m : ℕ) (hr : 0 < r) (hm : m ≤ 1024)
    (z : ℝ) (hz : |z| ≤ 1) :
    |(∑ i ∈ Finset.range m, (logSeriesCoeff S s r (i+1) : ℝ) * z^(i+1)) -
      S * LyapLogs.series m ((s : ℝ) / r * z)| ≤ m := by
  rw [LyapLogs.series, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine le_trans (b := ∑ _i ∈ Finset.range m, (1 : ℝ)) (Finset.sum_le_sum ?_) (by simp)
  intro i hi
  rw [Finset.mem_range] at hi
  have h := logSeriesCoeff_bound S s r i hr (by omega)
  rw [mul_pow, ← mul_assoc, mul_div_right_comm, ← mul_assoc, ← sub_mul, abs_mul, abs_pow]
  simpa using mul_le_mul h (pow_le_one₀ (abs_nonneg z) hz (n := i+1)) (by positivity)
    (by norm_num)

private lemma logpoly_remainder (m : ℕ) (hm : 32 ≤ m) (x : ℝ) (hx : |x| ≤ 1/3) :
    |(2 : ℝ)^(m+24) * LyapLogs.series m x -
      2^(m+24) * Real.log (1+x)| ≤ 2^23 := by
  have ht := LyapLogs.taylor_log m x (by linarith)
  have he : (2 * |x|)^(m+1) ≤ 1/2 := calc
    _ ≤ (2/3 : ℝ)^(m+1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (2/3 : ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by norm_num
  rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^(m+24))]
  calc
    _ ≤ (2 : ℝ)^(m+24) * (2 * |x|^(m+1)) := by gcongr
    _ = (2 : ℝ)^24 * (2 * |x|)^(m+1) := by
      rw [mul_pow, pow_add, pow_succ (2 : ℝ) m]
      ring
    _ ≤ (2 : ℝ)^24 * (1/2) := by gcongr
    _ = _ := by norm_num

private lemma logpoly_factor (m : ℕ) (c : ℤ) (p : ℕ → ℤ) (y : ℝ) (hy : 0 ≤ y) :
    (∑ j ∈ Finset.range (m+1),
        ((c :: (List.range m).map p).getD j 0 : ℝ) * (y-1)^j * (1+y)^(m-j)) =
      ((c : ℝ) + ∑ i ∈ Finset.range m, (p i : ℝ) * ((y-1)/(1+y))^(i+1)) * (1+y)^m := by
  have hc : (c :: (List.range m).map p).getD 0 0 = c := by simp
  rw [Finset.sum_range_succ', hc, pow_zero, mul_one, Nat.sub_zero, add_mul, Finset.sum_mul,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hil : i+1 < (c :: (List.range m).map p).length := by simpa
  rw [List.getD_eq_getElem _ _ hil, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
    div_pow, show (1+y)^m = (1+y)^(i+1) * (1+y)^(m-(i+1)) by
      rw [← pow_add, Nat.add_sub_of_le hi] ]
  field_simp

private lemma logpoly_abs_ratio (left right : ℕ)
    (hl : 0 < left) (hlr : left ≤ right) (hr2 : right ≤ 2*left) (z : ℝ) (hz : |z| ≤ 1) :
    |((↑(right-left : ℕ) : ℝ) / ↑(right+left : ℕ)) * z| ≤ 1/3 := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (↑(right-left : ℕ) : ℝ) / ↑(right+left : ℕ))]
  refine (mul_le_of_le_one_right (by positivity) hz).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast (show (right-left)*3 ≤ right+left by omega)

private lemma logpoly_arg (left right den : ℕ) (hl : 0 < left) (hlr : left ≤ right)
    (hd : 0 < den) (y : ℝ) (hy : 0 ≤ y) :
    Real.log (((left : ℝ)+right*y)/(den*(1+y))) =
      Real.log (((left : ℝ)+right)/(2*den)) +
        Real.log (1 + (↑(right-left : ℕ) : ℝ) / ↑(right+left : ℕ) * ((y-1)/(1+y))) := by
  have ha : (0 : ℝ) < ((left : ℝ)+right)/(2*den) := by positivity
  have hp : (0 : ℝ) < ((left : ℝ)+right*y)/(den*(1+y)) := by positivity
  have he : ((left : ℝ)+right*y)/(den*(1+y)) =
      (((left : ℝ)+right)/(2*den)) *
        (1 + (↑(right-left : ℕ) : ℝ) / ↑(right+left : ℕ) * ((y-1)/(1+y))) := by
    rw [Nat.cast_sub hlr, Nat.cast_add, add_comm (right : ℝ) (left : ℝ)]
    field_simp
    ring
  rw [he] at hp ⊢
  exact Real.log_mul ha.ne' (right_ne_zero_of_mul hp.ne')

theorem logpoly_bound (left right den m : ℕ) (hm1 : 32 ≤ m) (hm2 : m ≤ 1024)
    (hl : 0 < left) (hlr : left ≤ right) (hr2 : right ≤ 2 * left) (hd : 0 < den)
    (hden_lo : left + right ≤ 2 ^ 100 * (2 * den))
    (hden_hi : 2 * den ≤ 2 ^ 100 * (left + right))
    (y : ℝ) (hy : 0 ≤ y) :
    |(∑ j ∈ Finset.range (m + 1),
        ((logpolyCoeffs left right den m).getD j 0 : ℝ) * (y - 1) ^ j * (1 + y) ^ (m - j)) -
      (2 : ℝ) ^ (m + 24) * (1 + y) ^ m *
        Real.log (((left : ℝ) + right * y) / (den * (1 + y)))| ≤
    (2 : ℝ) ^ 24 * (1 + y) ^ m := by
  let z := (y-1)/(1+y)
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_div, abs_of_pos (by positivity : 0 < 1+y), div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith
  have ha := logConst_bound left right den m hm1 hm2 hl hd hden_lo hden_hi
  have hb := logpoly_series (Nat.shiftLeft 1 (m+24)) (right-left) (right+left) m
    (by omega) hm2 z hz
  rw [cast_shift] at hb
  have hc := logpoly_remainder m hm1 _ (logpoly_abs_ratio left right hl hlr hr2 z hz)
  have he := (abs_sub_le _ _ _).trans (add_le_add hb hc)
  have h := (abs_add_le ..).trans (add_le_add ha he)
  rw [← add_sub_add_comm, ← mul_add] at h
  have hm : (m : ℝ) ≤ 1024 := by exact_mod_cast hm2
  have hv := h.trans (show (206848 : ℝ) + (m + 2^23) ≤ 2^24 by linarith)
  unfold logpolyCoeffs
  rw [logpoly_factor m _ _ y hy, logpoly_arg left right den hl hlr hd y hy,
    mul_right_comm ((2:ℝ)^(m+24)) ((1+y)^m), ← sub_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1+y)^m)]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

end LogCert


namespace KroneckerBand

open LInt LogCert Polynomial
open scoped BigOperators

/-! ### Part 1: Fast power & Kronecker bit-mask primitives -/

lemma fastPowAux_eq : ∀ fuel a n acc : ℕ, n < 2 ^ fuel →
    fastPowAux fuel a n acc = acc * a ^ n
  | 0, a, n, acc, hn => by
    have h0 : n = 0 := by omega
    subst h0; simp [fastPowAux]
  | fuel + 1, a, n, acc, hn => by
    rw [fastPowAux]
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [fastPowAux_eq fuel (a * a) (n / 2) _ hdiv]
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hdecomp : n = 2 * (n / 2) + 1 := by omega
        conv_rhs => rw [hdecomp]
        rw [pow_add, pow_one, pow_mul, sq]
        ring
      · have hev : n % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        have hdecomp : n = 2 * (n / 2) := by omega
        conv_rhs => rw [hdecomp]
        rw [pow_mul, sq]

lemma fastPow_eq {a n : ℕ} (hn : n < 65536) : fastPow a n = a ^ n := by
  unfold fastPow
  rw [fastPowAux_eq 16 a n 1 (by omega), one_mul]

/-- Exact `2 ^ k` via GMP `Nat.shiftLeft`. -/
def pow2 (k : ℕ) : ℕ := Nat.shiftLeft 1 k

lemma pow2_eq (k : ℕ) : pow2 k = 2 ^ k := by
  simp [pow2, Nat.shiftLeft_eq]

/-- Check all `len` base-`2^bits` signed digits of `vp - vn` are `< 0` via ONE bitwise AND. -/
def allNegLand (bits len vp vn : ℕ) : Bool :=
  let B := pow2 bits
  let half := pow2 (bits - 1)
  let rep := (pow2 (bits * len) - 1) / (B - 1)
  let mask := half * rep
  let shifted := vp + mask - vn
  (vn <= vp + mask) && ((shifted &&& mask) == 0)

/-- Check bottom `skip` base-`2^bits` digits of `vp - vn` are `0` and next `len` digits are `< 0`. -/
def vanishAndAllNegLand (bits skip len vp vn : ℕ) : Bool :=
  let shift := skip * bits
  let modMask := pow2 shift - 1
  ((vp &&& modMask) == (vn &&& modMask)) &&
    allNegLand bits len (vp >>> shift) (vn >>> shift)

/-! ### Part 2: Base-`B` uniqueness & soundness of `allNegLand` / `vanishAndAllNegLand` -/

private lemma natDegree_lt_of_coeff_eq_zero {P : Polynomial ℤ} {n : ℕ} (hn : 0 < n)
    (hdeg : ∀ j, n ≤ j → P.coeff j = 0) : P.natDegree < n := by
  by_contra hge
  have hle : n ≤ P.natDegree := Nat.le_of_not_lt hge
  have hP0 : P ≠ 0 := by intro h0; subst h0; simp at hle; omega
  exact Polynomial.leadingCoeff_ne_zero.mpr hP0 (hdeg P.natDegree hle)

private lemma geom_sum_mul_sub (B : ℕ) (hB : 1 < B) (n : ℕ) :
    (∑ j ∈ Finset.range n, B ^ j) * (B - 1) = B ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
    have h2 : B ^ k * (B - 1) = B ^ (k + 1) - B ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]
    rw [h2]
    have h3 : B ^ k ≤ B ^ (k + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma rep_eq_sum (bits len : ℕ) (hb : 1 ≤ bits) :
    (pow2 (bits * len) - 1) / (pow2 bits - 1) = ∑ j ∈ Finset.range len, (2 ^ bits) ^ j := by
  rw [pow2_eq, pow2_eq, pow_mul]
  have hB : 1 < 2 ^ bits := Nat.one_lt_pow (by omega) (by norm_num)
  have hpos : 0 < 2 ^ bits - 1 := by omega
  rw [← geom_sum_mul_sub (2 ^ bits) hB len, Nat.mul_div_cancel _ hpos]

private lemma sum_digits_div_mod (B : ℕ) (hB : 0 < B) :
    ∀ (len : ℕ) (d : ℕ → ℕ), (∀ j < len, d j < B) →
      ∀ k < len, (∑ j ∈ Finset.range len, d j * B ^ j) / B ^ k % B = d k := by
  intro len
  induction len with
  | zero => intro _ _ k hk; omega
  | succ n ih =>
    intro d hd k hk
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hpull : ∑ x ∈ Finset.range n, d (x + 1) * B ^ (x + 1) =
        (∑ x ∈ Finset.range n, d (x + 1) * B ^ x) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ]; ring
    rw [hpull]
    cases k with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd 0 (by omega))]
    | succ m =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (hd 0 (by omega)), zero_add]
      exact ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega)) m (by omega)

private lemma testBit_sum_digits (bits len : ℕ) (hb : 2 ≤ bits) (d : ℕ → ℕ)
    (hd : ∀ j < len, d j < 2 ^ bits) (k : ℕ) (hk : k < len) :
    (∑ j ∈ Finset.range len, d j * (2 ^ bits) ^ j).testBit (k * bits + (bits - 1)) =
      (d k).testBit (bits - 1) := by
  have hBpos : 0 < 2 ^ bits := Nat.pow_pos (by norm_num)
  have hdm := sum_digits_div_mod (2 ^ bits) hBpos len d hd k hk
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (k * bits + (bits - 1)) = (2 ^ bits) ^ k * 2 ^ (bits - 1) := by
    rw [pow_add, mul_comm k bits, pow_mul]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hmod_div : ∀ x : ℕ, x / 2 ^ (bits - 1) % 2 = (x % 2 ^ bits) / 2 ^ (bits - 1) % 2 := by
    intro x
    have hsplit : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
      have : bits = (bits - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hx : x = x % 2 ^ bits + 2 ^ (bits - 1) * (2 * (x / 2 ^ bits)) := by
      rw [← mul_assoc, ← hsplit, Nat.mod_add_div]
    conv_lhs => rw [hx]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num) : 0 < 2 ^ (bits - 1))]
    rw [Nat.add_mul_mod_self_left]
  rw [hmod_div, hdm]

/-- Soundness of `allNegLand`: if `(vp : ℤ) - vn = P.eval (2^bits)`, `deg P < len`,
and every `|P.coeff j| < 2^(bits - 1)`, then `allNegLand bits len vp vn = true` implies
every coefficient `P.coeff j < 0` for `j < len`. -/
theorem allNeg_of_land {bits len vp vn : ℕ} (hb : 2 ≤ bits) {P : Polynomial ℤ}
    (hdeg : ∀ j, len ≤ j → P.coeff j = 0)
    (hbound : ∀ j < len, (P.coeff j).natAbs < 2 ^ (bits - 1))
    (heval : (vp : ℤ) - (vn : ℤ) = P.eval ((2 ^ bits : ℕ) : ℤ))
    (hok : allNegLand bits len vp vn = true) :
    ∀ j < len, P.coeff j < 0 := by
  intro j hj
  have hlen : 0 < len := by omega
  unfold allNegLand at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  set B : ℕ := 2 ^ bits
  set half : ℕ := 2 ^ (bits - 1)
  have hhalf_pos : 0 < half := Nat.pow_pos (by norm_num)
  have hB_eq : B = 2 * half := by
    have : bits = (bits - 1) + 1 := by omega
    show 2 ^ bits = 2 * 2 ^ (bits - 1)
    conv_lhs => rw [this, pow_succ']
  have hrep : (pow2 (bits * len) - 1) / (pow2 bits - 1) = ∑ i ∈ Finset.range len, B ^ i :=
    rep_eq_sum bits len (by omega)
  set mask : ℕ := half * ∑ i ∈ Finset.range len, B ^ i
  have hmask_eq : pow2 (bits - 1) * ((pow2 (bits * len) - 1) / (pow2 bits - 1)) = mask := by
    rw [pow2_eq, hrep]
  rw [hmask_eq] at hok
  let d : ℕ → ℕ := fun i => (P.coeff i + (half : ℤ)).toNat
  have hd_pos : ∀ i < len, 0 < P.coeff i + (half : ℤ) := by
    intro i hi; have := hbound i hi; omega
  have hd_cast : ∀ i < len, (d i : ℤ) = P.coeff i + (half : ℤ) := by
    intro i hi; exact Int.toNat_of_nonneg (le_of_lt (hd_pos i hi))
  have hd_lt : ∀ i < len, d i < B := by
    intro i hi; have := hbound i hi; have := hd_cast i hi; omega
  set S : ℕ := ∑ i ∈ Finset.range len, d i * B ^ i
  have hPeval : P.eval (B : ℤ) = ∑ i ∈ Finset.range len, P.coeff i * (B : ℤ) ^ i :=
    Polynomial.eval_eq_sum_range' (natDegree_lt_of_coeff_eq_zero hlen hdeg) (B : ℤ)
  have hS_int : (S : ℤ) = (vp : ℤ) + (mask : ℤ) - (vn : ℤ) := by
    have h1 : (S : ℤ) = ∑ i ∈ Finset.range len, (P.coeff i + (half : ℤ)) * (B : ℤ) ^ i := by
      push_cast [S]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hd_cast i (Finset.mem_range.mp hi)]
    rw [h1]
    have h2 : ∑ i ∈ Finset.range len, (P.coeff i + (half : ℤ)) * (B : ℤ) ^ i =
        (∑ i ∈ Finset.range len, P.coeff i * (B : ℤ) ^ i) +
          (half : ℤ) * ∑ i ∈ Finset.range len, (B : ℤ) ^ i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2, ← hPeval, ← heval]
    push_cast [mask]
    ring
  have hS_eq : vp + mask - vn = S := by
    have hle : vn ≤ vp + mask := hok.1
    omega
  rw [hS_eq] at hok
  have hmask_sum : mask = ∑ i ∈ Finset.range len, half * B ^ i := by
    simp only [mask, Finset.mul_sum]
  have hland_bit : (S &&& mask).testBit (j * bits + (bits - 1)) = false := by
    rw [hok.2, Nat.zero_testBit]
  rw [Nat.testBit_and] at hland_bit
  have hS_bit : S.testBit (j * bits + (bits - 1)) = (d j).testBit (bits - 1) :=
    testBit_sum_digits bits len hb d hd_lt j hj
  have hmask_bit : mask.testBit (j * bits + (bits - 1)) = true := by
    rw [hmask_sum]
    have hhalf_lt : ∀ i < len, half < B := fun _ _ => by linarith
    rw [testBit_sum_digits bits len hb (fun _ => half) hhalf_lt j hj]
    exact Nat.testBit_two_pow_self
  rw [hS_bit, hmask_bit, Bool.and_true] at hland_bit
  have hdj_lt_half : d j < half := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hland_bit
    have hq_lt : d j / half < 2 := by
      have : d j < half * 2 := by linarith [hd_lt j hj]
      exact Nat.div_lt_of_lt_mul this
    have hq_mod : d j / half % 2 ≠ 1 := hland_bit
    rw [Nat.mod_eq_of_lt hq_lt] at hq_mod
    have hdiv_zero : d j / half = 0 :=
      Nat.lt_one_iff.mp (lt_of_le_of_ne (Nat.le_of_lt_succ hq_lt) hq_mod)
    exact (Nat.div_eq_zero_iff.mp hdiv_zero).resolve_left hhalf_pos.ne'
  have hc := hd_cast j hj
  omega

/-- If `∀ j, |P.coeff j| < B/2` and `(B : ℤ) ^ skip ∣ P.eval B`, then `P.coeff j = 0` for all `j < skip`. -/
private lemma coeff_eq_zero_of_dvd_eval {B skip : ℕ} (hB : 2 ≤ B) {P : Polynomial ℤ}
    (hbound : ∀ j, (P.coeff j).natAbs < B / 2)
    (hdvd : ((B : ℤ) ^ skip) ∣ P.eval (B : ℤ)) :
    ∀ j < skip, P.coeff j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h k ih =>
    have hBk : ((B : ℤ) ^ (k + 1)) ∣ P.eval (B : ℤ) :=
      dvd_trans (pow_dvd_pow (B : ℤ) (by omega : k + 1 ≤ skip)) hdvd
    have hsum : P.eval (B : ℤ) =
        P.coeff k * (B : ℤ) ^ k +
        ∑ i ∈ Finset.range (P.natDegree + 1),
          if i ≤ k then 0 else P.coeff i * (B : ℤ) ^ i := by
      rw [Polynomial.eval_eq_sum_range]
      by_cases hk : k < P.natDegree + 1
      · have hsplit : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (B : ℤ) ^ i =
            (∑ i ∈ Finset.range (P.natDegree + 1), if i ≤ k then P.coeff i * (B : ℤ) ^ i else 0) +
            (∑ i ∈ Finset.range (P.natDegree + 1), if i ≤ k then 0 else P.coeff i * (B : ℤ) ^ i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [hsplit]
        congr 1
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hne
          split_ifs with hle
          · have hlt : i < k := by omega
            simp [ih i hlt (by omega)]
          · rfl
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · have hc0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hc0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i < k := by rw [Finset.mem_range] at hi; omega
        have hle : i ≤ k := le_of_lt hilt
        simp [hle, ih i hilt (by omega)]
    have hdvd_tail : ((B : ℤ) ^ (k + 1)) ∣
        ∑ i ∈ Finset.range (P.natDegree + 1), if i ≤ k then 0 else P.coeff i * (B : ℤ) ^ i := by
      refine Finset.dvd_sum fun i _ => ?_
      split_ifs with hle
      · exact dvd_zero _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow (B : ℤ) (by omega)) _
    have hdvd_ck : ((B : ℤ) ^ (k + 1)) ∣ P.coeff k * (B : ℤ) ^ k := by
      have h1 : P.coeff k * (B : ℤ) ^ k = P.eval (B : ℤ) -
          ∑ i ∈ Finset.range (P.natDegree + 1), if i ≤ k then 0 else P.coeff i * (B : ℤ) ^ i := by
        linarith
      rw [h1]
      exact dvd_sub hBk hdvd_tail
    have hB_dvd : (B : ℤ) ∣ P.coeff k := by
      rw [pow_succ'] at hdvd_ck
      have hpos : ((B : ℤ) ^ k) ≠ 0 := pow_ne_zero k (by omega)
      rcases hdvd_ck with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have : P.coeff k * (B : ℤ) ^ k = ((B : ℤ) * q) * (B : ℤ) ^ k := by linarith
      exact mul_right_cancel₀ hpos this
    have habs := hbound k
    rcases hB_dvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : (B : ℤ) ≤ |P.coeff k| := by
        rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ B)]
        have : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        nlinarith
      have h2 : |P.coeff k| = ((P.coeff k).natAbs : ℤ) := (Int.natCast_natAbs _).symm
      omega
    rw [hq, hq0, mul_zero]

/-- Soundness of `vanishAndAllNegLand`: checks bottom `skip` coeffs vanish and next `len` are `< 0`. -/
theorem vanish_and_allNeg_of_land {bits skip len vp vn : ℕ} (hb : 2 ≤ bits) (hlen : 0 < len)
    {P : Polynomial ℤ}
    (hdeg : ∀ j, skip + len ≤ j → P.coeff j = 0)
    (hbound : ∀ j, (P.coeff j).natAbs < 2 ^ (bits - 1))
    (heval : (vp : ℤ) - (vn : ℤ) = P.eval ((2 ^ bits : ℕ) : ℤ))
    (hok : vanishAndAllNegLand bits skip len vp vn = true) :
    (∀ j < skip, P.coeff j = 0) ∧ (∀ j < len, P.coeff (j + skip) < 0) := by
  unfold vanishAndAllNegLand at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  set shift := skip * bits
  have hmod_eq : vp % 2 ^ shift = vn % 2 ^ shift := by
    have h1 := hok.1
    rw [pow2_eq] at h1
    rwa [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h1
  have hBpow : (2 ^ bits : ℕ) ^ skip = 2 ^ shift := by
    rw [← pow_mul, mul_comm]
  have hdvd : ((2 ^ bits : ℕ) : ℤ) ^ skip ∣ P.eval ((2 ^ bits : ℕ) : ℤ) := by
    rw [← heval]
    have hvp : (2 ^ shift : ℕ) * (vp / 2 ^ shift) + vp % 2 ^ shift = vp :=
      Nat.div_add_mod vp (2 ^ shift)
    have hvn : (2 ^ shift : ℕ) * (vn / 2 ^ shift) + vn % 2 ^ shift = vn :=
      Nat.div_add_mod vn (2 ^ shift)
    have h1 : ((2 ^ shift : ℕ) : ℤ) * (vp / 2 ^ shift : ℕ) + (vp % 2 ^ shift : ℕ) = vp := by
      exact_mod_cast hvp
    have h2 : ((2 ^ shift : ℕ) : ℤ) * (vn / 2 ^ shift : ℕ) + (vn % 2 ^ shift : ℕ) = vn := by
      exact_mod_cast hvn
    have h3 : ((vp % 2 ^ shift : ℕ) : ℤ) = (vn % 2 ^ shift : ℕ) := by exact_mod_cast hmod_eq
    have hdv : ((2 ^ shift : ℕ) : ℤ) ∣ (vp : ℤ) - (vn : ℤ) :=
      ⟨(vp / 2 ^ shift : ℕ) - (vn / 2 ^ shift : ℕ), by linarith⟩
    simpa [← hBpow] using hdv
  have hB2 : 2 ≤ 2 ^ bits := by
    have : 2 ^ 1 ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hBdiv2 : (2 ^ bits) / 2 = 2 ^ (bits - 1) := by
    have : bits = (bits - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    exact Nat.mul_div_cancel _ (by norm_num)
  have hvanish : ∀ j < skip, P.coeff j = 0 :=
    coeff_eq_zero_of_dvd_eval hB2 (fun j => by rw [hBdiv2]; exact hbound j) hdvd
  refine ⟨hvanish, ?_⟩
  let Q : Polynomial ℤ := ∑ j ∈ Finset.range len, Polynomial.C (P.coeff (j + skip)) * X ^ j
  have hQ_coeff : ∀ j, Q.coeff j = if j < len then P.coeff (j + skip) else 0 := by
    intro j
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hj : j < len
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : j ≠ i := by rw [Finset.mem_range] at hi; omega
      simp [hne]
  have hPQ : P.eval ((2 ^ bits : ℕ) : ℤ) = ((2 ^ bits : ℕ) : ℤ) ^ skip * Q.eval ((2 ^ bits : ℕ) : ℤ) := by
    have hPe : P.eval ((2 ^ bits : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (skip + len), P.coeff j * ((2 ^ bits : ℕ) : ℤ) ^ j :=
      Polynomial.eval_eq_sum_range' (natDegree_lt_of_coeff_eq_zero (by omega) hdeg) ((2 ^ bits : ℕ) : ℤ)
    rw [hPe, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range skip, P.coeff x * ((2 ^ bits : ℕ) : ℤ) ^ x = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hvanish x (Finset.mem_range.mp hx)]
    rw [hzero, zero_add]
    have hQe : Q.eval ((2 ^ bits : ℕ) : ℤ) =
        ∑ j ∈ Finset.range len, P.coeff (j + skip) * ((2 ^ bits : ℕ) : ℤ) ^ j := by
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [hQe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm skip j, pow_add]; ring
  have hevalQ : ((vp >>> shift : ℕ) : ℤ) - ((vn >>> shift : ℕ) : ℤ) =
      Q.eval ((2 ^ bits : ℕ) : ℤ) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpos : ((2 ^ shift : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    have hvp : (2 ^ shift : ℕ) * (vp / 2 ^ shift) + vp % 2 ^ shift = vp :=
      Nat.div_add_mod vp (2 ^ shift)
    have hvn : (2 ^ shift : ℕ) * (vn / 2 ^ shift) + vn % 2 ^ shift = vn :=
      Nat.div_add_mod vn (2 ^ shift)
    have hdiff : ((2 ^ shift : ℕ) : ℤ) * (((vp / 2 ^ shift : ℕ) : ℤ) - ((vn / 2 ^ shift : ℕ) : ℤ)) =
        (vp : ℤ) - (vn : ℤ) := by
      have h1 : ((2 ^ shift : ℕ) : ℤ) * (vp / 2 ^ shift : ℕ) + (vp % 2 ^ shift : ℕ) = vp := by
        exact_mod_cast hvp
      have h2 : ((2 ^ shift : ℕ) : ℤ) * (vn / 2 ^ shift : ℕ) + (vn % 2 ^ shift : ℕ) = vn := by
        exact_mod_cast hvn
      have h3 : ((vp % 2 ^ shift : ℕ) : ℤ) = (vn % 2 ^ shift : ℕ) := by exact_mod_cast hmod_eq
      linarith
    rw [hdiff, heval, hPQ]
    have hcast : ((2 ^ shift : ℕ) : ℤ) = ((2 ^ bits : ℕ) : ℤ) ^ skip := by
      exact_mod_cast hBpow.symm
    rw [hcast]
  have hQneg := allNeg_of_land hb
    (P := Q)
    (fun j hj => by rw [hQ_coeff]; simp [Nat.not_lt.mpr hj])
    (fun j hj => by rw [hQ_coeff, if_pos hj]; exact hbound (j + skip))
    hevalQ hok.2
  intro j hj
  have := hQneg j hj
  rwa [hQ_coeff, if_pos hj] at this


/-! ### Part 3: L1 norm on `Polynomial ℤ` and Homogeneous Evaluator Duality -/


private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma int_natAbs_cast_real (c : ℤ) : (c.natAbs : ℝ) = |(c : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

noncomputable def l1 (P : Polynomial ℤ) : ℕ :=
  ∑ i ∈ P.support, (P.coeff i).natAbs

lemma coeff_natAbs_le_l1 (P : Polynomial ℤ) (i : ℕ) : (P.coeff i).natAbs ≤ l1 P := by
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun k => (P.coeff k).natAbs) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.notMem_support_iff.mp hi]; simp

lemma l1_zero : l1 0 = 0 := by simp [l1]

lemma l1_C (c : ℤ) : l1 (Polynomial.C c) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc; simp [l1]
  · unfold l1
    have hs : (Polynomial.C c).support = {0} := by
      ext i
      rw [Polynomial.mem_support_iff, Polynomial.coeff_C, Finset.mem_singleton]
      by_cases hi : i = 0
      · subst hi; simp [hc]
      · simp [hi]
    rw [hs, Finset.sum_singleton, Polynomial.coeff_C_zero]

lemma l1_X : l1 (Polynomial.X : Polynomial ℤ) = 1 := by
  simp [l1]

lemma l1_add (P Q : Polynomial ℤ) : l1 (P + Q) ≤ l1 P + l1 Q := by
  unfold l1
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := Polynomial.support_add
  calc ∑ i ∈ (P + Q).support, ((P + Q).coeff i).natAbs
      ≤ ∑ i ∈ P.support ∪ Q.support, ((P + Q).coeff i).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ i ∈ P.support ∪ Q.support, ((P.coeff i).natAbs + (Q.coeff i).natAbs) :=
        Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _
    _ = (∑ i ∈ P.support ∪ Q.support, (P.coeff i).natAbs) +
        (∑ i ∈ P.support ∪ Q.support, (Q.coeff i).natAbs) := Finset.sum_add_distrib
    _ = (∑ i ∈ P.support, (P.coeff i).natAbs) + (∑ i ∈ Q.support, (Q.coeff i).natAbs) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun i _ hi => by
            simp [Polynomial.notMem_support_iff.mp hi]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun i _ hi => by
            simp [Polynomial.notMem_support_iff.mp hi]).symm

lemma l1_neg (P : Polynomial ℤ) : l1 (-P) = l1 P := by
  simp [l1, Polynomial.support_neg]

lemma l1_sub (P Q : Polynomial ℤ) : l1 (P - Q) ≤ l1 P + l1 Q := by
  rw [sub_eq_add_neg, ← l1_neg Q]; exact l1_add P (-Q)

lemma l1_mul (P Q : Polynomial ℤ) : l1 (P * Q) ≤ l1 P * l1 Q := by
  unfold l1
  have h1 : ∑ n ∈ (P * Q).support, ((P * Q).coeff n).natAbs ≤
      ∑ n ∈ (P * Q).support, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (P.coeff ij.1).natAbs * (Q.coeff ij.2).natAbs := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Polynomial.coeff_mul]
    calc (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, P.coeff ij.1 * Q.coeff ij.2).natAbs
        ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (P.coeff ij.1 * Q.coeff ij.2).natAbs :=
          natAbs_finset_sum_le _ _
      _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (P.coeff ij.1).natAbs * (Q.coeff ij.2).natAbs :=
          Finset.sum_congr rfl fun ij _ => Int.natAbs_mul _ _
  refine h1.trans ?_
  let S := P.support ×ˢ Q.support
  have h2 : ∑ n ∈ (P * Q).support, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (P.coeff ij.1).natAbs * (Q.coeff ij.2).natAbs =
      ∑ n ∈ (P * Q).support, ∑ ij ∈ S.filter (fun p => p.1 + p.2 = n),
        (P.coeff ij.1).natAbs * (Q.coeff ij.2).natAbs := by
    refine Finset.sum_congr rfl fun n _ => ?_
    symm
    refine Finset.sum_subset (fun ij hij => ?_) (fun ij hij hnot => ?_)
    · rw [Finset.mem_filter] at hij
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hij.2
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hp : ij.1 ∈ P.support
      · have hq : ij.2 ∉ Q.support := fun hq =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hij⟩)
        simp [Polynomial.notMem_support_iff.mp hq]
      · simp [Polynomial.notMem_support_iff.mp hp]
  rw [h2, ← Finset.sum_biUnion]
  · refine (Finset.sum_le_sum_of_subset (t := S) ?_).trans ?_
    · intro ij hij
      rw [Finset.mem_biUnion] at hij
      rcases hij with ⟨_, _, hmem⟩
      exact (Finset.mem_filter.mp hmem).1
    · unfold S
      rw [Finset.sum_product, Finset.sum_mul_sum]
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro ij hia hib
    exact hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)

lemma l1_pow (P : Polynomial ℤ) (n : ℕ) : l1 (P ^ n) ≤ (l1 P) ^ n := by
  induction n with
  | zero =>
    have h1 : (1 : Polynomial ℤ) = Polynomial.C 1 := rfl
    rw [pow_zero, pow_zero, h1, l1_C]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (l1_mul _ _).trans (Nat.mul_le_mul_right _ ih)

lemma l1_C_mul (c : ℤ) (P : Polynomial ℤ) : l1 (Polynomial.C c * P) ≤ c.natAbs * l1 P := by
  have h := l1_mul (Polynomial.C c) P
  rwa [l1_C] at h

lemma l1_C_nat_mul (n : ℕ) (P : Polynomial ℤ) : l1 (Polynomial.C (n : ℤ) * P) ≤ n * l1 P := by
  simpa using l1_C_mul (n : ℤ) P

/-- Computable homogeneous evaluator: returns `(vp, vn, xDen ^ cs.length)` with
`vp - vn = ∑_{j < cs.length} cs[j] * xNum^j * xDen^(cs.length - 1 - j)`. -/
def evalHomAux (xNum xDen : ℕ) : List ℤ → ℕ × ℕ × ℕ
  | [] => (0, 0, 1)
  | c :: cs =>
    let (vp, vn, xdPow) := evalHomAux xNum xDen cs
    let vp' := xNum * vp
    let vn' := xNum * vn
    match c with
    | Int.ofNat n => (vp' + n * xdPow, vn', xdPow * xDen)
    | Int.negSucc n => (vp', vn' + (n + 1) * xdPow, xdPow * xDen)

def evalHomD (xNum xDen D : ℕ) (cs : List ℤ) : ℕ × ℕ :=
  let (vp, vn, _) := evalHomAux xNum xDen cs
  let pad := fastPow xDen (D + 1 - cs.length)
  (vp * pad, vn * pad)

/-- Mirroring polynomial construction `∑_{j < cs.length} cs[j] * L^j * M^(cs.length - 1 - j)`. -/
noncomputable def homPolyAux (L M : Polynomial ℤ) : List ℤ → Polynomial ℤ × Polynomial ℤ
  | [] => (0, 1)
  | c :: cs =>
    let (P, Mp) := homPolyAux L M cs
    (Polynomial.C c * Mp + L * P, Mp * M)

noncomputable def homPolyD (L M : Polynomial ℤ) (D : ℕ) (cs : List ℤ) : Polynomial ℤ :=
  (homPolyAux L M cs).1 * M ^ (D + 1 - cs.length)

/-- Computable L1 bound mirroring `homPolyD`. -/
def l1HomAux (l1L l1M : ℕ) : List ℤ → ℕ × ℕ
  | [] => (0, 1)
  | c :: cs =>
    let (b, mp) := l1HomAux l1L l1M cs
    (c.natAbs * mp + l1L * b, mp * l1M)

def l1HomD (l1L l1M D : ℕ) (cs : List ℤ) : ℕ :=
  (l1HomAux l1L l1M cs).1 * fastPow l1M (D + 1 - cs.length)

lemma homPolyAux_snd (L M : Polynomial ℤ) (cs : List ℤ) :
    (homPolyAux L M cs).2 = M ^ cs.length := by
  induction cs with
  | nil => simp [homPolyAux]
  | cons c cs ih => simp [homPolyAux, ih, pow_succ]

lemma l1HomAux_snd (l1L l1M : ℕ) (cs : List ℤ) :
    (l1HomAux l1L l1M cs).2 = l1M ^ cs.length := by
  induction cs with
  | nil => simp [l1HomAux]
  | cons c cs ih => simp [l1HomAux, ih, pow_succ]

lemma evalHomAux_spec (L M : Polynomial ℤ) (B xNum xDen : ℕ)
    (hL : L.eval (B : ℤ) = (xNum : ℤ)) (hM : M.eval (B : ℤ) = (xDen : ℤ)) (cs : List ℤ) :
    let res := evalHomAux xNum xDen cs
    (res.1 : ℤ) - (res.2.1 : ℤ) = (homPolyAux L M cs).1.eval (B : ℤ) ∧
    res.2.2 = xDen ^ cs.length := by
  induction cs with
  | nil => simp [evalHomAux, homPolyAux]
  | cons c cs ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [evalHomAux, homPolyAux, eval_add, eval_mul, eval_C, hL,
      homPolyAux_snd, eval_pow, hM, List.length_cons]
    cases c with
    | ofNat n =>
      refine ⟨?_, by rw [ih2, pow_succ]⟩
      simp only [Int.ofNat_eq_natCast]
      rw [ih2]
      push_cast
      linear_combination (xNum : ℤ) * ih1
    | negSucc n =>
      refine ⟨?_, by rw [ih2, pow_succ]⟩
      simp only [Int.negSucc_eq]
      rw [ih2]
      push_cast
      linear_combination (xNum : ℤ) * ih1

lemma evalHomD_spec (L M : Polynomial ℤ) (B xNum xDen D : ℕ) (hD : D + 1 < 65536)
    (hL : L.eval (B : ℤ) = (xNum : ℤ)) (hM : M.eval (B : ℤ) = (xDen : ℤ)) (cs : List ℤ) :
    ((evalHomD xNum xDen D cs).1 : ℤ) - ((evalHomD xNum xDen D cs).2 : ℤ) =
      (homPolyD L M D cs).eval (B : ℤ) := by
  unfold evalHomD homPolyD
  have hspec := evalHomAux_spec L M B xNum xDen hL hM cs
  have hfp : fastPow xDen (D + 1 - cs.length) = xDen ^ (D + 1 - cs.length) :=
    fastPow_eq (by omega)
  rw [hfp, eval_mul, eval_pow, hM]
  push_cast
  linear_combination ((xDen : ℤ) ^ (D + 1 - cs.length)) * hspec.1

lemma l1_homPolyAux_le (L M : Polynomial ℤ) {l1L l1M : ℕ}
    (hL : l1 L ≤ l1L) (hM : l1 M ≤ l1M) (cs : List ℤ) :
    l1 (homPolyAux L M cs).1 ≤ (l1HomAux l1L l1M cs).1 := by
  induction cs with
  | nil => simp [homPolyAux, l1HomAux, l1_zero]
  | cons c cs ih =>
    simp only [homPolyAux, l1HomAux, homPolyAux_snd, l1HomAux_snd]
    refine (l1_add _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (l1_C_mul c (M ^ cs.length)).trans ?_
      exact Nat.mul_le_mul_left _ ((l1_pow M cs.length).trans (Nat.pow_le_pow_left hM _))
    · exact (l1_mul L _).trans (Nat.mul_le_mul hL ih)

lemma l1_homPolyD_le (L M : Polynomial ℤ) {l1L l1M D : ℕ} (hD : D + 1 < 65536)
    (hL : l1 L ≤ l1L) (hM : l1 M ≤ l1M) (cs : List ℤ) :
    l1 (homPolyD L M D cs) ≤ l1HomD l1L l1M D cs := by
  unfold homPolyD l1HomD
  rw [fastPow_eq (by omega)]
  exact (l1_mul _ _).trans (Nat.mul_le_mul (l1_homPolyAux_le L M hL hM cs)
    ((l1_pow M _).trans (Nat.pow_le_pow_left hM _)))

lemma natDegree_homPolyAux_le (L M : Polynomial ℤ) (hL : L.natDegree ≤ 1) (hM : M.natDegree ≤ 1)
    (cs : List ℤ) : (homPolyAux L M cs).1.natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [homPolyAux]
  | cons c cs ih =>
    simp only [homPolyAux, homPolyAux_snd, List.length_cons, Nat.add_sub_cancel]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le c _).trans ?_
      exact (Polynomial.natDegree_pow_le).trans (by nlinarith)
    · cases cs with
      | nil => simp [homPolyAux]
      | cons c2 cs2 =>
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
        omega

lemma coeff_homPolyD_eq_zero (L M : Polynomial ℤ) (hL : L.natDegree ≤ 1) (hM : M.natDegree ≤ 1)
    {D : ℕ} {cs : List ℤ} (hlen : cs.length ≤ D + 1) :
    ∀ j, D + 1 ≤ j → (homPolyD L M D cs).coeff j = 0 := by
  intro j hj
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  unfold homPolyD
  cases cs with
  | nil => simp [homPolyAux]; omega
  | cons c cs' =>
    have h1 := natDegree_homPolyAux_le L M hL hM (c :: cs')
    have h2 : (M ^ (D + 1 - (c :: cs').length)).natDegree ≤ D + 1 - (c :: cs').length :=
      Polynomial.natDegree_pow_le.trans (by nlinarith)
    have h3 := Polynomial.natDegree_mul_le (p := (homPolyAux L M (c :: cs')).1)
      (q := M ^ (D + 1 - (c :: cs').length))
    simp only [List.length_cons] at hlen h1 h2 h3 ⊢
    omega


lemma aeval_homPolyAux (L M : Polynomial ℤ) (y : ℝ) (hM : (Polynomial.aeval y M : ℝ) ≠ 0)
    (cs : List ℤ) :
    (Polynomial.aeval y (homPolyAux L M cs).1 : ℝ) =
      if cs = [] then 0
      else (Polynomial.aeval y M : ℝ) ^ (cs.length - 1) *
        ev cs ((Polynomial.aeval y L : ℝ) / (Polynomial.aeval y M : ℝ)) := by
  induction cs with
  | nil => simp [homPolyAux]
  | cons c cs ih =>
    have hC : (Polynomial.aeval y (Polynomial.C c : Polynomial ℤ) : ℝ) = c := by simp
    simp only [homPolyAux, map_add, map_mul, hC,
      homPolyAux_snd, map_pow, List.cons_ne_nil, ↓reduceIte, List.length_cons,
      Nat.add_sub_cancel, ev]
    cases cs with
    | nil => simp [homPolyAux, ev]
    | cons c2 cs2 =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih, pow_succ]
      field_simp [hM]

lemma aeval_homPolyD (L M : Polynomial ℤ) (y : ℝ) (hM : (Polynomial.aeval y M : ℝ) ≠ 0)
    {D : ℕ} {cs : List ℤ} (hlen : cs.length ≤ D + 1) :
    (Polynomial.aeval y (homPolyD L M D cs) : ℝ) =
      (Polynomial.aeval y M : ℝ) ^ D *
        ev cs ((Polynomial.aeval y L : ℝ) / (Polynomial.aeval y M : ℝ)) := by
  unfold homPolyD
  rw [map_mul, map_pow, aeval_homPolyAux L M y hM cs]
  cases cs with
  | nil => simp [ev]
  | cons c cs' =>
    simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, Nat.add_sub_cancel] at hlen ⊢
    have hexp : cs'.length + (D + 1 - (cs'.length + 1)) = D := by omega
    rw [mul_right_comm, ← pow_add, hexp]

lemma aeval_homPolyAux_sum (L M : Polynomial ℤ) (y : ℝ) (cs : List ℤ) :
    (Polynomial.aeval y (homPolyAux L M cs).1 : ℝ) =
      ∑ j ∈ Finset.range cs.length,
        ((cs.getD j 0 : ℤ) : ℝ) * (Polynomial.aeval y L : ℝ) ^ j *
          (Polynomial.aeval y M : ℝ) ^ (cs.length - 1 - j) := by
  induction cs with
  | nil => simp [homPolyAux]
  | cons c cs ih =>
    have hC : (Polynomial.aeval y (Polynomial.C c : Polynomial ℤ) : ℝ) = c := by simp
    simp only [homPolyAux, map_add, map_mul, hC,
      homPolyAux_snd, map_pow, List.length_cons]
    rw [Finset.sum_range_succ', add_comm, ih, Finset.mul_sum]
    have h0 : ((c :: cs).getD 0 0 : ℤ) = c := rfl
    simp only [h0, pow_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : ((c :: cs).getD (j + 1) 0 : ℤ) = cs.getD j 0 := rfl
    rw [hget, pow_succ]
    have hsub : cs.length - (j + 1) = cs.length - 1 - j := by omega
    rw [hsub]
    ring

/-- Polynomial evaluation on `y ≥ 0` is `< 0` if all coefficients up to `len - 1` are `< 0` (`len ≥ 1`). -/
lemma aeval_neg_of_coeffs_neg {P : Polynomial ℤ} {len : ℕ} (hlen : 0 < len)
    (hdeg : ∀ j, len ≤ j → P.coeff j = 0) (hneg : ∀ j < len, P.coeff j < 0)
    {y : ℝ} (hy : 0 ≤ y) : (Polynomial.aeval y P : ℝ) < 0 := by
  have hsum : (Polynomial.aeval y P : ℝ) = ∑ j ∈ Finset.range len, (P.coeff j : ℝ) * y ^ j := by
    rw [Polynomial.aeval_eq_sum_range' (natDegree_lt_of_coeff_eq_zero hlen hdeg)]
    simp only [zsmul_eq_mul]
  rw [hsum]
  have hle : ∑ j ∈ Finset.range len, (P.coeff j : ℝ) * y ^ j ≤ (P.coeff 0 : ℝ) * y ^ 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlen)]
    have hrest : ∑ j ∈ (Finset.range len).erase 0, (P.coeff j : ℝ) * y ^ j ≤ 0 :=
      Finset.sum_nonpos fun j hj => by
        have hjl := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        have hc : (P.coeff j : ℝ) ≤ 0 := by exact_mod_cast (hneg j hjl).le
        exact mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg hy j)
    linarith
  have hc0 : (P.coeff 0 : ℝ) < 0 := by exact_mod_cast hneg 0 hlen
  simpa using lt_of_le_of_lt hle (by simpa using hc0)

lemma aeval_nonpos_of_vanish_and_neg {P : Polynomial ℤ} {skip len : ℕ} (hlen : 0 < len)
    (hdeg : ∀ j, skip + len ≤ j → P.coeff j = 0)
    (hvan : ∀ j < skip, P.coeff j = 0)
    (hneg : ∀ j < len, P.coeff (j + skip) < 0)
    {y : ℝ} (hy : 0 < y) : (Polynomial.aeval y P : ℝ) < 0 := by
  have hsum : (Polynomial.aeval y P : ℝ) =
      ∑ j ∈ Finset.range (skip + len), (P.coeff j : ℝ) * y ^ j := by
    rw [Polynomial.aeval_eq_sum_range' (natDegree_lt_of_coeff_eq_zero (by omega) hdeg)]
    simp only [zsmul_eq_mul]
  rw [hsum, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range skip, (P.coeff x : ℝ) * y ^ x = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [hvan x (Finset.mem_range.mp hx)]
  rw [h0, zero_add]
  have hlt : ∑ x ∈ Finset.range len, (P.coeff (skip + x) : ℝ) * y ^ (skip + x) < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hlen)]
    have hrest : ∑ x ∈ (Finset.range len).erase 0, (P.coeff (skip + x) : ℝ) * y ^ (skip + x) ≤ 0 :=
      Finset.sum_nonpos fun x hx => by
        have hxl := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
        have hc : (P.coeff (skip + x) : ℝ) ≤ 0 := by
          rw [add_comm]; exact_mod_cast (hneg x hxl).le
        exact mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg hy.le _)
    have hfirst : (P.coeff (skip + 0) : ℝ) * y ^ (skip + 0) < 0 := by
      have hc : (P.coeff (skip + 0) : ℝ) < 0 := by
        rw [add_comm]; exact_mod_cast hneg 0 hlen
      exact mul_neg_of_neg_of_pos hc (pow_pos hy _)
    linarith
  exact hlt

/-! ### Part 4: Small-slope band verifier (`x ∈ (0, 1)`) -/

def boundMagAux (r den : ℕ) : List ℤ → ℕ × ℕ
  | [] => (0, 1)
  | c :: cs =>
    let (b, dp) := boundMagAux r den cs
    (c.natAbs * dp + r * b, dp * den)

def boundMagD (r den D : ℕ) (cs : List ℤ) : ℕ :=
  (boundMagAux r den cs).1 * fastPow den (D + 1 - cs.length)

lemma boundMagAux_snd (r den : ℕ) (cs : List ℤ) :
    (boundMagAux r den cs).2 = den ^ cs.length := by
  induction cs with
  | nil => simp [boundMagAux]
  | cons c cs ih => simp [boundMagAux, ih, pow_succ]

lemma abs_ev_le_boundMagD {r den D : ℕ} (hden : 0 < den) (hD : D + 1 < 65536)
    {x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ (r : ℝ) / den) {cs : List ℤ} (hlen : cs.length ≤ D + 1) :
    |(den : ℝ) ^ D * ev cs x| ≤ (boundMagD r den D cs : ℝ) := by
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have haux : ∀ (l : List ℤ), l ≠ [] →
      |(den : ℝ) ^ (l.length - 1) * ev l x| ≤ ((boundMagAux r den l).1 : ℝ) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons c l ih =>
      intro _
      simp only [boundMagAux, boundMagAux_snd, List.length_cons, Nat.add_sub_cancel, ev]
      cases l with
      | nil =>
        simp only [boundMagAux, List.length_nil, pow_zero, ev, mul_zero, add_zero, one_mul, mul_one]
        rw [int_natAbs_cast_real]
      | cons c2 l2 =>
        have hstep := ih (List.cons_ne_nil c2 l2)
        simp only [List.length_cons, Nat.add_sub_cancel] at hstep ⊢
        have hsplit : (den : ℝ) ^ (l2.length + 1) * ((c : ℝ) + x * ev (c2 :: l2) x) =
            (c : ℝ) * (den : ℝ) ^ (l2.length + 1) +
            (x * den) * ((den : ℝ) ^ l2.length * ev (c2 :: l2) x) := by
          rw [pow_succ]; ring
        rw [hsplit]
        have hxden : |x * den| ≤ r := by
          rw [abs_of_nonneg (mul_nonneg hx0 hdenR.le)]
          exact (le_div_iff₀ hdenR).mp hxr
        calc |(c : ℝ) * (den : ℝ) ^ (l2.length + 1) + (x * den) * ((den : ℝ) ^ l2.length * ev (c2 :: l2) x)|
            ≤ |(c : ℝ) * (den : ℝ) ^ (l2.length + 1)| +
              |(x * den) * ((den : ℝ) ^ l2.length * ev (c2 :: l2) x)| := abs_add_le _ _
          _ = |(c : ℝ)| * (den : ℝ) ^ (l2.length + 1) +
              |x * den| * |(den : ℝ) ^ l2.length * ev (c2 :: l2) x| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hdenR.le _)]
          _ ≤ (c.natAbs : ℝ) * (den : ℝ) ^ (l2.length + 1) +
              (r : ℝ) * ((boundMagAux r den (c2 :: l2)).1 : ℝ) := by
                rw [int_natAbs_cast_real]
                gcongr
          _ = ((c.natAbs * den ^ (l2.length + 1) + r * (boundMagAux r den (c2 :: l2)).1 : ℕ) : ℝ) := by
                push_cast; ring
  unfold boundMagD
  rw [fastPow_eq (by omega)]
  cases cs with
  | nil => simp [ev, boundMagAux]
  | cons c cs' =>
    simp only [List.length_cons] at hlen ⊢
    have h1 := haux (c :: cs') (List.cons_ne_nil c cs')
    simp only [List.length_cons, Nat.add_sub_cancel] at h1
    have hexp : cs'.length + (D + 1 - (cs'.length + 1)) = D := by omega
    have hrew : (den : ℝ) ^ D * ev (c :: cs') x =
        ((den : ℝ) ^ cs'.length * ev (c :: cs') x) * (den : ℝ) ^ (D + 1 - (cs'.length + 1)) := by
      rw [mul_right_comm _ (ev _ _), ← pow_add, hexp]
    rw [hrew, abs_mul, abs_of_nonneg (pow_nonneg hdenR.le _)]
    push_cast
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hdenR.le _)

def tinyLogBoundD (den D : ℕ) (cs : List ℤ) : ℕ :=
  match cs with
  | [] => 0
  | _ :: tail => boundMagD 1 den (D - 1) tail

lemma abs_ev_log_le_tiny {k D : ℕ} (hk : 2 ≤ k) (hD : D + 1 < 65536) (hD1 : 1 ≤ D)
    {cs : List ℤ} (hlen : cs.length ≤ D + 1) (h0 : cs.headD 0 = 0)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / (2 ^ k : ℝ)) :
    |(2 ^ k : ℝ) ^ D * (ev cs x * Real.log x)| ≤ (k * tinyLogBoundD (2 ^ k) D cs : ℝ) := by
  cases cs with
  | nil => simp [ev, tinyLogBoundD]
  | cons a tail =>
    simp only [List.headD] at h0
    subst h0
    simp only [ev, Int.cast_zero, zero_add, tinyLogBoundD]
    have hden_pos : (0 : ℕ) < 2 ^ k := Nat.pow_pos (by norm_num)
    have htail_len : tail.length ≤ (D - 1) + 1 := by simp only [List.length_cons] at hlen; omega
    have htail_bnd := abs_ev_le_boundMagD (r := 1) (den := 2 ^ k) (D := D - 1) hden_pos (by omega)
      hx0.le (by simpa using hx1.le) htail_len
    have hxlog : |x * Real.log x| ≤ (k : ℝ) / (2 ^ k : ℝ) := by
      have hxlt1 : x < 1 := hx1.trans_le (by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num))
      have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hxlt1
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le hlog_neg.le)]
      set u : ℝ := x * (2 ^ k : ℝ)
      have hu0 : 0 < u := mul_pos hx0 (by positivity)
      have hu1 : u < 1 := by
        have hmul : x * (2 ^ k : ℝ) < (1 / (2 ^ k : ℝ)) * (2 ^ k : ℝ) :=
          mul_lt_mul_of_pos_right hx1 (by positivity)
        rwa [one_div_mul_cancel (by positivity)] at hmul
      have hlog_u : -u * Real.log u ≤ 1 / 2 := by
        have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
        have h1 : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : -Real.log u = 2 * Real.log (1 / Real.sqrt u) := by
          rw [one_div, Real.log_inv, Real.log_sqrt hu0.le]; ring
        have h3 : -u * Real.log u ≤ 2 * (Real.sqrt u - u) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * u)
          have hsimp : 2 * u * (1 / Real.sqrt u - 1) = 2 * (Real.sqrt u - u) := by
            have hsq2 : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu0.le).symm
            field_simp [hsq.ne']
            nlinarith [hsq2]
          nlinarith [h2, hmul, hsimp]
        have h4 : 2 * (Real.sqrt u - u) ≤ 1 / 2 := by
          have : 0 ≤ (Real.sqrt u - 1 / 2) ^ 2 := sq_nonneg _
          have hsq2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
          nlinarith
        linarith
      have hlog2 : Real.log 2 < 7 / 10 := by
        have := Real.log_two_lt_d9
        linarith
      have hdecomp : -(x * Real.log x) = (-u * Real.log u + u * (k : ℝ) * Real.log 2) / (2 ^ k : ℝ) := by
        have hx_eq : x = u / (2 ^ k : ℝ) := by
          dsimp only [u]; field_simp
        conv_lhs => rw [hx_eq]
        rw [Real.log_div hu0.ne' (by positivity), Real.log_pow]
        ring
      rw [hdecomp]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have huk : u * (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (7 / 10) := by
        have h1 : u * (k : ℝ) ≤ (k : ℝ) := by nlinarith
        have h2 : 0 ≤ u * (k : ℝ) := by positivity
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      linarith
    have hsplit : (2 ^ k : ℝ) ^ D * (x * ev tail x * Real.log x) =
        ((2 ^ k : ℝ) * (x * Real.log x)) * ((2 ^ k : ℝ) ^ (D - 1) * ev tail x) := by
      have hexp : D = (D - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
      ring
    rw [hsplit, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k)]
    have h1 : (2 ^ k : ℝ) * |x * Real.log x| ≤ (k : ℝ) := by
      calc (2 ^ k : ℝ) * |x * Real.log x|
          ≤ (2 ^ k : ℝ) * ((k : ℝ) / (2 ^ k : ℝ)) :=
            mul_le_mul_of_nonneg_left hxlog (by positivity)
        _ = (k : ℝ) := by field_simp
    have h2 : |(2 ^ k : ℝ) ^ (D - 1) * ev tail x| ≤ (boundMagD 1 (2 ^ k) (D - 1) tail : ℝ) := by
      simpa using htail_bnd
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

def smallErrConst (A1 A2 A3 A4 : Co) (D k r m : ℕ) (first : Bool) : ℕ :=
  let den := pow2 k
  let S := pow2 (m + 24)
  let M1 := boundMagD r den D A1
  let M2 := if first then 0 else boundMagD r den D A2
  let M3 := boundMagD r den D A3
  let M4 := boundMagD r den D A4
  let tinyErr := if first then k * S * tinyLogBoundD den D A2 else 0
  tinyErr + pow2 24 * (M1 + M2 + M3 + M4)

noncomputable def smallBandPoly (A0 A1 A2 A3 A4 : Co) (D k l r m : ℕ) (first : Bool) : Polynomial ℤ :=
  let den := 2 ^ k
  let S := 2 ^ (m + 24)
  let errConst := smallErrConst A1 A2 A3 A4 D k r m first
  let g1 := logpolyCoeffs (den + 2 * l) (den + 2 * r) den m
  let g2 := if first then [] else logpolyCoeffs l r den m
  let g3 := logpolyCoeffs (den + 7 * l) (den + 7 * r) den m
  let g4 := logpolyCoeffs (7 * den) (7 * den) den m
  let Lx : Polynomial ℤ := Polynomial.C (l : ℤ) + Polynomial.C (r : ℤ) * X
  let Mx : Polynomial ℤ := Polynomial.C (den : ℤ) * (1 + X)
  let Ly : Polynomial ℤ := X - 1
  let My : Polynomial ℤ := 1 + X
  let Z0 := homPolyD Lx Mx D A0
  let Z1 := homPolyD Lx Mx D A1
  let Z2 := if first then 0 else homPolyD Lx Mx D A2
  let Z3 := homPolyD Lx Mx D A3
  let Z4 := homPolyD Lx Mx D A4
  let G1 := homPolyD Ly My m g1
  let G2 := if first then 0 else homPolyD Ly My m g2
  let G3 := homPolyD Ly My m g3
  let G4 := homPolyD Ly My m g4
  Polynomial.C (S : ℤ) * Z0 * My ^ m + Z1 * G1 + Z2 * G2 + Z3 * G3 + Z4 * G4 +
    Polynomial.C (errConst : ℤ) * My ^ (D + m)

/-- Computable Kronecker check for a single small band `x = (l + r*y) / (2^k * (1+y))`. -/
def checkSmallBand (A0 A1 A2 A3 A4 : Co) (D k l r m : ℕ) (first : Bool) : Bool :=
  let den := pow2 k
  let S := pow2 (m + 24)
  let errConst := smallErrConst A1 A2 A3 A4 D k r m first
  let g1 := logpolyCoeffs (den + 2 * l) (den + 2 * r) den m
  let g2 := if first then [] else logpolyCoeffs l r den m
  let g3 := logpolyCoeffs (den + 7 * l) (den + 7 * r) den m
  let g4 := logpolyCoeffs (7 * den) (7 * den) den m
  let l1Z0 := l1HomD (l + r) (2 * den) D A0
  let l1Z1 := l1HomD (l + r) (2 * den) D A1
  let l1Z2 := if first then 0 else l1HomD (l + r) (2 * den) D A2
  let l1Z3 := l1HomD (l + r) (2 * den) D A3
  let l1Z4 := l1HomD (l + r) (2 * den) D A4
  let l1G1 := l1HomD 2 2 m g1
  let l1G2 := if first then 0 else l1HomD 2 2 m g2
  let l1G3 := l1HomD 2 2 m g3
  let l1G4 := l1HomD 2 2 m g4
  let l1Tot := S * l1Z0 * pow2 m + l1Z1 * l1G1 + l1Z2 * l1G2 + l1Z3 * l1G3 + l1Z4 * l1G4 +
    errConst * pow2 (D + m)
  let bits := Nat.log2 l1Tot + 3
  let B := pow2 bits
  let y1 := 1 + B
  let y1m := fastPow y1 m
  let (z0p, z0n) := evalHomD (l + r * B) (den * y1) D A0
  let (z1p, z1n) := evalHomD (l + r * B) (den * y1) D A1
  let (z2p, z2n) := if first then (0, 0) else evalHomD (l + r * B) (den * y1) D A2
  let (z3p, z3n) := evalHomD (l + r * B) (den * y1) D A3
  let (z4p, z4n) := evalHomD (l + r * B) (den * y1) D A4
  let (g1p, g1n) := evalHomD (B - 1) y1 m g1
  let (g2p, g2n) := if first then (0, 0) else evalHomD (B - 1) y1 m g2
  let (g3p, g3n) := evalHomD (B - 1) y1 m g3
  let (g4p, g4n) := evalHomD (B - 1) y1 m g4
  let vp := S * z0p * y1m + (z1p * g1p + z1n * g1n) + (z2p * g2p + z2n * g2n) +
    (z3p * g3p + z3n * g3n) + (z4p * g4p + z4n * g4n) + errConst * fastPow y1 (D + m)
  let vn := S * z0n * y1m + (z1p * g1n + z1n * g1p) + (z2p * g2n + z2n * g2p) +
    (z3p * g3n + z3n * g3p) + (z4p * g4n + z4n * g4p)
  allNegLand bits (D + m + 1) vp vn

private lemma lt_two_pow_log2_add_two (n : ℕ) : n < 2 ^ (Nat.log2 n + 2) := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))


set_option maxHeartbeats 650000 in
set_option maxRecDepth 8192 in
private lemma small_band_poly_neg {A0 A1 A2 A3 A4 : Co} {D k l r m : ℕ} {first : Bool}
    (hDm : D + m + 1 < 65536)
    (hA0 : A0.length ≤ D + 1) (hA1 : A1.length ≤ D + 1) (hA2 : A2.length ≤ D + 1)
    (hA3 : A3.length ≤ D + 1) (hA4 : A4.length ≤ D + 1)
    (hok : checkSmallBand A0 A1 A2 A3 A4 D k l r m first = true)
    {y : ℝ} (hy : 0 ≤ y) :
    (Polynomial.aeval y (smallBandPoly A0 A1 A2 A3 A4 D k l r m first) : ℝ) < 0 := by
  set den : ℕ := 2 ^ k
  set S : ℕ := 2 ^ (m + 24)
  set errConst := smallErrConst A1 A2 A3 A4 D k r m first
  set g1 := logpolyCoeffs (den + 2 * l) (den + 2 * r) den m
  set g2 := if first then [] else logpolyCoeffs l r den m
  set g3 := logpolyCoeffs (den + 7 * l) (den + 7 * r) den m
  set g4 := logpolyCoeffs (7 * den) (7 * den) den m
  set Lx : Polynomial ℤ := Polynomial.C (l : ℤ) + Polynomial.C (r : ℤ) * X
  set Mx : Polynomial ℤ := Polynomial.C (den : ℤ) * (1 + X)
  set Ly : Polynomial ℤ := X - 1
  set My : Polynomial ℤ := 1 + X
  set Z0 := homPolyD Lx Mx D A0
  set Z1 := homPolyD Lx Mx D A1
  set Z2 := if first then 0 else homPolyD Lx Mx D A2
  set Z3 := homPolyD Lx Mx D A3
  set Z4 := homPolyD Lx Mx D A4
  set G1 := homPolyD Ly My m g1
  set G2 := if first then 0 else homPolyD Ly My m g2
  set G3 := homPolyD Ly My m g3
  set G4 := homPolyD Ly My m g4
  set Ptot : Polynomial ℤ :=
    Polynomial.C (S : ℤ) * Z0 * My ^ m + Z1 * G1 + Z2 * G2 + Z3 * G3 + Z4 * G4 +
      Polynomial.C (errConst : ℤ) * My ^ (D + m)
  change (Polynomial.aeval y Ptot : ℝ) < 0
  have hLx_deg : Lx.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hMy_deg : My.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hMx_deg : Mx.natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hMy_deg
  have hLy_deg : Ly.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hLx_l1 : l1 Lx ≤ l + r := by
    refine (l1_add _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [l1_C]; exact le_rfl
    · exact (l1_C_nat_mul r X).trans (by simp [l1_X])
  have hMy_l1 : l1 My ≤ 2 := by
    have h1 : (1 : Polynomial ℤ) = Polynomial.C 1 := rfl
    refine (l1_add _ _).trans ?_; rw [h1, l1_C, l1_X]; norm_num
  have hMx_l1 : l1 Mx ≤ 2 * den := by
    refine (l1_C_nat_mul den My).trans ?_
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left den hMy_l1
  have hLy_l1 : l1 Ly ≤ 2 := by
    have h1 : (1 : Polynomial ℤ) = Polynomial.C 1 := rfl
    refine (l1_sub _ _).trans ?_; rw [h1, l1_C, l1_X]; norm_num
  have hg_len : ∀ a b, (logpolyCoeffs a b den m).length = m + 1 := fun _ _ => by simp [logpolyCoeffs]
  have hPtot_deg : ∀ j, D + m + 1 ≤ j → Ptot.coeff j = 0 := by
    have hZ_nd : ∀ cs : Co, cs.length ≤ D + 1 → (homPolyD Lx Mx D cs).natDegree ≤ D := by
      intro cs hcs
      by_contra hgt
      have hne : (homPolyD Lx Mx D cs).coeff (homPolyD Lx Mx D cs).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hgt
      exact hne (coeff_homPolyD_eq_zero Lx Mx hLx_deg hMx_deg hcs _ (by omega))
    have hG_nd : ∀ cs : Co, cs.length ≤ m + 1 → (homPolyD Ly My m cs).natDegree ≤ m := by
      intro cs hcs
      by_contra hgt
      have hne : (homPolyD Ly My m cs).coeff (homPolyD Ly My m cs).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hgt
      exact hne (coeff_homPolyD_eq_zero Ly My hLy_deg hMy_deg hcs _ (by omega))
    have hMym : (My ^ m).natDegree ≤ m := Polynomial.natDegree_pow_le.trans (by nlinarith)
    have hMyDm : (My ^ (D + m)).natDegree ≤ D + m := Polynomial.natDegree_pow_le.trans (by nlinarith)
    have hZ0 : Z0.natDegree ≤ D := hZ_nd A0 hA0
    have hZ1 : Z1.natDegree ≤ D := hZ_nd A1 hA1
    have hZ2 : Z2.natDegree ≤ D := by
      cases first
      · exact hZ_nd A2 hA2
      · simp [Z2]
    have hZ3 : Z3.natDegree ≤ D := hZ_nd A3 hA3
    have hZ4 : Z4.natDegree ≤ D := hZ_nd A4 hA4
    have hG1 : G1.natDegree ≤ m := hG_nd g1 (by rw [hg_len])
    have hG2 : G2.natDegree ≤ m := by
      cases first
      · exact hG_nd (logpolyCoeffs l r den m) (by rw [hg_len])
      · simp [G2]
    have hG3 : G3.natDegree ≤ m := hG_nd g3 (by rw [hg_len])
    have hG4 : G4.natDegree ≤ m := hG_nd g4 (by rw [hg_len])
    have h1 : (Polynomial.C (S : ℤ) * Z0 * My ^ m).natDegree ≤ D + m :=
      Polynomial.natDegree_mul_le.trans (by
        have := (Polynomial.natDegree_C_mul_le (S : ℤ) Z0).trans hZ0; omega)
    have h2 : (Z1 * G1).natDegree ≤ D + m := Polynomial.natDegree_mul_le.trans (by omega)
    have h3 : (Z2 * G2).natDegree ≤ D + m := Polynomial.natDegree_mul_le.trans (by omega)
    have h4 : (Z3 * G3).natDegree ≤ D + m := Polynomial.natDegree_mul_le.trans (by omega)
    have h5 : (Z4 * G4).natDegree ≤ D + m := Polynomial.natDegree_mul_le.trans (by omega)
    have h6 : (Polynomial.C (errConst : ℤ) * My ^ (D + m)).natDegree ≤ D + m :=
      (Polynomial.natDegree_C_mul_le _ _).trans hMyDm
    have hnd : Ptot.natDegree ≤ D + m := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h6)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h5)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h4)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h3)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    intro j hj
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  set l1Tot := S * l1HomD (l + r) (2 * den) D A0 * 2 ^ m +
    l1HomD (l + r) (2 * den) D A1 * l1HomD 2 2 m g1 +
    (if first then 0 else l1HomD (l + r) (2 * den) D A2) * (if first then 0 else l1HomD 2 2 m g2) +
    l1HomD (l + r) (2 * den) D A3 * l1HomD 2 2 m g3 +
    l1HomD (l + r) (2 * den) D A4 * l1HomD 2 2 m g4 +
    errConst * 2 ^ (D + m)
  have hPtot_l1 : l1 Ptot ≤ l1Tot := by
    have hlZ0 : l1 Z0 ≤ l1HomD (l + r) (2 * den) D A0 := l1_homPolyD_le Lx Mx (D := D) (by omega) hLx_l1 hMx_l1 A0
    have hlZ1 : l1 Z1 ≤ l1HomD (l + r) (2 * den) D A1 := l1_homPolyD_le Lx Mx (D := D) (by omega) hLx_l1 hMx_l1 A1
    have hlZ2 : l1 Z2 ≤ (if first then 0 else l1HomD (l + r) (2 * den) D A2) := by
      cases first
      · exact l1_homPolyD_le Lx Mx (D := D) (by omega) hLx_l1 hMx_l1 A2
      · simp [Z2, l1_zero]
    have hlZ3 : l1 Z3 ≤ l1HomD (l + r) (2 * den) D A3 := l1_homPolyD_le Lx Mx (D := D) (by omega) hLx_l1 hMx_l1 A3
    have hlZ4 : l1 Z4 ≤ l1HomD (l + r) (2 * den) D A4 := l1_homPolyD_le Lx Mx (D := D) (by omega) hLx_l1 hMx_l1 A4
    have hlG1 : l1 G1 ≤ l1HomD 2 2 m g1 := l1_homPolyD_le Ly My (D := m) (by omega) hLy_l1 hMy_l1 g1
    have hlG2 : l1 G2 ≤ (if first then 0 else l1HomD 2 2 m g2) := by
      cases first
      · exact l1_homPolyD_le Ly My (D := m) (by omega) hLy_l1 hMy_l1 g2
      · simp [G2, l1_zero]
    have hlG3 : l1 G3 ≤ l1HomD 2 2 m g3 := l1_homPolyD_le Ly My (D := m) (by omega) hLy_l1 hMy_l1 g3
    have hlG4 : l1 G4 ≤ l1HomD 2 2 m g4 := l1_homPolyD_le Ly My (D := m) (by omega) hLy_l1 hMy_l1 g4
    have hlMym : l1 (My ^ m) ≤ 2 ^ m := (l1_pow My m).trans (Nat.pow_le_pow_left hMy_l1 m)
    have hlMyDm : l1 (My ^ (D + m)) ≤ 2 ^ (D + m) :=
      (l1_pow My (D + m)).trans (Nat.pow_le_pow_left hMy_l1 (D + m))
    have ht0 : l1 (Polynomial.C (S : ℤ) * Z0 * My ^ m) ≤ S * l1HomD (l + r) (2 * den) D A0 * 2 ^ m :=
      (l1_mul _ _).trans (Nat.mul_le_mul ((l1_C_nat_mul S Z0).trans (Nat.mul_le_mul_left S hlZ0)) hlMym)
    have ht1 := (l1_mul Z1 G1).trans (Nat.mul_le_mul hlZ1 hlG1)
    have ht2 := (l1_mul Z2 G2).trans (Nat.mul_le_mul hlZ2 hlG2)
    have ht3 := (l1_mul Z3 G3).trans (Nat.mul_le_mul hlZ3 hlG3)
    have ht4 := (l1_mul Z4 G4).trans (Nat.mul_le_mul hlZ4 hlG4)
    have hte : l1 (Polynomial.C (errConst : ℤ) * My ^ (D + m)) ≤ errConst * 2 ^ (D + m) :=
      (l1_C_nat_mul errConst _).trans (Nat.mul_le_mul_left errConst hlMyDm)
    have ha1 := l1_add (Polynomial.C (S : ℤ) * Z0 * My ^ m) (Z1 * G1)
    have ha2 := l1_add (Polynomial.C (S : ℤ) * Z0 * My ^ m + Z1 * G1) (Z2 * G2)
    have ha3 := l1_add (Polynomial.C (S : ℤ) * Z0 * My ^ m + Z1 * G1 + Z2 * G2) (Z3 * G3)
    have ha4 := l1_add (Polynomial.C (S : ℤ) * Z0 * My ^ m + Z1 * G1 + Z2 * G2 + Z3 * G3) (Z4 * G4)
    have ha5 := l1_add (Polynomial.C (S : ℤ) * Z0 * My ^ m + Z1 * G1 + Z2 * G2 + Z3 * G3 + Z4 * G4)
      (Polynomial.C (errConst : ℤ) * My ^ (D + m))
    exact ha5.trans (Nat.add_le_add (ha4.trans (Nat.add_le_add
      (ha3.trans (Nat.add_le_add (ha2.trans (Nat.add_le_add
        (ha1.trans (Nat.add_le_add ht0 ht1)) ht2)) ht3)) ht4)) hte)
  set bits := Nat.log2 l1Tot + 3
  have hb2 : 2 ≤ bits := by omega
  have hl1_lt_half : l1Tot < 2 ^ (bits - 1) := by
    have heq : bits - 1 = Nat.log2 l1Tot + 2 := by omega
    rw [heq]; exact lt_two_pow_log2_add_two l1Tot
  set B := 2 ^ bits
  have hB1 : 1 ≤ B := Nat.one_le_pow bits 2 (by norm_num)
  have hLx_ev : Lx.eval (B : ℤ) = ((l + r * B : ℕ) : ℤ) := by
    simp only [Lx, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_mul]
  have hMx_ev : Mx.eval (B : ℤ) = ((den * (1 + B) : ℕ) : ℤ) := by
    simp only [Mx, eval_mul, eval_add, eval_C, eval_one, eval_X, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hLy_ev : Ly.eval (B : ℤ) = ((B - 1 : ℕ) : ℤ) := by
    simp only [Ly, eval_sub, eval_X, eval_one, Nat.cast_sub hB1, Nat.cast_one]
  have hMy_ev : My.eval (B : ℤ) = ((1 + B : ℕ) : ℤ) := by
    simp only [My, eval_add, eval_one, eval_X, Nat.cast_add, Nat.cast_one]
  have hok' : allNegLand bits (D + m + 1)
      (S * (evalHomD (l + r * B) (den * (1 + B)) D A0).1 * fastPow (1 + B) m +
        ((evalHomD (l + r * B) (den * (1 + B)) D A1).1 * (evalHomD (B - 1) (1 + B) m g1).1 +
          (evalHomD (l + r * B) (den * (1 + B)) D A1).2 * (evalHomD (B - 1) (1 + B) m g1).2) +
        ((if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).1 *
          (if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).1 +
          (if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).2 *
          (if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).2) +
        ((evalHomD (l + r * B) (den * (1 + B)) D A3).1 * (evalHomD (B - 1) (1 + B) m g3).1 +
          (evalHomD (l + r * B) (den * (1 + B)) D A3).2 * (evalHomD (B - 1) (1 + B) m g3).2) +
        ((evalHomD (l + r * B) (den * (1 + B)) D A4).1 * (evalHomD (B - 1) (1 + B) m g4).1 +
          (evalHomD (l + r * B) (den * (1 + B)) D A4).2 * (evalHomD (B - 1) (1 + B) m g4).2) +
        errConst * fastPow (1 + B) (D + m))
      (S * (evalHomD (l + r * B) (den * (1 + B)) D A0).2 * fastPow (1 + B) m +
        ((evalHomD (l + r * B) (den * (1 + B)) D A1).1 * (evalHomD (B - 1) (1 + B) m g1).2 +
          (evalHomD (l + r * B) (den * (1 + B)) D A1).2 * (evalHomD (B - 1) (1 + B) m g1).1) +
        ((if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).1 *
          (if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).2 +
          (if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).2 *
          (if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).1) +
        ((evalHomD (l + r * B) (den * (1 + B)) D A3).1 * (evalHomD (B - 1) (1 + B) m g3).2 +
          (evalHomD (l + r * B) (den * (1 + B)) D A3).2 * (evalHomD (B - 1) (1 + B) m g3).1) +
        ((evalHomD (l + r * B) (den * (1 + B)) D A4).1 * (evalHomD (B - 1) (1 + B) m g4).2 +
          (evalHomD (l + r * B) (den * (1 + B)) D A4).2 * (evalHomD (B - 1) (1 + B) m g4).1)) = true := by
    unfold checkSmallBand at hok
    simpa only [pow2_eq] using hok
  have heval_tot :
      ((S * (evalHomD (l + r * B) (den * (1 + B)) D A0).1 * fastPow (1 + B) m +
        ((evalHomD (l + r * B) (den * (1 + B)) D A1).1 * (evalHomD (B - 1) (1 + B) m g1).1 +
          (evalHomD (l + r * B) (den * (1 + B)) D A1).2 * (evalHomD (B - 1) (1 + B) m g1).2) +
        ((if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).1 *
          (if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).1 +
          (if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).2 *
          (if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).2) +
        ((evalHomD (l + r * B) (den * (1 + B)) D A3).1 * (evalHomD (B - 1) (1 + B) m g3).1 +
          (evalHomD (l + r * B) (den * (1 + B)) D A3).2 * (evalHomD (B - 1) (1 + B) m g3).2) +
        ((evalHomD (l + r * B) (den * (1 + B)) D A4).1 * (evalHomD (B - 1) (1 + B) m g4).1 +
          (evalHomD (l + r * B) (den * (1 + B)) D A4).2 * (evalHomD (B - 1) (1 + B) m g4).2) +
        errConst * fastPow (1 + B) (D + m) : ℕ) : ℤ) -
      ((S * (evalHomD (l + r * B) (den * (1 + B)) D A0).2 * fastPow (1 + B) m +
        ((evalHomD (l + r * B) (den * (1 + B)) D A1).1 * (evalHomD (B - 1) (1 + B) m g1).2 +
          (evalHomD (l + r * B) (den * (1 + B)) D A1).2 * (evalHomD (B - 1) (1 + B) m g1).1) +
        ((if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).1 *
          (if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).2 +
          (if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).2 *
          (if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).1) +
        ((evalHomD (l + r * B) (den * (1 + B)) D A3).1 * (evalHomD (B - 1) (1 + B) m g3).2 +
          (evalHomD (l + r * B) (den * (1 + B)) D A3).2 * (evalHomD (B - 1) (1 + B) m g3).1) +
        ((evalHomD (l + r * B) (den * (1 + B)) D A4).1 * (evalHomD (B - 1) (1 + B) m g4).2 +
          (evalHomD (l + r * B) (den * (1 + B)) D A4).2 * (evalHomD (B - 1) (1 + B) m g4).1) : ℕ) : ℤ) =
      Ptot.eval (B : ℤ) := by
    have hz0 := evalHomD_spec Lx Mx B (l + r * B) (den * (1 + B)) D (by omega) hLx_ev hMx_ev A0
    have hz1 := evalHomD_spec Lx Mx B (l + r * B) (den * (1 + B)) D (by omega) hLx_ev hMx_ev A1
    have hz2 : ((if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).1 : ℤ) -
        ((if first then (0, 0) else evalHomD (l + r * B) (den * (1 + B)) D A2).2 : ℤ) = Z2.eval (B : ℤ) := by
      cases first
      · exact evalHomD_spec Lx Mx B (l + r * B) (den * (1 + B)) D (by omega) hLx_ev hMx_ev A2
      · simp [Z2]
    have hz3 := evalHomD_spec Lx Mx B (l + r * B) (den * (1 + B)) D (by omega) hLx_ev hMx_ev A3
    have hz4 := evalHomD_spec Lx Mx B (l + r * B) (den * (1 + B)) D (by omega) hLx_ev hMx_ev A4
    have hg1 := evalHomD_spec Ly My B (B - 1) (1 + B) m (by omega) hLy_ev hMy_ev g1
    have hg2 : ((if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).1 : ℤ) -
        ((if first then (0, 0) else evalHomD (B - 1) (1 + B) m g2).2 : ℤ) = G2.eval (B : ℤ) := by
      cases first
      · exact evalHomD_spec Ly My B (B - 1) (1 + B) m (by omega) hLy_ev hMy_ev g2
      · simp [G2]
    have hg3 := evalHomD_spec Ly My B (B - 1) (1 + B) m (by omega) hLy_ev hMy_ev g3
    have hg4 := evalHomD_spec Ly My B (B - 1) (1 + B) m (by omega) hLy_ev hMy_ev g4
    rw [fastPow_eq (by omega), fastPow_eq (by omega)]
    simp only [Ptot, eval_add, eval_mul, eval_C, eval_pow, hMy_ev]
    rw [← hz0, ← hz1, ← hz2, ← hz3, ← hz4, ← hg1, ← hg2, ← hg3, ← hg4]
    push_cast
    ring
  have hPtot_neg : ∀ j < D + m + 1, Ptot.coeff j < 0 :=
    allNeg_of_land hb2 hPtot_deg
      (fun j _ => lt_of_le_of_lt ((coeff_natAbs_le_l1 Ptot j).trans hPtot_l1) hl1_lt_half)
      heval_tot hok'
  exact aeval_neg_of_coeffs_neg (by omega) hPtot_deg hPtot_neg hy


private lemma combine_small
    (u s t a b c d e i j k l b' c' d' e' f g h z y : ℝ)
    (hb : u*b*(s*t*i) ≤ b' + f*y)
    (hc : u*c*(s*t*j) ≤ c' + g*y)
    (hd : u*d*(s*t*k) ≤ d' + h*y)
    (he : u*e*(s*t*l) ≤ e' + z*y) :
    u*(s*t)*(a + b*i + c*j + d*k + e*l) ≤
      s*(u*a)*t + b' + c' + d' + e' + (f+g+h+z)*y := by
  linarith only [hb,hc,hd,he]

private lemma combine_nat (a b c d t : ℕ) :
    ((t + 2^24 * (a+b+c+d) : ℕ) : ℝ) =
     (2:ℝ)^24 * a + ((t:ℝ) + 2^24 * b) + 2^24 * c + 2^24 * d := by
  push_cast
  ring

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
/-- Soundness of a single small band (covers both `first = true` on `(0, 2^(-k))` and
`first = false` on `[2^(-k), 2^(1-k))`). -/
theorem small_band_sound
    (hlog : ∀ (left right den m : ℕ), 32 ≤ m → m ≤ 1024 → 0 < left → left ≤ right →
      right ≤ 2 * left → 0 < den → left + right ≤ 2 ^ 100 * (2 * den) →
      2 * den ≤ 2 ^ 100 * (left + right) → ∀ y : ℝ, 0 ≤ y →
      |(∑ j ∈ Finset.range (m + 1),
          ((logpolyCoeffs left right den m).getD j 0 : ℝ) * (y - 1) ^ j * (1 + y) ^ (m - j)) -
        (2 : ℝ) ^ (m + 24) * (1 + y) ^ m *
          Real.log (((left : ℝ) + right * y) / (den * (1 + y)))| ≤
      (2 : ℝ) ^ 24 * (1 + y) ^ m)
    {A0 A1 A2 A3 A4 : Co} {D k l r m : ℕ} {first : Bool}
    (hD1 : 1 ≤ D) (hDm : D + m + 1 < 65536)
    (hm1 : 32 ≤ m) (hm2 : m ≤ 1024)
    (_hk1 : 1 ≤ k) (hk2 : k ≤ 50)
    (hlr : if first then l = 0 ∧ r = 1 ∧ 3 ≤ k else l = 1 ∧ r = 2)
    (hA0 : A0.length ≤ D + 1) (hA1 : A1.length ≤ D + 1) (hA2 : A2.length ≤ D + 1)
    (hA3 : A3.length ≤ D + 1) (hA4 : A4.length ≤ D + 1)
    (hA20 : first = true → A2.headD 0 = 0)
    (hok : checkSmallBand A0 A1 A2 A3 A4 D k l r m first = true)
    {x : ℝ} (hx0 : 0 < x)
    (hxlo : (l : ℝ) / (2 ^ k : ℝ) ≤ x) (hxhi : x < (r : ℝ) / (2 ^ k : ℝ)) :
    ev A0 x + ev A1 x * Real.log (1 + 2 * x) + ev A2 x * Real.log x +
      ev A3 x * Real.log (1 + 7 * x) + ev A4 x * Real.log 7 ≤ 0 := by
  set den : ℕ := 2 ^ k
  have hden_pos : 0 < den := Nat.pow_pos (by norm_num)
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden_pos
  set S : ℕ := 2 ^ (m + 24)
  set M1 := boundMagD r den D A1
  set M2 := if first then 0 else boundMagD r den D A2
  set M3 := boundMagD r den D A3
  set M4 := boundMagD r den D A4
  set tinyErr := if first then k * S * tinyLogBoundD den D A2 else 0
  set errConst := smallErrConst A1 A2 A3 A4 D k r m first
  have herr_eq : errConst = tinyErr + 2 ^ 24 * (M1 + M2 + M3 + M4) := by
    simp only [errConst, smallErrConst, pow2_eq, den, S, M1, M2, M3, M4, tinyErr]
  set g1 := logpolyCoeffs (den + 2 * l) (den + 2 * r) den m
  set g2 := if first then [] else logpolyCoeffs l r den m
  set g3 := logpolyCoeffs (den + 7 * l) (den + 7 * r) den m
  set g4 := logpolyCoeffs (7 * den) (7 * den) den m
  let Lx : Polynomial ℤ := Polynomial.C (l : ℤ) + Polynomial.C (r : ℤ) * X
  let Mx : Polynomial ℤ := Polynomial.C (den : ℤ) * (1 + X)
  let Ly : Polynomial ℤ := X - 1
  let My : Polynomial ℤ := 1 + X
  let Z0 := homPolyD Lx Mx D A0
  let Z1 := homPolyD Lx Mx D A1
  let Z2 := if first then 0 else homPolyD Lx Mx D A2
  let Z3 := homPolyD Lx Mx D A3
  let Z4 := homPolyD Lx Mx D A4
  let G1 := homPolyD Ly My m g1
  let G2 := if first then 0 else homPolyD Ly My m g2
  let G3 := homPolyD Ly My m g3
  let G4 := homPolyD Ly My m g4
  have hr_sub : (0 : ℝ) < (r : ℝ) - (den : ℝ) * x := by
    have := (lt_div_iff₀ hdenR).mp (by simpa [den] using hxhi)
    linarith
  have hl_le : (l : ℝ) ≤ (den : ℝ) * x := by
    have := (div_le_iff₀ hdenR).mp (by simpa [den] using hxlo)
    linarith
  set y : ℝ := ((den : ℝ) * x - l) / ((r : ℝ) - (den : ℝ) * x)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hr_sub.le
  have h1y_pos : 0 < 1 + y := by linarith
  have hden1y_ne : (den : ℝ) * (1 + y) ≠ 0 := by positivity
  have hx_eq : ((l : ℝ) + r * y) / ((den : ℝ) * (1 + y)) = x := by
    apply (div_eq_iff hden1y_ne).2
    have e : y * ((r : ℝ) - den * x) = den * x - l := div_mul_cancel₀ _ hr_sub.ne'
    linarith only [e]
  have hP_lt := small_band_poly_neg hDm hA0 hA1 hA2 hA3 hA4 hok hy0
  have hLx_y : (Polynomial.aeval y Lx : ℝ) = (l : ℝ) + r * y := by simp [Lx]
  have hMx_y : (Polynomial.aeval y Mx : ℝ) = (den : ℝ) * (1 + y) := by simp [Mx]
  have hLy_y : (Polynomial.aeval y Ly : ℝ) = y - 1 := by simp [Ly]
  have hMy_y : (Polynomial.aeval y My : ℝ) = 1 + y := by simp [My]
  have hg_len : ∀ a b, (logpolyCoeffs a b den m).length = m + 1 := fun _ _ => by simp [logpolyCoeffs]
  have hZ_y : ∀ (cs : Co), cs.length ≤ D + 1 →
      (Polynomial.aeval y (homPolyD Lx Mx D cs) : ℝ) =
        ((den : ℝ) * (1 + y)) ^ D * ev cs x := by
    intro cs hcs
    rw [aeval_homPolyD Lx Mx y (by rw [hMx_y]; exact hden1y_ne) hcs, hLx_y, hMx_y, hx_eq]
  have hG_y : ∀ a b : ℕ,
      (Polynomial.aeval y (homPolyD Ly My m (logpolyCoeffs a b den m)) : ℝ) =
        ∑ j ∈ Finset.range (m + 1),
          ((logpolyCoeffs a b den m).getD j 0 : ℝ) * (y - 1) ^ j * (1 + y) ^ (m - j) := by
    intro a b
    unfold homPolyD
    have hlen_g : (logpolyCoeffs a b den m).length = m + 1 := hg_len a b
    rw [hlen_g, Nat.sub_self, pow_zero, mul_one, aeval_homPolyAux_sum, hlen_g, hLy_y, hMy_y]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hlog_term : ∀ (cs : Co) (la lb : ℕ), cs.length ≤ D + 1 →
      0 < la → la ≤ lb → lb ≤ 2 * la →
      la + lb ≤ 2 ^ 100 * (2 * den) → 2 * den ≤ 2 ^ 100 * (la + lb) →
      ((den : ℝ) * (1 + y)) ^ D * ev cs x *
          ((S : ℝ) * (1 + y) ^ m * Real.log (((la : ℝ) + lb * y) / (den * (1 + y)))) ≤
        (Polynomial.aeval y (homPolyD Lx Mx D cs) : ℝ) *
          (Polynomial.aeval y (homPolyD Ly My m (logpolyCoeffs la lb den m)) : ℝ) +
        (2 : ℝ) ^ 24 * (boundMagD r den D cs : ℝ) * (1 + y) ^ (D + m) := by
    intro cs la lb hcs hla hlab hlb2 hlo hhi
    rw [hZ_y cs hcs, hG_y la lb]
    have hlbnd := hlog la lb den m hm1 hm2 hla hlab hlb2 hden_pos hlo hhi y hy0
    have hmag := abs_ev_le_boundMagD hden_pos (by omega) hx0.le (by simpa [den] using hxhi.le) hcs
    have hZmag : |((den : ℝ) * (1 + y)) ^ D * ev cs x| ≤ (boundMagD r den D cs : ℝ) * (1 + y) ^ D := by
      rw [mul_pow, mul_right_comm, abs_mul, abs_of_nonneg (pow_nonneg h1y_pos.le D)]
      exact mul_le_mul_of_nonneg_right hmag (pow_nonneg h1y_pos.le D)
    set zval : ℝ := ((den : ℝ) * (1 + y)) ^ D * ev cs x
    set gval : ℝ := ∑ j ∈ Finset.range (m + 1),
      ((logpolyCoeffs la lb den m).getD j 0 : ℝ) * (y - 1) ^ j * (1 + y) ^ (m - j)
    set lval : ℝ := (S : ℝ) * (1 + y) ^ m * Real.log (((la : ℝ) + lb * y) / (den * (1 + y)))
    have hS_cast : (S : ℝ) = (2 : ℝ) ^ (m + 24) := by
      simp only [S, Nat.cast_pow, Nat.cast_ofNat]
    have hdiff : |gval - lval| ≤ (2 : ℝ) ^ 24 * (1 + y) ^ m := by
      dsimp only [gval, lval]; rw [hS_cast]; exact hlbnd
    have hprod : zval * (lval - gval) ≤ (2 : ℝ) ^ 24 * (boundMagD r den D cs : ℝ) * (1 + y) ^ (D + m) := by
      calc zval * (lval - gval)
          ≤ |zval * (lval - gval)| := le_abs_self _
        _ = |zval| * |gval - lval| := by rw [abs_mul, abs_sub_comm]
        _ ≤ ((boundMagD r den D cs : ℝ) * (1 + y) ^ D) * ((2 : ℝ) ^ 24 * (1 + y) ^ m) :=
            mul_le_mul hZmag hdiff (abs_nonneg _) (le_trans (abs_nonneg _) hZmag)
        _ = (2 : ℝ) ^ 24 * (boundMagD r den D cs : ℝ) * (1 + y) ^ (D + m) := by
            rw [pow_add]; ring
    calc zval * lval = zval * gval + zval * (lval - gval) := by ring
      _ ≤ zval * gval + (2 : ℝ) ^ 24 * (boundMagD r den D cs : ℝ) * (1 + y) ^ (D + m) :=
          add_le_add le_rfl hprod
  have h12x : ((den + 2 * l : ℕ) + (den + 2 * r : ℕ) * y : ℝ) / (den * (1 + y)) = 1 + 2 * x := by
    rw [← hx_eq]; push_cast; field_simp [hden1y_ne]; ring
  have h17x : ((den + 7 * l : ℕ) + (den + 7 * r : ℕ) * y : ℝ) / (den * (1 + y)) = 1 + 7 * x := by
    rw [← hx_eq]; push_cast; field_simp [hden1y_ne]; ring
  have h7 : ((7 * den : ℕ) + (7 * den : ℕ) * y : ℝ) / (den * (1 + y)) = 7 := by
    push_cast; field_simp [hden1y_ne]
  have hpow50 : den ≤ 2 ^ 50 := Nat.pow_le_pow_right (by norm_num) hk2
  have hlr_small : l ≤ 1 ∧ r ≤ 2 := by
    cases first <;> simp at hlr <;> omega
  have h2_ge30 : 30 ≤ 2 ^ 100 :=
    le_trans (by norm_num : 30 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hbound : l ≤ r ∧ 7*r ≤ den + 14*l ∧ 2*r ≤ den + 4*l := by
    cases first
    · simp at hlr
      omega
    · simp at hlr
      have hh : 2^3 ≤ den := Nat.pow_le_pow_right (by decide) hlr.2.2
      omega
  have hpow100_1 : (den + 2 * l) + (den + 2 * r) ≤ 2 ^ 100 * (2 * den) := by
    calc (den + 2 * l) + (den + 2 * r) ≤ 2 * den + 6 := by omega
      _ ≤ 8 * den := by omega
      _ ≤ 30 * (2 * den) := by omega
      _ ≤ 2 ^ 100 * (2 * den) := Nat.mul_le_mul_right _ h2_ge30
  have hpow100_1' : 2 * den ≤ 2 ^ 100 * ((den + 2 * l) + (den + 2 * r)) := by
    calc 2 * den ≤ 1 * ((den + 2 * l) + (den + 2 * r)) := by omega
      _ ≤ 2 ^ 100 * ((den + 2 * l) + (den + 2 * r)) := Nat.mul_le_mul_right _ (by omega)
  have hpow100_3 : (den + 7 * l) + (den + 7 * r) ≤ 2 ^ 100 * (2 * den) := by
    calc (den + 7 * l) + (den + 7 * r) ≤ 2 * den + 21 := by omega
      _ ≤ 23 * den := by omega
      _ ≤ 30 * (2 * den) := by omega
      _ ≤ 2 ^ 100 * (2 * den) := Nat.mul_le_mul_right _ h2_ge30
  have hpow100_3' : 2 * den ≤ 2 ^ 100 * ((den + 7 * l) + (den + 7 * r)) := by
    calc 2 * den ≤ 1 * ((den + 7 * l) + (den + 7 * r)) := by omega
      _ ≤ 2 ^ 100 * ((den + 7 * l) + (den + 7 * r)) := Nat.mul_le_mul_right _ (by omega)
  have hpow100_4 : 7 * den + 7 * den ≤ 2 ^ 100 * (2 * den) := by
    calc 7 * den + 7 * den = 7 * (2 * den) := by ring
      _ ≤ 2 ^ 100 * (2 * den) := Nat.mul_le_mul_right _ (by omega)
  have hpow100_4' : 2 * den ≤ 2 ^ 100 * (7 * den + 7 * den) := by
    calc 2 * den ≤ 1 * (7 * den + 7 * den) := by omega
      _ ≤ 2 ^ 100 * (7 * den + 7 * den) := Nat.mul_le_mul_right _ (by omega)
  have ht1 := hlog_term A1 (den + 2 * l) (den + 2 * r) hA1 (by omega)
    (by omega)
    (by omega) hpow100_1 hpow100_1'
  rw [h12x] at ht1
  have ht3 := hlog_term A3 (den + 7 * l) (den + 7 * r) hA3 (by omega)
    (by omega)
    (by omega) hpow100_3 hpow100_3'
  rw [h17x] at ht3
  have ht4 := hlog_term A4 (7 * den) (7 * den) hA4 (by omega) le_rfl (by omega) hpow100_4 hpow100_4'
  rw [h7] at ht4
  have ht2 : ((den : ℝ) * (1 + y)) ^ D * ev A2 x * ((S : ℝ) * (1 + y) ^ m * Real.log x) ≤
      (Polynomial.aeval y Z2 : ℝ) * (Polynomial.aeval y G2 : ℝ) +
      ((tinyErr : ℝ) + (2 : ℝ) ^ 24 * (M2 : ℝ)) * (1 + y) ^ (D + m) := by
    cases hfst : first with
    | true =>
      simp only [hfst, ↓reduceIte] at hlr ⊢
      simp only [Z2, G2, M2, tinyErr, hfst, ↓reduceIte, map_zero, Nat.cast_zero,
        mul_zero, add_zero, zero_add]
      have htb := abs_ev_log_le_tiny (le_trans (by decide : 2 ≤ 3) hlr.2.2) (by omega) hD1 hA2 (hA20 hfst) hx0 (by
        simpa [hlr.2.1] using hxhi)
      have hlhs : ((den : ℝ) * (1 + y)) ^ D * ev A2 x * ((S : ℝ) * (1 + y) ^ m * Real.log x) =
          (S : ℝ) * (1 + y) ^ (D + m) * ((2 ^ k : ℝ) ^ D * (ev A2 x * Real.log x)) := by
        simp only [den]; rw [mul_pow, pow_add]; push_cast; ring
      rw [hlhs]
      calc (S : ℝ) * (1 + y) ^ (D + m) * ((2 ^ k : ℝ) ^ D * (ev A2 x * Real.log x))
          ≤ (S : ℝ) * (1 + y) ^ (D + m) * |(2 ^ k : ℝ) ^ D * (ev A2 x * Real.log x)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (S : ℝ) * (1 + y) ^ (D + m) * (k * tinyLogBoundD (2 ^ k) D A2 : ℝ) :=
            mul_le_mul_of_nonneg_left htb (by positivity)
        _ = ((k * S * tinyLogBoundD den D A2 : ℕ) : ℝ) * (1 + y) ^ (D + m) := by
            simp only [den]; push_cast; ring
    | false =>
      simp only [hfst, Bool.false_eq_true, ↓reduceIte] at hlr ⊢
      simp only [Z2, G2, M2, tinyErr, hfst, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_add]
      have hlo2 : l + r ≤ 2 ^ 100 * (2 * den) := by
        calc l + r ≤ 3 := by omega
          _ ≤ 30 * (2 * den) := by omega
          _ ≤ 2 ^ 100 * (2 * den) := Nat.mul_le_mul_right _ h2_ge30
      have hhi2 : 2 * den ≤ 2 ^ 100 * (l + r) := by
        have h2_50 : 2 ^ 50 ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        calc 2 * den ≤ 2 * 2 ^ 50 := Nat.mul_le_mul_left 2 hpow50
          _ ≤ 2 * 2 ^ 100 := Nat.mul_le_mul_left 2 h2_50
          _ ≤ (l + r) * 2 ^ 100 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ 100 * (l + r) := Nat.mul_comm _ _
      have ht2' := hlog_term A2 l r hA2 (by omega) (by omega) (by omega) hlo2 hhi2
      rw [hx_eq] at ht2'
      simp only [g2, hfst, Bool.false_eq_true, ↓reduceIte]
      exact ht2'
  have hpos_fac : 0 < ((den : ℝ) * (1 + y)) ^ D * ((S : ℝ) * (1 + y) ^ m) := by positivity
  have hPexp : (Polynomial.aeval y (smallBandPoly A0 A1 A2 A3 A4 D k l r m first) : ℝ) =
      (S : ℝ) * (((den : ℝ) * (1 + y)) ^ D * ev A0 x) * (1 + y) ^ m +
      (Polynomial.aeval y Z1 : ℝ) * (Polynomial.aeval y G1 : ℝ) +
      (Polynomial.aeval y Z2 : ℝ) * (Polynomial.aeval y G2 : ℝ) +
      (Polynomial.aeval y Z3 : ℝ) * (Polynomial.aeval y G3 : ℝ) +
      (Polynomial.aeval y Z4 : ℝ) * (Polynomial.aeval y G4 : ℝ) +
      (errConst : ℝ) * (1 + y) ^ (D + m) := by
    change (Polynomial.aeval y (Polynomial.C (S : ℤ) * Z0 * My ^ m +
        Z1 * G1 + Z2 * G2 + Z3 * G3 + Z4 * G4 + Polynomial.C (errConst : ℤ) * My ^ (D + m)) : ℝ) = _
    have hZ0 : (Polynomial.aeval y Z0 : ℝ) = ((den : ℝ) * (1+y))^D * ev A0 x := hZ_y A0 hA0
    have hC (s : ℕ) : (Polynomial.aeval y (Polynomial.C (s:ℤ)) : ℝ) = (s:ℝ) := by simp
    simp only [map_add, map_mul, map_pow, hC, hMy_y, hZ0]
  have hcomb : ((den : ℝ) * (1 + y)) ^ D * ((S : ℝ) * (1 + y) ^ m) *
      (ev A0 x + ev A1 x * Real.log (1 + 2 * x) + ev A2 x * Real.log x +
        ev A3 x * Real.log (1 + 7 * x) + ev A4 x * Real.log 7) ≤
      (Polynomial.aeval y (smallBandPoly A0 A1 A2 A3 A4 D k l r m first) : ℝ) := by
    rw [hPexp, herr_eq, combine_nat]
    exact combine_small _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht1 ht2 ht3 ht4
  have hneg := lt_of_le_of_lt hcomb hP_lt
  exact le_of_lt ((mul_neg_iff.mp hneg).resolve_right (fun h => not_lt.mpr hpos_fac.le h.1)).2

/-- Uniform schedule checker for `x ∈ (0, 1)`: covers `(0, 2^(-K))` plus `[2^(-k), 2^(1-k))` for `k = 1..K`. -/
def checkAllSmallBands (A0 A1 A2 A3 A4 : Co) (D K mTiny : ℕ) (mDyadic : ℕ → ℕ) : Bool :=
  checkSmallBand A0 A1 A2 A3 A4 D K 0 1 mTiny true &&
    (List.range K).all fun i =>
      let k := i + 1
      checkSmallBand A0 A1 A2 A3 A4 D k 1 2 (mDyadic k) false

/-- Full small-slope theorem: `∀ x ∈ (0, 1)`, the 5-term residual expression is `≤ 0`. -/
theorem small_bands_neg
    (hlog : ∀ (left right den m : ℕ), 32 ≤ m → m ≤ 1024 → 0 < left → left ≤ right →
      right ≤ 2 * left → 0 < den → left + right ≤ 2 ^ 100 * (2 * den) →
      2 * den ≤ 2 ^ 100 * (left + right) → ∀ y : ℝ, 0 ≤ y →
      |(∑ j ∈ Finset.range (m + 1),
          ((logpolyCoeffs left right den m).getD j 0 : ℝ) * (y - 1) ^ j * (1 + y) ^ (m - j)) -
        (2 : ℝ) ^ (m + 24) * (1 + y) ^ m *
          Real.log (((left : ℝ) + right * y) / (den * (1 + y)))| ≤
      (2 : ℝ) ^ 24 * (1 + y) ^ m)
    {A0 A1 A2 A3 A4 : Co} {D K mTiny : ℕ} {mDyadic : ℕ → ℕ}
    (hD1 : 1 ≤ D) (hK2 : 3 ≤ K) (hK50 : K ≤ 50)
    (hDmT : D + mTiny + 1 < 65536) (hmT1 : 32 ≤ mTiny) (hmT2 : mTiny ≤ 1024)
    (hDmD : ∀ k, 1 ≤ k → k ≤ K → D + mDyadic k + 1 < 65536 ∧ 32 ≤ mDyadic k ∧ mDyadic k ≤ 1024)
    (hA0 : A0.length ≤ D + 1) (hA1 : A1.length ≤ D + 1) (hA2 : A2.length ≤ D + 1)
    (hA3 : A3.length ≤ D + 1) (hA4 : A4.length ≤ D + 1)
    (hA20 : A2.headD 0 = 0)
    (hok : checkAllSmallBands A0 A1 A2 A3 A4 D K mTiny mDyadic = true) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ev A0 x + ev A1 x * Real.log (1 + 2 * x) + ev A2 x * Real.log x +
        ev A3 x * Real.log (1 + 7 * x) + ev A4 x * Real.log 7 ≤ 0 := by
  unfold checkAllSmallBands at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  intro x ⟨hx0, hx1⟩
  by_cases htiny : x < (1 : ℝ) / (2 ^ K : ℝ)
  · exact small_band_sound hlog hD1 hDmT hmT1 hmT2 (by omega) hK50
      (by simp [hK2]) hA0 hA1 hA2 hA3 hA4 (fun _ => hA20) hok.1 hx0
      (by simp; exact hx0.le) (by simpa using htiny)
  · have htiny' : (1 : ℝ) / (2 ^ K : ℝ) ≤ x := not_lt.mp htiny
    have hex : ∃ k, 1 ≤ k ∧ k ≤ K ∧ (1 : ℝ) / (2 ^ k : ℝ) ≤ x ∧ x < (2 : ℝ) / (2 ^ k : ℝ) := by
      have hstep : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / (2 ^ n : ℝ) ≤ x → x < 1 →
          ∃ k, 1 ≤ k ∧ k ≤ n ∧ (1 : ℝ) / (2 ^ k : ℝ) ≤ x ∧ x < (2 : ℝ) / (2 ^ k : ℝ) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ m ih =>
          intro _ hlo hx1'
          by_cases hm0 : m = 0
          · subst hm0
            exact ⟨1, le_rfl, le_rfl, hlo, by norm_num; exact hx1'⟩
          · by_cases hmid : x < (1 : ℝ) / (2 ^ m : ℝ)
            · refine ⟨m + 1, by omega, le_rfl, hlo, ?_⟩
              have heq : (2 : ℝ) / (2 ^ (m + 1) : ℝ) = (1 : ℝ) / (2 ^ m : ℝ) := by
                rw [pow_succ]; field_simp
              rwa [heq]
            · have hmid' : (1 : ℝ) / (2 ^ m : ℝ) ≤ x := not_lt.mp hmid
              rcases ih (by omega) hmid' hx1' with ⟨k, hk1, hkm, h1, h2⟩
              exact ⟨k, hk1, by omega, h1, h2⟩
      exact hstep K (by omega) htiny' hx1
    rcases hex with ⟨k, hk1, hkK, hlo, hhi⟩
    have hm := hDmD k hk1 hkK
    have hband := hok.2 (k - 1) (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at hband
    exact small_band_sound hlog hD1 hm.1 hm.2.1 hm.2.2 hk1 (by omega)
      (by simp) hA0 hA1 hA2 hA3 hA4 (fun h => by cases h) hband hx0
      (by simpa using hlo) (by simpa using hhi)

def lcmUpTo : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

lemma lcmUpTo_pos : ∀ n : ℕ, 0 < lcmUpTo n
  | 0 => by simp [lcmUpTo]
  | n + 1 => Nat.lcm_pos (lcmUpTo_pos n) (Nat.succ_pos n)

lemma dvd_lcmUpTo : ∀ {n j : ℕ}, 1 ≤ j → j ≤ n → j ∣ lcmUpTo n
  | 0, j, h1, h2 => by omega
  | n + 1, j, h1, h2 => by
    rw [lcmUpTo]
    by_cases h : j = n + 1
    · subst h; exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (dvd_lcmUpTo h1 (by omega)) (Nat.dvd_lcm_left _ _)

def taylorLogPlus2 (Lm mL P7 : ℕ) : Co :=
  0 :: (List.range mL).map fun i =>
    let j := i + 1
    let mag : ℕ := (Lm / j) * pow2 (mL - j) * P7
    if j % 2 == 1 then (mag : ℤ) else -(mag : ℤ)

def taylorLogMinus2 (Lm mL P7 : ℕ) : Co :=
  0 :: (List.range mL).map fun i =>
    let j := i + 1
    let mag : ℕ := (Lm / j) * pow2 (mL - j) * P7
    Int.negOfNat mag

def taylorLogPlus7 (Lm m7 P2 : ℕ) : Co :=
  0 :: (List.range m7).map fun i =>
    let j := i + 1
    let mag : ℕ := (Lm / j) * P2 * fastPow 7 (m7 - j)
    if j % 2 == 1 then (mag : ℤ) else -(mag : ℤ)

def listL1 (cs : Co) : ℕ := cs.foldr (fun c acc => c.natAbs + acc) 0

lemma abs_ev_le_listL1 (cs : Co) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |ev cs w| ≤ (listL1 cs : ℝ) := by
  induction cs with
  | nil => simp [ev, listL1]
  | cons c cs ih =>
    simp only [ev, listL1, List.foldr_cons]
    calc |(c : ℝ) + w * ev cs w|
        ≤ |(c : ℝ)| + |w * ev cs w| := abs_add_le _ _
      _ = (c.natAbs : ℝ) + w * |ev cs w| := by rw [int_natAbs_cast_real, abs_mul, abs_of_nonneg hw0]
      _ ≤ (c.natAbs : ℝ) + 1 * (listL1 cs : ℝ) := by
            have := mul_le_mul hw1 ih (abs_nonneg _) (by norm_num)
            linarith
      _ = ((c.natAbs + listL1 cs : ℕ) : ℝ) := by push_cast; ring

noncomputable def largeBandPoly (R0 R1 R2 R3 : Co) (DL mL m7 skip : ℕ) : Polynomial ℤ :=
  let Lm := lcmUpTo mL
  let P2 := 2 ^ mL
  let P7 := 7 ^ m7
  let SL := Lm * P2 * P7
  let R12 := R3.map (fun c => -c)
  let gp := taylorLogPlus2 Lm mL P7
  let gm := taylorLogMinus2 Lm mL P7
  let g7 := taylorLogPlus7 Lm m7 P2
  let log2Num := log2atanhSum (pow2 152) 1 3 128 + pow2 24
  let log2SL : ℕ := (SL * log2Num) / 2 ^ 152 + 1
  let M1 := listL1 R1
  let M2 := listL1 R2
  let M3 := listL1 R3
  let tailErr : ℕ := (2 * SL * (M1 + M2)) / 2 ^ (mL + 1) + (2 * SL * M3) / 7 ^ (m7 + 1) + 3
  let Dtot := DL + mL
  let Lw : Polynomial ℤ := X
  let Mw : Polynomial ℤ := 1 + X
  Polynomial.C (SL : ℤ) * homPolyD Lw Mw DL R0 * Mw ^ mL +
  Polynomial.C (log2SL : ℤ) * homPolyD Lw Mw DL R12 * Mw ^ mL +
  homPolyD Lw Mw DL R1 * homPolyD Lw Mw mL gp +
  homPolyD Lw Mw DL R2 * homPolyD Lw Mw mL gm +
  homPolyD Lw Mw DL R3 * homPolyD Lw Mw mL g7 +
  Polynomial.C (tailErr : ℤ) * X ^ skip * Mw ^ (Dtot - skip)

/-- Computable Kronecker check for the unified large-slope residual on `w = 1/x ∈ (0, 1]`. -/
def checkLargeBand (R0 R1 R2 R3 : Co) (DL mL m7 skip : ℕ) : Bool :=
  let Lm := lcmUpTo mL
  let P2 := pow2 mL
  let P7 := fastPow 7 m7
  let SL := Lm * P2 * P7
  let R12 := R3.map (fun c => -c)
  let gp := taylorLogPlus2 Lm mL P7
  let gm := taylorLogMinus2 Lm mL P7
  let g7 := taylorLogPlus7 Lm m7 P2
  let log2Num := log2atanhSum (pow2 152) 1 3 128 + pow2 24
  let log2SL := (SL * log2Num) / pow2 152 + 1
  let M1 := listL1 R1
  let M2 := listL1 R2
  let M3 := listL1 R3
  let tailErr := (2 * SL * (M1 + M2)) / pow2 (mL + 1) + (2 * SL * M3) / fastPow 7 (m7 + 1) + 3
  let Dtot := DL + mL
  let l1R0 := l1HomD 1 2 DL R0
  let l1R12 := l1HomD 1 2 DL R12
  let l1R1 := l1HomD 1 2 DL R1
  let l1R2 := l1HomD 1 2 DL R2
  let l1R3 := l1HomD 1 2 DL R3
  let l1gp := l1HomD 1 2 mL gp
  let l1gm := l1HomD 1 2 mL gm
  let l1g7 := l1HomD 1 2 mL g7
  let l1Tot := SL * l1R0 * pow2 mL + log2SL * l1R12 * pow2 mL +
    l1R1 * l1gp + l1R2 * l1gm + l1R3 * l1g7 + tailErr * pow2 (Dtot - skip)
  let bits := Nat.log2 l1Tot + 3
  let B := pow2 bits
  let y1 := 1 + B
  let y1m := fastPow y1 mL
  let (r0p, r0n) := evalHomD B y1 DL R0
  let (r12p, r12n) := evalHomD B y1 DL R12
  let (r1p, r1n) := evalHomD B y1 DL R1
  let (r2p, r2n) := evalHomD B y1 DL R2
  let (r3p, r3n) := evalHomD B y1 DL R3
  let (gpp, gpn) := evalHomD B y1 mL gp
  let (gmp, gmn) := evalHomD B y1 mL gm
  let (g7p, g7n) := evalHomD B y1 mL g7
  let vp := SL * r0p * y1m + log2SL * r12p * y1m +
    (r1p * gpp + r1n * gpn) + (r2p * gmp + r2n * gmn) + (r3p * g7p + r3n * g7n) +
    tailErr * pow2 (skip * bits) * fastPow y1 (Dtot - skip)
  let vn := SL * r0n * y1m + log2SL * r12n * y1m +
    (r1p * gpn + r1n * gpp) + (r2p * gmn + r2n * gmp) + (r3p * g7n + r3n * g7p)
  vanishAndAllNegLand bits skip (Dtot - skip + 1) vp vn

private lemma ev_map_neg (cs : Co) (w : ℝ) : ev (cs.map (fun c => -c)) w = -ev cs w := by
  induction cs with
  | nil => simp [ev]
  | cons c cs ih => simp [ev, ih]; ring

private lemma ev_list_eq_sum (cs : Co) (w : ℝ) :
    ev cs w = ∑ j ∈ Finset.range cs.length, ((cs.getD j 0 : ℤ) : ℝ) * w ^ j := by
  induction cs with
  | nil => simp [ev]
  | cons c cs ih =>
    simp only [ev, List.length_cons, Finset.sum_range_succ']
    rw [ih, Finset.mul_sum]
    have h0 : ((c :: cs).getD 0 0 : ℤ) = c := rfl
    simp only [h0, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : ((c :: cs).getD (j + 1) 0 : ℤ) = cs.getD j 0 := rfl
    rw [hget, pow_succ]; ring

private lemma getD_cons_zero (l : List ℤ) : (0 :: l).getD 0 0 = 0 := rfl

private lemma ev_taylorLogPlus2 (Lm mL P7 : ℕ) (hLm : ∀ j, 1 ≤ j → j ≤ mL → j ∣ Lm) (w : ℝ) :
    ev (taylorLogPlus2 Lm mL P7) w =
      ((Lm * 2 ^ mL * P7 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range mL, (-1 : ℝ) ^ j * (w / 2) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
  rw [ev_list_eq_sum]
  simp only [taylorLogPlus2, List.length_cons, List.length_map, List.length_range,
    Finset.sum_range_succ', getD_cons_zero, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < mL := Finset.mem_range.mp hj
  have hget : ((0 :: (List.range mL).map (fun i =>
      let j := i + 1
      let mag : ℕ := (Lm / j) * pow2 (mL - j) * P7
      if j % 2 == 1 then (mag : ℤ) else -(mag : ℤ))).getD (j + 1) 0) =
      if (j + 1) % 2 == 1 then (((Lm / (j + 1)) * pow2 (mL - (j + 1)) * P7 : ℕ) : ℤ)
      else -(((Lm / (j + 1)) * pow2 (mL - (j + 1)) * P7 : ℕ) : ℤ) := by
    simp [List.getD_eq_getElem?_getD, hjlt]
  rw [hget, pow2_eq]
  have hdvd := hLm (j + 1) (by omega) (by omega)
  have hdiv : ((Lm / (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (Lm : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hpow2 : (2 : ℝ) ^ (mL - (j + 1)) * (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ mL := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hsign : (if ((j + 1) % 2 == 1) then (1 : ℝ) else -1) = (-1 : ℝ) ^ j := by
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hmod : (r + r + 1) % 2 = 1 := by omega
      simp [← two_mul, pow_mul]
    · have hmod : (2 * r + 1 + 1) % 2 = 0 := by omega
      simp [hmod, pow_succ, pow_mul]
  have hcast : ((if ((j + 1) % 2 == 1) then (((Lm / (j + 1)) * 2 ^ (mL - (j + 1)) * P7 : ℕ) : ℤ)
      else -(((Lm / (j + 1)) * 2 ^ (mL - (j + 1)) * P7 : ℕ) : ℤ) : ℤ) : ℝ) =
      (if ((j + 1) % 2 == 1) then (1 : ℝ) else -1) *
        (((Lm / (j + 1)) * 2 ^ (mL - (j + 1)) * P7 : ℕ) : ℝ) := by
    split_ifs <;> simp only [Int.cast_neg, Int.cast_natCast, neg_one_mul, one_mul]
  rw [hcast, hsign, div_pow]
  have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  field_simp [hjpos]
  rw [← hdiv, ← hpow2]
  ring

private lemma ev_taylorLogMinus2 (Lm mL P7 : ℕ) (hLm : ∀ j, 1 ≤ j → j ≤ mL → j ∣ Lm) (w : ℝ) :
    ev (taylorLogMinus2 Lm mL P7) w =
      ((Lm * 2 ^ mL * P7 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range mL, (-1 : ℝ) ^ j * (-(w / 2)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
  rw [ev_list_eq_sum]
  simp only [taylorLogMinus2, List.length_cons, List.length_map, List.length_range,
    Finset.sum_range_succ', getD_cons_zero, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < mL := Finset.mem_range.mp hj
  have hget : ((0 :: (List.range mL).map (fun i =>
      let j := i + 1
      let mag : ℕ := (Lm / j) * pow2 (mL - j) * P7
      Int.negOfNat mag)).getD (j + 1) 0) =
      Int.negOfNat ((Lm / (j + 1)) * pow2 (mL - (j + 1)) * P7) := by
    simp [List.getD_eq_getElem?_getD, hjlt]
  rw [hget, Int.negOfNat_eq, pow2_eq, Int.cast_neg, Int.ofNat_eq_natCast, Int.cast_natCast]
  have hdvd := hLm (j + 1) (by omega) (by omega)
  have hdiv : ((Lm / (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (Lm : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hpow2 : (2 : ℝ) ^ (mL - (j + 1)) * (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ mL := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hnegpow : (-1 : ℝ) ^ j * (-(w / 2)) ^ (j + 1) = -(w / 2) ^ (j + 1) := by
    rw [show -(w / 2) = (-1 : ℝ) * (w / 2) by ring, mul_pow, ← mul_assoc, ← pow_add]
    have hev : (-1 : ℝ) ^ (j + (j + 1)) = -1 := by
      rw [show j + (j + 1) = 2 * j + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hev]; ring
  rw [hnegpow, div_pow]
  have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  field_simp [hjpos]
  rw [← hdiv, ← hpow2]
  ring

private lemma ev_taylorLogPlus7 (Lm m7 P2 : ℕ) (hm7 : m7 < 65536)
    (hLm : ∀ j, 1 ≤ j → j ≤ m7 → j ∣ Lm) (w : ℝ) :
    ev (taylorLogPlus7 Lm m7 P2) w =
      ((Lm * P2 * 7 ^ m7 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range m7, (-1 : ℝ) ^ j * (w / 7) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
  rw [ev_list_eq_sum]
  simp only [taylorLogPlus7, List.length_cons, List.length_map, List.length_range,
    Finset.sum_range_succ', getD_cons_zero, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < m7 := Finset.mem_range.mp hj
  have hget : ((0 :: (List.range m7).map (fun i =>
      let j := i + 1
      let mag : ℕ := (Lm / j) * P2 * fastPow 7 (m7 - j)
      if j % 2 == 1 then (mag : ℤ) else -(mag : ℤ))).getD (j + 1) 0) =
      if (j + 1) % 2 == 1 then (((Lm / (j + 1)) * P2 * fastPow 7 (m7 - (j + 1)) : ℕ) : ℤ)
      else -(((Lm / (j + 1)) * P2 * fastPow 7 (m7 - (j + 1)) : ℕ) : ℤ) := by
    simp [List.getD_eq_getElem?_getD, hjlt]
  rw [hget, fastPow_eq (by omega)]
  have hdvd := hLm (j + 1) (by omega) (by omega)
  have hdiv : ((Lm / (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (Lm : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hpow7 : (7 : ℝ) ^ (m7 - (j + 1)) * (7 : ℝ) ^ (j + 1) = (7 : ℝ) ^ m7 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hsign : (if ((j + 1) % 2 == 1) then (1 : ℝ) else -1) = (-1 : ℝ) ^ j := by
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hmod : (r + r + 1) % 2 = 1 := by omega
      simp [← two_mul, pow_mul]
    · have hmod : (2 * r + 1 + 1) % 2 = 0 := by omega
      simp [hmod, pow_succ, pow_mul]
  have hcast : ((if ((j + 1) % 2 == 1) then (((Lm / (j + 1)) * P2 * 7 ^ (m7 - (j + 1)) : ℕ) : ℤ)
      else -(((Lm / (j + 1)) * P2 * 7 ^ (m7 - (j + 1)) : ℕ) : ℤ) : ℤ) : ℝ) =
      (if ((j + 1) % 2 == 1) then (1 : ℝ) else -1) *
        (((Lm / (j + 1)) * P2 * 7 ^ (m7 - (j + 1)) : ℕ) : ℝ) := by
    split_ifs <;> simp only [Int.cast_neg, Int.cast_natCast, neg_one_mul, one_mul]
  rw [hcast, hsign, div_pow]
  have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  field_simp [hjpos]
  rw [← hdiv, ← hpow7]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma large_band_poly_neg {R0 R1 R2 R3 : Co} {DL mL m7 skip : ℕ}
    (hm7_le : m7 ≤ mL) (hskip_le : skip ≤ m7) (hDtot : DL + mL + 1 < 65536)
    (hR0 : R0.length ≤ DL + 1) (hR1 : R1.length ≤ DL + 1)
    (hR2 : R2.length ≤ DL + 1) (hR3 : R3.length ≤ DL + 1)
    (hok : checkLargeBand R0 R1 R2 R3 DL mL m7 skip = true)
    {y : ℝ} (hy : 0 < y) :
    (Polynomial.aeval y (largeBandPoly R0 R1 R2 R3 DL mL m7 skip) : ℝ) < 0 := by
  set Lm := lcmUpTo mL
  set P2 := 2 ^ mL
  set P7 := 7 ^ m7
  set SL := Lm * P2 * P7
  set R12 := R3.map (fun c => -c)
  set gp := taylorLogPlus2 Lm mL P7
  set gm := taylorLogMinus2 Lm mL P7
  set g7 := taylorLogPlus7 Lm m7 P2
  set log2Num := log2atanhSum (pow2 152) 1 3 128 + pow2 24
  set log2SL := (SL * log2Num) / 2 ^ 152 + 1
  set M1 := listL1 R1
  set M2 := listL1 R2
  set M3 := listL1 R3
  set tailErr := (2 * SL * (M1 + M2)) / 2 ^ (mL + 1) + (2 * SL * M3) / 7 ^ (m7 + 1) + 3
  set Dtot := DL + mL
  set Lw : Polynomial ℤ := X
  set Mw : Polynomial ℤ := 1 + X
  set HR0 := homPolyD Lw Mw DL R0
  set HR12 := homPolyD Lw Mw DL R12
  set HR1 := homPolyD Lw Mw DL R1
  set HR2 := homPolyD Lw Mw DL R2
  set HR3 := homPolyD Lw Mw DL R3
  set Hgp := homPolyD Lw Mw mL gp
  set Hgm := homPolyD Lw Mw mL gm
  set Hg7 := homPolyD Lw Mw mL g7
  set Ptot : Polynomial ℤ :=
    Polynomial.C (SL : ℤ) * HR0 * Mw ^ mL +
    Polynomial.C (log2SL : ℤ) * HR12 * Mw ^ mL +
    HR1 * Hgp + HR2 * Hgm + HR3 * Hg7 +
    Polynomial.C (tailErr : ℤ) * X ^ skip * Mw ^ (Dtot - skip)
  change (Polynomial.aeval y Ptot : ℝ) < 0
  have hLw_deg : Lw.natDegree ≤ 1 := by simp [Lw]
  have hMw_deg : Mw.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hLw_l1 : l1 Lw ≤ 1 := by simp [Lw, l1_X]
  have hMw_l1 : l1 Mw ≤ 2 := by
    have h1 : (1 : Polynomial ℤ) = Polynomial.C 1 := rfl
    refine (l1_add _ _).trans ?_; rw [h1, l1_C, l1_X]; norm_num
  have hgp_len : gp.length ≤ mL + 1 := by simp [gp, taylorLogPlus2]
  have hgm_len : gm.length ≤ mL + 1 := by simp [gm, taylorLogMinus2]
  have hg7_len : g7.length ≤ mL + 1 := by simp [g7, taylorLogPlus7]; omega
  have hR12_len : R12.length ≤ DL + 1 := by simpa [R12] using hR3
  have hPtot_deg : ∀ j, skip + (Dtot - skip + 1) ≤ j → Ptot.coeff j = 0 := by
    have hR_nd : ∀ cs : Co, cs.length ≤ DL + 1 → (homPolyD Lw Mw DL cs).natDegree ≤ DL := by
      intro cs hcs
      by_contra hgt
      have hne : (homPolyD Lw Mw DL cs).coeff (homPolyD Lw Mw DL cs).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hgt
      exact hne (coeff_homPolyD_eq_zero Lw Mw hLw_deg hMw_deg hcs _ (by omega))
    have hg_nd : ∀ cs : Co, cs.length ≤ mL + 1 → (homPolyD Lw Mw mL cs).natDegree ≤ mL := by
      intro cs hcs
      by_contra hgt
      have hne : (homPolyD Lw Mw mL cs).coeff (homPolyD Lw Mw mL cs).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hgt
      exact hne (coeff_homPolyD_eq_zero Lw Mw hLw_deg hMw_deg hcs _ (by omega))
    have hMwm : (Mw ^ mL).natDegree ≤ mL := Polynomial.natDegree_pow_le.trans (by nlinarith)
    have hMwds : (Mw ^ (Dtot - skip)).natDegree ≤ Dtot - skip :=
      Polynomial.natDegree_pow_le.trans (by nlinarith)
    have hdR0 := hR_nd R0 hR0
    have hdR12 := hR_nd R12 hR12_len
    have hdR1 := hR_nd R1 hR1
    have hdR2 := hR_nd R2 hR2
    have hdR3 := hR_nd R3 hR3
    have hdgp := hg_nd gp hgp_len
    have hdgm := hg_nd gm hgm_len
    have hdg7 := hg_nd g7 hg7_len
    have h1 : (Polynomial.C (SL : ℤ) * HR0 * Mw ^ mL).natDegree ≤ Dtot :=
      Polynomial.natDegree_mul_le.trans (by
        have := (Polynomial.natDegree_C_mul_le (SL : ℤ) HR0).trans hdR0; omega)
    have h2 : (Polynomial.C (log2SL : ℤ) * HR12 * Mw ^ mL).natDegree ≤ Dtot :=
      Polynomial.natDegree_mul_le.trans (by
        have := (Polynomial.natDegree_C_mul_le (log2SL : ℤ) HR12).trans hdR12; omega)
    have h3 : (HR1 * Hgp).natDegree ≤ Dtot := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdR1 hdgp)
    have h4 : (HR2 * Hgm).natDegree ≤ Dtot := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdR2 hdgm)
    have h5 : (HR3 * Hg7).natDegree ≤ Dtot := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdR3 hdg7)
    have h6 : (Polynomial.C (tailErr : ℤ) * X ^ skip * Mw ^ (Dtot - skip)).natDegree ≤ Dtot :=
      Polynomial.natDegree_mul_le.trans (by
        have h6a : (Polynomial.C (tailErr : ℤ) * (X : Polynomial ℤ) ^ skip).natDegree ≤ skip :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        omega)
    have hnd : Ptot.natDegree ≤ Dtot := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h6)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h5)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h4)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h3)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    intro j hj
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  set l1Tot := SL * l1HomD 1 2 DL R0 * 2 ^ mL + log2SL * l1HomD 1 2 DL R12 * 2 ^ mL +
    l1HomD 1 2 DL R1 * l1HomD 1 2 mL gp + l1HomD 1 2 DL R2 * l1HomD 1 2 mL gm +
    l1HomD 1 2 DL R3 * l1HomD 1 2 mL g7 + tailErr * 2 ^ (Dtot - skip)
  have hPtot_l1 : l1 Ptot ≤ l1Tot := by
    have h0 := l1_homPolyD_le Lw Mw (D := DL) (by omega) hLw_l1 hMw_l1 R0
    have h12 := l1_homPolyD_le Lw Mw (D := DL) (by omega) hLw_l1 hMw_l1 R12
    have h1 := l1_homPolyD_le Lw Mw (D := DL) (by omega) hLw_l1 hMw_l1 R1
    have h2 := l1_homPolyD_le Lw Mw (D := DL) (by omega) hLw_l1 hMw_l1 R2
    have h3 := l1_homPolyD_le Lw Mw (D := DL) (by omega) hLw_l1 hMw_l1 R3
    have hgp' := l1_homPolyD_le Lw Mw (D := mL) (by omega) hLw_l1 hMw_l1 gp
    have hgm' := l1_homPolyD_le Lw Mw (D := mL) (by omega) hLw_l1 hMw_l1 gm
    have hg7' := l1_homPolyD_le Lw Mw (D := mL) (by omega) hLw_l1 hMw_l1 g7
    have hMwm : l1 (Mw ^ mL) ≤ 2 ^ mL := (l1_pow Mw mL).trans (Nat.pow_le_pow_left hMw_l1 mL)
    have hMwds : l1 (Mw ^ (Dtot - skip)) ≤ 2 ^ (Dtot - skip) :=
      (l1_pow Mw _).trans (Nat.pow_le_pow_left hMw_l1 _)
    have hXskip : l1 ((X : Polynomial ℤ) ^ skip) ≤ 1 := by
      simpa [l1_X] using l1_pow (X : Polynomial ℤ) skip
    have ht0 : l1 (Polynomial.C (SL : ℤ) * HR0 * Mw ^ mL) ≤ SL * l1HomD 1 2 DL R0 * 2 ^ mL :=
      (l1_mul _ _).trans (Nat.mul_le_mul ((l1_C_nat_mul SL HR0).trans (Nat.mul_le_mul_left SL h0)) hMwm)
    have ht12 : l1 (Polynomial.C (log2SL : ℤ) * HR12 * Mw ^ mL) ≤ log2SL * l1HomD 1 2 DL R12 * 2 ^ mL :=
      (l1_mul _ _).trans (Nat.mul_le_mul ((l1_C_nat_mul log2SL HR12).trans (Nat.mul_le_mul_left log2SL h12)) hMwm)
    have ht1 := (l1_mul HR1 Hgp).trans (Nat.mul_le_mul h1 hgp')
    have ht2 := (l1_mul HR2 Hgm).trans (Nat.mul_le_mul h2 hgm')
    have ht3 := (l1_mul HR3 Hg7).trans (Nat.mul_le_mul h3 hg7')
    have hte : l1 (Polynomial.C (tailErr : ℤ) * X ^ skip * Mw ^ (Dtot - skip)) ≤ tailErr * 2 ^ (Dtot - skip) := by
      refine (l1_mul _ _).trans (Nat.mul_le_mul ?_ hMwds)
      refine (l1_C_nat_mul tailErr _).trans ?_
      simpa using Nat.mul_le_mul_left tailErr hXskip
    have ha1 := l1_add (Polynomial.C (SL : ℤ) * HR0 * Mw ^ mL) (Polynomial.C (log2SL : ℤ) * HR12 * Mw ^ mL)
    have ha2 := l1_add (Polynomial.C (SL : ℤ) * HR0 * Mw ^ mL + Polynomial.C (log2SL : ℤ) * HR12 * Mw ^ mL) (HR1 * Hgp)
    have ha3 := l1_add (Polynomial.C (SL : ℤ) * HR0 * Mw ^ mL + Polynomial.C (log2SL : ℤ) * HR12 * Mw ^ mL + HR1 * Hgp) (HR2 * Hgm)
    have ha4 := l1_add (Polynomial.C (SL : ℤ) * HR0 * Mw ^ mL + Polynomial.C (log2SL : ℤ) * HR12 * Mw ^ mL + HR1 * Hgp + HR2 * Hgm) (HR3 * Hg7)
    have ha5 := l1_add (Polynomial.C (SL : ℤ) * HR0 * Mw ^ mL + Polynomial.C (log2SL : ℤ) * HR12 * Mw ^ mL + HR1 * Hgp + HR2 * Hgm + HR3 * Hg7)
      (Polynomial.C (tailErr : ℤ) * X ^ skip * Mw ^ (Dtot - skip))
    exact ha5.trans (Nat.add_le_add (ha4.trans (Nat.add_le_add (ha3.trans
      (Nat.add_le_add (ha2.trans (Nat.add_le_add (ha1.trans (Nat.add_le_add ht0 ht12)) ht1)) ht2)) ht3)) hte)
  set bits := Nat.log2 l1Tot + 3
  have hb2 : 2 ≤ bits := by omega
  have hl1_lt_half : l1Tot < 2 ^ (bits - 1) := by
    have heq : bits - 1 = Nat.log2 l1Tot + 2 := by omega
    rw [heq]; exact lt_two_pow_log2_add_two l1Tot
  set B := 2 ^ bits
  have hLw_ev : Lw.eval (B : ℤ) = (B : ℤ) := by simp [Lw]
  have hMw_ev : Mw.eval (B : ℤ) = ((1 + B : ℕ) : ℤ) := by simp [Mw]
  have hfp7 : fastPow 7 m7 = 7 ^ m7 := fastPow_eq (by omega)
  have hfp71 : fastPow 7 (m7 + 1) = 7 ^ (m7 + 1) := fastPow_eq (by omega)
  have hok' : vanishAndAllNegLand bits skip (Dtot - skip + 1)
      (SL * (evalHomD B (1 + B) DL R0).1 * fastPow (1 + B) mL +
        log2SL * (evalHomD B (1 + B) DL R12).1 * fastPow (1 + B) mL +
        ((evalHomD B (1 + B) DL R1).1 * (evalHomD B (1 + B) mL gp).1 +
          (evalHomD B (1 + B) DL R1).2 * (evalHomD B (1 + B) mL gp).2) +
        ((evalHomD B (1 + B) DL R2).1 * (evalHomD B (1 + B) mL gm).1 +
          (evalHomD B (1 + B) DL R2).2 * (evalHomD B (1 + B) mL gm).2) +
        ((evalHomD B (1 + B) DL R3).1 * (evalHomD B (1 + B) mL g7).1 +
          (evalHomD B (1 + B) DL R3).2 * (evalHomD B (1 + B) mL g7).2) +
        tailErr * 2 ^ (skip * bits) * fastPow (1 + B) (Dtot - skip))
      (SL * (evalHomD B (1 + B) DL R0).2 * fastPow (1 + B) mL +
        log2SL * (evalHomD B (1 + B) DL R12).2 * fastPow (1 + B) mL +
        ((evalHomD B (1 + B) DL R1).1 * (evalHomD B (1 + B) mL gp).2 +
          (evalHomD B (1 + B) DL R1).2 * (evalHomD B (1 + B) mL gp).1) +
        ((evalHomD B (1 + B) DL R2).1 * (evalHomD B (1 + B) mL gm).2 +
          (evalHomD B (1 + B) DL R2).2 * (evalHomD B (1 + B) mL gm).1) +
        ((evalHomD B (1 + B) DL R3).1 * (evalHomD B (1 + B) mL g7).2 +
          (evalHomD B (1 + B) DL R3).2 * (evalHomD B (1 + B) mL g7).1)) = true := by
    unfold checkLargeBand at hok
    simp only [pow2_eq, hfp7, hfp71] at hok
    have hn : log2atanhSum (2^152) 1 3 128 + 2^24 = log2Num := by
      unfold log2Num; rw [pow2_eq, pow2_eq]
    simp only [hn] at hok
    exact hok
  have heval_tot :
      ((SL * (evalHomD B (1 + B) DL R0).1 * fastPow (1 + B) mL +
        log2SL * (evalHomD B (1 + B) DL R12).1 * fastPow (1 + B) mL +
        ((evalHomD B (1 + B) DL R1).1 * (evalHomD B (1 + B) mL gp).1 +
          (evalHomD B (1 + B) DL R1).2 * (evalHomD B (1 + B) mL gp).2) +
        ((evalHomD B (1 + B) DL R2).1 * (evalHomD B (1 + B) mL gm).1 +
          (evalHomD B (1 + B) DL R2).2 * (evalHomD B (1 + B) mL gm).2) +
        ((evalHomD B (1 + B) DL R3).1 * (evalHomD B (1 + B) mL g7).1 +
          (evalHomD B (1 + B) DL R3).2 * (evalHomD B (1 + B) mL g7).2) +
        tailErr * 2 ^ (skip * bits) * fastPow (1 + B) (Dtot - skip) : ℕ) : ℤ) -
      ((SL * (evalHomD B (1 + B) DL R0).2 * fastPow (1 + B) mL +
        log2SL * (evalHomD B (1 + B) DL R12).2 * fastPow (1 + B) mL +
        ((evalHomD B (1 + B) DL R1).1 * (evalHomD B (1 + B) mL gp).2 +
          (evalHomD B (1 + B) DL R1).2 * (evalHomD B (1 + B) mL gp).1) +
        ((evalHomD B (1 + B) DL R2).1 * (evalHomD B (1 + B) mL gm).2 +
          (evalHomD B (1 + B) DL R2).2 * (evalHomD B (1 + B) mL gm).1) +
        ((evalHomD B (1 + B) DL R3).1 * (evalHomD B (1 + B) mL g7).2 +
          (evalHomD B (1 + B) DL R3).2 * (evalHomD B (1 + B) mL g7).1) : ℕ) : ℤ) =
      Ptot.eval (B : ℤ) := by
    have hr0 := evalHomD_spec Lw Mw B B (1 + B) DL (by omega) hLw_ev hMw_ev R0
    have hr12 := evalHomD_spec Lw Mw B B (1 + B) DL (by omega) hLw_ev hMw_ev R12
    have hr1 := evalHomD_spec Lw Mw B B (1 + B) DL (by omega) hLw_ev hMw_ev R1
    have hr2 := evalHomD_spec Lw Mw B B (1 + B) DL (by omega) hLw_ev hMw_ev R2
    have hr3 := evalHomD_spec Lw Mw B B (1 + B) DL (by omega) hLw_ev hMw_ev R3
    have hgp_e := evalHomD_spec Lw Mw B B (1 + B) mL (by omega) hLw_ev hMw_ev gp
    have hgm_e := evalHomD_spec Lw Mw B B (1 + B) mL (by omega) hLw_ev hMw_ev gm
    have hg7_e := evalHomD_spec Lw Mw B B (1 + B) mL (by omega) hLw_ev hMw_ev g7
    rw [fastPow_eq (by omega), fastPow_eq (by omega)]
    simp only [Ptot, eval_add, eval_mul, eval_C, eval_pow, eval_X, hMw_ev]
    rw [← hr0, ← hr12, ← hr1, ← hr2, ← hr3, ← hgp_e, ← hgm_e, ← hg7_e]
    have hBsk : (2 : ℤ) ^ (skip * bits) = (B : ℤ) ^ skip := by
      dsimp only [B]; rw [mul_comm, pow_mul]; push_cast; rfl
    push_cast
    rw [hBsk]
    ring
  have hvan_neg := vanish_and_allNeg_of_land hb2 (by omega) hPtot_deg
    (fun j => lt_of_le_of_lt ((coeff_natAbs_le_l1 Ptot j).trans hPtot_l1) hl1_lt_half)
    heval_tot hok'
  exact aeval_nonpos_of_vanish_and_neg (by omega) hPtot_deg hvan_neg.1 hvan_neg.2 hy

set_option maxHeartbeats 2000000 in
/-- Full large-slope theorem on `w = 1/x ∈ (0, 1]`. -/
theorem large_band_neg
    (htaylor : ∀ (n : ℕ) (u : ℝ), |u| ≤ 1 / 2 →
      |Real.log (1 + u) - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)| ≤
        2 * |u| ^ (n + 1))
    (hlog2 : Real.log 2 ≤
      ((log2atanhSum (pow2 152) 1 3 128 + pow2 24 : ℕ) : ℝ) / (2 : ℝ) ^ 152)
    {R0 R1 R2 R3 : Co} {DL mL m7 skip : ℕ}
    (hm7_le : m7 ≤ mL) (hskip_le : skip ≤ m7) (hDtot : DL + mL + 1 < 65536)
    (hR0 : R0.length ≤ DL + 1) (hR1 : R1.length ≤ DL + 1)
    (hR2 : R2.length ≤ DL + 1) (hR3 : R3.length ≤ DL + 1)
    (hsum0 : ∀ w : ℝ, ev R1 w + ev R2 w + ev R3 w = 0)
    (hR3_nonpos : ∀ w ∈ Set.Ioc (0 : ℝ) 1, ev R3 w ≤ 0)
    (hok : checkLargeBand R0 R1 R2 R3 DL mL m7 skip = true) :
    ∀ w ∈ Set.Ioc (0 : ℝ) 1,
      ev R0 w + ev R1 w * Real.log (2 + w) + ev R2 w * Real.log (2 - w) +
        ev R3 w * Real.log (7 + w) - ev R3 w * Real.log 7 ≤ 0 := by
  have hopen : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      ev R0 w + ev R1 w * Real.log (2 + w) + ev R2 w * Real.log (2 - w) +
        ev R3 w * Real.log (7 + w) - ev R3 w * Real.log 7 ≤ 0 := by
    set Lm := lcmUpTo mL
    set P2 := 2 ^ mL
    set P7 := 7 ^ m7
    set SL := Lm * P2 * P7
    have hSL_pos : 0 < SL := by
      have := lcmUpTo_pos mL
      positivity
    set R12 := R3.map (fun c => -c)
    set gp := taylorLogPlus2 Lm mL P7
    set gm := taylorLogMinus2 Lm mL P7
    set g7 := taylorLogPlus7 Lm m7 P2
    set log2Num := log2atanhSum (pow2 152) 1 3 128 + pow2 24
    set log2SL := (SL * log2Num) / 2 ^ 152 + 1
    set M1 := listL1 R1
    set M2 := listL1 R2
    set M3 := listL1 R3
    set tailErr := (2 * SL * (M1 + M2)) / 2 ^ (mL + 1) + (2 * SL * M3) / 7 ^ (m7 + 1) + 3
    set Dtot := DL + mL
    let Lw : Polynomial ℤ := X
    let Mw : Polynomial ℤ := 1 + X
    have hgp_len : gp.length ≤ mL + 1 := by simp [gp, taylorLogPlus2]
    have hgm_len : gm.length ≤ mL + 1 := by simp [gm, taylorLogMinus2]
    have hg7_len : g7.length ≤ mL + 1 := by simp [g7, taylorLogPlus7]; omega
    have hR12_len : R12.length ≤ DL + 1 := by simpa [R12] using hR3
    intro w ⟨hw0, hw1⟩
    set y : ℝ := w / (1 - w)
    have hy0 : 0 < y := div_pos hw0 (by linarith)
    have h1y_pos : 0 < 1 + y := by linarith
    have hw_eq : y / (1 + y) = w := by
      dsimp only [y]; field_simp [(sub_pos.mpr hw1).ne']; ring
    have hP_lt := large_band_poly_neg hm7_le hskip_le hDtot hR0 hR1 hR2 hR3 hok hy0
    have hLw_y : (Polynomial.aeval y Lw : ℝ) = y := by simp [Lw]
    have hMw_y : (Polynomial.aeval y Mw : ℝ) = 1 + y := by simp [Mw]
    have hH_y : ∀ (cs : Co) (deg : ℕ), cs.length ≤ deg + 1 →
        (Polynomial.aeval y (homPolyD Lw Mw deg cs) : ℝ) = (1 + y) ^ deg * ev cs w := by
      intro cs deg hcs
      rw [aeval_homPolyD Lw Mw y (by rw [hMw_y]; exact h1y_pos.ne') hcs, hLw_y, hMw_y, hw_eq]
    have hPexp : (Polynomial.aeval y (largeBandPoly R0 R1 R2 R3 DL mL m7 skip) : ℝ) =
        (1 + y) ^ Dtot * ((SL : ℝ) * ev R0 w + (log2SL : ℝ) * ev R12 w +
          ev R1 w * ev gp w + ev R2 w * ev gm w + ev R3 w * ev g7 w +
          (tailErr : ℝ) * w ^ skip) := by
      change (aeval y (C (SL : ℤ) * homPolyD Lw Mw DL R0 * Mw ^ mL +
        C (log2SL : ℤ) * homPolyD Lw Mw DL R12 * Mw ^ mL +
        homPolyD Lw Mw DL R1 * homPolyD Lw Mw mL gp +
        homPolyD Lw Mw DL R2 * homPolyD Lw Mw mL gm +
        homPolyD Lw Mw DL R3 * homPolyD Lw Mw mL g7 +
        C (tailErr : ℤ) * X ^ skip * Mw ^ (Dtot - skip)) : ℝ) = _
      have hc : ∀ n : ℕ, (aeval y (C (n : ℤ)) : ℝ) = n := by intro n; simp
      simp only [map_add, map_mul, map_pow, hc, Polynomial.aeval_X, hMw_y]
      rw [hH_y R0 DL hR0, hH_y R12 DL hR12_len, hH_y R1 DL hR1, hH_y R2 DL hR2, hH_y R3 DL hR3,
        hH_y gp mL hgp_len, hH_y gm mL hgm_len, hH_y g7 mL hg7_len]
      have hyw : y ^ skip * (1 + y) ^ (Dtot - skip) = (1 + y) ^ Dtot * w ^ skip := by
        have hexp : skip + (Dtot - skip) = Dtot := by omega
        have hyeq : y = w * (1 + y) := (div_eq_iff h1y_pos.ne').mp hw_eq
        calc
          _ = (w * (1+y)) ^ skip * (1+y) ^ (Dtot - skip) := by conv => lhs; lhs; lhs; rw [hyeq]
          _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, hexp, mul_comm]
      rw [mul_assoc (tailErr : ℝ), hyw]
      simp only [Dtot, pow_add]
      ring
    have hinner_neg : (SL : ℝ) * ev R0 w + (log2SL : ℝ) * ev R12 w +
        ev R1 w * ev gp w + ev R2 w * ev gm w + ev R3 w * ev g7 w +
        (tailErr : ℝ) * w ^ skip < 0 := by
      have hpos : (0 : ℝ) < (1 + y) ^ Dtot := pow_pos h1y_pos Dtot
      rw [hPexp] at hP_lt
      exact (mul_neg_iff.mp hP_lt).resolve_right (fun h => not_lt.mpr hpos.le h.1) |>.2
    have hlog_id :
        ev R0 w + ev R1 w * Real.log (2 + w) + ev R2 w * Real.log (2 - w) +
          ev R3 w * Real.log (7 + w) - ev R3 w * Real.log 7 =
        ev R0 w + ev R12 w * Real.log 2 +
          ev R1 w * Real.log (1 + w / 2) + ev R2 w * Real.log (1 + -(w / 2)) +
          ev R3 w * Real.log (1 + w / 7) := by
      have h2p : Real.log (2 + w) = Real.log 2 + Real.log (1 + w / 2) := by
        rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
      have h2m : Real.log (2 - w) = Real.log 2 + Real.log (1 + -(w / 2)) := by
        rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
      have h7p : Real.log (7 + w) - Real.log 7 = Real.log (1 + w / 7) := by
        rw [← Real.log_div (by linarith) (by norm_num)]; congr 1; ring
      have hR12_eq : ev R12 w = ev R1 w + ev R2 w := by
        rw [ev_map_neg]; linarith [hsum0 w]
      rw [h2p, h2m, hR12_eq]
      linear_combination ev R3 w * h7p
    have hlog2SL : (SL : ℝ) * Real.log 2 ≤ (log2SL : ℝ) := by
      have h1 : (SL : ℝ) * Real.log 2 ≤ ((SL * log2Num : ℕ) : ℝ) / (2 : ℝ) ^ 152 := by
        have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ SL)
        rw [Nat.cast_mul SL log2Num, mul_div_assoc]; exact this
      have h2 : ((SL * log2Num : ℕ) : ℝ) / (2 : ℝ) ^ 152 ≤ (log2SL : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : SL * log2Num < ((SL * log2Num) / 2 ^ 152 + 1) * 2 ^ 152 := by
          have hd := Nat.div_add_mod (SL * log2Num) (2 ^ 152)
          have hm := Nat.mod_lt (SL * log2Num) (by positivity : 0 < 2 ^ 152)
          nlinarith only [hd, hm]
        exact_mod_cast hlt.le
      exact h1.trans h2
    have hR12_nn : 0 ≤ ev R12 w := by
      rw [ev_map_neg]; linarith [hR3_nonpos w ⟨hw0, hw1.le⟩]
    have hterm_log2 : (SL : ℝ) * (ev R12 w * Real.log 2) ≤ (log2SL : ℝ) * ev R12 w := by
      have := mul_le_mul_of_nonneg_right hlog2SL hR12_nn
      linarith
    have hSL_eq1 : (SL : ℝ) = ((Lm * 2 ^ mL * P7 : ℕ) : ℝ) := rfl
    have hSL_eq2 : (SL : ℝ) = ((Lm * P2 * 7 ^ m7 : ℕ) : ℝ) := rfl
    have hLm_dvd : ∀ j, 1 ≤ j → j ≤ mL → j ∣ Lm := fun j h1 h2 => dvd_lcmUpTo h1 h2
    have hLm_dvd7 : ∀ j, 1 ≤ j → j ≤ m7 → j ∣ Lm := fun j h1 h2 => dvd_lcmUpTo h1 (by omega)
    have herr_p : (SL : ℝ) * (ev R1 w * Real.log (1 + w / 2)) - ev R1 w * ev gp w ≤
        (2 * (SL : ℝ) * (M1 : ℝ) / (2 : ℝ) ^ (mL + 1)) * w ^ skip := by
      rw [ev_taylorLogPlus2 Lm mL P7 hLm_dvd w, ← hSL_eq1]
      have ht := htaylor mL (w / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hM1 := abs_ev_le_listL1 R1 hw0.le hw1.le
      have hw_pow : (w / 2) ^ (mL + 1) ≤ w ^ skip / (2 : ℝ) ^ (mL + 1) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_of_le_one hw0.le hw1.le (by omega)) (by positivity)
      calc (SL : ℝ) * (ev R1 w * Real.log (1 + w / 2)) -
            ev R1 w * ((SL : ℝ) * ∑ j ∈ Finset.range mL, (-1 : ℝ) ^ j * (w / 2) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
          = (SL : ℝ) * ev R1 w * (Real.log (1 + w / 2) -
              ∑ j ∈ Finset.range mL, (-1 : ℝ) ^ j * (w / 2) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by ring
        _ ≤ |(SL : ℝ) * ev R1 w * _| := le_abs_self _
        _ ≤ (SL : ℝ) * (M1 : ℝ) * (2 * |w / 2| ^ (mL + 1)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          gcongr
        _ = 2 * (SL : ℝ) * (M1 : ℝ) * (w / 2) ^ (mL + 1) := by
              rw [abs_of_nonneg (by linarith)]; ring
        _ ≤ 2 * (SL : ℝ) * (M1 : ℝ) * (w ^ skip / (2 : ℝ) ^ (mL + 1)) :=
              mul_le_mul_of_nonneg_left hw_pow (by positivity)
        _ = (2 * (SL : ℝ) * (M1 : ℝ) / (2 : ℝ) ^ (mL + 1)) * w ^ skip := by ring
    have herr_m : (SL : ℝ) * (ev R2 w * Real.log (1 + -(w / 2))) - ev R2 w * ev gm w ≤
        (2 * (SL : ℝ) * (M2 : ℝ) / (2 : ℝ) ^ (mL + 1)) * w ^ skip := by
      rw [ev_taylorLogMinus2 Lm mL P7 hLm_dvd w, ← hSL_eq1]
      have ht := htaylor mL (-(w / 2)) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
      have hM2 := abs_ev_le_listL1 R2 hw0.le hw1.le
      have hw_pow : (w / 2) ^ (mL + 1) ≤ w ^ skip / (2 : ℝ) ^ (mL + 1) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_of_le_one hw0.le hw1.le (by omega)) (by positivity)
      calc (SL : ℝ) * (ev R2 w * Real.log (1 + -(w / 2))) -
            ev R2 w * ((SL : ℝ) * ∑ j ∈ Finset.range mL, (-1 : ℝ) ^ j * (-(w / 2)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
          = (SL : ℝ) * ev R2 w * (Real.log (1 + -(w / 2)) -
              ∑ j ∈ Finset.range mL, (-1 : ℝ) ^ j * (-(w / 2)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by ring
        _ ≤ |(SL : ℝ) * ev R2 w * _| := le_abs_self _
        _ ≤ (SL : ℝ) * (M2 : ℝ) * (2 * |-(w / 2)| ^ (mL + 1)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          gcongr
        _ = 2 * (SL : ℝ) * (M2 : ℝ) * (w / 2) ^ (mL + 1) := by
              rw [abs_neg, abs_of_nonneg (by linarith)]; ring
        _ ≤ 2 * (SL : ℝ) * (M2 : ℝ) * (w ^ skip / (2 : ℝ) ^ (mL + 1)) :=
              mul_le_mul_of_nonneg_left hw_pow (by positivity)
        _ = (2 * (SL : ℝ) * (M2 : ℝ) / (2 : ℝ) ^ (mL + 1)) * w ^ skip := by ring
    have herr_7 : (SL : ℝ) * (ev R3 w * Real.log (1 + w / 7)) - ev R3 w * ev g7 w ≤
        (2 * (SL : ℝ) * (M3 : ℝ) / (7 : ℝ) ^ (m7 + 1)) * w ^ skip := by
      rw [ev_taylorLogPlus7 Lm m7 P2 (by omega) hLm_dvd7 w, ← hSL_eq2]
      have ht := htaylor m7 (w / 7) (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hM3 := abs_ev_le_listL1 R3 hw0.le hw1.le
      have hw_pow : (w / 7) ^ (m7 + 1) ≤ w ^ skip / (7 : ℝ) ^ (m7 + 1) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_of_le_one hw0.le hw1.le (by omega)) (by positivity)
      calc (SL : ℝ) * (ev R3 w * Real.log (1 + w / 7)) -
            ev R3 w * ((SL : ℝ) * ∑ j ∈ Finset.range m7, (-1 : ℝ) ^ j * (w / 7) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
          = (SL : ℝ) * ev R3 w * (Real.log (1 + w / 7) -
              ∑ j ∈ Finset.range m7, (-1 : ℝ) ^ j * (w / 7) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by ring
        _ ≤ |(SL : ℝ) * ev R3 w * _| := le_abs_self _
        _ ≤ (SL : ℝ) * (M3 : ℝ) * (2 * |w / 7| ^ (m7 + 1)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          gcongr
        _ = 2 * (SL : ℝ) * (M3 : ℝ) * (w / 7) ^ (m7 + 1) := by
              rw [abs_of_nonneg (by linarith)]; ring
        _ ≤ 2 * (SL : ℝ) * (M3 : ℝ) * (w ^ skip / (7 : ℝ) ^ (m7 + 1)) :=
              mul_le_mul_of_nonneg_left hw_pow (by positivity)
        _ = (2 * (SL : ℝ) * (M3 : ℝ) / (7 : ℝ) ^ (m7 + 1)) * w ^ skip := by ring
    have htail_le : 2 * (SL : ℝ) * (M1 : ℝ) / (2 : ℝ) ^ (mL + 1) +
        2 * (SL : ℝ) * (M2 : ℝ) / (2 : ℝ) ^ (mL + 1) +
        2 * (SL : ℝ) * (M3 : ℝ) / (7 : ℝ) ^ (m7 + 1) ≤ (tailErr : ℝ) := by
      have h1 : (2 * SL * (M1 + M2) : ℝ) / (2 : ℝ) ^ (mL + 1) ≤
          ((2 * SL * (M1 + M2)) / 2 ^ (mL + 1) : ℕ) + 1 := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : 2 * SL * (M1 + M2) < ((2 * SL * (M1 + M2)) / 2 ^ (mL + 1) + 1) * 2 ^ (mL + 1) := by
          have hd := Nat.div_add_mod (2 * SL * (M1 + M2)) (2 ^ (mL + 1))
          have hm := Nat.mod_lt (2 * SL * (M1 + M2)) (by positivity : 0 < 2 ^ (mL + 1))
          nlinarith only [hd, hm]
        exact_mod_cast hlt.le
      have h2 : (2 * SL * M3 : ℝ) / (7 : ℝ) ^ (m7 + 1) ≤
          ((2 * SL * M3) / 7 ^ (m7 + 1) : ℕ) + 1 := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : 2 * SL * M3 < ((2 * SL * M3) / 7 ^ (m7 + 1) + 1) * 7 ^ (m7 + 1) := by
          have hd := Nat.div_add_mod (2 * SL * M3) (7 ^ (m7 + 1))
          have hm := Nat.mod_lt (2 * SL * M3) (by positivity : 0 < 7 ^ (m7 + 1))
          nlinarith only [hd, hm]
        exact_mod_cast hlt.le
      have h3 : 2 * (SL : ℝ) * (M1 : ℝ) / (2 : ℝ) ^ (mL + 1) +
          2 * (SL : ℝ) * (M2 : ℝ) / (2 : ℝ) ^ (mL + 1) =
          (2 * SL * (M1 + M2) : ℝ) / (2 : ℝ) ^ (mL + 1) := by ring
      simp only [tailErr]
      push_cast
      linarith
    have htail_w := mul_le_mul_of_nonneg_right htail_le (pow_nonneg hw0.le skip)
    rw [hlog_id]
    have hSL_mul : (SL : ℝ) * (ev R0 w + ev R12 w * Real.log 2 +
        ev R1 w * Real.log (1 + w / 2) + ev R2 w * Real.log (1 + -(w / 2)) +
        ev R3 w * Real.log (1 + w / 7)) < 0 := by
      linarith only [hinner_neg, hterm_log2, herr_p, herr_m, herr_7, htail_w]
    have hSLR : (0 : ℝ) < SL := by exact_mod_cast hSL_pos
    exact (neg_of_mul_neg_right hSL_mul hSLR.le).le
  intro w ⟨hw0, hw1⟩
  by_cases hw_lt : w < 1
  · exact hopen w ⟨hw0, hw_lt⟩
  · have hw_eq1 : w = 1 := le_antisymm hw1 (not_lt.mp hw_lt)
    subst hw_eq1
    have hcont_ev : ∀ cs : Co, Continuous (ev cs) := by
      intro cs; induction cs with
      | nil => exact continuous_const
      | cons a p ih => exact continuous_const.add (continuous_id.mul ih)
    let F : ℝ → ℝ := fun u => ev R0 u + ev R1 u * Real.log (2 + u) + ev R2 u * Real.log (2 - u) +
      ev R3 u * Real.log (7 + u) - ev R3 u * Real.log 7
    have hF_cont : ContinuousAt F 1 := by
      refine (((((hcont_ev R0).continuousAt).add
        (((hcont_ev R1).continuousAt).mul
          ((Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)))).add
        (((hcont_ev R2).continuousAt).mul
          ((Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuousAt_id)))).add
        (((hcont_ev R3).continuousAt).mul
          ((Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)))).sub
        (((hcont_ev R3).continuousAt).mul continuousAt_const)
    have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine le_of_tendsto (hF_cont.tendsto.comp hseq) (Filter.Eventually.of_forall fun n => ?_)
    have hn0 : (0 : ℝ) < (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hn1 : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    exact hopen _ ⟨hn0, hn1⟩


end KroneckerBand

namespace LInt
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem dims_aux :
    gP.length = 93 ∧ hP.length = 93 ∧ gM.length = 93 ∧ hM.length = 93 ∧
    L0.length = 164 ∧ L1.length = 164 ∧ L2.length = 164 ∧ L3.length = 107 := by
  decide +kernel

theorem dims : Dimensions :=
  ⟨dims_aux.1,dims_aux.2.1,dims_aux.2.2.1,dims_aux.2.2.2.1,
   dims_aux.2.2.2.2.1,dims_aux.2.2.2.2.2.1,dims_aux.2.2.2.2.2.2.1,dims_aux.2.2.2.2.2.2.2⟩
end LInt

namespace KroneckerBand
open LInt LInt.Ref LogCert
def plan (k : ℕ) := if k = 1 then 256 else if k = 2 then 200 else if k = 3 then 128 else if k = 4 then 80 else 48

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem testSmall :
    checkAllSmallBands Ref.A0 Ref.A1 Ref.A2 Ref.A3 Ref.A4 128 16 64 plan = true := by
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32000 in
theorem testLarge :
    checkLargeBand Ref.R0 Ref.R1 Ref.R2 Ref.R3 163 220 110 57 = true := by
  decide +kernel
end KroneckerBand

namespace LInt
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32000 in
theorem matchLists : MatchedA ∧ MatchedR := by
  constructor
  · unfold MatchedA
    decide +kernel
  · unfold MatchedR
    decide +kernel
end LInt


namespace KroneckerBand
open LInt
set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
theorem small_certified
    (hk : checkAllSmallBands Ref.A0 Ref.A1 Ref.A2 Ref.A3 Ref.A4 128 16 64 plan = true) :
    ∀ x ∈ Set.Ioo (0:ℝ) 1, smallRef x ≤ 0 := by
  refine small_bands_neg LogCert.logpoly_bound (D := 128) (K := 16) (mTiny := 64)
    (mDyadic := plan) (A0 := Ref.A0) (A1 := Ref.A1) (A2 := Ref.A2)
    (A3 := Ref.A3) (A4 := Ref.A4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  intro k _ _
  unfold plan
  split_ifs <;> decide

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
theorem large_certified
    (hk : checkLargeBand Ref.R0 Ref.R1 Ref.R2 Ref.R3 163 220 110 57 = true)
    (hs : ∀ w ∈ Set.Ioc (0:ℝ) 1, ev Ref.R3 w ≤ 0) :
    ∀ w ∈ Set.Ioc (0:ℝ) 1, largeRef w ≤ 0 := by
  have ht (n : ℕ) (u : ℝ) (hu : |u| ≤ 1 / 2) :
      |Real.log (1 + u) - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * u ^ (j + 1) / ((j + 1 : ℕ) : ℝ)| ≤
        2 * |u| ^ (n + 1) := by
    simpa only [LyapLogs.series,Nat.cast_add,Nat.cast_one] using LyapLogs.taylor_log n u hu
  have ho := LogCert.log2_upper 128 (by decide) (by decide)
  rw [show (128:ℕ)+24 = 152 from rfl] at ho
  exact large_band_neg ht ho
    (DL := 163) (mL := 220) (m7 := 110) (skip := 57)
    (R0 := Ref.R0) (R1 := Ref.R1) (R2 := Ref.R2) (R3 := Ref.R3)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ref_cancel hs hk
end KroneckerBand

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344388.main) := by
  apply LyapPotential.disproof_of_certificate
  exact LInt.signs_to_full LInt.dims LInt.matchLists.1 LInt.matchLists.2
    (KroneckerBand.small_certified KroneckerBand.testSmall)
    (KroneckerBand.large_certified KroneckerBand.testLarge)
