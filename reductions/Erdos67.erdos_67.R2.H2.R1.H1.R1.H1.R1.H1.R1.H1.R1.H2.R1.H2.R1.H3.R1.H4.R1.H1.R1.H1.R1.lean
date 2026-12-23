import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

open Finset Real
open scoped ArithmeticFunction.vonMangoldt Classical

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1`
(Medium-frequency prime-cosine sum lower bound, `(log X)^(1/16) / 2 ≤ |α| ≤ (log X)^20`)

Using `1 - |cos(θ)| ≥ (1 - cos(2 θ)) / 4` and Abel summation on `Λ(n) = 1 + (E(n) - E(n - 1))`,
we reduce to:
1. (`H1`) Classical de la Vallée Poussin PNT `|ψ(x) - x| ≤ C * x / (log x)^45`.
2. (`H2`) Mertens second theorem and prime-power `Λ` bound (proved elementary in `H2.lean`).
-/

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-- Classical de la Vallée Poussin Prime Number Theorem with polynomial-log error term:
`|∑_{n ≤ x} Λ(n) - x| ≤ C * x / (log x)^45` for all `x ≥ 3`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n - x| ≤ C * x / Real.log x ^ (45 : ℕ)

/-- Mertens second theorem and prime-power von Mangoldt bound. -/
def H2 : Prop :=
  (∀ a b : ℕ, 2 ≤ a → a ≤ b →
    |∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤ 160 / Real.log (a : ℝ)) ∧
  (∀ N : ℕ, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n / (n : ℝ) ≤ 40)

lemma one_sub_abs_cos_ge (θ : ℝ) :
    (1 - Real.cos (2 * θ)) / 4 ≤ 1 - |Real.cos θ| := by
  have h1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have h2 : 0 ≤ |Real.cos θ| := abs_nonneg _
  have h3 : (1 - |Real.cos θ|) * (1 + |Real.cos θ|) = 1 - Real.cos θ ^ 2 := by
    rw [← sq_abs (Real.cos θ)]; ring
  have h4 : 1 - Real.cos θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    have := Real.cos_two_mul θ; linarith
  nlinarith

lemma deriv_cos_log_div (α : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun x : ℝ => Real.cos (α * Real.log x) / (x * Real.log x))
      ((-α * Real.sin (α * Real.log t) * Real.log t - Real.cos (α * Real.log t) * (Real.log t + 1)) /
        (t ^ 2 * Real.log t ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hden : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog_pos.ne'
  have hnum : HasDerivAt (fun x : ℝ => Real.cos (α * Real.log x))
      (-Real.sin (α * Real.log t) * (α * t⁻¹)) t := by
    have h1 : HasDerivAt (fun x : ℝ => α * Real.log x) (α * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul α
    exact (Real.hasDerivAt_cos (α * Real.log t)).comp t h1
  have hbot : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    refine h1.congr_deriv ?_; simp [mul_inv_cancel₀ ht0, add_comm]
  refine (hnum.div hbot hden).congr_deriv ?_
  field_simp [ht0, hlog_pos.ne']

lemma abs_cos_log_div_sub_le (α : ℝ) {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    |Real.cos (α * Real.log x) / (x * Real.log x) - Real.cos (α * Real.log y) / (y * Real.log y)| ≤
      (|α| + 2) * (y - x) / (x ^ 2 * Real.log x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun t => Real.cos (α * Real.log t) / (t * Real.log t)
  let g' : ℝ → ℝ := fun t =>
    (-α * Real.sin (α * Real.log t) * Real.log t - Real.cos (α * Real.log t) * (Real.log t + 1)) /
      (t ^ 2 * Real.log t ^ 2)
  have hcont : ContinuousOn g (Set.Icc x y) := fun t ht =>
    (deriv_cos_log_div α (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt g (g' t) t := fun t ht =>
    deriv_cos_log_div α (by linarith [ht.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdiff
  have hc_ge : 3 ≤ c := by linarith [hc.1]
  have hlogc_ge1 : 1 ≤ Real.log c := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogc_ge_x : Real.log x ≤ Real.log c := Real.log_le_log (by linarith) hc.1.le
  have hg'_bd : |g' c| ≤ (|α| + 2) / (x ^ 2 * Real.log x) := by
    simp only [g', abs_div, abs_of_pos (by positivity : 0 < c ^ 2 * Real.log c ^ 2)]
    have hnum : |-α * Real.sin (α * Real.log c) * Real.log c - Real.cos (α * Real.log c) * (Real.log c + 1)| ≤
        (|α| + 2) * Real.log c := by
      have h1 : |-α * Real.sin (α * Real.log c) * Real.log c| ≤ |α| * Real.log c := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < Real.log c)]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg α) (Real.abs_sin_le_one _)) (by linarith)
      have h2 : |Real.cos (α * Real.log c) * (Real.log c + 1)| ≤ 2 * Real.log c := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < Real.log c + 1)]
        have := Real.abs_cos_le_one (α * Real.log c)
        nlinarith
      have htri := abs_sub (-α * Real.sin (α * Real.log c) * Real.log c) (Real.cos (α * Real.log c) * (Real.log c + 1))
      linarith
    calc _ ≤ ((|α| + 2) * Real.log c) / (c ^ 2 * Real.log c ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (|α| + 2) / (c ^ 2 * Real.log c) := by
          field_simp [(by linarith : c ≠ 0), (by linarith : Real.log c ≠ 0)]
      _ ≤ (|α| + 2) / (x ^ 2 * Real.log x) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul (pow_le_pow_left₀ (by linarith) hc.1.le 2) hlogc_ge_x hlogx_pos.le (by positivity))
  have hdiff_eq : g y - g x = g' c * (y - x) := by
    rw [hslope]; field_simp [(by linarith : y - x ≠ 0)]
  rw [abs_sub_comm, hdiff_eq, abs_mul, abs_of_pos (by linarith : 0 < y - x)]
  calc |g' c| * (y - x) ≤ ((|α| + 2) / (x ^ 2 * Real.log x)) * (y - x) :=
        mul_le_mul_of_nonneg_right hg'_bd (by linarith)
    _ = (|α| + 2) * (y - x) / (x ^ 2 * Real.log x) := by ring

lemma integral_cos_log_div_le {α a b : ℝ} (hα : α ≠ 0) (ha : 3 ≤ a) (hab : a ≤ b) :
    |∫ t in a..b, Real.cos (α * Real.log t) / (t * Real.log t)| ≤ 3 / (|α| * Real.log a) := by
  have ha0 : 0 < a := by linarith
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  -- IBP with u(t) = 1 / log t, v(t) = sin(α log t) / α:
  -- u'(t) = -1 / (t * log t ^ 2), v'(t) = cos(α log t) / t
  let u : ℝ → ℝ := fun t => 1 / Real.log t
  let u' : ℝ → ℝ := fun t => -(1 / (t * Real.log t ^ 2))
  let v : ℝ → ℝ := fun t => Real.sin (α * Real.log t) / α
  let v' : ℝ → ℝ := fun t => Real.cos (α * Real.log t) / t
  have hu_d : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h1 := (Real.hasDerivAt_log ht0).inv hlt
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [u, one_div])).congr_deriv ?_
    simp only [u']; field_simp [ht0, hlt]
  have hv_d : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := ((Real.hasDerivAt_sin (α * Real.log t)).comp t ((Real.hasDerivAt_log ht0).const_mul α)).div_const α
    refine h1.congr_deriv ?_; simp only [v']; field_simp [hα, ht0]
  have hu'_c : ContinuousOn u' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.neg (continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)) ?_)
    · intro t ht; exact (by linarith [ht.1] : t ≠ 0)
    · intro t ht; exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have hv'_c : ContinuousOn v' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul (Real.continuousOn_log.mono ?_))).div
      continuousOn_id (fun t ht => by linarith [ht.1])
    intro t ht; exact (by linarith [ht.1] : t ≠ 0)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d
    (hu'_c.intervalIntegrable) (hv'_c.intervalIntegrable)
  have hcongr : ∫ t in a..b, Real.cos (α * Real.log t) / (t * Real.log t) = ∫ t in a..b, u t * v' t := by
    refine intervalIntegral.integral_congr fun t _ => by simp only [u, v']; ring
  rw [hcongr, hibp]
  have hbd_b : |u b * v b| ≤ 1 / (|α| * Real.log a) := by
    simp only [u, v, abs_mul, abs_div, abs_one, abs_of_pos hlogb]
    calc 1 / Real.log b * (|Real.sin (α * Real.log b)| / |α|)
        ≤ 1 / Real.log a * (1 / |α|) := mul_le_mul (one_div_le_one_div_of_le hloga hlog_le)
          (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg α)) (by positivity) (by positivity)
      _ = 1 / (|α| * Real.log a) := by ring
  have hbd_a : |u a * v a| ≤ 1 / (|α| * Real.log a) := by
    simp only [u, v, abs_mul, abs_div, abs_one, abs_of_pos hloga]
    calc 1 / Real.log a * (|Real.sin (α * Real.log a)| / |α|)
        ≤ 1 / Real.log a * (1 / |α|) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg α)) (by positivity)
      _ = 1 / (|α| * Real.log a) := by ring
  have hw_c : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc a b) :=
    hu'_c.neg.congr (fun t _ => by simp only [u', Pi.neg_apply, neg_neg])
  have hbd_int : |∫ t in a..b, u' t * v t| ≤ 1 / (|α| * Real.log a) := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (f := fun t => u' t * v t) (μ := MeasureTheory.volume) hab
    rw [Real.norm_eq_abs] at hnorm
    have hint_bd : ∫ t in a..b, ‖u' t * v t‖ ≤ ∫ t in a..b, (1 / |α|) * (1 / (t * Real.log t ^ 2)) := by
      refine intervalIntegral.integral_mono_on hab ?_ ?_ fun t ht => ?_
      · exact (hu'_c.mul (fun t ht => (hv_d t ht).continuousAt.continuousWithinAt)).norm.intervalIntegrable
      · exact (continuousOn_const.mul hw_c).intervalIntegrable
      · have ht3 : 3 ≤ t := by linarith [ht.1]
        have hpos : 0 < t * Real.log t ^ 2 := mul_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 2)
        show ‖-(1 / (t * Real.log t ^ 2)) * (Real.sin (α * Real.log t) / α)‖ ≤ 1 / |α| * (1 / (t * Real.log t ^ 2))
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_div, abs_one, abs_of_pos hpos]
        calc 1 / (t * Real.log t ^ 2) * (|Real.sin (α * Real.log t)| / |α|)
            ≤ 1 / (t * Real.log t ^ 2) * (1 / |α|) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg α)) (by positivity)
          _ = 1 / |α| * (1 / (t * Real.log t ^ 2)) := by ring
    have hftc : ∫ t in a..b, (1 / (t * Real.log t ^ 2)) = 1 / Real.log a - 1 / Real.log b := by
      have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -(1 / Real.log x)) (1 / (t * Real.log t ^ 2)) t :=
        fun t ht => HasDerivAt.congr_deriv (f := fun x : ℝ => -(1 / Real.log x)) (hu_d t ht).neg
          (by simp only [u', neg_neg])
      have hc : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t ^ 2)) MeasureTheory.volume a b :=
        hw_c.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]; ring
    rw [intervalIntegral.integral_const_mul, hftc] at hint_bd
    have h1b : 0 ≤ 1 / Real.log b := by positivity
    calc |∫ t in a..b, u' t * v t| ≤ (1 / |α|) * (1 / Real.log a - 1 / Real.log b) := hnorm.trans hint_bd
      _ ≤ (1 / |α|) * (1 / Real.log a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (|α| * Real.log a) := by ring
  calc |u b * v b - u a * v a - ∫ t in a..b, u' t * v t|
      ≤ |u b * v b - u a * v a| + |∫ t in a..b, u' t * v t| := abs_sub _ _
    _ ≤ (|u b * v b| + |u a * v a|) + |∫ t in a..b, u' t * v t| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (1 / (|α| * Real.log a) + 1 / (|α| * Real.log a)) + 1 / (|α| * Real.log a) :=
        add_le_add (add_le_add hbd_b hbd_a) hbd_int
    _ = 3 / (|α| * Real.log a) := by ring

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  rintro ⟨C, hC, hPNT⟩ ⟨hMert, hNonPr⟩
  refine ⟨100 * C + 200, Real.exp (Real.exp 1000), by positivity, fun X α hX hα_lo hα_hi => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hlX_ge : Real.exp 1000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1000)]; exact Real.log_le_log (Real.exp_pos _) hX
  have hlX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlX_ge
  have hllX1000 : 1000 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 1000]; exact Real.log_le_log (Real.exp_pos _) hlX_ge
  have hα_pos : 0 < |α| := lt_of_lt_of_le (by positivity) hα_lo
  have hα_ne : α ≠ 0 := abs_pos.1 hα_pos
  set A : ℕ := ⌊Real.exp (Real.sqrt (Real.log X))⌋₊
  set N : ℕ := ⌊X⌋₊
  have hsq_ge : 1000 ≤ Real.sqrt (Real.log X) := by
    have h1 : (1000 : ℝ) ^ 2 ≤ Real.log X := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    rw [show (1000 : ℝ) = Real.sqrt ((1000 : ℝ) ^ 2) by norm_num]
    exact Real.sqrt_le_sqrt h1
  have hA_ge_e1000 : Real.exp 1000 / 2 ≤ (A : ℝ) := by
    have h1 : Real.exp 1000 ≤ Real.exp (Real.sqrt (Real.log X)) := Real.exp_le_exp.2 hsq_ge
    have h2 := Nat.sub_one_lt_floor (Real.exp (Real.sqrt (Real.log X)))
    have h3 : (2 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
    linarith
  have hA3 : 3 ≤ A := by
    have h3 : (3 : ℝ) ≤ (A : ℝ) := by
      have : (6 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      linarith
    exact_mod_cast h3
  have hA3r : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA3
  have hAN : A ≤ N := by
    refine Nat.floor_mono ?_
    have h1 : Real.sqrt (Real.log X) ≤ Real.log X := by
      have hsq : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X := Real.mul_self_sqrt hlX_pos.le
      nlinarith
    calc Real.exp (Real.sqrt (Real.log X)) ≤ Real.exp (Real.log X) := Real.exp_le_exp.2 h1
      _ = X := Real.exp_log hX0
  have hlogA_ge : Real.sqrt (Real.log X) / 2 ≤ Real.log (A : ℝ) := by
    have h1 : Real.exp (Real.sqrt (Real.log X)) / 2 ≤ (A : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (Real.exp (Real.sqrt (Real.log X)))
      have he2 : (2 : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := by
        have := Real.add_one_le_exp (Real.sqrt (Real.log X)); linarith
      linarith
    have h2 : Real.log (Real.exp (Real.sqrt (Real.log X)) / 2) ≤ Real.log (A : ℝ) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h2
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlogA_le : Real.log (A : ℝ) ≤ Real.sqrt (Real.log X) := by
    have h1 : (A : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := Nat.floor_le (Real.exp_pos _).le
    rw [← Real.log_exp (Real.sqrt (Real.log X))]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) h1
  -- Step 1: Drop primes `≤ A` and apply `1 - |cos(θ)| ≥ (1 - cos(2 θ)) / 4`
  have hdrop : (1 / 4 : ℝ) * (∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (1 / 4 : ℝ) * (∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, Real.cos (α * Real.log (p : ℝ)) / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
    have hsub : (Finset.Ioc A N).filter Nat.Prime ⊆ (Finset.Icc 1 N).filter Nat.Prime := fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hnn : ∀ p : ℕ, 0 ≤ (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) := fun p =>
      div_nonneg (by linarith [Real.abs_cos_le_one (α * Real.log (p : ℝ) / 2)]) (Nat.cast_nonneg p)
    calc (1 / 4 : ℝ) * (∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (1 / 4 : ℝ) * (∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, Real.cos (α * Real.log (p : ℝ)) / (p : ℝ))
        = ∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, ((1 - Real.cos (2 * (α * Real.log (p : ℝ) / 2))) / 4) / (p : ℝ) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by
            rw [show 2 * (α * Real.log (p : ℝ) / 2) = α * Real.log (p : ℝ) by ring]; ring
      _ ≤ ∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) :=
          Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (one_sub_abs_cos_ge _) (Nat.cast_nonneg p)
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
  -- Step 2: Mertens lower bound `∑_{A < p ≤ N} 1 / p ≥ (1/2) log log X - 10`
  have hmert : (1 / 2 : ℝ) * Real.log (Real.log X) - 10 ≤
      ∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hm := hMert _ _ (by omega : 2 ≤ A) hAN
    rw [abs_le] at hm
    have hlogN : Real.log X / 2 ≤ Real.log (N : ℝ) := by
      have h1 : X / 2 ≤ (N : ℝ) := by
        have h0 : X - 1 < (N : ℝ) := Nat.sub_one_lt_floor X
        have : (2 : ℝ) ≤ X := by linarith [Real.add_one_le_exp (Real.exp 1000), Real.add_one_le_exp (1000 : ℝ)]
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hX0.ne' (by norm_num)] at h2
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.add_one_le_exp (1000 : ℝ)]
    have hrat : Real.log (Real.log (N : ℝ) / Real.log (A : ℝ)) ≥ (1 / 2 : ℝ) * Real.log (Real.log X) - 1 := by
      have h1 : Real.log X / (2 * Real.sqrt (Real.log X)) ≤ Real.log (N : ℝ) / Real.log (A : ℝ) := by
        rw [show Real.log X / (2 * Real.sqrt (Real.log X)) = (Real.log X / 2) / Real.sqrt (Real.log X) by ring]
        exact div_le_div₀ (by linarith) hlogN (by linarith) hlogA_le
      have h2 : Real.log X / (2 * Real.sqrt (Real.log X)) = Real.sqrt (Real.log X) / 2 := by
        have hsq : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X := Real.mul_self_sqrt hlX_pos.le
        field_simp [(Real.sqrt_pos.2 hlX_pos).ne']; linarith
      rw [h2] at h1
      have h3 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (Real.sqrt_pos.2 hlX_pos).ne' (by norm_num), Real.log_sqrt hlX_pos.le] at h3
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have herr : 160 / Real.log (A : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [hm.1]
  -- Step 3: Bound `|∑_{A < p ≤ N} cos(α log p) / p| ≤ 400 * C + 200` via `Λ(n) = 1 + (E n - E (n-1))`
  let g : ℕ → ℝ := fun n => Real.cos (α * Real.log (n : ℝ)) / ((n : ℝ) * Real.log (n : ℝ))
  let ψ : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, Λ k
  let E : ℕ → ℝ := fun n => ψ n - (n : ℝ)
  have hE_bd : ∀ n : ℕ, 3 ≤ n → |E n| ≤ C * (n : ℝ) / Real.log (n : ℝ) ^ (45 : ℕ) := fun n hn => by
    have h := hPNT (n : ℝ) (by exact_mod_cast hn)
    simpa [E, ψ, Nat.floor_natCast] using h
  -- 3a. Replace prime sum with `Λ` sum (prime power error ≤ 40)
  have hprime_vs_Λ : |∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, Real.cos (α * Real.log (p : ℝ)) / (p : ℝ) -
      ∑ n ∈ Finset.Ioc A N, Λ n * g n| ≤ 40 := by
    have hsplit : ∑ n ∈ Finset.Ioc A N, Λ n * g n =
        (∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, Real.cos (α * Real.log (p : ℝ)) / (p : ℝ)) +
        (∑ n ∈ (Finset.Ioc A N).filter (fun n => ¬ n.Prime), Λ n * g n) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc A N) Nat.Prime (fun n => Λ n * g n)]
      congr 1; refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.1 hp).2
      have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      simp only [g, ArithmeticFunction.vonMangoldt_apply_prime hpr]
      field_simp [hlp]
    rw [hsplit, sub_add_cancel_left, abs_neg]
    calc |∑ n ∈ (Finset.Ioc A N).filter (fun n => ¬ n.Prime), Λ n * g n|
        ≤ ∑ n ∈ (Finset.Ioc A N).filter (fun n => ¬ n.Prime), |Λ n * g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ (Finset.Ioc A N).filter (fun n => ¬ n.Prime), Λ n / (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnA : A < n := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hn).1).1
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hln1 : 1 ≤ Real.log (n : ℝ) := by
            have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans he3 (by exact_mod_cast (show 3 ≤ n by omega)))
          simp only [g, abs_mul, abs_div, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            abs_of_pos (mul_pos hn0 (by linarith : 0 < Real.log (n : ℝ)))]
          calc Λ n * (|Real.cos (α * Real.log (n : ℝ))| / ((n : ℝ) * Real.log (n : ℝ)))
              ≤ Λ n * (1 / ((n : ℝ) * 1)) := by
                gcongr; exact Real.abs_cos_le_one _
            _ = Λ n / (n : ℝ) := by ring
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n / (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
            (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
          exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      _ ≤ 40 := hNonPr N
  -- 3b. Split `Λ n = 1 + (E n - E (n - 1))`
  have hΛ_eq : ∀ n : ℕ, 1 ≤ n → Λ n = 1 + (E n - E (n - 1)) := by
    intro n hn
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hψ : ψ n - ψ (n - 1) = Λ n := by
      simp only [ψ, hIcc]; rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hn]; push_cast; ring
    simp only [E]; linarith
  have hsplit_Λ : ∑ n ∈ Finset.Ioc A N, Λ n * g n =
      (∑ n ∈ Finset.Ioc A N, g n) + (∑ n ∈ Finset.Ioc A N, (E n - E (n - 1)) * g n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.1 hn).1; omega
    rw [hΛ_eq n hn1]; ring
  -- 3c. Bound main term `|∑_{A < n ≤ N} g n| ≤ 10` via comparison with `∫_A^N g(t) dt`
  have hmain_bd : |∑ n ∈ Finset.Ioc A N, g n| ≤ 10 := by
    have hriem : |∑ n ∈ Finset.Ioc A N, g n - ∫ t in (A : ℝ)..(N : ℝ), Real.cos (α * Real.log t) / (t * Real.log t)| ≤ 1 := by
      have htel : ∀ M : ℕ, A ≤ M →
          ∑ n ∈ Finset.Ioc A M, g n - ∫ t in (A : ℝ)..(M : ℝ), Real.cos (α * Real.log t) / (t * Real.log t) =
            ∑ n ∈ Finset.Ioc A M, (g n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), Real.cos (α * Real.log t) / (t * Real.log t)) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hk3 : (3 : ℝ) ≤ (k : ℝ) := le_trans hA3r (by exact_mod_cast hk)
          have hint1 : IntervalIntegrable (fun t : ℝ => Real.cos (α * Real.log t) / (t * Real.log t))
              MeasureTheory.volume (A : ℝ) (k : ℝ) := by
            refine ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hk) (fun t ht => ?_)
            exact (deriv_cos_log_div α (by linarith [(Set.mem_Icc.1 ht).1, hA3r])).continuousAt.continuousWithinAt
          have hint2 : IntervalIntegrable (fun t : ℝ => Real.cos (α * Real.log t) / (t * Real.log t))
              MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
            refine ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast Nat.le_succ k) (fun t ht => ?_)
            exact (deriv_cos_log_div α (by linarith [(Set.mem_Icc.1 ht).1, hk3])).continuousAt.continuousWithinAt
          rw [hIoc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, Nat.add_sub_cancel]
          linarith
      rw [htel N hAN]
      have hterm : ∀ n ∈ Finset.Ioc A N,
          |g n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), Real.cos (α * Real.log t) / (t * Real.log t)| ≤
            (|α| + 2) / ((n - 1 : ℕ) : ℝ) ^ 2 := by
        intro n hn
        have hnA : A < n := (Finset.mem_Ioc.1 hn).1
        have hn1_ge3 : 3 ≤ n - 1 := by omega
        have hn1_ge3r : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1_ge3
        have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hconst : g n = ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g n := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
        have hint : IntervalIntegrable (fun t : ℝ => Real.cos (α * Real.log t) / (t * Real.log t))
            MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
          refine ContinuousOn.intervalIntegrable_of_Icc hn1_le (fun t ht => ?_)
          exact (deriv_cos_log_div α (by linarith [(Set.mem_Icc.1 ht).1, hn1_ge3r])).continuousAt.continuousWithinAt
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (|α| + 2) / ((n - 1 : ℕ) : ℝ) ^ 2)
          (f := fun t => g n - Real.cos (α * Real.log t) / (t * Real.log t)) (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ))
          fun t ht => by
            rw [Set.uIoc_of_le hn1_le] at ht
            rw [Real.norm_eq_abs, abs_sub_comm]
            have h3 : (3 : ℝ) ≤ t := by linarith [(Set.mem_Ioc.1 ht).1, hn1_ge3r]
            have hb := abs_cos_log_div_sub_le α h3 ht.2
            have hlogt1 : 1 ≤ Real.log t := by
              have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
              rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
            have ht_ge : ((n - 1 : ℕ) : ℝ) ≤ t := ht.1.le
            have hsub1 : (n : ℝ) - t ≤ 1 := by linarith
            calc _ ≤ (|α| + 2) * ((n : ℝ) - t) / (t ^ 2 * Real.log t) := hb
              _ ≤ (|α| + 2) * 1 / (((n - 1 : ℕ) : ℝ) ^ 2 * 1) :=
                  div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsub1 (by positivity))
                    (by positivity) (mul_le_mul (pow_le_pow_left₀ (by positivity) ht_ge 2) hlogt1 (by norm_num) (by positivity))
              _ = (|α| + 2) / ((n - 1 : ℕ) : ℝ) ^ 2 := by ring
        rw [Real.norm_eq_abs, hlen, abs_one, mul_one] at hnorm
        exact hnorm
      -- `∑_{n ∈ Ioc A N} 1 / (n - 1)^2 ≤ 2 / A` and `(|α| + 2) * (2 / A) ≤ 1`
      have hinv2 : ∑ n ∈ Finset.Ioc A N, (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 ≤ 2 / (A : ℝ) := by
        have htel2 : ∀ M : ℕ, A ≤ M →
            ∑ n ∈ Finset.Ioc A M, (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((A - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hIoc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
            have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hk10 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
            have hst : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
              have hdiff : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
                have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
                field_simp [hk10.ne', hk0.ne']; linarith
              rw [hdiff]; refine one_div_le_one_div_of_le (by positivity) ?_
              have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              nlinarith
            linarith
        have h1 := htel2 N hAN
        have h2 : (A : ℝ) / 2 ≤ ((A - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith [hA3r]
        have h3 : (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
        calc _ ≤ 1 / ((A - 1 : ℕ) : ℝ) := by linarith
          _ ≤ 1 / ((A : ℝ) / 2) := one_div_le_one_div_of_le (by positivity) h2
          _ = 2 / (A : ℝ) := by ring
      have hαA : (|α| + 2) * (2 / (A : ℝ)) ≤ 1 := by
        have h1 : |α| + 2 ≤ 2 * Real.log X ^ (20 : ℕ) := by
          have : (2 : ℝ) ≤ Real.log X ^ (20 : ℕ) := by
            calc (2 : ℝ) ≤ (Real.exp 1000) ^ (20 : ℕ) := by
                  have h2 : (2 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
                  exact le_trans h2 (le_self_pow₀ (by linarith) (by norm_num))
              _ ≤ Real.log X ^ (20 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hlX_ge 20
          linarith
        have h2 : 4 * Real.log X ^ (20 : ℕ) ≤ (A : ℝ) := by
          have hlog : Real.log (4 * Real.log X ^ (20 : ℕ)) ≤ Real.sqrt (Real.log X) / 2 := by
            rw [Real.log_mul (by norm_num) (pow_pos hlX_pos 20).ne', Real.log_pow]
            have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
            have hll_le : Real.log (Real.log X) ≤ Real.sqrt (Real.log X) / 100 := by
              set u := Real.sqrt (Real.log X)
              have hu1000 : 1000 ≤ u := hsq_ge
              have h1 : Real.log (Real.log X) = 2 * Real.log u := by
                have hsq : u ^ 2 = Real.log X := Real.sq_sqrt hlX_pos.le
                rw [← hsq, Real.log_pow]; ring
              have h2 : Real.log u ≤ Real.sqrt u * 2 := by
                have := Real.add_one_le_exp (Real.log (Real.sqrt u))
                rw [Real.exp_log (Real.sqrt_pos.2 (by linarith)), Real.log_sqrt (by linarith)] at this; linarith
              have hu_big : 160000 ≤ u := by
                have h1 : (160000 : ℝ) ^ 2 ≤ Real.log X := by
                  have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000) 5
                  simp [Finset.sum_range_succ, Nat.factorial] at this
                  linarith
                rw [show (160000 : ℝ) = Real.sqrt ((160000 : ℝ) ^ 2) by norm_num]
                exact Real.sqrt_le_sqrt h1
              have h3 : Real.sqrt u ≤ u / 400 := by
                have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
                have hs400 : 400 ≤ Real.sqrt u := by
                  rw [show (400 : ℝ) = Real.sqrt ((400 : ℝ) ^ 2) by norm_num]
                  exact Real.sqrt_le_sqrt (by linarith)
                nlinarith [Real.sqrt_nonneg u]
              linarith
            push_cast; linarith
          exact (Real.log_le_log_iff (by positivity) (by exact_mod_cast (by omega : 0 < A))).1 (by linarith)
        rw [show (|α| + 2) * (2 / (A : ℝ)) = (2 * (|α| + 2)) / (A : ℝ) by ring,
          div_le_one (by exact_mod_cast (by omega : 0 < A))]
        linarith
      calc |∑ n ∈ Finset.Ioc A N, (g n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), Real.cos (α * Real.log t) / (t * Real.log t))|
          ≤ ∑ n ∈ Finset.Ioc A N, |g n - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), Real.cos (α * Real.log t) / (t * Real.log t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc A N, (|α| + 2) / ((n - 1 : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = (|α| + 2) * ∑ n ∈ Finset.Ioc A N, (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (|α| + 2) * (2 / (A : ℝ)) := mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ ≤ 1 := hαA
    have hint := integral_cos_log_div_le (a := (A : ℝ)) (b := (N : ℝ)) hα_ne hA3r (by exact_mod_cast hAN)
    have h3le : 3 / (|α| * Real.log (A : ℝ)) ≤ 9 := by
      have hα1 : 1 ≤ |α| := by
        have h2 : (2 : ℝ) ≤ Real.log X ^ (1 / 16 : ℝ) := by
          have h16 : (2 : ℝ) ^ (16 : ℕ) ≤ Real.log X := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
          calc (2 : ℝ) = ((2 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ Real.log X ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) h16 (by norm_num)
        linarith
      rw [div_le_iff₀ (mul_pos hα_pos (by linarith))]
      nlinarith
    have htri := abs_sub_abs_le_abs_sub (∑ n ∈ Finset.Ioc A N, g n)
      (∫ t in (A : ℝ)..(N : ℝ), Real.cos (α * Real.log t) / (t * Real.log t))
    linarith
  -- 3d. Bound error term `|∑_{A < n ≤ N} (E n - E (n-1)) * g n| ≤ 10 * C` via summation by parts
  have herr_bd : |∑ n ∈ Finset.Ioc A N, (E n - E (n - 1)) * g n| ≤ 10 * C := by
    by_cases hEq : A = N
    · rw [hEq, Finset.Ioc_self, Finset.sum_empty, abs_zero]; linarith
    have hAN_lt : A < N := lt_of_le_of_ne hAN hEq
    have hsbp : ∀ M : ℕ, A < M →
        ∑ n ∈ Finset.Ioc A M, (E n - E (n - 1)) * g n =
          E M * g M - E A * g (A + 1) + ∑ n ∈ Finset.Ioc A (M - 1), E n * (g n - g (n + 1)) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base =>
        rw [show Finset.Ioc A (A + 1) = {A + 1} by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega,
          Finset.sum_singleton, Nat.add_sub_cancel, Finset.Ioc_self, Finset.sum_empty]
        ring
      | succ k hk ih =>
        have hIoc1 : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIoc2 : Finset.Ioc A k = insert k (Finset.Ioc A (k - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc1, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
        simp only [Nat.add_sub_cancel]
        rw [hIoc2, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
        ring
    rw [hsbp N hAN_lt]
    have hbd_N : |E N * g N| ≤ C := by
      rw [abs_mul]
      have hEN := hE_bd N (by omega)
      have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans he3 (by exact_mod_cast (by omega : 3 ≤ N)))
      have hgN : |g N| ≤ 1 / (N : ℝ) := by
        have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hNlog : 0 < (N : ℝ) * Real.log (N : ℝ) := mul_pos hN0 (by linarith)
        simp only [g, abs_div, abs_of_pos hNlog]
        calc |Real.cos (α * Real.log (N : ℝ))| / ((N : ℝ) * Real.log (N : ℝ))
            ≤ 1 / ((N : ℝ) * 1) := div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) (mul_pos hN0 one_pos)
              (mul_le_mul_of_nonneg_left hlogN1 (Nat.cast_nonneg N))
          _ = 1 / (N : ℝ) := by ring
      calc |E N| * |g N| ≤ (C * (N : ℝ) / Real.log (N : ℝ) ^ (45 : ℕ)) * (1 / (N : ℝ)) :=
            mul_le_mul hEN hgN (abs_nonneg _) (by positivity)
        _ = C / Real.log (N : ℝ) ^ (45 : ℕ) := by field_simp [(by exact_mod_cast (by omega : N ≠ 0) : (N : ℝ) ≠ 0)]
        _ ≤ C / 1 := div_le_div_of_nonneg_left hC.le (by norm_num) (one_le_pow₀ hlogN1)
        _ = C := div_one C
    have hbd_A : |E A * g (A + 1)| ≤ C := by
      rw [abs_mul]
      have hEA := hE_bd A hA3
      have hlogA1 : 1 ≤ Real.log (A : ℝ) := by linarith
      have hlogA1' : 1 ≤ Real.log ((A + 1 : ℕ) : ℝ) :=
        hlogA1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast Nat.le_succ A))
      have hgA : |g (A + 1)| ≤ 1 / (A : ℝ) := by
        have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
        have hA1log : 0 < ((A + 1 : ℕ) : ℝ) * Real.log ((A + 1 : ℕ) : ℝ) := mul_pos (by positivity) (by linarith)
        simp only [g, abs_div, abs_of_pos hA1log]
        calc |Real.cos (α * Real.log ((A + 1 : ℕ) : ℝ))| / (((A + 1 : ℕ) : ℝ) * Real.log ((A + 1 : ℕ) : ℝ))
            ≤ 1 / ((A : ℝ) * 1) := div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) (mul_pos hA0 one_pos)
              (mul_le_mul (by push_cast; linarith) hlogA1' (by norm_num) (by positivity))
          _ = 1 / (A : ℝ) := by ring
      calc |E A| * |g (A + 1)| ≤ (C * (A : ℝ) / Real.log (A : ℝ) ^ (45 : ℕ)) * (1 / (A : ℝ)) :=
            mul_le_mul hEA hgA (abs_nonneg _) (by positivity)
        _ = C / Real.log (A : ℝ) ^ (45 : ℕ) := by field_simp [(by exact_mod_cast (by omega : A ≠ 0) : (A : ℝ) ≠ 0)]
        _ ≤ C / 1 := div_le_div_of_nonneg_left hC.le (by norm_num) (one_le_pow₀ hlogA1)
        _ = C := div_one C
    have hbd_sum : |∑ n ∈ Finset.Ioc A (N - 1), E n * (g n - g (n + 1))| ≤ 8 * C := by
      have hterm : ∀ n ∈ Finset.Ioc A (N - 1),
          |E n * (g n - g (n + 1))| ≤ C * (|α| + 2) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ)) := by
        intro n hn
        have hnA : A < n := (Finset.mem_Ioc.1 hn).1
        have hn3 : 3 ≤ n := by omega
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hEn := hE_bd n hn3
        have hdg := abs_cos_log_div_sub_le α (x := (n : ℝ)) (y := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast hn3) (by push_cast; linarith)
        have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hsub1, mul_one] at hdg
        rw [abs_mul]
        calc |E n| * |g n - g (n + 1)|
            ≤ (C * (n : ℝ) / Real.log (n : ℝ) ^ (45 : ℕ)) * ((|α| + 2) / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) :=
              mul_le_mul hEn hdg (abs_nonneg _) (by positivity)
          _ = C * (|α| + 2) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ)) := by
              have hln0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
              field_simp [hn0.ne', hln0]
      -- Bound `∑_{n ∈ Ioc A (N-1)} 1 / (n * log(n)^46) ≤ 2 / (log A)^45` via telescoping `log(n+1) - log(n) ≥ 1/(n+1)`!
      -- Even simpler: `1 / (n * (log n)^46) ≤ (1 / (log A)^44) * (1 / (n * (log n)^2))`
      -- and `1 / (n * (log n)^2) ≤ 2 * (1 / log(n-1) - 1 / log n)`!
      have hsum_log : ∑ n ∈ Finset.Ioc A (N - 1), (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ)) ≤
          2 / Real.log (A : ℝ) ^ (45 : ℕ) := by
        have hstep : ∀ n ∈ Finset.Ioc A (N - 1),
            (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ)) ≤
              (2 / Real.log (A : ℝ) ^ (44 : ℕ)) * (1 / Real.log ((n - 1 : ℕ) : ℝ) - 1 / Real.log (n : ℝ)) := by
          intro n hn
          have hnA : A < n := (Finset.mem_Ioc.1 hn).1
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn10 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
          have hlnA : Real.log (A : ℝ) ≤ Real.log ((n - 1 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast (by omega : A ≤ n - 1))
          have hln1_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log hn10 (by exact_mod_cast Nat.sub_le n 1)
          have hln_pos : 0 < Real.log (n : ℝ) := by linarith
          have hln1_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := by linarith
          have hlog_step : 1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hn10 hn0)
            rw [Real.log_div hn10.ne' hn0.ne'] at h1
            have h2 : 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hn0.ne']; ring
            linarith
          have hdiff : 1 / Real.log ((n - 1 : ℕ) : ℝ) - 1 / Real.log (n : ℝ) =
              (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / (Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
            field_simp [hln1_pos.ne', hln_pos.ne']
          rw [hdiff]
          have hpow44 : Real.log (A : ℝ) ^ (44 : ℕ) ≤ Real.log (n : ℝ) ^ (44 : ℕ) :=
            pow_le_pow_left₀ (by linarith) (hlnA.trans hln1_le) 44
          have h1 : (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ)) ≤
              (1 / Real.log (A : ℝ) ^ (44 : ℕ)) * (1 / ((n : ℝ) * Real.log (n : ℝ) ^ (2 : ℕ))) := by
            have heq : (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ)) =
                (1 / Real.log (n : ℝ) ^ (44 : ℕ)) * (1 / ((n : ℝ) * Real.log (n : ℝ) ^ (2 : ℕ))) := by
              field_simp [hn0.ne', hln_pos.ne']
            rw [heq]
            exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (pow_pos (by linarith) 44) hpow44) (by positivity)
          have h2 : (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ (2 : ℕ)) ≤
              (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / (Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
            calc (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ (2 : ℕ))
                = (1 / (n : ℝ)) / (Real.log (n : ℝ) * Real.log (n : ℝ)) := by field_simp [hn0.ne', hln_pos.ne']
              _ ≤ (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / (Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) :=
                  div_le_div₀ (by linarith) hlog_step (mul_pos hln1_pos hln_pos)
                    (mul_le_mul_of_nonneg_right hln1_le hln_pos.le)
          have h3 : (1 / Real.log (A : ℝ) ^ (44 : ℕ)) *
                ((Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / (Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤
              (2 / Real.log (A : ℝ) ^ (44 : ℕ)) *
                ((Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / (Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg (by linarith) 44))
              (div_nonneg (by linarith) (by positivity))
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)
        have htel : ∀ M : ℕ, A ≤ M →
            ∑ n ∈ Finset.Ioc A M, (1 / Real.log ((n - 1 : ℕ) : ℝ) - 1 / Real.log (n : ℝ)) =
              1 / Real.log (A : ℝ) - 1 / Real.log (M : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hIoc, Finset.sum_insert (by simp), Nat.add_sub_cancel, ih]; ring
        have hM_ge : A ≤ N - 1 := by omega
        calc ∑ n ∈ Finset.Ioc A (N - 1), (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ))
            ≤ ∑ n ∈ Finset.Ioc A (N - 1), (2 / Real.log (A : ℝ) ^ (44 : ℕ)) *
                (1 / Real.log ((n - 1 : ℕ) : ℝ) - 1 / Real.log (n : ℝ)) := Finset.sum_le_sum hstep
          _ = (2 / Real.log (A : ℝ) ^ (44 : ℕ)) * (1 / Real.log (A : ℝ) - 1 / Real.log ((N - 1 : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum, htel (N - 1) hM_ge]
          _ ≤ (2 / Real.log (A : ℝ) ^ (44 : ℕ)) * (1 / Real.log (A : ℝ)) := by
              have hnn : 0 ≤ 1 / Real.log ((N - 1 : ℕ) : ℝ) :=
                div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - 1)))
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 / Real.log (A : ℝ) ^ (45 : ℕ) := by field_simp [(by linarith : Real.log (A : ℝ) ≠ 0)]
      -- `(|α| + 2) * (2 / (log A)^45) ≤ 8` since `|α| ≤ (log X)^20` and `(log A)^45 ≥ (log X)^22 / 2^45`
      have hα_logA : (|α| + 2) * (2 / Real.log (A : ℝ) ^ (45 : ℕ)) ≤ 8 := by
        have h1 : |α| + 2 ≤ 2 * Real.log X ^ (20 : ℕ) := by
          have : (2 : ℝ) ≤ Real.log X ^ (20 : ℕ) := by
            have h2 : (2 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000 : ℝ)]
            exact le_trans h2 (le_self_pow₀ (by linarith) (by norm_num))
          linarith
        have h2 : Real.log X ^ (20 : ℕ) ≤ Real.log (A : ℝ) ^ (45 : ℕ) := by
          have hsq40 : Real.log X ^ (20 : ℕ) = Real.sqrt (Real.log X) ^ (40 : ℕ) := by
            rw [show (40 : ℕ) = 2 * 20 by norm_num, pow_mul, Real.sq_sqrt hlX_pos.le]
          have hhalf : Real.sqrt (Real.log X) ^ (40 : ℕ) ≤ (Real.sqrt (Real.log X) / 2) ^ (45 : ℕ) := by
            rw [div_pow, le_div_iff₀ (by positivity)]
            have h245 : (2 : ℝ) ^ (45 : ℕ) ≤ Real.sqrt (Real.log X) ^ (5 : ℕ) := by
              -- `2^45 = 3.5e13`, while `√(log X) ≥ √(exp 1000) = exp 500 ≫ 10^200`!
              have hsq_e500 : Real.exp 500 ≤ Real.sqrt (Real.log X) := by
                have hsq : Real.exp 500 ^ 2 = Real.exp 1000 := by rw [← Real.exp_nat_mul]; norm_num
                rw [← Real.sqrt_sq (Real.exp_pos 500).le, hsq]; exact Real.sqrt_le_sqrt hlX_ge
              have h29 : (2 : ℝ) ^ (9 : ℕ) ≤ Real.exp 500 := by
                have := Real.add_one_le_exp (500 : ℝ)
                have h2 : (512 : ℝ) ≤ Real.exp 500 := by
                  have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 500) 3
                  simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
                norm_num; linarith
              calc (2 : ℝ) ^ (45 : ℕ) = ((2 : ℝ) ^ (9 : ℕ)) ^ (5 : ℕ) := by norm_num
                _ ≤ Real.exp 500 ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) h29 5
                _ ≤ Real.sqrt (Real.log X) ^ (5 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hsq_e500 5
            calc Real.sqrt (Real.log X) ^ (40 : ℕ) * (2 : ℝ) ^ (45 : ℕ)
                ≤ Real.sqrt (Real.log X) ^ (40 : ℕ) * Real.sqrt (Real.log X) ^ (5 : ℕ) := by gcongr
              _ = Real.sqrt (Real.log X) ^ (45 : ℕ) := by rw [← pow_add]
          exact hsq40.le.trans (hhalf.trans (pow_le_pow_left₀ (by positivity) hlogA_ge 45))
        calc (|α| + 2) * (2 / Real.log (A : ℝ) ^ (45 : ℕ))
            ≤ (2 * Real.log X ^ (20 : ℕ)) * (2 / Real.log (A : ℝ) ^ (45 : ℕ)) := by gcongr
          _ = 4 * (Real.log X ^ (20 : ℕ) / Real.log (A : ℝ) ^ (45 : ℕ)) := by ring
          _ ≤ 4 * 1 := by gcongr; exact (div_le_one (pow_pos (by linarith) 45)).2 h2
          _ ≤ 8 := by norm_num
      calc |∑ n ∈ Finset.Ioc A (N - 1), E n * (g n - g (n + 1))|
          ≤ ∑ n ∈ Finset.Ioc A (N - 1), |E n * (g n - g (n + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc A (N - 1), C * (|α| + 2) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ)) := Finset.sum_le_sum hterm
        _ = C * (|α| + 2) * ∑ n ∈ Finset.Ioc A (N - 1), (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) ^ (46 : ℕ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ C * (|α| + 2) * (2 / Real.log (A : ℝ) ^ (45 : ℕ)) := mul_le_mul_of_nonneg_left hsum_log (by positivity)
        _ = C * ((|α| + 2) * (2 / Real.log (A : ℝ) ^ (45 : ℕ))) := by ring
        _ ≤ C * 8 := mul_le_mul_of_nonneg_left hα_logA hC.le
        _ = 8 * C := by ring
    calc |E N * g N - E A * g (A + 1) + ∑ n ∈ Finset.Ioc A (N - 1), E n * (g n - g (n + 1))|
        ≤ |E N * g N - E A * g (A + 1)| + |∑ n ∈ Finset.Ioc A (N - 1), E n * (g n - g (n + 1))| := abs_add_le _ _
      _ ≤ (|E N * g N| + |E A * g (A + 1)|) + |∑ n ∈ Finset.Ioc A (N - 1), E n * (g n - g (n + 1))| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (C + C) + 8 * C := add_le_add (add_le_add hbd_N hbd_A) hbd_sum
      _ ≤ 10 * C := by linarith
  -- Combine Steps 1, 2, 3!
  have hcos_bd : ∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, Real.cos (α * Real.log (p : ℝ)) / (p : ℝ) ≤ 10 * C + 50 := by
    have htri1 := abs_sub_abs_le_abs_sub
      (∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, Real.cos (α * Real.log (p : ℝ)) / (p : ℝ))
      (∑ n ∈ Finset.Ioc A N, Λ n * g n)
    have htri2 := abs_add_le (∑ n ∈ Finset.Ioc A N, g n) (∑ n ∈ Finset.Ioc A N, (E n - E (n - 1)) * g n)
    have hle := le_abs_self (∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, Real.cos (α * Real.log (p : ℝ)) / (p : ℝ))
    rw [hsplit_Λ] at htri1 hprime_vs_Λ
    linarith
  linarith

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
