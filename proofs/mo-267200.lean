import OMAStatements.S_mo_267200
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace OMA.S_mo_267200_aux

noncomputable section

private def s (t : ℝ) : ℂ := -(1 / 2 : ℂ) - Complex.I * (t : ℂ)

private lemma re_s (t : ℝ) : (s t).re = -(1 / 2 : ℝ) := by
  simp [s]

private lemma norm_s (t : ℝ) : ‖s t‖ ≤ 1 / 2 + |t| := by
  unfold s
  exact (norm_sub_le _ _).trans_eq (by simp)

private lemma variation (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ s t - (b : ℂ) ^ s t‖ ≤
      (1 + 2 * |t|) * ((Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹) := by
  have hp : ∀ x ∈ Set.uIcc a b, 0 < x := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx => ha.trans_le hx.1
  have hz : (0 : ℝ) ∉ Set.uIcc a b := fun h => (lt_irrefl _) (hp 0 h)
  have hs : s t ≠ 0 := by
    intro h
    have := re_s t
    rw [h] at this
    norm_num at this
  have hr : s t - 1 ≠ -1 := by
    intro h
    apply hs
    linear_combination h
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (f := fun x : ℝ => (x : ℂ) ^ (s t - 1)) hab
  have heq : (∫ x in a..b, ‖(x : ℂ) ^ (s t - 1)‖) =
      ∫ x in a..b, x ^ (-(3 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hp x hx), Complex.sub_re, re_s,
      Complex.one_re]
    norm_num
  rw [integral_cpow (Or.inr ⟨hr, hz⟩), sub_add_cancel, norm_div, heq,
    integral_rpow (Or.inr ⟨by norm_num, hz⟩),
    show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hnorm
  rw [norm_sub_rev]
  have hpos := (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans hnorm
  refine ((div_le_iff₀ (norm_pos_iff.mpr hs)).mp hnorm).trans ?_
  exact (mul_le_mul_of_nonneg_left (norm_s t) hpos).trans_eq (by ring)

private def w (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ s t

private def r (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

private lemma norm_w (t : ℝ) (k : ℕ) : ‖w t (k + 1)‖ = r (k + 1) := by
  have h : (0 : ℝ) < (↑(k + 1 : ℕ) : ℝ) := by positivity
  unfold w r
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos h,
    re_s, Real.rpow_neg h.le, Real.sqrt_eq_rpow]

private lemma step_bound (k : ℕ) :
    r (k + 1) ≤ 2 * Real.sqrt (k + 1 : ℕ) - 2 * Real.sqrt k := by
  have hp : (0 : ℝ) < Real.sqrt (k + 1 : ℕ) := by positivity
  unfold r
  rw [inv_le_iff_one_le_mul₀ hp]
  have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (k + 1))
  have g := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have d := sq_nonneg (Real.sqrt (k + 1 : ℕ) - Real.sqrt k)
  push_cast at h d ⊢
  nlinarith only [h, g, d]

private def P (f : ℕ → ℂ) (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, f i

private def F (χ : ℕ → ℂ) (t : ℝ) (n : ℕ) := P (fun i => χ i * w t i) n

private lemma P_zero (f : ℕ → ℂ) : P f 0 = 0 := by simp [P]

private lemma P_succ (f : ℕ → ℂ) (n : ℕ) : P f (n + 1) = P f n + f (n + 1) :=
  Finset.sum_Icc_succ_top (Nat.succ_pos n) f

private lemma trivial_bound (χ : ℕ → ℂ) (t : ℝ) (N : ℕ)
    (hχ : ∀ n : ℕ, ‖χ n‖ ≤ 1) : ‖F χ t N‖ ≤ 2 * Real.sqrt N := by
  unfold F
  induction N with
  | zero => simp [P_zero]
  | succ k ih =>
    rw [P_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_w]
    have h := mul_le_mul_of_nonneg_right (hχ (k + 1))
      (show 0 ≤ r (k + 1) by unfold r; positivity)
    linarith only [ih, h, step_bound k]

private def residual (χ : ℕ → ℂ) (t : ℝ) (n : ℕ) :=
  F χ t n - P χ n * w t (n + 1)

private lemma residual_step (χ : ℕ → ℂ) (M t : ℝ) (hM : 0 ≤ M)
    (hS : ∀ k, ‖P χ k‖ ≤ M) (k : ℕ) :
    ‖residual χ t (k + 1)‖ + M * (1 + 2 * |t|) * r (k + 1 + 1) ≤
      ‖residual χ t k‖ + M * (1 + 2 * |t|) * r (k + 1) := by
  have hid : residual χ t (k + 1) = residual χ t k +
      P χ (k + 1) * (w t (k + 1) - w t (k + 1 + 1)) := by
    unfold residual F
    rw [P_succ, P_succ χ]
    ring
  have hdiff : ‖w t (k + 1) - w t (k + 1 + 1)‖ ≤
      (1 + 2 * |t|) * (r (k + 1) - r (k + 1 + 1)) := by
    unfold w r
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
    exact variation t (by positivity) (Nat.cast_le.mpr (Nat.le_succ _))
  have hmul := mul_le_mul (hS (k + 1)) hdiff (norm_nonneg _) hM
  rw [← norm_mul] at hmul
  rw [hid]
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  linarith only [hmul]

private lemma abel_bound (χ : ℕ → ℂ) (M t : ℝ) (hM : 0 ≤ M)
    (hS : ∀ k, ‖P χ k‖ ≤ M) {K N : ℕ} (hKN : K ≤ N) :
    ‖F χ t N‖ ≤ ‖F χ t K‖ + (‖P χ K‖ + M * (1 + 2 * |t|)) * r (K + 1) := by
  let A := M * (1 + 2 * |t|)
  have hMA : M ≤ A := le_mul_of_one_le_right hM (by linarith [abs_nonneg t])
  have hmono : ‖residual χ t N‖ + A * r (N + 1) ≤
      ‖residual χ t K‖ + A * r (K + 1) := by
    induction N, hKN using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (residual_step χ M t hM hS k).trans ih
  have hend : ‖F χ t N‖ ≤ ‖residual χ t N‖ + A * r (N + 1) := by
    have h := norm_add_le (residual χ t N) (P χ N * w t (N + 1))
    unfold residual at h
    rw [sub_add_cancel, norm_mul, norm_w] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ((hS N).trans hMA)
      (by unfold r; positivity)))
  refine (hend.trans hmono).trans ?_
  have h := norm_sub_le (F χ t K) (P χ K * w t (K + 1))
  rw [norm_mul, norm_w] at h
  unfold residual A
  linarith only [h]

private lemma split_bound (χ : ℕ → ℂ) (M t : ℝ) (N : ℕ)
    (hM : 0 ≤ M) (hχ : ∀ n : ℕ, ‖χ n‖ ≤ 1) (hS : ∀ k, ‖P χ k‖ ≤ M) :
    ‖F χ t N‖ ≤ 4 * Real.sqrt (M * (1 + 2 * |t|)) := by
  let A := M * (1 + 2 * |t|)
  have hA : 0 ≤ A := by unfold A; positivity
  let K := Nat.floor A
  have hK : (K : ℝ) ≤ A := Nat.floor_le hA
  have hhead : ∀ n : ℕ, n ≤ K → ‖F χ t n‖ ≤ 2 * Real.sqrt A := by
    intro n hn
    exact (trivial_bound χ t n hχ).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((Nat.cast_le.mpr hn).trans hK)) (by norm_num))
  change ‖F χ t N‖ ≤ 4 * Real.sqrt A
  rcases le_total N K with hn | hn
  · linarith [hhead N hn, Real.sqrt_nonneg A]
  have hMA : M ≤ A := le_mul_of_one_le_right hM (by linarith [abs_nonneg t])
  have hupper : A ≤ (↑(K + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one A).le
  have htail : (‖P χ K‖ + A) * r (K + 1) ≤ 2 * Real.sqrt A := by
    unfold r
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < Real.sqrt (K + 1 : ℕ))]
    calc
      _ ≤ 2 * A := by linarith [hS K]
      _ = 2 * Real.sqrt A * Real.sqrt A := by rw [mul_assoc, Real.mul_self_sqrt hA]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hupper) (by positivity)
  refine (abel_bound χ M t hM hS hn).trans ?_
  exact (add_le_add (hhead K le_rfl) htail).trans_eq (by ring)

end

end OMA.S_mo_267200_aux

open OMA.S_mo_267200_aux in
theorem OMA.solution : type_of% @OMA.S_mo_267200.main := by
  intro χ M t N hM hχ hS
  refine le_min (trivial_bound χ t N hχ) (le_min ?_ (split_bound χ M t N hM hχ hS))
  have hd := abel_bound χ M t hM hS (Nat.zero_le N)
  simp only [F, P_zero, norm_zero, zero_add, r, Nat.cast_one, Real.sqrt_one, inv_one,
    mul_one] at hd
  exact hd
