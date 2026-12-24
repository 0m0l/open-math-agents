import OMAStatements.S_mo_88754
import Mathlib

namespace OMA.W3018
open Filter Topology

lemma summable_shift {y : ℝ} (hy : 1 < y) (c : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ) + c)^(-y)) := by
  have h := (Real.summable_nat_rpow (p := -y)).2 (by linarith)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ))^(-y)) c).2 h
  simpa [Nat.cast_add] using h2

noncomputable def Sc (c : ℕ) (σ0 : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ) + c)^(-σ0)

lemma Sc_nonneg (c : ℕ) (σ0 : ℝ) : 0 ≤ Sc c σ0 :=
  tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)

lemma tail_bound {c : ℕ} (hc : 1 ≤ c) {σ0 y : ℝ} (h1 : 1 < σ0) (hy : σ0 ≤ y) :
    ∑' n : ℕ, ((n:ℝ) + c)^(-y) ≤ Sc c σ0 * Real.exp ((σ0 - y) * Real.log c) := by
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  have e0 : Real.exp ((σ0 - y) * Real.log c) = (c:ℝ)^(σ0 - y) := by
    rw [Real.rpow_def_of_pos hc0, mul_comm]
  rw [e0, mul_comm, Sc, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (summable_shift (by linarith) c)
    ((summable_shift h1 c).mul_left _)
  intro n
  have hpos : (0:ℝ) < (n:ℝ) + c := by positivity
  have e : ((n:ℝ) + c)^(-y) = ((n:ℝ) + c)^(σ0 - y) * ((n:ℝ) + c)^(-σ0) := by
    rw [← Real.rpow_add hpos]; ring_nf
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos.le _)
  exact Real.rpow_le_rpow_of_nonpos hc0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)

lemma norm_inv_cpow_pos {y : ℝ} (hy : 0 < y) (x : ℂ) : ‖1 / ((y:ℂ))^x‖ = y^(-x.re) := by
  rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hy, Real.rpow_neg hy.le, one_div]

lemma norm_term (n c : ℕ) (hc : 1 ≤ c) (x : ℂ) :
    ‖1 / ((n:ℂ) + (c:ℂ))^x‖ = ((n:ℝ) + c)^(-x.re) := by
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have h : ((n:ℂ) + (c:ℂ)) = (((n:ℝ) + c : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_inv_cpow_pos (by positivity)]

lemma zeta_hasSum1 {x : ℂ} (hx : 1 < x.re) :
    HasSum (fun n : ℕ => 1 / ((n:ℂ) + 1)^x) (riemannZeta x) := by
  have hs : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1)^x) := by
    apply Summable.of_norm
    refine (summable_shift hx 1).congr (fun n => ?_)
    have := norm_term n 1 le_rfl x
    simp only [Nat.cast_one] at this
    rw [this]; norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hx]
  exact hs.hasSum

lemma zeta_hasSum2 {x : ℂ} (hx : 1 < x.re) :
    HasSum (fun n : ℕ => 1 / ((n:ℂ) + (2:ℕ))^x) (riemannZeta x - 1) := by
  have h := (hasSum_nat_add_iff' 1).2 (zeta_hasSum1 hx)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Complex.one_cpow,
    div_one] at h
  refine h.congr_fun (fun n => ?_)
  push_cast; ring_nf

lemma zeta_hasSum3 {x : ℂ} (hx : 1 < x.re) :
    HasSum (fun n : ℕ => 1 / ((n:ℂ) + (3:ℕ))^x) (riemannZeta x - 1 - 1 / (2:ℂ)^x) := by
  have h := (hasSum_nat_add_iff' 1).2 (zeta_hasSum2 hx)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add] at h
  refine h.congr_fun (fun n => ?_)
  push_cast; ring_nf

lemma norm_tsum_shift {c : ℕ} (hc : 1 ≤ c) {x : ℂ} {σ0 : ℝ} (h1 : 1 < σ0) (hx : σ0 ≤ x.re)
    {a : ℂ} (hs : HasSum (fun n : ℕ => 1 / ((n:ℂ) + (c:ℕ))^x) a) :
    ‖a‖ ≤ Sc c σ0 * Real.exp ((σ0 - x.re) * Real.log c) := by
  have hx1 : 1 < x.re := by linarith
  have hn : Summable (fun n : ℕ => ‖1 / ((n:ℂ) + (c:ℕ))^x‖) := by
    refine (summable_shift hx1 c).congr (fun n => ?_)
    rw [norm_term n c hc x]
  calc ‖a‖ = ‖∑' n : ℕ, 1 / ((n:ℂ) + (c:ℕ))^x‖ := by rw [hs.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖1 / ((n:ℂ) + (c:ℕ))^x‖ := norm_tsum_le_tsum_norm hn
    _ = ∑' n : ℕ, ((n:ℝ) + c)^(-x.re) := by
        congr 1; ext n; rw [norm_term n c hc x]
    _ ≤ _ := tail_bound hc h1 hx

lemma norm_zeta_sub_one_le {x : ℂ} {σ0 : ℝ} (h1 : 1 < σ0) (hx : σ0 ≤ x.re) :
    ‖riemannZeta x - 1‖ ≤ Sc 2 σ0 * Real.exp ((σ0 - x.re) * Real.log 2) := by
  have := norm_tsum_shift (c := 2) (by norm_num) h1 hx (zeta_hasSum2 (by linarith))
  simpa using this

lemma norm_zeta_sub_two_le {x : ℂ} {σ0 : ℝ} (h1 : 1 < σ0) (hx : σ0 ≤ x.re) :
    ‖riemannZeta x - 1 - 1 / (2:ℂ)^x‖ ≤ Sc 3 σ0 * Real.exp ((σ0 - x.re) * Real.log 3) := by
  have := norm_tsum_shift (c := 3) (by norm_num) h1 hx (zeta_hasSum3 (by linarith))
  simpa using this

lemma norm_sin_le' (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  rw [norm_div, norm_mul, Complex.norm_I, mul_one]
  have : ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ ≤
      Real.exp z.im + Real.exp (-z.im) := by
    rw [← h1, ← h2]; exact norm_sub_le _ _
  have h3 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.2 (le_abs_self _)
  have h4 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.2 (neg_le_abs _)
  simp only [Complex.norm_ofNat]
  linarith

lemma norm_sin_ge' (z : ℂ) : (Real.exp |z.im| - 1) / 2 ≤ ‖Complex.sin z‖ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  rw [norm_div, norm_mul, Complex.norm_I, mul_one]
  simp only [Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have ha : |Real.exp z.im - Real.exp (-z.im)| ≤
      ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ := by
    rw [← h1, ← h2]; exact abs_norm_sub_norm_le _ _
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h]
    have : Real.exp (-z.im) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := le_abs_self (Real.exp z.im - Real.exp (-z.im))
    linarith
  · rw [abs_of_nonpos h]
    have : Real.exp z.im ≤ 1 := Real.exp_le_one_iff.2 h
    have := neg_abs_le (Real.exp z.im - Real.exp (-z.im))
    linarith

lemma two_cpow (x : ℂ) : (2:ℂ)^x = Complex.exp ((Real.log 2 : ℂ) * x) := by
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, Complex.ofReal_log (by norm_num)]
  norm_num

lemma norm_inv_two_cpow (x : ℂ) : ‖1 / (2:ℂ)^x‖ = Real.exp (-(x.re * Real.log 2)) := by
  rw [two_cpow, one_div, ← Complex.exp_neg, Complex.norm_exp]
  congr 1
  rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

lemma norm_log_le (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  have := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re, Complex.log_im] at this
  linarith [Complex.abs_arg_le_pi z]

lemma norm_log_ge (z : ℂ) : |Real.log ‖z‖| ≤ ‖Complex.log z‖ := by
  have := Complex.abs_re_le_norm (Complex.log z)
  rwa [Complex.log_re] at this

end OMA.W3018

namespace OMA.W3018
open Filter Topology OMA.S_mo_88754

noncomputable def uu (s : ℂ) : ℂ := Complex.exp (s * (Real.pi * Complex.I - Real.log 2))
noncomputable def ww (s : ℂ) : ℂ := Complex.exp (-(s * (Real.pi * Complex.I + Real.log 2)))
noncomputable def rem (s : ℂ) (i : ℕ) : ℂ :=
  Complex.sin ((↑(i+1 : ℕ) : ℂ) * (Real.pi * s)) *
    (riemannZeta ((↑(i+1 : ℕ) : ℂ) * s) - 1 - 1 / (2:ℂ)^((↑(i+1 : ℕ) : ℂ) * s)) / (↑(i+1 : ℕ) : ℂ)

lemma weighted_eq (s : ℂ) (i : ℕ) :
    weighted s i = (Complex.I / 2) * ((ww s)^(i+1) - (uu s)^(i+1)) / (↑(i+1 : ℕ) : ℂ)
      + rem s i := by
  unfold weighted coeff rem uu ww
  set k : ℂ := (↑(i+1 : ℕ) : ℂ) with hk
  have hk0 : k ≠ 0 := by rw [hk]; exact_mod_cast Nat.succ_ne_zero i
  have e1 : Complex.exp (-(s * (↑Real.pi * Complex.I + ↑(Real.log 2)))) ^ (i+1) =
      Complex.exp (-(k * (↑Real.pi * s)) * Complex.I) * Complex.exp (-((Real.log 2 : ℂ) * (k * s))) := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; rw [hk]; push_cast; ring
  have e2 : Complex.exp (s * (↑Real.pi * Complex.I - ↑(Real.log 2))) ^ (i+1) =
      Complex.exp ((k * (↑Real.pi * s)) * Complex.I) * Complex.exp (-((Real.log 2 : ℂ) * (k * s))) := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; rw [hk]; push_cast; ring
  rw [e1, e2, two_cpow, Complex.sin, Complex.exp_neg ((Real.log 2 : ℂ) * (k * s))]
  field_simp
  ring

lemma re_k (s : ℂ) (i : ℕ) : ((↑(i+1 : ℕ) : ℂ) * s).re = ((i:ℝ)+1) * s.re := by
  simp [Complex.mul_re]

lemma abs_im_k (s : ℂ) (i : ℕ) :
    |((↑(i+1 : ℕ) : ℂ) * (Real.pi * s)).im| = ((i:ℝ)+1) * (Real.pi * |s.im|) := by
  have : ((↑(i+1 : ℕ) : ℂ) * (Real.pi * s)).im = ((i:ℝ)+1) * (Real.pi * s.im) := by
    simp [Complex.mul_im]
  rw [this, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity)]

lemma norm_k (i : ℕ) : ‖(↑(i+1 : ℕ) : ℂ)‖ = (i:ℝ) + 1 := by
  rw [Complex.norm_natCast]; push_cast; ring

lemma coeff_bound {s : ℂ} {σ0 : ℝ} (h1 : 1 < σ0) (hs : σ0 ≤ s.re) (i : ℕ) :
    ‖coeff s i‖ ≤ Sc 2 σ0 * (Real.exp (-(σ0 * Real.log 2)))^i := by
  unfold coeff
  have hi : (1:ℝ) ≤ (i:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hre : σ0 ≤ ((↑(i+1 : ℕ) : ℂ) * s).re := by
    rw [re_k]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hz := norm_zeta_sub_one_le h1 hre
  rw [re_k] at hz
  rw [norm_div, norm_k, div_le_iff₀ (by linarith), ← Real.exp_nat_mul]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS := Sc_nonneg 2 σ0
  have he : Real.exp ((σ0 - ((i:ℝ) + 1) * s.re) * Real.log 2) ≤
      Real.exp ((i:ℝ) * -(σ0 * Real.log 2)) := by
    apply Real.exp_le_exp.2
    have h3 : ((i:ℝ)+1) * σ0 ≤ ((i:ℝ)+1) * s.re := mul_le_mul_of_nonneg_left hs (by linarith)
    have h2 : σ0 - ((i:ℝ)+1) * s.re ≤ (i:ℝ) * -σ0 := by linarith
    rw [show (i:ℝ) * -(σ0 * Real.log 2) = ((i:ℝ) * -σ0) * Real.log 2 by ring]
    exact mul_le_mul_of_nonneg_right h2 hl.le
  calc ‖riemannZeta (↑(i + 1) * s) - 1‖ ≤ Sc 2 σ0 * Real.exp ((σ0 - ((i:ℝ) + 1) * s.re) * Real.log 2) := hz
    _ ≤ Sc 2 σ0 * Real.exp ((i:ℝ) * -(σ0 * Real.log 2)) := mul_le_mul_of_nonneg_left he hS
    _ ≤ _ := by
        have := mul_nonneg hS (Real.exp_pos ((i:ℝ) * -(σ0 * Real.log 2))).le
        nlinarith

lemma rem_bound {s : ℂ} {σ0 : ℝ} (h1 : 1 < σ0) (hs : σ0 ≤ s.re)
    (ht : Real.pi * |s.im| ≤ σ0 * Real.log 2) (i : ℕ) :
    ‖rem s i‖ ≤ Sc 3 σ0 * Real.exp (σ0 * Real.log 2) *
      (Real.exp (σ0 * (Real.log 2 - Real.log 3)))^i := by
  unfold rem
  have hi : (1:ℝ) ≤ (i:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hre : σ0 ≤ ((↑(i+1 : ℕ) : ℂ) * s).re := by
    rw [re_k]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hz := norm_zeta_sub_two_le h1 hre
  rw [re_k] at hz
  have hsin := norm_sin_le' ((↑(i+1 : ℕ) : ℂ) * (Real.pi * s))
  rw [abs_im_k] at hsin
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hS := Sc_nonneg 3 σ0
  have hsin2 : ‖Complex.sin ((↑(i+1 : ℕ) : ℂ) * (Real.pi * s))‖ ≤
      Real.exp (((i:ℝ)+1) * (σ0 * Real.log 2)) :=
    hsin.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht (by linarith)))
  have hz2 : ‖riemannZeta ((↑(i+1 : ℕ) : ℂ) * s) - 1 - 1 / (2:ℂ)^((↑(i+1 : ℕ) : ℂ) * s)‖ ≤
      Sc 3 σ0 * Real.exp ((σ0 - ((i:ℝ) + 1) * σ0) * Real.log 3) := by
    refine hz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hS)
    have h3 : ((i:ℝ)+1) * σ0 ≤ ((i:ℝ)+1) * s.re := mul_le_mul_of_nonneg_left hs (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hl3.le
  rw [norm_div, norm_mul, norm_k, div_le_iff₀ (by linarith), ← Real.exp_nat_mul]
  have hprod := mul_le_mul hsin2 hz2 (norm_nonneg _) (Real.exp_pos _).le
  have heq : Real.exp (((i:ℝ)+1) * (σ0 * Real.log 2)) *
      (Sc 3 σ0 * Real.exp ((σ0 - ((i:ℝ) + 1) * σ0) * Real.log 3)) =
      Sc 3 σ0 * Real.exp (σ0 * Real.log 2) * Real.exp ((i:ℝ) * (σ0 * (Real.log 2 - Real.log 3))) := by
    rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [heq] at hprod
  have := mul_nonneg (mul_nonneg hS (Real.exp_pos (σ0 * Real.log 2)).le)
    (Real.exp_pos ((i:ℝ) * (σ0 * (Real.log 2 - Real.log 3)))).le
  nlinarith

lemma weighted_bound {s : ℂ} (h1 : 1 < s.re) (i : ℕ) :
    ‖weighted s i‖ ≤ Sc 2 s.re * Real.exp (Real.pi * |s.im|) *
      (Real.exp (Real.pi * |s.im| - s.re * Real.log 2))^i := by
  unfold weighted
  have hsin := norm_sin_le' ((↑(i+1 : ℕ) : ℂ) * (Real.pi * s))
  rw [abs_im_k] at hsin
  have hc := coeff_bound h1 le_rfl i
  rw [norm_mul]
  have hS := Sc_nonneg 2 s.re
  have hprod := mul_le_mul hsin hc (norm_nonneg _) (Real.exp_pos _).le
  have heq : Real.exp (((i:ℝ)+1) * (Real.pi * |s.im|)) *
      (Sc 2 s.re * Real.exp (-(s.re * Real.log 2)) ^ i) =
      Sc 2 s.re * Real.exp (Real.pi * |s.im|) *
      (Real.exp (Real.pi * |s.im| - s.re * Real.log 2))^i := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_left_comm, mul_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 2; ring
  rw [heq] at hprod
  exact hprod

end OMA.W3018

namespace OMA.W3018
open Filter Topology OMA.S_mo_88754

lemma weighted_lower {s : ℂ} (h1 : 1 < s.re) (hge : s.re * Real.log 2 ≤ Real.pi * |s.im|)
    (i : ℕ)
    (hi : 2 * Sc 3 s.re * Real.exp (s.re * Real.log 3) *
      Real.exp (((i:ℝ)+1) * -(s.re * (Real.log 3 - Real.log 2))) ≤ 1) :
    1 / (8 * ((i:ℝ)+1)) ≤ ‖weighted s i‖ := by
  have hk1 : (1:ℝ) ≤ (i:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hre : s.re ≤ ((↑(i+1:ℕ):ℂ) * s).re := by rw [re_k]; nlinarith
  have hz := norm_zeta_sub_two_le h1 hre
  rw [re_k] at hz
  set a := Real.exp (-(((i:ℝ)+1) * s.re * Real.log 2)) with ha
  have hS := Sc_nonneg 3 s.re
  have hE : Sc 3 s.re * Real.exp ((s.re - ((i:ℝ)+1) * s.re) * Real.log 3) ≤ a / 2 := by
    have h2 := mul_le_mul_of_nonneg_right hi (Real.exp_pos (-(((i:ℝ)+1) * s.re * Real.log 2))).le
    have heq : Real.exp (s.re * Real.log 3) *
        Real.exp (((i:ℝ)+1) * -(s.re * (Real.log 3 - Real.log 2))) *
        Real.exp (-(((i:ℝ)+1) * s.re * Real.log 2)) =
        Real.exp ((s.re - ((i:ℝ)+1) * s.re) * Real.log 3) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have : 2 * Sc 3 s.re * Real.exp (s.re * Real.log 3) *
        Real.exp (((i:ℝ)+1) * -(s.re * (Real.log 3 - Real.log 2))) *
        Real.exp (-(((i:ℝ)+1) * s.re * Real.log 2)) =
        2 * (Sc 3 s.re * Real.exp ((s.re - ((i:ℝ)+1) * s.re) * Real.log 3)) := by
      rw [← heq]; ring
    rw [this, one_mul] at h2
    linarith
  have hp : ‖1 / (2:ℂ)^((↑(i+1:ℕ):ℂ) * s)‖ = a := by
    rw [norm_inv_two_cpow, re_k, ha]
  have hzeta : a / 2 ≤ ‖riemannZeta ((↑(i+1:ℕ):ℂ) * s) - 1‖ := by
    have := norm_sub_le (riemannZeta ((↑(i+1:ℕ):ℂ) * s) - 1)
      (riemannZeta ((↑(i+1:ℕ):ℂ) * s) - 1 - 1 / (2:ℂ)^((↑(i+1:ℕ):ℂ) * s))
    rw [show riemannZeta ((↑(i+1:ℕ):ℂ) * s) - 1 -
      (riemannZeta ((↑(i+1:ℕ):ℂ) * s) - 1 - 1 / (2:ℂ)^((↑(i+1:ℕ):ℂ) * s)) =
      1 / (2:ℂ)^((↑(i+1:ℕ):ℂ) * s) by ring, hp] at this
    linarith
  have hsin := norm_sin_ge' ((↑(i+1:ℕ):ℂ) * (Real.pi * s))
  rw [abs_im_k] at hsin
  set b := Real.exp (((i:ℝ)+1) * (Real.pi * |s.im|)) with hb
  have hab : 1 ≤ a * b := by
    rw [ha, hb, ← Real.exp_add]
    apply Real.one_le_exp
    have := mul_le_mul_of_nonneg_left hge (by linarith : (0:ℝ) ≤ (i:ℝ)+1)
    nlinarith
  have hb2 : 2 ≤ b := by
    rw [hb]
    have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have : Real.log 2 ≤ ((i:ℝ)+1) * (Real.pi * |s.im|) := by
      have := mul_le_mul_of_nonneg_left hge (by linarith : (0:ℝ) ≤ (i:ℝ)+1)
      have hks : 1 ≤ ((i:ℝ)+1) * s.re := by nlinarith
      have := mul_le_mul_of_nonneg_right hks hl2.le
      linarith
    calc (2:ℝ) = Real.exp (Real.log 2) := h2.symm
      _ ≤ _ := Real.exp_le_exp.2 this
  have ha0 : 0 < a := Real.exp_pos _
  have hX : 1 / 8 ≤ ‖Complex.sin ((↑(i+1:ℕ):ℂ) * (Real.pi * s))‖ *
      ‖riemannZeta ((↑(i+1:ℕ):ℂ) * s) - 1‖ := by
    have h3 : b / 4 ≤ ‖Complex.sin ((↑(i+1:ℕ):ℂ) * (Real.pi * s))‖ := by linarith
    have h4 := mul_le_mul h3 hzeta (by positivity) (norm_nonneg _)
    have : b / 4 * (a / 2) = (a * b) / 8 := by ring
    linarith
  unfold weighted coeff
  rw [norm_mul, norm_div, norm_k, ← mul_div_assoc]
  calc 1 / (8 * ((i:ℝ)+1)) = (1/8) / ((i:ℝ)+1) := by rw [div_div]
    _ ≤ _ := div_le_div_of_nonneg_right hX (by linarith)

lemma partA {s : ℂ} (h1 : 1 < s.re) :
    Summable (coeff s) ∧ (Summable (weighted s) ↔ sector s) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨?_, ⟨fun hsum => ?_, fun hsec => ?_⟩⟩
  · refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left (Sc 2 s.re))
      (fun i => coeff_bound h1 le_rfl i)
    rw [Real.exp_lt_one_iff]; nlinarith
  · by_contra hns
    have hge : s.re * Real.log 2 ≤ Real.pi * |s.im| := by
      unfold sector at hns; push Not at hns; have := hns h1; linarith
    have hn : Summable (fun i => ‖weighted s i‖) := summable_norm_iff.2 hsum
    set ρ := Real.exp (-(s.re * (Real.log 3 - Real.log 2))) with hρ
    have hρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff]; nlinarith
    have hev : ∀ᶠ i : ℕ in atTop, 2 * Sc 3 s.re * Real.exp (s.re * Real.log 3) * ρ^(i+1) < 1 := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hρ1
      have h2 := (h0.comp (tendsto_add_atTop_nat 1)).const_mul (2 * Sc 3 s.re * Real.exp (s.re * Real.log 3))
      rw [mul_zero] at h2
      exact h2.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hlow : ∀ i, 1 / (8 * (((i + N : ℕ):ℝ)+1)) ≤ ‖weighted s (i + N)‖ := by
      intro i
      apply weighted_lower h1 hge
      have := (hN (i + N) (by omega)).le
      rw [hρ, ← Real.exp_nat_mul] at this
      push_cast at this ⊢
      convert this using 3
    have hs2 : Summable (fun i => ‖weighted s (i + N)‖) := (summable_nat_add_iff N).2 hn
    have hs3 : Summable (fun i : ℕ => 1 / (8 * (((i + N : ℕ):ℝ)+1))) :=
      Summable.of_nonneg_of_le (fun i => by positivity) hlow hs2
    have hs4 : Summable (fun i : ℕ => 1 / ((((i + N : ℕ):ℝ)+1))) := by
      refine (hs3.mul_left 8).congr (fun i => ?_)
      field_simp
    have hs5 : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)) :=
      (summable_nat_add_iff (f := fun j : ℕ => 1 / ((j:ℝ)+1)) N).1 hs4
    have hs6 : Summable (fun j : ℕ => 1 / ((j:ℝ))) := by
      refine (summable_nat_add_iff (f := fun j : ℕ => 1 / ((j:ℝ))) 1).1 ?_
      refine hs5.congr (fun j => ?_)
      push_cast; ring
    exact Real.not_summable_one_div_natCast hs6
  · refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left
        (Sc 2 s.re * Real.exp (Real.pi * |s.im|)))
      (fun i => weighted_bound h1 i)
    rw [Real.exp_lt_one_iff]
    have := hsec.2
    linarith

end OMA.W3018

namespace OMA.W3018
open Filter Topology OMA.S_mo_88754

lemma root_mul : root * ((Real.log 2 : ℂ) + Real.pi * Complex.I) = 4 * Real.pi * Complex.I := by
  unfold root
  have h : ((Real.log 2 : ℂ) + Real.pi * Complex.I) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im] at this
    have := Real.pi_pos
    linarith
  field_simp

lemma root_eqs : root.re * Real.log 2 - root.im * Real.pi = 0 ∧
    root.re * Real.pi + root.im * Real.log 2 = 4 * Real.pi := by
  have h := root_mul
  generalize Real.log 2 = L at h ⊢
  generalize root = r at h ⊢
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [Complex.mul_re, Complex.mul_im] at h1 h2
  constructor <;> linarith

lemma root_im_eq : Real.pi * root.im = root.re * Real.log 2 := by
  linarith [root_eqs.1]

lemma root_re_gt : 1 < root.re := by
  obtain ⟨h1, h2⟩ := root_eqs
  have hp := Real.pi_gt_three
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  -- x (π² + L²) = 4π²
  have hx : root.re * (Real.pi^2 + Real.log 2 ^ 2) = 4 * Real.pi^2 := by
    have : root.im * Real.pi = root.re * Real.log 2 := by linarith
    have e : root.re * (Real.pi^2 + Real.log 2 ^ 2) =
        Real.pi * (root.re * Real.pi + root.im * Real.log 2) +
        Real.log 2 * (root.re * Real.log 2 - root.im * Real.pi) := by ring
    rw [e, h1, h2]; ring
  by_contra hc
  push Not at hc
  have hpos : 0 < Real.pi^2 + Real.log 2 ^ 2 := by positivity
  have : root.re * (Real.pi^2 + Real.log 2 ^ 2) ≤ 1 * (Real.pi^2 + Real.log 2 ^ 2) :=
    mul_le_mul_of_nonneg_right hc hpos.le
  nlinarith

lemma root_im_pos : 0 < root.im := by
  have h := root_im_eq
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := root_re_gt
  have : 0 < root.re * Real.log 2 := by nlinarith
  by_contra hc; push Not at hc
  nlinarith [Real.pi_pos]

lemma ww_root : ww root = 1 := by
  unfold ww
  have : root * (↑Real.pi * Complex.I + ↑(Real.log 2)) = (2:ℕ) * (2 * Real.pi * Complex.I) := by
    rw [show (↑Real.pi * Complex.I + ↑(Real.log 2)) = ((Real.log 2 : ℂ) + Real.pi * Complex.I) by ring,
      root_mul]; push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]

lemma norm_uu (s : ℂ) : ‖uu s‖ = Real.exp (-(Real.pi * s.im) - s.re * Real.log 2) := by
  unfold uu
  rw [Complex.norm_exp]
  congr 1
  generalize Real.log 2 = L
  simp [Complex.mul_re]
  ring

lemma rem_summable_bound {s : ℂ} {σ0 : ℝ} (h1 : 1 < σ0) (hs : σ0 ≤ s.re)
    (ht : Real.pi * |s.im| ≤ σ0 * Real.log 2) :
    HasSum (fun i : ℕ => Sc 3 σ0 * Real.exp (σ0 * Real.log 2) *
      (Real.exp (σ0 * (Real.log 2 - Real.log 3)))^i)
      (Sc 3 σ0 * Real.exp (σ0 * Real.log 2) * (1 - Real.exp (σ0 * (Real.log 2 - Real.log 3)))⁻¹) := by
  apply HasSum.mul_left
  apply hasSum_geometric_of_lt_one (Real.exp_pos _).le
  rw [Real.exp_lt_one_iff]
  have : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  nlinarith

lemma rem_summable {s : ℂ} {σ0 : ℝ} (h1 : 1 < σ0) (hs : σ0 ≤ s.re)
    (ht : Real.pi * |s.im| ≤ σ0 * Real.log 2) : Summable (rem s) :=
  Summable.of_norm_bounded (rem_summable_bound h1 hs ht).summable (fun i => rem_bound h1 hs ht i)

lemma pow_div_bound (u : ℂ) (i : ℕ) : ‖u^(i+1) / (↑(i+1:ℕ):ℂ)‖ ≤ ‖u‖^(i+1) := by
  rw [norm_div, norm_pow, norm_k]
  apply div_le_self (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) i]

lemma pow_div_summable {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun i : ℕ => u^(i+1) / (↑(i+1:ℕ):ℂ)) := by
  refine Summable.of_norm_bounded ?_ (fun i => pow_div_bound u i)
  have := (summable_geometric_of_lt_one (norm_nonneg u) hu).mul_left ‖u‖
  refine this.congr (fun i => ?_)
  ring

lemma norm_uu_root_lt : ‖uu root‖ < 1 := by
  rw [norm_uu, Real.exp_lt_one_iff, root_im_eq]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := root_re_gt
  nlinarith

lemma partB :
    ∃ c : ℂ, Tendsto (fun N => (2/Complex.I)*(∑ i ∈ Finset.range N, weighted root i)
      - ↑(harmonicSum N)) atTop (𝓝 c) ∧
      ∀ d : ℂ, ¬ Tendsto (fun N => ∑ i ∈ Finset.range N, weighted root i) atTop (𝓝 d) := by
  set f : ℕ → ℂ := fun i => -((uu root)^(i+1) / (↑(i+1:ℕ):ℂ)) + (2/Complex.I) * rem root i with hf
  have hrt : Real.pi * |root.im| ≤ root.re * Real.log 2 := by
    rw [abs_of_pos root_im_pos, root_im_eq]
  have hfs : Summable f :=
    ((pow_div_summable norm_uu_root_lt).neg).add
      ((rem_summable root_re_gt le_rfl hrt).mul_left _)
  have hterm : ∀ i : ℕ, (2/Complex.I) * weighted root i - (1 / ((i:ℂ)+1)) = f i := by
    intro i
    rw [weighted_eq, ww_root, hf]
    have hk : ((↑(i+1:ℕ):ℂ)) = (i:ℂ) + 1 := by push_cast; ring
    rw [hk]
    have hk0 : (i:ℂ) + 1 ≠ 0 := by
      have : ((i:ℂ) + 1) = ((i+1:ℕ):ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast Nat.succ_ne_zero i
    field_simp
    push_cast
    ring
  have hsum : ∀ N, (2/Complex.I)*(∑ i ∈ Finset.range N, weighted root i) - ↑(harmonicSum N) =
      ∑ i ∈ Finset.range N, f i := by
    intro N
    unfold harmonicSum
    rw [Finset.mul_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hT : Tendsto (fun N => (2/Complex.I)*(∑ i ∈ Finset.range N, weighted root i)
      - ↑(harmonicSum N)) atTop
      (𝓝 (∑' i, f i)) := by
    simp_rw [hsum]
    exact hfs.hasSum.tendsto_sum_nat
  refine ⟨_, hT, fun d hd => ?_⟩
  have h2 : Tendsto (fun N => ((harmonicSum N : ℝ) : ℂ)) atTop
      (𝓝 ((2/Complex.I) * d - ∑' i, f i)) := by
    have := (hd.const_mul (2/Complex.I)).sub hT
    refine this.congr (fun N => ?_)
    ring
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  have h4 : Tendsto harmonicSum atTop (𝓝 ((2/Complex.I) * d - ∑' i, f i).re) := by
    refine h3.congr (fun N => ?_)
    simp
  have h5 : Tendsto harmonicSum atTop atTop := by
    unfold harmonicSum
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact not_tendsto_nhds_of_tendsto_atTop h5 _ h4

end OMA.W3018

namespace OMA.W3018
open Filter Topology OMA.S_mo_88754

lemma ray_re (t : ℝ) : (root + (t:ℂ)).re = root.re + t := by simp

lemma ray_im (t : ℝ) : (root + (t:ℂ)).im = root.im := by simp

lemma sector_ray {t : ℝ} (ht : 0 < t) : sector (root + (t:ℂ)) := by
  unfold sector
  rw [ray_re, ray_im, abs_of_pos root_im_pos, root_im_eq]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := root_re_gt
  constructor
  · linarith
  · nlinarith

lemma ww_ray (t : ℝ) : ww (root + (t:ℂ)) =
    Complex.exp (-((t:ℂ) * (Real.pi * Complex.I + Real.log 2))) := by
  have h := ww_root
  unfold ww at h ⊢
  rw [add_mul, neg_add, Complex.exp_add, h, one_mul]

lemma norm_ww_ray (t : ℝ) : ‖ww (root + (t:ℂ))‖ = Real.exp (-(t * Real.log 2)) := by
  rw [ww_ray, Complex.norm_exp]
  congr 1
  generalize Real.log 2 = L
  simp [Complex.mul_re]

lemma norm_uu_ray {t : ℝ} (ht : 0 ≤ t) : ‖uu (root + (t:ℂ))‖ ≤ 1 / 2 := by
  rw [norm_uu, ray_re, ray_im, root_im_eq]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := root_re_gt
  have h2 : Real.exp (-(Real.log 2)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [← h2]
  apply Real.exp_le_exp.2
  nlinarith

lemma hasSum_G {s : ℂ} (hw : ‖ww s‖ < 1) (hu : ‖uu s‖ < 1) (hr : Summable (rem s)) :
    HasSum (weighted s) ((Complex.I / 2) * (Complex.log (1 - uu s) - Complex.log (1 - ww s))
      + ∑' i, rem s i) := by
  have hw' : HasSum (fun i : ℕ => (ww s)^(i+1) / (↑(i+1:ℕ):ℂ)) (-Complex.log (1 - ww s)) := by
    have := Complex.hasSum_taylorSeries_neg_log' hw
    refine this.congr_fun (fun i => ?_)
    push_cast; ring
  have hu' : HasSum (fun i : ℕ => (uu s)^(i+1) / (↑(i+1:ℕ):ℂ)) (-Complex.log (1 - uu s)) := by
    have := Complex.hasSum_taylorSeries_neg_log' hu
    refine this.congr_fun (fun i => ?_)
    push_cast; ring
  have h := ((hw'.sub hu').mul_left (Complex.I / 2)).add hr.hasSum
  rw [show (Complex.I / 2) * (Complex.log (1 - uu s) - Complex.log (1 - ww s)) + ∑' i, rem s i =
    (Complex.I / 2) * (-Complex.log (1 - ww s) - -Complex.log (1 - uu s)) + ∑' i, rem s i by ring]
  refine h.congr_fun (fun i => ?_)
  rw [weighted_eq]
  ring

noncomputable def Crem : ℝ := Sc 3 root.re * Real.exp (root.re * Real.log 2) *
  (1 - Real.exp (root.re * (Real.log 2 - Real.log 3)))⁻¹

lemma rem_ray_props {t : ℝ} (ht : 0 ≤ t) :
    Summable (rem (root + (t:ℂ))) ∧ ‖∑' i, rem (root + (t:ℂ)) i‖ ≤ Crem := by
  have h1 := root_re_gt
  have hs : root.re ≤ (root + (t:ℂ)).re := by rw [ray_re]; linarith
  have hti : Real.pi * |(root + (t:ℂ)).im| ≤ root.re * Real.log 2 := by
    rw [ray_im, abs_of_pos root_im_pos, root_im_eq]
  exact ⟨rem_summable h1 hs hti,
    tsum_of_norm_bounded (rem_summable_bound h1 hs hti) (fun i => rem_bound h1 hs hti i)⟩

lemma G_close {t : ℝ} (ht : 0 < t) :
    HasSum (weighted (root + (t:ℂ)))
      ((Complex.I / 2) * (Complex.log (1 - uu (root + (t:ℂ))) - Complex.log (1 - ww (root + (t:ℂ))))
      + ∑' i, rem (root + (t:ℂ)) i) ∧
    ‖((Complex.I / 2) * (Complex.log (1 - uu (root + (t:ℂ))) - Complex.log (1 - ww (root + (t:ℂ))))
      + ∑' i, rem (root + (t:ℂ)) i) - (-(Complex.I / 2)) * Complex.log (1 - ww (root + (t:ℂ)))‖
      ≤ 3/8 + Crem := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : ‖ww (root + (t:ℂ))‖ < 1 := by
    rw [norm_ww_ray, Real.exp_lt_one_iff]; nlinarith
  have hu := norm_uu_ray ht.le
  obtain ⟨hr, hrb⟩ := rem_ray_props ht.le
  refine ⟨hasSum_G hw (by linarith) hr, ?_⟩
  have e : ((Complex.I / 2) * (Complex.log (1 - uu (root + (t:ℂ))) - Complex.log (1 - ww (root + (t:ℂ))))
      + ∑' i, rem (root + (t:ℂ)) i) - (-(Complex.I / 2)) * Complex.log (1 - ww (root + (t:ℂ))) =
      (Complex.I / 2) * Complex.log (1 + (-(uu (root + (t:ℂ))))) + ∑' i, rem (root + (t:ℂ)) i := by
    ring_nf
  rw [e]
  have hlog := Complex.norm_log_one_add_half_le_self (z := -(uu (root + (t:ℂ)))) (by rw [norm_neg]; exact hu)
  rw [norm_neg] at hlog
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by simp
  calc _ ≤ ‖(Complex.I / 2) * Complex.log (1 + (-(uu (root + (t:ℂ)))))‖ + ‖∑' i, rem (root + (t:ℂ)) i‖ :=
        norm_add_le _ _
    _ ≤ 1 / 2 * ((3/2) * (1/2)) + Crem := by
        rw [norm_mul, hI]
        have : (3/2) * ‖uu (root + (t:ℂ))‖ ≤ (3/2) * (1/2) := by linarith
        nlinarith [norm_nonneg (Complex.log (1 + -uu (root + ↑t)))]
    _ = 3/8 + Crem := by ring

lemma log_abs_le {a y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hay : a ≤ y) (hy : y ≤ 2) :
    |Real.log y| ≤ Real.log 2 + |Real.log a| := by
  have hy0 : 0 < y := lt_of_lt_of_le ha hay
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt 1 y with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_log hy0 hy
    linarith [abs_nonneg (Real.log a)]
  · rw [abs_of_neg (Real.log_neg hy0 h), abs_of_nonpos (Real.log_nonpos ha.le ha1)]
    have := Real.log_le_log ha hay
    linarith

lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-x) := Real.exp_pos _
  nlinarith

end OMA.W3018

namespace OMA.W3018
open Filter Topology OMA.S_mo_88754

lemma Z_analytic : AnalyticAt ℂ (fun s => ∑' i, coeff s i) root := by
  set σ1 := (1 + root.re) / 2 with hσ1
  have hr := root_re_gt
  have h1 : 1 < σ1 := by rw [hσ1]; linarith
  have hU : IsOpen {s : ℂ | σ1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (fun s => ∑' i, coeff s i) {s : ℂ | σ1 < s.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := fun i s => coeff s i)
      ((summable_geometric_of_lt_one (Real.exp_pos (-(σ1 * Real.log 2))).le ?_).mul_left (Sc 2 σ1)) ?_ hU ?_
    · rw [Real.exp_lt_one_iff]
      have := Real.log_pos (by norm_num : (1:ℝ) < 2)
      nlinarith
    · intro i w hw
      have hw' : σ1 < w.re := hw
      apply DifferentiableAt.differentiableWithinAt
      unfold coeff
      apply DifferentiableAt.div_const
      apply DifferentiableAt.sub_const
      have hne : (↑(i+1:ℕ):ℂ) * w ≠ 1 := by
        intro h
        have := congrArg Complex.re h
        rw [re_k, Complex.one_re] at this
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
      exact (differentiableAt_riemannZeta hne).comp w (differentiableAt_id.const_mul _)
    · intro i w hw
      have hw' : σ1 < w.re := hw
      exact coeff_bound h1 hw'.le i
  exact hd.analyticAt (hU.mem_nhds (by show σ1 < root.re; rw [hσ1]; linarith))

lemma partC : ¬ ∃ A : ℂ → ℂ, MeromorphicOn A {s | 1 < s.re} ∧
      ∀ s : ℂ, sector s → AnalyticAt ℂ A s →
        HasSum (weighted s) (A s * ∑' i, coeff s i) := by
  rintro ⟨A, hA, hS⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hZ := Z_analytic
  have hAm : MeromorphicAt A root := hA root root_re_gt
  have hM : MeromorphicAt (fun s => A s * ∑' i, coeff s i) root := hAm.mul hZ.meromorphicAt
  set K : ℝ := 3/8 + Crem with hK
  set G : ℝ → ℂ := fun t => (Complex.I / 2) * (Complex.log (1 - uu (root + (t:ℂ))) -
    Complex.log (1 - ww (root + (t:ℂ)))) + ∑' i, rem (root + (t:ℂ)) i with hGdef
  have hcont : Tendsto (fun t : ℝ => root + (t:ℂ)) (𝓝[>] 0) (𝓝 root) := by
    have hc : Continuous (fun t : ℝ => root + (t:ℂ)) := continuous_const.add Complex.continuous_ofReal
    have h2 := hc.tendsto 0
    simp only [Complex.ofReal_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hray : Tendsto (fun t : ℝ => root + (t:ℂ)) (𝓝[>] 0) (𝓝[≠] root) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
    exact ne_of_gt ht
  have hpos : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), t < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht using ht.2
  have hEq : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), A (root + (t:ℂ)) * (∑' i, coeff (root + (t:ℂ)) i) = G t := by
    filter_upwards [hray.eventually hAm.eventually_analyticAt, hpos] with t ht1 ht2
    exact (hS _ (sector_ray ht2) ht1).unique (G_close ht2).1
  -- the size of 1 - w along the ray
  set δ : ℝ → ℝ := fun t => ‖1 - ww (root + (t:ℂ))‖ with hδ
  have hδpos : ∀ t : ℝ, 0 < t → 0 < δ t := by
    intro t ht
    rw [hδ]
    apply norm_pos_iff.2
    intro h0
    have h1 : ww (root + (t:ℂ)) = 1 := by linear_combination -h0
    have h2 := norm_ww_ray t
    rw [h1, norm_one] at h2
    have : Real.exp (-(t * Real.log 2)) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
    linarith
  have hδ0 : Tendsto δ (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous δ := by
        rw [hδ]
        simp_rw [ww_ray]
        fun_prop
      have h2 := hc.tendsto 0
      have e : δ 0 = 0 := by
        show ‖1 - ww (root + ((0:ℝ):ℂ))‖ = 0
        rw [ww_ray]; simp
      rw [e] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [hpos] with t ht using hδpos t ht
  have hlogδ : Tendsto (fun t => |Real.log (δ t)|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hδ0)
  have hnormI : ∀ z : ℂ, ‖(-(Complex.I / 2)) * z‖ = 1/2 * ‖z‖ := by
    intro z; rw [norm_mul]; simp
  have hGlow : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), 1/2 * |Real.log (δ t)| + (-K) ≤ ‖G t‖ := by
    filter_upwards [hpos] with t ht
    have hc := (G_close ht).2
    have h3 := norm_log_ge (1 - ww (root + (t:ℂ)))
    have h4 := norm_sub_norm_le ((-(Complex.I / 2)) * Complex.log (1 - ww (root + (t:ℂ)))) (G t)
    rw [hnormI, norm_sub_rev] at h4
    have : δ t = ‖1 - ww (root + (t:ℂ))‖ := rfl
    rw [← this] at h3
    linarith
  have F1 : Tendsto (fun t => ‖G t‖) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ hGlow (tendsto_atTop_add_const_right _ (-K)
      (hlogδ.const_mul_atTop (by norm_num)))
  -- upper bound
  set B : ℝ → ℝ := fun t => 1/2 * (2 / Real.log 2 * |(t * Real.log 2 / 2) * Real.log (t * Real.log 2 / 2)|)
    + t * ((Real.log 2 + Real.pi) / 2 + K) with hB
  have hBc : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous B := by
      rw [hB]
      have := Real.continuous_mul_log
      have h2 : Continuous (fun t : ℝ => (t * Real.log 2 / 2) * Real.log (t * Real.log 2 / 2)) :=
        this.comp (by fun_prop)
      fun_prop
    have h2 := hc.tendsto 0
    have e : B 0 = 0 := by rw [hB]; simp
    rw [e] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hGup : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), t * ‖G t‖ ≤ B t := by
    filter_upwards [hpos, hlt1] with t ht ht1
    have hc := (G_close ht).2
    have h3 := norm_log_le (1 - ww (root + (t:ℂ)))
    have h4 := norm_sub_norm_le (G t) ((-(Complex.I / 2)) * Complex.log (1 - ww (root + (t:ℂ))))
    rw [hnormI] at h4
    have hd : δ t = ‖1 - ww (root + (t:ℂ))‖ := rfl
    rw [← hd] at h3
    -- bounds on δ
    have hx0 : 0 ≤ t * Real.log 2 := by positivity
    have hx1 : t * Real.log 2 ≤ 1 := by nlinarith
    have hδlow : t * Real.log 2 / 2 ≤ δ t := by
      have e1 := one_sub_exp_neg_ge hx0 hx1
      have e2 := norm_sub_norm_le (1:ℂ) (ww (root + (t:ℂ)))
      rw [norm_one, norm_ww_ray] at e2
      rw [hd]; linarith
    have hδup : δ t ≤ 2 := by
      rw [hd]
      have e2 := norm_sub_le (1:ℂ) (ww (root + (t:ℂ)))
      rw [norm_one, norm_ww_ray] at e2
      have : Real.exp (-(t * Real.log 2)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    have ha : 0 < t * Real.log 2 / 2 := by positivity
    have hlb := log_abs_le ha (by linarith) hδlow hδup
    have hGle : ‖G t‖ ≤ 1/2 * (Real.log 2 + |Real.log (t * Real.log 2 / 2)| + Real.pi) + K := by
      linarith
    have hid : t * |Real.log (t * Real.log 2 / 2)| =
        2 / Real.log 2 * |(t * Real.log 2 / 2) * Real.log (t * Real.log 2 / 2)| := by
      rw [abs_mul, abs_of_pos ha]
      field_simp
    calc t * ‖G t‖ ≤ t * (1/2 * (Real.log 2 + |Real.log (t * Real.log 2 / 2)| + Real.pi) + K) :=
          mul_le_mul_of_nonneg_left hGle ht.le
      _ = 1/2 * (t * |Real.log (t * Real.log 2 / 2)|) + t * ((Real.log 2 + Real.pi) / 2 + K) := by ring
      _ = B t := by rw [hid]
  have F2 : Tendsto (fun t => t * ‖G t‖) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBc ?_ hGup
    filter_upwards [hpos] with t ht using by positivity
  -- now the order of the meromorphic function at root
  cases hord : meromorphicOrderAt (fun s => A s * ∑' i, coeff s i) root with
  | top =>
    have h0 := meromorphicOrderAt_eq_top_iff.1 hord
    have h1 := hray.eventually h0
    have h2 := F1.eventually (eventually_ge_atTop 1)
    obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and hEq)).exists
    rw [ht1] at ht3
    rw [← ht3, norm_zero] at ht2
    linarith
  | coe n =>
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hM).1 hord
    have hfg' : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),
        A (root + (t:ℂ)) * (∑' i, coeff (root + (t:ℂ)) i) = (t:ℂ)^n * g (root + (t:ℂ)) := by
      filter_upwards [hray.eventually hfg] with t ht
      rw [ht, add_sub_cancel_left, smul_eq_mul]
    have hgn : Tendsto (fun t : ℝ => ‖g (root + (t:ℂ))‖) (𝓝[>] 0) (𝓝 ‖g root‖) :=
      (hg.continuousAt.tendsto.comp hcont).norm
    have hg0' : 0 < ‖g root‖ := norm_pos_iff.2 hg0
    have hnt : ∀ t : ℝ, 0 < t → ‖(t:ℂ)^n‖ = t^n := by
      intro t ht
      rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rcases le_or_gt 0 n with hn | hn
    · have hb : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), ‖g (root + (t:ℂ))‖ < ‖g root‖ + 1 :=
        hgn.eventually (eventually_lt_nhds (by linarith))
      have hbig := F1.eventually (eventually_gt_atTop (‖g root‖ + 1))
      obtain ⟨t, ht0, ht1, hte, htf, htb, htbig⟩ :=
        (hpos.and (hlt1.and (hEq.and (hfg'.and (hb.and hbig))))).exists
      rw [htf] at hte
      have hle : t^n ≤ 1 := zpow_le_one₀ ht0 ht1.le hn
      have : ‖G t‖ ≤ ‖g (root + (t:ℂ))‖ := by
        rw [← hte, norm_mul, hnt t ht0]
        have := norm_nonneg (g (root + (t:ℂ)))
        nlinarith
      linarith
    · have hb : ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), ‖g root‖ / 2 < ‖g (root + (t:ℂ))‖ :=
        hgn.eventually (eventually_gt_nhds (by linarith))
      have hsmall := F2.eventually (eventually_lt_nhds (half_pos hg0'))
      obtain ⟨t, ht0, ht1, hte, htf, htb, hts⟩ :=
        (hpos.and (hlt1.and (hEq.and (hfg'.and (hb.and hsmall))))).exists
      rw [htf] at hte
      have hge : 1 ≤ t^(n+1) := one_le_zpow_of_nonpos₀ ht0 ht1.le (by omega)
      have e : t * ‖G t‖ = t^(n+1) * ‖g (root + (t:ℂ))‖ := by
        rw [← hte, norm_mul, hnt t ht0, zpow_add_one₀ ht0.ne']
        ring
      rw [e] at hts
      have := norm_nonneg (g (root + (t:ℂ)))
      nlinarith

end OMA.W3018

theorem OMA.solution : type_of% @OMA.S_mo_88754.main := by
  refine ⟨fun s hs => OMA.W3018.partA hs, ?_, OMA.W3018.partC⟩
  exact OMA.W3018.partB
