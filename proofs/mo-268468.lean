import OMAStatements.S_mo_268468
import Mathlib

open Polynomial Filter

namespace MO268468

/-- Harmonic numbers `H n = ∑_{k < n} 1/(k+1)`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)

/-- The closed form of the `n`-th derivative of `log x / x`. -/
noncomputable def g (n : ℕ) (x : ℝ) : ℝ :=
  (-1) ^ n * (n.factorial : ℝ) * (Real.log x - H n) / x ^ (n + 1)

lemma hasDerivAt_g (n : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (g n) (g (n + 1) x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1 := ((Real.hasDerivAt_log hx0).sub_const (H n)).div (hasDerivAt_pow (n + 1) x)
    (pow_ne_zero _ hx0)
  have h2 := h1.const_mul ((-1) ^ n * (n.factorial : ℝ))
  have e : g n = fun y => (-1) ^ n * (n.factorial : ℝ) * ((Real.log y - H n) / y ^ (n + 1)) := by
    funext y; rw [g, mul_div_assoc]
  have hv : g (n + 1) x = (-1) ^ n * (n.factorial : ℝ) *
      ((x⁻¹ * x ^ (n + 1) - (Real.log x - H n) * (((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1))) /
        (x ^ (n + 1)) ^ 2) := by
    simp only [g, H, Finset.sum_range_succ, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [e, hv]
  exact h2

lemma iter (n : ℕ) : ∀ x : ℝ, 0 < x →
    iteratedDeriv n (fun x => Real.log x / x) x = g n x := by
  induction n with
  | zero => intro x hx; simp [g, H]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun x => Real.log x / x) =ᶠ[nhds x] g n :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => ih y hy
    rw [hev.deriv_eq]
    exact (hasDerivAt_g n hx).deriv

lemma log_not_rat (P Q : ℝ[X]) (hQ : Q ≠ 0)
    (h : ∀ᶠ x in atTop, Real.log x = P.eval x / Q.eval x) : False := by
  have hQe : ∀ᶠ x in atTop, Q.eval x ≠ 0 := eventually_atTop_not_isRoot Q hQ
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  rcases le_or_gt P.degree Q.degree with hd | hd
  · obtain ⟨C, hC⟩ := (isBigO_atTop_of_degree_le _ _ hd).bound
    have hlog := Real.tendsto_log_atTop.eventually_gt_atTop C
    obtain ⟨x, h1, h2, h3, h4⟩ := (h.and (hC.and (hQe.and hlog))).exists
    have : |P.eval x / Q.eval x| ≤ C := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr h3)]
      simpa [Real.norm_eq_abs] using h2
    rw [h1] at h4
    linarith [le_abs_self (P.eval x / Q.eval x)]
  · have hP : P ≠ 0 := by
      rintro rfl
      simp at hd
    have hnd : Q.natDegree < P.natDegree := natDegree_lt_natDegree hQ hd
    have hd' : (X * Q).degree ≤ P.degree := by
      rw [degree_mul, degree_X, degree_eq_natDegree hQ, degree_eq_natDegree hP]
      have : 1 + Q.natDegree ≤ P.natDegree := by omega
      exact_mod_cast this
    obtain ⟨c, hc, hw⟩ := (isBigO_atTop_of_degree_le _ _ hd').exists_pos
    have hb := hw.bound
    have hlo := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * c) by positivity)
    obtain ⟨x, h1, h2, h3, h4, h5⟩ := (h.and (hb.and (hQe.and (hlo.and hpos)))).exists
    simp only [eval_mul, eval_X, norm_mul, Real.norm_eq_abs, id] at h2 h4
    have hq : 0 < |Q.eval x| := abs_pos.mpr h3
    have hx : |x| = x := abs_of_pos h5
    rw [hx] at h2 h4
    have key : x / c ≤ |Real.log x| := by
      rw [h1, abs_div, le_div_iff₀ hq, div_mul_eq_mul_div, div_le_iff₀ hc]
      linarith
    have : x / c ≤ 1 / (2 * c) * x := key.trans h4
    have : x / c - 1 / (2 * c) * x = x / (2 * c) := by field_simp; ring
    have : 0 < x / (2 * c) := by positivity
    linarith

end MO268468

open MO268468

theorem OMA.solution : type_of% @OMA.S_mo_268468.main := by
  rintro ⟨n, P, Q, hQ, hPQ⟩
  set c : ℝ := (-1) ^ n * (n.factorial : ℝ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  let Q1 : ℝ[X] := C c * Q
  let P1 : ℝ[X] := C (H n) * Q1 + X ^ (n + 1) * P
  have hQ1 : Q1 ≠ 0 := mul_ne_zero (by simpa using hc0) hQ
  apply log_not_rat P1 Q1 hQ1
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_atTop_not_isRoot Q hQ] with x hx hq
  have hq' : Q.eval x ≠ 0 := hq
  have e := hPQ x hx
  rw [iter n x hx] at e
  simp only [g] at e
  rw [← hc] at e
  have hx0 : x ≠ 0 := hx.ne'
  simp only [P1, Q1, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [eq_div_iff (mul_ne_zero hc0 hq')]
  field_simp at e
  linear_combination e
