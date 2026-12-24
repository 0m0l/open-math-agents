import OMAStatements.S_mo_161533
import Mathlib

namespace OMA_H_S

noncomputable def f (a b s : ℝ) : ℝ := 1 / (Real.pi * Real.sqrt (a * s ^ 2 + b))

lemma d1 (a b s : ℝ) (h : 0 < a * s ^ 2 + b) :
    HasDerivAt (f a b) (-(a * s) / (Real.pi * ((a * s ^ 2 + b) * Real.sqrt (a * s ^ 2 + b)))) s := by
  have hq : HasDerivAt (fun s => a * s ^ 2 + b) (a * (2 * s)) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul a).add_const b
  have hs := (hq.sqrt h.ne').const_mul Real.pi
  have hp := Real.pi_pos
  have h0 := Real.sqrt_pos.2 h
  have := hs.inv (mul_pos hp h0).ne'
  have e : f a b = fun s => (Real.pi * Real.sqrt (a * s ^ 2 + b))⁻¹ := by
    funext; simp [f, one_div]
  rw [e]
  refine this.congr_deriv ?_
  have h2 := Real.sq_sqrt h.le
  generalize Real.sqrt (a * s ^ 2 + b) = r at *
  rw [← h2]
  field_simp

lemma d2 (a b s : ℝ) (h : 0 < a * s ^ 2 + b) :
    deriv (deriv (f a b)) s = (2 * a ^ 2 * s ^ 2 - a * b) / (Real.pi * ((a * s ^ 2 + b) ^ 2 * Real.sqrt (a * s ^ 2 + b))) := by
  have ev : deriv (f a b) =ᶠ[nhds s] fun s => -(a * s) / (Real.pi * ((a * s ^ 2 + b) * Real.sqrt (a * s ^ 2 + b))) := by
    have : ∀ᶠ u in nhds s, 0 < a * u ^ 2 + b :=
      (isOpen_lt continuous_const (by fun_prop : Continuous fun u : ℝ => a * u ^ 2 + b)).mem_nhds h
    filter_upwards [this] with u hu
    exact (d1 a b u hu).deriv
  rw [ev.deriv_eq]
  apply HasDerivAt.deriv
  have hq : HasDerivAt (fun s => a * s ^ 2 + b) (a * (2 * s)) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul a).add_const b
  have hp := Real.pi_pos
  have h0 := Real.sqrt_pos.2 h
  have hn : HasDerivAt (fun s => -(a * s)) (-a) s := by
    simpa using ((hasDerivAt_id s).const_mul a).fun_neg
  have hd := (hq.fun_mul (hq.sqrt h.ne')).const_mul Real.pi
  refine (hn.fun_div hd (mul_pos hp (mul_pos h h0)).ne').congr_deriv ?_
  have h2 := Real.sq_sqrt h.le
  generalize hr : Real.sqrt (a * s ^ 2 + b) = r at *
  have hb : b = r ^ 2 - a * s ^ 2 := by linarith
  subst hb
  have e : a * s ^ 2 + (r ^ 2 - a * s ^ 2) = r ^ 2 := by ring
  rw [e]
  field_simp
  ring

lemma sc (t y : ℝ) (ht : 0 < t) (g : ℝ → ℝ) :
    deriv (deriv (fun v => t * g (v / t))) y = t⁻¹ * deriv (deriv g) (y / t) := by
  have e : deriv (fun v => t * g (v / t)) = fun v => deriv g (v / t) := by
    funext v
    rw [deriv_const_mul_field]
    have : (fun v => g (v / t)) = fun v => g (t⁻¹ * v) := by
      funext w; rw [div_eq_inv_mul]
    rw [this, deriv_comp_mul_left, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, div_eq_inv_mul]
  rw [e]
  have : (fun v => deriv g (v / t)) = fun v => deriv g (t⁻¹ * v) := by
    funext w; rw [div_eq_inv_mul]
  rw [this, deriv_comp_mul_left, smul_eq_mul, div_eq_inv_mul]

end OMA_H_S

open OMA.S_mo_161533 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_161533.main := by
  have et : ∀ x y : ℝ, (fun s => aztecU x y s) = f 1 (-2 * x ^ 2 - 2 * y ^ 2) := by
    intro x y; funext s; unfold aztecU f; ring_nf
  have ex : ∀ y t : ℝ, (fun u => aztecU u y t) = f (-2) (t ^ 2 - 2 * y ^ 2) := by
    intro y t; funext s; unfold aztecU f; ring_nf
  have ey : ∀ x t : ℝ, (fun v => aztecU x v t) = f (-2) (t ^ 2 - 2 * x ^ 2) := by
    intro x t; funext s; unfold aztecU f; ring_nf
  have key : ∀ x y t : ℝ, 2 * x ^ 2 + 2 * y ^ 2 < t ^ 2 → let Q := t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2;
      deriv (fun s => aztecU x y s) t = -t / (Real.pi * (Q * Real.sqrt Q)) ∧
      deriv (deriv (fun s => aztecU x y s)) t = (2 * t ^ 2 + 2 * x ^ 2 + 2 * y ^ 2) / (Real.pi * (Q ^ 2 * Real.sqrt Q)) ∧
      deriv (deriv (fun u => aztecU u y t)) x = (2 * t ^ 2 + 8 * x ^ 2 - 4 * y ^ 2) / (Real.pi * (Q ^ 2 * Real.sqrt Q)) ∧
      deriv (deriv (fun v => aztecU x v t)) y = (2 * t ^ 2 - 4 * x ^ 2 + 8 * y ^ 2) / (Real.pi * (Q ^ 2 * Real.sqrt Q)) := by
    intro x y t h Q
    have q1 : (1:ℝ) * t ^ 2 + (-2 * x ^ 2 - 2 * y ^ 2) = Q := by simp only [Q]; ring
    have q2 : (-2:ℝ) * x ^ 2 + (t ^ 2 - 2 * y ^ 2) = Q := by simp only [Q]; ring
    have q3 : (-2:ℝ) * y ^ 2 + (t ^ 2 - 2 * x ^ 2) = Q := by simp only [Q]; ring
    have hQ : 0 < Q := by simp only [Q]; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [et, (d1 _ _ _ (q1 ▸ hQ)).deriv, q1, one_mul]
    · rw [et, d2 _ _ _ (q1 ▸ hQ), q1]; congr 1; ring
    · rw [ex, d2 _ _ _ (q2 ▸ hQ), q2]; congr 1; ring
    · rw [ey, d2 _ _ _ (q3 ▸ hQ), q3]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro x y t lam h Q
    have hQ : 0 < Q := by simp only [Q]; linarith
    obtain ⟨k1, k2, k3, k4⟩ := key x y t h
    have p3 : Q ^ ((3:ℝ)/2) = Q * Real.sqrt Q := by
      rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hQ, Real.rpow_one, Real.sqrt_eq_rpow]
    have p5 : Q ^ ((5:ℝ)/2) = Q ^ 2 * Real.sqrt Q := by
      rw [show (5:ℝ)/2 = (2:ℕ) + 1/2 by norm_num, Real.rpow_add hQ, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [p3, p5]
    refine ⟨?_, k1, k2, k3, k4, ?_, ?_⟩
    · have := Real.sqrt_pos.2 hQ
      have := Real.pi_pos
      unfold aztecU
      show 0 < 1 / (Real.pi * Real.sqrt Q)
      positivity
    · rw [k2, k3, k4]; ring
    · intro hl
      unfold aztecU
      have : (lam * t) ^ 2 - 2 * (lam * x) ^ 2 - 2 * (lam * y) ^ 2 = lam ^ 2 * Q := by simp only [Q]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le]
      show _ = lam⁻¹ * (1 / (Real.pi * Real.sqrt Q))
      simp only [one_div, mul_inv]; ring
  · obtain ⟨k1, k2, k3, k4⟩ := key 0 0 1 (by norm_num)
    have a1 : deriv (fun s => aztecU 0 0 s) 1 = -1 / Real.pi := by
      rw [k1]; norm_num
    have a2 : (1 / 2 : ℝ) * (deriv (deriv (fun u => aztecU u 0 1)) 0 + deriv (deriv (fun v => aztecU 0 v 1)) 0) = 2 / Real.pi := by
      rw [k3, k4]; norm_num; ring
    refine ⟨a1, a2, ?_⟩
    rw [a1, a2]
    intro hc
    have := Real.pi_pos
    have h1 : -1 / Real.pi < 0 := div_neg_of_neg_of_pos (by norm_num) this
    have h2 : 0 < 2 / Real.pi := by positivity
    linarith
  · intro H x y t ht h Hbar
    have e : deriv (deriv (fun v => Hbar x v t)) y - deriv (deriv (fun u => Hbar u y t)) x = t⁻¹ * (deriv (deriv (fun v => H (x / t) v)) (y / t) - deriv (deriv (fun u => H u (y / t))) (x / t)) := by
      simp only [Hbar]
      rw [sc t y ht (fun v => H (x / t) v), sc t x ht (fun u => H u (y / t)), mul_sub]
    refine ⟨e, fun hh => ?_⟩
    rw [e, hh]
    unfold aztecU
    have : t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2 = t ^ 2 * (1 - 2 * (x / t) ^ 2 - 2 * (y / t) ^ 2) := by
      field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
    simp only [one_div, div_eq_mul_inv, mul_inv]; ring
