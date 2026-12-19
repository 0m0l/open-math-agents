import OMAStatements.S_mo_460424
import Mathlib

namespace OMAW
noncomputable def A (y : ℂ) : ℂ := ∏' n : ℕ, (1 - y ^ (n + 1))
noncomputable def O (y : ℂ) : ℂ := ∏' k : ℕ, (1 - y ^ (2 * k + 1))

lemma summ (y : ℂ) (hy : ‖y‖ < 1) (g : ℕ → ℕ) (hg : ∀ k, k ≤ g k) :
    Summable fun k => ‖y ^ (g k)‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg y) hy)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg y) hy.le (hg k)

lemma mult (y : ℂ) (hy : ‖y‖ < 1) (g : ℕ → ℕ) (hg : ∀ k, k ≤ g k) :
    Multipliable fun k => 1 - y ^ (g k) := by
  have := multipliable_one_add_of_summable (f := fun k => -(y ^ (g k)))
    (by simpa [norm_neg] using summ y hy g hg)
  simpa [sub_eq_add_neg] using this

lemma split (y : ℂ) (hy : ‖y‖ < 1) : A y = O y * A (y ^ 2) := by
  unfold A O
  rw [← tprod_even_mul_odd (f := fun n => 1 - y ^ (n + 1))]
  · congr 1
    apply tprod_congr; intro k; rw [← pow_mul]; ring_nf
  · exact mult y hy (fun k => 2 * k + 1) (fun k => by omega)
  · exact mult y hy (fun k => 2 * k + 1 + 1) (fun k => by omega)

lemma Oneg (y : ℂ) (hy : ‖y‖ < 1) : O y * O (-y) = O (y ^ 2) := by
  have hy' : ‖-y‖ < 1 := by rwa [norm_neg]
  unfold O
  rw [← (mult y hy (fun k => 2 * k + 1) (fun k => by omega)).tprod_mul
    (mult (-y) hy' (fun k => 2 * k + 1) (fun k => by omega))]
  apply tprod_congr; intro k
  rw [pow_succ (-y), pow_mul (-y), pow_succ y, pow_mul y, neg_sq, pow_succ (y^2), pow_mul (y^2)]
  ring

lemma key (y : ℂ) (hy : ‖y‖ < 1) : A y * A (-y) * A (y ^ 4) = A (y ^ 2) ^ 3 := by
  have hy' : ‖-y‖ < 1 := by rwa [norm_neg]
  have hy2 : ‖y ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy (by norm_num)
  have h1 := split y hy
  have h2 := split (-y) hy'
  have h3 := split (y ^ 2) hy2
  have h4 := Oneg y hy
  rw [neg_sq] at h2
  rw [← pow_mul] at h3
  norm_num at h3
  rw [h1, h2]
  linear_combination A (y ^ 2) ^ 2 * A (y ^ 4) * h4 - A (y ^ 2) ^ 2 * h3

lemma etaA (z : ℂ) : ModularForm.eta z =
    Complex.exp (2 * Real.pi * Complex.I * z / 24) * A (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  unfold ModularForm.eta A
  simp [ModularForm.eta_q, Function.Periodic.qParam]

end OMAW

open OMAW in
theorem OMA.solution : type_of% @OMA.S_mo_460424.main := by
  intro τ hτ
  set x := Complex.exp (Real.pi * Complex.I * τ) with hx
  have hxn : ‖x‖ < 1 := by
    rw [hx, Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    simp
    exact mul_pos Real.pi_pos hτ
  have e0 : Complex.exp (2 * Real.pi * Complex.I * τ) = x ^ 2 := by
    rw [hx, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e1 : Complex.exp (2 * Real.pi * Complex.I * (τ / 2)) = x := by
    rw [hx]; congr 1; ring
  have e2 : Complex.exp (2 * Real.pi * Complex.I * (2 * τ)) = x ^ 4 := by
    rw [hx, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Complex.exp (2 * Real.pi * Complex.I * ((τ + 1) / 2)) = -x := by
    rw [hx, show 2 * Real.pi * Complex.I * ((τ + 1) / 2) = Real.pi * Complex.I * τ + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  unfold OMA.S_mo_460424.weberF OMA.S_mo_460424.weberF1 OMA.S_mo_460424.weberF2
  rw [etaA τ, e0] at *
  rw [etaA, etaA, etaA, e1, e2, e3]
  have hA : A (x ^ 2) ≠ 0 := right_ne_zero_of_mul hne
  have hE : Complex.exp (2 * Real.pi * Complex.I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  have hpre : Complex.exp (-(Real.pi * Complex.I) / 24) * Complex.exp (2 * Real.pi * Complex.I * ((τ + 1) / 2) / 24)
      * Complex.exp (2 * Real.pi * Complex.I * (τ / 2) / 24) * Complex.exp (2 * Real.pi * Complex.I * (2 * τ) / 24)
      = Complex.exp (2 * Real.pi * Complex.I * τ / 24) ^ 3 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hk := key x hxn
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    norm_num
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (by simp [hA, hE])]
  linear_combination (Real.sqrt 2 : ℂ) * (A x * A (-x) * A (x ^ 4)) * hpre
    + (Real.sqrt 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ / 24) ^ 3 * hk
