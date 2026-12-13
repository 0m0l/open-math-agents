import OMAStatements.S_mo_460424
import Mathlib

namespace OMA.H460424
open Complex

noncomputable def Q (x : ℂ) : ℂ := ∏' n : ℕ, (1 - x ^ (n + 1))

lemma sq_norm_lt (y : ℂ) (hy : ‖y‖ < 1) : ‖y ^ 2‖ < 1 := by
  rw [norm_pow]
  nlinarith [norm_nonneg y]

lemma mult_A (y : ℂ) (hy : ‖y‖ < 1) : Multipliable fun k : ℕ ↦ 1 - y ^ (2 * k + 1) := by
  have hs : Summable fun k : ℕ ↦ -(y * (y ^ 2) ^ k) :=
    ((summable_geometric_of_norm_lt_one (sq_norm_lt y hy)).mul_left y).neg
  have heq : (fun k : ℕ ↦ 1 - y ^ (2 * k + 1)) = fun k ↦ 1 + -(y * (y ^ 2) ^ k) := by
    funext k; rw [← pow_mul, pow_succ]; ring
  rw [heq]
  exact Complex.multipliable_one_add_of_summable hs

lemma Q_split (y : ℂ) (hy : ‖y‖ < 1) :
    Q y = (∏' k : ℕ, (1 - y ^ (2 * k + 1))) * Q (y ^ 2) := by
  have he : Multipliable fun k : ℕ ↦ 1 - y ^ (2 * k + 1) := mult_A y hy
  have hodd : (fun k : ℕ ↦ 1 - y ^ (2 * k + 1 + 1)) = fun k ↦ 1 - (y ^ 2) ^ (k + 1) := by
    funext k; rw [← pow_mul]; ring_nf
  have ho : Multipliable fun k : ℕ ↦ 1 - y ^ (2 * k + 1 + 1) := by
    rw [hodd]; exact ModularForm.multipliable_one_sub_pow (sq_norm_lt y hy)
  have := tprod_even_mul_odd (f := fun n : ℕ ↦ 1 - y ^ (n + 1)) he ho
  unfold Q
  rw [← this, hodd]

lemma QQ (x : ℂ) (hx : ‖x‖ < 1) :
    Q x * Q (-x) = (∏' k : ℕ, (1 - (x ^ 2) ^ (2 * k + 1))) * Q (x ^ 2) ^ 2 := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 - x ^ (n + 1) := ModularForm.multipliable_one_sub_pow hx
  have hm2 : Multipliable fun n : ℕ ↦ 1 - (-x) ^ (n + 1) :=
    ModularForm.multipliable_one_sub_pow (by rwa [norm_neg])
  have hev : (fun k : ℕ ↦ (1 - x ^ (2 * k + 1)) * (1 - (-x) ^ (2 * k + 1))) =
      fun k ↦ 1 - (x ^ 2) ^ (2 * k + 1) := by
    funext k
    rw [Odd.neg_pow ⟨k, rfl⟩, ← pow_mul]
    ring_nf
  have hod : (fun k : ℕ ↦ (1 - x ^ (2 * k + 1 + 1)) * (1 - (-x) ^ (2 * k + 1 + 1))) =
      fun k ↦ (1 - (x ^ 2) ^ (k + 1)) ^ 2 := by
    funext k
    rw [Even.neg_pow ⟨k + 1, by ring⟩, ← pow_mul]
    ring_nf
  have hQ2 : Multipliable fun k : ℕ ↦ 1 - (x ^ 2) ^ (k + 1) :=
    ModularForm.multipliable_one_sub_pow (sq_norm_lt x hx)
  have he : Multipliable fun k : ℕ ↦ (1 - x ^ (2 * k + 1)) * (1 - (-x) ^ (2 * k + 1)) := by
    rw [hev]; exact mult_A (x ^ 2) (sq_norm_lt x hx)
  have ho : Multipliable fun k : ℕ ↦ (1 - x ^ (2 * k + 1 + 1)) * (1 - (-x) ^ (2 * k + 1 + 1)) := by
    rw [hod]; exact hQ2.pow 2
  have := tprod_even_mul_odd (f := fun n : ℕ ↦ (1 - x ^ (n + 1)) * (1 - (-x) ^ (n + 1))) he ho
  unfold Q
  rw [← hm1.tprod_mul hm2, ← this, hev, hod, hQ2.tprod_pow]

lemma key (x : ℂ) (hx : ‖x‖ < 1) : Q x * Q (-x) * Q (x ^ 4) = Q (x ^ 2) ^ 3 := by
  have h1 := QQ x hx
  have h2 := Q_split (x ^ 2) (sq_norm_lt x hx)
  rw [← pow_mul] at h2
  norm_num at h2
  rw [h1]
  have : Q (x ^ 2) ^ 3 = Q (x ^ 2) ^ 2 * Q (x ^ 2) := by ring
  rw [this]
  nth_rewrite 3 [h2]
  ring

lemma eta_eq (z : ℂ) :
    ModularForm.eta z = Function.Periodic.qParam 24 z * Q (Function.Periodic.qParam 1 z) := by
  simp only [ModularForm.eta, ModularForm.eta_q, Q]

end OMA.H460424

open OMA.S_mo_460424 OMA.H460424 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_460424.main := by
  intro τ hτ
  set p := cexp (Real.pi * I * τ) with hp
  have hpn : ‖p‖ < 1 := by
    rw [hp, Complex.norm_exp]
    rw [Real.exp_lt_one_iff]
    simp only [mul_re, ofReal_re, I_re, ofReal_im, I_im, mul_im]
    nlinarith [Real.pi_pos]
  have h1 : Function.Periodic.qParam 1 τ = p ^ 2 := by
    rw [hp, ← Complex.exp_nat_mul, Function.Periodic.qParam]
    congr 1; push_cast; ring
  have h2 : Function.Periodic.qParam 1 (τ / 2) = p := by
    rw [hp, Function.Periodic.qParam]
    congr 1; push_cast; ring
  have h3 : Function.Periodic.qParam 1 ((τ + 1) / 2) = -p := by
    rw [hp, Function.Periodic.qParam]
    have : 2 * (Real.pi : ℂ) * I * ((τ + 1) / 2) / ((1 : ℝ) : ℂ) = Real.pi * I * τ + Real.pi * I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have h4 : Function.Periodic.qParam 1 (2 * τ) = p ^ 4 := by
    rw [hp, ← Complex.exp_nat_mul, Function.Periodic.qParam]
    congr 1; push_cast; ring
  have hpre : cexp (-(Real.pi * I) / 24) * Function.Periodic.qParam 24 ((τ + 1) / 2) *
      Function.Periodic.qParam 24 (τ / 2) * Function.Periodic.qParam 24 (2 * τ) =
      Function.Periodic.qParam 24 τ ^ 3 := by
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hη : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hform : weberF τ * weberF1 τ * weberF2 τ =
      (cexp (-(Real.pi * I) / 24) * ModularForm.eta ((τ + 1) / 2) * ModularForm.eta (τ / 2) *
        ((Real.sqrt 2 : ℂ) * ModularForm.eta (2 * τ))) / ModularForm.eta τ ^ 3 := by
    simp only [weberF, weberF1, weberF2]
    ring
  rw [hform, div_eq_iff (pow_ne_zero 3 hη)]
  simp only [eta_eq, h1, h2, h3, h4]
  have hk := key p hpn
  linear_combination ((Real.sqrt 2 : ℂ) * (Q p * Q (-p) * Q (p ^ 4))) * hpre +
    ((Real.sqrt 2 : ℂ) * Function.Periodic.qParam 24 τ ^ 3) * hk
