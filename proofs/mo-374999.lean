import OMAStatements.S_mo_374999
import Mathlib

namespace OMA.P374999
open OMA.S_mo_374999

noncomputable def P (τ : ℝ) (n : ℕ) : ℤ := (convergent τ n).1
noncomputable def Q (τ : ℝ) (n : ℕ) : ℕ := (convergent τ n).2
noncomputable def A (τ : ℝ) (n : ℕ) : ℕ := 1 + ⌈(Q τ (n + 1) : ℝ) ^ (τ - 2)⌉₊

theorem Q0 (τ : ℝ) : Q τ 0 = 1 := by simp [Q, convergent]
theorem Q1 (τ : ℝ) : Q τ 1 = 2 := by simp [Q, convergent]
theorem P0 (τ : ℝ) : P τ 0 = 0 := by simp [P, convergent]
theorem P1 (τ : ℝ) : P τ 1 = 1 := by simp [P, convergent]
theorem P_rec (τ : ℝ) (n : ℕ) : P τ (n + 2) = (A τ n : ℤ) * P τ (n + 1) + P τ n := by
  simp [P, A, Q, convergent]
theorem Q_rec (τ : ℝ) (n : ℕ) : Q τ (n + 2) = A τ n * Q τ (n + 1) + Q τ n := by
  simp [A, Q, convergent]

theorem Qbasic (τ : ℝ) : ∀ n, 1 ≤ Q τ n ∧ Q τ n < Q τ (n + 1) ∧ n + 1 ≤ Q τ n
  | 0 => by simp [Q0, Q1]
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := Qbasic τ n
    have hA : 1 ≤ A τ n := by simp [A]
    have hr := Q_rec τ n
    refine ⟨by omega, ?_, by omega⟩
    show Q τ (n + 1) < Q τ (n + 2)
    rw [hr]; nlinarith

theorem Qpos (τ : ℝ) (n : ℕ) : (0 : ℝ) < Q τ n :=
  Nat.cast_pos.2 (by have := (Qbasic τ n).1; omega)

theorem det (τ : ℝ) : ∀ n, P τ (n + 1) * (Q τ n : ℤ) - P τ n * (Q τ (n + 1) : ℤ) = (-1 : ℤ) ^ n
  | 0 => by simp [P0, P1, Q0, Q1]
  | n + 1 => by
    have ih := det τ n
    show P τ (n + 2) * (Q τ (n + 1) : ℤ) - P τ (n + 1) * (Q τ (n + 2) : ℤ) = (-1) ^ (n + 1)
    rw [P_rec, Q_rec]; push_cast
    linear_combination (-1 : ℤ) * ih

theorem detR (τ : ℝ) (n : ℕ) :
    (P τ (n + 1) : ℝ) * (Q τ n : ℝ) - (P τ n : ℝ) * (Q τ (n + 1) : ℝ) = (-1 : ℝ) ^ n := by
  have := det τ n
  exact_mod_cast this

theorem fr (τ : ℝ) (n : ℕ) : fraction τ n = (P τ n : ℝ) / (Q τ n : ℝ) := rfl

theorem Pf (τ : ℝ) (n : ℕ) : (P τ n : ℝ) = fraction τ n * Q τ n := by
  rw [fr, div_mul_cancel₀ _ (Qpos τ n).ne']

theorem fdiff (τ : ℝ) (n : ℕ) :
    |fraction τ (n + 1) - fraction τ n| = 1 / ((Q τ n : ℝ) * Q τ (n + 1)) := by
  have h0 := Qpos τ n
  have h1 := Qpos τ (n + 1)
  have e : fraction τ (n + 1) - fraction τ n = (-1 : ℝ) ^ n / ((Q τ n : ℝ) * Q τ (n + 1)) := by
    rw [← detR, fr, fr]; field_simp
  rw [e, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

theorem mid (τ : ℝ) (n : ℕ) :
    min (fraction τ n) (fraction τ (n + 1)) ≤ fraction τ (n + 2) ∧
    fraction τ (n + 2) ≤ max (fraction τ n) (fraction τ (n + 1)) := by
  have h0 := Qpos τ n
  have h1 := Qpos τ (n + 1)
  have h2 := Qpos τ (n + 2)
  have hA : (0 : ℝ) ≤ A τ n := Nat.cast_nonneg _
  have eQ : (Q τ (n + 2) : ℝ) = A τ n * Q τ (n + 1) + Q τ n := by rw [Q_rec]; push_cast; ring
  have eP : (P τ (n + 2) : ℝ) = A τ n * P τ (n + 1) + P τ n := by rw [P_rec]; push_cast; ring
  have k2 : fraction τ (n + 2) * Q τ (n + 2) =
      A τ n * Q τ (n + 1) * fraction τ (n + 1) + Q τ n * fraction τ n := by
    rw [← Pf, eP, Pf τ n, Pf τ (n + 1)]; ring
  have hm0 := min_le_left (fraction τ n) (fraction τ (n + 1))
  have hm1 := min_le_right (fraction τ n) (fraction τ (n + 1))
  have hM0 := le_max_left (fraction τ n) (fraction τ (n + 1))
  have hM1 := le_max_right (fraction τ n) (fraction τ (n + 1))
  constructor
  · by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc h2
    rw [k2, eQ] at this
    nlinarith [mul_nonneg (mul_nonneg hA h1.le) (sub_nonneg.2 hm1),
      mul_nonneg h0.le (sub_nonneg.2 hm0)]
  · by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc h2
    rw [k2, eQ] at this
    nlinarith [mul_nonneg (mul_nonneg hA h1.le) (sub_nonneg.2 hM1),
      mul_nonneg h0.le (sub_nonneg.2 hM0)]

noncomputable def lo (τ : ℝ) (n : ℕ) : ℝ := min (fraction τ n) (fraction τ (n + 1))
noncomputable def hi (τ : ℝ) (n : ℕ) : ℝ := max (fraction τ n) (fraction τ (n + 1))

theorem lo_mono (τ : ℝ) : Monotone (lo τ) :=
  monotone_nat_of_le_succ fun n => le_min (min_le_right _ _) (mid τ n).1

theorem hi_anti (τ : ℝ) : Antitone (hi τ) :=
  antitone_nat_of_succ_le fun n => max_le (le_max_right _ _) (mid τ n).2

theorem lo_le_hi (τ : ℝ) (m n : ℕ) : lo τ m ≤ hi τ n :=
  (lo_mono τ (le_max_left m n)).trans (min_le_max.trans (hi_anti τ (le_max_right m n)))

theorem xlo (τ : ℝ) (n : ℕ) : lo τ n ≤ constructed τ := by
  show lo τ n ≤ sSup (Set.range (lo τ))
  exact le_csSup ⟨hi τ 0, by rintro _ ⟨m, rfl⟩; exact lo_le_hi τ m 0⟩ ⟨n, rfl⟩

theorem xhi (τ : ℝ) (n : ℕ) : constructed τ ≤ hi τ n := by
  show sSup (Set.range (lo τ)) ≤ hi τ n
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact lo_le_hi τ m n)

theorem betw (τ : ℝ) (n : ℕ) :
    (constructed τ - fraction τ n) * (constructed τ - fraction τ (n + 1)) ≤ 0 ∧
    |constructed τ - fraction τ n| ≤ |fraction τ (n + 1) - fraction τ n| := by
  have h1 := xlo τ n
  have h2 := xhi τ n
  simp only [lo, hi] at h1 h2
  have a1 := le_abs_self (fraction τ (n + 1) - fraction τ n)
  have a2 := neg_abs_le (fraction τ (n + 1) - fraction τ n)
  rcases le_total (fraction τ n) (fraction τ (n + 1)) with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    exact ⟨by nlinarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    exact ⟨by nlinarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem Qgrow (τ : ℝ) (hτ : 2 < τ) : ∀ n, (Q τ (n + 1) : ℝ) ≤ 4 * (Q τ n : ℝ) ^ (τ - 1)
  | 0 => by rw [Q0, Q1]; norm_num
  | m + 1 => by
    have hy := Qpos τ (m + 1)
    have hle : (Q τ m : ℝ) ≤ Q τ (m + 1) := by exact_mod_cast (Qbasic τ m).2.1.le
    have hs1 : 1 ≤ (Q τ (m + 1) : ℝ) ^ (τ - 2) :=
      Real.one_le_rpow (by exact_mod_cast (Qbasic τ (m + 1)).1) (by linarith)
    have hA : (A τ m : ℝ) ≤ (Q τ (m + 1) : ℝ) ^ (τ - 2) + 2 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (Q τ (m + 1) : ℝ) ^ (τ - 2) by positivity)
      simp only [A]; push_cast; linarith
    have eQ : (Q τ (m + 2) : ℝ) = A τ m * Q τ (m + 1) + Q τ m := by rw [Q_rec]; push_cast; ring
    have e : (Q τ (m + 1) : ℝ) ^ (τ - 1) = (Q τ (m + 1) : ℝ) ^ (τ - 2) * Q τ (m + 1) := by
      rw [← Real.rpow_add_one hy.ne']; congr 1; ring
    show (Q τ (m + 2) : ℝ) ≤ 4 * (Q τ (m + 1) : ℝ) ^ (τ - 1)
    rw [e, eQ]
    nlinarith [mul_le_mul_of_nonneg_right hA hy.le, mul_le_mul_of_nonneg_right hs1 hy.le]

theorem approx (τ : ℝ) (hτ : 2 < τ) (N : ℕ) :
    |constructed τ - (P τ (N + 1) : ℝ) / (Q τ (N + 1) : ℝ)| < 2 * (Q τ (N + 1) : ℝ) ^ (-τ) := by
  have hb : |constructed τ - fraction τ (N + 1)| ≤ 1 / ((Q τ (N + 1) : ℝ) * Q τ (N + 2)) := by
    have := (betw τ (N + 1)).2
    rwa [fdiff] at this
  rw [← fr]
  have hy := Qpos τ (N + 1)
  have hs : 0 < (Q τ (N + 1) : ℝ) ^ (τ - 2) := Real.rpow_pos_of_pos hy _
  have hA : (Q τ (N + 1) : ℝ) ^ (τ - 2) ≤ A τ N := by
    have := Nat.le_ceil ((Q τ (N + 1) : ℝ) ^ (τ - 2))
    simp only [A]; push_cast; linarith
  have eQ : (Q τ (N + 2) : ℝ) = A τ N * Q τ (N + 1) + Q τ N := by rw [Q_rec]; push_cast; ring
  have hQN := Qpos τ N
  have h2 : (Q τ (N + 1) : ℝ) ^ (τ - 2) * Q τ (N + 1) ≤ Q τ (N + 2) := by
    rw [eQ]; nlinarith [mul_le_mul_of_nonneg_right hA hy.le]
  have e : (Q τ (N + 1) : ℝ) ^ τ = (Q τ (N + 1) : ℝ) ^ (τ - 2) * (Q τ (N + 1) : ℝ) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hy, sub_add_cancel]
  rw [Real.rpow_neg hy.le, e]
  have hz : 0 < (Q τ (N + 1) : ℝ) ^ (τ - 2) * (Q τ (N + 1) : ℝ) ^ 2 := by positivity
  calc |constructed τ - fraction τ (N + 1)| ≤ 1 / ((Q τ (N + 1) : ℝ) * Q τ (N + 2)) := hb
    _ ≤ 1 / ((Q τ (N + 1) : ℝ) ^ (τ - 2) * (Q τ (N + 1) : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le hz
        nlinarith [mul_le_mul_of_nonneg_left h2 hy.le]
    _ < 2 * ((Q τ (N + 1) : ℝ) ^ (τ - 2) * (Q τ (N + 1) : ℝ) ^ 2)⁻¹ := by
        rw [one_div]; linarith [inv_pos.2 hz]

theorem choose_n (τ : ℝ) (q : ℤ) (hq : 0 < q) :
    ∃ n, q < (Q τ (n + 1) : ℤ) ∧ (Q τ n : ℤ) ≤ q := by
  classical
  have hex : ∃ n, q < (Q τ (n + 1) : ℤ) :=
    ⟨q.toNat, by have := (Qbasic τ (q.toNat + 1)).2.2; omega⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
  · rw [h, Q0]; omega
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨_, h⟩
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    rw [hk]; exact not_lt.1 this

theorem int_ab (P0 P1 Q0 Q1 p q : ℤ) (hdet : (P1 * Q0 - P0 * Q1) * (P1 * Q0 - P0 * Q1) = 1)
    (hQ0 : 1 ≤ Q0) (hQ1 : 0 ≤ Q1) (hq : 0 < q) (hn : q < Q1) :
    ∃ a b : ℤ, a ≠ 0 ∧ a * b ≤ 0 ∧ q = a * Q0 + b * Q1 ∧ p = a * P0 + b * P1 := by
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = P1 * Q0 - P0 * Q1 := ⟨_, rfl⟩
  rw [← hD] at hdet
  refine ⟨-D * (p * Q1 - q * P1), -D * (P0 * q - Q0 * p), ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · linear_combination (D * q) * hD + (-q) * hdet
  · linear_combination (D * p) * hD + (-p) * hdet
  all_goals
    have hqab : q = (-D * (p * Q1 - q * P1)) * Q0 + (-D * (P0 * q - Q0 * p)) * Q1 := by
      linear_combination (D * q) * hD + (-q) * hdet
    generalize -D * (p * Q1 - q * P1) = a at hqab ⊢
    generalize -D * (P0 * q - Q0 * p) = b at hqab ⊢
  · intro h0
    rw [h0] at hqab
    rcases le_or_gt b 0 with hb' | hb' <;> nlinarith
  · by_contra hc
    push Not at hc
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

theorem key_real (x F0 F1 Q0 Q1 Q2 a b q p : ℝ) (hQ0 : 0 < Q0) (hQ1 : 0 < Q1)
    (hQ2ge : 2 * Q0 ≤ Q2) (huv : (x - F0) * (x - F1) ≤ 0) (hv : |x - F1| ≤ 1 / (Q1 * Q2))
    (hfd : |F1 - F0| = 1 / (Q0 * Q1)) (ha1 : 1 ≤ |a|) (hab : a * b ≤ 0)
    (hlin : q * x - p = a * Q0 * (x - F0) + b * Q1 * (x - F1)) :
    1 ≤ 2 * Q1 * |q * x - p| := by
  have hQ2 : 0 < Q2 := by linarith
  rw [le_div_iff₀ (by positivity)] at hv
  have s1 : Q0 * Q1 * |x - F1| * 2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hQ2ge (mul_nonneg hQ1.le (abs_nonneg (x - F1)))]
  have htri : |F1 - F0| ≤ |x - F0| + |x - F1| := by
    have := abs_add_le (x - F0) (F1 - x)
    rwa [show (x - F0) + (F1 - x) = F1 - F0 by ring, abs_sub_comm F1 x] at this
  rw [eq_div_iff (by positivity)] at hfd
  have s2 : 1 ≤ Q0 * Q1 * (|x - F0| + |x - F1|) := by
    nlinarith [mul_le_mul_of_nonneg_left htri (mul_pos hQ0 hQ1).le]
  have hprod : 0 ≤ (a * Q0 * (x - F0)) * (b * Q1 * (x - F1)) := by
    have e : (a * Q0 * (x - F0)) * (b * Q1 * (x - F1)) =
        (a * b) * ((x - F0) * (x - F1)) * (Q0 * Q1) := by ring
    rw [e]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hab huv) (mul_pos hQ0 hQ1).le
  have hsq : |a * Q0 * (x - F0)| ≤ |q * x - p| := by
    rw [hlin]
    apply sq_le_sq.1
    nlinarith [sq_nonneg (b * Q1 * (x - F1))]
  rw [abs_mul, abs_mul, abs_of_pos hQ0] at hsq
  have s3 : Q0 * |x - F0| ≤ |q * x - p| := by
    nlinarith [mul_le_mul_of_nonneg_right ha1 (mul_nonneg hQ0.le (abs_nonneg (x - F0)))]
  nlinarith [mul_le_mul_of_nonneg_left s3 hQ1.le]

theorem final_real (τ q W Q1 : ℝ) (hqR : 0 < q) (hW : 1 ≤ 2 * Q1 * W) (hW0 : 0 ≤ W)
    (hg : Q1 ≤ 4 * q ^ (τ - 1)) :
    1 / 16 * q ^ (-τ) < W / q := by
  have hrpos : 0 < q ^ (τ - 1) := Real.rpow_pos_of_pos hqR _
  have hqt : q ^ τ = q ^ (τ - 1) * q := by
    rw [Real.rpow_sub_one hqR.ne']; field_simp
  rw [Real.rpow_neg hqR.le, hqt]
  have e : 1 / 16 * (q ^ (τ - 1) * q)⁻¹ = (1 / (16 * q ^ (τ - 1))) / q := by
    field_simp
  rw [e]
  apply (div_lt_div_iff_of_pos_right hqR).2
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hg hW0]

theorem lowerQ (τ : ℝ) (hτ : 2 < τ) (p q : ℤ) (hq : 0 < q) :
    1 / 16 * (q : ℝ) ^ (-τ) < |constructed τ - (p : ℝ) / q| := by
  obtain ⟨n, hn, hn'⟩ := choose_n τ q hq
  have hQ0 := Qpos τ n
  have hQ1 := Qpos τ (n + 1)
  have hdet : (P τ (n + 1) * (Q τ n : ℤ) - P τ n * (Q τ (n + 1) : ℤ)) *
      (P τ (n + 1) * (Q τ n : ℤ) - P τ n * (Q τ (n + 1) : ℤ)) = 1 := by
    rw [det, ← pow_add, ← two_mul, pow_mul]; norm_num
  obtain ⟨a, b, ha0, hab, hqab, hpab⟩ := int_ab (P τ n) (P τ (n + 1)) (Q τ n) (Q τ (n + 1)) p q
    hdet (by exact_mod_cast (Qbasic τ n).1) (by positivity) hq hn
  have hv : |constructed τ - fraction τ (n + 1)| ≤ 1 / ((Q τ (n + 1) : ℝ) * Q τ (n + 2)) := by
    have := (betw τ (n + 1)).2
    rwa [fdiff] at this
  have hQ2ge : 2 * (Q τ n : ℝ) ≤ Q τ (n + 2) := by
    have e := Q_rec τ n
    have hA : 1 ≤ A τ n := by simp [A]
    have := (Qbasic τ n).2.1
    have : 2 * Q τ n ≤ Q τ (n + 2) := by rw [e]; nlinarith
    exact_mod_cast this
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQq : (Q τ n : ℝ) ≤ q := by exact_mod_cast hn'
  have hr : (Q τ n : ℝ) ^ (τ - 1) ≤ (q : ℝ) ^ (τ - 1) :=
    Real.rpow_le_rpow hQ0.le hQq (by linarith)
  have hg : (Q τ (n + 1) : ℝ) ≤ 4 * (q : ℝ) ^ (τ - 1) := (Qgrow τ hτ n).trans (by linarith)
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    have := Int.one_le_abs ha0
    exact_mod_cast this
  have hab' : (a : ℝ) * b ≤ 0 := by exact_mod_cast hab
  have hlin : (q : ℝ) * constructed τ - p =
      a * Q τ n * (constructed τ - fraction τ n) +
        b * Q τ (n + 1) * (constructed τ - fraction τ (n + 1)) := by
    have h1 : (q : ℝ) = a * Q τ n + b * Q τ (n + 1) := by exact_mod_cast hqab
    have h2 : (p : ℝ) = a * P τ n + b * P τ (n + 1) := by exact_mod_cast hpab
    rw [h1, h2, Pf τ n, Pf τ (n + 1)]; ring
  have hk := key_real _ _ _ _ _ _ _ _ _ _ hQ0 hQ1 hQ2ge (betw τ n).1 hv (fdiff τ n) ha1 hab' hlin
  have hdiv : constructed τ - (p : ℝ) / q = ((q : ℝ) * constructed τ - p) / q := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hqR]
  exact final_real τ q _ _ hqR hk (abs_nonneg _) hg

end OMA.P374999

open OMA.P374999 in
theorem OMA.solution : type_of% @OMA.S_mo_374999.main := by
  intro τ hτ
  refine ⟨1 / 16, 2, by norm_num, by norm_num, ?_, ?_⟩
  · intro N
    refine ⟨P τ (N + 1), (Q τ (N + 1) : ℤ), ?_, ?_⟩
    · have := (Qbasic τ (N + 1)).2.2
      omega
    · rw [Int.cast_natCast]
      exact approx τ hτ N
  · intro p q hq0
    rcases lt_or_gt_of_ne hq0 with h | h
    · have := lowerQ τ hτ (-p) (-q) (by omega)
      have e1 : ((-p : ℤ) : ℝ) / ((-q : ℤ) : ℝ) = (p : ℝ) / q := by
        push_cast; rw [neg_div_neg_eq]
      have e2 : |(q : ℝ)| = ((-q : ℤ) : ℝ) := by
        push_cast; rw [abs_of_neg (by exact_mod_cast h)]
      rw [e2]; rwa [e1] at this
    · have := lowerQ τ hτ p q h
      rwa [abs_of_pos (by exact_mod_cast h : (0 : ℝ) < q)]
