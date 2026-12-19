import OMAReductions.R_OeisA117545_conjecture_R1_H2_R2
import Mathlib

namespace A117545CycBound

open Polynomial

theorem zpow_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {z : ℤ} (hz : |z| ≤ 1) :
    t ≤ t ^ z ∧ t ^ z * t ≤ 1 := by
  have h3 : z = -1 ∨ z = 0 ∨ z = 1 := by
    rcases abs_le.mp hz with ⟨h1, h2⟩
    omega
  rcases h3 with h | h | h
  · subst h
    rw [zpow_neg_one]
    have hi : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
    have hp : 0 < t⁻¹ := inv_pos.mpr ht0
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ht1 hp.le]
    · exact (inv_mul_cancel₀ ht0.ne').le
  · subst h
    rw [zpow_zero]
    constructor
    · exact ht1
    · rw [one_mul]; exact ht1
  · subst h
    rw [zpow_one]
    constructor
    · exact le_refl t
    · nlinarith [mul_le_mul_of_nonneg_right ht1 ht0.le]

noncomputable def gq (q : ℝ) (m : ℕ) : ℝ := 1 - q⁻¹ ^ m

noncomputable def fq (q : ℝ) (d : ℕ) : ℝ := (cyclotomic d ℝ).eval q / q ^ d.totient

theorem rpow_small (r : ℝ) (hr0 : 0 < r) (hr5 : r ≤ 1 / 5) :
    ∀ b : ℕ, 0 < r ^ (b + 1) ∧ r ^ (b + 1) ≤ r := by
  intro b
  induction b with
  | zero =>
    rw [zero_add, pow_one]
    exact ⟨hr0, le_refl r⟩
  | succ b ih =>
    rw [pow_succ]
    constructor
    · exact mul_pos ih.1 hr0
    · nlinarith [mul_le_mul_of_nonneg_right ih.2 hr0.le, ih.1]

theorem g_bounds (q : ℝ) (hq : 5 ≤ q) (b : ℕ) (hb : 1 ≤ b) : 0 < gq q b ∧ gq q b ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hrq : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0.ne'
  have hr5 : q⁻¹ ≤ 1 / 5 := by nlinarith
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h := rpow_small q⁻¹ hr0 hr5 c
  unfold gq
  constructor
  · linarith [h.1, h.2]
  · linarith [h.1, h.2]

theorem weier (r : ℝ) (hr0 : 0 < r) (hr5 : r ≤ 1 / 5) : ∀ K : ℕ,
    0 ≤ ∑ i ∈ Finset.range K, r ^ (1 + i) ∧
    1 - ∑ i ∈ Finset.range K, r ^ (1 + i) ≤ ∏ i ∈ Finset.range K, (1 - r ^ (1 + i)) ∧
    (1 - r) * ∑ i ∈ Finset.range K, r ^ (1 + i) + r ^ (K + 1) = r := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hx := rpow_small r hr0 hr5 K
    have hx' : r ^ (1 + K) = r ^ (K + 1) := by rw [Nat.add_comm]
    rw [hx']
    refine ⟨?_, ?_, ?_⟩
    · linarith [hx.1]
    · have hpos : 0 ≤ 1 - r ^ (K + 1) := by linarith [hx.2]
      nlinarith [mul_le_mul_of_nonneg_right h2 hpos, mul_nonneg h1 hx.1.le]
    · linear_combination h3

theorem key (q : ℝ) (hq : 5 ≤ q) (k : ℕ) (hk : 0 < k) :
    3 * q ^ k.totient ≤ 4 * (cyclotomic k ℝ).eval q ∧
      3 * (cyclotomic k ℝ).eval q ≤ 4 * q ^ k.totient := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hrq : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0.ne'
  have hr5 : q⁻¹ ≤ 1 / 5 := by nlinarith
  have hpow : ∀ m : ℕ, 0 < q ^ m := fun m => pow_pos hq0 m
  have hprodPhi : ∀ m : ℕ, 0 < m →
      ∏ d ∈ m.divisors, (cyclotomic d ℝ).eval q = q ^ m - 1 := by
    intro m hm
    have h := congrArg (Polynomial.eval q) (prod_cyclotomic_eq_X_pow_sub_one hm ℝ)
    rw [Polynomial.eval_prod] at h
    simpa using h
  have hprod : ∀ m > 0, ∏ d ∈ m.divisors, fq q d = gq q m := by
    intro m hm
    unfold fq gq
    rw [Finset.prod_div_distrib, hprodPhi m hm, Finset.prod_pow_eq_pow_sum, Nat.sum_totient,
      inv_pow, sub_div, div_self (hpow m).ne', one_div]
  have hg : ∀ m : ℕ, 0 < m → gq q m ≠ 0 := by
    intro m hm
    exact (g_bounds q hq m hm).1.ne'
  have hf : ∀ m : ℕ, 0 < m → fq q m ≠ 0 := by
    intro m hm
    have h1 : ∏ d ∈ m.divisors, fq q d ≠ 0 := by rw [hprod m hm]; exact hg m hm
    exact Finset.prod_ne_zero_iff.mp h1 m (Nat.mem_divisors_self m hm.ne')
  have hmob := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf hg).1 hprod k hk
  have hgb : ∀ x ∈ k.divisorsAntidiagonal, 0 < gq q x.2 ∧ gq q x.2 ≤ 1 := by
    intro x hx
    have hm := Nat.mem_divisorsAntidiagonal.mp hx
    have hx2 : 1 ≤ x.2 := by
      rcases Nat.eq_zero_or_pos x.2 with h | h
      · rw [h, Nat.mul_zero] at hm; omega
      · exact h
    exact g_bounds q hq x.2 hx2
  have hlow : ∏ x ∈ k.divisorsAntidiagonal, gq q x.2 ≤ fq q k := by
    rw [← hmob]
    apply Finset.prod_le_prod
    · intro x hx; exact (hgb x hx).1.le
    · intro x hx
      exact (zpow_bounds (hgb x hx).1 (hgb x hx).2 ArithmeticFunction.abs_moebius_le_one).1
  have hup : fq q k * ∏ x ∈ k.divisorsAntidiagonal, gq q x.2 ≤ 1 := by
    rw [← hmob, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_one
    · intro x hx; exact mul_nonneg (zpow_nonneg (hgb x hx).1.le _) (hgb x hx).1.le
    · intro x hx
      exact (zpow_bounds (hgb x hx).1 (hgb x hx).2 ArithmeticFunction.abs_moebius_le_one).2
  -- lower bound for the product over the divisors
  have hPd : ∏ x ∈ k.divisorsAntidiagonal, gq q x.2 = ∏ b ∈ k.divisors, gq q b :=
    Nat.prod_divisorsAntidiagonal' (fun _ b => gq q b)
  have hsub : k.divisors ⊆ Finset.Ico 1 (k + 1) := by
    intro b hb
    rw [Finset.mem_Ico]
    exact ⟨Nat.pos_of_mem_divisors hb, Nat.lt_succ_of_le (Nat.divisor_le hb)⟩
  have hsd := Finset.prod_sdiff hsub (f := gq q)
  have hA0 : 0 ≤ ∏ x ∈ Finset.Ico 1 (k + 1) \ k.divisors, gq q x := by
    apply Finset.prod_nonneg
    intro x hx
    have := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1
    exact (g_bounds q hq x this.1).1.le
  have hA1 : ∏ x ∈ Finset.Ico 1 (k + 1) \ k.divisors, gq q x ≤ 1 := by
    apply Finset.prod_le_one
    · intro x hx
      have := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1
      exact (g_bounds q hq x this.1).1.le
    · intro x hx
      have := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1
      exact (g_bounds q hq x this.1).2
  have hD0 : 0 ≤ ∏ b ∈ k.divisors, gq q b := by
    apply Finset.prod_nonneg
    intro b hb
    exact (g_bounds q hq b (Nat.pos_of_mem_divisors hb)).1.le
  have hIco : ∏ x ∈ Finset.Ico 1 (k + 1), gq q x =
      ∏ i ∈ Finset.range k, (1 - q⁻¹ ^ (1 + i)) := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    rfl
  obtain ⟨hS0, hW, hS⟩ := weier q⁻¹ hr0 hr5 k
  have hrk : 0 ≤ q⁻¹ ^ (k + 1) := pow_nonneg hr0.le _
  have hSle : ∑ i ∈ Finset.range k, q⁻¹ ^ (1 + i) ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr5) hS0]
  have hP : 3 / 4 ≤ ∏ x ∈ k.divisorsAntidiagonal, gq q x.2 := by
    rw [hPd]
    have hI : ∏ x ∈ Finset.Ico 1 (k + 1), gq q x ≤ ∏ b ∈ k.divisors, gq q b := by
      rw [← hsd]
      nlinarith [mul_le_mul_of_nonneg_right hA1 hD0]
    rw [hIco] at hI
    linarith
  have hfk0 : 0 ≤ fq q k := by linarith
  have hfk1 : fq q k ≤ 4 / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hP hfk0]
  have hPhi : (cyclotomic k ℝ).eval q = fq q k * q ^ k.totient := by
    unfold fq
    exact (div_mul_cancel₀ _ (hpow k.totient).ne').symm
  rw [hPhi]
  have hqt := hpow k.totient
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (le_trans hP hlow) hqt.le]
  · nlinarith [mul_le_mul_of_nonneg_right hfk1 hqt.le]

end A117545CycBound

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1_H2_R2.H1 := by
  unfold OMA.R_OeisA117545_conjecture_R1_H2_R2.H1
  intro n k hn hk
  have hq : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := A117545CycBound.key (n : ℝ) hq k hk
  have hcR : (Polynomial.cyclotomic k ℝ).eval (n : ℝ) =
      (((Polynomial.cyclotomic k ℤ).eval (n : ℤ) : ℤ) : ℝ) := by
    have h := Polynomial.cyclotomic.eval_apply (n : ℤ) k (Int.castRingHom ℝ)
    simpa using h
  rw [hcR] at h1 h2
  have hpos : (0 : ℝ) < (n : ℝ) ^ k.totient := pow_pos (by linarith) _
  have hc0 : (0 : ℝ) ≤ (((Polynomial.cyclotomic k ℤ).eval (n : ℤ) : ℤ) : ℝ) := by linarith
  have hc0' : 0 ≤ (Polynomial.cyclotomic k ℤ).eval (n : ℤ) := by exact_mod_cast hc0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Polynomial.cyclotomic k ℤ).eval (n : ℤ) = (m : ℤ) :=
    ⟨((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).toNat, (Int.toNat_of_nonneg hc0').symm⟩
  rw [hm, Int.natAbs_natCast]
  rw [hm, Int.cast_natCast] at h1 h2
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2
