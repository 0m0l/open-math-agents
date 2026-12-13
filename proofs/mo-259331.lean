import OMAStatements.S_mo_259331
import Mathlib

/-!
MathOverflow 259331. Write R = c / (2 n), so 0 < R < 1. The function 1 - R ^ k increases with k,
the up-probability is at most 1 and the down-probability is at least 2 R for k ≥ 1, so one step of
the killed kernel lowers 1 - R ^ k by at least (1 - R) R ^ k, which is at least delta times it.
The kernel is linear with nonnegative weights, so the bound for the survival function follows by
induction on time, and summing a geometric series gives the estimate for the truncated mean.
-/

namespace OMA.MO259331

open OMA.S_mo_259331

variable {n : ℕ} {c : ℝ}

lemma r_pos (hn : 0 < n) (hc : 0 < c) : 0 < r n c := by
  unfold r
  positivity

lemma r_lt_one (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) : r n c < 1 := by
  unfold r
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_one (by positivity)]
  linarith

lemma frac_le_one (hn : 0 < n) {k : ℕ} (hk : k ≤ n) : (k : ℝ) / n ≤ 1 :=
  (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hk)

lemma up_nonneg (hn : 0 < n) (hc1 : c < 1) {k : ℕ} (hk : k ≤ n) : 0 ≤ up n c k := by
  unfold up
  have h1 := frac_le_one hn hk
  exact mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hc1.le)

lemma up_le_one (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : k ≤ n) :
    up n c k ≤ 1 := by
  unfold up
  have h1 := frac_le_one hn hk
  have h0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  have h2 : 0 ≤ 1 - c := sub_nonneg.2 hc1.le
  have h3 : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.2 h1
  nlinarith [mul_nonneg h0 hc.le, mul_nonneg h3 h2]

lemma two_r_le_down (hn : 0 < n) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    2 * r n c ≤ down n c k := by
  unfold r down
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : 2 * (c / (2 * (n : ℝ))) = c / n := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by nlinarith) hn'.le

lemma rest_nonneg (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : k ≤ n) :
    0 ≤ 1 - up n c k - down n c k := by
  unfold up down
  have h1 := frac_le_one hn hk
  have h0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  have e : c * (k : ℝ) / n = c * ((k : ℝ) / n) := by ring
  rw [e]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hc1.le), mul_nonneg hc.le (sub_nonneg.2 h1)]

/-- One step of the kernel lowers the potential by at least `(1 - R) R ^ k`. -/
lemma kernel_potential (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    kernel n c (potential n c) k ≤ potential n c k - (1 - r n c) * r n c ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hR0 := r_pos hn hc
  have hR1 := r_lt_one hn hc hc1
  have hu0 := up_nonneg hn hc1 hkn
  have hu1 := up_le_one hn hc hc1 hkn
  have hd := two_r_le_down hn hc hk1
  have hP : 0 < r n c ^ j := pow_pos hR0 j
  have hmono : r n c ^ (j + 2) ≤ r n c ^ (min (j + 1 + 1) n) :=
    pow_le_pow_of_le_one hR0.le hR1.le (by omega)
  have key : 0 ≤ down n c (j + 1) - up n c (j + 1) * r n c - r n c := by nlinarith
  have e : kernel n c (potential n c) (j + 1) =
      up n c (j + 1) * (1 - r n c ^ (min (j + 1 + 1) n)) + down n c (j + 1) * (1 - r n c ^ j) +
        (1 - up n c (j + 1) - down n c (j + 1)) * (1 - r n c ^ (j + 1)) := by
    simp [kernel, potential]
  rw [e]
  have h1 : up n c (j + 1) * (1 - r n c ^ (min (j + 1 + 1) n)) ≤
      up n c (j + 1) * (1 - r n c ^ (j + 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hu0
  have e1 : r n c ^ (j + 1) = r n c ^ j * r n c := pow_succ _ _
  have e2 : r n c ^ (j + 2) = r n c ^ j * r n c * r n c := by rw [pow_succ, pow_succ]
  have hprod := mul_nonneg (mul_nonneg (sub_nonneg.2 hR1.le) hP.le) key
  show _ ≤ (1 - r n c ^ (j + 1)) - (1 - r n c) * r n c ^ (j + 1)
  rw [e2] at h1
  rw [e1]
  nlinarith

/-- The second claim: the potential contracts by the factor `1 - delta`. -/
lemma step_le (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) (k : ℕ) (hk : k ≤ n) :
    kernel n c (potential n c) k ≤ (1 - delta n c) * potential n c k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [kernel, potential]
  · have h := kernel_potential hn hc hc1 k hk1 hk
    have hR0 := r_pos hn hc
    have hR1 := r_lt_one hn hc hc1
    have hA0 : 0 ≤ r n c ^ n := (pow_pos hR0 n).le
    have hB0 : 0 ≤ r n c ^ k := (pow_pos hR0 k).le
    have hAB : r n c ^ n ≤ r n c ^ k := pow_le_pow_of_le_one hR0.le hR1.le hk
    have h1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hR1.le) hA0) hB0
    have h2 := mul_nonneg (sub_nonneg.2 hR1.le) (sub_nonneg.2 hAB)
    have e : potential n c k = 1 - r n c ^ k := rfl
    rw [e] at h ⊢
    unfold delta
    nlinarith

/-- The third claim, by induction on time. -/
lemma surv_bound (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) :
    ∀ t k, k ≤ n → (1 - r n c) * survival n c t k ≤ potential n c k * (1 - delta n c) ^ t := by
  have hR0 := r_pos hn hc
  have hR1 := r_lt_one hn hc hc1
  have hd0 : 0 < delta n c := by
    unfold delta
    exact mul_pos (by linarith) (pow_pos hR0 n)
  have hd1 : delta n c ≤ 1 := by
    unfold delta
    have hA : r n c ^ n ≤ 1 := pow_le_one₀ hR0.le hR1.le
    nlinarith [mul_nonneg (sub_nonneg.2 hR1.le) (sub_nonneg.2 hA)]
  intro t
  induction t with
  | zero =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [survival, potential]
    · have hpow : r n c ^ k ≤ r n c ^ 1 := pow_le_pow_of_le_one hR0.le hR1.le hk1
      have e : survival n c 0 k = 1 := by simp [survival, Nat.pos_iff_ne_zero.1 hk1]
      have e' : potential n c k = 1 - r n c ^ k := rfl
      rw [e, e']
      simp only [pow_one, pow_zero, mul_one] at hpow ⊢
      linarith
  | succ t ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [survival, kernel, potential]
    · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.1 hk1
      have hstep := step_le hn hc hc1 k hk
      have hu0 := up_nonneg hn hc1 hk
      have hw0 := rest_nonneg hn hc hc1 hk
      have hdn : 0 ≤ down n c k := by
        have := two_r_le_down hn hc hk1
        linarith
      have hD : 0 ≤ (1 - delta n c) ^ t := pow_nonneg (by linarith) t
      have es : survival n c (t + 1) k =
          up n c k * survival n c t (min (k + 1) n) + down n c k * survival n c t (k - 1) +
            (1 - up n c k - down n c k) * survival n c t k := by
        simp [survival, kernel, hk0]
      have ep : kernel n c (potential n c) k =
          up n c k * potential n c (min (k + 1) n) + down n c k * potential n c (k - 1) +
            (1 - up n c k - down n c k) * potential n c k := by
        simp [kernel, hk0]
      rw [ep] at hstep
      rw [es, pow_succ]
      have i1 := mul_le_mul_of_nonneg_left (ih (min (k + 1) n) (Nat.min_le_right _ _)) hu0
      have i2 := mul_le_mul_of_nonneg_left (ih (k - 1) (by omega)) hdn
      have i3 := mul_le_mul_of_nonneg_left (ih k hk) hw0
      have i4 := mul_le_mul_of_nonneg_left hstep hD
      nlinarith

/-- A sharper form of the fourth claim: the partial sums are bounded by a geometric sum. -/
lemma sum_bound (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) (k : ℕ) (hk : k ≤ n) :
    ∀ T, delta n c * (1 - r n c) * (∑ t ∈ Finset.range T, survival n c t k) ≤
      potential n c k * (1 - (1 - delta n c) ^ T) := by
  have hR0 := r_pos hn hc
  have hR1 := r_lt_one hn hc hc1
  have hd0 : 0 < delta n c := by
    unfold delta
    exact mul_pos (by linarith) (pow_pos hR0 n)
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_left (surv_bound hn hc hc1 T k hk) hd0.le
    nlinarith

end OMA.MO259331

open OMA.S_mo_259331 OMA.MO259331 in
theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc hc1
  have hR0 := r_pos hn hc
  have hR1 := r_lt_one hn hc hc1
  have hA : r n c ^ n ≤ 1 := pow_le_one₀ hR0.le hR1.le
  have hd0 : 0 < delta n c := by
    unfold delta
    exact mul_pos (by linarith) (pow_pos hR0 n)
  have hd1 : delta n c < 1 := by
    unfold delta
    nlinarith [mul_nonneg (sub_nonneg.2 hR1.le) (sub_nonneg.2 hA)]
  refine ⟨hd0, hd1, fun k hk => step_le hn hc hc1 k hk, surv_bound hn hc hc1, fun T k hk => ?_⟩
  have h := sum_bound hn hc hc1 k hk T
  have hB : r n c ^ k ≤ 1 := pow_le_one₀ hR0.le hR1.le
  have hp : 0 ≤ potential n c k := by
    have e : potential n c k = 1 - r n c ^ k := rfl
    rw [e]
    linarith
  have hD : 0 ≤ (1 - delta n c) ^ T := pow_nonneg (by linarith) T
  nlinarith [mul_nonneg hp hD]
