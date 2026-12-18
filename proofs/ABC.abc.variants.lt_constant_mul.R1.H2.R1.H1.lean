import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

-- Step ABC.abc.variants.lt_constant_mul.R1.H2.R1.H1: hypothesis H1 of reduction ABC.abc.variants.lt_constant_mul.R1.H2.R1
-- Credit: @tox5tox5

/-!
Write the roots as `r = s + 3k`, `s`, `t = -r - s` (the root differences are divisible by 3,
since `(r - s)² = 3X - 3rs`). Then `X = p² + pq + q²` and `z² = (pq(p+q))²` with `p = k`,
`q = s + k`. Of `p`, `q`, `-(p+q)` two have the same sign; their absolute values are `a`, `b`.
A common divisor of `a` and `b` divides both `X` and `z`, so `a` and `b` are coprime.
-/

namespace OMA.LCM_R1_H2_R1_H1

lemma of_pos (X z : ℕ) (hXz : X.Coprime z) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hX : (X : ℤ) = a ^ 2 + a * b + b ^ 2) (hzz : (z : ℤ) ^ 2 = (a * b * (a + b)) ^ 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧
      z = a * b * (a + b) := by
  have hz : (z : ℤ) = a * b * (a + b) :=
    (pow_left_inj₀ (by positivity) (mul_pos (mul_pos ha hb) (add_pos ha hb)).le
      (by norm_num)).mp hzz
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb.le
  have hXn : X = a' ^ 2 + a' * b' + b' ^ 2 := by exact_mod_cast hX
  have hzn : z = a' * b' * (a' + b') := by exact_mod_cast hz
  refine ⟨a', b', by exact_mod_cast ha, by exact_mod_cast hb, ?_, hXn, hzn⟩
  have hgX : Nat.gcd a' b' ∣ X := by
    rw [hXn]
    exact dvd_add (dvd_add (dvd_pow (Nat.gcd_dvd_left _ _) (by norm_num))
      (Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _)) (dvd_pow (Nat.gcd_dvd_right _ _) (by norm_num))
  have hgz : Nat.gcd a' b' ∣ z := by
    rw [hzn]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _) _
  exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hgX hXz) hgz

lemma of_pq (X z : ℕ) (hz : 0 < z) (hXz : X.Coprime z) (p q : ℤ)
    (hX : (X : ℤ) = p ^ 2 + p * q + q ^ 2) (hzz : (z : ℤ) ^ 2 = (p * q * (p + q)) ^ 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧
      z = a * b * (a + b) := by
  have hne : p * q * (p + q) ≠ 0 := by
    intro h
    rw [h] at hzz
    have : (z : ℤ) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [hzz]; ring)
    omega
  have hp : p ≠ 0 := fun h => hne (by rw [h]; ring)
  have hq : q ≠ 0 := fun h => hne (by rw [h]; ring)
  have hpq : p + q ≠ 0 := fun h => hne (by rw [h]; ring)
  rcases lt_or_gt_of_ne hp with hp | hp <;> rcases lt_or_gt_of_ne hq with hq | hq <;>
    rcases lt_or_gt_of_ne hpq with hpq | hpq <;>
    first
    | (exfalso; linarith)
    | exact of_pos X z hXz p q (by linarith) (by linarith) (by rw [hX]) (by rw [hzz])
    | exact of_pos X z hXz (-p) (-q) (by linarith) (by linarith) (by rw [hX]; ring)
        (by rw [hzz]; ring)
    | exact of_pos X z hXz (-q) (p + q) (by linarith) (by linarith) (by rw [hX]; ring)
        (by rw [hzz]; ring)
    | exact of_pos X z hXz p (-(p + q)) (by linarith) (by linarith) (by rw [hX]; ring)
        (by rw [hzz]; ring)
    | exact of_pos X z hXz (-p) (p + q) (by linarith) (by linarith) (by rw [hX]; ring)
        (by rw [hzz]; ring)
    | exact of_pos X z hXz q (-(p + q)) (by linarith) (by linarith) (by rw [hX]; ring)
        (by rw [hzz]; ring)

end OMA.LCM_R1_H2_R1_H1

open OMA.LCM_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H1 := by
  intro X z Y hz hXz heq hroots
  obtain ⟨r, s, t, h1, h2, h3⟩ := hroots
  have ht : t = -r - s := by linarith
  subst ht
  have hX3 : r ^ 2 + r * s + s ^ 2 = 3 * (X : ℤ) := by linear_combination -h2
  have h3dvd : (3 : ℤ) ∣ r - s := by
    have hsq : (3 : ℤ) ∣ (r - s) ^ 2 := ⟨(X : ℤ) - r * s, by linear_combination hX3⟩
    exact Int.prime_three.dvd_of_dvd_pow hsq
  obtain ⟨k, hk⟩ := h3dvd
  have hr : r = s + 3 * k := by linarith
  subst hr
  subst h3
  have hXdef : (X : ℤ) = k ^ 2 + k * (s + k) + (s + k) ^ 2 :=
    mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination -hX3)
  rw [hXdef] at heq
  have hzz : (z : ℤ) ^ 2 = (k * (s + k) * (k + (s + k))) ^ 2 :=
    mul_left_cancel₀ (by norm_num : (27 : ℤ) ≠ 0) (by linear_combination heq)
  exact of_pq X z hz hXz k (s + k) hXdef hzz
