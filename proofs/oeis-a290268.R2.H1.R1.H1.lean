import OMAReductions.R_oeis_a290268_R2_H1_R1

-- Credit: @felayerlatos
-- Source: https://oeis.org/A290268
-- Use the exact product identity in the parent reduction. Throughout k = D - 1.
namespace SevenDepths
open Polynomial Finset

def seed : ℕ → ℤ
  | 0 => 1
  | _ + 1 => 0

-- Multiply the coefficient row by (X + a).
def lower (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => v i

def addRoot (a : ℤ) (v : ℕ → ℤ) (i : ℕ) : ℤ := a * v i + lower v i

def plusRow : ℕ → ℕ → ℤ
  | 0 => seed
  | m + 1 => addRoot (m + 1 : ℤ) (plusRow m)

def minusRow (v : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => v
  | n + 1 => addRoot (-(n + 1 : ℤ)) (minusRow v n)

def bad : ℕ := 6654756733383053421724584730811378987183508000


lemma plus_coeff (m i : ℕ) :
    (∏ j ∈ range m, (C ((j : ℚ) + 1) + X)).coeff i = (plusRow m i : ℚ) := by
  induction m generalizing i with
  | zero => cases i <;> simp [plusRow, seed, coeff_one]
  | succ m ih =>
    rw [prod_range_succ, mul_add]
    cases i <;> simp only [coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero,
      plusRow, addRoot, lower, ih, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_one, Int.cast_zero] <;> ring

lemma product_coeff (m q i : ℕ) :
    ((∏ j ∈ range m, (C ((j : ℚ) + 1) + X)) *
      ∏ j ∈ range q, (X - C ((j : ℚ) + 1))).coeff i =
      (minusRow (plusRow m) q i : ℚ) := by
  induction q generalizing i with
  | zero => rw [prod_range_zero, mul_one, minusRow, plus_coeff]
  | succ q ih =>
    rw [prod_range_succ (f := fun j : ℕ => X - C ((j : ℚ) + 1)), ← mul_assoc, mul_sub]
    cases i <;> simp only [coeff_sub, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero,
      minusRow, addRoot, lower, ih, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_neg, Int.cast_one, Int.cast_zero] <;> ring

lemma plus_zero (m : ℕ) : plusRow m 0 = (m.factorial : ℤ) := by
  induction m with
  | zero => simp [plusRow, seed]
  | succ m ih => simp [plusRow, addRoot, lower, ih, Nat.factorial_succ]

-- After X ↦ pX, divide out one p for each multiple of p in 1,...,q.
-- The remaining row modulo p is a unit times the row of length q / p.
-- Giving an integer lift for each coefficient avoids any division modulo p.
lemma scale {p : ℕ} (hp : p.Prime) {v : ℕ → ℤ} (hv : ¬ (p : ℤ) ∣ v 0) (q : ℕ) :
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ ∀ i : ℕ, ∃ z : ℤ,
      minusRow v q i * (p : ℤ)^i =
        (p : ℤ)^(q / p) * (u * minusRow seed (q / p) i + (p : ℤ) * z) := by
  induction q with
  | zero =>
    refine ⟨v 0, hv, ?_⟩
    intro i
    cases i with
    | zero => exact ⟨0, by simp [minusRow, seed]⟩
    | succ i =>
      refine ⟨v (i+1) * (p : ℤ)^i, ?_⟩
      simp only [Nat.zero_div, minusRow, seed, pow_zero, pow_succ]
      ring
  | succ q ih =>
    obtain ⟨u, hu, h⟩ := ih
    have lo (i : ℕ) : ∃ b : ℤ,
        lower (minusRow v q) i * (p : ℤ)^i =
          (p : ℤ)^(q/p) * p * (u * lower (minusRow seed (q/p)) i + p * b) := by
      cases i with
      | zero => exact ⟨0, by simp [lower]⟩
      | succ i =>
        obtain ⟨z, hz⟩ := h i
        refine ⟨z, ?_⟩
        rw [lower, lower, pow_succ, ← mul_assoc, hz]
        ring
    by_cases hd : p ∣ q+1
    · have hm : (q : ℤ)+1 = p * (((q / p : ℕ) : ℤ) + 1) := by
        have hq := Nat.mul_div_cancel' hd
        rw [Nat.succ_div_of_dvd hd] at hq
        exact_mod_cast hq.symm
      refine ⟨u, hu, ?_⟩
      intro i
      obtain ⟨a, ha⟩ := h i
      obtain ⟨b, hb⟩ := lo i
      refine ⟨b - (((q / p : ℕ) : ℤ) + 1) * a, ?_⟩
      rw [Nat.succ_div_of_dvd hd, minusRow, minusRow, addRoot, addRoot, add_mul,
        mul_assoc, ha, hb, hm, pow_succ]
      ring
    · have hpr := Nat.prime_iff_prime_int.mp hp
      have hu' : ¬ (p : ℤ) ∣ -((q : ℤ)+1) * u := by
        rw [hpr.dvd_mul, dvd_neg]
        exact not_or.mpr ⟨by exact_mod_cast hd, hu⟩
      refine ⟨_, hu', ?_⟩
      intro i
      obtain ⟨a, ha⟩ := h i
      obtain ⟨b, hb⟩ := lo i
      refine ⟨-((q : ℤ)+1)*a + u * lower (minusRow seed (q/p)) i + p*b, ?_⟩
      rw [Nat.succ_div_of_not_dvd hd, minusRow, addRoot, add_mul, mul_assoc, ha, hb]
      ring

lemma detected {p m q k : ℕ} (hp : p.Prime) (hm : m < p)
    (good : ¬ (p : ℤ) ∣ minusRow seed (q / p) k) : minusRow (plusRow m) q k ≠ 0 := by
  have hv : ¬ (p : ℤ) ∣ plusRow m 0 := by
    rw [plus_zero, Int.natCast_dvd_natCast, hp.dvd_factorial]
    exact not_le.mpr hm
  obtain ⟨u, hu, h⟩ := scale hp hv q
  obtain ⟨z, hz⟩ := h k
  intro he
  rw [he, zero_mul] at hz
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr := (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ hn)
  have hd : (p : ℤ) ∣ u * minusRow seed (q / p) k := ⟨-z, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hr⟩
  exact good (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_left hu)


-- The 35 small coefficients all divide bad. No prime factor of bad exceeds
-- 41057; the short covering chain handles smaller Bertrand intervals.
lemma bad_bound {p : ℕ} (hp : p.Prime) (h : p ∣ bad) : p ≤ 41057 := by
  have fac : bad = 41057 * 41055 * 41040 * 40898 * 40655 * 35197 *
      33481 * 19807 * 10831 * 1747 * 131 := by decide
  rw [fac] at h
  simp only [hp.dvd_mul, or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals exact (Nat.le_of_dvd (by decide) h).trans (by decide)

lemma interval_prime (x : ℕ) (hx : 18 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ 2*x ∧ ¬ p ∣ bad := by
  by_cases big : 41057 ≤ x
  · obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
    exact ⟨p, hp, hlt, hle, fun h => (bad_bound hp h).not_gt (big.trans_lt hlt)⟩
  by_cases x31 : x < 31
  · exact ⟨31, by norm_num, x31, by omega, by decide⟩
  by_cases x59 : x < 59
  · exact ⟨59, by norm_num, x59, by omega, by decide⟩
  by_cases x113 : x < 113
  · exact ⟨113, by norm_num, x113, by omega, by decide⟩
  by_cases x223 : x < 223
  · exact ⟨223, by norm_num, x223, by omega, by decide⟩
  by_cases x443 : x < 443
  · exact ⟨443, by norm_num, x443, by omega, by decide⟩
  by_cases x883 : x < 883
  · exact ⟨883, by norm_num, x883, by omega, by decide⟩
  by_cases x1759 : x < 1759
  · exact ⟨1759, by norm_num, x1759, by omega, by decide⟩
  by_cases x3517 : x < 3517
  · exact ⟨3517, by norm_num, x3517, by omega, by decide⟩
  by_cases x7027 : x < 7027
  · exact ⟨7027, by norm_num, x7027, by omega, by decide⟩
  by_cases x14051 : x < 14051
  · exact ⟨14051, by norm_num, x14051, by omega, by decide⟩
  by_cases x28099 : x < 28099
  · exact ⟨28099, by norm_num, x28099, by omega, by decide⟩
  exact ⟨56197, by norm_num, by omega, by omega, by decide⟩


lemma short_rows : ∀ k : Fin 9, 2 ≤ k.val → ∀ s : Fin 16,
    k.val ≤ s.val → s.val < 2*k.val → minusRow seed s.val k.val ∣ (bad : ℤ) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma small_rows : ∀ D : Fin 10, 3 ≤ D.val → ∀ q : Fin 288,
    1 ≤ q.val → q.val < 36 * (D.val - 1) → (q.val ≠ 2*D.val ∨ D.val % 2 = 1) →
      minusRow (plusRow (2*D.val)) q.val (D.val - 1) ≠ 0 := by
  decide +kernel


lemma long_row (k q : ℕ) (hlo : 2 ≤ k) (hhi : k ≤ 8) (hq : 36*k ≤ q) :
    minusRow (plusRow (2*(k+1))) q k ≠ 0 := by
  have hk : 0 < 2*k := by omega
  let x := q / (2*k)
  have hx : 18 ≤ x := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  obtain ⟨p, hp, hxp, hpx, hgood⟩ := interval_prime x hx
  have low : k ≤ q / p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    calc
      k * p ≤ k * (2*x) := Nat.mul_le_mul_left _ hpx
      _ = 2*k*x := by ring
      _ ≤ q := Nat.mul_div_le _ _
  have high : q / p < 2*k := by
    rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).mp hxp
  apply detected hp (by omega)
  intro hd
  have hs := short_rows ⟨k, by omega⟩ hlo ⟨q / p, by omega⟩ low high
  exact hgood (Int.natCast_dvd_natCast.mp (hd.trans hs))

lemma nonzero (D q : ℕ) (hd : 3 ≤ D) (hu : D ≤ 9) (hq : 1 ≤ q)
    (he : q ≠ 2*D ∨ Odd D) : minusRow (plusRow (2*D)) q (D-1) ≠ 0 := by
  by_cases h : q < 36 * (D-1)
  · apply small_rows ⟨D, by omega⟩ hd ⟨q, by omega⟩ hq h
    change q ≠ 2*D ∨ D % 2 = 1
    exact he.imp_right Nat.odd_iff.mp
  · have hlong := long_row (D-1) q (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)] at hlong

end SevenDepths

open Polynomial Finset

theorem OMA.solution : OMA.R_oeis_a290268_R2_H1_R1.H1 := by
  intro D q hd hu hq he
  have hc : 2 * (D : ℚ) = ((2*D : ℕ) : ℚ) := by push_cast; rfl
  rw [hc, OMA.R_oeis_a290268_R2_H1_R1.fallen]
  have h := coeff_X_mul
    ((∏ j ∈ range (2*D), (C ((j : ℚ) + 1) + X)) *
      ∏ j ∈ range q, (X - C ((j : ℚ) + 1))) (D-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D)] at h
  rw [h, SevenDepths.product_coeff]
  exact fun hz => SevenDepths.nonzero D q hd hu hq he (Int.cast_eq_zero.mp hz)
