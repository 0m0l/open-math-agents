import OMAReductions.R_oeis_a114785_R1_H2_R1

-- Credit: @lettucrisp (Codex, gpt-6.2-sol); @Alewawa for the parent reduction.
-- When the sieve does not yet reach the suffix prime, the single prefix
-- length B! works simultaneously at every prime in the sieve.

namespace OMA.R_oeis_a114785_R1_H2_R1_H1_R1

open OMA.S_oeis_a114785 (prefixed prime)

private theorem prefix_coprime {B p : ℕ} (hp : p.Prime) (hBp : B < p) :
    (prefixed B.factorial p).Coprime B.factorial := by
  by_contra h
  obtain ⟨q, hq, hprefix, hfactorial⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hqB := (hq.dvd_factorial).mp hfactorial
  have hqp : ¬ q ∣ p := fun hd =>
    (ne_of_lt (hqB.trans_lt hBp)) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
  let : Fact q.Prime := ⟨hq⟩
  let k := B.factorial
  let d := (Nat.digits 10 p).length
  have hd : d ≠ 0 := by
    simpa [d, List.length_eq_zero_iff] using
      (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero)
  have hterm :
      (3 : ZMod q) * (↑((10 ^ k - 1) / 9 : ℕ) : ZMod q) * (10 : ZMod q)^d = 0 := by
    by_cases h10 : (10 : ZMod q) = 0
    · simp [h10, zero_pow hd]
    by_cases h3 : (3 : ZMod q) = 0
    · simp [h3]
    have hq2 := hq.two_le
    have hperiod : q - 1 ∣ k :=
      Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨t, ht⟩ := hperiod
    have hpow : (10 : ZMod q)^k = 1 := by
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one h10, one_pow]
    have hnatpow : 1 ≤ (10 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
    have hmod1 : (10 : ℕ)^k % 9 = 1 := by
      have hm : (10 : ℕ) ≡ 1 [MOD 9] := by decide
      simpa [Nat.ModEq] using hm.pow k
    have hm9 : 9 ∣ (10 : ℕ)^k - 1 := ⟨10 ^ k / 9, by
      have aux := Nat.mod_add_div ((10 : ℕ)^k) 9
      omega⟩
    have hsub : (↑((10 : ℕ)^k - 1) : ZMod q) = 0 := by
      rw [Nat.cast_sub hnatpow, Nat.cast_pow, Nat.cast_one]
      norm_num [hpow]
    have hmul : (↑(((10 : ℕ)^k - 1) / 9) : ZMod q) * (9 : ZMod q) = 0 := by
      calc
        _ = (↑((((10 : ℕ)^k - 1) / 9) * 9) : ZMod q) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat]
        _ = 0 := by rw [Nat.div_mul_cancel hm9]; exact hsub
    have h9 : (9 : ZMod q) ≠ 0 := by
      rw [show (9 : ZMod q) = 3 * 3 by norm_num]
      exact mul_ne_zero h3 h3
    simp [(mul_eq_zero.mp hmul).resolve_right h9]
  apply hqp
  apply (ZMod.natCast_eq_zero_iff p q).mp
  have hz := (ZMod.natCast_eq_zero_iff (prefixed B.factorial p) q).mpr hprefix
  simpa only [prefixed, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← show k = B.factorial from rfl, ← show d = (Nat.digits 10 p).length from rfl,
    hterm, zero_add] using hz

/-- The first sieve threshold at which the suffix prime is included. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → prime 100 < p →
    ∃ k : ℕ, 0 < k ∧ k ≤ p.factorial ∧ (prefixed k p).Coprime p.factorial

/-- Every subsequent prime threshold. A composite threshold uses exactly the
same prime divisors as the preceding prime threshold. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → prime 100 < p → q.Prime → p < q →
    ∃ k : ℕ, 0 < k ∧ k ≤ q.factorial ∧ (prefixed k p).Coprime q.factorial

theorem main : H1 → H2 → OMA.R_oeis_a114785_R1_H2_R1.H1 := by
  intro first subsequent p hp hpLarge B
  by_cases h : p ≤ B
  · let q := Nat.findGreatest Nat.Prime B
    have hpq : p ≤ q := Nat.le_findGreatest h hp
    have hq : q.Prime := Nat.findGreatest_spec h hp
    have hqB : q ≤ B := Nat.findGreatest_le B
    have witness : ∃ k : ℕ, 0 < k ∧ k ≤ q.factorial ∧
        (prefixed k p).Coprime q.factorial := by
      rcases hpq.eq_or_lt with heq | hlt
      · simpa only [← heq] using first p hp hpLarge
      · exact subsequent p q hp hpLarge hq hlt
    obtain ⟨k, hk, hkq, hcop⟩ := witness
    refine ⟨k, hk, hkq.trans (Nat.factorial_le hqB), ?_⟩
    by_contra hn
    obtain ⟨r, hr, hra, hrB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hrq : r ≤ q := Nat.le_findGreatest ((hr.dvd_factorial).mp hrB) hr
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r, hr, hra, (hr.dvd_factorial).mpr hrq⟩) hcop
  · exact ⟨B.factorial, Nat.factorial_pos B, le_rfl, prefix_coprime hp (lt_of_not_ge h)⟩

end OMA.R_oeis_a114785_R1_H2_R1_H1_R1
