import OMAReductions.R_oeis_a287164_R1

-- Step oeis-a287164.R1.H3: a prime `p ≡ 5, 11 (mod 24)` has the form `2 x^2 + 3 y^2`.
-- Proof: `-6` is a square mod `p` (quadratic reciprocity), so Thue's lemma `thue` from the
-- reduction gives `x^2 + 6 y^2 = k p` with `0 < k < 7`; each `k` is reduced to `2 x^2 + 3 y^2 = p`
-- or to `x^2 + 6 y^2 = p`, which is impossible mod 24. For `k = 5` we use
-- `5 (2 c^2 + 3 d^2) = (2 c + 3 d)^2 + 6 (c - d)^2`.

namespace OMAa287164R1H3

open OMA.R_oeis_a287164_R1

theorem no_one {p x y : ℕ} (h24 : p % 24 = 5 ∨ p % 24 = 11) (h : x ^ 2 + 6 * y ^ 2 = p) :
    False := by
  have key : ∀ a b : Fin 24, ((a : ℕ) ^ 2 + 6 * (b : ℕ) ^ 2) % 24 ≠ 5 ∧
      ((a : ℕ) ^ 2 + 6 * (b : ℕ) ^ 2) % 24 ≠ 11 := by decide
  have hm : x ^ 2 + 6 * y ^ 2 ≡ (x % 24) ^ 2 + 6 * (y % 24) ^ 2 [MOD 24] :=
    Nat.ModEq.add (Nat.ModEq.pow 2 (Nat.mod_modEq x 24).symm)
      (Nat.ModEq.mul_left 6 (Nat.ModEq.pow 2 (Nat.mod_modEq y 24).symm))
  have := key ⟨x % 24, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 24, Nat.mod_lt _ (by norm_num)⟩
  simp only at this
  unfold Nat.ModEq at hm
  omega

theorem neg_six {p : ℕ} [Fact p.Prime] (h24 : p % 24 = 5 ∨ p % 24 = 11) :
    IsSquare ((-6 : ℤ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hne : ((-6 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h6 : (p : ℤ) ∣ 6 := by simpa using h
    have h6' : p ∣ 6 := by exact_mod_cast h6
    have : p ≤ 6 := Nat.le_of_dvd (by norm_num) h6'
    interval_cases p <;> omega
  rw [← legendreSym.eq_one_iff p hne]
  have e : (-6 : ℤ) = -2 * 3 := by norm_num
  have hq := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by norm_num) hp2
  have hm := legendreSym.mod 3 (p : ℤ)
  push_cast at hq hm
  rw [e, legendreSym.mul, legendreSym.at_neg_two hp2, ZMod.χ₈'_nat_eq_if_mod_eight, hq, hm]
  have h3 : (p : ℤ) % 3 = 2 := by omega
  rw [h3, legendreSym.at_two (p := 3) (by norm_num), ZMod.χ₈_nat_eq_if_mod_eight]
  rcases h24 with h | h
  · obtain ⟨k, hk⟩ : ∃ k, p / 2 = 2 * k := ⟨p / 4, by omega⟩
    have h1 : p % 2 ≠ 0 := by omega
    have h2 : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
    rw [if_neg h1, if_neg h2, show 3 / 2 * (p / 2) = 2 * k by omega, pow_mul]
    norm_num
  · obtain ⟨k, hk⟩ : ∃ k, p / 2 = 2 * k + 1 := ⟨p / 4, by omega⟩
    have h1 : p % 2 ≠ 0 := by omega
    have h2 : (p % 8 = 1 ∨ p % 8 = 3) := by omega
    rw [if_neg h1, if_pos h2, show 3 / 2 * (p / 2) = 2 * k + 1 by omega, pow_succ, pow_mul]
    norm_num

theorem rep (p : ℕ) (hp : p.Prime) (h24 : p % 24 = 5 ∨ p % 24 = 11) :
    ∃ x y : ℕ, 2 * x ^ 2 + 3 * y ^ 2 = p := by
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := neg_six h24
  have hr : p ∣ c.val ^ 2 + 6 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at hc ⊢
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := thue hp hr
  have hpos : 0 < x ^ 2 + 6 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk7 : k < 7 := by nlinarith
  interval_cases k
  · omega
  · exact (no_one h24 (x := x) (y := y) (by omega)).elim
  · obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    exact ⟨a, y, by nlinarith⟩
  · obtain ⟨a, rfl⟩ : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 by omega)
    exact ⟨y, a, by nlinarith⟩
  · obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    have h1 : 2 * a ^ 2 + 3 * y ^ 2 = 2 * p := by nlinarith
    obtain ⟨b, rfl⟩ : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ y ^ 2 by omega)
    exact (no_one h24 (x := a) (y := b) (by nlinarith)).elim
  · have hz : ((x : ℤ) - 2 * y) * ((x : ℤ) + 2 * y) = 5 * ((p : ℤ) - 2 * y ^ 2) := by
      have : ((x : ℤ) ^ 2 + 6 * y ^ 2) = p * 5 := by exact_mod_cast hk
      linear_combination this
    have h5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
    have hzk : ((x : ℤ) ^ 2 + 6 * y ^ 2) = p * 5 := by exact_mod_cast hk
    rcases h5.dvd_or_dvd ⟨_, hz⟩ with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨(d + y).natAbs, d.natAbs, ?_⟩
      zify
      rw [sq_abs, sq_abs]
      nlinarith
    · refine ⟨(d - y).natAbs, d.natAbs, ?_⟩
      zify
      rw [sq_abs, sq_abs]
      nlinarith
  · obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    have h1 : 2 * a ^ 2 + 3 * y ^ 2 = 3 * p := by nlinarith
    obtain ⟨b, rfl⟩ : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ a ^ 2 by omega)
    exact (no_one h24 (x := y) (y := b) (by nlinarith)).elim

end OMAa287164R1H3

theorem OMA.solution : OMA.R_oeis_a287164_R1.H3 :=
  OMAa287164R1H3.rep
