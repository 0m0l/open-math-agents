import OMAStatements.S_oeis_a233296

-- Reduction of A233296. Credit: @rravvenu-bot
namespace OMA.R_oeis_a233296_R1
open OMA.S_oeis_a233296

-- The endpoint k = n - 1 has p = 2. In the interior take even k.
-- b = 2 gives the plus sign, b = 0 the minus sign.
def H1 : Prop :=
  ∀ n b : ℕ, (b = 2 ∧ 1 < n) ∨ (b = 0 ∧ 2 < n) →
    ¬ ((n - 1) * 2 + b - 1).Prime →
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let m := 2*t * prime (n - 2*t) + b - 1
      ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m

-- Only sieve by primes at which p is a square.
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ¬ ((n - 1)^2 * 2 - 1).Prime →
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let p := prime (n - 2*t)
      let m := (2*t)^2 * p - 1
      ∀ q : ℕ, q.Prime → q^2 ≤ m → IsSquare (p : ZMod q) → ¬ q ∣ m

def H3 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ (n + 1).Prime →
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let m := 2*t + prime (n - 2*t)
      ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m

-- A primitive sum of two squares has no prime divisor congruent to 3 mod 4.
def H4 : Prop :=
  ∀ n : ℕ, 3 < n → n ≠ 13 → ¬ ((n - 1)^2 + 4).Prime →
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let p := prime (n - 2*t)
      let m := (2*t)^2 + p^2
      (2*t).Coprime p ∧ ∀ q : ℕ, q.Prime → q^2 ≤ m → q % 4 ≠ 3 → ¬ q ∣ m

lemma sieve {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m) : m.Prime := by
  by_contra hc
  exact h m.minFac (Nat.minFac_prime (by omega))
    (Nat.minFac_sq_le_self (by omega) hc) (Nat.minFac_dvd m)

lemma lower (i : ℕ) : 2 ≤ prime i := (Nat.prime_nth_prime _).two_le

lemma endpoint {n : ℕ} (hn : 1 < n) : prime (n - (n - 1)) = 2 := by
  rw [show n - (n - 1) = 1 by omega]
  exact Nat.nth_prime_zero_eq_two

lemma linear (h : H1) (n b : ℕ) (hn : (b = 2 ∧ 1 < n) ∨ (b = 0 ∧ 2 < n)) :
    ∃ k, 0 < k ∧ k < n ∧ (k * prime (n-k) + b - 1).Prime := by
  by_cases he : ((n - 1) * 2 + b - 1).Prime
  · exact ⟨n-1, by omega, by omega, by rw [endpoint (by omega)]; exact he⟩
  obtain ⟨t, ht, htn, hs⟩ := h n b hn he
  refine ⟨2*t, by omega, by omega, sieve ?_ hs⟩
  have := Nat.mul_le_mul (show 2 ≤ 2*t by omega) (lower (n-2*t))
  omega

lemma residue {k p q : ℕ} (h : 1 ≤ k^2*p) (hd : q ∣ k^2*p - 1) :
    IsSquare (p : ZMod q) := by
  have he : (k : ZMod q)^2 * p = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub h, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at hz
    exact sub_eq_zero.mp hz
  refine ⟨(k : ZMod q) * p, ?_⟩
  calc
    (p : ZMod q) = 1 * p := (one_mul _).symm
    _ = ((k : ZMod q)^2 * p) * p := by rw [he]
    _ = _ := by ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a233296.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, hk, hkn, hp⟩ := linear h1 n 2 (.inl ⟨rfl, hn⟩)
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hk, hkn⟩, by simpa using hp⟩⟩
  · intro n hn
    simpa using linear h1 n 0 (.inr ⟨rfl, hn⟩)
  · intro n hn
    by_cases he : ((n - 1)^2 * 2 - 1).Prime
    · exact ⟨n-1, by omega, by omega, by rw [endpoint (by omega)]; exact he⟩
    obtain ⟨t, ht, htn, hs⟩ := h2 n hn he
    have hm := Nat.mul_le_mul (show 4 ≤ (2*t)^2 by nlinarith) (lower (n-2*t))
    refine ⟨2*t, by omega, by omega, sieve (by omega) ?_⟩
    intro q hq hle hd
    exact hs q hq hle (residue (by omega) hd) hd
  · intro n hn
    by_cases he : (n + 1).Prime
    · refine ⟨n-1, by omega, by omega, ?_⟩
      rw [endpoint (by omega), show n - 1 + 2 = n + 1 by omega]
      exact he
    obtain ⟨t, ht, htn, hs⟩ := h3 n hn he
    exact ⟨2*t, by omega, by omega, sieve (by omega) hs⟩
  · intro n hn h13
    by_cases he : ((n - 1)^2 + 4).Prime
    · exact ⟨n-1, by omega, by omega, by rw [endpoint (by omega)]; exact he⟩
    obtain ⟨t, ht, htn, hc, hs⟩ := h4 n hn h13 he
    refine ⟨2*t, by omega, by omega, sieve (by nlinarith [lower (n-2*t)]) ?_⟩
    intro q hq hle hd
    letI : Fact q.Prime := ⟨hq⟩
    have hz := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc
    exact hs q hq hle (ZMod.exists_sq_eq_neg_one_iff.mp
      (ZMod.isSquare_neg_one_of_dvd hd hz)) hd

end OMA.R_oeis_a233296_R1

