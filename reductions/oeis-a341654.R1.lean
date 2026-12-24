import OMAStatements.S_oeis_a341654

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

/-!
# Reduction of A341654 (sign conjecture for even n, k) to two Dickson-type prime-pair statements

T n k < 0 iff S n k has at least two elements. For even n = 2(a+1), k = 2(b+1):
* if a ≥ 1: j = 2^a * p, j + 1 = 3^b * q with p, q primes > 3 gives d(j) = n, d(j+1) = k (H1);
* if a = 0 (so b ≥ 1): j = p prime, j + 1 = 2^b * q with q an odd prime (H2).
Both H1 and H2 are special cases of Dickson's conjecture for two linear forms
(the forms are admissible), and are checked numerically for a, b < 60.
-/

namespace OMA.R_oeis_a341654_R1

open OMA.S_oeis_a341654

lemma card_divisors_prime_pow' {r : ℕ} (hr : r.Prime) (e : ℕ) :
    (Nat.divisors (r ^ e)).card = e + 1 := by
  rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]

lemma card_divisors_prime' {r : ℕ} (hr : r.Prime) : (Nat.divisors r).card = 2 := by
  rw [Nat.Prime.divisors hr]
  exact Finset.card_pair hr.one_lt.ne

lemma card_divisors_pow_mul_prime {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (e : ℕ) : (Nat.divisors (r ^ e * s)).card = (e + 1) * 2 := by
  have hc : Nat.Coprime (r ^ e) s := Nat.Coprime.pow_left e ((Nat.coprime_primes hr hs).2 hrs)
  rw [Nat.Coprime.card_divisors_mul hc, card_divisors_prime_pow' hr, card_divisors_prime' hs]

lemma T_neg_of_two {n k x y : ℕ} (hx : x ∈ S n k) (hy : y ∈ S n k) (hxy : x ≠ y) :
    T n k < 0 := by
  have hne : S n k ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩
  have hcard : (S n k).encard ≠ 1 := by
    intro h
    obtain ⟨z, hz⟩ := Set.encard_eq_one.mp h
    have h1 : x = z := by rw [hz] at hx; exact hx
    have h2 : y = z := by rw [hz] at hy; exact hy
    exact hxy (h1.trans h2.symm)
  have hmin_mem : sInf (S n k) ∈ S n k := Nat.sInf_mem ⟨x, hx⟩
  have hpos : 0 < sInf (S n k) := hmin_mem.1
  unfold T
  rw [if_neg hne, if_neg hcard]
  omega

/-- Dickson-type instance (j even): for a ≥ 1 and any b, two primes p > 3 with
(2^a p + 1)/3^b a prime > 3. -/
def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → ∃ p₁ q₁ p₂ q₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ q₁.Prime ∧ p₂.Prime ∧ q₂.Prime ∧
    3 < p₁ ∧ 3 < q₁ ∧ 3 < p₂ ∧ 3 < q₂ ∧ 2 ^ a * p₁ + 1 = 3 ^ b * q₁ ∧ 2 ^ a * p₂ + 1 = 3 ^ b * q₂

/-- Dickson-type instance (j prime): for b ≥ 1, two primes p with (p + 1)/2^b an odd prime. -/
def H2 : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ p₁ q₁ p₂ q₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ q₁.Prime ∧ p₂.Prime ∧ q₂.Prime ∧
    2 < q₁ ∧ 2 < q₂ ∧ p₁ + 1 = 2 ^ b * q₁ ∧ p₂ + 1 = 2 ^ b * q₂

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341654.main := by
  intro h1 h2 n k hn hk hev hek hnk
  obtain ⟨m, rfl⟩ := hev
  obtain ⟨l, rfl⟩ := hek
  obtain ⟨b, rfl⟩ : ∃ b, l = b + 1 := ⟨l - 1, by omega⟩
  by_cases hm : m = 1
  · subst hm
    have hb : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; exact absurd rfl hnk
      · exact h
    obtain ⟨p₁, q₁, p₂, q₂, hne, hp₁, hq₁, hp₂, hq₂, hq₁2, hq₂2, e₁, e₂⟩ := h2 b hb
    have mem : ∀ p q : ℕ, p.Prime → q.Prime → 2 < q → p + 1 = 2 ^ b * q →
        p ∈ S (1 + 1) (b + 1 + (b + 1)) := by
      intro p q hp hq hq2 e
      refine ⟨hp.pos, card_divisors_prime' hp, ?_⟩
      rw [e, card_divisors_pow_mul_prime Nat.prime_two hq (by omega)]
      ring
    exact T_neg_of_two (mem p₁ q₁ hp₁ hq₁ hq₁2 e₁) (mem p₂ q₂ hp₂ hq₂ hq₂2 e₂) hne
  · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    have ha : 1 ≤ a := by omega
    obtain ⟨p₁, q₁, p₂, q₂, hne, hp₁, hq₁, hp₂, hq₂, hp₁3, hq₁3, hp₂3, hq₂3, e₁, e₂⟩ :=
      h1 a b ha
    have mem : ∀ p q : ℕ, p.Prime → q.Prime → 3 < p → 3 < q → 2 ^ a * p + 1 = 3 ^ b * q →
        2 ^ a * p ∈ S (a + 1 + (a + 1)) (b + 1 + (b + 1)) := by
      intro p q hp hq hp3 hq3 e
      refine ⟨by positivity, ?_, ?_⟩
      · rw [card_divisors_pow_mul_prime Nat.prime_two hp (by omega)]
        ring
      · rw [e, card_divisors_pow_mul_prime Nat.prime_three hq (by omega)]
        ring
    refine T_neg_of_two (mem p₁ q₁ hp₁ hq₁ hp₁3 hq₁3 e₁) (mem p₂ q₂ hp₂ hq₂ hp₂3 hq₂3 e₂) ?_
    intro h
    exact hne (Nat.eq_of_mul_eq_mul_left (by positivity) h)

end OMA.R_oeis_a341654_R1

example : OMA.R_oeis_a341654_R1.H1 → OMA.R_oeis_a341654_R1.H2 → type_of% @_root_.OMA.S_oeis_a341654.main := OMA.R_oeis_a341654_R1.main
