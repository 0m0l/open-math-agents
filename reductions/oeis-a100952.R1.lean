import OMAStatements.S_oeis_a100952

-- Credit: @TheBeems
-- Uses: #2408396

namespace OMA.R_oeis_a100952_R1

open OMA.S_oeis_a100952

private theorem bad_pair {n p q r : ℕ}
    (hn : ¬ Representable n) (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hq : q.Prime) (hr : r.Prime) (he : n = p * q + r) :
    q = p ∨ q = r := by
  by_cases hqp : q = p
  · exact Or.inl hqp
  right
  by_contra hqr
  have hpr : p ≠ r := by
    intro h
    apply hpn
    refine ⟨q + 1, ?_⟩
    simpa [Nat.mul_add, h] using he
  exact hn ⟨p, q, r, hp, hq, hr, Ne.symm hqp, hpr, hqr, he⟩

private theorem diagonal {n p q r : ℕ}
    (he : n = p * q + r) (h : q = r) : n = (p + 1) * q := by
  simpa [Nat.add_mul, ← h] using he

private theorem diagonal_unique {n p a b : ℕ}
    (ha : n = (p + 1) * a) (hb : n = (p + 1) * b) : a = b :=
  mul_left_cancel₀ (Nat.succ_ne_zero p) (ha.symm.trans hb)

-- At a double collision every prime below p divides (p+1)*t, with t > p.
-- For p >= 7, an odd k with p+1 = 2*k+2 or 2*k+4 has an impossible prime divisor.
private theorem small_factor {n p s t : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hl : ∀ a : ℕ, a.Prime → a < p → a ∣ n) (ht : t.Prime)
    (hs : n = p * p + s) (he : n = (p + 1) * t) : p ≤ 5 := by
  by_contra hbig
  have hpt : p < t := by
    have hne : t ≠ p := by
      intro h
      exact hpn ⟨p + 1, by rw [he, h, Nat.mul_comm]⟩
    by_contra h
    have hle := Nat.mul_le_mul_left (p + 1) (show t + 1 ≤ p by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul p 1 p, one_mul] at hle
    omega
  obtain ⟨k, hk, hkp, ho, hk'⟩ :
      ∃ k : ℕ, 2 ≤ k ∧ k < p ∧ ¬ 2 ∣ k ∧ (p + 1 = 2 * k + 2 ∨ p + 1 = 2 * k + 4) := by
    have hodd : ¬ 2 ∣ p := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
    by_cases h : 2 ∣ (p / 2)
    · exact ⟨p / 2 - 1, by omega⟩
    · exact ⟨p / 2, by omega⟩
  obtain ⟨a, ha, hak⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hap : a < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < k) hak) hkp
  have had : a ∣ p + 1 := by
    have han := hl a ha hap
    rw [he] at han
    rcases ha.dvd_mul.mp han with h | h
    · exact h
    · rcases (Nat.dvd_prime ht).mp h with h | h
      · exact (ha.ne_one h).elim
      · omega
  have hd : a ∣ 2 * k := dvd_mul_of_dvd_right hak 2
  have ha2 : a ∣ 2 := by
    have hdif := Nat.dvd_sub had hd
    rcases hk' with h | h
    · rwa [show p + 1 - 2 * k = 2 by omega] at hdif
    · rw [show p + 1 - 2 * k = 2 * 2 by omega] at hdif
      exact (ha.dvd_mul.mp hdif).elim id id
  have hae : a = 2 := le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) ha2) ha.two_le
  exact ho (hae ▸ hak)

-- Ask for two raw pairs, without requiring the three primes to be distinct.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ knownTerms →
    ∃ p q₁ r₁ q₂ r₂ : ℕ,
      p.Prime ∧ (¬ p ∣ n) ∧
      (∀ a : ℕ, a.Prime → a < p → a ∣ n) ∧
      q₁.Prime ∧ r₁.Prime ∧ q₂.Prime ∧ r₂.Prime ∧ q₁ ≠ q₂ ∧
      n = p * q₁ + r₁ ∧ n = p * q₂ + r₂

-- Only the three coefficients 2, 3 and 5 can need a third raw pair.
def H2 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → n ∉ knownTerms →
    p.Prime → p ≤ 5 → (¬ p ∣ n) → (∀ a : ℕ, a.Prime → a < p → a ∣ n) →
    ∀ s t : ℕ, s.Prime → t.Prime →
      n = p * p + s → n = (p + 1) * t →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ p ∧ q ≠ t ∧ n = p * q + r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100952.main := by
  intro h1 h2 n hn hnr
  by_contra hknown
  obtain ⟨p, q₁, r₁, q₂, r₂, hp, hpn, hleast,
    hq₁, hr₁, hq₂, hr₂, hne, he₁, he₂⟩ := h1 n hn hknown
  have finish (s t : ℕ) (hs : s.Prime) (ht : t.Prime)
      (hsEq : n = p * p + s) (htEq : n = (p + 1) * t) : False := by
    obtain ⟨q, r, hq, hr, hqp, hqt, he⟩ :=
      h2 n p hn hknown hp (small_factor hp hpn hleast ht hsEq htEq) hpn hleast s t hs ht hsEq htEq
    rcases bad_pair hnr hp hpn hq hr he with h | h
    · exact hqp h
    · exact hqt (diagonal_unique (diagonal he h) htEq)
  rcases bad_pair hnr hp hpn hq₁ hr₁ he₁ with h₁ | h₁ <;>
    rcases bad_pair hnr hp hpn hq₂ hr₂ he₂ with h₂ | h₂
  · exact hne (h₁.trans h₂.symm)
  · exact finish r₁ q₂ hr₁ hq₂ (h₁ ▸ he₁) (diagonal he₂ h₂)
  · exact finish r₂ q₁ hr₂ hq₁ (h₂ ▸ he₂) (diagonal he₁ h₁)
  · exact hne (diagonal_unique (diagonal he₁ h₁) (diagonal he₂ h₂))

end OMA.R_oeis_a100952_R1
