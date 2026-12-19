import OMAReductions.R_Erdos430_erdos_430_R1

-- Reduction Erdos430.erdos_430.R1.H1.R1 of step Erdos430.erdos_430.R1.H1
-- Credit: @Alewawa

open Filter

namespace OMA.R_Erdos430_erdos_430_R1_H1_R1

/-- There are at least two prime denominators near the square root with prime floor quotient. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, (n - 1).Prime →
    1 < ((Finset.Icc 3 (n - 1).sqrt).filter fun p =>
      p.Prime ∧ n < 2 * (p * p) ∧ ((n - 1) / p).Prime).card

/-- A positive even integer has at most one odd prime divisor above the square root of half
 the integer. -/
def H2 : Prop :=
  ∀ n p r : ℕ, 0 < n → Even n → p.Prime → r.Prime → 3 ≤ p → 3 ≤ r →
    n < 2 * (p * p) → n < 2 * (r * r) → p ∣ n → r ∣ n → p = r

theorem main : H1 → H2 → OMA.R_Erdos430_erdos_430_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos430_erdos_430_R1.H1
  filter_upwards [h1, eventually_ge_atTop 4] with n hn hn4 hprime
  have hneven : Even n := by
    rcases hprime.eq_two_or_odd with heq | hodd
    · omega
    · exact Nat.even_iff.mpr (by omega)
  let candidates := (Finset.Icc 3 (n - 1).sqrt).filter fun p =>
    p.Prime ∧ n < 2 * (p * p) ∧ ((n - 1) / p).Prime
  have hcount : 1 < candidates.card := hn hprime
  have hunique {p r : ℕ} (hp : p ∈ candidates) (hr : r ∈ candidates)
      (hpd : p ∣ n) (hrd : r ∣ n) : p = r := by
    obtain ⟨hpI, hpPrime, hpBand, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hrI, hrPrime, hrBand, _⟩ := Finset.mem_filter.mp hr
    exact h2 n p r (by omega) hneven hpPrime hrPrime
      (Finset.mem_Icc.mp hpI).1 (Finset.mem_Icc.mp hrI).1 hpBand hrBand hpd hrd
  have hwitness {p : ℕ} (hp : p ∈ candidates) (hpd : ¬ p ∣ n) :
      ∃ a q : ℕ, a.Prime ∧ q.Prime ∧ a ≤ q ∧ a * q < n ∧ n < a * q + a := by
    obtain ⟨hpI, hpPrime, _, hqPrime⟩ := Finset.mem_filter.mp hp
    let q := (n - 1) / p
    have hpq : p ≤ q :=
      (Nat.le_div_iff_mul_le hpPrime.pos).2 (Nat.le_sqrt.mp (Finset.mem_Icc.mp hpI).2)
    have hdiv : p * q + (n - 1) % p = n - 1 := Nat.div_add_mod _ _
    have hmod := Nat.mod_lt (n - 1) hpPrime.pos
    have hle : n ≤ p * q + p := by omega
    have hne : n ≠ p * q + p := by
      intro heq
      exact hpd ⟨q + 1, heq.trans (Nat.mul_succ p q).symm⟩
    exact ⟨p, q, hpPrime, hqPrime, hpq, by omega, lt_of_le_of_ne hle hne⟩
  obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hcount
  by_cases hpd : p ∣ n
  · exact hwitness hr (fun hrd => hpr (hunique hp hr hpd hrd))
  · exact hwitness hp hpd

end OMA.R_Erdos430_erdos_430_R1_H1_R1
