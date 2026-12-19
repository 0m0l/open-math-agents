import OMAReductions.R_oeis_a088647_R1

-- Reduction oeis-a088647.R1.H3.R1 of step oeis-a088647.R1.H3
-- Credit: @icypeppers

/-!
Split at the decimal-length boundary. Each interval now needs a search only on residues
where none of the twelve concatenations has a prime divisor at most 10,000. For those survivors,
a proper divisor above 10,000 and at most the square root is a certificate of compositeness.
-/

namespace OMA.R_oeis_a088647_R1_H3_R1

open OMA.S_oeis_a088647

private theorem length_of_digits_between_powers {m k : ℕ}
    (hlower : 10 ^ k ≤ m) (hupper : m < 10 ^ (k + 1)) :
    (Nat.digits 10 m).length = k + 1 := by
  have hbase : 1 < (10 : ℕ) := by decide
  have hlo := (Nat.lt_digits_length_iff hbase m).2 hlower
  have hhi := (Nat.digits_length_le_iff hbase m).2 hupper
  omega

private theorem composite_of_proper_factor {n q : ℕ} (hq : 1 < q) (hqn : q < n)
    (hdvd : q ∣ n) : ¬ n.Prime := by
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hdvd with h | h <;> omega

/-- Residual factor certificates for twelve-digit candidates. -/
def H1 : Prop :=
  let prefixes : List ℕ :=
    [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589]
  ∀ m : ℕ, 510720654589 < m → m < 10 ^ 12 →
    (∀ x ∈ prefixes, ∀ p : ℕ, p.Prime → p ≤ 10_000 → ¬ p ∣ x * 10 ^ 12 + m) →
    ∃ x ∈ prefixes, ∃ q : ℕ, 10_000 < q ∧ q ≤ Nat.sqrt (x * 10 ^ 12 + m) ∧
      q ∣ x * 10 ^ 12 + m

/-- Residual factor certificates for thirteen-digit candidates. -/
def H2 : Prop :=
  let prefixes : List ℕ :=
    [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589]
  ∀ m : ℕ, 10 ^ 12 ≤ m → m < 10 ^ 13 →
    (∀ x ∈ prefixes, ∀ p : ℕ, p.Prime → p ≤ 10_000 → ¬ p ∣ x * 10 ^ 13 + m) →
    ∃ x ∈ prefixes, ∃ q : ℕ, 10_000 < q ∧ q ≤ Nat.sqrt (x * 10 ^ 13 + m) ∧
      q ∣ x * 10 ^ 13 + m

theorem main : H1 → H2 → OMA.R_oeis_a088647_R1.H3 := by
  intro h12 h13 m hlo hhi
  let prefixes : List ℕ :=
    [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589]
  change ∃ x ∈ prefixes, ¬ (concatenate x m).Prime
  by_contra! hall
  have hsmall (d : ℕ) (hlen : (Nat.digits 10 m).length = d) :
      ∀ x ∈ prefixes, ∀ p : ℕ, p.Prime → p ≤ 10_000 → ¬ p ∣ x * 10 ^ d + m := by
    intro x hx p hp hple hdiv
    have hlt : p < x * 10 ^ d + m := by omega
    have hprime : (x * 10 ^ d + m).Prime := by simpa [concatenate, hlen] using hall x hx
    exact composite_of_proper_factor hp.one_lt hlt hdiv hprime
  have impossible (d : ℕ) (hlen : (Nat.digits 10 m).length = d)
      (cert : ∃ x ∈ prefixes, ∃ q : ℕ, 10_000 < q ∧ q ≤ Nat.sqrt (x * 10 ^ d + m) ∧
        q ∣ x * 10 ^ d + m) : False := by
    obtain ⟨x, hx, q, hq, hsq, hdiv⟩ := cert
    have hlt : q < x * 10 ^ d + m := hsq.trans_lt (Nat.sqrt_lt_self (by omega))
    have hprime : (x * 10 ^ d + m).Prime := by simpa [concatenate, hlen] using hall x hx
    exact composite_of_proper_factor (by omega) hlt hdiv hprime
  by_cases hm : m < (10 : ℕ) ^ 12
  · have hlen : (Nat.digits 10 m).length = 12 :=
      length_of_digits_between_powers (k := 11) (by norm_num; omega) hm
    exact impossible 12 hlen (h12 m hlo hm (hsmall 12 hlen))
  · have hge : (10 : ℕ) ^ 12 ≤ m := le_of_not_gt hm
    have hlen : (Nat.digits 10 m).length = 13 :=
      length_of_digits_between_powers (k := 12) hge hhi
    exact impossible 13 hlen (h13 m hge hhi (hsmall 13 hlen))

end OMA.R_oeis_a088647_R1_H3_R1
