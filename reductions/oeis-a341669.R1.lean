import OMAStatements.S_oeis_a341669

-- Reduction oeis-a341669.R1 of A341669: Primes p such that p^7 - 1 has 8 divisors.
-- H1 isolates local admissibility of the polynomial triple (r, 2*r + 1, Phi_7(2*r + 1)).
-- H2 isolates the Schinzel Hypothesis H implication for that admissible triple.
-- The reduction itself proves the algebraic factorization and 8-divisor sufficiency theorem.

namespace OMA.R_oeis_a341669_R1

lemma card_divisors_mul_three_primes {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a * b * c).divisors.card = 8 := by
  have h1 : Nat.Coprime a b := (Nat.coprime_primes ha hb).2 hab
  have h2 : Nat.Coprime (a * b) c :=
    Nat.Coprime.mul_left ((Nat.coprime_primes ha hc).2 hac) ((Nat.coprime_primes hb hc).2 hbc)
  rw [Nat.Coprime.card_divisors_mul h2, Nat.Coprime.card_divisors_mul h1,
    Nat.Prime.divisors ha, Nat.Prime.divisors hb, Nat.Prime.divisors hc,
    Finset.card_pair ha.one_lt.ne, Finset.card_pair hb.one_lt.ne, Finset.card_pair hc.one_lt.ne]

lemma mem_a341669Set_of_safe_phi7 {r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hp : (2 * r + 1).Prime)
    (hq : ((2 * r + 1) ^ 6 + (2 * r + 1) ^ 5 + (2 * r + 1) ^ 4 +
           (2 * r + 1) ^ 3 + (2 * r + 1) ^ 2 + (2 * r + 1) + 1).Prime) :
    2 * r + 1 ∈ OMA.S_oeis_a341669.a341669Set := by
  refine ⟨hp, ?_⟩
  set q := (2 * r + 1) ^ 6 + (2 * r + 1) ^ 5 + (2 * r + 1) ^ 4 +
    (2 * r + 1) ^ 3 + (2 * r + 1) ^ 2 + (2 * r + 1) + 1 with hqdef
  have key : (2 * r + 1) ^ 7 - 1 = 2 * r * q := by
    have : (2 * r + 1) ^ 7 = 2 * r * q + 1 := by rw [hqdef]; ring
    omega
  rw [key]
  have hqr : r < q := by
    rw [hqdef]
    nlinarith [pow_pos (by omega : 0 < 2 * r + 1) 6,
      pow_pos (by omega : 0 < 2 * r + 1) 5,
      pow_pos (by omega : 0 < 2 * r + 1) 4,
      pow_pos (by omega : 0 < 2 * r + 1) 3,
      pow_pos (by omega : 0 < 2 * r + 1) 2]
  exact card_divisors_mul_three_primes Nat.prime_two hr hq
    (by omega) (by omega) (by omega)

/-- H1: Local admissibility of the polynomial triple (r, 2*r + 1, Phi_7(2*r + 1)):
no prime divides the product for all natural numbers r. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime →
    ∃ r : ℕ, ¬ q ∣ r * (2 * r + 1) *
      ((2 * r + 1) ^ 6 + (2 * r + 1) ^ 5 + (2 * r + 1) ^ 4 +
       (2 * r + 1) ^ 3 + (2 * r + 1) ^ 2 + (2 * r + 1) + 1)

/-- H2: Schinzel Hypothesis H for the admissible triple (r, 2*r + 1, Phi_7(2*r + 1)):
local admissibility implies infinitely many r make all three values simultaneously prime. -/
def H2 : Prop :=
  (∀ q : ℕ, q.Prime →
    ∃ r : ℕ, ¬ q ∣ r * (2 * r + 1) *
      ((2 * r + 1) ^ 6 + (2 * r + 1) ^ 5 + (2 * r + 1) ^ 4 +
       (2 * r + 1) ^ 3 + (2 * r + 1) ^ 2 + (2 * r + 1) + 1)) →
  {r : ℕ | r.Prime ∧ (2 * r + 1).Prime ∧
    ((2 * r + 1) ^ 6 + (2 * r + 1) ^ 5 + (2 * r + 1) ^ 4 +
     (2 * r + 1) ^ 3 + (2 * r + 1) ^ 2 + (2 * r + 1) + 1).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341669.main := by
  intro h1 h2
  have hinf := h2 h1
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨r, ⟨hr, hp, hq⟩, hrgt⟩ := hinf.exists_gt (max N 2)
  refine ⟨2 * r + 1, mem_a341669Set_of_safe_phi7 hr ?_ hp hq, ?_⟩
  · exact lt_of_le_of_lt (le_max_right N 2) hrgt
  · have hN : N < r := lt_of_le_of_lt (le_max_left N 2) hrgt
    omega

end OMA.R_oeis_a341669_R1
