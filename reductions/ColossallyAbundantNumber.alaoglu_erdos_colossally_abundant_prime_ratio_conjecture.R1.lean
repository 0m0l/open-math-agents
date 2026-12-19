import FormalConjectures.Wikipedia.ColossallyAbundantNumber

-- Reduction ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1 of the Alaoglu-Erdos Prime-Ratio Conjecture
-- Credit: @green-notes
-- Decomposes the Alaoglu-Erdos prime-ratio conjecture into coincidence of two-sided and one-sided colossally abundant sets (H1), the known unconditional prime-or-semiprime ratio theorem of Alaoglu-Erdos / Lang-Ramachandra (H2), and elimination of squarefree semiprime jumps (H3).

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1

def H1 : Prop :=
  ∀ n : ℕ, ColossallyAbundantNumber.IsColossallyAbundant n →
    ColossallyAbundantNumber.IsAlaogluErdosColossallyAbundant n

def H2 : Prop :=
  ∀ m n : ℕ, ColossallyAbundantNumber.AreConsecutiveAlaogluErdosColossallyAbundant m n →
    (∃ p : ℕ, p.Prime ∧ n = p * m) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q * m

def H3 : Prop :=
  ∀ m p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ¬ ColossallyAbundantNumber.AreConsecutiveAlaogluErdosColossallyAbundant m (p * q * m)

theorem main : H1 → H2 → H3 → type_of% @ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture := by
  intro h1 h2 h3 m n hconsec
  rcases hconsec with ⟨hmn, hm, hn, hmid⟩
  have hconsec_ae : ColossallyAbundantNumber.AreConsecutiveAlaogluErdosColossallyAbundant m n := by
    refine ⟨hmn, h1 m hm, h1 n hn, fun k hmk hkn hk => ?_⟩
    exact hmid k hmk hkn hk.isColossallyAbundant
  rcases h2 m n hconsec_ae with hprime | ⟨p, q, hp, hq, hpq, rfl⟩
  · exact hprime
  · exact False.elim (h3 m p q hp hq hpq hconsec_ae)

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1
