import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H1.R2 of step Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2

-- Every repeated odd prime has an incoming factor by the balance identity.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 → p ≤ B

-- For each fixed base, the valuations of individual incoming factors are bounded.
def H2 : Prop :=
  ∀ p : ℕ, ∃ e : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p ≤ e

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2.H1 := by
  rintro ⟨B, hB⟩ h
  choose e he using h
  refine ⟨(Finset.range (B + 1)).sup (fun p => p ^ e p), ?_⟩
  intro n hn hf p hp ho hr q hq k hd
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hk : k ≤ (1 + q ^ n.factorization q).factorization p :=
    (hprime.pow_dvd_iff_le_factorization (by omega)).mp hd
  exact (Nat.pow_le_pow_right hprime.pos (hk.trans (he p n hn hf hp ho hr q hq))).trans
    (Finset.le_sup (f := fun r => r ^ e r)
      (Finset.mem_range_succ_iff.mpr (hB n hn hf p hp ho hr)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2
