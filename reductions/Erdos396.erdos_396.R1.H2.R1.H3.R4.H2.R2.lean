import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R2 of step Erdos396.erdos_396.R1.H2.R1.H3.R4.H2
-- Credit: @bennybuoy

open Finset

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2

def H1 : Prop :=
  ∀ L n p : ℕ, L ≤ n → p.Prime → L < p →
    (∀ i < L, p ∣ n - i → (n - i).factorization p ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p

def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ s n : ℕ, Nat.log 2 (k + 3) ≤ s ∧ s - 1 ≤ (k + 2).factorial.factorization 2 ∧
      k + 2 < 2 ^ ((k + 2).factorial.factorization 2 - (s - 1)) ∧
      2 ^ s - 1 ∣ (k + 2).factorial ∧ k + 2 ≤ n ∧
      ((k + 2).factorial / 2 ^ (s - 1) * ∏ p ∈ (Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → k + 2 < p →
        ∀ i < k + 2, p ∣ n - i →
          (n - i).factorization p ≤
            ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4.H2 := by
  intro hcarry hsearch k hk hprev
  obtain ⟨s, n, hs, hv, hd, hm, hn, ha, hc⟩ := hsearch k hk hprev
  exact ⟨s, n, hs, hv, hd, hm, hn, ha, fun p hp hL =>
    hcarry _ n p hn hp hL (hc p hp hL)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2
