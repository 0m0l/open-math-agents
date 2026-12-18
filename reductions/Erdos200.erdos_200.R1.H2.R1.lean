import OMAReductions.R_Erdos200_erdos_200_R1
import Mathlib.NumberTheory.Primorial

-- Reduction Erdos200.erdos_200.R1.H2.R1 of step Erdos200.erdos_200.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos200_erdos_200_R1_H2_R1

/-- The small primes constrain the first term and common difference of a prime progression. -/
def H1 : Prop :=
  ∀ a d k : ℕ, 0 < k → 0 < d →
    (∀ i < k, (a + i * d).Prime) →
    k ≤ a ∧ primorial (k - 1) ∣ d ∧ a.Coprime (primorial (k - 1))

/-- A sufficiently long progression in the surviving residue classes whose last term is
below the exponential cutoff has a term with a prime factor at most its square root. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ L : ℕ, 2 ≤ L ∧
    ∀ a b k : ℕ, L ≤ k → k ≤ a → 0 < b → a.Coprime (primorial (k - 1)) →
      a + (k - 1) * (primorial (k - 1) * b) < 2 ^ (K * k) →
      ∃ i < k, ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
        p ∣ a + i * (primorial (k - 1) * b) ∧
        p * p ≤ a + i * (primorial (k - 1) * b)

theorem main : H1 → H2 → OMA.R_Erdos200_erdos_200_R1.H2 := by
  intro hmod hsieve K hK
  obtain ⟨L, hL, hcover⟩ := hsieve K hK
  refine ⟨2 ^ (K * L), ?_⟩
  intro n hn a d k hd hterms
  rcases le_or_gt k L with hk | hk
  · exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.mul_le_mul_left K hk)).trans hn
  · by_contra! hbound
    have hkpos : 0 < k := by omega
    have hlast : k - 1 < k := by omega
    obtain ⟨ha, ⟨b, rfl⟩, hcoprime⟩ :=
      hmod a d k hkpos hd (fun i hi => (hterms i hi).2)
    have hb : 0 < b := by
      by_contra! hb
      have : b = 0 := by omega
      simp [this] at hd
    obtain ⟨i, hi, p, hp, _, hdiv, hsq⟩ :=
      hcover a b k hk.le ha hb hcoprime ((hterms (k - 1) hlast).1.trans_lt hbound)
    have heq := ((hterms i hi).2.dvd_iff_eq hp.ne_one).mp hdiv
    rw [heq] at hsq
    nlinarith [hp.two_le]

end OMA.R_Erdos200_erdos_200_R1_H2_R1
