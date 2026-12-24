import OMAStatements.S_mo_429384

namespace OMA.R_mo_429384_R1

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    ∀ (ρ : OMA.S_mo_429384.PadicRepresentation p),
      OMA.S_mo_429384.IsContinuous ρ →
      OMA.S_mo_429384.IsAbsolutelyIrreducible ρ →
      (OMA.S_mo_429384.ramifiedPrimes ρ).Infinite →
      ∀ k : ℕ, ∃ σ : OMA.S_mo_429384.PadicRepresentation p,
        OMA.S_mo_429384.IsContinuous σ ∧
        (OMA.S_mo_429384.ramifiedPrimes σ).Finite ∧
        OMA.S_mo_429384.ramifiedPrimes σ ⊆ OMA.S_mo_429384.ramifiedPrimes ρ ∧
        ∀ g : OMA.S_mo_429384.GaloisGroup,
          ‖OMA.S_mo_429384.trace σ g - OMA.S_mo_429384.trace ρ g‖ ≤ 1 / ((p : ℝ) ^ k)

def H2 : Prop :=
  ∀ [Fact (Nat.Prime 2)] (ρ : OMA.S_mo_429384.PadicRepresentation 2),
    OMA.S_mo_429384.IsContinuous ρ →
    OMA.S_mo_429384.IsAbsolutelyIrreducible ρ →
    (OMA.S_mo_429384.ramifiedPrimes ρ).Infinite →
    ∀ k : ℕ, ∃ σ : OMA.S_mo_429384.PadicRepresentation 2,
      OMA.S_mo_429384.IsContinuous σ ∧
      (OMA.S_mo_429384.ramifiedPrimes σ).Finite ∧
      OMA.S_mo_429384.ramifiedPrimes σ ⊆ OMA.S_mo_429384.ramifiedPrimes ρ ∧
      ∀ g : OMA.S_mo_429384.GaloisGroup,
        ‖OMA.S_mo_429384.trace σ g - OMA.S_mo_429384.trace ρ g‖ ≤ 1 / ((2 : ℝ) ^ k)

section Helpers

private theorem inv_prime_pow_lt {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → 1 / ((p : ℝ) ^ i) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun i hi => ?_⟩
  have hlt_nat : i < p ^ i :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp i)
  have hN_lt_pow : (N : ℝ) < (p : ℝ) ^ i := by
    have hNi : N < p ^ i := lt_of_le_of_lt hi hlt_nat
    exact_mod_cast hNi
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ i := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact pow_pos hp_pos i
  rw [div_lt_iff₀ hpow_pos]
  have h1 : 1 / ε < (p : ℝ) ^ i := lt_trans hN hN_lt_pow
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith

private theorem sequence_of_single_step {p : ℕ} [Fact p.Prime]
    (ρ : OMA.S_mo_429384.PadicRepresentation p)
    (hstep : ∀ k : ℕ, ∃ σ : OMA.S_mo_429384.PadicRepresentation p,
      OMA.S_mo_429384.IsContinuous σ ∧
      (OMA.S_mo_429384.ramifiedPrimes σ).Finite ∧
      OMA.S_mo_429384.ramifiedPrimes σ ⊆ OMA.S_mo_429384.ramifiedPrimes ρ ∧
      ∀ g : OMA.S_mo_429384.GaloisGroup,
        ‖OMA.S_mo_429384.trace σ g - OMA.S_mo_429384.trace ρ g‖ ≤ 1 / ((p : ℝ) ^ k)) :
    ∃ ρs : ℕ → OMA.S_mo_429384.PadicRepresentation p,
      (∀ i, OMA.S_mo_429384.IsContinuous (ρs i) ∧
        (OMA.S_mo_429384.ramifiedPrimes (ρs i)).Finite ∧
        OMA.S_mo_429384.ramifiedPrimes (ρs i) ⊆ OMA.S_mo_429384.ramifiedPrimes ρ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ g : OMA.S_mo_429384.GaloisGroup,
        ‖OMA.S_mo_429384.trace (ρs i) g - OMA.S_mo_429384.trace ρ g‖ < ε := by
  let ρs : ℕ → OMA.S_mo_429384.PadicRepresentation p := fun i => Classical.choose (hstep i)
  have hspec : ∀ i,
      OMA.S_mo_429384.IsContinuous (ρs i) ∧
      (OMA.S_mo_429384.ramifiedPrimes (ρs i)).Finite ∧
      OMA.S_mo_429384.ramifiedPrimes (ρs i) ⊆ OMA.S_mo_429384.ramifiedPrimes ρ ∧
      ∀ g : OMA.S_mo_429384.GaloisGroup,
        ‖OMA.S_mo_429384.trace (ρs i) g - OMA.S_mo_429384.trace ρ g‖ ≤ 1 / ((p : ℝ) ^ i) :=
    fun i => Classical.choose_spec (hstep i)
  refine ⟨ρs, fun i => ⟨(hspec i).1, (hspec i).2.1, (hspec i).2.2.1⟩, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := inv_prime_pow_lt (Fact.out : p.Prime).two_le hε
  exact ⟨N, fun i hi g => lt_of_le_of_lt ((hspec i).2.2.2 g) (hN i hi)⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_429384.main := by
  intro h1 h2 p _ ρ hcont hirr hinf
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  apply sequence_of_single_step ρ
  by_cases heq : p = 2
  · subst heq
    exact h2 ρ hcont hirr hinf
  · exact h1 p (by omega) ρ hcont hirr hinf

end OMA.R_mo_429384_R1
