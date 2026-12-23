import OMAReductions.R_oeis_a320574_R1

-- Credit: @mathceo
/- Constructive finite improvement and a uniform upper bound for the score of
   involutions. A standalone large-board certificate proves the second step. -/
namespace OMA.R_oeis_a320574_R1_H1_R2
open OMA.S_oeis_a320574 Finset

def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 960000000000 →
  ∀ σ : Equiv.Perm (Fin n), σ⁻¹ = σ →
    ∃ τ : Equiv.Perm (Fin n), numD n σ < numD n τ

def H2 : Prop := ∀ n : ℕ, 960000000000 < n →
  ∀ σ : Equiv.Perm (Fin n), σ⁻¹ = σ → numD n σ < maxD n

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1.H1 := by
  intro small large n hn σ optσ sym
  have top : numD n σ = maxD n := (mem_filter.mp optσ).2
  rcases le_or_gt n 960000000000 with le | gt
  · obtain ⟨τ,improvement⟩ := small n hn le σ sym
    have upper : numD n τ ≤ maxD n := le_sup (f := numD n) (mem_univ τ)
    omega
  · exact (large n gt σ sym).ne top

end OMA.R_oeis_a320574_R1_H1_R2
