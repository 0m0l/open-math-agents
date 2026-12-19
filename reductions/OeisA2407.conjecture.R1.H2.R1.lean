import OMAReductions.R_OeisA2407_conjecture_R1

/-!
N. J. A. Sloane recorded the infinitude question. Refine the open tail
of the range split in upstream PR 82521. For F(k)=3k(k+1)+1, the
quotient by the least prime factor is prime exactly at semiprime values.
The quadratic almost-prime sieve of Iwaniec and Lemke Oliver motivates
the first obligation. The parity estimate in the second is additional.
-/

namespace OMA.R_OeisA2407_conjecture_R1_H2_R1

/-- Arbitrarily late dyadic blocks contain a prime or semiprime value. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ B > M, ((Finset.Ico B (2*B)).filter fun k =>
      (3*k*(k+1)+1).Prime ∨ ((3*k*(k+1)+1) / (3*k*(k+1)+1).minFac).Prime).Nonempty

/-- Eventually semiprimes occupy a uniformly bounded fraction below one of
the prime-or-semiprime indices. Empty blocks are allowed in this bound. -/
def H2 : Prop :=
  ∃ C T : ℕ, ∀ B ≥ T,
    let candidates := (Finset.Ico B (2*B)).filter fun k =>
      (3*k*(k+1)+1).Prime ∨ ((3*k*(k+1)+1) / (3*k*(k+1)+1).minFac).Prime
    (C+1) * (candidates.filter fun k => ((3*k*(k+1)+1) / (3*k*(k+1)+1).minFac).Prime).card ≤ C * candidates.card

theorem main : H1 → H2 → OMA.R_OeisA2407_conjecture_R1.H2 := by
  intro supply parity M hM
  obtain ⟨C, T, bound⟩ := parity
  obtain ⟨B, late, occurs⟩ := supply (M+T)
  let candidates := (Finset.Ico B (2*B)).filter fun k =>
      (3*k*(k+1)+1).Prime ∨ ((3*k*(k+1)+1) / (3*k*(k+1)+1).minFac).Prime
  have pos : 0 < candidates.card := Finset.card_pos.mpr occurs
  have ratio : (C+1) * (candidates.filter fun k => ((3*k*(k+1)+1) / (3*k*(k+1)+1).minFac).Prime).card ≤ C * candidates.card :=
    bound B (by omega)
  by_contra none
  have allSemi : (candidates.filter fun k => ((3*k*(k+1)+1) / (3*k*(k+1)+1).minFac).Prime) = candidates := by
    apply Finset.filter_true_of_mem
    intro k hk
    obtain ⟨inBlock, prime | semi⟩ := Finset.mem_filter.mp (show k ∈ ((Finset.Ico B (2*B)).filter fun k =>
      (3*k*(k+1)+1).Prime ∨ ((3*k*(k+1)+1) / (3*k*(k+1)+1).minFac).Prime) from hk)
    · exfalso
      have lower := (Finset.mem_Ico.mp inBlock).1
      apply none
      refine ⟨(3*k*(k+1)+1), ?_, prime, k, by omega, ?_⟩
      · nlinarith
      · ring
    · exact semi
  rw [allSemi, Nat.add_mul, Nat.one_mul] at ratio
  omega

end OMA.R_OeisA2407_conjecture_R1_H2_R1
