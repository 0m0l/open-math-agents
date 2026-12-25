import OMAReductions.R_oeis_a249061_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Positive simultaneous witnesses modulo prime squares.
-- Continues the finite sieve observation by @hafidh561 in #162112.

theorem OMA.solution : OMA.R_oeis_a249061_R2_H2_R1.H1 := by
  intro B r
  let S := (Finset.range (B+1)).filter Nat.Prime
  have hp {p : ℕ} (h : p ∈ S) : p.Prime := (Finset.mem_filter.mp h).2
  have nz : ∀ p ∈ S, p^2 ≠ 0 := fun p h => pow_ne_zero _ (hp h).ne_zero
  have pair : Set.Pairwise (S : Set ℕ) (fun p q => Nat.Coprime (p^2) (q^2)) := by
    intro p h q h' hne
    exact ((Nat.coprime_primes (hp h) (hp h')).mpr hne).pow _ _
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset r (fun p => p^2) S nz pair
  -- Add a full period so even the zero residue system gives a positive witness.
  let M := ∏ p ∈ S, p^2
  have hM : 0 < M := Finset.prod_pos (fun p h => pow_pos (hp h).pos _)
  refine ⟨z + M,by omega,?_⟩
  intro p hprime hle
  have h : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime⟩
  have hd : p^2 ∣ M := Finset.dvd_prod_of_mem (fun q => q^2) h
  exact ((Nat.add_modEq_left_iff.mpr hd : z + M ≡ z [MOD p^2])).trans (hz p h)
