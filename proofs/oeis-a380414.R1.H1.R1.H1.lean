import OMAReductions.R_oeis_a380414_R1_H1_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the single case n = 1. Here a 1 = inner 1 1 =
-- phi (q 0 + inner 1 0) = phi (q 0), and q 0 = nth IsPrimePow 0 is the least prime power, 2.
-- So a 1 = phi 2 = 1.

theorem OMA.solution : OMA.R_oeis_a380414_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a380414_R1_H1_R1.H1
  intro n _ hn
  subst hn
  have hq : OMA.S_oeis_a380414.q 0 = 2 := by
    unfold OMA.S_oeis_a380414.q
    rw [Nat.nth_zero]
    apply le_antisymm
    · exact Nat.sInf_le Nat.prime_two.isPrimePow
    · exact le_csInf ⟨2, Nat.prime_two.isPrimePow⟩ (fun m hm => IsPrimePow.two_le hm)
  have h1 : OMA.S_oeis_a380414.a 1 = Nat.totient (OMA.S_oeis_a380414.q 0 + 0) := by
    first
      | rfl
      | simp [OMA.S_oeis_a380414.a, OMA.S_oeis_a380414.inner]
  rw [h1, hq]
  simp
