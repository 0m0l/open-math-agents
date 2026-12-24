import OMAReductions.R_oeis_a382681_R1

-- Credit: @qwe75983

/-!
# A382681 for exponents up to 25

Check the 29 listed starting values at all 26 exponents in the kernel.
-/

open OMA.S_oeis_a382681

theorem OMA.solution : OMA.R_oeis_a382681_R1.H1 := by
  have check : ∀ k ∈ listed, ∀ i : Fin 26, 0 ∈ Nat.digits 10 (k * 2 ^ i.val) := by
    decide +kernel
  intro k hk x hx
  exact check k hk ⟨x, Nat.lt_succ_of_le hx⟩
