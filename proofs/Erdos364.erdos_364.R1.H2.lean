import OMAReductions.R_Erdos364_erdos_364_R1

-- Shorter proof: @prajwalhendre (Prajwal Hendre)

open Nat
theorem OMA.solution : OMA.R_Erdos364_erdos_364_R1.H2 := fun n _ _ _ ⟨a,b,c⟩ => by
  have f m (p : Powerful m) : m % 9 ≠ 3 ∧ m % 9 ≠ 6 := by
    by_contra h
    have := p 3 (mem_primeFactors.2 ⟨by decide, by omega, by omega⟩)
    omega
  have := f n a
  have := f (n + 1) b
  have := f (n + 2) c
  omega
