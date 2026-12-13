import OMAReductions.R_Erdos364_erdos_364_R1

-- Shorter proof: @prajwalhendre (Prajwal Hendre)

open Nat
theorem OMA.solution : OMA.R_Erdos364_erdos_364_R1.H1 := fun n h ⟨a,b,c⟩ => by
  have p m (hm : Powerful m) : m % 4 ≠ 2 := (not_full_of_prime_mod_prime_sq m 1 prime_two · hm)
  have := p _ a
  have := p _ b
  have := p _ c
  omega
