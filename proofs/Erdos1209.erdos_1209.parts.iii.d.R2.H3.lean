import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H3 := by
  unfold OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H3
  rintro ⟨n, K, hK, h⟩
  refine ⟨n, hK.mono ?_⟩
  intro k hk
  show Squarefree (n + 2 ^ (2 ^ k))
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  exact h k hk p hp (by rw [sq]; exact hd)
