import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2
import Mathlib

/-! A number divisible by no prime square is squarefree, so the infinite index set `K` lies
inside the squarefree index set. -/

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H3 := by
  rintro ⟨n, K, hK, hk⟩
  refine ⟨n, hK.mono fun k hkK => ?_⟩
  show Squarefree (n + 2 ^ (2 ^ k))
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  exact hk k hkK p hp (by rwa [sq])
