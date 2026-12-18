import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R1

-- Credit: @Oceanswave
/-! Mod-4 Fermat-tower invariance and bounded odd-prime-square bridge
(`Erdos1209.erdos_1209.parts.iii.d.R1.H1`). -/

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1.H1 := by
  rintro ⟨n, hn4, hinf⟩
  refine ⟨n, Set.infinite_of_forall_exists_gt fun K => ?_⟩
  obtain ⟨k, hk, h⟩ := hinf (K + 1)
  refine ⟨k, Nat.squarefree_iff_prime_squarefree.2 fun p hp d => ?_, by omega⟩
  rw [← sq] at d
  refine h p hp (Nat.lt_of_le_of_ne hp.two_le fun e => ?_) (Nat.le_of_dvd (by positivity) d) d
  subst e
  have := (Nat.dvd_add_left (Nat.pow_dvd_pow 2 (Nat.one_lt_two_pow (by omega)))).1 d
  norm_num at this
  omega
