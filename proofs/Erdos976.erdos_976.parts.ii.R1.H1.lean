import OMAReductions.R_Erdos976_erdos_976_parts_ii_R1
open Filter Polynomial in
theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_ii_R1.H1 := by
  intro h2 f hf hd
  obtain ⟨C, N₀, -, h⟩ := h2 f hf hd
  refine Asymptotics.isBigO_iff.2 ⟨C, eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩⟩
  obtain ⟨m, h1, h2, p, hp, hpd, hb⟩ := h n hn
  have : p ≤ Erdos976.F f n := Nat.le_maxPrimeFac (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ => hf.not_isRoot_of_natDegree_ne_one (by omega))) hp (Int.natCast_dvd.1 (hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨h1, h2⟩))))
  simp only [norm_pow, Real.norm_natCast]
  exact_mod_cast hb.trans (Nat.mul_le_mul_left C this)
