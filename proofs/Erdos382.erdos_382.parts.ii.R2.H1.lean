import OMAReductions.R_Erdos382_erdos_382_parts_ii_R2

theorem OMA.solution :
    OMA.R_Erdos382_erdos_382_parts_ii_R2.H1 := by
  intro hcore k
  obtain ⟨u, v, p, hu, huv, hv, hvu, hp, hsmooth, hrep⟩ := hcore k
  refine ⟨u, v, ⟨hu, huv, hv, ?_⟩, hvu⟩
  set P : ℕ := ∏ m ∈ Finset.Icc u v, m
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hp2_dvd : p ^ 2 ∣ P := by
    rcases hrep with ⟨m, hm, hm_dvd⟩ | ⟨m₁, hm₁, m₂, hm₂, hne, h1, h2⟩
    · exact dvd_trans hm_dvd (Finset.dvd_prod_of_mem _ hm)
    · dsimp only [P]
      rw [← Finset.mul_prod_erase (Finset.Icc u v) (fun m => m) hm₁, pow_two]
      have hm₂' : m₂ ∈ (Finset.Icc u v).erase m₁ := Finset.mem_erase.mpr ⟨hne.symm, hm₂⟩
      exact mul_dvd_mul h1 (dvd_trans h2 (Finset.dvd_prod_of_mem _ hm₂'))
  have hp_dvd : p ∣ P := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hp2_dvd
  have hP1 : 1 < P := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hp_dvd)
  have hmax_eq : Nat.maxPrimeFac P = p := by
    apply le_antisymm
    · have hq_prime : (Nat.maxPrimeFac P).Prime := Nat.prime_maxPrimeFac_of_one_lt P hP1
      have hq_dvd : Nat.maxPrimeFac P ∣ P := Nat.maxPrimeFac_dvd
      obtain ⟨m, hm, hqm⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_dvd
      exact hsmooth m hm (Nat.maxPrimeFac P) hq_prime hqm
    · exact Nat.le_maxPrimeFac hP0 hp hp_dvd
  rwa [hmax_eq]
