import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H1 := by
  intro h k hk a b hadm hne
  have hadm' : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i) := by
    intro p hp
    obtain ⟨n, hn⟩ := hadm p hp
    refine ⟨n, fun i hi => hn ?_⟩
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hcop : ∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i) := by
    intro i
    by_contra hc
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨n, hn⟩ := hadm' p hp
    exact hn i (dvd_add (dvd_mul_of_dvd_left hpa n) hpb)
  have hij : ∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j := by
    by_contra hc
    push Not at hc
    exact hne hc
  have hinf := h hk a b hcop hadm' hij
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, hp⟩ := hinf N
  exact ⟨n, hp, hn⟩
