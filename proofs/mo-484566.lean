import OMAStatements.S_mo_484566

theorem OMA.solution : type_of% @OMA.S_mo_484566.main := by
  intro p I _ A B _ D H _ _ compose pre idX hpre torsion
  have bound : (∃ (a : ∀ i, A i) (b : ∀ i, B i), ∑ i, compose i (b i) (a i) = idX) →
      ∃ n : ℕ, ∀ h : H, (p ^ n) • h = 0 := by
    rintro ⟨a, b, hab⟩
    choose m hm using fun i => torsion i (a i)
    let N := Finset.univ.sup m
    have hid : (p ^ N) • idX = 0 := by
      rw [← hab, Finset.smul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hle : m i ≤ N := Finset.le_sup hi
      rw [← map_nsmul, ← Nat.sub_add_cancel hle, pow_add, mul_smul, hm, smul_zero, map_zero]
    exact ⟨N, fun h => by simpa only [map_nsmul, hpre, map_zero] using congrArg (pre h) hid⟩
  refine ⟨bound, ?_⟩
  rintro ⟨h, hh⟩ a b hab
  obtain ⟨n, hn⟩ := bound ⟨a, b, hab⟩
  exact hh n (hn h)
