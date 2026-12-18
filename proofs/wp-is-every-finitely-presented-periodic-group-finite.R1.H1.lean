import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro h2 n s hs htor
  have hs_eq : (hs.toFinset : Set (FreeGroup (Fin n))) = s := hs.coe_toFinset
  by_cases hn0 : n = 0
  · subst hn0
    have hsubF : Subsingleton (FreeGroup (Fin 0)) := by
      refine ⟨fun a b => ?_⟩
      have h1 : ∀ w : FreeGroup (Fin 0), w = 1 := by
        intro w
        induction w using FreeGroup.induction_on with
        | C1 => rfl
        | of x => exact Fin.elim0 x
        | inv_of x => exact Fin.elim0 x
        | mul x y hx hy => rw [hx, hy, mul_one]
      rw [h1 a, h1 b]
    have hsubP : Subsingleton (PresentedGroup s) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
      rw [hsubF.elim a' b']
    exact Finite.of_subsingleton
  · by_cases hn1 : n = 1
    · subst hn1
      let g : PresentedGroup s := PresentedGroup.of (0 : Fin 1)
      obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
      have hsurj : Function.Surjective (fun k : Fin m => g ^ k.val) := by
        intro y
        have hmk_surj : Function.Surjective (PresentedGroup.mk (rels := s)) :=
          QuotientGroup.mk_surjective
        obtain ⟨w, rfl⟩ := hmk_surj y
        have hw : ∃ z : ℤ, (PresentedGroup.mk (rels := s) w) = g ^ z := by
          induction w using FreeGroup.induction_on with
          | C1 => exact ⟨0, by simp⟩
          | of x =>
            have hx : x = 0 := Subsingleton.elim x 0
            subst hx
            exact ⟨1, by simp [g, PresentedGroup.of]⟩
          | inv_of x =>
            have hx : x = 0 := Subsingleton.elim x 0
            subst hx
            exact ⟨-1, by simp [g, PresentedGroup.of]⟩
          | mul a b iha ihb =>
            obtain ⟨za, hza⟩ := iha
            obtain ⟨zb, hzb⟩ := ihb
            refine ⟨za + zb, ?_⟩
            rw [map_mul, hza, hzb, zpow_add]
        obtain ⟨z, hz⟩ := hw
        have hmod_nonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
        have hmod_lt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z (by omega)
        let r : ℕ := (z % (m : ℤ)).toNat
        have hr_lt : r < m := by omega
        have hr_eq : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
        refine ⟨⟨r, hr_lt⟩, ?_⟩
        rw [hz]
        have hdiv : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
          rw [hr_eq]; exact (Int.mul_ediv_add_emod z m).symm
        conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hm_pow, one_zpow, one_mul,
          zpow_natCast]
      exact Finite.of_surjective _ hsurj
    · have hn2 : 2 ≤ n := by omega
      by_cases hne : hs.toFinset.Nonempty
      · have hfin := h2 n hs.toFinset hn2 hne (by rwa [hs_eq])
        rwa [hs_eq] at hfin
      · have hempty : s = ∅ := by
          rw [← hs_eq, Finset.not_nonempty_iff_eq_empty.mp hne]
          simp
        subst hempty
        let f : Fin n → Multiplicative ℤ := fun _ => Multiplicative.ofAdd (1 : ℤ)
        let φ : PresentedGroup (∅ : Set (FreeGroup (Fin n))) →* Multiplicative ℤ :=
          PresentedGroup.toGroup (f := f) (by intro r hr; exact hr.elim)
        let x : PresentedGroup (∅ : Set (FreeGroup (Fin n))) := PresentedGroup.of ⟨0, by omega⟩
        obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor x)
        have hφ : φ (x ^ m) = 1 := by rw [hm_pow, map_one]
        rw [map_pow] at hφ
        have hφx : φ x = Multiplicative.ofAdd (1 : ℤ) := by
          simp [φ, x, f]
        rw [hφx, ← ofAdd_nsmul, nsmul_eq_mul, mul_one] at hφ
        have hm0 : (m : ℤ) = 0 := Multiplicative.ofAdd.injective hφ
        omega
