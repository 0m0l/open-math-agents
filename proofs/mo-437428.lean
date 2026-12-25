import OMAStatements.S_mo_437428

open OMA.S_mo_437428

private theorem char_norm (G : Type) [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ‖(χ g : ℂ)‖ = 1 := by
  have hpow : ‖(χ g : ℂ)‖ ^ orderOf g = 1 := by
    rw [← norm_pow]
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) (map_pow χ g (orderOf g))
    change (χ (g ^ orderOf g) : ℂ) = (χ g : ℂ) ^ orderOf g at h
    rw [← h, pow_orderOf_eq_one, map_one]
    simp
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (orderOf_pos g).ne').mp
    (hpow.trans (one_pow _).symm)

private theorem char_mul_conj (z : ℂ) (hz : ‖z‖ = 1) :
    z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, hz]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_437428.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ χ
    refine ⟨Abelianization.lift χ, Abelianization.lift.symm_apply_apply χ, ?_⟩
    intro ψ hψ
    apply Abelianization.hom_ext
    exact hψ.trans (Abelianization.lift.symm_apply_apply χ).symm
  · intro G _ _ χ g
    have hn := char_norm G χ g
    have hm := char_mul_conj _ hn
    refine ⟨hn, ?_⟩
    have h : (χ g : ℂ) * (χ g⁻¹ : ℂ) = 1 := by
      change (↑(χ g * χ g⁻¹) : ℂ) = 1
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    exact mul_left_cancel₀ (Units.ne_zero (χ g)) (h.trans hm.symm)
  · intro G _ _ χ
    constructor
    · simp only [char_mul_conj _ (char_norm G χ _)]
      simp
    · intro hχ
      classical
      have hex : ∃ g : G, (χ g : ℂ) ≠ 1 := by
        by_contra! h
        apply hχ
        ext g
        exact h g
      obtain ⟨g, hg⟩ := hex
      have hs : (χ g : ℂ) * (∑ x : G, (χ x : ℂ)) = ∑ x : G, (χ x : ℂ) := by
        rw [Finset.mul_sum]
        simp only [← Units.val_mul, ← map_mul]
        exact Equiv.sum_comp (Equiv.mulLeft g) (fun x : G => (χ x : ℂ))
      have hz : ((χ g : ℂ) - 1) * (∑ x : G, (χ x : ℂ)) = 0 := by
        rw [sub_mul, one_mul, hs, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hg)
  · intro p hp s hs ζ hζ h
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hr : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp' (neg_neg_of_pos hs)
    have hn := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, hζ, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
    exact (ne_of_lt hr) hn.symm
