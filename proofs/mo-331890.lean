import OMAStatements.S_mo_331890

open OMA.S_mo_331890
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_331890.main := by
  classical
  intro ι E Q instι instE instSpace instQ A p K hK q hq horbit hlevel
  have hrcont : Continuous (@radii ι) := by
    unfold radii
    fun_prop
  constructor
  · intro hc u hu hAu
    letI := hc
    obtain ⟨x⟩ := hlevel
    ext i
    let s : Q → Level A p := fun y => Classical.choose (hq.surjective y)
    have hs (y) : q (s y) = y := Classical.choose_spec (hq.surjective y)
    let F : Q → ℝ := fun y => radii (s y).1 i
    have hF (z : Level A p) : F (q z) = radii z.1 i := by
      obtain ⟨k, hk⟩ := (horbit z (s (q z))).mp (hs (q z)).symm
      change ‖(s (q z)).1 i‖ ^ 2 = ‖z.1 i‖ ^ 2
      rw [hk i, norm_mul, hK k i, one_mul]
    have hFc : Continuous F := by
      apply hq.continuous_iff.mpr
      have he : F ∘ q = fun z : Level A p => radii z.1 i := funext hF
      rw [he]
      exact (continuous_apply i).comp (hrcont.comp continuous_subtype_val)
    obtain ⟨B, hB⟩ := (isCompact_univ.image hFc).bddAbove
    have hbound (z : Level A p) : radii z.1 i ≤ B := by
      rw [← hF]
      exact hB ⟨q z, mem_univ _, rfl⟩
    change u i = 0
    by_contra hn
    have hpos : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm hn)
    let t := (max B 0 + 1) / u i
    have ht : 0 ≤ t := by dsimp [t]; positivity
    let v := radii x.1 + t • u
    have hv (j) : 0 ≤ v j := by
      change 0 ≤ ‖x.1 j‖ ^ 2 + t * u j
      exact add_nonneg (sq_nonneg _) (mul_nonneg ht (hu j))
    let z : ι → ℂ := fun j => (Real.sqrt (v j) : ℂ)
    have hz : radii z = v := by
      funext j
      change ‖(Real.sqrt (v j) : ℂ)‖ ^ 2 = v j
      rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hv j)]
    have hzp : A (radii z) = p := by
      rw [hz]
      change A (radii x.1 + t • u) = p
      rw [map_add, map_smul, hAu, smul_zero, add_zero, x.property]
    have hb := hbound ⟨z, hzp⟩
    change radii z i ≤ B at hb
    rw [hz] at hb
    change ‖x.1 i‖ ^ 2 + t * u i ≤ B at hb
    have htui : t * u i = max B 0 + 1 := div_mul_cancel₀ _ (ne_of_gt hpos)
    rw [htui] at hb
    linarith [le_max_left B 0, sq_nonneg ‖x.1 i‖]
  · intro hker
    let S := sphere (0 : ι → ℝ) 1 ∩ {v | ∀ i, 0 ≤ v i}
    have hclosed : IsClosed {v : ι → ℝ | ∀ i, 0 ≤ v i} := by
      have he : {v : ι → ℝ | ∀ i, 0 ≤ v i} =
          ⋂ i, {v : ι → ℝ | 0 ≤ v i} := by ext v; simp
      rw [he]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hS : IsCompact S := (isCompact_sphere _ _).inter_right hclosed
    have hf : Continuous (fun v => ‖A v‖) := A.continuous.norm
    obtain ⟨ε, hε, hlower⟩ := hS.exists_forall_le' hf.continuousOn (a := 0) (by
      intro v hv
      apply norm_pos_iff.mpr
      intro hav
      have hv0 := hker v hv.2 hav
      have hvn := mem_sphere_zero_iff_norm.mp hv.1
      simp [hv0] at hvn)
    have hrad (z : ι → ℂ) (hz : A (radii z) = p) : ‖radii z‖ ≤ ‖p‖ / ε := by
      by_cases he : radii z = 0
      · rw [he, norm_zero]
        positivity
      let r := ‖radii z‖
      have hr : 0 < r := norm_pos_iff.mpr he
      let w := r⁻¹ • radii z
      have hw : w ∈ S := by
        constructor
        · apply mem_sphere_zero_iff_norm.mpr
          change ‖r⁻¹ • radii z‖ = 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
          exact inv_mul_cancel₀ (ne_of_gt hr)
        · intro i
          change 0 ≤ r⁻¹ * ‖z i‖ ^ 2
          positivity
      have hl := hlower w hw
      change ε ≤ ‖A (r⁻¹ • radii z)‖ at hl
      rw [map_smul, hz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hl
      have hh : ε * r ≤ ‖p‖ := by
        rw [← div_eq_inv_mul] at hl
        exact (le_div_iff₀ hr).mp hl
      exact (le_div_iff₀ hε).mpr (by simpa [mul_comm] using hh)
    let T := {z | A (radii z) = p}
    have hTclosed : IsClosed T := isClosed_eq (A.continuous.comp hrcont) continuous_const
    let C := ‖p‖ / ε
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hTcompact : IsCompact T := by
      apply (isCompact_closedBall 0 (C + 1)).of_isClosed_subset hTclosed
      intro z hz
      apply mem_closedBall_zero_iff.mpr
      apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ C + 1)).mpr
      intro i
      have hi := norm_le_pi_norm (radii z) i
      have hi' : ‖z i‖ ^ 2 ≤ C := by
        change ‖‖z i‖ ^ 2‖ ≤ ‖radii z‖ at hi
        rw [Real.norm_of_nonneg (sq_nonneg _)] at hi
        exact hi.trans (hrad z hz)
      nlinarith [norm_nonneg (z i), sq_nonneg (‖z i‖ - 1)]
    haveI : CompactSpace (Level A p) := isCompact_iff_compactSpace.mp hTcompact
    exact ⟨by simpa [hq.surjective.range_eq] using (isCompact_univ.image hq.continuous)⟩
