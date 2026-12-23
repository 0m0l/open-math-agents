import OMAStatements.S_mo_264018

open OMA.S_mo_264018

theorem W15fk_nonneg_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (x : M.toStarSubalgebra) :
    0 ≤ x ↔ ∃ s : M.toStarSubalgebra, x = star s * s := by
  constructor
  · intro hx
    have hx' : (0 : H →L[ℂ] H) ≤ (x : H →L[ℂ] H) := hx
    have hsa : IsSelfAdjoint x := by
      have h0 : IsSelfAdjoint (x : H →L[ℂ] H) := IsSelfAdjoint.of_nonneg hx'
      exact Subtype.ext h0
    have hspec : QuasispectrumRestricts x ContinuousMap.realToNNReal := by
      rw [quasispectrumRestricts_iff_spectrumRestricts, SpectrumRestricts.nnreal_iff]
      intro r hr
      have hr' : r ∈ spectrum ℝ (x : H →L[ℂ] H) := by
        rw [← spectrum.preimage_algebraMap ℂ] at hr ⊢
        simp only [Set.mem_preimage] at hr ⊢
        rwa [StarSubalgebra.spectrum_eq] at hr
      exact spectrum_nonneg_of_nonneg hx' hr'
    obtain ⟨s, hs₁, _, hs₂⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hsa hspec
    exact ⟨s, by rw [hs₁.star_eq]; exact hs₂.symm⟩
  · rintro ⟨s, rfl⟩
    show (0 : H →L[ℂ] H) ≤ star (s : H →L[ℂ] H) * (s : H →L[ℂ] H)
    exact star_mul_self_nonneg _

theorem W15fk_sor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : StarOrderedRing M.toStarSubalgebra :=
  StarOrderedRing.of_nonneg_iff' (fun {x y} h z => by
      show (z : H →L[ℂ] H) + (x : H →L[ℂ] H) ≤ (z : H →L[ℂ] H) + (y : H →L[ℂ] H)
      have h' : (x : H →L[ℂ] H) ≤ (y : H →L[ℂ] H) := h
      gcongr)
    (W15fk_nonneg_iff M)

theorem W15fk_key {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₗ[ℂ] ℂ) (h1 : τ 1 = 1) (hpos : ∀ x : A, 0 ≤ x → 0 ≤ (τ x).re)
    (X Y : A) (hX : IsStrictlyPositive X) (hY : IsStrictlyPositive Y) :
    Real.exp (τ (CFC.log X)).re + Real.exp (τ (CFC.log Y)).re ≤
      Real.exp (τ (CFC.log (X + Y))).re := by
  set a := Real.exp (τ (CFC.log X)).re with ha_def
  set b := Real.exp (τ (CFC.log Y)).re with hb_def
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hlogA : Real.log a = (τ (CFC.log X)).re := Real.log_exp _
  have hlogB : Real.log b = (τ (CFC.log Y)).re := Real.log_exp _
  have hsmul : ∀ (r : ℝ) (x : A), (τ (r • x)).re = r * (τ x).re := by
    intro r x
    rw [τ.map_smul_of_tower r x, Complex.smul_re, smul_eq_mul]
  have halg : ∀ c : ℝ, (τ (algebraMap ℝ A c)).re = c := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one, hsmul, h1]
    simp
  have hmono : ∀ x y : A, x ≤ y → (τ x).re ≤ (τ y).re := by
    intro x y hxy
    have := hpos (y - x) (sub_nonneg.mpr hxy)
    rw [map_sub, Complex.sub_re] at this
    linarith
  have hX' : IsStrictlyPositive (a⁻¹ • X) := hX.smul (inv_pos.mpr ha)
  have hY' : IsStrictlyPositive (b⁻¹ • Y) := hY.smul (inv_pos.mpr hb)
  have hXY : IsStrictlyPositive (X + Y) := hX.add_nonneg hY.nonneg
  have hab : 0 < a + b := by linarith
  have hconc := CFC.concaveOn_log.2 hX' hY' (div_pos ha hab).le (div_pos hb hab).le
    (by field_simp)
  have e : (a / (a + b)) • (a⁻¹ • X) + (b / (a + b)) • (b⁻¹ • Y) = (a + b)⁻¹ • (X + Y) := by
    rw [smul_smul, smul_smul, smul_add]
    congr 2
    · field_simp
    · field_simp
  rw [e] at hconc
  have hm := hmono _ _ hconc
  rw [map_add, Complex.add_re, hsmul, hsmul, CFC.log_smul' _ (inv_pos.mpr ha) hX,
    CFC.log_smul' _ (inv_pos.mpr hb) hY, CFC.log_smul' _ (inv_pos.mpr hab) hXY] at hm
  simp only [map_add, Complex.add_re, halg, Real.log_inv] at hm
  rw [← hlogA, ← hlogB] at hm
  have hle : Real.log (a + b) ≤ (τ (CFC.log (X + Y))).re := by linarith
  calc a + b = Real.exp (Real.log (a + b)) := (Real.exp_log hab).symm
    _ ≤ _ := Real.exp_le_exp.mpr hle

theorem OMA.solution : type_of% @OMA.S_mo_264018.main := by
  intro H _ _ _ M _ _ τ A B hA hB
  let _ := W15fk_sor M
  have key := W15fk_key τ.toLinearMap τ.normalized (fun x hx => (τ.positive x hx).1)
  unfold fugledeKadisonDet
  have hbdd : ∀ Z : M.toStarSubalgebra, BddBelow ((fun ε : ℝ =>
      Real.exp (τ.toLinearMap (CFC.log (Z + ε • 1))).re) '' Set.Ioi 0) :=
    fun Z => ⟨0, by rintro _ ⟨ε, _, rfl⟩; exact (Real.exp_pos _).le⟩
  apply le_csInf (Set.Nonempty.image _ ⟨1, by norm_num⟩)
  rintro _ ⟨ε, hε, rfl⟩
  have hε' : 0 < ε := hε
  have hε2 : 0 < ε / 2 := by linarith
  have h1 := csInf_le (hbdd A) ⟨ε / 2, hε2, rfl⟩
  have h2 := csInf_le (hbdd B) ⟨ε / 2, hε2, rfl⟩
  have hsum : A + B + ε • (1 : M.toStarSubalgebra) =
      (A + (ε / 2) • 1) + (B + (ε / 2) • 1) := by
    rw [show ε = ε / 2 + ε / 2 by ring, add_smul]
    simp only [add_halves]
    abel
  have hone : IsStrictlyPositive ((ε / 2) • (1 : M.toStarSubalgebra)) :=
    isStrictlyPositive_one.smul hε2
  have hp1 : IsStrictlyPositive (A + (ε / 2) • (1 : M.toStarSubalgebra)) :=
    IsStrictlyPositive.nonneg_add hA hone
  have hp2 : IsStrictlyPositive (B + (ε / 2) • (1 : M.toStarSubalgebra)) :=
    IsStrictlyPositive.nonneg_add hB hone
  have := key _ _ hp1 hp2
  simp only at h1 h2 ⊢
  rw [hsum]
  linarith
