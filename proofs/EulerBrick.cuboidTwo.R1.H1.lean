import OMAReductions.R_EulerBrick_cuboidTwo_R1

-- Credit: @josephabickel
-- Proves EulerBrick.cuboidTwo.R1.H1: Capelli lift from the monic integer quintic Q(X)
-- to Q(X ^ 2) = EulerBrick.CuboidTwoFor a b using Q(-b^4) > 0 > Q(0).

namespace OMA.EulerBrickCuboidTwoH1

open Polynomial IntermediateField

private noncomputable def quintic (a b : ℤ) : ℤ[X] :=
  X ^ 5 + C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 4
    + C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * X ^ 3
    - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
      + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 2
    - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * X
    - C (b ^ 10 * a ^ 10)

private lemma quintic_monic (a b : ℤ) : (quintic a b).Monic := by
  unfold quintic
  exact (OMA.R_EulerBrick_cuboidTwo_R1.quintic_specs _ _ _ _ _).1

private lemma cuboidTwo_eq_comp_sq (a b : ℤ) :
    EulerBrick.CuboidTwoFor a b ↔ Irreducible ((quintic a b).comp (X ^ 2)) := by
  unfold EulerBrick.CuboidTwoFor quintic
  apply iff_of_eq
  apply congrArg Irreducible
  simp only [add_comp, sub_comp, pow_comp, mul_comp, X_comp, C_comp]
  ring

private lemma quintic_has_negative_root {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ r : ℝ, r < 0 ∧ aeval r ((quintic a b).map (algebraMap ℤ ℚ)) = 0 := by
  let F : ℝ → ℝ := fun x => aeval x ((quintic a b).map (algebraMap ℤ ℚ))
  have hF : ∀ x : ℝ, F x =
      x ^ 5 + ((2 * (b : ℝ) ^ 2 + (a : ℝ) ^ 2) * (3 * (b : ℝ) ^ 2 - 2 * (a : ℝ) ^ 2)) * x ^ 4
        + ((b : ℝ) ^ 8 + 10 * (a : ℝ) ^ 2 * (b : ℝ) ^ 6 + 4 * (a : ℝ) ^ 4 * (b : ℝ) ^ 4
          - 14 * (a : ℝ) ^ 6 * (b : ℝ) ^ 2 + (a : ℝ) ^ 8) * x ^ 3
        - ((a : ℝ) ^ 2 * (b : ℝ) ^ 2 * ((b : ℝ) ^ 8 - 14 * (a : ℝ) ^ 2 * (b : ℝ) ^ 6
          + 4 * (a : ℝ) ^ 4 * (b : ℝ) ^ 4 + 10 * (a : ℝ) ^ 6 * (b : ℝ) ^ 2 + (a : ℝ) ^ 8)) * x ^ 2
        - ((a : ℝ) ^ 6 * (b : ℝ) ^ 6 * ((b : ℝ) ^ 2 + 2 * (a : ℝ) ^ 2)
          * (-2 * (b : ℝ) ^ 2 + 3 * (a : ℝ) ^ 2)) * x
        - (b : ℝ) ^ 10 * (a : ℝ) ^ 10 := by
    intro x
    simp [F, quintic, map_ofNat]
  have hA : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hB : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hAB : (a : ℝ) ≠ (b : ℝ) := by exact_mod_cast hab
  have hABsq : (a : ℝ) ^ 2 ≠ (b : ℝ) ^ 2 :=
    mt (pow_left_inj₀ hA.le hB.le (by decide : 2 ≠ 0)).mp hAB
  have hleft : 0 < F (-(b : ℝ) ^ 4) := by
    rw [hF]
    have hid :
        (-(b : ℝ) ^ 4) ^ 5
          + ((2 * (b : ℝ) ^ 2 + (a : ℝ) ^ 2) * (3 * (b : ℝ) ^ 2 - 2 * (a : ℝ) ^ 2)) * (-(b : ℝ) ^ 4) ^ 4
          + ((b : ℝ) ^ 8 + 10 * (a : ℝ) ^ 2 * (b : ℝ) ^ 6 + 4 * (a : ℝ) ^ 4 * (b : ℝ) ^ 4
            - 14 * (a : ℝ) ^ 6 * (b : ℝ) ^ 2 + (a : ℝ) ^ 8) * (-(b : ℝ) ^ 4) ^ 3
          - ((a : ℝ) ^ 2 * (b : ℝ) ^ 2 * ((b : ℝ) ^ 8 - 14 * (a : ℝ) ^ 2 * (b : ℝ) ^ 6
            + 4 * (a : ℝ) ^ 4 * (b : ℝ) ^ 4 + 10 * (a : ℝ) ^ 6 * (b : ℝ) ^ 2 + (a : ℝ) ^ 8)) * (-(b : ℝ) ^ 4) ^ 2
          - ((a : ℝ) ^ 6 * (b : ℝ) ^ 6 * ((b : ℝ) ^ 2 + 2 * (a : ℝ) ^ 2)
            * (-2 * (b : ℝ) ^ 2 + 3 * (a : ℝ) ^ 2)) * (-(b : ℝ) ^ 4)
          - (b : ℝ) ^ 10 * (a : ℝ) ^ 10 =
        4 * (b : ℝ) ^ 10 * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 4 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
      ring
    rw [hid]
    have hdiff : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 ≠ 0 := sub_ne_zero.mpr hABsq
    have h4 : 0 < ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 4 := by
      have : (((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2) ^ 2 = ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 4 := by ring
      rw [← this]
      exact sq_pos_of_pos (sq_pos_of_ne_zero hdiff)
    positivity
  have hright : F 0 < 0 := by
    rw [hF]
    have h0 :
        (0 : ℝ) ^ 5
          + ((2 * (b : ℝ) ^ 2 + (a : ℝ) ^ 2) * (3 * (b : ℝ) ^ 2 - 2 * (a : ℝ) ^ 2)) * 0 ^ 4
          + ((b : ℝ) ^ 8 + 10 * (a : ℝ) ^ 2 * (b : ℝ) ^ 6 + 4 * (a : ℝ) ^ 4 * (b : ℝ) ^ 4
            - 14 * (a : ℝ) ^ 6 * (b : ℝ) ^ 2 + (a : ℝ) ^ 8) * 0 ^ 3
          - ((a : ℝ) ^ 2 * (b : ℝ) ^ 2 * ((b : ℝ) ^ 8 - 14 * (a : ℝ) ^ 2 * (b : ℝ) ^ 6
            + 4 * (a : ℝ) ^ 4 * (b : ℝ) ^ 4 + 10 * (a : ℝ) ^ 6 * (b : ℝ) ^ 2 + (a : ℝ) ^ 8)) * 0 ^ 2
          - ((a : ℝ) ^ 6 * (b : ℝ) ^ 6 * ((b : ℝ) ^ 2 + 2 * (a : ℝ) ^ 2)
            * (-2 * (b : ℝ) ^ 2 + 3 * (a : ℝ) ^ 2)) * 0
          - (b : ℝ) ^ 10 * (a : ℝ) ^ 10 =
        -((b : ℝ) ^ 10 * (a : ℝ) ^ 10) := by ring
    rw [h0]
    have : 0 < (b : ℝ) ^ 10 * (a : ℝ) ^ 10 := by positivity
    linarith
  have hcont : Continuous F :=
    ((quintic a b).map (algebraMap ℤ ℚ)).continuous_eval₂ (algebraMap ℚ ℝ)
  have hle : -(b : ℝ) ^ 4 ≤ 0 := neg_nonpos.mpr (by positivity)
  obtain ⟨r, hr, hFr⟩ := intermediate_value_Icc' hle hcont.continuousOn ⟨hright.le, hleft.le⟩
  refine ⟨r, lt_of_le_of_ne hr.2 ?_, hFr⟩
  rintro rfl
  exact hright.ne hFr

private lemma irreducible_comp_sq_of_negative_root {K : Type*} [Field K] [Algebra K ℝ]
    {f : K[X]} (hm : f.Monic) (hf : Irreducible f) {r : ℝ} (hr : r < 0) (hroot : aeval r f = 0) :
    Irreducible (f.comp (X ^ 2)) := by
  apply Polynomial.irreducible_comp hm (monic_X_pow 2) hf
  intro E _ _ x hx
  have hxint : IsIntegral K x := ⟨f, hm, hx ▸ minpoly.aeval K x⟩
  let e : AdjoinRoot (minpoly K x) ≃+* K⟮x⟯ :=
    (adjoinRootEquivAdjoin K hxint).toRingEquiv
  have hr' : (minpoly K x).eval₂ (algebraMap K ℝ) r = 0 := by
    rw [hx]
    exact hroot
  let φ : K⟮x⟯ →+* ℝ :=
    (AdjoinRoot.lift (algebraMap K ℝ) r hr').comp e.symm.toRingHom
  have hgen : e.symm (AdjoinSimple.gen K x) = AdjoinRoot.root (minpoly K x) :=
    adjoinRootEquivAdjoin_symm_apply_gen K hxint
  have hφ : φ (AdjoinSimple.gen K x) = r := by
    change AdjoinRoot.lift (algebraMap K ℝ) r hr' (e.symm (AdjoinSimple.gen K x)) = r
    rw [hgen, AdjoinRoot.lift_root]
  have hquad : Irreducible ((X : ℝ[X]) ^ 2 - C r) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · norm_num [natDegree_X_pow_sub_C]
    · intro y hy
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hy
      linarith [sq_nonneg y]
  rw [Polynomial.map_pow, map_X]
  refine Monic.irreducible_of_irreducible_map φ _ (monic_X_pow_sub_C _ (by decide)) ?_
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hφ] using hquad

end OMA.EulerBrickCuboidTwoH1

theorem OMA.solution : OMA.R_EulerBrick_cuboidTwo_R1.H1 := by
  open Polynomial OMA.EulerBrickCuboidTwoH1 in
  intro a b ha hb hab hirr
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have habZ : (a : ℤ) ≠ (b : ℤ) := by exact_mod_cast hab
  have hf : Irreducible (quintic (a : ℤ) (b : ℤ)) := hirr
  have hm : (quintic (a : ℤ) (b : ℤ)).Monic := quintic_monic (a : ℤ) (b : ℤ)
  obtain ⟨r, hr, hroot⟩ := quintic_has_negative_root haZ hbZ habZ
  have hfQ := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hf
  have hcompQ := irreducible_comp_sq_of_negative_root (hm.map (algebraMap ℤ ℚ)) hfQ hr hroot
  have hmcomp : ((quintic (a : ℤ) (b : ℤ)).comp (X ^ 2)).Monic := by
    rw [Monic, leadingCoeff_comp (by simp)]
    simpa using (show (quintic (a : ℤ) (b : ℤ)).leadingCoeff = 1 from hm)
  rw [cuboidTwo_eq_comp_sq]
  refine Monic.irreducible_of_irreducible_map (algebraMap ℤ ℚ) _ hmcomp ?_
  simpa only [map_comp, Polynomial.map_pow, map_X] using hcompQ
