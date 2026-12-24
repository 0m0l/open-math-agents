import OMAStatements.S_mo_264018

open OMA.S_mo_264018

namespace DetBound

variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

lemma rescale (f : E →ₗ[ℝ] ℝ) (hf : f 1 = 1) (a : E) (ha : IsStrictlyPositive a)
    {s : ℝ} (hs : 0 < s) :
    f (CFC.log ((Real.exp (f (CFC.log a)) / s)⁻¹ • a)) = Real.log s := by
  rw [CFC.log_smul' a (by positivity) ha, map_add, Algebra.algebraMap_eq_smul_one,
    map_smul, hf, smul_eq_mul, mul_one, Real.log_inv,
    Real.log_div (Real.exp_pos _).ne' hs.ne', Real.log_exp]
  ring

lemma bound (f : E →ₗ[ℝ] ℝ) (hf : f 1 = 1) (hm : Monotone f)
    (a b : E) (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    Real.exp (f (CFC.log a)) + Real.exp (f (CFC.log b)) ≤ Real.exp (f (CFC.log (a + b))) := by
  let s := Real.exp (f (CFC.log a)) + Real.exp (f (CFC.log b))
  have hs : 0 < s := by unfold s; positivity
  let p := Real.exp (f (CFC.log a)) / s
  let q := Real.exp (f (CFC.log b)) / s
  have hp : 0 < p := div_pos (Real.exp_pos _) hs
  have hq : 0 < q := div_pos (Real.exp_pos _) hs
  have h : p + q = 1 := by
    unfold p q
    rw [← add_div, div_self hs.ne']
  have hc := (CFC.concaveOn_log (A := E)).2
    (show IsStrictlyPositive (p⁻¹ • a) from ha.smul (inv_pos.mpr hp))
    (show IsStrictlyPositive (q⁻¹ • b) from hb.smul (inv_pos.mpr hq))
    hp.le hq.le h
  have t := hm hc
  rw [smul_inv_smul₀ hp.ne', smul_inv_smul₀ hq.ne', map_add, map_smul, map_smul,
    rescale f hf a ha hs, rescale f hf b hb hs, ← add_smul, h, one_smul] at t
  exact (Real.log_le_iff_le_exp hs).mp t

end DetBound

theorem OMA.solution : type_of% @OMA.S_mo_264018.main := by
  intro H _ _ _ M _ _ τ A B hA hB
  letI : StarOrderedRing M.toStarSubalgebra := by
    refine StarOrderedRing.of_le_iff fun x y => ?_
    change (x : H →L[ℂ] H) ≤ (y : H →L[ℂ] H) ↔ _
    constructor
    · intro h
      have hpos := sub_nonneg.mpr h
      have hmem : CFC.sqrt (y.val - x.val) ∈ M.toStarSubalgebra := by
        rw [CFC.sqrt_eq_real_sqrt _ hpos]
        exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt (M.toStarSubalgebra.sub_mem y.property x.property)
      refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
      change y.val = x.val + star (CFC.sqrt (y.val - x.val)) * CFC.sqrt (y.val - x.val)
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hpos,
        add_sub_cancel]
    · rintro ⟨z, rfl⟩
      exact le_add_of_nonneg_right (star_mul_self_nonneg z.val)
  let f := Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)
  have hf : f 1 = 1 := by
    change (τ.toLinearMap 1).re = 1
    rw [τ.normalized, Complex.one_re]
  have hm : Monotone f := by
    intro x y h
    have t := (τ.positive (y - x) (sub_nonneg.mpr h)).1
    rw [map_sub, Complex.sub_re, sub_nonneg] at t
    exact t
  unfold fugledeKadisonDet
  refine le_csInf (Set.nonempty_Ioi.image _) ?_
  rintro _ ⟨ε, hε, rfl⟩
  have he : 0 < ε / 2 := half_pos hε
  have hu : IsStrictlyPositive ((ε / 2) • (1 : M.toStarSubalgebra)) :=
    IsStrictlyPositive.smul he isStrictlyPositive_one
  have t := DetBound.bound f hf hm _ _ (IsStrictlyPositive.nonneg_add hA hu)
    (IsStrictlyPositive.nonneg_add hB hu)
  rw [add_add_add_comm, ← add_smul, add_halves] at t
  refine le_trans (add_le_add ?_ ?_) t
  all_goals
    refine csInf_le ?_ ⟨ε / 2, he, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    exact (Real.exp_pos _).le
