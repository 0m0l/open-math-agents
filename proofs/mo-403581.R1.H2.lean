import OMAReductions.R_mo_403581_R1

/- Credit: @bigdegenenergy. -/

open Metric

noncomputable section

private abbrev V := EuclideanSpace ℂ (Fin 3)
private abbrev E := WithLp 2 (V × ℝ)
private abbrev Y := sphere (0 : E) 1

local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

private theorem dim_E : Module.finrank ℝ E = 6 + 1 := by
  have hv : Module.finrank ℝ V = 6 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  rw [(WithLp.linearEquiv 2 ℝ (V × ℝ)).finrank_eq, Module.finrank_prod, hv,
    Module.finrank_self]

private def rotate (g : Circle) (x : E) : E :=
  WithLp.toLp 2 (g • x.fst, x.snd)

private theorem rotate_mem (g : Circle) (x : Y) : rotate g x ∈ sphere (0 : E) 1 := by
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have hs : ‖rotate g x‖ ^ 2 = ‖(x : E)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖g • (x : E).fst‖ ^ 2 + ‖(x : E).snd‖ ^ 2 = _
    rw [Circle.norm_smul]
  exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (rotate g x)])

local instance : MulAction Circle Y where
  smul g x := ⟨rotate g x, rotate_mem g x⟩
  one_smul x := by
    apply Subtype.ext
    change WithLp.toLp 2 (1 • (x : E).fst, (x : E).snd) = (x : E)
    rw [one_smul]
    rfl
  mul_smul g h x := by
    apply Subtype.ext
    change WithLp.toLp 2 ((g * h) • (x : E).fst, (x : E).snd) =
      WithLp.toLp 2 (g • (h • (x : E).fst), (x : E).snd)
    rw [mul_smul]

private theorem action_continuous : ContinuousSMul Circle Y := by
  constructor
  apply Continuous.subtype_mk
  change Continuous (fun p : Circle × Y => rotate p.1 p.2)
  have hc : Continuous (fun p : Circle × Y => (p.2 : E)) :=
    continuous_subtype_val.comp continuous_snd
  have hpair := (WithLp.homeomorphProd 2 V ℝ).continuous.comp hc
  have hf : Continuous (fun p : Circle × Y => (p.2 : E).fst) := hpair.fst
  have hg : Continuous (fun p : Circle × Y => (p.2 : E).snd) := hpair.snd
  exact (WithLp.prod_continuous_toLp 2 V ℝ).comp ((continuous_fst.smul hf).prodMk hg)

private def pole (t : ℝ) (ht : ‖t‖ = 1) : Y :=
  ⟨WithLp.toLp 2 (0, t), mem_sphere_zero_iff_norm.mpr (by
    have hs := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0 : V), t))
    change ‖WithLp.toLp 2 ((0 : V), t)‖ ^ 2 = ‖(0 : V)‖ ^ 2 + ‖t‖ ^ 2 at hs
    rw [norm_zero, ht, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hs
    nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : V), t))])⟩

private def north : Y := pole 1 (by simp)
private def south : Y := pole (-1) (by simp)

private theorem fixed_eq : MulAction.fixedPoints Circle Y = {north, south} := by
  ext x
  rw [MulAction.mem_fixedPoints, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hneg := congrArg (fun p : Y => (p : E).fst) (hx (-(1 : Circle)))
    change (-(1 : Circle)) • (x : E).fst = (x : E).fst at hneg
    have hz : (x : E).fst = 0 := by
      simp only [Circle.smul_def, Circle.coe_neg, Circle.coe_one, neg_smul, one_smul] at hneg
      have h₂ : (2 : ℂ) • (x : E).fst = 0 := by
        rw [two_smul]
        calc
          (x : E).fst + (x : E).fst = -(x : E).fst + (x : E).fst :=
            congrArg (fun v : V => v + (x : E).fst) hneg.symm
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)
    have hs := WithLp.prod_norm_sq_eq_of_L2 (x : E)
    rw [mem_sphere_zero_iff_norm.mp x.property, hz, norm_zero] at hs
    simp only [Real.norm_eq_abs, sq_abs, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_add] at hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs.symm with h | h
    · left
      apply Subtype.ext
      change (x : E) = WithLp.toLp 2 (0, 1)
      rw [← hz, ← h]
      rfl
    · right
      apply Subtype.ext
      change (x : E) = WithLp.toLp 2 (0, -1)
      rw [← hz, ← h]
      rfl
  · rintro (rfl | rfl) g
    all_goals
      apply Subtype.ext
      change WithLp.toLp 2 (g • (0 : V), _) = WithLp.toLp 2 (0, _)
      rw [smul_zero]
      rfl

private theorem poles_ne : north ≠ south := by
  intro h
  have ht := congrArg (fun p : Y => (p : E).snd) h
  change (1 : ℝ) = -1 at ht
  norm_num at ht

theorem OMA.solution : OMA.R_mo_403581_R1.H2 := by
  letI : Fact (Module.finrank ℝ E = 6 + 1) := ⟨dim_E⟩
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ dim_E
  letI : ChartedSpace (Fin 6 → ℝ) (EuclideanSpace ℝ (Fin 6)) :=
    (PiLp.homeomorph 2 (fun _ : Fin 6 => ℝ)).symm.chartedSpace
  exact ⟨Y, inferInstance, ChartedSpace.comp (Fin 6 → ℝ) (EuclideanSpace ℝ (Fin 6)) Y,
    inferInstance, inferInstance, inferInstance, inferInstance, action_continuous,
    fixed_eq.symm ▸ Set.ncard_pair poles_ne⟩
