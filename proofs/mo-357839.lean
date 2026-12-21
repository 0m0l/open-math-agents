import OMAStatements.S_mo_357839

open OMA.S_mo_357839
open scoped ContDiff NNReal

namespace OMA.P_mo_357839

abbrev domain : Set (Coord 0) := Set.univ

def point : domain := ⟨0, Set.mem_univ _⟩

lemma coord_eq (x y : Coord 0) : x = y :=
  funext fun i => Fin.elim0 i

lemma point_eq (x : domain) : x = point :=
  Subtype.ext (coord_eq _ _)

def pointValues : ℝ →ₗ[ℝ] (domain → ℝ) where
  toFun r := fun _ => r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pointValues_read (f : domain → ℝ) : pointValues (f point) = f := by
  funext x
  change f point = f x
  rw [point_eq x]

lemma extend_pointValues (r : ℝ) : extendByZero (pointValues r) = fun _ => r := by
  funext x
  simp [extendByZero, pointValues]

lemma const_has_holder_norm (k : ℕ) (α C : ℝ≥0) (r : ℝ) :
    HolderWith C α (derivative k (pointValues r)) := by
  have heq : derivative k (pointValues r) = fun _ => derivative k (pointValues r) point :=
    funext fun x => congrArg (derivative k (pointValues r)) (point_eq x)
  rw [heq]
  exact HolderWith.const

noncomputable def pointSpace (k : ℕ) (α : ℝ≥0) : HolderSpace domain k α where
  carrier := ℝ
  addGroup := inferInstance
  scalar := inferInstance
  complete := inferInstance
  values := pointValues
  values_injective := fun _ _ h => congrFun h point
  values_range f := by
    rw [← pointValues_read f]
    refine ⟨fun _ => ⟨?_, ⟨0, const_has_holder_norm k α 0 (f point)⟩⟩, fun _ => ?_⟩
    · rw [extend_pointValues]
      exact contDiff_const.contDiffOn
    · exact ⟨f point, rfl⟩
  norm_le_iff r C := by
    have hzero (x : domain) : ‖derivative 0 (pointValues r) x‖ = ‖r‖ := by
      simp [derivative, extend_pointValues]
    constructor
    · intro hr
      refine ⟨fun j _ x => ?_, const_has_holder_norm k α C r⟩
      by_cases hj : j = 0
      · subst j
        exact (hzero x).le.trans hr
      · simp [derivative, extend_pointValues, iteratedFDerivWithin_const_of_ne hj]
    · intro h
      exact (hzero point).ge.trans (h.1 0 (Nat.zero_le k) point)

def readValue (f : SmoothFunctions domain) : ℝ := f.val point

noncomputable def smoothValue (r : ℝ) : SmoothFunctions domain :=
  ⟨pointValues r, by rw [extend_pointValues]; exact contDiff_const.contDiffOn⟩

lemma read_smooth (r : ℝ) : readValue (smoothValue r) = r := rfl

lemma smooth_read (f : SmoothFunctions domain) : smoothValue (readValue f) = f :=
  Subtype.ext (pointValues_read f.val)

lemma cube_surjective : Function.Surjective (fun r : ℝ => r ^ 3) := by
  have hroot (y : ℝ) (hy : 0 ≤ y) : (y ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) = y := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow hy (by norm_num)
  intro r
  by_cases hr : 0 ≤ r
  · exact ⟨r ^ ((3 : ℝ)⁻¹), hroot r hr⟩
  · refine ⟨- ((-r) ^ ((3 : ℝ)⁻¹)), ?_⟩
    calc
      (- ((-r) ^ ((3 : ℝ)⁻¹))) ^ (3 : ℕ) =
          - (((-r) ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ)) := by ring
      _ = r := by rw [hroot (-r) (by linarith), neg_neg]

noncomputable def cube : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun r : ℝ => r ^ 3)
    ((show Odd (3 : ℕ) from ⟨1, by norm_num⟩).strictMono_pow) cube_surjective

lemma cube_apply (r : ℝ) : cube r = r ^ 3 := rfl

lemma inverse_not_smooth : ¬ ContDiff ℝ ∞ cube.symm := by
  intro hsmooth
  have hroot0 : cube.symm 0 = 0 := by
    apply cube.injective
    rw [cube.apply_symm_apply, cube_apply, zero_pow (by norm_num)]
  have hder := ((hsmooth.differentiable (by simp)) 0).hasDerivAt
  have hcomp : ((cube.symm : ℝ → ℝ) ^ (3 : ℕ)) = id := by
    funext x
    change (cube.symm x) ^ (3 : ℕ) = x
    exact (cube_apply (cube.symm x)).symm.trans (cube.apply_symm_apply x)
  have hzero := hder.pow 3
  rw [hcomp] at hzero
  norm_num [hroot0] at hzero
  have himpossible := hzero.unique (hasDerivAt_id 0)
  norm_num at himpossible

noncomputable def cubeOnSmooth : SmoothFunctions domain → SmoothFunctions domain :=
  fun f => smoothValue (cube (readValue f))

noncomputable def rootOnSmooth : SmoothFunctions domain → SmoothFunctions domain :=
  fun f => smoothValue (cube.symm (readValue f))

lemma cube_order : HasOrderAtMost 0 cubeOnSmooth := by
  let value := (continuousMultilinearCurryFin0 ℝ (Coord 0) ℝ).toContinuousLinearEquiv
  let symbol : Coord 0 × Jets 0 0 → ℝ := fun p => value (p.2 0) ^ 3
  have hsnd : ContDiff ℝ ∞ (Prod.snd : Coord 0 × Jets 0 0 → Jets 0 0) := contDiff_snd
  have hjet : ContDiff ℝ ∞ (fun p : Coord 0 × Jets 0 0 => p.2 0) :=
    contDiff_pi.mp hsnd 0
  have hsmooth : ContDiff ℝ ∞ symbol :=
    (value.toContinuousLinearMap.contDiff.comp hjet).pow 3
  refine ⟨symbol, hsmooth.contDiffOn, fun f x => ?_⟩
  change cube (readValue f) = value (derivative 0 f.val x) ^ 3
  rw [cube_apply]
  congr 1
  simp [value, readValue, derivative, extendByZero, point_eq x]

end OMA.P_mo_357839

open OMA.P_mo_357839

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357839.main) := by
  intro h
  let α : ℝ≥0 := 1 / 2
  let S := fun k => pointSpace k α
  let incl : (k : ℕ) → SmoothFunctions domain → (S k).carrier := fun _ => readValue
  have hi : ∀ k f, (S k).values (incl k f) = f.val := fun _ f => pointValues_read f.val
  have hQ : Function.LeftInverse rootOnSmooth cubeOnSmooth := by
    intro f
    simp only [rootOnSmooth, cubeOnSmooth, read_smooth, cube.symm_apply_apply, smooth_read]
  have hP : Function.RightInverse rootOnSmooth cubeOnSmooth := by
    intro f
    simp only [rootOnSmooth, cubeOnSmooth, read_smooth, cube.apply_symm_apply, smooth_read]
  have hforward : ∀ k, 0 ≤ k → ∃ F : (S k).carrier → (S (k - 0)).carrier,
      Extends (incl k) (incl (k - 0)) cubeOnSmooth F ∧ ContDiff ℝ ∞ F := by
    intro k _
    refine ⟨cube, fun _ => rfl, ?_⟩
    change ContDiff ℝ ∞ (fun r : ℝ => r ^ 3)
    exact contDiff_id.pow 3
  have hback : ∀ k, ∃! F : (S k).carrier → (S (k + 1)).carrier,
      Extends (incl k) (incl (k + 1)) rootOnSmooth F ∧ Continuous F := by
    intro k
    refine ⟨cube.symm, ⟨fun _ => rfl, cube.symm.continuous⟩, ?_⟩
    intro F hF
    funext r
    exact hF.1 (smoothValue r)
  have hs := h 0 domain isCompact_univ ⟨0, Set.mem_univ _⟩ uniqueDiffOn_univ 0 1 α
    (by norm_num [α]) (by norm_num [α]) S incl hi cubeOnSmooth rootOnSmooth cube_order
    (fun j hj => (Nat.not_lt_zero j hj).elim) hQ hP hforward hback
  exact inverse_not_smooth (hs 0 cube.symm (fun _ => rfl) cube.symm.continuous)
