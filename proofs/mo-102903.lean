import OMAStatements.S_mo_102903

open OMA.S_mo_102903
open Set
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_102903.main := by
  intro A _ _
  classical
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing (A := A)
  let C : Set A := {x | 0 ≤ x}
  have hc : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ a • x + b • y
    exact add_nonneg (smul_nonneg ha (show 0 ≤ x from hx)) (smul_nonneg hb (show 0 ≤ y from hy))
  let D := {g : A →L[ℝ] ℝ // ∀ x : A, 0 ≤ x → 0 ≤ g x}
  haveI : Nonempty D := ⟨⟨0, by simp⟩⟩
  have sep (x : A) (hx : 0 ≤ x) (hn : x ≠ 0) : ∃ g : D, 0 < g.val x := by
    have hnot : -x ∉ C := by
      intro h
      exact hn (le_antisymm (neg_nonneg.mp h) hx)
    obtain ⟨g, u, hu, hg⟩ := geometric_hahn_banach_point_closed hc
      (CStarAlgebra.isClosed_nonneg (A := A)) hnot
    have hu0 : u < 0 := by simpa using hg 0 (show (0 : A) ∈ C from (show (0 : A) ≤ 0 from le_rfl))
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro y hy
      by_contra! h
      let r : ℝ := (1-u) / (-g y)
      have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
      have h1 := hg (r • y) (show r • y ∈ C from smul_nonneg hr hy)
      rw [map_smul, smul_eq_mul] at h1
      have h2 : r * (-g y) = 1-u := div_mul_cancel₀ _ (by linarith)
      linarith
    · change 0 < g x
      rw [map_neg] at hu
      linarith
  let U (g : D) : Set A := {x | 0 < g.val x}
  have hcov : {x : A | 0 ≤ x ∧ x ≠ 0} ⊆ ⋃ g : D, U g := by
    intro x hx
    obtain ⟨g, hg⟩ := sep x hx.1 hx.2
    exact mem_iUnion.mpr ⟨g, hg⟩
  obtain ⟨e, he⟩ := (HereditarilyLindelofSpace.isLindelof
      {x : A | 0 ≤ x ∧ x ≠ 0}).indexed_countable_subcover U
      (fun g => isOpen_lt continuous_const g.val.continuous) hcov
  let w (n : ℕ) : ℝ := (1/2)^n / (‖(e n).val‖ + 1)
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  let v (n : ℕ) : A →L[ℝ] ℝ := w n • (e n).val
  have hv : Summable v := by
    apply Summable.of_norm
    refine summable_geometric_two.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    rw [show v n = w n • (e n).val from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hw n)]
    dsimp [w]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (1/2 : ℝ)^n by positivity]
  let g : A →L[ℝ] ℝ := ∑' n, v n
  have gsum (x : A) : g x = ∑' n, w n * (e n).val x := by
    exact (ContinuousLinearMap.apply ℝ ℝ x).map_tsum hv
  have gn (x : A) (hx : 0 ≤ x) : 0 ≤ g x := by
    rw [gsum]
    exact tsum_nonneg fun n => mul_nonneg (hw n).le ((e n).property x hx)
  have gp (x : A) (hx : 0 ≤ x) (hn : x ≠ 0) : 0 < g x := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (he (show x ∈ {x : A | 0 ≤ x ∧ x ≠ 0} from ⟨hx, hn⟩))
    rw [gsum]
    exact (mul_pos (hw n) hn).trans_le
      (((ContinuousLinearMap.apply ℝ ℝ x).summable hv).le_tsum n
        (fun m _ => mul_nonneg (hw m).le ((e m).property x hx)))
  let s : A →ₗ[ℝ] ℝ :=
    { toFun := fun x => g (x + star x)
      map_add' := by intro x y; simp [star_add]; abel
      map_smul' := by intro r x; simp [star_smul, ← smul_add] }
  let l : A →ₗ[ℂ] ℂ := Module.Dual.extendRCLike s
  have hl (x : A) (hx : 0 ≤ x) : l x = ((g x + g x : ℝ) : ℂ) := by
    have hs : star x = x := (IsSelfAdjoint.of_nonneg hx).star_eq
    have hi : s (Complex.I • x) = 0 := by
      change g (Complex.I • x + star (Complex.I • x)) = 0
      simp [star_smul, hs, Complex.star_def]
    simp [l, Module.Dual.extendRCLike_apply, hi, s, hs]
  let f : A →ₚ[ℂ] ℂ :=
    { __ := l
      monotone' := by
        intro x y h
        change l x ≤ l y
        rw [← sub_nonneg, ← map_sub]
        rw [hl _ (sub_nonneg.mpr h)]
        exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (add_nonneg (gn _ (sub_nonneg.mpr h)) (gn _ (sub_nonneg.mpr h))) }
  have hf (x : A) (hx : 0 ≤ x) (hn : x ≠ 0) : f x ≠ 0 := by
    change l x ≠ 0
    rw [hl x hx]
    exact_mod_cast (add_pos (gp x hx hn) (gp x hx hn)).ne'
  obtain ⟨K, hK⟩ := f.exists_norm_apply_le
  have hbound (x : A) : ‖f.toPreGNS x‖ ≤ Real.sqrt K * ‖x‖ := by
    rw [f.preGNS_norm_def, f.ofPreGNS_toPreGNS]
    calc
      _ ≤ Real.sqrt ((K : ℝ) * (‖x‖ * ‖x‖)) := by
        apply Real.sqrt_le_sqrt
        exact (Complex.re_le_norm _).trans (by simpa [CStarRing.norm_star_mul_self] using hK (star x * x))
      _ = _ := by rw [Real.sqrt_mul (by positivity), ← sq, Real.sqrt_sq (norm_nonneg _)]
  let T : A →L[ℂ] f.PreGNS := f.toPreGNS.toLinearMap.mkContinuous (Real.sqrt K) hbound
  haveI : TopologicalSpace.SeparableSpace f.PreGNS :=
    (show DenseRange T from (show Function.Surjective T from f.toPreGNS.surjective).denseRange).separableSpace T.continuous
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, inferInstance,
    f.gnsNonUnitalStarAlgHom, NonUnitalStarAlgHom.isometry _ ?_⟩
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  have hz : f.gnsNonUnitalStarAlgHom a (f.toPreGNS (star a) : f.GNS) = 0 := by simp [ha]
  rw [f.gnsNonUnitalStarAlgHom_apply_coe] at hz
  have hn := congrArg norm hz
  rw [norm_zero, UniformSpace.Completion.norm_coe] at hn
  change ‖f.toPreGNS (a * star a)‖ = 0 at hn
  have hsq := f.preGNS_norm_sq (f.toPreGNS (a * star a))
  rw [hn, f.ofPreGNS_toPreGNS] at hsq
  simp at hsq
  have hzero : star (a * star a) * (a * star a) = 0 := by
    by_contra h
    exact hf _ (star_mul_self_nonneg _) h (by simpa using hsq.symm)
  exact (CStarRing.mul_star_self_eq_zero_iff a).mp
    ((CStarRing.star_mul_self_eq_zero_iff _).mp hzero)
