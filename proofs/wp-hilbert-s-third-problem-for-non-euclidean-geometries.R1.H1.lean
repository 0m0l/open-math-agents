import OMAReductions.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1

-- Credit: @zianyan233

open OMA.S_wp_hilbert_s_third_problem_for_non_euclidean_geometries
open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- A nonzero coefficient survives for almost every assignment
of the last variables, leaving only finitely many roots in the first variable. -/
private theorem polynomial_ae_ne {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x : Fin n → ℝ, MvPolynomial.eval x p ≠ 0 := by
  classical
  induction n with
  | zero =>
    filter_upwards with x hx
    apply hp
    apply MvPolynomial.funext
    intro y
    simpa [Subsingleton.elim y x] using hx
  | succ n ih =>
    let q := MvPolynomial.finSuccEquiv ℝ n p
    have hq : q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℝ n).injective).2 hp
    have hc := ih q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove _ 0).symm
    rw [← he.map_eq, e.symm.measurableEmbedding.ae_map_iff]
    have hm : MeasurableSet {z : ℝ × (Fin n → ℝ) | MvPolynomial.eval (e.symm z) p ≠ 0} :=
      ((p.continuous_eval.measurable.comp e.symm.measurable) (measurableSet_singleton 0).compl)
    apply (Measure.ae_prod_iff_ae_ae hm).2
    apply (Measure.ae_ae_comm hm).2
    filter_upwards [hc] with y hy
    let Q := q.map (MvPolynomial.eval y)
    have hQ : Q ≠ 0 := by
      intro h
      apply hy
      change MvPolynomial.eval y (q.coeff q.natDegree) = 0
      rw [← Polynomial.coeff_map, show q.map (MvPolynomial.eval y) = 0 from h, Polynomial.coeff_zero]
    have hroots : ∀ᵐ t : ℝ, ¬ Q.IsRoot t :=
      ae_iff.mpr (by simpa only [not_not] using (Polynomial.finite_setOfPred_isRoot hQ).measure_zero volume)
    filter_upwards [hroots] with t ht
    change MvPolynomial.eval ((0 : Fin (n + 1)).insertNth t y : Fin (n + 1) → ℝ) p ≠ 0
    rw [Fin.insertNth_zero', MvPolynomial.eval_eq_eval_mv_eval']
    exact ht

/-- Write the linear equation as c t + s(u) = 0 and eliminate t by squaring.
The resulting polynomial can vanish identically only if the linear form is zero. -/
private theorem linear_chart_ae_ne (L : X4 →ₗ[ℝ] ℝ) (hL : L ≠ 0)
    (D : Set X3) (t : X3 → ℝ) (k : ℝ)
    (ht : ∀ u ∈ D, (t u) ^ 2 = 1 + k * radiusSq u) :
    ∀ᵐ u, u ∈ D → L (coordLift (t u) u) ≠ 0 := by
  classical
  let b := Pi.basisFun ℝ (Fin 4)
  let c := L (b 0)
  let s : MvPolynomial (Fin 3) ℝ :=
    ∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.C (L (b j.succ))
  let r : MvPolynomial (Fin 3) ℝ := ∑ j : Fin 3, MvPolynomial.X j ^ 2
  let p := s ^ 2 - MvPolynomial.C (c ^ 2) * (1 + MvPolynomial.C k * r)
  have hs (u : X3) : MvPolynomial.eval u s = ∑ j, u j * L (b j.succ) := by simp [s]
  have hr (u : X3) : MvPolynomial.eval u r = radiusSq u := by simp [r, radiusSq]
  have hexp (x : X4) : L x = x 0 * c + MvPolynomial.eval (fun j => x j.succ) s := by
    calc
      L x = L (∑ j, b.repr x j • b j) := congrArg L (b.sum_repr x).symm
      _ = _ := by simp [map_sum, Fin.sum_univ_succ (n := 3), b, c, hs]
  have hp : p ≠ 0 := by
    intro h
    have hzero (u : X3) : MvPolynomial.eval u s ^ 2 = c ^ 2 * (1 + k * radiusSq u) := by
      have := congrArg (MvPolynomial.eval u) h
      simpa [p, hr, sub_eq_zero] using this
    have hcz : c = 0 := by
      have := hzero 0
      rw [hs] at this
      simp [radiusSq] at this
      nlinarith
    apply hL
    apply LinearMap.ext
    intro x
    have hx := hzero (fun j => x j.succ)
    simp [hcz] at hx
    simp [hexp x, hcz, hx]
  filter_upwards [polynomial_ae_ne p hp] with u hu hD hzero
  apply hu
  have he := hexp (coordLift (t u) u)
  rw [hzero] at he
  simp only [coordLift, Fin.cons_zero, Fin.cons_succ] at he
  have hs' : MvPolynomial.eval u s = -(t u * c) := by linarith
  simp only [p, map_sub, map_pow, map_mul, map_add, MvPolynomial.eval_C, map_one, hr, hs']
  rw [neg_sq, mul_pow, ht u hD]
  ring

open scoped Classical in
private def vertexBasis {g : Geometry} (T : Tetrahedron g) :
    Module.Basis (Fin 4) ℝ X4 := basisOfPiSpaceOfLinearIndependent T.independent

private theorem vertex_coords {g : Geometry} (T : Tetrahedron g) (x : X4) (p : ℝ → Prop) :
    (∃ a : Fin 4 → ℝ, (∀ i, p (a i)) ∧ ∑ i, a i • T.vertex i = x) ↔
      ∀ i, p ((vertexBasis T).coord i x) := by
  classical
  let b := vertexBasis T
  have hb : ⇑b = T.vertex := coe_basisOfPiSpaceOfLinearIndependent T.independent
  change _ ↔ ∀ i, p (b.repr x i)
  rw [← hb]
  constructor
  · rintro ⟨a, ha, rfl⟩ i
    rw [show b.repr (∑ j, a j • b j) i = a i from congrFun (b.repr_sum_self a) i]
    exact ha i
  · intro h
    exact ⟨fun i => b.repr x i, h, b.sum_repr x⟩

private theorem open_piece_measurable {g : Geometry} (T : Tetrahedron g) :
    MeasurableSet (openTetrahedron T) := by
  have hm : MeasurableSet {x | InModel g x} := by
    cases g with
    | spherical =>
      apply IsClosed.measurableSet
      apply isClosed_eq (g := fun _ => (1 : ℝ)) _ continuous_const
      unfold form
      fun_prop
    | hyperbolic =>
      change MeasurableSet ({x : X4 | form .hyperbolic x x = -1} ∩ {x : X4 | 0 < x 0})
      apply MeasurableSet.inter _ (measurableSet_lt measurable_const (measurable_pi_apply 0))
      apply IsClosed.measurableSet
      apply isClosed_eq (g := fun _ => (-1 : ℝ)) _ continuous_const
      unfold form
      fun_prop
  rw [show openTetrahedron T = {x | InModel g x} ∩
      ⋂ i, {x | 0 < (vertexBasis T).coord i x} by
    ext x
    simp only [openTetrahedron, mem_ofPred_eq, mem_inter_iff, mem_iInter, vertex_coords]]
  exact hm.inter (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    ((vertexBasis T).coord i).continuous_of_finiteDimensional.measurable)

private theorem chart_integral_add {g : Geometry} (P : Polyhedron g)
    (D : Set X3) (t w : X3 → ℝ) (k : ℝ) (hD : MeasurableSet D) (hct : Continuous t)
    (ht : ∀ u ∈ D, (t u) ^ 2 = 1 + k * radiusSq u)
    (hw : ∀ i, IntegrableOn w {u | u ∈ D ∧ coordLift (t u) u ∈ closedTetrahedron (P.piece i)}) :
    (∫ u in {u | u ∈ D ∧ coordLift (t u) u ∈ region P}, w u) =
      ∑ i, ∫ u in {u | u ∈ D ∧ coordLift (t u) u ∈ closedTetrahedron (P.piece i)}, w u := by
  let f (u : X3) := coordLift (t u) u
  let C (i : Fin P.count) := D ∩ f ⁻¹' closedTetrahedron (P.piece i)
  let O (i : Fin P.count) := D ∩ f ⁻¹' openTetrahedron (P.piece i)
  have hsub (i) : O i ⊆ C i := by
    rintro u ⟨hDu, hm, a, ha, he⟩
    exact ⟨hDu, hm, a, fun j => (ha j).le, he⟩
  have heq (i) : ∀ᵐ u, u ∈ C i ↔ u ∈ O i := by
    let b := vertexBasis (P.piece i)
    have hne (j) : b.coord j ≠ 0 := by
      intro h
      have := LinearMap.congr_fun h (b j)
      simp [Module.Basis.coord_apply] at this
    filter_upwards [ae_all_iff.2 (fun j => linear_chart_ae_ne (b.coord j) (hne j) D t k ht)]
      with u hu
    refine ⟨?_, fun h => hsub i h⟩
    rintro ⟨hDu, hmu, ha⟩
    refine ⟨hDu, hmu, (vertex_coords _ _ _).2 fun j => ?_⟩
    exact lt_of_le_of_ne ((vertex_coords _ _ _).1 ha j) (Ne.symm (hu j hDu))
  have hm (i) : MeasurableSet (O i) :=
    hD.inter ((hct.finCons continuous_id).measurable (open_piece_measurable _))
  have hd : Pairwise fun i j => Disjoint (O i) (O j) := by
    intro i j hij
    exact Set.disjoint_left.2 fun _ hi hj =>
      Set.disjoint_left.1 (P.disjoint_interior hij) hi.2 hj.2
  calc
    _ = ∫ u in ⋃ i, O i, w u := by
      apply setIntegral_congr_set
      filter_upwards [ae_all_iff.2 heq] with u hu
      apply propext
      change (u ∈ D ∧ f u ∈ region P) ↔ u ∈ ⋃ i, O i
      simp only [region, mem_iUnion]
      constructor
      · rintro ⟨hDu, i, hi⟩
        exact ⟨i, (hu i).1 ⟨hDu, hi⟩⟩
      · rintro ⟨i, hi⟩
        exact ⟨((hu i).2 hi).1, i, ((hu i).2 hi).2⟩
    _ = ∑ i, ∫ u in O i, w u := integral_iUnion_fintype hm hd fun i => (hw i).mono_set (hsub i)
    _ = _ := Finset.sum_congr rfl fun i _ => setIntegral_congr_set <|
      (heq i).mono fun _ h => propext h.symm

private theorem radius_cont : Continuous radiusSq := by
  unfold radiusSq
  fun_prop

private theorem radius_nonneg (u : X3) : 0 ≤ radiusSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- In radial coordinates the spherical density is the integrable arcsine weight
times the radial Jacobian. -/
private theorem sphere_density :
    IntegrableOn (fun u => (Real.sqrt (1 - radiusSq u))⁻¹) {u | radiusSq u < 1} := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e := (MeasurableEquiv.toLp 2 X3).symm
  have he : MeasurePreserving e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  have hr (x : E) : radiusSq (e x) = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  rw [← he.integrableOn_comp_preimage e.measurableEmbedding]
  rw [show e ⁻¹' {u | radiusSq u < 1} = Metric.ball (0 : E) 1 by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, hr, Metric.mem_ball, dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]]
  simp only [Function.comp_def, hr]
  apply (integrableOn_fun_norm_addHaar (E := E) volume (f := fun r => (Real.sqrt (1-r^2))⁻¹)).2
  have h := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
    (g := fun r : ℝ => r ^ (Module.finrank ℝ E - 1)) ((continuous_id.pow _).continuousOn)
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioc (-1 : ℝ) 1 := fun _ hx => ⟨by linarith [hx.1], hx.2.le⟩
  simpa only [smul_eq_mul, Real.sqrt_inv] using h.1.mono_set hsub

private theorem lift_norm_sq (t : ℝ) (u : X3) :
    ‖(WithLp.toLp 2 (coordLift t u) : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = t^2 + radiusSq u := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

/-- Replace the time coordinate of each hyperbolic vertex by one. Its Euclidean
norm is then the original time coordinate. The triangle inequality for a
nonnegative combination bounds the sum of its coefficients by one. -/
private theorem hyper_coeff_le (T : Tetrahedron .hyperbolic) (u : X3) (a : Fin 4 → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (he : ∑ i, a i • T.vertex i = coordLift (Real.sqrt (1 + radiusSq u)) u) :
    ∀ i, a i ≤ 1 := by
  let v (i : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 (coordLift 1 (fun j => T.vertex i j.succ))
  have hv (i) : ‖v i‖ = T.vertex i 0 := by
    have h := (T.vertex_mem i).1
    change -(T.vertex i 0 * T.vertex i 0) + ∑ j : Fin 3, T.vertex i j.succ * T.vertex i j.succ = -1 at h
    apply (sq_eq_sq₀ (norm_nonneg _) (T.vertex_mem i).2.le).1
    rw [show ‖v i‖ ^ 2 = _ from lift_norm_sq 1 _]
    simpa [radiusSq, pow_two] using (show 1 * 1 + ∑ j : Fin 3,
      T.vertex i j.succ * T.vertex i j.succ = T.vertex i 0 * T.vertex i 0 by linarith)
  have sumv : ∑ i, a i • v i = WithLp.toLp 2 (coordLift (∑ i, a i) u) := by
    apply WithLp.ofLp_injective
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [v, coordLift, Finset.sum_apply]
    · have hj := congrFun he j.succ
      simpa [v, coordLift, Finset.sum_apply] using hj
  have htri := norm_sum_le (Finset.univ : Finset (Fin 4)) (fun i => a i • v i)
  rw [sumv] at htri
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha _), hv] at htri
  have htime : ∑ i, a i * T.vertex i 0 = Real.sqrt (1 + radiusSq u) := by
    simpa [Finset.sum_apply, coordLift] using congrFun he 0
  rw [htime] at htri
  have hs := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.2 htri
  rw [lift_norm_sq, Real.sq_sqrt (by linarith [radius_nonneg u])] at hs
  have hsum : ∑ i, a i ≤ 1 := by nlinarith
  exact fun i => (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans hsum

private theorem hyper_density (T : Tetrahedron .hyperbolic) :
    IntegrableOn (fun u => (Real.sqrt (1 + radiusSq u))⁻¹)
      {u | coordLift (Real.sqrt (1 + radiusSq u)) u ∈ closedTetrahedron T} := by
  let F (a : Fin 4 → ℝ) : X3 := fun j => (∑ i, a i • T.vertex i) j.succ
  have hF : Continuous F := by unfold F; fun_prop
  have hc : IsCompact (F '' Icc 0 1) := isCompact_Icc.image hF
  have hw : Continuous (fun u => (Real.sqrt (1 + radiusSq u))⁻¹) :=
    (Real.continuous_sqrt.comp (continuous_const.add radius_cont)).inv₀
      (fun u => (Real.sqrt_pos.2 (show 0 < 1 + radiusSq u from by linarith [radius_nonneg u])).ne')
  apply (hw.continuousOn.integrableOn_compact hc).mono_set
  rintro u ⟨_, a, ha, he⟩
  exact ⟨a, ⟨ha, hyper_coeff_le T u a ha he⟩, funext fun j => congrFun he j.succ⟩

theorem OMA.solution : OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1.H1 := by
  intro g P
  cases g with
  | spherical =>
    let D := {u : X3 | radiusSq u < 1}
    let t (u : X3) := Real.sqrt (1 - radiusSq u)
    let w (u : X3) := (t u)⁻¹
    have hm : MeasurableSet D := measurableSet_lt radius_cont.measurable measurable_const
    have hc : Continuous t := Real.continuous_sqrt.comp (continuous_const.sub radius_cont)
    have ht (u) (hu : u ∈ D) : (t u)^2 = 1 + (-1) * radiusSq u := by
      change radiusSq u < 1 at hu
      change (Real.sqrt (1 - radiusSq u)) ^ 2 = _
      rw [Real.sq_sqrt (sub_nonneg.mpr hu.le)]
      ring
    have plus := chart_integral_add P D t w (-1) hm hc ht
      (fun _ => sphere_density.mono_set fun _ h => h.1)
    have minus := chart_integral_add P D (fun u => -t u) w (-1) hm hc.neg
      (fun u hu => by rw [neg_sq, ht u hu])
      (fun _ => sphere_density.mono_set fun _ h => h.1)
    simpa only [geometricVolume, Finset.sum_add_distrib, w, t, D, mem_ofPred_eq] using! congrArg₂ (· + ·) plus minus
  | hyperbolic =>
    let t (u : X3) := Real.sqrt (1 + radiusSq u)
    have hc : Continuous t := Real.continuous_sqrt.comp (continuous_const.add radius_cont)
    have ht (u : X3) (_ : u ∈ (univ : Set X3)) : (t u)^2 = 1 + 1 * radiusSq u := by
      simp [t, Real.sq_sqrt (by linarith [radius_nonneg u] : 0 ≤ 1 + radiusSq u)]
    have h := chart_integral_add P univ t (fun u => (t u)⁻¹) 1 MeasurableSet.univ hc ht
      (fun i => (hyper_density (P.piece i)).mono_set fun _ h => h.2)
    simpa only [mem_univ, true_and, geometricVolume] using h

end
