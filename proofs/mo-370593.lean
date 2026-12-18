import OMAStatements.S_mo_370593

open MvPolynomial OMA.S_mo_370593 Metric
open scoped LinearAlgebra.Projectivization Quaternion Matrix
/- The two standard affine charts of the complex projective line. -/
private abbrev PLine := ℙ ℂ (Fin 2 → ℂ)

private lemma other_ne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide

private lemma index_cases (i j : Fin 2) : j = i ∨ j = i.rev := by
  fin_cases i <;> fin_cases j <;> decide

private def lineVec (i : Fin 2) (z : ℂ) : Fin 2 → ℂ :=
  fun j => if j = i then z else 1

private lemma lineVec_self (i : Fin 2) (z : ℂ) : lineVec i z i = z := by
  simp [lineVec]

private lemma lineVec_other (i : Fin 2) (z : ℂ) : lineVec i z i.rev = 1 := by
  simp [lineVec, other_ne]

private lemma lineVec_ne_zero (i : Fin 2) (z : ℂ) : lineVec i z ≠ 0 := by
  intro h
  have h' := congrFun h i.rev
  simp [lineVec_other] at h'

private noncomputable def linePoint (i : Fin 2) (z : ℂ) : PLine :=
  Projectivization.mk ℂ (lineVec i z) (lineVec_ne_zero i z)

private lemma linePoint_injective (i : Fin 2) : Function.Injective (linePoint i) := by
  intro z w h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h₁ := congrFun hc i.rev
  have h₂ := congrFun hc i
  simp only [Pi.smul_apply, smul_eq_mul, lineVec_other, lineVec_self, mul_one] at h₁ h₂
  simpa [h₁] using h₂.symm

private lemma linePoint_eq_mk (i : Fin 2) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hi : v i.rev ≠ 0) :
    linePoint i (v i / v i.rev) = Projectivization.mk ℂ v hv := by
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨v i.rev, funext fun j => ?_⟩
  rcases index_cases i j with rfl | rfl
  · rw [Pi.smul_apply, smul_eq_mul, lineVec_self]
    field_simp
  · rw [Pi.smul_apply, smul_eq_mul, lineVec_other, mul_one]

private lemma linePoint_eq_mk_iff (i : Fin 2) (z : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    linePoint i z = Projectivization.mk ℂ v hv ↔ v i.rev ≠ 0 ∧ z = v i / v i.rev := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h.symm
    have hc₁ := congrFun hc i.rev
    have hc₂ := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, lineVec_other, lineVec_self, mul_one] at hc₁ hc₂
    have hn : v i.rev ≠ 0 := by
      intro hz
      have : c = 0 := hc₁.trans hz
      exact hv (by rw [← hc, this, zero_smul])
    refine ⟨hn, (eq_div_iff hn).mpr ?_⟩
    rw [← hc₁, mul_comm, hc₂]
  · rintro ⟨hn, rfl⟩
    exact linePoint_eq_mk i v hv hn

private lemma linePoint_cross (i : Fin 2) (z w : ℂ) :
    linePoint i z = linePoint i.rev w ↔ z * w = 1 := by
  change linePoint i z = Projectivization.mk ℂ (lineVec i.rev w) _ ↔ _
  have h₁ : lineVec i.rev w i = 1 := by simp [lineVec, Ne.symm (other_ne i)]
  rw [linePoint_eq_mk_iff, lineVec_self, h₁]
  constructor
  · rintro ⟨hw, h⟩
    exact (eq_div_iff hw).mp h
  · intro h
    have hw : w ≠ 0 := by rintro rfl; simp at h
    exact ⟨hw, (eq_div_iff hw).mpr h⟩

private noncomputable def lineCoord (z : ℂ) : (zeroLocus ℂ (⊥ : Ideal (MvPolynomial (Fin 1) ℂ))) :=
  ⟨fun _ => z, by simp⟩

private noncomputable abbrev lineChart (i : Fin 2) : AffineChart ℂ PLine where
  dim := 1
  ideal := ⊥
  place :=
    ⟨fun z => linePoint i (z.val 0), fun x y h => Subtype.ext <|
      funext fun j => by
        fin_cases j
        exact linePoint_injective i h⟩

private lemma lineChart_cover (x : PLine) : ∃ i, x ∈ Set.range (lineChart i).place := by
  induction x using Projectivization.ind with
  | h v hv =>
    have hex : ∃ j : Fin 2, v j ≠ 0 := by
      by_contra! hh
      exact hv (funext hh)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j.rev, lineCoord (v j.rev / v j), ?_⟩
    have h : v j.rev.rev ≠ 0 := by simpa only [Fin.rev_rev] using hj
    change linePoint j.rev (v j.rev / v j) = _
    simpa only [Fin.rev_rev] using linePoint_eq_mk j.rev v hv h

private lemma lineChart_transition (i j : Fin 2) (p : (lineChart i).param.Points)
    (hp : (lineChart i).param.place p ∈ Set.range (lineChart j).place) :
    (lineChart i).param.HasFormula (lineChart j).param id p := by
  rcases index_cases i j with rfl | rfl
  · refine ⟨1, MvPolynomial.X, by simp, ?_⟩
    intro q _
    exact ⟨q, rfl, by simp [AffineChart.param, MvPolynomial.eval_X]⟩
  · obtain ⟨w, hw⟩ := hp
    have hp' : p.val 0 ≠ 0 := by
      have hm := (linePoint_cross i (p.val 0) (w.val 0)).mp hw.symm
      intro h
      simp [h] at hm
    refine ⟨MvPolynomial.X 0, fun _ => 1, by simpa [AffineChart.param] using hp', ?_⟩
    intro q hq
    have hq' : q.val 0 ≠ 0 := by simpa [AffineChart.param] using hq
    refine ⟨lineCoord (1 / q.val 0), ?_, by simp [AffineChart.param, lineCoord]⟩
    change linePoint i.rev (1 / q.val 0) = linePoint i (q.val 0)
    exact (linePoint_cross i _ _).mpr (by field_simp) |>.symm

private noncomputable abbrev lineAtlas : Atlas ℂ PLine :=
  ⟨2, lineChart, lineChart_cover, lineChart_transition⟩

private lemma line_nonsingular : lineAtlas.IsNonsingular := by
  intro i p
  refine ⟨1, 0, Fin.elim0, by simp, ?_, linearIndependent_empty_type⟩
  intro z _
  simp [lineAtlas, lineChart, Set.mem_univ]

private lemma line_separated : lineAtlas.IsSeparated := by
  intro i j
  change ∃ s : Set (MvPolynomial (Fin 1 ⊕ Fin 1) ℂ), _
  rcases index_cases i j with rfl | rfl
  · refine ⟨{MvPolynomial.X (.inl 0) - MvPolynomial.X (.inr 0)}, ?_⟩
    intro p q
    simp only [Set.mem_singleton_iff, forall_eq, map_sub, eval_X, Sum.elim_inl, Sum.elim_inr,
      sub_eq_zero]
    change linePoint j (p.val 0) = linePoint j (q.val 0) ↔ _
    exact (linePoint_injective j).eq_iff
  · refine ⟨{MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 0) - 1}, ?_⟩
    intro p q
    simp only [Set.mem_singleton_iff, forall_eq, map_sub, map_mul, map_one, eval_X,
      Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
    exact linePoint_cross i (p.val 0) (q.val 0)
/- A global regular function is entire in both charts and bounded by the images of two disks. -/
private lemma diff_eval_line {σ : Type} (p : MvPolynomial σ ℂ) (v : σ → ℂ → ℂ)
    (hv : ∀ i, Differentiable ℂ (v i)) :
    Differentiable ℂ (fun z => MvPolynomial.eval (fun i => v i z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C] using differentiable_const (c := c)
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X] using hp.fun_mul (hv i)

private lemma eq_inverse_chart (i : Fin 2) {z : ℂ} (hz : z ≠ 0) :
    linePoint i z = linePoint i.rev z⁻¹ :=
  (linePoint_cross i _ _).mpr (mul_inv_cancel₀ hz)

private lemma chart_fun_constant (f : PLine → ℂ)
    (hf : ∀ i, Differentiable ℂ (f ∘ linePoint i)) (i : Fin 2) (z : ℂ) :
    f (linePoint i z) = f (linePoint i 1) := by
  apply (hf i).apply_eq_apply_of_bounded _ z 1
  have hb (j : Fin 2) :
      IsCompact ((f ∘ linePoint j) '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall 0 1).image (hf j).continuous
  apply ((hb i).union (hb i.rev)).isBounded.subset
  rintro _ ⟨w, rfl⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact Or.inl ⟨w, by simpa [mem_closedBall, dist_zero_right] using hw, rfl⟩
  · have hn : w ≠ 0 := by rintro rfl; simp at hw
    right
    refine ⟨w⁻¹, ?_, congrArg f (eq_inverse_chart i hn).symm⟩
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hn
    simp only [mem_closedBall, dist_zero_right, norm_inv]
    rw [inv_le_comm₀ hpos zero_lt_one, inv_one]
    exact le_of_lt (lt_of_not_ge hw)

private lemma line_global_fun_constant (f : PLine → ℂ)
    (hf : ∀ i, Differentiable ℂ (f ∘ linePoint i)) (x y : PLine) :
    f x = f y := by
  obtain ⟨i, z, rfl⟩ := lineChart_cover x
  obtain ⟨j, w, rfl⟩ := lineChart_cover y
  change f (linePoint i (z.val 0)) = f (linePoint j (w.val 0))
  rw [chart_fun_constant f hf i, chart_fun_constant f hf j]
  rcases index_cases i j with rfl | rfl
  · rfl
  · exact congrArg f ((linePoint_cross i 1 1).mpr (by simp))

private lemma affine_coordinates_differentiable (B : AffineChart ℂ PLine)
    (hB : ∀ i (p : (lineAtlas.chart i).param.Points),
      (lineAtlas.chart i).param.place p ∈ (Set.univ : Set PLine) →
        (lineAtlas.chart i).param.HasFormula B.param id p)
    (e : PLine → B.param.Points) (he : ∀ x, B.place (e x) = x)
    (j : Fin B.dim) (i : Fin 2) :
    Differentiable ℂ ((fun x => (e x).val j) ∘ linePoint i) := by
  intro z
  obtain ⟨d, n, hden, hex⟩ := hB i (lineCoord z) (Set.mem_univ _)
  let D (w : ℂ) := eval (fun _ => w) d
  let N (w : ℂ) := eval (fun _ => w) (n j)
  have hD : Differentiable ℂ D := diff_eval_line d _ fun _ => differentiable_id
  have hN : Differentiable ℂ N := diff_eval_line (n j) _ fun _ => differentiable_id
  have hd : D z ≠ 0 := hden
  apply ((hN z).div (hD z) hd).congr_of_eventuallyEq
  filter_upwards [hD.continuous.continuousAt.eventually_ne hd] with w hw
  obtain ⟨t, ht, htj⟩ := hex (lineCoord w) hw
  have htt : t = e (linePoint i w) := B.place.injective (ht.trans (he _).symm)
  change (e (linePoint i w)).val j = N w / D w
  rw [← htt]
  exact htj j

private lemma line_not_affine : ¬ lineAtlas.IsAffine Set.univ := by
  rintro ⟨B, hr, _, hB⟩
  have hSurj : Function.Surjective B.place := by
    intro x
    change x ∈ Set.range B.place
    rw [hr]
    exact Set.mem_univ x
  let e : PLine → B.param.Points := fun x => (hSurj x).choose
  have he : ∀ x, B.place (e x) = x := fun x => (hSurj x).choose_spec
  have hs : ∀ x y : PLine, x = y := by
    intro x y
    have hxy : e x = e y := Subtype.ext (funext fun j =>
      line_global_fun_constant (fun t => (e t).val j)
        (affine_coordinates_differentiable B hB e he j) x y)
    rw [← he x, ← he y, hxy]
  exact zero_ne_one (linePoint_injective 0 (hs (linePoint 0 0) (linePoint 0 1)))

/- Unit quaternions form a compact connected real algebraic group on the unit sphere. -/
private noncomputable abbrev UnitQuaternion := unitary ℍ

private lemma unitary_iff_normSq (q : ℍ) : q ∈ unitary ℍ ↔ Quaternion.normSq q = 1 := by
  simp only [Unitary.mem_iff, Quaternion.self_mul_star, Quaternion.star_mul_self, and_self]
  constructor
  · exact fun h => congrArg QuaternionAlgebra.re h
  · exact fun h => by rw [h]; rfl

private lemma unitary_iff_norm (q : ℍ) : q ∈ unitary ℍ ↔ ‖q‖ = 1 := by
  rw [unitary_iff_normSq, Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h
    exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).mp (by simpa using h)
  · rintro h
    simp [h]

private lemma quaternions_sphere : (unitary ℍ : Set ℍ) = sphere 0 1 := by
  ext q
  simp [unitary_iff_norm]

private noncomputable instance : CompactSpace UnitQuaternion := by
  apply isCompact_iff_compactSpace.mp
  rw [quaternions_sphere]
  exact isCompact_sphere _ _

private noncomputable instance : ConnectedSpace UnitQuaternion := by
  apply isConnected_iff_connectedSpace.mp
  rw [quaternions_sphere]
  have : FiniteDimensional ℝ ℍ :=
    Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.finiteDimensional
  have hd : Module.finrank ℝ ℍ = 4 := by
    rw [Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq,
      finrank_euclideanSpace_fin]
  apply isConnected_sphere _ 0 zero_le_one
  rw [← Module.finrank_eq_rank, hd]
  norm_num

private noncomputable def spherePoly : MvPolynomial (Fin 4) ℝ :=
  ∑ i, MvPolynomial.X i ^ 2 - 1

private abbrev SpherePoints := zeroLocus ℝ (Ideal.span {spherePoly})

private lemma sphere_mem (v : Fin 4 → ℝ) :
    v ∈ SpherePoints ↔ Quaternion.normSq ((Quaternion.equivTuple ℝ).symm v) = 1 := by
  rw [show SpherePoints = zeroLocus ℝ (Ideal.span {spherePoly}) from rfl, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, aeval_eq_eval, spherePoly,
    map_sub, map_add, map_pow, map_one, eval_X, sub_eq_zero, Fin.sum_univ_four,
    Quaternion.normSq_def']
  rfl

private noncomputable def quatEquiv : SpherePoints ≃ UnitQuaternion :=
  (Quaternion.equivTuple ℝ).symm.subtypeEquiv fun v =>
    (sphere_mem v).trans (unitary_iff_normSq _).symm

private noncomputable abbrev quatChart : AffineChart ℝ UnitQuaternion where
  dim := 4
  ideal := Ideal.span {spherePoly}
  place := quatEquiv.toEmbedding

private lemma quatChart_id (p : quatChart.param.Points) :
    quatChart.param.HasFormula quatChart.param id p := by
  refine ⟨1, MvPolynomial.X, by simp, ?_⟩
  intro q _
  exact ⟨q, rfl, by simp [MvPolynomial.eval_X]⟩

private noncomputable abbrev quatAtlas : Atlas ℝ UnitQuaternion where
  size := 1
  chart _ := quatChart
  cover x := ⟨0, quatEquiv.surjective x⟩
  transition _ _ p _ := quatChart_id p

private lemma quat_chart_open : Topology.IsOpenEmbedding quatChart.place := by
  apply Topology.IsEmbedding.isOpenEmbedding_of_surjective _ quatEquiv.surjective
  let e := Quaternion.linearIsometryEquivTuple.toHomeomorph.trans
    (PiLp.homeomorph 2 fun _ : Fin 4 => ℝ)
  have hm : ∀ v : (Fin 4 → ℝ), v ∈ SpherePoints ↔ e.symm v ∈ unitary ℍ := by
    intro v
    exact (sphere_mem v).trans (unitary_iff_normSq _).symm
  let h := e.symm.subtype hm
  exact h.isEmbedding

private lemma quat_nonsingular : quatAtlas.IsNonsingular := by
  intro i p
  refine ⟨1, 1, fun _ => spherePoly, by simp, ?_, ?_⟩
  · intro z _
    rw [show quatChart.ideal = Ideal.span {spherePoly} from rfl, zeroLocus_span]
    simp
  · rw [linearIndependent_unique_iff]
    intro hz
    have hv : ∀ j : Fin 4, p.val j = 0 := by
      intro j
      have hj : eval p.val (pderiv j spherePoly) = 0 := congrFun hz j
      have hder : eval p.val (pderiv j spherePoly) = 2 * p.val j := by
        unfold spherePoly
        rw [map_sub, pderiv_one, sub_zero, map_sum, map_sum, Finset.sum_eq_single j]
        · simp [MvPolynomial.eval_X]
        · intro b _ hb
          simp [hb]
        · simp
      rw [hder] at hj
      exact (mul_eq_zero.mp hj).resolve_left (by norm_num)
    have hp := (sphere_mem p.val).mp p.prop
    rw [Quaternion.normSq_def'] at hp
    change p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 + p.val 3 ^ 2 = 1 at hp
    simp [hv] at hp

private lemma quat_inverse_regular : quatAtlas.IsRegularMap quatAtlas (fun g => g⁻¹) := by
  intro _ p
  refine ⟨0, 1, fun j => if j = 0 then MvPolynomial.X j else -MvPolynomial.X j,
    by simp, ?_⟩
  intro q _
  refine ⟨quatEquiv.symm ((quatEquiv q)⁻¹), quatEquiv.apply_symm_apply _, ?_⟩
  intro j
  change Quaternion.equivTuple ℝ (star ((quatEquiv q).val)) j =
    eval q.val (if j = 0 then MvPolynomial.X j else -MvPolynomial.X j) / eval q.val 1
  fin_cases j <;> simp [Quaternion.equivTuple_apply, MvPolynomial.eval_X] <;> rfl

private noncomputable def quatOfCoords {R : Type} [CommRing R] (t : Fin 4 → R) : Quaternion R :=
  ⟨t 0, t 1, t 2, t 3⟩

private lemma quat_product_regular :
    ∀ i j (p : ((quatAtlas.chart i).param.prod (quatAtlas.chart j).param).Points),
      ∃ l, ((quatAtlas.chart i).param.prod (quatAtlas.chart j).param).HasFormula
        (quatAtlas.chart l).param (fun g => g.1 * g.2) p := by
  intro _ _ p
  let a : Quaternion (MvPolynomial (Fin 4 ⊕ Fin 4) ℝ) :=
    quatOfCoords (MvPolynomial.X ∘ Sum.inl)
  let b : Quaternion (MvPolynomial (Fin 4 ⊕ Fin 4) ℝ) :=
    quatOfCoords (MvPolynomial.X ∘ Sum.inr)
  refine ⟨0, 1, Quaternion.equivTuple _ (a * b), by simp, ?_⟩
  intro q _
  refine ⟨quatEquiv.symm (quatEquiv q.1 * quatEquiv q.2), quatEquiv.apply_symm_apply _, ?_⟩
  intro l
  let v : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim q.1.val q.2.val
  change Quaternion.equivTuple ℝ ((quatEquiv q.1).val * (quatEquiv q.2).val) l =
    eval v (Quaternion.equivTuple _ (a * b) l) / eval v 1
  fin_cases l <;>
    simp only [Quaternion.equivTuple_apply, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [a, b, v, quatOfCoords, MvPolynomial.eval_X] <;> rfl

private lemma quat_separated : quatAtlas.IsSeparated := by
  intro i j
  let coordDiff (l : Fin 4) : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ :=
    MvPolynomial.X (.inl l) - MvPolynomial.X (.inr l)
  refine ⟨Set.range coordDiff, ?_⟩
  intro p q
  simp only [Set.forall_mem_range, coordDiff, map_sub, eval_X, Sum.elim_inl, Sum.elim_inr,
    sub_eq_zero]
  change quatEquiv p = quatEquiv q ↔ ∀ l : Fin 4, p.val l = q.val l
  exact ⟨fun h l => congrFun (congrArg Subtype.val (quatEquiv.injective h)) l,
    fun h => congrArg quatEquiv (Subtype.ext (funext h))⟩

private lemma quat_group : quatAtlas.IsRealAlgebraicGroup :=
  ⟨quat_separated, quat_nonsingular, fun _ => quat_chart_open, quat_inverse_regular,
    quat_product_regular⟩
/- The standard two-dimensional complex matrix representation of the quaternions. -/
private noncomputable def quatEntries (q : ℍ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩;
     ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

private noncomputable def quatMatrices : ℍ →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := quatEntries
  map_one' := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [quatEntries, Quaternion.re_one, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one]
  map_mul' a b := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [quatEntries, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re,
        Complex.mul_im] <;> ring

private noncomputable def quatGL : UnitQuaternion →* GL (Fin 2) ℂ :=
  (Units.map quatMatrices).comp Unitary.toUnits

private noncomputable abbrev quatAction : MulAction UnitQuaternion PLine :=
  MulAction.compHom PLine quatGL

noncomputable local instance : MulAction UnitQuaternion PLine := quatAction

private noncomputable def actedVec (g : UnitQuaternion) (i : Fin 2) (z : ℂ) : Fin 2 → ℂ :=
  quatGL g • lineVec i z

private lemma actedVec_ne (g : UnitQuaternion) (i : Fin 2) (z : ℂ) :
    actedVec g i z ≠ 0 :=
  (smul_ne_zero_iff_ne _).mpr (lineVec_ne_zero _ _)

private lemma actedVec_entry (g : UnitQuaternion) (i j : Fin 2) (z : ℂ) :
    actedVec g i z j = quatEntries g.val j i * z + quatEntries g.val j i.rev := by
  change (quatEntries g.val *ᵥ lineVec i z) j = _
  rw [Matrix.mulVec_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> simp [lineVec] <;> ring

private lemma acted_at (g : UnitQuaternion) (i : Fin 2) (z : ℂ) :
    g • linePoint i z = Projectivization.mk ℂ (actedVec g i z) (actedVec_ne g i z) :=
  Projectivization.smul_mk (quatGL g) (lineVec_ne_zero i z)

private lemma exists_nonzero_coordinate (v : Fin 2 → ℂ) (h : v ≠ 0) :
    ∃ j : Fin 2, v j.rev ≠ 0 := by
  by_contra! hz
  apply h
  funext j
  change v j = 0
  simpa only [Fin.rev_rev] using hz j.rev

private lemma each_translation_regular (g : UnitQuaternion) :
    lineAtlas.IsRegularMap lineAtlas (fun z => g • z) := by
  intro i p
  let e (j : Fin 2) : MvPolynomial (Fin 1) ℂ :=
    C (quatEntries g.val j i) * MvPolynomial.X 0 + C (quatEntries g.val j i.rev)
  have he (q : (lineChart i).param.Points) (j : Fin 2) :
      eval q.val (e j) = actedVec g i (q.val 0) j := by
    rw [actedVec_entry]
    simp [e, MvPolynomial.eval_X]
  obtain ⟨j, hj⟩ := exists_nonzero_coordinate _ (actedVec_ne g i (p.val 0))
  refine ⟨j, e j.rev, fun _ => e j, ?_, ?_⟩
  · rwa [he]
  · intro q hq
    have hq' : actedVec g i (q.val 0) j.rev ≠ 0 := by
      simpa only [he] using hq
    refine ⟨lineCoord (actedVec g i (q.val 0) j / actedVec g i (q.val 0) j.rev), ?_, ?_⟩
    · change linePoint j _ = g • linePoint i (q.val 0)
      rw [acted_at]
      exact linePoint_eq_mk _ _ _ hq'
    · intro l
      change _ = eval q.val (e j) / eval q.val (e j.rev)
      rw [he, he]
      rfl

private structure ComplexPolys (σ : Type) where
  re : MvPolynomial σ ℝ
  im : MvPolynomial σ ℝ

namespace ComplexPolys

private noncomputable def eval {σ : Type} (z : ComplexPolys σ) (v : σ → ℝ) : ℂ :=
  ⟨MvPolynomial.eval v z.re, MvPolynomial.eval v z.im⟩

private noncomputable def add {σ : Type} (z w : ComplexPolys σ) : ComplexPolys σ :=
  ⟨z.re + w.re, z.im + w.im⟩

private noncomputable def mul {σ : Type} (z w : ComplexPolys σ) : ComplexPolys σ :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

private lemma eval_add {σ : Type} (z w : ComplexPolys σ) (v : σ → ℝ) :
    (z.add w).eval v = z.eval v + w.eval v := by
  apply Complex.ext <;> simp [add, eval]

private lemma eval_mul {σ : Type} (z w : ComplexPolys σ) (v : σ → ℝ) :
    (z.mul w).eval v = z.eval v * w.eval v := by
  apply Complex.ext <;> simp [mul, eval, Complex.mul_re, Complex.mul_im]

private noncomputable def denominator {σ : Type} (z : ComplexPolys σ) : MvPolynomial σ ℝ :=
  z.re * z.re + z.im * z.im

private lemma eval_denominator {σ : Type} (z : ComplexPolys σ) (v : σ → ℝ) :
    MvPolynomial.eval v z.denominator = Complex.normSq (z.eval v) := by
  simp [denominator, eval, Complex.normSq_apply]

private noncomputable def numerator {σ : Type} (z w : ComplexPolys σ)
    (i : Fin 1 ⊕ Fin 1) : MvPolynomial σ ℝ :=
  Sum.elim (fun _ => z.re * w.re + z.im * w.im) (fun _ => z.im * w.re - z.re * w.im) i

private lemma eval_div_coords {σ : Type} (z w : ComplexPolys σ) (v : σ → ℝ)
    (i : Fin 1 ⊕ Fin 1) :
    Sum.elim (fun _ => (z.eval v / w.eval v).re) (fun _ => (z.eval v / w.eval v).im) i =
      MvPolynomial.eval v (z.numerator w i) / MvPolynomial.eval v w.denominator := by
  cases i <;>
    simp [numerator, eval_denominator, Complex.div_re, Complex.div_im, ← add_div, ← sub_div, eval]

end ComplexPolys

private abbrev ActionIndex := Fin 4 ⊕ (Fin 1 ⊕ Fin 1)

private noncomputable def entriesPolys : Fin 2 → Fin 2 → ComplexPolys ActionIndex :=
  let r (j : Fin 4) : MvPolynomial ActionIndex ℝ := MvPolynomial.X (.inl j)
  !![⟨r 0, r 1⟩, ⟨r 2, r 3⟩; ⟨-r 2, r 3⟩, ⟨r 0, -r 1⟩]

private noncomputable def actedPolys (i j : Fin 2) : ComplexPolys ActionIndex :=
  let z : ComplexPolys ActionIndex :=
    ⟨MvPolynomial.X (.inr (.inl 0)), MvPolynomial.X (.inr (.inr 0))⟩
  ((entriesPolys j i).mul z).add (entriesPolys j i.rev)

private lemma actedPolys_eval (i j : Fin 2)
    (p : (quatChart.param.prod (lineChart i).param.real).Points) :
    (actedPolys i j).eval ((quatChart.param.prod (lineChart i).param.real).coords p) =
      actedVec (quatEquiv p.1) i (p.2.val 0) j := by
  rw [actedVec_entry]
  simp only [actedPolys, ComplexPolys.eval_add, ComplexPolys.eval_mul]
  have h (l m : Fin 2) :
      (entriesPolys l m).eval ((quatChart.param.prod (lineChart i).param.real).coords p) =
        quatEntries (quatEquiv p.1).val l m := by
    fin_cases l <;> fin_cases m <;>
      simp [ComplexPolys.eval, entriesPolys, Param.real, quatEntries, quatEquiv,
        Quaternion.equivTuple, QuaternionAlgebra.equivTuple, MvPolynomial.eval_X] <;>
      exact ⟨rfl, rfl⟩
  rw [h, h]
  congr 1
  apply Complex.ext <;>
    simp [ComplexPolys.eval, Param.real, MvPolynomial.eval_X]

private lemma joint_action_regular :
    quatAtlas.IsRealRegularAction lineAtlas (fun p => p.1 • p.2) := by
  intro _ i p
  obtain ⟨j, hj⟩ := exists_nonzero_coordinate _
    (actedVec_ne (quatEquiv p.1) i (p.2.val 0))
  let n := actedPolys i j
  let d := actedPolys i j.rev
  have denomValue (q : (quatChart.param.prod (lineChart i).param.real).Points) :
      eval ((quatChart.param.prod (lineChart i).param.real).coords q) d.denominator =
        Complex.normSq (actedVec (quatEquiv q.1) i (q.2.val 0) j.rev) :=
    (ComplexPolys.eval_denominator d _).trans
      (congrArg Complex.normSq (actedPolys_eval i j.rev q))
  refine ⟨j, d.denominator, n.numerator d, ?_, ?_⟩
  · exact fun h => hj (Complex.normSq_eq_zero.mp ((denomValue p).symm.trans h))
  · intro q hq
    have hqn := fun h => hq ((denomValue q).trans h)
    have hq' : actedVec (quatEquiv q.1) i (q.2.val 0) j.rev ≠ 0 :=
      mt Complex.normSq_eq_zero.mpr hqn
    let z := actedVec (quatEquiv q.1) i (q.2.val 0) j /
      actedVec (quatEquiv q.1) i (q.2.val 0) j.rev
    refine ⟨lineCoord z, ?_, ?_⟩
    · change linePoint j z = quatEquiv q.1 • linePoint i (q.2.val 0)
      rw [acted_at]
      exact linePoint_eq_mk _ _ _ hq'
    · intro l
      change Sum.elim (fun _ => z.re) (fun _ => z.im) l = _
      have hz : z = n.eval ((quatChart.param.prod (lineChart i).param.real).coords q) /
          d.eval ((quatChart.param.prod (lineChart i).param.real).coords q) :=
        (congrArg₂ HDiv.hDiv (actedPolys_eval i j q) (actedPolys_eval i j.rev q)).symm
      rw [hz]
      exact ComplexPolys.eval_div_coords n d _ l

private lemma quat_orbit (x : PLine) : ∃ g : UnitQuaternion, g • linePoint 1 0 = x := by
  induction x using Projectivization.ind with
  | h v hv =>
    let s := Complex.normSq (v 0) + Complex.normSq (v 1)
    have hpos : 0 < s := by
      have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! h
        apply hv
        ext j
        fin_cases j <;> simp [h]
      rcases hn with h | h
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)
    let t : ℝ := Real.sqrt s
    have ht : t ^ 2 = s := Real.sq_sqrt hpos.le
    let a := v 0 / (t : ℂ)
    let b := v 1 / (t : ℂ)
    let q : ℍ := ⟨a.re, a.im, -b.re, b.im⟩
    have hnq : Quaternion.normSq q = 1 := by
      rw [Quaternion.normSq_def']
      change a.re ^ 2 + a.im ^ 2 + (-b.re) ^ 2 + b.im ^ 2 = 1
      have hna : Complex.normSq a + Complex.normSq b = 1 := by
        simp only [a, b, Complex.normSq_div, ← add_div, Complex.normSq_ofReal, ← sq, ht]
        exact div_self hpos.ne'
      simp only [Complex.normSq_apply, ← sq] at hna
      linarith only [hna]
    let g : UnitQuaternion := ⟨q, (unitary_iff_normSq q).mpr hnq⟩
    refine ⟨g, ?_⟩
    rw [acted_at]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨(t : ℂ)⁻¹, funext fun j => ?_⟩
    rw [actedVec_entry, mul_zero, zero_add]
    change (t : ℂ)⁻¹ * v j = quatEntries q j 0
    fin_cases j <;> apply Complex.ext <;>
      simp [quatEntries, q, a, b, div_eq_inv_mul, mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370593.main) := by
  intro h
  obtain ⟨U, hpoint, _, haff, hinv⟩ :=
    h PLine UnitQuaternion lineAtlas quatAtlas quatAction line_separated line_nonsingular
      quat_group joint_action_regular each_translation_regular (linePoint 1 0)
  have hU : U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨g, hg⟩ := quat_orbit x
    rw [← hg]
    exact hinv g _ hpoint
  exact line_not_affine (hU ▸ haff)
