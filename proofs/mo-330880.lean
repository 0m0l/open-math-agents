import OMAStatements.S_mo_330880
import Mathlib

open OMA.S_mo_330880 Filter Set Metric
open scoped Topology RealInnerProductSpace ComplexConjugate

noncomputable section

set_option maxHeartbeats 1200000 in
private theorem frame_inj (A : ℂ →L[ℝ] Space) (h : cross (A 1) (A Complex.I) ≠ 0) :
    Function.Injective A := by
  have hc : crossProduct (WithLp.ofLp (A 1)) (WithLp.ofLp (A Complex.I)) ≠ 0 := by
    intro e
    apply h
    simp [cross, e]
  intro a b hab
  let z := a - b
  have hz : z.re • A 1 + z.im • A Complex.I = 0 := by
    rw [← map_smul, ← map_smul, ← map_add,
      show z.re • (1 : ℂ) + z.im • Complex.I = z by
        simp [Complex.real_smul]]
    exact (map_sub A a b).trans (sub_eq_zero.mpr hab)
  have hz' := congrArg WithLp.ofLp hz
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero] at hz'
  obtain ⟨hr, hi⟩ := LinearIndependent.pair_iff.mp
    (crossProduct_ne_zero_iff_linearIndependent.mp hc) z.re z.im hz'
  exact sub_eq_zero.mp (Complex.ext hr hi : z = 0)

-- A chart transition differentiates to a factorization of the two plaque maps.
private theorem plane_le (F : BallFoliation) (i j x : Ball)
    (hi : x ∈ (F.chart i).coord.source) (hj : x ∈ (F.chart j).coord.source) :
    ((F.chart i).tangent x).range ≤ ((F.chart j).tangent x).range := by
  let e := (F.chart i).coord
  let d := (F.chart j).coord
  let a := (e x).1
  let p := fun z : ℂ => e.symm (z, (e x).2)
  let g := fun z : ℂ => (d (p z)).1
  let q := fun z : ℂ => (d.symm (z, (d x).2) : Space)
  have hp : p a = x := e.left_inv hi
  have hg : DifferentiableAt ℝ g a := (F.change_holomorphic i j x hi hj).restrictScalars ℝ
  have hq : HasFDerivAt q ((F.chart j).tangent x) (g a) := by
    rw [show g a = (d x).1 by simp only [g, hp]]
    exact (F.chart j).tangent_spec x hj
  have hp' : ContinuousAt p a :=
    (e.continuousAt_symm (e.map_source hi)).comp (f := fun z : ℂ => (z, (e x).2))
      (continuousAt_id.prodMk continuousAt_const)
  have he : (fun z => (p z : Space)) =ᶠ[𝓝 a] q ∘ g := by
    have hmem : ∀ᶠ z in 𝓝 a, p z ∈ d.source :=
      hp'.eventually_mem (d.open_source.mem_nhds (by rw [hp]; exact hj))
    filter_upwards [hmem, F.change_transverse i j x hi hj] with z hz ht
    change (p z : Space) = (d.symm ((d (p z)).1, (d x).2) : Space)
    change (d (p z)).2 = (d x).2 at ht
    rw [← ht, Prod.mk.eta, d.left_inv hz]
  have ee := ((F.chart i).tangent_spec x hi).unique
    ((hq.comp a hg.hasFDerivAt).congr_of_eventuallyEq he)
  rw [ee]
  rintro _ ⟨z, rfl⟩
  exact ⟨fderiv ℝ g a z, rfl⟩

private def plane (F : BallFoliation) (x : Ball) : Submodule ℝ Space :=
  ((F.chart x).tangent x).range

open ContinuousLinearMap in
private theorem gram_inv (A : ℂ →L[ℝ] Space) (ha : Function.Injective A) :
    ((adjoint A).comp A).IsInvertible := by
  let B : ℂ →L[ℝ] ℂ := (adjoint A).comp A
  have h : Function.Injective B.toLinearMap := A.adjoint_comp_self_injective_iff.mpr ha
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp h)), rfl⟩

open ContinuousLinearMap in
private theorem proj_formula (A : ℂ →L[ℝ] Space) (ha : Function.Injective A) :
    A.range.starProjection = A.comp (((adjoint A).comp A).inverse.comp (adjoint A)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨_, rfl⟩
  rintro _ ⟨z, rfl⟩
  change ⟪v - A (((adjoint A).comp A).inverse (adjoint A v)), A z⟫ = 0
  rw [← A.adjoint_inner_left, map_sub]
  have h := (gram_inv A ha).inverse_apply_eq.mp
    (rfl : ((adjoint A).comp A).inverse (adjoint A v) = _)
  rw [comp_apply] at h
  rw [← h, sub_self, inner_zero_left]

open ContinuousLinearMap in
private theorem proj_cont (F : BallFoliation) :
    Continuous fun x => (plane F x).starProjection := by
  rw [continuous_iff_continuousAt]
  intro i
  let A := (F.chart i).tangent
  have ha : ContinuousAt A i := (F.chart i).tangent_cont.continuousAt
    ((F.chart i).coord.open_source.mem_nhds (F.covers i))
  have hb : ContinuousAt (fun x => adjoint (A x)) i := adjoint.continuous.continuousAt.comp ha
  have hc := ((gram_inv (A i) (frame_inj _ ((F.chart i).regular i (F.covers i)))).contDiffAt_map_inverse
    (n := 1)).continuousAt.comp (f := fun x => (adjoint (A x)).comp (A x))
      (hb.clm_comp ha)
  apply (ha.clm_comp (hc.clm_comp hb)).congr_of_eventuallyEq
  filter_upwards [(F.chart i).coord.open_source.mem_nhds (F.covers i)] with x hx
  have h : plane F x = (A x).range :=
    le_antisymm (plane_le F x i x (F.covers x) hx) (plane_le F i x x hx (F.covers x))
  rw [h]
  exact proj_formula (A x) (frame_inj _ ((F.chart i).regular x hx))

private theorem tangent_boundary (F : BallFoliation) (x : Ball) (hx : ‖(x : Space)‖ = 1)
    (v : Space) (hv : v ∈ plane F x) : ⟪(x : Space), v⟫ = 0 := by
  obtain ⟨z, rfl⟩ := hv
  let e := (F.chart x).coord
  let p := fun w : ℂ => e.symm (w, (e x).2)
  let L := innerSL ℝ (x : Space)
  have hmax : IsLocalMax (fun w => L (p w)) (e x).1 := by
    apply Filter.Eventually.of_forall
    intro w
    change ⟪(x : Space), (p w : Space)⟫ ≤ ⟪(x : Space), (p (e x).1 : Space)⟫
    rw [show p (e x).1 = x from e.left_inv (F.covers x), real_inner_self_eq_norm_sq, hx]
    apply (real_inner_le_norm _ _).trans
    rw [hx, one_mul, one_pow]
    rw [← dist_zero_right]
    exact mem_closedBall.mp (p w).property
  have hh := hmax.hasFDerivAt_eq_zero
    (L.hasFDerivAt.comp _ ((F.chart x).tangent_spec x (F.covers x)))
  exact DFunLike.congr_fun hh z

private def radial (t : unitInterval) (x : Ball) : Ball :=
  ⟨t.val • (x : Space), by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg t.property.1]
    exact mul_le_one₀ t.property.2 (norm_nonneg _) (by
      simpa only [mem_closedBall, dist_zero_right] using x.property)⟩

-- Transport a nonzero field by projection. Compactness gives a single time step
-- that works simultaneously over the ball, in either direction.
private theorem field_exists (F : BallFoliation) :
    ∃ v : Ball → Space, Continuous v ∧ ∀ x, v x ≠ 0 ∧ v x ∈ plane F x := by
  let P := fun t x => (plane F (radial t x)).starProjection
  have hp : Continuous (fun p : unitInterval × Ball => P p.1 p.2) := by
    apply (proj_cont F).comp (f := fun p : unitInterval × Ball => radial p.1 p.2)
    unfold radial
    fun_prop
  let S : Set unitInterval := {t | ∃ v : Ball → Space, Continuous v ∧
    ∀ x, v x ≠ 0 ∧ v x ∈ plane F (radial t x)}
  have step (t s : unitInterval) (h : ∀ x, dist (P t x) (P s x) < 1)
      (ht : t ∈ S) : s ∈ S := by
    obtain ⟨v, hv, hn⟩ := ht
    refine ⟨fun x => P s x (v x), (hp.comp (continuous_const.prodMk continuous_id)).clm_apply hv,
      fun x => ⟨?_, Submodule.starProjection_apply_mem _ _⟩⟩
    intro he
    have ht' : P t x (v x) = v x := Submodule.starProjection_eq_self_iff.mpr (hn x).2
    have hl := (P t x - P s x).le_opNorm (v x)
    change P s x (v x) = 0 at he
    rw [sub_apply, ht', he, sub_zero, ← dist_eq_norm] at hl
    exact (not_lt_of_ge hl) (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (h x) (norm_pos_iff.mpr (hn x).1))
  have loc (t : unitInterval) : ∀ᶠ s in 𝓝 t, t ∈ S ↔ s ∈ S := by
    have near : ∀ᶠ s in 𝓝 t, ∀ x ∈ (univ : Set Ball), dist (P t x) (P s x) < 1 := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hc : Continuous (fun p : unitInterval × Ball => dist (P t p.2) (P p.1 p.2)) :=
        (hp.comp (continuous_const.prodMk continuous_snd)).dist hp
      exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [near] with s hs
    exact ⟨step t s (fun x => hs x trivial), step s t (fun x => by rw [dist_comm]; exact hs x trivial)⟩
  have hcl : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      exact fun t ht => (loc t).mono fun _ h => mt h.mpr ht
    · rw [isOpen_iff_mem_nhds]
      exact fun t ht => (loc t).mono fun _ h => h.mp ht
  let o : Ball := ⟨0, by simp⟩
  let A := (F.chart o).tangent o
  have hz : (0 : unitInterval) ∈ S := by
    refine ⟨fun _ => A 1, continuous_const, fun x => ⟨?_, ?_⟩⟩
    · exact fun e => one_ne_zero (frame_inj A ((F.chart o).regular o (F.covers o))
        (e.trans (map_zero A).symm))
    · rw [show radial 0 x = o by ext; simp [radial, o]]
      exact ⟨1, rfl⟩
  have hone : (1 : unitInterval) ∈ S := by rw [hcl.eq_univ ⟨0, hz⟩]; exact mem_univ _
  obtain ⟨v, hv, hn⟩ := hone
  exact ⟨v, hv, fun x => by simpa [show radial 1 x = x by ext; simp [radial]] using hn x⟩

-- A nonvanishing function on the entire plane cannot wind twice on the unit circle.
private theorem winding (g : ℂ → ℂ) (hg : Continuous g) (hn : ∀ z, g z ≠ 0)
    (he : ∀ z, ‖z‖ = 1 → g z = z ^ 2) : False := by
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g, hg⟩ : C(ℂ, ℂ)) (a₀ := 0) (Complex.exp_log (hn 0)) hn
  let d := fun t : ℝ => L (Complex.exp (t * Complex.I)) - 2 * (t * Complex.I)
  have hexp (t : ℝ) : Complex.exp (d t) = 1 := by
    unfold d
    rw [Complex.exp_sub, show ∀ z, Complex.exp (L z) = g z from congrFun hL,
      he _ (Complex.norm_exp_ofReal_mul_I t), two_mul, Complex.exp_add, sq,
      div_self (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]
  have hd := Complex.isCoveringMap_exp.const_of_comp (g := d) (by unfold d; fun_prop)
    (fun a b => Subtype.ext ((hexp a).trans (hexp b).symm)) (2 * Real.pi) 0
  simp [d, Complex.exp_two_pi_mul_I, Real.pi_ne_zero] at hd

private def point (s : ℝ) (z : ℂ) : Space :=
  WithLp.toLp 2 ![2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2),
    s * (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)]

private theorem point_norm (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : ‖point s z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [point, div_pow, mul_pow, hs]
  field_simp
  have he : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [he]
  ring

private def pole (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : Ball :=
  ⟨point s z, by rw [mem_closedBall, dist_zero_right, point_norm s hs]⟩

private theorem pole_cont (s : ℝ) (hs : s ^ 2 = 1) : Continuous (pole s hs) := by
  unfold pole
  apply Continuous.subtype_mk
  unfold point
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop (disch := intro z; positivity)

private def component (v : Ball → Space) (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : ℂ :=
  let w := v (pole s hs z)
  w 0 + w 1 * Complex.I - s * z * w 2

private theorem component_cont (v : Ball → Space) (hv : Continuous v)
    (s : ℝ) (hs : s ^ 2 = 1) : Continuous (component v s hs) := by
  have hc (i : Fin 3) : Continuous fun z => v (pole s hs z) i :=
    (PiLp.continuous_apply 2 _ i).comp (hv.comp (pole_cont s hs))
  exact ((Complex.continuous_ofReal.comp (hc 0)).add ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)).sub
    ((continuous_const.mul continuous_id).mul (Complex.continuous_ofReal.comp (hc 2)))

set_option maxHeartbeats 600000 in
private theorem component_ne (v : Ball → Space) (hn : ∀ x, v x ≠ 0)
    (ht : ∀ x : Ball, ‖(x : Space)‖ = 1 → ⟪(x : Space), v x⟫ = 0)
    (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : component v s hs z ≠ 0 := by
  let w := v (pole s hs z)
  intro h
  change (w 0 : ℂ) + w 1 * Complex.I - s * z * w 2 = 0 at h
  have ha := congrArg Complex.re h
  have hb := congrArg Complex.im h
  simp [sub_eq_zero] at ha hb
  have hh : ⟪point s z, w⟫ = 0 := ht (pole s hs z) (point_norm s hs z)
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hh
  simp [point] at hh
  rw [ha, hb] at hh
  field_simp at hh
  have he : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz : s * (1 + ‖z‖ ^ 2) * w 2 = 0 := by
    linear_combination hh + 2 * s * w 2 * he
  have hc : w 2 = 0 := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero
    (by intro e; simp [e] at hs) (by positivity))
  apply hn (pole s hs z)
  change w = 0
  ext i
  fin_cases i
  · simpa [hc] using ha
  · simpa [hc] using hb
  · exact hc

set_option maxHeartbeats 600000 in
private theorem equator (v : Ball → Space)
    (ht : ∀ x : Ball, ‖(x : Space)‖ = 1 → ⟪(x : Space), v x⟫ = 0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    -component v 1 (by norm_num) z = z ^ 2 * conj (component v (-1) (by norm_num) z) := by
  let x := pole 1 (by norm_num) z
  have he : pole (-1) (by norm_num) z = x := by
    apply Subtype.ext
    change point (-1) z = point 1 z
    simp [point, hz]
  let w := v x
  have hh : ⟪point 1 z, w⟫ = 0 := ht x (point_norm 1 (by norm_num) z)
  rw [PiLp.inner_apply, Fin.sum_univ_three] at hh
  have hh' : z.re * w 0 + z.im * w 1 = 0 := by
    norm_num [point, hz] at hh
    change w 0 * z.re + w 1 * z.im + w 2 * 0 = 0 at hh
    linear_combination hh
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at h
    nlinarith
  unfold component
  rw [he]
  change -((w 0 : ℂ) + w 1 * Complex.I - (↑(1 : ℝ) : ℂ) * z * w 2) =
    z ^ 2 * conj ((w 0 : ℂ) + w 1 * Complex.I - (↑(-1 : ℝ) : ℂ) * z * w 2)
  apply Complex.ext <;> simp [pow_two]
  · linear_combination -2 * z.re * hh' + (w 0 - z.re * w 2) * hsq
  · linear_combination -2 * z.im * hh' + (w 1 - z.im * w 2) * hsq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330880.main) := by
  rintro ⟨F⟩
  obtain ⟨v, hv, hn⟩ := field_exists F
  have ht := fun x hx => tangent_boundary F x hx (v x) (hn x).2
  have hne := component_ne v (fun x => (hn x).1) ht
  have hd (z : ℂ) : conj (component v (-1) (by norm_num) z) ≠ 0 :=
    map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr (hne _ _ z)
  apply winding (fun z => -component v 1 (by norm_num) z /
    conj (component v (-1) (by norm_num) z))
  · exact (component_cont v hv _ _).neg.div
      (continuous_star.comp (component_cont v hv _ _)) hd
  · exact fun z => div_ne_zero (neg_ne_zero.mpr (hne _ _ z)) (hd z)
  · exact fun z hz => (div_eq_iff (hd z)).mpr (equator v ht z hz)
