import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
# A p-adic subgroup in a torsion-free compact abelian group

We prove character separation by averaging rank-one operators on the regular
representation. Stone-Weierstrass then recovers points from characters of the
discrete dual. To build the required family of points, we use rational and
p-adic additive quotients, testing both with characters into ℚ/ℤ.
-/

noncomputable section
namespace CompactPadic
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

section
variable {K : Type} [CommGroup K] [TopologicalSpace K]

/-- A smoothing operator detects a continuous character even when the
unitary representation itself is discontinuous in operator norm. -/
private theorem detect {A : Type} [CStarAlgebra A] (U : K → A)
    (h1 : U 1 = 1) (hm : ∀ a b, U (a * b) = U a * U b)
    (hs : ∀ a, star (U a) = U a⁻¹) (B : A) (hB : star B = B)
    (hc : ∀ a, U a * B = B * U a) (ht : Continuous fun a => U a * B)
    (x : K) (hx : U x * B ≠ B) :
    ∃ χ : K →* Circle, Continuous χ ∧ χ x ≠ 1 := by
  let s := insert B (Set.range U)
  have comm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro a (rfl | ⟨a, rfl⟩) b (rfl | ⟨b, rfl⟩)
    · rfl
    · exact (hc b).symm
    · exact hc a
    · rw [← hm, ← hm, mul_comm]
  have stable : ∀ a ∈ s, star a ∈ s := by
    rintro a (rfl | ⟨a, rfl⟩)
    · rw [hB]; exact mem_insert _ _
    · rw [hs]; exact mem_insert_of_mem _ (mem_range_self _)
  let D := StarAlgebra.adjoin ℂ s
  have : IsMulCommutative D :=
    StarAlgebra.isMulCommutative_adjoin ℂ comm fun a ha b hb => comm a ha _ (stable b hb)
  let S := D.topologicalClosure
  have hS : IsClosed (S : Set A) := D.isClosed_topologicalClosure
  let _ : CommRing S := D.commRingTopologicalClosure
    (fun a b => IsMulCommutative.is_comm.comm a b)
  let _ : CommCStarAlgebra S := { }
  have sub (a : A) (ha : a ∈ s) : a ∈ S :=
    D.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ s ha)
  let u : K → S := fun a => ⟨U a, sub _ (mem_insert_of_mem _ (mem_range_self a))⟩
  let b : S := ⟨B, sub _ (mem_insert _ _)⟩
  have hne : WeakDual.gelfandTransform ℂ S (u x * b) ≠ WeakDual.gelfandTransform ℂ S b :=
    fun e => hx (congrArg Subtype.val ((gelfandTransform_isometry S).injective e))
  obtain ⟨φ, hφ⟩ := Function.ne_iff.mp (fun e => hne (DFunLike.coe_injective e))
  let L := WeakDual.CharacterSpace.toAlgHom φ
  change L (u x * b) ≠ L b at hφ
  rw [map_mul] at hφ
  have nz : L b ≠ 0 := by intro e; simp [e] at hφ
  have mul (a c : K) : u (a * c) = u a * u c := Subtype.ext (hm _ _)
  have one : u 1 = 1 := Subtype.ext h1
  have unit (a : K) : ‖L (u a)‖ = 1 := by
    have st : star (L (u a)) = L (u a⁻¹) := by
      have e := DFunLike.congr_fun (gelfandTransform_map_star (A := S) (u a)) φ
      change L (star (u a)) = star (L (u a)) at e
      rw [← e, show star (u a) = u a⁻¹ from Subtype.ext (hs a)]
    have h : L (u a) * conj (L (u a)) = 1 := by
      rw [show conj (L (u a)) = L (u a⁻¹) from st, ← map_mul, ← mul, mul_inv_cancel, one,
        map_one]
    rw [Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj, Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (L (u a))]
  let χ : K →* Circle :=
    { toFun := fun a => ⟨L (u a), by change L (u a) ∈ Metric.sphere _ _; simpa using unit a⟩
      map_one' := Subtype.ext (by change L (u 1) = 1; rw [one, map_one])
      map_mul' := fun a c => Subtype.ext (by
        change L (u (a * c)) = L (u a) * L (u c)
        rw [mul, map_mul]) }
  refine ⟨χ, ?_, fun e => hφ ?_⟩
  · have ct : Continuous (fun a => u a * b) := continuous_induced_rng.mpr ht
    have cl : Continuous (fun a => L (u a * b)) :=
      (WeakDual.CharacterSpace.toCLM φ).continuous.comp ct
    have ct' : Continuous (fun a => L (u a)) := by
      simpa only [map_mul, mul_div_cancel_right₀ _ nz] using cl.div_const (L b)
    exact ct'.subtype_mk _
  · have h : L (u x) = 1 := congrArg (fun z : Circle => (z : ℂ)) e
    rw [h, one_mul]
end

section
open InnerProductSpace ContinuousLinearMap
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem crk {X : Type} [TopologicalSpace X] {v w : X → E}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun a => rankOne ℂ (v a) (w a)) := by
  change Continuous (fun a => smulRightL ℂ E E (innerSL ℂ (w a)) (v a))
  exact ((smulRightL ℂ E E).continuous.comp ((innerSL ℂ).continuous.comp hw)).clm_apply hv

omit [CommGroup K] [IsTopologicalGroup K] in
private theorem cavg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure K) [IsFiniteMeasure μ] {f : K → K → F}
    (h : Continuous (fun z : K × K => f z.1 z.2)) :
    Continuous (fun a => ∫ t, f t a ∂μ) := by
  let b : C(K, C(K, F)) := ContinuousMap.curry ⟨_, h⟩
  have hb : Integrable b μ :=
    b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  convert (∫ t, b t ∂μ).continuous using 1
  funext a
  exact (ContinuousMap.integral_apply hb a).symm

/-- Averaging a single orbit in the regular representation suffices. -/
private theorem orbit_character (μ : Measure K) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant] (U : K → E →L[ℂ] E)
    (h1 : U 1 = 1) (hm : ∀ a b, U (a * b) = U a * U b)
    (hs : ∀ a, star (U a) = U a⁻¹)
    (v : E) (hv : Continuous fun a => U a v) (x : K) (hx : U x v ≠ v) :
    ∃ χ : K →* Circle, Continuous χ ∧ χ x ≠ 1 := by
  have mm (P Q : E →L[ℂ] E) (u : E) : (P * Q) u = P (Q u) := rfl
  have oo (u : E) : (1 : E →L[ℂ] E) u = u := rfl
  let R := fun t => rankOne ℂ (U t v) (U t v)
  have hR : Continuous R := crk hv hv
  have int : Integrable R μ :=
    hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B := ∫ t, R t ∂μ
  have app (w : E) : B w = ∫ t, R t w ∂μ := integral_apply int w
  have int' (w : E) : Integrable (fun t => R t w) μ :=
    (hR.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have starB : star B = B := by
    rw [star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro w
    apply ext_inner_left ℂ
    intro z
    rw [adjoint_inner_right, app, app, ← integral_inner (int' w), ← inner_conj_symm,
      ← integral_inner (int' z), ← integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    rw [inner_conj_symm, ← adjoint_inner_right]
    simp [R]
  have cB (a : K) : U a * B = B * U a := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [mm, app]
    rw [← integral_comp_comm _ (int' w), ← integral_mul_left_eq_self
      (fun t => R t (U a w)) a]
    apply integral_congr_ae
    filter_upwards with t
    have un : ⟪U a (U t v), U a w⟫_ℂ = ⟪U t v, w⟫_ℂ := by
      rw [← adjoint_inner_right, ← star_eq_adjoint, hs, ← mm, ← hm, inv_mul_cancel,
        h1, oo]
    simp only [R, rankOne_apply, map_smul, hm, mm, un]
  have ct : Continuous fun a => U a * B := by
    have joint : Continuous (fun z : K × K => rankOne ℂ (U (z.2 * z.1) v) (U z.1 v)) :=
      crk (hv.comp (continuous_snd.mul continuous_fst)) (hv.comp continuous_fst)
    refine Continuous.congr (cavg μ (f := fun t a => rankOne ℂ (U (a*t) v) (U t v)) joint) ?_
    intro a
    symm
    let L := ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (U a)
    change L (∫ t, R t ∂μ) = _
    rw [← integral_comp_comm L int]
    apply integral_congr_ae
    filter_upwards with t
    apply ContinuousLinearMap.ext
    intro w
    change U a (R t w) = _
    simp only [R, rankOne_apply, map_smul, hm, mm]
  apply detect U h1 hm hs B starB cB ct x
  intro eq
  let w := star (U x) v - v
  have hn : ⟪v, w⟫_ℂ ≠ 0 := by
    intro h
    have h' : ⟪U x v, v⟫_ℂ = ⟪v, v⟫_ℂ := by
      simpa only [w, inner_sub_right, star_eq_adjoint, adjoint_inner_right, sub_eq_zero] using h
    have hu : ⟪U x v, U x v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← adjoint_inner_right, ← star_eq_adjoint, hs, ← mm, ← hm, inv_mul_cancel,
        h1, oo]
    have h'' : ⟪v, U x v⟫_ℂ = ⟪v, v⟫_ℂ := by rw [← inner_conj_symm, h', inner_conj_symm]
    apply hx
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      inner_sub_right, hu, h', h'', sub_self]
  have hz : ⟪w, B w⟫_ℂ = 0 := by
    change ⟪star (U x) v - v, B w⟫_ℂ = 0
    rw [inner_sub_left, star_eq_adjoint, adjoint_inner_left, ← mm, eq, sub_self]
  rw [app, ← integral_inner (int' w)] at hz
  have pos : 0 < ∫ t, ‖⟪U t v, w⟫_ℂ‖ ^ 2 ∂μ := by
    have c : Continuous fun t => ‖⟪U t v, w⟫_ℂ‖ ^ 2 := (hv.inner continuous_const).norm.pow 2
    apply integral_pos_of_integrable_nonneg_nonzero (x := 1) c
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun t => sq_nonneg _)
    simpa [h1] using hn
  have aux (t : K) : ⟪w, R t w⟫_ℂ = ((‖⟪U t v, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [R, rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm w (U t v), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [aux] at hz
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  exact pos.ne' hz
end

section
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]

private theorem separates {x : K} (hx : x ≠ 1) :
    ∃ χ : K →* Circle, Continuous χ ∧ χ x ≠ 1 := by
  let := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haar (G := K)
  let E := Lp ℂ 2 μ
  let V : K → E →ₗᵢ[ℂ] E := fun a =>
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ a)
  let U : K → E →L[ℂ] E := fun a => (V a).toContinuousLinearMap
  have hm (a b : K) : U (a * b) = U a * U b := by
    apply ContinuousLinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (a*b)) f =
      Lp.compMeasurePreserving _ (measurePreserving_mul_left μ a)
        (Lp.compMeasurePreserving _ (measurePreserving_mul_left μ b) f)
    rw [← Lp.compMeasurePreserving_comp_apply, mul_comm a b]
    simp only [Function.comp_def, mul_assoc]
  have h1 : U 1 = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ 1) f = f
    simp only [one_mul]
    exact Lp.compMeasurePreserving_id_apply f
  have hs (a : K) : star (U a) = U a⁻¹ := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h : U a (U a⁻¹ f) = f := by
      change (U a * U a⁻¹) f = f
      rw [← hm, mul_inv_cancel, h1]
      rfl
    exact (congrArg (fun z => ⟪U a g, z⟫_ℂ) h.symm).trans ((V a).inner_map_map g (U a⁻¹ f))
  obtain ⟨f, hx0, h11, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := (1 : K)))
    (Set.disjoint_singleton.mpr hx)
  let F : C(K, ℂ) := ⟨fun t => f t, by fun_prop⟩
  let J := ContinuousMap.toLp (α := K) (E := ℂ) 2 μ ℂ
  let shift : C(K, C(K, ℂ)) :=
    ContinuousMap.curry ⟨fun z => F (z.1 * z.2), by fun_prop⟩
  have act (a : K) : U a (J F) = J (shift a) := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (J F) (measurePreserving_mul_left μ a)).trans
      (((measurePreserving_mul_left μ a).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ F)).trans
        (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (shift a)).symm)
  apply orbit_character μ U h1 hm hs (J F) _ x
  · rw [act]
    intro h
    have e := DFunLike.congr_fun (ContinuousMap.toLp_injective μ h) 1
    change (f (x * 1) : ℂ) = f 1 at e
    have a : f x = 0 := hx0 (mem_singleton _)
    have b : f 1 = 1 := h11 (mem_singleton _)
    simp [a, b] at e
  · simp_rw [act]
    exact J.continuous.comp shift.continuous
end

section
open scoped Pointwise
set_option maxHeartbeats 800000 in

/-- A multiplicatively closed family of circle-valued functions and its
linear span determine the same continuous linear functionals. -/
private theorem dense_tests {X I : Type} [TopologicalSpace X] [CompactSpace X]
    [CommGroup I] (F : I → C(X, ℂ))
    (h1 : F 1 = 1) (hm : ∀ a b, F (a*b) = F a * F b)
    (hs : ∀ a, star (F a) = F a⁻¹)
    (hsep : ∀ x y, x ≠ y → ∃ a, F a x ≠ F a y)
    (L R : C(X, ℂ) →L[ℂ] ℂ) (h : ∀ a, L (F a) = R (F a)) :
    ∀ f, L f = R f := by
  let S : Submonoid C(X, ℂ) :=
    { carrier := range F
      one_mem' := ⟨1, h1⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a*b, hm _ _⟩ }
  have st : star (S : Set C(X, ℂ)) ⊆ (S : Set C(X, ℂ)) := by
    intro f hf
    obtain ⟨a, ha⟩ : ∃ a, F a = star f := hf
    exact ⟨a⁻¹, by rw [← hs, ha, star_star]⟩
  let A := StarAlgebra.adjoin ℂ (S : Set C(X, ℂ))
  have sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha⟩ := hsep x y hxy
    exact ⟨F a, ⟨F a, StarAlgebra.subset_adjoin ℂ _ (show F a ∈ S from ⟨a, rfl⟩), rfl⟩, ha⟩
  have sub : (A : Set C(X, ℂ)) ⊆ {f | L f = R f} := by
    intro f hf
    change f ∈ A.toSubalgebra.toSubmodule at hf
    dsimp only [A] at hf
    rw [StarAlgebra.adjoin_eq_span, union_eq_self_of_subset_right st, Submonoid.closure_eq] at hf
    change L f = R f
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨a, rfl⟩ := hf; exact h a
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
  intro f
  refine closure_minimal sub (isClosed_eq L.continuous R.continuous) (show f ∈ closure (A : Set C(X, ℂ)) from ?_)
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
  trivial

variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]

private abbrev Dual (K : Type) [CommGroup K] [TopologicalSpace K] := K →ₜ* Circle

private theorem dual_ext {x y : K} (h : ∀ χ : Dual K, χ x = χ y) : x = y := by
  by_contra hxy
  obtain ⟨χ, hc, hn⟩ := separates (div_ne_one.mpr hxy)
  apply hn
  rw [map_div, div_eq_one]
  exact h ⟨χ, hc⟩

omit [CommGroup K] [IsTopologicalGroup K] [T2Space K] in
private theorem intmap [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] :
    ∃ L : C(K, ℂ) →L[ℂ] ℂ, ∀ f, L f = ∫ x, f x ∂μ := by
  let J := ContinuousMap.toLp (α := K) (E := ℂ) 1 μ ℂ
  refine ⟨(L1.integralCLM' ℂ).comp J, fun f => ?_⟩
  change L1.integralCLM' ℂ (J f) = _
  rw [← L1.integral_eq']
  exact (L1.integral_eq_integral (J f)).trans
    (integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 1) μ f))

/-- If two translates of the evaluation image were disjoint, the coordinate
characters would separate their disjoint union, but give equal integrals on
the two copies. This contradicts uniform approximation of the indicator. -/
private theorem realize (u : Dual K →* Circle) :
    ∃ x : K, ∀ χ : Dual K, χ x = u χ := by
  by_contra hn
  let F (χ : Dual K) : C(K ⊕ K, ℂ) :=
    ⟨Sum.elim (fun x => (χ x : ℂ)) (fun y => (u χ : ℂ) * (χ y : ℂ)),
      continuous_sum_dom.mpr ⟨χ.continuous.subtype_val,
        continuous_const.mul χ.continuous.subtype_val⟩⟩
  have h1 : F 1 = 1 := by apply ContinuousMap.ext; rintro (x | y) <;> simp [F]
  have hm (a b : Dual K) : F (a*b) = F a * F b := by
    apply ContinuousMap.ext
    rintro (x | y) <;> simp [F]
    ring
  have hs (a : Dual K) : star (F a) = F a⁻¹ := by
    apply ContinuousMap.ext
    rintro (x | y)
    · change conj (a x : ℂ) = (((a x)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_inv_eq_conj]
    · change conj ((u a : ℂ) * (a y : ℂ)) = (u a⁻¹ : ℂ) * (((a y)⁻¹ : Circle) : ℂ)
      rw [map_inv, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, map_mul]
  have hcross (x y : K) : ∃ a, F a (.inl x) ≠ F a (.inr y) := by
    by_contra! e
    apply hn
    refine ⟨x / y, fun χ => ?_⟩
    rw [map_div, div_eq_iff_eq_mul]
    apply Circle.coe_injective
    rw [Circle.coe_mul]
    exact e χ
  have hsep : ∀ x y, x ≠ y → ∃ a, F a x ≠ F a y := by
    rintro (x | x) (y | y) h
    · by_contra! e
      exact h (congrArg Sum.inl (dual_ext fun χ => Circle.coe_injective (e χ)))
    · exact hcross x y
    · obtain ⟨a, ha⟩ := hcross y x
      exact ⟨a, Ne.symm ha⟩
    · by_contra! e
      apply h
      apply congrArg Sum.inr
      apply dual_ext
      intro χ
      apply mul_left_cancel (a := u χ)
      apply Circle.coe_injective
      rw [Circle.coe_mul, Circle.coe_mul]
      exact e χ
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haar (G := K)
  obtain ⟨J, hJ⟩ := intmap μ
  let l : C(K, K ⊕ K) := ⟨Sum.inl, continuous_inl⟩
  let r : C(K, K ⊕ K) := ⟨Sum.inr, continuous_inr⟩
  have eq : ∀ f : C(K ⊕ K, ℂ), J (f.comp l) = J (f.comp r) := by
    apply dense_tests F h1 hm hs hsep (J.comp (ContinuousMap.compCLM ℂ ℂ l))
      (J.comp (ContinuousMap.compCLM ℂ ℂ r))
    intro χ
    change J ((F χ).comp l) = J ((F χ).comp r)
    rw [hJ, hJ]
    change (∫ x, (χ x : ℂ) ∂μ) = ∫ x, (u χ : ℂ) * (χ x : ℂ) ∂μ
    rw [integral_const_mul]
    by_cases hc : χ = 1
    · simp [hc]
    obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := by
      by_contra! e
      exact hc (ContinuousMonoidHom.ext e)
    have e := integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) a
    simp only [map_mul, Circle.coe_mul, integral_const_mul] at e
    have hne : (χ a : ℂ) ≠ 1 := fun h => ha (Circle.coe_injective h)
    have hz : (∫ x, (χ x : ℂ) ∂μ) = 0 :=
      (mul_eq_zero.mp (by rw [sub_mul, e, one_mul, sub_self] :
        ((χ a : ℂ) - 1) * (∫ x, (χ x : ℂ) ∂μ) = 0)).resolve_left (sub_ne_zero.mpr hne)
    rw [hz, mul_zero]
  let f : C(K ⊕ K, ℂ) := ⟨Sum.elim (fun _ => 0) (fun _ => 1),
    continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩⟩
  have e := eq f
  rw [hJ, hJ] at e
  change (∫ _ : K, (0 : ℂ) ∂μ) = ∫ _ : K, (1 : ℂ) ∂μ at e
  have p : 0 < μ.real univ := ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top _ _)
  simp at e
  exact p.ne (by simpa using congrArg Complex.re e)

end

private abbrev Tor := AddCircle (1 : ℚ)

/-- Regard rational phases as elements of the unit circle. -/
private def phaseR : Tor →+ AddCircle (1 : ℝ) := by
  let j : ℚ →+ AddCircle (1 : ℝ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Rat.castHom ℝ).toAddMonoidHom
  apply QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) j
  intro q h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [← hn]
  change j (n • (1 : ℚ)) = 0
  rw [map_zsmul]
  have e : j 1 = 0 := by
    change ((↑(1 : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 0
    simp
  rw [e, smul_zero]

private def phase (q : Tor) := AddCircle.toCircle (phaseR q)

private theorem phase_ne {q : Tor} (hq : q ≠ 0) : phase q ≠ 1 := by
  intro e
  have h := AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    (show (phaseR q).toCircle = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) by
      rw [AddCircle.toCircle_zero]; exact e)
  apply hq
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
  change ((r : ℝ) : AddCircle (1 : ℝ)) = 0 at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  change (r : AddCircle (1 : ℚ)) = 0
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨n, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hn ⊢
  exact_mod_cast hn

section
variable (p : ℕ) [Fact p.Prime]
private abbrev PQuot := ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup
private abbrev projectP : ℚ_[p] →+ PQuot p := QuotientAddGroup.mk' _

private theorem smallP {r : ℚ_[p]} : projectP p r = 0 ↔ ‖r‖ ≤ 1 :=
  QuotientAddGroup.eq_zero_iff r

/-- Multiply rational representatives by a p-adic integer, modulo the p-adic integers. -/
private def scale (z : ℤ_[p]) : Tor →+ PQuot p := by
  let j : ℚ →+ PQuot p := (projectP p).comp
    ((AddMonoidHom.mulLeft (z : ℚ_[p])).comp (Rat.castHom ℚ_[p]).toAddMonoidHom)
  apply QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) j
  intro q h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [← hn]
  change j (n • (1 : ℚ)) = 0
  rw [map_zsmul]
  have e : j 1 = 0 := by
    change projectP p ((z : ℚ_[p]) * ((1 : ℚ) : ℚ_[p])) = 0
    rw [Rat.cast_one, mul_one, smallP]
    exact z.property
  rw [e, smul_zero]

private theorem scale_coe (z : ℤ_[p]) (r : ℚ) :
    scale p z (r : Tor) = projectP p ((z : ℚ_[p]) * (r : ℚ_[p])) := rfl

private theorem scale_add (z w : ℤ_[p]) (q : Tor) :
    scale p (z+w) q = scale p z q + scale p w q := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
  simp only [QuotientAddGroup.mk'_apply, scale_coe, PadicInt.coe_add, add_mul, map_add]

private theorem scale_cont (q : Tor) (f : PQuot p → Circle) :
    Continuous (fun z => f (scale p z q)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
  change Continuous (fun z : ℤ_[p] => f (projectP p ((z : ℚ_[p]) * (r : ℚ_[p]))))
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : Continuous fun w : ℤ_[p] => (w : ℚ_[p]) * (r : ℚ_[p]) :=
    PadicInt.isOpenEmbedding_coe.continuous.mul continuous_const
  apply continuousAt_const.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt (x := z) (Metric.ball_mem_nhds _ zero_lt_one)] with w hw
  change dist ((w : ℚ_[p]) * (r : ℚ_[p])) ((z : ℚ_[p]) * (r : ℚ_[p])) < 1 at hw
  rw [dist_eq_norm] at hw
  exact congrArg f (sub_eq_zero.mp (by rw [← map_sub, smallP]; exact hw.le))

end

private theorem find_scale {q : Tor} (hq : q ≠ 0) :
    ∃ (p : ℕ) (_ : Fact p.Prime), scale p 1 q ≠ 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
  have hden : r.den ≠ 1 := by
    intro h
    apply hq
    change (r : AddCircle (1 : ℚ)) = 0
    apply (AddCircle.coe_eq_zero_iff _).mpr
    refine ⟨r.num, ?_⟩
    simpa [h] using (Rat.mul_den_eq_num r).symm
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hden
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ‹Fact p.Prime›, ?_⟩
  intro e
  change projectP p ((↑(1 : ℤ_[p]) : ℚ_[p]) * (r : ℚ_[p])) = 0 at e
  rw [PadicInt.coe_one, one_mul, smallP] at e
  have unit := (PadicInt.isUnit_den r e).map (PadicInt.toZMod (p := p))
  rw [map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hpr] at unit
  exact not_isUnit_zero unit

section
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]

/- A continuous additive parameter with any nonzero kernel element
kills a power of p, since the closed kernel is stable under scalar multiples. -/
omit [IsTopologicalGroup K] [CompactSpace K] in
private theorem faithful {p : ℕ} [hp : Fact p.Prime] (f : ℤ_[p] → K)
    (h : ∀ a b, f (a + b) = f a * f b) (ct : Continuous f)
    (hinf : ¬ IsOfFinOrder (f 1)) : Function.Injective f := by
  have h0 : f 0 = 1 := by simpa using (h 0 0).symm
  have nat (z : ℤ_[p]) (n : ℕ) : f (n * z) = f z ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih, pow_succ]
  intro a b eq
  by_contra ne
  let z := a - b
  have hn : z ≠ 0 := sub_ne_zero.mpr ne
  have hz : f z = 1 := by
    have e := h z b
    rw [show z + b = a by simp [z], eq] at e
    exact mul_right_cancel (e.symm.trans (one_mul _).symm)
  have allz (t : ℤ_[p]) : f (t*z) = 1 := by
    apply PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => f (t*z) = 1) t
    · exact isClosed_eq (ct.comp (continuous_id.mul continuous_const)) continuous_const
    · intro n
      rw [nat, hz, one_pow]
  apply hinf
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨p ^ z.valuation, pow_pos hp.out.pos _, ?_⟩
  have e : (↑(PadicInt.unitCoeff hn)⁻¹ : ℤ_[p]) * z = (p : ℤ_[p]) ^ z.valuation := by
    calc
      _ = (↑(PadicInt.unitCoeff hn)⁻¹ : ℤ_[p]) *
          ((PadicInt.unitCoeff hn : ℤ_[p]) * (p : ℤ_[p]) ^ z.valuation) :=
        congrArg _ (PadicInt.unitCoeff_spec hn)
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [← nat, mul_one, Nat.cast_pow, ← e, allz]

private theorem embed (x : K) (hx : x ≠ 1)
    (ht : ∀ y : K, y ≠ 1 → ¬ IsOfFinOrder y) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : ℤ_[p] → K),
      (∀ a b, f (a + b) = f a * f b) ∧ Continuous f ∧ Function.Injective f := by
  obtain ⟨χ, hc, hn⟩ := separates hx
  let a : Dual K := ⟨χ, hc⟩
  have ha : Additive.ofMul a ≠ 0 := by
    intro h
    have he : a = 1 := congrArg Additive.toMul h
    exact hn (DFunLike.congr_fun he x)
  obtain ⟨d, hd⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  obtain ⟨p, hp, hscale⟩ := find_scale hd
  obtain ⟨e, he⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hscale
  let φ (z : ℤ_[p]) (b : Dual K) := phase (e (scale p z (d (Additive.ofMul b))))
  let ψ (z : ℤ_[p]) : Dual K →* Circle :=
    { toFun := φ z
      map_one' := by
        change phase (e (scale p z (d 0))) = 1
        simp [phase]
      map_mul' := by
        intro b c
        change phase (e (scale p z (d (Additive.ofMul b + Additive.ofMul c)))) = _
        simp only [map_add, phase, AddCircle.toCircle_add]
        rfl }
  choose f hf using fun z => realize (ψ z)
  have eq (z : ℤ_[p]) (b : Dual K) : b (f z) = φ z b := hf z b
  have add (z w : ℤ_[p]) : f (z+w) = f z * f w := by
    apply dual_ext
    intro b
    rw [map_mul, eq, eq, eq]
    simp only [φ, phase, scale_add, map_add, AddCircle.toCircle_add]
  have ct : Continuous f := by
    let ι := fun y : K => fun b : Dual K => b y
    have ci : Continuous ι := continuous_pi fun b => b.continuous
    have inj : Function.Injective ι := fun _ _ h => dual_ext (congrFun h)
    apply (ci.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro b
    change Continuous (fun z => b (f z))
    simp_rw [eq]
    exact scale_cont p (d (Additive.ofMul b)) (fun y => phase (e y))
  refine ⟨p, hp, f, add, ct, faithful f add ct (ht _ ?_)⟩
  intro h
  have h' := eq 1 a
  rw [h, map_one] at h'
  exact phase_ne he h'.symm

end
end CompactPadic
end

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R1.H2 := by
  intro G _ _ _ _ x hx hc ht
  let H := Subgroup.zpowers x
  let K := H.topologicalClosure
  let _ : CommGroup K := H.commGroupTopologicalClosure (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact Subtype.ext (by change x ^ m * x ^ n = x ^ n * x ^ m; rw [← zpow_add, ← zpow_add, add_comm]))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let y : K := ⟨x, H.le_topologicalClosure (Subgroup.mem_zpowers x)⟩
  have hy : y ≠ 1 := fun h => hx (congrArg Subtype.val h)
  have inf (z : K) (hz : z ≠ 1) : ¬ IsOfFinOrder z := by
    intro h
    apply ht z z.property (fun e => hz (Subtype.ext e))
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val he⟩
  obtain ⟨p, hp, f, hadd, hcont, hinj⟩ := CompactPadic.embed y hy inf
  exact ⟨p, hp, fun a => (f a : G), fun a b => congrArg Subtype.val (hadd a b),
    continuous_subtype_val.comp hcont, Subtype.val_injective.comp hinj⟩
