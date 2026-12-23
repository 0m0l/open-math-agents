import OMAStatements.S_mo_164844

/- The crux is the following local frame lifting statement.

For every m : ℕ and N : Type with a topological space structure, a charted space
structure modeled on Coordinates (2 * (m + 1)), and IsManifold (Model (m + 1)) ∞ N,
for every HamiltonianCircleAction B of dimension parameter m + 1 on N with
RegularZero B, every CompatibleComplexStructure K for B, every k : ℕ, every
p : Plot (levelPlots B) k, and every x : Coordinates k, there exist a map
g : Coordinates k → Coordinates k and a plot q : Plot (reducedFramePlots K) k
such that ContDiff ℝ ∞ g, g =ᶠ[𝓝 x] id, and for every y : Coordinates k,
(q.val y).1 = p.val (g y). -/

open OMA.S_mo_164844
open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace OMA.Mo164844

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Coordinates (2 * n)) M] [IsManifold (Model n) ∞ M]
  {A : HamiltonianCircleAction (n := n) (M := M)}
  (J : CompatibleComplexStructure A)

private theorem compress {k : ℕ} (x : Coordinates k) (s : Set (Coordinates k))
    (hs : s ∈ 𝓝 x) :
    ∃ f : Coordinates k → Coordinates k,
      ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 x] id ∧ MapsTo f univ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨fun y => x + b y • (y - x), contDiff_const.add (b.contDiff.smul
    (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    simp [hy, add_comm x]
  · intro y _
    apply hsub
    by_cases hy : y ∈ Metric.ball x r
    · have hy' : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hnorm : ‖b y‖ ≤ 1 := by rw [Real.norm_of_nonneg b.nonneg]; exact b.le_one
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc
        ‖b y‖ * ‖y - x‖ ≤ 1 * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ < r := by simpa using hy'
    · have hzero : b y = 0 := b.zero_of_le_dist (le_of_not_gt (fun h => hy h))
      simpa [hzero, Metric.mem_ball] using hr

omit [IsManifold (Model n) ∞ M] in
private theorem pair_skew {x : M} (v w : Tangent (n := n) x) :
    A.omega.pair w v = -A.omega.pair v w := by
  have h := (A.omega x).toAlternatingMap.map_swap ![v, w] (i := 0) (j := 1) (by decide)
  change A.omega x (![v, w] ∘ Equiv.swap 0 1) = -A.omega x ![v, w] at h
  have he : ![v, w] ∘ Equiv.swap 0 1 = ![w, v] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

omit [IsManifold (Model n) ∞ M] in
private theorem pair_self {x : M} (v : Tangent (n := n) x) :
    A.omega.pair v v = 0 := by
  linarith [pair_skew (A := A) v v]

omit [IsManifold (Model n) ∞ M] in
private theorem pair_add_left {x : M} (v w z : Tangent (n := n) x) :
    A.omega.pair (v + w) z = A.omega.pair v z + A.omega.pair w z := by
  exact (A.omega x).toAlternatingMap.map_vecCons_add ![z] v w

omit [IsManifold (Model n) ∞ M] in
private theorem pair_smul_left {x : M} (a : ℝ) (v w : Tangent (n := n) x) :
    A.omega.pair (a • v) w = a * A.omega.pair v w := by
  exact (A.omega x).toAlternatingMap.map_vecCons_smul ![w] a v

omit [IsManifold (Model n) ∞ M] in
private theorem pair_smul_right {x : M} (a : ℝ) (v w : Tangent (n := n) x) :
    A.omega.pair v (a • w) = a * A.omega.pair v w := by
  rw [pair_skew (a • w) v, pair_smul_left, pair_skew v w, mul_neg, neg_neg]

omit [IsManifold (Model n) ∞ M] in
private theorem pair_add_right {x : M} (v w z : Tangent (n := n) x) :
    A.omega.pair v (w + z) = A.omega.pair v w + A.omega.pair v z := by
  rw [pair_skew (w + z) v, pair_add_left, pair_skew w v, pair_skew z v]
  ring

omit [IsManifold (Model n) ∞ M] in
private theorem generator_ne_zero (h : RegularZero A) (x : ZeroLevel A) :
    generator A x.val ≠ 0 := by
  intro hx
  obtain ⟨v, hv⟩ := h x.val x.property 1
  rw [A.moment, A.zero_act] at hv
  change A.omega.pair (generator A x.val) v = 1 at hv
  rw [hx, ← zero_smul ℝ (0 : Tangent (n := n) x.val), pair_smul_left, zero_mul] at hv
  exact zero_ne_one hv

private def unitGenerator (x : ZeroLevel A) : Tangent (n := n) x.val :=
  (Real.sqrt (A.omega.pair (generator A x.val) (J.J x.val (generator A x.val))))⁻¹ •
    generator A x.val

private theorem unitGenerator_orthonormal (h : RegularZero A) (x : ZeroLevel A) :
    hermitian J (unitGenerator J x) (unitGenerator J x) = 1 := by
  let v := generator A x.val
  let g := A.omega.pair v (J.J x.val v)
  have hg : 0 < g := J.positive _ _ (generator_ne_zero h x)
  have hs : Real.sqrt g ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  apply Complex.ext
  · change A.omega.pair ((Real.sqrt g)⁻¹ • v)
      (J.J x.val ((Real.sqrt g)⁻¹ • v)) = 1
    rw [map_smul, pair_smul_left, pair_smul_right]
    change (Real.sqrt g)⁻¹ * ((Real.sqrt g)⁻¹ * g) = 1
    field_simp
    exact (Real.sq_sqrt hg.le).symm
  · change A.omega.pair (unitGenerator J x) (unitGenerator J x) = 0
    exact pair_self _

private theorem hermitian_generator_left {x : ZeroLevel A} {v : Tangent (n := n) x.val}
    (hv : transverse J v) : hermitian J (unitGenerator J x) v = 0 := by
  have hg : A.omega.pair (generator A x.val) (J.J x.val v) = 0 := by
    have he := J.symplectic x.val (J.J x.val (generator A x.val)) v
    rw [J.square, ← neg_one_smul ℝ (generator A x.val), pair_smul_left, hv.2] at he
    simpa using he
  apply Complex.ext
  · change A.omega.pair (unitGenerator J x) (J.J x.val v) = 0
    simp [unitGenerator, pair_smul_left, hg]
  · change A.omega.pair (unitGenerator J x) v = 0
    simp [unitGenerator, pair_smul_left, hv.1]

private theorem hermitian_generator_right {x : ZeroLevel A} {v : Tangent (n := n) x.val}
    (hv : transverse J v) : hermitian J v (unitGenerator J x) = 0 := by
  apply Complex.ext
  · change A.omega.pair v (J.J x.val (unitGenerator J x)) = 0
    unfold unitGenerator
    rw [map_smul, pair_smul_right, pair_skew (J.J x.val (generator A x.val)) v, hv.2, neg_zero, mul_zero]
  · change A.omega.pair v (unitGenerator J x) = 0
    unfold unitGenerator
    rw [pair_smul_right, pair_skew (generator A x.val) v, hv.1, neg_zero, mul_zero]

private abbrev SmoothSectionAt (x : M) (v : ∀ y : M, Tangent (n := n) y) :=
  ContMDiffAt (Model n) (Model n).tangent ∞
    (fun y => (⟨y, v y⟩ : TangentBundle (Model n) M)) x

/-- A compressed inverse chart allows us to use plotwise smoothness for tangent sections. -/
private theorem smoothPair {x : M} {v w : ∀ y : M, Tangent (n := n) y}
    (hv : SmoothSectionAt x v) (hw : SmoothSectionAt x w) :
    ContMDiffAt (Model n) 𝓘(ℝ) ∞ (fun y => A.omega.pair (v y) (w y)) x := by
  let e := extChartAt (Model n) x
  obtain ⟨f, hf, hid, hmap⟩ := compress (e x) e.target
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  let q : Plot (manifoldPlots (n := n) (M := M)) (2 * n) :=
    ⟨e.symm ∘ f, (contMDiffOn_extChartAt_symm x).comp_contMDiff hf.contMDiff
      (fun y => hmap (mem_univ y))⟩
  let tr := trivializationAt (Coordinates (2 * n)) (TangentSpace (Model n)) x
  let vc := fun y => (tr (⟨y, v y⟩ : TangentBundle (Model n) M)).2
  let wc := fun y => (tr (⟨y, w y⟩ : TangentBundle (Model n) M)).2
  have hvc : ContMDiffAt (Model n) (Model n) ∞ vc x :=
    (Bundle.contMDiffAt_section x).1 hv
  have hwc : ContMDiffAt (Model n) (Model n) ∞ wc x :=
    (Bundle.contMDiffAt_section x).1 hw
  have hvec : ContMDiffAt (Model n) 𝓘(ℝ, Fin 2 → Coordinates (2 * n)) ∞
      (fun y => ![vc y, wc y]) x := by
    apply contMDiffAt_pi_space.2
    intro i
    fin_cases i
    · exact hvc
    · exact hwc
  let ev := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
    AlternatingForm (2 * n) 2 →L[ℝ] _).flipMultilinear
  have heval := (ev.contDiff.comp_contMDiffAt hvec).clm_apply
    ((A.smooth_omega q).comp_contMDiffAt (contMDiffAt_extChartAt (I := Model n) (x := x)))
  apply heval.congr_of_eventuallyEq
  have hloc : ∀ᶠ y in 𝓝 x, f =ᶠ[𝓝 (e y)] id :=
    ((eventually_eventually_nhds.2 hid)).filter_mono (continuousAt_extChartAt x)
  filter_upwards [extChartAt_source_mem_nhds (I := Model n) x, hloc] with y hy hfy
  have hq : q.val =ᶠ[𝓝 (e y)] e.symm :=
    hfy.mono fun z hz => congrArg e.symm hz
  have hq0 : q.val (e y) = y := hq.self_of_nhds.trans (e.left_inv hy)
  have hD : (mfderiv (Model n) (Model n) q.val (e y)).comp
      (mfderiv (Model n) (Model n) e y) = ContinuousLinearMap.id _ _ := by
    have hqD := hq.mfderiv_eq (I := Model n) (I' := Model n)
    change (mfderiv (Model n) (Model n) q.val (e y) :
      Coordinates (2 * n) →L[ℝ] Coordinates (2 * n)) = _ at hqD
    change (mfderiv (Model n) (Model n) q.val (e y) :
      Coordinates (2 * n) →L[ℝ] Coordinates (2 * n)).comp _ = _
    rw [hqD]
    have hh := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := Model n) hy
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hh
    exact hh
  have htr (z : Tangent (n := n) y) :
      (tr (⟨y, z⟩ : TangentBundle (Model n) M)).2 =
        mfderiv (Model n) (Model n) e y z := by
    have hs : y ∈ (chartAt (Coordinates (2 * n)) x).source := by
      simpa only [extChartAt_source] using hy
    have hy' : y ∈ tr.baseSet := by simpa only [tr, TangentBundle.trivializationAt_baseSet] using hs
    rw [← tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hy',
      TangentBundle.continuousLinearMapAt_trivializationAt (I := Model n) hs]
    rfl
  have hD' (z : Tangent (n := n) y) :
      mfderiv (Model n) (Model n) q.val (e y) (mfderiv (Model n) (Model n) e y z) = z :=
    congrArg (fun L : Coordinates (2 * n) →L[ℝ] Coordinates (2 * n) => L z) hD
  change A.omega.pair (v y) (w y) = (pullToPlot A.omega q (e y)) ![vc y, wc y]
  rw [pullToPlot, hq0]
  change A.omega.pair (v y) (w y) = A.omega y
    ((mfderiv (Model n) (Model n) q.val (e y)) ∘ ![vc y, wc y])
  have ht : (mfderiv (Model n) (Model n) q.val (e y)) ∘ ![vc y, wc y] = ![v y, w y] := by
    funext i
    fin_cases i
    · exact (congrArg _ (htr (v y))).trans (hD' (v y))
    · exact (congrArg _ (htr (w y))).trans (hD' (w y))
  exact (congrArg (A.omega y) ht).symm

private theorem smoothApplyJ {x : M} {v : ∀ y : M, Tangent (n := n) y}
    (hv : SmoothSectionAt x v) :
    SmoothSectionAt x (fun y => J.J y (v y)) :=
  J.smooth_J.contMDiffAt.comp x hv

private def gPair {x : M} (v w : Tangent (n := n) x) : ℝ :=
  A.omega.pair v (J.J x w)

private theorem smoothGPair {x : M} {v w : ∀ y : M, Tangent (n := n) y}
    (hv : SmoothSectionAt x v) (hw : SmoothSectionAt x w) :
    ContMDiffAt (Model n) 𝓘(ℝ) ∞ (fun y => gPair J (v y) (w y)) x :=
  smoothPair hv (smoothApplyJ J hw)

private def normalize {x : M} (v : Tangent (n := n) x) : Tangent (n := n) x :=
  (Real.sqrt (gPair J v v))⁻¹ • v

private theorem smoothNormalize {x : M} {v : ∀ y : M, Tangent (n := n) y}
    (hv : SmoothSectionAt x v) (hne : v x ≠ 0) :
    SmoothSectionAt x (fun y => normalize J (v y)) := by
  let a : M → ℝ := fun y => gPair J (v y) (v y)
  have hp : 0 < a x := J.positive _ _ hne
  have ha : ContMDiffAt (Model n) 𝓘(ℝ) ∞ a x := smoothGPair J hv hv
  have hSqrt : ContDiffAt ℝ ∞ Real.sqrt (a x) := Real.contDiffAt_sqrt hp.ne'
  have hs : ContMDiffAt (Model n) 𝓘(ℝ) ∞ (Real.sqrt ∘ a) x :=
    hSqrt.comp_contMDiffAt ha
  have hInv : ContDiffAt ℝ ∞ Inv.inv (Real.sqrt (a x)) :=
    contDiffAt_inv ℝ (Real.sqrt_pos.2 hp).ne'
  have hsc : ContMDiffAt (Model n) 𝓘(ℝ) ∞ (fun y => (Real.sqrt (gPair J (v y) (v y)))⁻¹) x :=
    hInv.comp_contMDiffAt (f := Real.sqrt ∘ a) (x := x) hs
  exact hsc.smul_section hv

private theorem gSymm {x : M} (v w : Tangent (n := n) x) :
    gPair J v w = gPair J w v := by
  have he := J.symplectic x (J.J x w) v
  rw [J.square, ← neg_one_smul ℝ w, pair_smul_left, pair_skew v (J.J x w)] at he
  change A.omega.pair v (J.J x w) = A.omega.pair w (J.J x v)
  linarith

private theorem gJLeft {x : M} (v w : Tangent (n := n) x) :
    gPair J (J.J x v) w = A.omega.pair v w :=
  J.symplectic x v w

private theorem gJRight {x : M} (v w : Tangent (n := n) x) :
    gPair J v (J.J x w) = -A.omega.pair v w := by
  rw [gSymm, gJLeft, pair_skew]

private def gLinear {x : M} (v : Tangent (n := n) x) : Tangent (n := n) x →ₗ[ℝ] ℝ where
  toFun := fun w => gPair J v w
  map_add' w z := by
    simp only [gPair, map_add, pair_add_right]
  map_smul' c w := by
    simp only [gPair, map_smul, pair_smul_right, RingHom.id_apply, smul_eq_mul]

private theorem normalize_unit {x : M} {v : Tangent (n := n) x}
    (hp : 0 < gPair J v v) : hermitian J (normalize J v) (normalize J v) = 1 := by
  have hs : Real.sqrt (gPair J v v) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  apply Complex.ext
  · change A.omega.pair (normalize J v) (J.J x (normalize J v)) = 1
    rw [normalize, map_smul, pair_smul_left, pair_smul_right]
    change (Real.sqrt (gPair J v v))⁻¹ * ((Real.sqrt (gPair J v v))⁻¹ * gPair J v v) = 1
    field_simp
    exact (Real.sq_sqrt hp.le).symm
  · exact pair_self _

/-- Orthogonal projection to the complement of the real span of the frame and its J-images. -/
private def removeProjection {r : ℕ} {x : M}
    (e : Fin r → Tangent (n := n) x) (v : Tangent (n := n) x) : Tangent (n := n) x :=
  v - ∑ i, (gPair J (e i) v • e i + gPair J (J.J x (e i)) v • J.J x (e i))

private theorem projection_orthogonal {r : ℕ} {x : M}
    (e : UnitaryFrame J r x) (v : Tangent (n := n) x) (i : Fin r) :
    gPair J (e.vec i) (removeProjection J e.vec v) = 0 ∧
      gPair J (J.J x (e.vec i)) (removeProjection J e.vec v) = 0 := by
  classical
  have hRe (j : Fin r) : gPair J (e.vec i) (e.vec j) = if i = j then 1 else 0 := by
    have he := congrArg Complex.re (e.orthonormal i j)
    split_ifs with hj <;> simpa [hj, hermitian, gPair] using he
  have hIm (j : Fin r) : A.omega.pair (e.vec i) (e.vec j) = 0 := by
    have he := congrArg Complex.im (e.orthonormal i j)
    by_cases hj : i = j <;> simpa [hj, hermitian, gPair] using he
  have h1 (j : Fin r) : gPair J (e.vec i) (J.J x (e.vec j)) = 0 := by
    rw [gJRight, hIm, neg_zero]
  have h2 (j : Fin r) : gPair J (J.J x (e.vec i)) (e.vec j) = 0 := by
    rw [gJLeft, hIm]
  have h3 (j : Fin r) : gPair J (J.J x (e.vec i)) (J.J x (e.vec j)) = if i = j then 1 else 0 :=
    (gJLeft J _ _).trans (hRe j)
  have hsum (a : Fin r → ℝ) : ∑ j, a j * (if i = j then 1 else 0) = a i := by
    simp [mul_ite]
  constructor
  · change gLinear J (e.vec i) (_ - ∑ j, _) = 0
    rw [map_sub, map_sum]
    simp only [map_add, map_smul, smul_eq_mul]
    change gPair J (e.vec i) v -
      ∑ j, (gPair J (e.vec j) v * gPair J (e.vec i) (e.vec j) +
        gPair J (J.J x (e.vec j)) v * gPair J (e.vec i) (J.J x (e.vec j))) = 0
    simp only [hRe, h1, mul_zero, add_zero, hsum, sub_self]
  · change gLinear J (J.J x (e.vec i)) (_ - ∑ j, _) = 0
    rw [map_sub, map_sum]
    simp only [map_add, map_smul, smul_eq_mul]
    change gPair J (J.J x (e.vec i)) v -
      ∑ j, (gPair J (e.vec j) v * gPair J (J.J x (e.vec i)) (e.vec j) +
        gPair J (J.J x (e.vec j)) v * gPair J (J.J x (e.vec i)) (J.J x (e.vec j))) = 0
    simp only [h2, h3, mul_zero, zero_add, hsum, sub_self]

private theorem exists_projection_ne_zero {r : ℕ} (hr : r < n) {x : M}
    (e : Fin r → Tangent (n := n) x) :
    ∃ v : Tangent (n := n) x, removeProjection J e v ≠ 0 := by
  let b : Fin r ⊕ Fin r → Tangent (n := n) x := Sum.elim e (fun i => J.J x (e i))
  let S := Submodule.span ℝ (Set.range b)
  have hS : S ≠ ⊤ := by
    intro h
    have hd := finrank_le_of_span_eq_top h
    change Module.finrank ℝ (Coordinates (2 * n)) ≤ Fintype.card (Fin r ⊕ Fin r) at hd
    simp only [finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin] at hd
    omega
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra! h
    exact hS (Submodule.eq_top_iff'.2 h)
  refine ⟨v, fun hz => hv ?_⟩
  have he := sub_eq_zero.mp hz
  rw [he]
  exact S.sum_mem fun i _ => S.add_mem
    (S.smul_mem _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
    (S.smul_mem _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩))

private theorem smoothRemoveProjection {r : ℕ} {x : M}
    {e : ∀ y : M, Fin r → Tangent (n := n) y} {v : ∀ y : M, Tangent (n := n) y}
    (he : ∀ i, SmoothSectionAt x (fun y => e y i)) (hv : SmoothSectionAt x v) :
    SmoothSectionAt x (fun y => removeProjection J (e y) (v y)) := by
  apply hv.sub_section
  refine ContMDiffAt.sum_section (s := Finset.univ) ?_
  intro i _
  exact ((smoothGPair J (he i) hv).smul_section (he i)).add_section
    ((smoothGPair J (smoothApplyJ J (he i)) hv).smul_section (smoothApplyJ J (he i)))

private theorem smoothSectionWithValue {x : M} (v : Tangent (n := n) x) :
    ∃ s : ∀ y : M, Tangent (n := n) y, (∀ᶠ y in 𝓝 x, SmoothSectionAt y s) ∧ s x = v := by
  let e := trivializationAt (Coordinates (2 * n)) (TangentSpace (Model n)) x
  let c := e.continuousLinearMapAt ℝ x v
  have hx := FiberBundle.mem_baseSet_trivializationAt (Coordinates (2 * n))
    (TangentSpace (Model n)) x
  let s := fun y => e.symmL ℝ y c
  refine ⟨s, ?_, ?_⟩
  · filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    apply (e.contMDiffAt_iff (e.mem_source.mpr hy)).2
    refine ⟨contMDiffAt_id, (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_⟩
    filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
    change (e (⟨z, e.symmL ℝ z c⟩ : TangentBundle (Model n) M)).2 = c
    rw [e.symmL_apply hz, e.mk_symm hz]
    exact congrArg Prod.snd (e.apply_symm_apply' (x := c) hz)
  · change e.symmL ℝ x (e.continuousLinearMapAt ℝ x v) = v
    rw [e.symmL_apply hx, e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx]
    exact e.symm_apply_apply_mk hx v

private theorem hermitian_swap_zero {x : M} {v w : Tangent (n := n) x}
    (h : hermitian J v w = 0) : hermitian J w v = 0 := by
  apply Complex.ext
  · change gPair J w v = 0
    rw [gSymm]
    exact congrArg Complex.re h
  · change A.omega.pair w v = 0
    rw [pair_skew (A := A) (x := x) v w]
    have hz : A.omega.pair v w = 0 := congrArg Complex.im h
    rw [hz, neg_zero]

private theorem extendOrthonormal {r : ℕ} {x : M}
    (e : UnitaryFrame J r x) {w : Tangent (n := n) x}
    (hw : 0 < gPair J (removeProjection J e.vec w) (removeProjection J e.vec w)) :
    ∀ i j : Fin (r + 1), hermitian J (x := x)
      (Fin.snoc (α := fun _ => Tangent (n := n) x) e.vec (normalize J (removeProjection J e.vec w)) i)
      (Fin.snoc (α := fun _ => Tangent (n := n) x) e.vec (normalize J (removeProjection J e.vec w)) j) =
        if i = j then 1 else 0 := by
  classical
  have horth i : hermitian J (e.vec i) (normalize J (removeProjection J e.vec w)) = 0 := by
    obtain ⟨h₁, h₂⟩ := projection_orthogonal J e w i
    apply Complex.ext
    · change A.omega.pair (e.vec i) (J.J x (normalize J (removeProjection J e.vec w))) = 0
      rw [normalize, map_smul, pair_smul_right]
      exact mul_eq_zero_of_right _ h₁
    · change A.omega.pair (e.vec i) (normalize J (removeProjection J e.vec w)) = 0
      rw [normalize, pair_smul_right, ← gJLeft, h₂, mul_zero]
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [Fin.snoc_last] using normalize_unit J hw
    · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Ne.symm (Fin.castSucc_ne_last j), if_false] using
        hermitian_swap_zero J (horth j)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, if_false] using horth i
    · simpa only [Fin.snoc_castSucc, Fin.castSucc_inj] using e.orthonormal i j

/-- Extend a smooth unit section while preserving the first vector on the whole neighborhood. -/
private theorem localOrthonormal (x : M)
    (u : ∀ y : M, Tangent (n := n) y)
    (hu : ∀ᶠ y in 𝓝 x, SmoothSectionAt y u)
    (huu : ∀ᶠ y in 𝓝 x, hermitian J (u y) (u y) = 1) :
    ∀ r : ℕ, r + 1 ≤ n →
      ∃ e : ∀ y : M, Fin (r + 1) → Tangent (n := n) y,
        (∀ y, e y 0 = u y) ∧
        ∀ᶠ y in 𝓝 x, (∀ i, SmoothSectionAt y (fun z => e z i)) ∧
          ∀ i j, hermitian J (e y i) (e y j) = if i = j then 1 else 0 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun y _ => u y, fun _ => rfl, ?_⟩
    filter_upwards [hu, huu] with y hs hy
    refine ⟨fun _ => hs, fun i j => ?_⟩
    have hij : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [if_pos hij]
    exact hy
  | succ r ih =>
    intro hr
    obtain ⟨e, hhead, heo⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := exists_projection_ne_zero J (show r + 1 < n by omega) (e x)
    obtain ⟨s, hs, hsv⟩ := smoothSectionWithValue v
    let w := fun y => removeProjection J (e y) (s y)
    have hw : ∀ᶠ y in 𝓝 x, SmoothSectionAt y w :=
      (heo.and hs).mono fun _ h => smoothRemoveProjection J h.1.1 h.2
    have hwn : w x ≠ 0 := by simpa only [w, hsv] using hv
    have hwpos : ∀ᶠ y in 𝓝 x, 0 < gPair J (w y) (w y) := by
      have hp : 0 < gPair J (w x) (w x) := J.positive _ _ hwn
      exact (smoothGPair J hw.self_of_nhds hw.self_of_nhds).continuousAt.eventually
        (Ioi_mem_nhds hp)
    refine ⟨fun y => Fin.snoc (e y) (normalize J (w y)), ?_, ?_⟩
    · intro y
      change Fin.snoc (α := fun _ => Tangent (n := n) y) (e y) (normalize J (w y)) 0 = u y
      rw [Fin.snoc_apply_zero, hhead]
    · filter_upwards [heo, hw, hwpos] with y hy hwy hyw
      refine ⟨fun i => ?_, extendOrthonormal J ⟨e y, hy.2⟩ hyw⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hn : w y ≠ 0 := by
          intro hn
          exact (ne_of_gt hyw) (by simp [gPair, hn, pair_self])
        simpa only [Fin.snoc_last] using smoothNormalize J hwy hn
      · simpa only [Fin.snoc_castSucc] using hy.1 j

omit [IsManifold (Model n) ∞ M] in
private theorem smoothActAtTime (t : ℝ) :
    ContMDiff (Model n) (Model n) ∞ (A.act t) :=
  A.smooth_act.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold (Model n) ∞ M] in
private theorem smoothOrbitAtPoint (x : M) :
    ContMDiff 𝓘(ℝ) (Model n) ∞ (fun t => A.act t x) :=
  A.smooth_act.comp (contMDiff_id.prodMk contMDiff_const)

private theorem generator_push (t : ℝ) (x : M) :
    mfderiv (Model n) (Model n) (A.act t) x (generator A x) =
      generator A (A.act t x) := by
  have he : A.act t ∘ (fun s => A.act s x) = (fun s => A.act s (A.act t x)) := by
    funext s
    simp only [Function.comp_apply, ← A.add_act]
    rw [add_comm]
  unfold generator
  rw [← he, mfderiv_comp _ ((smoothActAtTime (A := A) t).mdifferentiableAt (by simp))
    ((smoothOrbitAtPoint (A := A) x).mdifferentiableAt (by simp)), A.zero_act]
  rfl

private theorem smoothGenerator :
    ContMDiff (Model n) ((Model n).prod 𝓘(ℝ, Coordinates (2 * n))) ∞
      (fun x : M => (⟨x, generator A x⟩ : TangentBundle (Model n) M)) := by
  let f : ℝ × M → M := fun p => A.act p.1 p.2
  let g : M → TangentBundle (𝓘(ℝ).prod (Model n)) (ℝ × M) :=
    fun x => ⟨(0, x), (1, 0)⟩
  have hg : ContMDiff (Model n) (𝓘(ℝ).prod (Model n)).tangent ∞ g :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (I' := Model n)).comp
      ((contMDiff_const (c := (⟨0, 1⟩ : TangentBundle 𝓘(ℝ) ℝ))).prodMk
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (Model n))))
  have hf := (A.smooth_act.contMDiff_tangentMap (m := ∞) (by simp)).comp hg
  refine hf.congr ?_
  intro x
  have hD := tangentMap_comp_at (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod (Model n))
    (I'' := Model n) (f := fun t : ℝ => (t, x)) (g := f)
    (⟨0, 1⟩ : TangentBundle 𝓘(ℝ) ℝ)
    (A.smooth_act.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  rw [tangentMap_prod_left] at hD
  have he := congrArg (fun v : TangentBundle (Model n) M => (v.2 : Coordinates (2 * n))) hD
  change (⟨x, generator A x⟩ : TangentBundle (Model n) M) =
    ⟨A.act 0 x, mfderiv (𝓘(ℝ).prod (Model n)) (Model n) f (0, x) (1, 0)⟩
  rw [A.zero_act]
  exact congrArg (fun v : Coordinates (2 * n) => (⟨x, v⟩ : TangentBundle (Model n) M)) he

private theorem pushUnitGenerator (t : ℝ) (x : ZeroLevel A) :
    mfderiv (Model n) (Model n) (A.act t) x.val (unitGenerator J x) =
      unitGenerator J (levelAction A t x) := by
  have h := A.preserves_omega t x.val (generator A x.val) (J.J x.val (generator A x.val))
  rw [J.equivariant, generator_push] at h
  unfold unitGenerator
  rw [map_smul, generator_push]
  change _ = (Real.sqrt (A.omega.pair (generator A (A.act t x.val))
    (J.J (A.act t x.val) (generator A (A.act t x.val)))))⁻¹ • _
  rw [h]
  rfl

private theorem smoothPushed {k : ℕ} {p : Coordinates k → M}
    {v : (y : Coordinates k) → Tangent (n := n) (p y)} {t : Coordinates k → ℝ}
    (hv : ContMDiff 𝓘(ℝ, Coordinates k) (Model n).tangent ∞
      (fun y => (⟨p y, v y⟩ : TangentBundle (Model n) M)))
    (ht : ContDiff ℝ ∞ t) :
    ContMDiff 𝓘(ℝ, Coordinates k) (Model n).tangent ∞
      (fun y => (⟨A.act (t y) (p y),
        mfderiv (Model n) (Model n) (A.act (t y)) (p y) (v y)⟩ :
          TangentBundle (Model n) M)) := by
  let f : ℝ × M → M := fun a => A.act a.1 a.2
  have h0 := (Bundle.contMDiff_zeroSection (F := ℝ) (IB := 𝓘(ℝ)) ℝ
    (TangentSpace 𝓘(ℝ))).comp ht.contMDiff
  have h1 := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (I' := Model n)).comp (h0.prodMk hv)
  refine ((A.smooth_act.contMDiff_tangentMap (m := ∞) (by simp)).comp h1).congr ?_
  intro y
  have hD := tangentMap_comp_at (I := Model n) (I' := 𝓘(ℝ).prod (Model n))
    (I'' := Model n) (f := fun x : M => (t y, x)) (g := f)
    (⟨p y, v y⟩ : TangentBundle (Model n) M)
    (A.smooth_act.mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [tangentMap_prod_right] at hD
  exact hD

private theorem smoothNormalizedGeneratorAt {x : M} (hx : generator A x ≠ 0) :
    SmoothSectionAt x (fun y => normalize J (generator A y)) :=
  smoothNormalize J (smoothGenerator (A := A)).contMDiffAt hx

private theorem transverse_of_hermitian {z : ZeroLevel A} {v : Tangent (n := n) z.val}
    (h : RegularZero A) (hv : hermitian J (unitGenerator J z) v = 0) : transverse J v := by
  have hp : 0 < gPair J (generator A z.val) (generator A z.val) :=
    J.positive _ _ (generator_ne_zero h z)
  have hne : (Real.sqrt (gPair J (generator A z.val) (generator A z.val)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 hp).ne'
  have hi : A.omega.pair (unitGenerator J z) v = 0 := congrArg Complex.im hv
  have hr : gPair J (unitGenerator J z) v = 0 := congrArg Complex.re hv
  unfold unitGenerator at hi hr
  rw [pair_smul_left] at hi
  change A.omega.pair _ (J.J z.val v) = 0 at hr
  rw [pair_smul_left] at hr
  refine ⟨(mul_eq_zero.mp hi).resolve_left hne, ?_⟩
  have hg : gPair J (generator A z.val) v = 0 := (mul_eq_zero.mp hr).resolve_left hne
  rw [gSymm] at hg
  exact (pair_skew (A := A) (x := z.val) v (J.J z.val (generator A z.val))).trans (neg_eq_zero.mpr hg)

private def Reparametrizes {X : Type*} (P : PlotCondition X) : Prop :=
  ∀ {k l : ℕ} (p : Plot P k) (f : Coordinates l → Coordinates k),
    ContDiff ℝ ∞ f → P l (p.val ∘ f)

private def replot {X : Type*} {P : PlotCondition X} (hP : Reparametrizes P)
    {k l : ℕ} (p : Plot P k) (f : Coordinates l → Coordinates k)
    (hf : ContDiff ℝ ∞ f) : Plot P l := ⟨p.val ∘ f, hP p f hf⟩

private theorem eqOfPullback {X Y : Type*} {P : PlotCondition Y} (hP : Reparametrizes P)
    (π : Y → X) {j : ℕ} (a : DifferentialForm P j)
    (ha : ∀ {k : ℕ} (p q : Plot P k), π ∘ p.val = π ∘ q.val → a.onPlot p = a.onPlot q)
    {k : ℕ} (p q : Plot P k) (x : Coordinates k)
    (he : π ∘ p.val =ᶠ[𝓝 x] π ∘ q.val) : a.onPlot p x = a.onPlot q x := by
  obtain ⟨f, hf, hid, hmap⟩ := compress x {y | (π ∘ p.val) y = (π ∘ q.val) y} he
  have eqg : π ∘ (replot hP p f hf).val = π ∘ (replot hP q f hf).val :=
    funext fun y => hmap (mem_univ y)
  have hd := hid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id] at hd
  have hx : f x = x := hid.self_of_nhds
  have hpn := a.natural p (replot hP p f hf) f hf rfl x
  have hqn := a.natural q (replot hP q f hf) f hf rfl x
  rw [hx, hd] at hpn hqn
  have heq := hpn.symm.trans ((congrFun (ha _ _ eqg) x).trans hqn)
  ext m
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply] using
    congrArg (fun b : AlternatingForm k j => b m) heq

/-- Descend a plotwise form using local lifts and agreement on common projections. -/
private theorem descendForm {X Y : Type*} {P : PlotCondition X} {Q : PlotCondition Y}
    (hQ : Reparametrizes Q) (π : Y → X) {j : ℕ} (a : DifferentialForm Q j)
    (ha : ∀ {k : ℕ} (p q : Plot Q k), π ∘ p.val = π ∘ q.val → a.onPlot p = a.onPlot q)
    (lift : ∀ {k : ℕ} (p : Plot P k) (x : Coordinates k),
      ∃ q : Plot Q k, π ∘ q.val =ᶠ[𝓝 x] p.val) :
    ∃ b : DifferentialForm P j, ∀ {k : ℕ} (p : Plot P k) (q : Plot Q k)
      (x : Coordinates k), π ∘ q.val =ᶠ[𝓝 x] p.val → b.onPlot p x = a.onPlot q x := by
  let pick {k : ℕ} (p : Plot P k) (x : Coordinates k) := (lift p x).choose
  have hpick {k : ℕ} (p : Plot P k) (x : Coordinates k) :
      π ∘ (pick p x).val =ᶠ[𝓝 x] p.val := (lift p x).choose_spec
  let value {k : ℕ} (p : Plot P k) (x : Coordinates k) := a.onPlot (pick p x) x
  have hvalue {k : ℕ} (p : Plot P k) (q : Plot Q k) (x : Coordinates k)
      (he : π ∘ q.val =ᶠ[𝓝 x] p.val) : value p x = a.onPlot q x :=
    eqOfPullback hQ π a ha _ _ _ ((hpick p x).trans he.symm)
  refine ⟨⟨@value, ?_, ?_⟩, @hvalue⟩
  · intro k p
    rw [contDiff_iff_contDiffAt]
    intro x
    apply (a.smooth (pick p x)).contDiffAt.congr_of_eventuallyEq
    exact (eventually_eventually_nhds.2 (hpick p x)).mono fun y hy => hvalue p (pick p x) y hy
  · intro k l p q f hf he x
    let r := pick p (f x)
    let s := replot hQ r f hf
    have hs : π ∘ s.val =ᶠ[𝓝 x] q.val := by
      rw [he]
      exact (hpick p (f x)).comp_tendsto hf.continuous.continuousAt
    rw [hvalue q s x hs, hvalue p r (f x) (hpick p (f x))]
    exact a.natural r s f hf rfl x

private def subtractForm {X : Type*} {P : PlotCondition X} {j : ℕ}
    (a b : DifferentialForm P j) : DifferentialForm P j where
  onPlot p := fun x => a.onPlot p x - b.onPlot p x
  smooth p := (a.smooth p).sub (b.smooth p)
  natural p q f hf he x := by
    rw [a.natural p q f hf he x, b.natural p q f hf he x]
    rfl


omit [IsManifold (Model n) ∞ M] in
private theorem manifoldReparametrizes :
    Reparametrizes (manifoldPlots (n := n) (M := M)) :=
  fun p _ hf => p.property.comp hf.contMDiff

omit [IsManifold (Model n) ∞ M] in
private theorem levelReparametrizes : Reparametrizes (levelPlots A) :=
  fun p _ hf => p.property.comp hf.contMDiff

private theorem reducedReparametrizes : Reparametrizes (reducedFramePlots J) :=
  fun p _ hf => ⟨p.property.1.comp hf.contMDiff, fun i => (p.property.2 i).comp hf.contMDiff⟩

private def reducedPush (t : ℝ) (y : ReducedFrames J) : ReducedFrames J :=
  ⟨levelAction A t y.1, ⟨actFrame J t y.2.val, by
    intro i
    obtain ⟨h₁, h₂⟩ := y.2.property i
    constructor
    · change A.omega.pair (generator A (A.act t y.1.val))
        (mfderiv (Model n) (Model n) (A.act t) y.1.val (y.2.val.vec i)) = 0
      rw [← generator_push (A := A), A.preserves_omega]
      exact h₁
    · change A.omega.pair (J.J (A.act t y.1.val) (generator A (A.act t y.1.val)))
        (mfderiv (Model n) (Model n) (A.act t) y.1.val (y.2.val.vec i)) = 0
      rw [← generator_push (A := A), ← J.equivariant, A.preserves_omega]
      exact h₂⟩⟩

private def reducedPushPlot {k : ℕ} (p : Plot (reducedFramePlots J) k)
    (t : Coordinates k → ℝ) (ht : ContDiff ℝ ∞ t) : Plot (reducedFramePlots J) k :=
  ⟨fun x => reducedPush J (t x) (p.val x), ⟨
    A.smooth_act.comp (ht.contMDiff.prodMk p.property.1),
    fun i => smoothPushed (p.property.2 i) ht⟩⟩

private def reducedConstPlot {k : ℕ} (y : ReducedFrames J) : Plot (reducedFramePlots J) k :=
  ⟨fun _ => y, ⟨contMDiff_const, fun _ => contMDiff_const⟩⟩

private theorem constantFormOne {X : Type*} {P : PlotCondition X}
    (θ : DifferentialForm P 1) {k : ℕ} (p : Plot P k) (y : X)
    (hy : p.val = fun _ => y) (x : Coordinates k) : θ.onPlot p x = 0 := by
  have hp := θ.natural p p (fun _ => x) contDiff_const (by simp [hy, Function.comp_def]) x
  rw [fderiv_fun_const] at hp
  rw [hp]
  ext v
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

private theorem plotGerm {X : Type*} {P : PlotCondition X} (hP : Reparametrizes P)
    {k j : ℕ} (θ : DifferentialForm P j) (p q : Plot P k) (x : Coordinates k)
    (hq : p.val =ᶠ[𝓝 x] q.val) : θ.onPlot p x = θ.onPlot q x :=
  eqOfPullback hP id θ (fun _ _ h => congrArg θ.onPlot (Subtype.ext h)) p q x hq

private theorem gaugeAppend {k m : ℕ}
    (u : Coordinates k → Fin m → Fin m → ℂ)
    (v : Coordinates k → Fin (m + 1) → Fin (m + 1) → ℂ)
    (h₀ : ∀ y, v y 0 0 = 1) (h₁ : ∀ y (i : Fin m), v y 0 i.succ = 0)
    (h₂ : ∀ y (i : Fin m), v y i.succ 0 = 0)
    (h₃ : ∀ y i j, v y i.succ j.succ = u y i j)
    (x w : Coordinates k) : determinantGaugeForm v x w = determinantGaugeForm u x w := by
  simp only [determinantGaugeForm, Fin.sum_univ_succ, h₁, h₂, h₃,
    star_zero, zero_mul, Complex.zero_im, Finset.sum_const_zero, zero_add]
  rw [show (fun y => v y 0 0) = fun _ => 1 from funext h₀, fderiv_fun_const]
  simp

omit [IsManifold (Model n) ∞ M] in
private theorem transportTangent {x y : M} (h : x = y) (v : Tangent (n := n) x) :
    (h ▸ v : Tangent (n := n) y) = (v : Coordinates (2 * n)) := by
  cases h
  rfl

section Successor

variable {m : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (Coordinates (2 * (m + 1))) N] [IsManifold (Model (m + 1)) ∞ N]
  {B : HamiltonianCircleAction (n := m + 1) (M := N)}
  (K : CompatibleComplexStructure B)

private def appendFrame (hB : RegularZero B) (y : ReducedFrames K) : AmbientFrames K :=
  ⟨y.1.val, ⟨Fin.cons (unitGenerator K y.1) y.2.val.vec, by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [Fin.cons_zero] using unitGenerator_orthonormal K hB y.1
      · simpa only [Fin.cons_zero, Fin.cons_succ, Ne.symm (Fin.succ_ne_zero j), if_false] using
          hermitian_generator_left K (y.2.property j)
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, if_false] using
          hermitian_generator_right K (y.2.property i)
      · simpa only [Fin.cons_succ, Fin.succ_inj] using y.2.val.orthonormal i j⟩⟩

private theorem frameExt {r : ℕ} {x : N} {p q : UnitaryFrame K r x}
    (h : p.vec = q.vec) : p = q := by
  cases p
  cases q
  cases h
  rfl

private theorem appendFrame_push (hB : RegularZero B) (t : ℝ) (y : ReducedFrames K) :
    appendFrame K hB (reducedPush K t y) = ambientFrameAction K t (appendFrame K hB y) := by
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  apply frameExt
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (pushUnitGenerator K t y.1).symm
  · rfl

private theorem smoothUnitGenerator (hB : RegularZero B) {k : ℕ} (p : Plot (levelPlots B) k) :
    ContMDiff 𝓘(ℝ, Coordinates k) (Model (m + 1)).tangent ∞
      (fun x => (⟨(p.val x).val, unitGenerator K (p.val x)⟩ : TangentBundle (Model (m + 1)) N)) := by
  intro x
  exact (smoothNormalizedGeneratorAt K (generator_ne_zero hB (p.val x))).comp x p.property.contMDiffAt

private theorem localLift (hB : RegularZero B) {k : ℕ} (p : Plot (levelPlots B) k) (x : Coordinates k) :
    ∃ f : Coordinates k → Coordinates k, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 x] id ∧
      ∃ q : Plot (reducedFramePlots K) k, ∀ y, (q.val y).1 = p.val (f y) := by
  let z := (p.val x).val
  let u := fun y => normalize K (generator B y)
  have G (y : N) : SmoothSectionAt y (generator B) := (smoothGenerator (A := B)).contMDiffAt
  have hp : 0 < gPair K (generator B z) (generator B z) :=
    K.positive _ _ (generator_ne_zero hB (p.val x))
  have he : ∀ᶠ y in 𝓝 z, 0 < gPair K (generator B y) (generator B y) :=
    (smoothGPair K (G z) (G z)).continuousAt.eventually (Ioi_mem_nhds hp)
  have hu : ∀ᶠ y in 𝓝 z, SmoothSectionAt y u := he.mono fun y hy => by
    apply smoothNormalizedGeneratorAt K
    intro h
    exact (ne_of_gt hy) (by simp [gPair, h, pair_self])
  have huu : ∀ᶠ y in 𝓝 z, hermitian K (u y) (u y) = 1 :=
    he.mono fun _ hy => normalize_unit K hy
  obtain ⟨e, hhead, heo⟩ := localOrthonormal K z u hu huu m le_rfl
  have heop : ∀ᶠ y in 𝓝 x, (∀ i, SmoothSectionAt (p.val y).val (fun v => e v i)) ∧
    ∀ i j, hermitian K (e (p.val y).val i) (e (p.val y).val j) = if i = j then 1 else 0 :=
    heo.filter_mono p.property.continuous.continuousAt
  obtain ⟨f, hf, hfid, hmap⟩ := compress x _ heop
  let r := p.val ∘ f
  have hr (y : Coordinates k) : (∀ i, SmoothSectionAt (r y).val (fun v => e v i)) ∧
    (∀ i j, hermitian K (e (r y).val i) (e (r y).val j) = if i = j then 1 else 0) :=
    hmap (mem_univ y)
  let frame (y : Coordinates k) : UnitaryFrame K m (r y).val :=
    ⟨fun i => e (r y).val i.succ, fun i j => by simpa only [Fin.succ_inj] using (hr y).2 i.succ j.succ⟩
  let q (y : Coordinates k) : ReducedFrames K :=
    ⟨r y, ⟨frame y, fun i => by
      apply transverse_of_hermitian K hB
      have h := (hr y).2 0 i.succ
      rw [hhead, if_neg (Ne.symm (Fin.succ_ne_zero i))] at h
      exact h⟩⟩
  refine ⟨f, hf, hfid, ⟨q, ?_⟩, fun _ => rfl⟩
  refine ⟨p.property.comp hf.contMDiff, ?_⟩
  intro i y
  exact ((hr y).1 i.succ).comp y (p.property.comp hf.contMDiff).contMDiffAt

private def appendPlot (hB : RegularZero B) {k : ℕ} (p : Plot (reducedFramePlots K) k) : Plot (ambientFramePlots K) k :=
  ⟨appendFrame K hB ∘ p.val, ⟨p.property.1, fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact smoothUnitGenerator K hB ⟨fun x => (p.val x).1, p.property.1⟩
    · exact p.property.2 i⟩⟩

private def pullConnection (hB : RegularZero B) (θ : DifferentialForm (ambientFramePlots K) 1) :
    DifferentialForm (reducedFramePlots K) 1 where
  onPlot p := θ.onPlot (appendPlot K hB p)
  smooth p := θ.smooth (appendPlot K hB p)
  natural p q f hf he x := θ.natural (appendPlot K hB p) (appendPlot K hB q) f hf
    (congrArg (fun g => appendFrame K hB ∘ g) he) x

/-- The unit generator contributes a constant block to the change of frame. -/
private theorem cancelGauge (hB : RegularZero B)
    {θA : DifferentialForm (ambientFramePlots K) 1}
    {θR : DifferentialForm (reducedFramePlots K) 1}
    (hA : IsDeterminantConnection K Sigma.fst (fun y : AmbientFrames K => y.2) θA)
    (hR : IsDeterminantConnection K (fun y : ReducedFrames K => y.1.val) (fun y => y.2.val) θR)
    {k : ℕ} (p q : Plot (reducedFramePlots K) k)
    (hpq : (fun y : ReducedFrames K => y.1) ∘ p.val = (fun y : ReducedFrames K => y.1) ∘ q.val) :
    (subtractForm θR (pullConnection K hB θA)).onPlot p =
    (subtractForm θR (pullConnection K hB θA)).onPlot q := by
  have he y := congrFun hpq y
  have hb (y : Coordinates k) : (p.val y).1.val = (q.val y).1.val := congrArg Subtype.val (he y)
  have hB' y : ((appendPlot K hB p).val y).1 = ((appendPlot K hB q).val y).1 := hb y
  let u := fun (y : Coordinates k) (i j : Fin m) => hermitian K ((hb y) ▸ (p.val y).2.val.vec i) ((q.val y).2.val.vec j)
  let v := fun (y : Coordinates k) (i j : Fin (m + 1)) => hermitian K ((hB' y) ▸ ((appendPlot K hB p).val y).2.vec i)
    (((appendPlot K hB q).val y).2.vec j)
  have hunit (y : Coordinates k) : unitGenerator K (p.val y).1 = unitGenerator K (q.val y).1 :=
    congrArg (fun z => (unitGenerator K z : Coordinates (2 * (m + 1)))) (he y)
  have hz₀ y : v y 0 0 = 1 := by
    change hermitian K ((hb y) ▸ unitGenerator K (p.val y).1) (unitGenerator K (q.val y).1) = 1
    rw [transportTangent, hunit]
    exact unitGenerator_orthonormal K hB _
  have hz₁ y (i : Fin m) : v y 0 i.succ = 0 := by
    change hermitian K ((hb y) ▸ unitGenerator K (p.val y).1) ((q.val y).2.val.vec i) = 0
    rw [transportTangent, hunit]
    exact hermitian_generator_left K ((q.val y).2.property i)
  have hz₂ y (i : Fin m) : v y i.succ 0 = 0 := by
    change hermitian K ((hb y) ▸ (p.val y).2.val.vec i) (unitGenerator K (q.val y).1) = 0
    rw [transportTangent, ← hunit]
    let a : Coordinates (2 * (m + 1)) := (p.val y).2.val.vec i
    let b : Coordinates (2 * (m + 1)) := unitGenerator K (p.val y).1
    change hermitian K (x := (q.val y).1.val) a b = 0
    have castHermitian {x z : N} (e : x = z) :
        hermitian K (x := z) a b = hermitian K (x := x) a b := by
      cases e
      rfl
    exact (castHermitian (hb y)).trans (hermitian_generator_right K ((p.val y).2.property i))
  have hz₃ y (i j : Fin m) : v y i.succ j.succ = u y i j := rfl
  funext x
  ext w
  have hw : w = ![w 0] := by
    funext i
    fin_cases i
    rfl
  rw [hw]
  have har := hA (appendPlot K hB p) (appendPlot K hB q) hB' x (w 0)
  have hrr := hR p q hb x (w 0)
  change _ = determinantGaugeForm v x (w 0) at har
  change _ = determinantGaugeForm u x (w 0) at hrr
  rw [gaugeAppend u v hz₀ hz₁ hz₂ hz₃] at har
  change θR.onPlot p x _ - θA.onPlot (appendPlot K hB p) x _ =
    θR.onPlot q x _ - θA.onPlot (appendPlot K hB q) x _
  linarith

private theorem successorSolution (hB : RegularZero B)
    (lift : ∀ {k : ℕ} (p : Plot (levelPlots B) k) (x : Coordinates k),
      ∃ r : Plot (reducedFramePlots K) k,
        (fun y : ReducedFrames K => y.1) ∘ r.val =ᶠ[𝓝 x] p.val)
    (b : DifferentialForm (manifoldPlots (n := m + 1) (M := N)) 2) (f : N → ℝ)
    (c : DifferentialForm (levelPlots B) 2)
    (hb : IsAmbientChernRepresentative K b f)
    (hc : IsReducedChernRepresentative K c) : IsKirwanImage (A := B) b f c := by
  obtain ⟨θA, hgA, hiA, hcurvA, horbitA⟩ := hb
  obtain ⟨_, θR, hgR, hiR, hcurvR⟩ := hc
  let d := subtractForm θR (pullConnection K hB θA)
  obtain ⟨a, ha⟩ := descendForm (reducedReparametrizes K) (fun y => y.1) d
    (cancelGauge K hB hgA hgR) (@lift)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro k p q t hpq
    funext x
    obtain ⟨r, hr⟩ := lift p x
    let s := reducedPushPlot K r (fun _ => t) contDiff_const
    have hs : (fun y : ReducedFrames K => y.1) ∘ s.val =ᶠ[𝓝 x] q.val := by
      rw [hpq]
      exact hr.mono fun _ hy => congrArg (levelAction B t) hy
    rw [ha q s x hs, ha p r x hr]
    have hR := hiR r s (fun _ => t) contDiff_const (fun _ => rfl) (fun _ _ => rfl)
    have hA := hiA (appendPlot K hB r) (appendPlot K hB s) t
      (funext fun y => appendFrame_push K hB t (r.val y))
    change θR.onPlot s x - θA.onPlot (appendPlot K hB s) x =
      θR.onPlot r x - θA.onPlot (appendPlot K hB r) x
    rw [hR, hA]
  · intro k p
    funext x
    obtain ⟨r, hr⟩ := lift p x
    let rR : Plot (levelPlots B) k := ⟨fun y => (r.val y).1, r.property.1⟩
    let rA : Plot (manifoldPlots (n := m + 1) (M := N)) k :=
      ⟨fun y => (r.val y).1.val, r.property.1⟩
    let pA : Plot (manifoldPlots (n := m + 1) (M := N)) k :=
      ⟨Subtype.val ∘ p.val, p.property⟩
    have hR := plotGerm (levelReparametrizes (A := B)) c p rR x hr.symm
    have hA := plotGerm manifoldReparametrizes b pA rA x
      (hr.symm.mono fun _ hy => congrArg Subtype.val hy)
    have hd : a.onPlot p =ᶠ[𝓝 x] d.onPlot r :=
      (eventually_eventually_nhds.2 hr).mono fun y hy => ha p r y hy
    change b.onPlot pA x = c.onPlot p x + extDeriv (a.onPlot p) x
    rw [hA, hR, hd.extDeriv_eq]
    have hR' : c.onPlot rR = -extDeriv (θR.onPlot r) := hcurvR r
    have hA' : b.onPlot rA = -extDeriv (θA.onPlot (appendPlot K hB r)) :=
      hcurvA (appendPlot K hB r)
    rw [hR', hA']
    have hsum : (fun y => d.onPlot r y + θA.onPlot (appendPlot K hB r) y) = θR.onPlot r := by
      funext y
      exact sub_add_cancel _ _
    have hdiff := extDeriv_fun_add ((d.smooth r).differentiable (by simp) x)
      ((θA.smooth (appendPlot K hB r)).differentiable (by simp) x)
    rw [hsum] at hdiff
    change -extDeriv (θA.onPlot (appendPlot K hB r)) x =
      -extDeriv (θR.onPlot r) x + extDeriv (d.onPlot r) x
    rw [hdiff]
    abel
  · intro x p hp
    let p₀ : Plot (levelPlots B) 1 := ⟨fun _ => x, contMDiff_const⟩
    obtain ⟨q, hq⟩ := lift p₀ 0
    let y := q.val 0
    have hy : y.1 = x := hq.self_of_nhds
    let r := reducedConstPlot K (k := 1) y
    let t : Coordinates 1 → ℝ := fun z => z 0
    have ht : ContDiff ℝ ∞ t := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    let s := reducedPushPlot K r t ht
    have hs : (fun y : ReducedFrames K => y.1) ∘ s.val = p.val := by
      funext z
      change levelAction B (z 0) y.1 = p.val z
      rw [hy, hp z]
    have ha₀ := ha p s 0 (EventuallyEq.of_eq hs)
    have hR := hiR r s t ht (fun _ => rfl) (fun _ _ => rfl)
    have hR₀ : θR.onPlot s 0 = 0 := by
      rw [hR]
      exact constantFormOne θR r y rfl 0
    have hOrbit := horbitA (appendFrame K hB y) (appendPlot K hB s)
      (fun z => appendFrame_push K hB (z 0) y)
    change f y.1.val = _ at hOrbit
    rw [hy] at hOrbit
    rw [ha₀, hOrbit]
    change _ = -((θR.onPlot s 0 - θA.onPlot (appendPlot K hB s) 0) ![orbitParameterVector 1])
    rw [hR₀]
    simp

end Successor


section Zero

variable {N : Type*} [TopologicalSpace N]
  [ChartedSpace (Coordinates (2 * 0)) N] [IsManifold (Model 0) ∞ N]
  {B : HamiltonianCircleAction (n := 0) (M := N)}

private theorem zeroSolution (hB : RegularZero B)
    (b : DifferentialForm (manifoldPlots (n := 0) (M := N)) 2) (f : N → ℝ)
    (c : DifferentialForm (levelPlots B) 2) : IsKirwanImage (A := B) b f c := by
  have emptyLevel (x : ZeroLevel B) : False := by
    apply generator_ne_zero hB x
    exact PiLp.ext (fun i => Fin.elim0 i)
  let a : DifferentialForm (levelPlots B) 1 :=
    ⟨fun p => (emptyLevel (p.val 0)).elim,
      fun p => (emptyLevel (p.val 0)).elim,
      fun p _ _ _ _ _ => (emptyLevel (p.val 0)).elim⟩
  refine ⟨a, ?_, ?_, ?_⟩
  · intro k p
    exact (emptyLevel (p.val 0)).elim
  · intro k p
    exact (emptyLevel (p.val 0)).elim
  · intro x
    exact (emptyLevel x).elim

end Zero

end OMA.Mo164844


theorem OMA.solution : type_of% @OMA.S_mo_164844.main := by
  intro n
  cases n with
  | zero =>
    intro M _ _ _ _ _ _ A h J b f c hb hc
    exact OMA.Mo164844.zeroSolution h b f c
  | succ m =>
    intro M _ _ _ _ _ _ A h J b f c hb hc
    refine OMA.Mo164844.successorSolution J h ?_ b f c hb hc
    intro k p x
    obtain ⟨g, hg, hgid, q, hq⟩ := OMA.Mo164844.localLift J h p x
    exact ⟨q, hgid.mono fun y hy => (hq y).trans (congrArg p.val hy)⟩
