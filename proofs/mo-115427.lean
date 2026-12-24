import OMAStatements.S_mo_115427
import Mathlib
section
namespace OMA.R_mo_115427_R2
open OMA.S_mo_115427 MeasureTheory Set Filter Metric EuclideanGeometry
open scoped ContDiff Topology Manifold
section Parameters
variable {E Y F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ] {K : Set Y}
private lemma param_step (hK : IsCompact K) {A : E × Y → F}
    (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun p : E × Y => fderiv ℝ (fun x => A (x,p.2)) p.1) ∧
    ∀ x : E, HasFDerivAt (fun z => ∫ y in K, A (z,y) ∂μ)
      (∫ y in K, fderiv ℝ (fun z => A (z,y)) x ∂μ) x := by
  let D := fun p : E × Y => fderiv ℝ (fun x => A (x,p.2)) p.1
  have ha := hA.differentiable (by simp)
  have he : D = fun p => (fderiv ℝ A p).comp (ContinuousLinearMap.inl ℝ E Y) := by
    funext p
    exact ((ha p).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have hd : ContDiff ℝ ∞ D := by
    rw [he]
    exact (hA.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_comp contDiff_const
  refine ⟨hd, fun x => ?_⟩
  have ca (z : E) : Continuous (fun y => A (z,y)) :=
    hA.continuous.comp (continuous_const.prodMk continuous_id)
  have cd : Continuous (fun y => D (x,y)) :=
    hd.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => A (z,y)) (F' := fun z y => D (z,y))
    (bound := fun _ => C) (closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (ca z).aestronglyMeasurable)
    ((ca x).continuousOn.integrableOn_compact hK) cd.aestronglyMeasurable
    ?_ (integrableOn_const hK.measure_lt_top.ne) ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy z hz
    exact hC (z,y) ⟨hz,hy⟩
  · exact Eventually.of_forall fun y z _ =>
      ((ha (z,y)).comp z (hasFDerivAt_prodMk_left z y).differentiableAt).hasFDerivAt
lemma param_smooth (hK : IsCompact K) {A : E × Y → F}
    (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun x => ∫ y in K, A (x,y) ∂μ) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      ((param_step (μ := μ) hK hA).2 x).continuousAt
  | succ k ih =>
    obtain ⟨hd,hder⟩ := param_step (μ := μ) hK hA
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, fun h => by simp at h, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ y in K, A (x,y) ∂μ) =
      fun x => ∫ y in K, fderiv ℝ (fun z => A (z,y)) x ∂μ from
        funext fun x => (hder x).fderiv]
    exact ih hd
lemma param_apply (hK : IsCompact K) {A : E × Y → F}
    (hA : ContDiff ℝ ∞ A) (x v : E) :
    fderiv ℝ (fun z => ∫ y in K, A (z,y) ∂μ) x v =
      ∫ y in K, fderiv ℝ (fun z => A (z,y)) x v ∂μ := by
  obtain ⟨hd,hder⟩ := param_step (μ := μ) hK hA
  rw [(hder x).fderiv]
  exact ContinuousLinearMap.integral_apply
    ((hd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK) v
lemma param_int (hK : IsCompact K) {A : E × Y → F}
    (hA : ContDiff ℝ ∞ A) (x v : E) :
    IntegrableOn (fun y => fderiv ℝ (fun z => A (z,y)) x v) K μ := by
  have hd := (param_step (μ := μ) hK hA).1
  exact ((hd.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
    continuous_const).continuousOn.integrableOn_compact hK
end Parameters
section
variable {n : ℕ} {U : Set (Space n)}
lemma smooth_cut {K : Set (Space n)} (hK : IsCompact K)
    (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ c : Space n → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ U ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 x, c z = 1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hs
  obtain ⟨c,hc,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ, Space n) hK.isClosed hKL
  have hcL : Function.support c ⊆ L := fun z h => by
    by_contra hn
    exact h (hz z hn)
  exact ⟨c, contMDiff_iff_contDiff.mp c.contMDiff,
    HasCompactSupport.of_support_subset_isCompact hL hcL,
    (closure_minimal hcL hL.isClosed).trans hLU,
    fun _ hx => hc.filter_mono (nhds_le_nhdsSet hx)⟩
private lemma det_row (i : Fin n) (v : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).updateRow i v).det = v i := by
  have h : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℝ) k) = v := by
    ext j
    simp [Finset.sum_apply, Matrix.one_apply]
  simpa only [h, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℝ) i v
lemma cutoff_jacobian (hU : IsOpen U) (g : Space n → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) (i : Fin n) :
    ∃ u : Space n → Space n, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      ∀ x, LinearMap.det (fderiv ℝ u x).toLinearMap =
        fderiv ℝ g x (EuclideanSpace.single i 1) := by
  obtain ⟨c,cs,cc,cu,ce⟩ := smooth_cut hc hU hs
  let u : Space n → Space n := fun x => WithLp.toLp 2
    (fun j => if j = i then g x else c x * x j)
  have hu (x : Space n) (j : Fin n) : u x j =
      if j = i then g x else c x * x j := rfl
  have us : ContDiff ℝ ∞ u := by
    apply contDiff_euclidean.mpr
    intro j
    by_cases hj : j = i
    · simp only [hu, if_pos hj]
      exact hg
    · simp only [hu, if_neg hj]
      exact cs.mul (contDiff_euclidean.mp (contDiff_id : ContDiff ℝ ∞ (id : Space n → Space n)) j)
  have hsub : tsupport u ⊆ tsupport g ∪ tsupport c := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra hn
    simp only [mem_union, not_or] at hn
    apply hx
    ext j
    simp [hu, image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2]
  refine ⟨u, us, (IsCompact.union hc cc).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (union_subset hs cu), ?_⟩
  intro x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A := LinearMap.toMatrix b b (fderiv ℝ u x).toLinearMap
  have entry (j k : Fin n) : A j k =
      fderiv ℝ (fun z => u z j) x (EuclideanSpace.single k 1) := by
    have hh := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
      (us.differentiable (by simp) x).hasFDerivAt
    change A j k = fderiv ℝ ((EuclideanSpace.proj j) ∘ u) x _
    rw [hh.fderiv]
    simp [A, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hi (k : Fin n) : A i k = fderiv ℝ g x (EuclideanSpace.single k 1) := by
    rw [entry]
    simp only [hu, if_true]
  rw [← LinearMap.det_toMatrix b]
  change A.det = _
  by_cases hx : x ∈ tsupport g
  · have he : A = (1 : Matrix (Fin n) (Fin n) ℝ).updateRow i (A i) := by
      ext j k
      by_cases hj : j = i
      · subst j
        simp
      rw [Matrix.updateRow_ne hj, entry]
      have hnear : (fun z => u z j) =ᶠ[𝓝 x] (EuclideanSpace.proj j : Space n →L[ℝ] ℝ) := by
        filter_upwards [ce x hx] with z hz
        simp [hu, hj, hz]
      rw [hnear.fderiv_eq, ContinuousLinearMap.fderiv]
      simp [Matrix.one_apply]
    exact (congrArg Matrix.det he).trans ((det_row i (A i)).trans (hi i))
  · have hz := fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
    rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by rw [hi, hz]; rfl), hz]
    rfl
end
section
variable {n : ℕ} {U : Set (Space n)}
private lemma segment_diff (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (x y : Space n) :
    fderiv ℝ (fun z => ∫ t in Icc (0:ℝ) 1, a (z + t • y)) x y =
      a (x + y) - a x := by
  let A : Space n × ℝ → ℝ := fun p => a (p.1 + p.2 • y)
  have hc : ContDiff ℝ ∞ A := ha.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have hd := ha.differentiable (by simp)
  have e (t : ℝ) :
      fderiv ℝ (fun z => A (z,t)) x y = fderiv ℝ a (x + t • y) y := by
    have h := (hd (x + t • y)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • y))
    rw [show fderiv ℝ (fun z => A (z,t)) x = _ from h.fderiv]
    rfl
  change fderiv ℝ (fun z => ∫ t in Icc (0:ℝ) 1, A (z,t)) x y = _
  rw [param_apply isCompact_Icc hc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [e]
  have hpath (t : ℝ) : HasDerivAt (fun s : ℝ => a (x + s • y))
      (fderiv ℝ a (x + t • y) y) t := by
    have hv : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa using (((hasDerivAt_id' t).smul_const y).const_add x)
    exact (hd (x + t • y)).hasFDerivAt.comp_hasDerivAt t hv
  have hc' : Continuous (fun t : ℝ => fderiv ℝ a (x + t • y) y) :=
    ((ha.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t)
    (hc'.intervalIntegrable _ _)]
  simp
private lemma split_step {P : Space n × Space n → ℝ} (hp : ContDiff ℝ ∞ P)
    (x y : Space n) :
    (∑ i : Fin n, fderiv ℝ (fun z => y i * P (z,y)) x (EuclideanSpace.single i 1)) =
      fderiv ℝ (fun z => P (z,y)) x y := by
  have hd : DifferentiableAt ℝ (fun z => P (z,y)) x :=
    (hp.differentiable (by simp) (x,y)).comp x (hasFDerivAt_prodMk_left x y).differentiableAt
  have h : (∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ)) = y := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i : Fin n, fderiv ℝ (fun z => P (z,y)) x (y i • EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_const_mul hd, map_smul]
      rfl
    _ = _ := by rw [← map_sum, h]
private lemma endpoint_integral {K : Set (Space n)} (hK : IsCompact K)
    {f b : Space n → ℝ} (hf : Continuous f) (hb : Continuous b)
    (sf : tsupport f ⊆ K) (sb : tsupport b ⊆ K) (x : Space n) :
    (∫ y in (fun p : Space n × Space n => p.1 - p.2) '' (K ×ˢ K),
      f x * b (x + y) - f (x-y) * b x) =
    f x * (∫ z, b z) - (∫ z, f z) * b x := by
  let L := (fun p : Space n × Space n => p.1 - p.2) '' (K ×ˢ K)
  have hl : IsCompact L := (hK.prod hK).image (continuous_fst.sub continuous_snd)
  have h₁ (y : Space n) (hy : y ∉ L) : f x * b (x+y) = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    exact hy ⟨(x+y,x), ⟨sb (subset_closure h₂), sf (subset_closure h₁)⟩, by simp⟩
  have h₂ (y : Space n) (hy : y ∉ L) : f (x-y) * b x = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    exact hy ⟨(x,x-y), ⟨sb (subset_closure h₂), sf (subset_closure h₁)⟩, by simp⟩
  have c₁ : Continuous (fun y => f x * b (x+y)) := by fun_prop
  have c₂ : Continuous (fun y => f (x-y) * b x) := by fun_prop
  rw [integral_sub (c₁.continuousOn.integrableOn_compact hl)
    (c₂.continuousOn.integrableOn_compact hl),
    setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂,
    integral_const_mul, integral_mul_const, integral_add_left_eq_self b,
    integral_sub_left_eq_self f]
set_option maxHeartbeats 1200000 in
lemma local_flux {K : Set (Space n)} (hK : IsCompact K) (hconv : Convex ℝ K)
    {f b : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (sf : tsupport f ⊆ K) (sb : tsupport b ⊆ K) (ib : ∫ z, b z = 1) :
    ∃ g : Fin n → Space n → ℝ, (∀ i, ContDiff ℝ ∞ (g i) ∧ tsupport (g i) ⊆ K) ∧
      ∀ x, (∑ i, fderiv ℝ (g i) x (EuclideanSpace.single i 1)) =
        f x - (∫ z, f z) * b x := by
  let L := (fun p : Space n × Space n => p.1 - p.2) '' (K ×ˢ K)
  have hl : IsCompact L := (hK.prod hK).image (continuous_fst.sub continuous_snd)
  let a := fun y z : Space n => f (z-y) * b z
  let A := fun p : (Space n × Space n) × ℝ => a p.1.2 (p.1.1 + p.2 • p.1.2)
  let P := fun p : Space n × Space n => ∫ t in Icc (0:ℝ) 1, A (p,t)
  have hA : ContDiff ℝ ∞ A := by unfold A a; fun_prop
  have hp : ContDiff ℝ ∞ P := param_smooth isCompact_Icc hA
  let B := fun (i : Fin n) (p : Space n × Space n) => p.2 i * P p
  have hB (i : Fin n) : ContDiff ℝ ∞ (B i) :=
    ((contDiff_euclidean.mp (contDiff_snd :
      ContDiff ℝ ∞ (@Prod.snd (Space n) (Space n)))) i).mul hp
  let g := fun (i : Fin n) (x : Space n) => ∫ y in L, B i (x,y)
  refine ⟨g, fun i => ⟨param_smooth hl (hB i), ?_⟩, ?_⟩
  · apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hz (y : Space n) : P (x,y) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      change f (x + t • y - y) * b (x + t • y) = 0
      by_contra h
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
      have hh := hconv (sf (subset_closure h₁)) (sb (subset_closure h₂))
        ht.1 (sub_nonneg.mpr ht.2) (by ring : t + (1 - t) = 1)
      apply hn
      convert hh using 1
      module
    exact hx (by simp [g, B, hz])
  · intro x
    have e (i : Fin n) : fderiv ℝ (g i) x (EuclideanSpace.single i 1) =
        ∫ y in L, fderiv ℝ (fun z => B i (z,y)) x (EuclideanSpace.single i 1) :=
      param_apply hl (hB i) x _
    simp_rw [e]
    rw [← integral_finsetSum _ (fun i _ => param_int hl (hB i) x (EuclideanSpace.single i 1))]
    have he := endpoint_integral hK hf.continuous hb.continuous sf sb x
    rw [ib, mul_one] at he
    refine Eq.trans ?_ he
    apply setIntegral_congr_fun hl.measurableSet
    intro y _
    have ha : ContDiff ℝ ∞ (a y) := by unfold a; fun_prop
    refine (split_step hp x y).trans ?_
    exact (segment_diff (a y) ha x y).trans (by simp [a])
end
section
variable {n : ℕ} {U : Set (Space n)}
variable {T : Type} [AddCommGroup T] [Module ℝ T]
private lemma extend_formula (Q : (Space n → ℝ) →ₗ[ℝ] T) (c : T)
    (hloc : ∀ x ∈ U, ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧
      ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ V →
        Q f = (∫ z, f z) • c)
    {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) : Q f = (∫ z, f z) • c := by
  let R := fun V : Set (Space n) => ∀ g : Space n → ℝ,
    ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ V → Q g = (∫ z, g z) • c
  let P := fun s : Set (Space n) => ∃ V, IsOpen V ∧ s ⊆ V ∧ R V
  have hh : P (tsupport f) := by
    refine IsCompact.induction_on (p := P) hc ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, Subset.rfl, fun g _ _ hg => ?_⟩
      have h : g = 0 := funext fun x => image_eq_zero_of_notMem_tsupport
        (fun hx => (hg hx).elim)
      simp [h]
    · rintro s t hst ⟨V,hV,ht,h⟩
      exact ⟨V,hV,hst.trans ht,h⟩
    · rintro s t ⟨V,hV,hsv,rv⟩ ⟨W,hW,htw,rw'⟩
      refine ⟨V ∪ W,hV.union hW,union_subset_union hsv htw,fun g hg cg sg => ?_⟩
      obtain ⟨a,ha,_,sa,ea⟩ := smooth_cut (IsCompact.diff cg hW) hV
        (show tsupport g \ W ⊆ V from fun x hx => (sg hx.1).resolve_right hx.2)
      let l := fun x => a x * g x
      let r := fun x => (1 - a x) * g x
      have sl : ContDiff ℝ ∞ l := ha.mul hg
      have sr : ContDiff ℝ ∞ r := (contDiff_const.sub ha).mul hg
      have cl : HasCompactSupport l := IsCompact.of_isClosed_subset cg
        (isClosed_tsupport _) tsupport_mul_subset_right
      have cr : HasCompactSupport r := IsCompact.of_isClosed_subset cg
        (isClosed_tsupport _) tsupport_mul_subset_right
      have rs : tsupport r ⊆ W := by
        intro x hx
        by_contra hn
        have hx' : x ∈ tsupport g := tsupport_mul_subset_right hx
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
        filter_upwards [ea x ⟨hx',hn⟩] with z hz
        simp [r, hz]
      have hgr : g = l + r := by ext x; simp [l,r]; ring
      rw [hgr, map_add, rv l sl cl (tsupport_mul_subset_left.trans sa), rw' r sr cr rs,
        ← add_smul]
      exact congrArg (fun t : ℝ => t • c)
        (integral_add (sl.continuous.integrable_of_hasCompactSupport cl)
          (sr.continuous.integrable_of_hasCompactSupport cr)).symm
    · intro x hx
      obtain ⟨V,hV,hxv,h⟩ := hloc x (hs hx)
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxv), V,hV,Subset.rfl,h⟩
  obtain ⟨V,_,hv,h⟩ := hh
  exact h f hf hc hv
private lemma unit_bump {x : Space n} {V : Set (Space n)} (hv : V ∈ 𝓝 x) :
    ∃ b : Space n → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ V ∧ (∫ z, b z) = 1 := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  let b : ContDiffBump x := ⟨r/2, r, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, ?_, ?_, b.integral_normed⟩
  · rw [HasCompactSupport, b.tsupport_normed_eq]
    exact isCompact_closedBall _ _
  · rw [b.tsupport_normed_eq]
    exact h
private lemma uniform_formula (hconn : IsConnected U)
    (Q : (Space n → ℝ) →ₗ[ℝ] T)
    (hloc : ∀ x ∈ U, ∃ c : T, ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧
      ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ V →
        Q f = (∫ z, f z) • c) :
    ∃ c : T, ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → Q f = (∫ z, f z) • c := by
  choose! c V ho hx he using hloc
  obtain ⟨x₀,h₀⟩ := hconn.nonempty
  have hconst (x : Space n) (hu : x ∈ U) : c x = c x₀ := by
    refine hconn.isPreconnected.induction₂ (fun x y => c x = c y) ?_
      (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ h => h.symm) hu h₀
    intro z hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((ho z hz).mem_nhds (hx z hz))] with y hy hyz
    obtain ⟨b,hb,cb,sb,ib⟩ := unit_bump (inter_mem ((ho z hz).mem_nhds hyz)
      ((ho y hy).mem_nhds (hx y hy)))
    have hh := (he z hz b hb cb (sb.trans inter_subset_left)).symm.trans
      (he y hy b hb cb (sb.trans inter_subset_right))
    simpa [ib] using hh
  refine ⟨c x₀, fun f hf hc hs => extend_formula Q _ ?_ hf hc hs⟩
  intro x hu
  rw [← hconst x hu]
  exact ⟨V x, ho x hu, hx x hu, he x hu⟩
set_option maxHeartbeats 1500000 in
lemma divergence_representation (hu : IsOpen U) (hc : IsConnected U)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (sf : tsupport f ⊆ U) (hi : ∫ z in U, f z = 0) :
    ∃ g : Fin n → Space n → ℝ,
      (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ U) ∧
      ∀ x, (∑ i, fderiv ℝ (g i) x (EuclideanSpace.single i 1)) = f x := by
  let D : Submodule ℝ (Space n → ℝ) := {
    carrier := {a | ∃ g : Fin n → Space n → ℝ,
      (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ U) ∧
      ∀ x, (∑ i, fderiv ℝ (g i) x (EuclideanSpace.single i 1)) = a x}
    zero_mem' := by
      exact ⟨fun _ _ => 0, fun _ => ⟨contDiff_const, by simp [HasCompactSupport], by simp⟩, by simp⟩
    add_mem' := by
      rintro a b ⟨g,hg,eg⟩ ⟨k,hk,ek⟩
      refine ⟨fun i => g i + k i, fun i => ⟨(hg i).1.add (hk i).1,
        (hg i).2.1.add (hk i).2.1, (tsupport_add _ _).trans
          (union_subset (hg i).2.2 (hk i).2.2)⟩, fun x => ?_⟩
      rw [Pi.add_apply, ← eg x, ← ek x, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_add ((hg i).1.differentiable (by simp) x)
        ((hk i).1.differentiable (by simp) x)]
      rfl
    smul_mem' := by
      rintro r a ⟨g,hg,eg⟩
      refine ⟨fun i => r • g i, fun i => ⟨contDiff_const.smul (hg i).1,
        (hg i).2.1.smul_left, (tsupport_smul_subset_right (fun _ => r) (g i)).trans
          (hg i).2.2⟩, fun x => ?_⟩
      rw [Pi.smul_apply, ← eg x, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_const_smul_field]
      rfl }
  suffices f ∈ D from this
  have loc : ∀ x ∈ U, ∃ c : (Space n → ℝ) ⧸ D, ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧
      ∀ a : Space n → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ V →
        D.mkQ a = (∫ z, a z) • c := by
    intro x hx
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
    obtain ⟨b,hb,_,sb,ib⟩ := unit_bump (closedBall_mem_nhds x hr)
    refine ⟨D.mkQ b, ball x r, isOpen_ball, mem_ball_self hr, fun a ha _ sa => ?_⟩
    obtain ⟨g,hg,eg⟩ := local_flux (isCompact_closedBall x r) (convex_closedBall x r)
      ha hb (sa.trans ball_subset_closedBall) sb ib
    rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g, fun i => ⟨(hg i).1, (isCompact_closedBall x r).of_isClosed_subset
      (isClosed_tsupport _) (hg i).2, (hg i).2.trans h⟩, eg⟩
  obtain ⟨c,hc'⟩ := uniform_formula hc D.mkQ loc
  have he := hc' f hf cf sf
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (sf h)))] at hi
  rw [hi, zero_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact he
theorem finite_jacobians (hu : IsOpen U) (hc : IsConnected U)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (sf : tsupport f ⊆ U) (hi : ∫ z in U, f z = 0) :
    ∃ u : Fin n → Space n → Space n,
      (∀ i, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i) ∧ tsupport (u i) ⊆ U) ∧
      ∀ x, (∑ i, LinearMap.det (fderiv ℝ (u i) x).toLinearMap) = f x := by
  obtain ⟨g,hg,eg⟩ := divergence_representation hu hc f hf cf sf hi
  choose u h c s e using fun i => cutoff_jacobian hu (g i) (hg i).1 (hg i).2.1 (hg i).2.2 i
  exact ⟨u, fun i => ⟨h i, c i, s i⟩, fun x =>
    (Finset.sum_congr rfl (fun i _ => e i x)).trans (eg x)⟩
end
section
variable {n : ℕ} {U : Set (Space n)}
set_option maxHeartbeats 1000000 in
lemma localize_visible (hu : IsOpen U) (f : Space n → ℝ) (cf : HasCompactSupport f)
    (c : Space n) (hc : c ∈ U)
    (hvis : ∀ y ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, c + t • (y - c) ∈ U)
    (u : Space n → Space n) (du : ContDiff ℝ ∞ u) (cu : HasCompactSupport u)
    (eq : ∀ x, LinearMap.det (fderiv ℝ u x).toLinearMap = f x) :
    ∃ v : Space n → Space n, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧
      ∀ x, LinearMap.det (fderiv ℝ v x).toLinearMap = f x := by
  let S := (fun p : Space n × ℝ => c + p.2 • (p.1 - c)) '' (tsupport f ×ˢ Icc (0:ℝ) 1)
  have hs : IsCompact S := (IsCompact.prod cf isCompact_Icc).image (by fun_prop)
  have hsU : insert c S ⊆ U := by
    rintro z (rfl | ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩)
    · exact hc
    · exact hvis y hy t ht
  obtain ⟨b,hb,cb,sb,eb⟩ := smooth_cut (hs.insert c) hu hsU
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp
    (show {z | b z = 1} ∈ 𝓝 c from eb c (mem_insert _ _))
  obtain ⟨R,hR,hr⟩ := (show IsCompact (tsupport u) from cu).isBounded.subset_ball_lt 0 c
  let r := fun x => 1 + R / δ * (1 - b x)^2
  let p := fun x => c + r x • (x - c)
  have pr (x) : 1 ≤ r x := by unfold r; exact le_add_of_nonneg_right (by positivity)
  have pd : ContDiff ℝ ∞ p := by unfold p r; fun_prop
  have supp : tsupport (u ∘ p) ⊆ tsupport b := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x h
    by_contra hx
    have hz := image_eq_zero_of_notMem_tsupport hx
    have hδx : δ ≤ dist x c := by
      by_contra! hlt
      have : b x = 1 := he (mem_ball.mpr hlt)
      exact zero_ne_one (hz.symm.trans this)
    have hpx : R ≤ dist (p x) c := by
      rw [dist_eq_norm, show p x - c = r x • (x-c) by simp [p],
        norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (pr x)),
        ← dist_eq_norm]
      calc
        R = (R / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ r x * dist x c := mul_le_mul (by simp [r, hz]) hδx hδ.le
          (zero_le_one.trans (pr x))
    exact h (image_eq_zero_of_notMem_tsupport (f := u) (x := p x) (fun hm => not_lt_of_ge hpx (hr hm)))
  refine ⟨u ∘ p, du.comp pd, IsCompact.of_isClosed_subset cb (isClosed_tsupport _) supp,
    supp.trans sb, fun x => ?_⟩
  by_cases hx : x ∈ S
  · have hn : u ∘ p =ᶠ[𝓝 x] u := by
      filter_upwards [eb x (mem_insert_of_mem _ hx)] with z hz
      simp [p, r, hz]
    rw [hn.fderiv_eq, eq]
  · have hx₀ : x ∉ tsupport f :=
      fun h => hx ⟨(x,1), ⟨h,by simp⟩,by simp⟩
    have hp₀ : p x ∉ tsupport f := by
      intro h
      have hrx := lt_of_lt_of_le zero_lt_one (pr x)
      apply hx
      refine ⟨(p x, (r x)⁻¹), ⟨h, inv_nonneg.mpr hrx.le, inv_le_one_of_one_le₀ (pr x)⟩, ?_⟩
      change c + (r x)⁻¹ • (p x - c) = x
      simp [p, inv_smul_smul₀ hrx.ne']
    rw [fderiv_comp x (du.differentiable (by simp) _) (pd.differentiable (by simp) _)]
    change LinearMap.det ((fderiv ℝ u (p x)).toLinearMap.comp (fderiv ℝ p x).toLinearMap) = _
    rw [LinearMap.det_comp, eq, image_eq_zero_of_notMem_tsupport hp₀, zero_mul,
      image_eq_zero_of_notMem_tsupport hx₀]
end
section
variable {n : ℕ}
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ u v : Space n → Space n,
    ContDiff ℝ ∞ u → tsupport u ⊆ ball 0 1 →
    ContDiff ℝ ∞ v → tsupport v ⊆ ball 0 1 →
    ∃ w g : Space n → Space n, ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ g ∧
      (∀ y ≠ 0, g y = w (inversion 0 1 y)) ∧
      ∀ x, LinearMap.det (fderiv ℝ w x).toLinearMap =
        LinearMap.det (fderiv ℝ u x).toLinearMap + LinearMap.det (fderiv ℝ v x).toLinearMap
lemma chart_zero (hn : 2 ≤ n) {w g : Space n → Space n}
    (dw : ContDiff ℝ ∞ w) (dg : ContDiff ℝ ∞ g)
    (link : ∀ y ≠ 0, g y = w (inversion 0 1 y))
    (hw : ∀ x, 1 < ‖x‖ → LinearMap.det (fderiv ℝ w x).toLinearMap = 0)
    (y : Space n) (hy : ‖y‖ < 1) :
    LinearMap.det (fderiv ℝ g y).toLinearMap = 0 := by
  have hz (z : Space n) (hz₀ : z ≠ 0) (hz₁ : ‖z‖ < 1) :
      LinearMap.det (fderiv ℝ g z).toLinearMap = 0 := by
    have hh : g =ᶠ[𝓝 z] w ∘ inversion 0 1 := by
      filter_upwards [isOpen_ne.mem_nhds hz₀] with p hp
      exact link p hp
    have hi : DifferentiableAt ℝ (inversion 0 1) z :=
      (differentiableAt_const (0 : Space n)).inversion (differentiableAt_const (1:ℝ)) differentiableAt_id hz₀
    have hnorm : 1 < ‖inversion 0 1 z‖ := by
      rw [← dist_zero_right, dist_inversion_center, dist_zero_right, one_pow, one_div]
      exact one_lt_inv₀ (norm_pos_iff.mpr hz₀) |>.mpr hz₁
    rw [hh.fderiv_eq, fderiv_comp _ (dw.differentiable (by simp) _) hi]
    change LinearMap.det ((fderiv ℝ w _).toLinearMap.comp
      (fderiv ℝ (inversion 0 1) z).toLinearMap) = _
    rw [LinearMap.det_comp, hw _ hnorm, zero_mul]
  by_cases h : y = 0
  · subst y
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hj : Continuous (fun z => LinearMap.det (fderiv ℝ g z).toLinearMap) :=
      ContinuousLinearMap.continuous_det.comp (dg.continuous_fderiv (by simp))
    have ev : (fun z => LinearMap.det (fderiv ℝ g z).toLinearMap) =ᶠ[𝓝[≠] (0 : Space n)]
        (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (0 : Space n) zero_lt_one)] with z hz' hzb
      exact hz z hz' (by simpa using mem_ball.mp hzb)
    exact tendsto_nhds_unique (hj.continuousAt.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ev.symm)
  exact hz y h hy
set_option maxHeartbeats 1000000 in
lemma cap (hn : 2 ≤ n) {w g : Space n → Space n}
    (dw : ContDiff ℝ ∞ w) (dg : ContDiff ℝ ∞ g)
    (link : ∀ y ≠ 0, g y = w (inversion 0 1 y))
    (hw : ∀ x, 1 < ‖x‖ → LinearMap.det (fderiv ℝ w x).toLinearMap = 0) :
    ∃ h : Space n → Space n, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      ∀ x, LinearMap.det (fderiv ℝ h x).toLinearMap =
        LinearMap.det (fderiv ℝ w x).toLinearMap := by
  let b : ContDiffBump (0 : Space n) := ⟨3,4,by norm_num,by norm_num⟩
  let q := fun x => b x • inversion 0 1 x
  let h := fun x => if ‖x‖ < 2 then w x else g (q x)
  have he (x : Space n) (hx : ‖x‖ < 3) : h x = w x := by
    unfold h
    split
    · rfl
    · rename_i h₂
      have h₀ : x ≠ 0 := by intro e; simp [e] at h₂
      have hq : q x = inversion 0 1 x := by
        have h₃ : x ∈ closedBall (0 : Space n) b.rIn := by
          rw [mem_closedBall, dist_zero_right]
          exact hx.le
        simp [q,b.one_of_mem_closedBall h₃]
      have hne : inversion 0 1 x ≠ 0 := mt (inversion_eq_center one_ne_zero).mp h₀
      rw [hq, link _ hne, inversion_inversion _ one_ne_zero]
  have hlo (x : Space n) (hx : ‖x‖ < 2) : h =ᶠ[𝓝 x] w := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < 3 by linarith))] with z hz
    exact he z hz
  have hhi (x : Space n) (hx : 1 < ‖x‖) : h =ᶠ[𝓝 x] g ∘ q := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with z hz
    have hz' : 1 < ‖z‖ := hz
    by_cases hz₂ : ‖z‖ < 2
    · have h₃ : z ∈ closedBall (0 : Space n) b.rIn := by
        rw [mem_closedBall, dist_zero_right]
        exact le_trans hz₂.le (by change (2:ℝ) ≤ 3; norm_num)
      have hne : inversion 0 1 z ≠ 0 := mt (inversion_eq_center one_ne_zero).mp
        (norm_pos_iff.mp (by linarith))
      rw [he z (by linarith), Function.comp_apply,
        show q z = inversion 0 1 z by simp [q,b.one_of_mem_closedBall h₃],
        link _ hne, inversion_inversion _ one_ne_zero]
    · simp [h, hz₂]
  have hq (x : Space n) (hx : 1 < ‖x‖) : ContDiffAt ℝ ∞ q x :=
    b.contDiff.contDiffAt.smul (contDiffAt_const.inversion contDiffAt_const contDiffAt_id
      (norm_pos_iff.mp (by linarith)))
  have dh : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge ‖x‖ 2 with hx | hx
    · exact dw.contDiffAt.congr_of_eventuallyEq (hlo x hx)
    · exact (dg.contDiffAt.comp x (hq x (by linarith))).congr_of_eventuallyEq
        (hhi x (by linarith))
  refine ⟨fun x => h x - g 0, dh.sub contDiff_const, ?_, fun x => ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 4)
    intro x hx
    by_contra hn'
    rw [mem_closedBall, dist_zero_right, not_le] at hn'
    have hb : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hn'.le)
    exact hx (by simp [h, q, hb, show ¬ ‖x‖ < 2 by linarith])
  rw [fderiv_sub_const]
  rcases lt_or_ge ‖x‖ 2 with hx | hx
  · rw [(hlo x hx).fderiv_eq]
  have hx' : 1 < ‖x‖ := by linarith
  have small : ‖q x‖ < 1 := by
    rw [show q x = b x • inversion 0 1 x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg, ← dist_zero_right (inversion _ _ _), dist_inversion_center,
      dist_zero_right, one_pow, ← mul_div_assoc, mul_one]
    exact (div_lt_one (by linarith)).mpr (lt_of_le_of_lt b.le_one hx')
  rw [(hhi x hx').fderiv_eq, fderiv_comp _ (dg.differentiable (by simp) _)
    ((hq x hx').differentiableAt (by simp)), hw x hx']
  change LinearMap.det ((fderiv ℝ g (q x)).toLinearMap.comp (fderiv ℝ q x).toLinearMap) = _
  rw [LinearMap.det_comp, chart_zero hn dw dg link hw _ small, zero_mul]
lemma add_unit (h : H1) (n : ℕ) (hn : 2 ≤ n) (u v : Space n → Space n)
    (du : ContDiff ℝ ∞ u) (su : tsupport u ⊆ ball 0 1)
    (dv : ContDiff ℝ ∞ v) (sv : tsupport v ⊆ ball 0 1) :
    ∃ w : Space n → Space n, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∀ x, LinearMap.det (fderiv ℝ w x).toLinearMap =
        LinearMap.det (fderiv ℝ u x).toLinearMap + LinearMap.det (fderiv ℝ v x).toLinearMap := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨w,g,dw,dg,link,e⟩ := h n hn u v du su dv sv
  have hw (x : Space n) (hx : 1 < ‖x‖) :
      LinearMap.det (fderiv ℝ w x).toLinearMap = 0 := by
    have hb : x ∉ ball (0 : Space n) 1 := by simpa using not_lt.mpr hx.le
    rw [e, fderiv_of_notMem_tsupport ℝ (mt (@su x) hb), fderiv_of_notMem_tsupport ℝ (mt (@sv x) hb)]
    simp
  obtain ⟨z,dz,cz,ez⟩ := cap hn dw dg link hw
  exact ⟨z,dz,cz,fun x => (ez x).trans (e x)⟩
end
section
variable {n m : ℕ} {U K : Set (Space n)}
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ U : Set (Space n), IsOpen U → IsConnected U →
    ∀ K : Set (Space n), IsCompact K → K ⊆ U →
    (¬ ∃ c ∈ U, ∀ y ∈ K, ∀ t ∈ Icc (0:ℝ) 1, c + t • (y - c) ∈ U) →
    ∀ R : ℝ, 0 < R →
    ∃ (m : ℕ) (I D : Set (Space n)) (V : Fin m → Set (Space n)) (q : Fin m → Space n),
      IsOpen I ∧ K ⊆ I ∧ closure I ⊆ D ∧ IsCompact D ∧ D ⊆ U ∧
      (∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧ closure (V i) ⊆ U \ K) ∧
      (∀ x ∈ D, x ∈ I ∨ ∃ i, x ∈ V i) ∧
      ∀ (x : Space n) (a : ℝ) (w : Fin m → ℝ),
        0 ≤ a → (x ∉ I → a = 0) → (∀ i, 0 ≤ w i) → (∀ i, x ∉ V i → w i = 0) →
        let s := a + ∑ i, w i
        let z := s⁻¹ • (a • x + ∑ i, w i • q i)
        0 < s →
        (x ∈ D → x ∉ K → z ∉ K) ∧
        (x ∉ D → ‖z‖ ≤ R → ∃ A : Finset (Fin m), A.card < n ∧ ∀ i ∉ A, x ∉ closure (V i))
lemma through_fewer {A : Finset (Fin m)} (hA : A.card < n) {x : Space n}
    (b : Space n → (A → ℝ)) (db : DifferentiableAt ℝ b x)
    (g : (A → ℝ) → Space n) (dg : DifferentiableAt ℝ g (b x)) :
    LinearMap.det (fderiv ℝ (g ∘ b) x).toLinearMap = 0 := by
  rw [fderiv_comp x dg db]
  by_contra hn
  have he := (LinearMap.equivOfDetNeZero _ hn).injective
  have h : Function.Injective (fderiv ℝ b x).toLinearMap := by
    intro y z hy
    exact he (congrArg (fderiv ℝ g (b x)) hy)
  have := LinearMap.finrank_le_finrank_of_injective h
  simp only [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_coe] at this
  exact hA.not_ge this
lemma smooth_mask {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℝ} {p : E → Space n} {u : Space n → Space n} {b : ℝ → ℝ}
    (ds : ContDiff ℝ ∞ s) (dp : ContDiff ℝ ∞ p) (du : ContDiff ℝ ∞ u)
    (db : ContDiff ℝ ∞ b) (hb : ∀ᶠ t in 𝓝 (0:ℝ), b t = 0) :
    ContDiff ℝ ∞ (fun x => b (s x) • u ((s x)⁻¹ • p x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : s x = 0
  · apply (contDiffAt_const (c := (0 : Space n))).congr_of_eventuallyEq
    have hs : Tendsto s (𝓝 x) (𝓝 0) := hx ▸ ds.continuous.continuousAt (x := x)
    filter_upwards [hs.eventually hb] with z hz
    simp [hz]
  · exact (db.comp ds).contDiffAt.smul
      (du.contDiffAt.comp x ((ds.contDiffAt.inv hx).smul dp.contDiffAt))
lemma few_labels {u : Space n → Space n} {b : ℝ → ℝ} {a : Space n → ℝ}
    {w : Fin m → Space n → ℝ} (q : Fin m → Space n) (x : Space n)
    (du : ContDiff ℝ ∞ u) (db : ContDiff ℝ ∞ b)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), b t = 0)
    (dw : ∀ i, ContDiff ℝ ∞ (w i)) (ha : x ∉ tsupport a)
    (A : Finset (Fin m)) (hA : A.card < n) (hw : ∀ i ∉ A, x ∉ tsupport (w i)) :
    LinearMap.det (fderiv ℝ (fun z =>
      b (a z + ∑ i, w i z) • u ((a z + ∑ i, w i z)⁻¹ •
        (a z • z + ∑ i, w i z • q i))) x).toLinearMap = 0 := by
  let W : Space n → (A → ℝ) := fun z i => w i z
  let G : (A → ℝ) → Space n := fun r =>
    b (∑ i, r i) • u ((∑ i, r i)⁻¹ • ∑ i, r i • q i)
  have hW : ContDiff ℝ ∞ W := contDiff_pi.mpr fun i => dw i
  have hG : ContDiff ℝ ∞ G := by
    refine smooth_mask (s := fun r : A → ℝ => ∑ i, r i)
      (p := fun r : A → ℝ => ∑ i, r i • q i) ?_ ?_ du db hb <;> fun_prop
  have hnear : (fun z =>
      b (a z + ∑ i, w i z) • u ((a z + ∑ i, w i z)⁻¹ •
        (a z • z + ∑ i, w i z • q i))) =ᶠ[𝓝 x] G ∘ W := by
    have hh : ∀ᶠ z in 𝓝 x, ∀ i, i ∉ A → w i z = 0 := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ A
      · exact Eventually.of_forall fun _ h => (h hi).elim
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (hw i hi)] with z hz
      exact fun _ => hz
    filter_upwards [hh, notMem_tsupport_iff_eventuallyEq.mp ha] with z hz hza
    have e₁ : ∑ i, w i z = ∑ i : A, w i z :=
      (Finset.sum_subset (Finset.subset_univ A) (fun i _ h => hz i h)).symm.trans
        (A.sum_subtype (fun _ => Iff.rfl) (fun i => w i z))
    have e₂ : ∑ i, w i z • q i = ∑ i : A, w i z • q i := by
      rw [← A.sum_subtype (fun _ => Iff.rfl) (fun i => w i z • q i)]
      exact (Finset.sum_subset (Finset.subset_univ A)
        (fun i _ h => by rw [hz i h, zero_smul])).symm
    change a z = 0 at hza
    simp only [hza, zero_add, zero_smul, e₁, e₂]
    rfl
  rw [hnear.fderiv_eq]
  exact through_fewer hA W (hW.differentiable (by simp) x) G
    (hG.differentiable (by simp) _)
lemma scalar_gate {S : Set ℝ} (hc : IsCompact S) (hs : S ⊆ Ioi 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ᶠ t in 𝓝 (0:ℝ), b t = 0) ∧
      ∀ t ∈ S, ∀ᶠ s in 𝓝 t, b s = 1 := by
  obtain ⟨L,hL,hSL,hL₀⟩ := exists_compact_between hc isOpen_Ioi hs
  obtain ⟨b,he,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ, ℝ) hc.isClosed hSL
  refine ⟨b, contMDiff_iff_contDiff.mp b.contMDiff, ?_, fun _ ht =>
    he.filter_mono (nhds_le_nhdsSet ht)⟩
  filter_upwards [hL.isClosed.isOpen_compl.mem_nhds
    (show (0:ℝ) ∈ Lᶜ from fun h => lt_irrefl (0:ℝ) (hL₀ h))] with z hz'
  exact hz z hz'
set_option maxHeartbeats 2300000 in
lemma localize_by_cover (topo : H2) (hn : 2 ≤ n) (ho : IsOpen U) (hc : IsConnected U)
    (f : Space n → ℝ) (cf : HasCompactSupport f) (sf : tsupport f ⊆ U)
    (hnv : ¬ ∃ c ∈ U, ∀ y ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, c + t • (y - c) ∈ U)
    (u : Space n → Space n) (du : ContDiff ℝ ∞ u) (cu : HasCompactSupport u)
    (eq : ∀ x, LinearMap.det (fderiv ℝ u x).toLinearMap = f x) :
    ∃ v : Space n → Space n, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧
      ∀ x, LinearMap.det (fderiv ℝ v x).toLinearMap = f x := by
  obtain ⟨R,hR,hr⟩ := (show IsCompact (tsupport u) from cu).isBounded.subset_ball_lt 0 0
  obtain ⟨l,I,D,V,q,oi,ki,id',cd,sd,hv,cover,rule⟩ :=
    topo n hn U ho hc (tsupport f) cf sf hnv R hR
  obtain ⟨a,sa,da,ra⟩ := oi.exists_contDiff_support_eq (n := ⊤)
  choose w sw dw rw' using fun i => (hv i).1.exists_contDiff_support_eq (n := ⊤)
  let s := fun x => a x + ∑ i, w i x
  let p := fun x => a x • x + ∑ i, w i x • q i
  let z := fun x => (s x)⁻¹ • p x
  have ds : ContDiff ℝ ∞ s := da.add (ContDiff.sum fun i _ => dw i)
  have dp : ContDiff ℝ ∞ p := (da.smul contDiff_id).add
    (ContDiff.sum fun i _ => (dw i).smul contDiff_const)
  have ann (x) : 0 ≤ a x := (ra (mem_range_self x)).1
  have wnn (x i) : 0 ≤ w i x := (rw' i (mem_range_self x)).1
  have sn (x) : 0 ≤ s x := add_nonneg (ann x) (Finset.sum_nonneg fun i _ => wnn x i)
  have sp (x) (hx : x ∈ D) : 0 < s x := by
    rcases cover x hx with hi | ⟨i,hi⟩
    · have h : a x ≠ 0 := show x ∈ Function.support a by rwa [sa]
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (ann x) (Ne.symm h))
        (Finset.sum_nonneg fun i _ => wnn x i)
    · have h : w i x ≠ 0 := show x ∈ Function.support (w i) by rwa [sw]
      exact add_pos_of_nonneg_of_pos (ann x) (Finset.sum_pos'
        (fun i _ => wnn x i) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (wnn x i) (Ne.symm h)⟩)
  obtain ⟨b,db,bz,be⟩ := scalar_gate (cd.image ds.continuous)
    (by rintro _ ⟨x,hx,rfl⟩; exact sp x hx)
  let v := fun x => b (s x) • u (z x)
  have dv : ContDiff ℝ ∞ v := smooth_mask ds dp du db bz
  have az (x) (hx : x ∉ I) : a x = 0 := by
    by_contra h
    exact hx (sa ▸ (show x ∈ Function.support a from h))
  have wz (x i) (hx : x ∉ V i) : w i x = 0 := by
    by_contra h
    exact hx (by rw [← sw]; exact h)
  have ck : IsCompact (D ∪ ⋃ i, closure (V i)) :=
    cd.union (isCompact_iUnion fun i => (hv i).2.1)
  have sv : tsupport v ⊆ D ∪ ⋃ i, closure (V i) := by
    apply closure_minimal _ ck.isClosed
    intro x hx
    by_contra hn'
    have h₀ : a x = 0 := az x fun h => hn' (Or.inl (id' (subset_closure h)))
    have h₁ (i) : w i x = 0 := wz x i fun h =>
      hn' (Or.inr (mem_iUnion.mpr ⟨i,subset_closure h⟩))
    exact hx (by simp [v, s, h₀, h₁, bz.self_of_nhds])
  refine ⟨v,dv,ck.of_isClosed_subset (isClosed_tsupport _) sv,
    sv.trans (union_subset sd (iUnion_subset fun i => (hv i).2.2.trans sdiff_subset)), ?_⟩
  intro x
  have near (hd : x ∈ D) : v =ᶠ[𝓝 x] u ∘ z := by
    filter_upwards [ds.continuous.continuousAt.eventually (be (s x) ⟨x,hd,rfl⟩)] with y hy
    simp [v,hy]
  by_cases hk : x ∈ tsupport f
  · have hi := ki hk
    have hh : ∀ᶠ y in 𝓝 x, ∀ i, w i y = 0 := by
      apply eventually_all.mpr
      intro i
      filter_upwards [(isClosed_closure (s := V i)).isOpen_compl.mem_nhds
        (show x ∈ (closure (V i))ᶜ from fun h => ((hv i).2.2 h).2 hk)] with y hy
      exact wz y i fun h => hy (subset_closure h)
    have hnear : v =ᶠ[𝓝 x] u := by
      filter_upwards [near (id' (subset_closure hi)), hh, oi.mem_nhds hi] with y he hy hy'
      have hn' : a y ≠ 0 := show y ∈ Function.support a by rwa [sa]
      rw [he]
      simp [z, p, s, hy, inv_smul_smul₀ hn']
    rw [hnear.fderiv_eq, eq]
  rw [image_eq_zero_of_notMem_tsupport hk]
  rcases (sn x).eq_or_lt with hz | hs
  · have hvz : v =ᶠ[𝓝 x] (fun _ => 0) := by
      have hh : Tendsto s (𝓝 x) (𝓝 0) := by rw [hz]; exact ds.continuous.continuousAt
      filter_upwards [hh.eventually bz] with y hy
      simp [v,hy]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [hvz.fderiv_eq]
    simp
  have dz : DifferentiableAt ℝ z x :=
    ((ds.differentiable (by simp) x).inv hs.ne').smul (dp.differentiable (by simp) x)
  have h := rule x (a x) (fun i => w i x) (ann x) (az x) (wnn x) (wz x) hs
  by_cases hd : x ∈ D
  · have hout : z x ∉ tsupport f := h.1 hd hk
    rw [(near hd).fderiv_eq, fderiv_comp x (du.differentiable (by simp) _) dz]
    change LinearMap.det ((fderiv ℝ u (z x)).toLinearMap.comp (fderiv ℝ z x).toLinearMap) = _
    rw [LinearMap.det_comp, eq, image_eq_zero_of_notMem_tsupport hout, zero_mul]
  by_cases hrz : ‖z x‖ ≤ R
  · obtain ⟨A,hA,hout⟩ := h.2 hd hrz
    refine few_labels (a := a) q x du db bz dw ?_ A hA ?_
    · rw [tsupport, sa]
      exact fun h => hd (id' h)
    · intro i hi
      rw [tsupport, sw]
      exact hout i hi
  · have out : z x ∉ tsupport u := fun h =>
      hrz (by simpa using (mem_ball.mp (hr h)).le)
    have hvz : v =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [dz.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp out)] with y hy
      change u (z y) = 0 at hy
      simp [v,hy]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [hvz.fderiv_eq]
    simp
end
section
variable {n : ℕ} {U : Set (Space n)}
lemma dilate (u : Space n → Space n) (hu : ContDiff ℝ ∞ u)
    {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x => r⁻¹ • u (r • x)) ∧
    tsupport (fun x => r⁻¹ • u (r • x)) ⊆ (fun x => r • x) ⁻¹' tsupport u ∧
    ∀ x, fderiv ℝ (fun x => r⁻¹ • u (r • x)) x = fderiv ℝ u (r • x) := by
  refine ⟨by fun_prop, ?_, fun x => ?_⟩
  · apply closure_minimal _ ((isClosed_tsupport _).preimage (by fun_prop))
    intro x h
    exact subset_closure (show u (r • x) ≠ 0 from fun e => h (by simp only [e, smul_zero]))
  · have hh := ((hu.differentiable (by simp) (r • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)).const_smul r⁻¹
    rw [show fderiv ℝ (fun x => r⁻¹ • u (r • x)) x = _ from hh.fderiv]
    ext y : 1
    change r⁻¹ • fderiv ℝ u (r • x) (r • y) = _
    rw [map_smul, inv_smul_smul₀ hr.ne']
private lemma add_pair (h : H1) (hn : 2 ≤ n)
    (u v : Space n → Space n) (hu : ContDiff ℝ ∞ u) (cu : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (cv : HasCompactSupport v) :
    ∃ w : Space n → Space n, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∀ x, LinearMap.det (fderiv ℝ w x).toLinearMap =
        LinearMap.det (fderiv ℝ u x).toLinearMap + LinearMap.det (fderiv ℝ v x).toLinearMap := by
  obtain ⟨r, hr, hR⟩ := (IsCompact.union cu cv).isBounded.subset_ball_lt 0 0
  have sm : (fun x : Space n => r • x) ⁻¹' ball 0 r ⊆ ball 0 1 := by
    intro x hx
    simp only [mem_preimage, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr] at hx ⊢
    exact (mul_lt_mul_iff_right₀ hr).mp (by simpa using hx)
  obtain ⟨du,su,eu⟩ := dilate u hu hr
  obtain ⟨dv,sv,ev⟩ := dilate v hv hr
  obtain ⟨w,dw,cw,ew⟩ := add_unit h n hn _ _ du
    (su.trans ((preimage_mono (subset_union_left.trans hR)).trans sm)) dv
    (sv.trans ((preimage_mono (subset_union_right.trans hR)).trans sm))
  obtain ⟨dx,sx,ex⟩ := dilate w dw (inv_pos.mpr hr)
  refine ⟨_,dx,?_,fun x => ?_⟩
  · have ck := (show IsCompact (tsupport w) from cw).image
      (show Continuous (fun x : Space n => r • x) by fun_prop)
    apply ck.of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact ⟨r⁻¹ • x, sx hx, smul_inv_smul₀ hr.ne' x⟩
  · rw [ex, ew, eu, ev, smul_inv_smul₀ hr.ne']
lemma compress (h : H1) (hn : 2 ≤ n)
    (u : Fin n → Space n → Space n) (du : ∀ i, ContDiff ℝ ∞ (u i))
    (cu : ∀ i, HasCompactSupport (u i)) (s : Finset (Fin n)) :
    ∃ w : Space n → Space n, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∀ x, LinearMap.det (fderiv ℝ w x).toLinearMap =
        ∑ i ∈ s, LinearMap.det (fderiv ℝ (u i) x).toLinearMap := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, contDiff_const, by simp [HasCompactSupport], fun x => ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨w,dw,cw,ew⟩ := ih
    obtain ⟨z,dz,cz,ez⟩ := add_pair h hn (u i) w (du i) (cu i) dw cw
    exact ⟨z,dz,cz,fun x => by rw [ez, ew, Finset.sum_insert hi]⟩
theorem main : H1 → H2 → type_of% @OMA.S_mo_115427.main := by
  intro h₁ h₂ n hn U hu hc f hf cf sf hi
  obtain ⟨u, h, e⟩ := finite_jacobians hu hc f hf cf sf hi
  by_cases hn' : n = 1
  · subst n
    exact ⟨u 0, (h 0).1, (h 0).2.1, (h 0).2.2, fun x _ => by simpa using e x⟩
  have hdim : 2 ≤ n := by omega
  obtain ⟨w,dw,cw,ew⟩ := compress h₁ hdim u (fun i => (h i).1) (fun i => (h i).2.1) Finset.univ
  have eq := fun x => (ew x).trans (e x)
  by_cases hv : ∃ c ∈ U, ∀ y ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, c + t • (y - c) ∈ U
  · obtain ⟨c,hc',hv'⟩ := hv
    obtain ⟨v,dv,cv,sv,ev⟩ := localize_visible hu f cf c hc' hv' w dw cw eq
    exact ⟨v,dv,cv,sv,fun x _ => ev x⟩
  · obtain ⟨v,dv,cv,sv,ev⟩ := localize_by_cover h₂ hdim hu hc f cf sf hv w dw cw eq
    exact ⟨v,dv,cv,sv,fun x _ => ev x⟩
end
end OMA.R_mo_115427_R2
end
section
section PartA1
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
noncomputable def jac (f : E → E) (x : E) : ℝ := LinearMap.det (fderiv ℝ f x).toLinearMap
lemma jac_comp {f g : E → E} {x : E} (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    jac (f ∘ g) x = jac f (g x) * jac g x := by
  unfold jac
  rw [fderiv_comp x hf hg]
  exact LinearMap.det_comp _ _
lemma jac_congr {f g : E → E} {x : E} (h : f =ᶠ[𝓝 x] g) : jac f x = jac g x := by
  unfold jac; rw [h.fderiv_eq]
lemma jac_id (x : E) : jac (fun y : E => y) x = 1 := by
  unfold jac; simp
lemma continuous_jac {f : E → E} (hf : ContDiff ℝ ∞ f) : Continuous (jac f) :=
  ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))
lemma jac_smul_rank {f : E → E} {x : E} {m : ℝ} {l : E →L[ℝ] ℝ} {v : E}
    (h : fderiv ℝ f x = m • ContinuousLinearMap.id ℝ E + l.smulRight v) (hm : m ≠ 0) :
    jac f x = m ^ (Module.finrank ℝ E) * (1 + l v / m) := by
  unfold jac
  rw [h]
  have : (m • ContinuousLinearMap.id ℝ E + l.smulRight v).toLinearMap
      = m • LinearMap.transvection (l.toLinearMap) (m⁻¹ • v) := by
    ext y
    simp [LinearMap.transvection, smul_smul]
    rw [mul_comm m, mul_assoc, inv_mul_cancel₀ hm, mul_one]
  rw [this, LinearMap.det_smul, LinearMap.transvection.det]
  simp [div_eq_inv_mul]
lemma jac_shift {p : E → ℝ} {x : E} (hp : DifferentiableAt ℝ p x) (e : E) :
    jac (fun y => y + p y • e) x = 1 + fderiv ℝ p x e := by
  have h : fderiv ℝ (fun y => y + p y • e) x
      = (1:ℝ) • ContinuousLinearMap.id ℝ E + (fderiv ℝ p x).smulRight e := by
    have := (hasFDerivAt_id x).add (hp.hasFDerivAt.smul_const e)
    rw [one_smul]; exact this.fderiv
  rw [jac_smul_rank h one_ne_zero]; simp
lemma jac_radial {p : E → ℝ} {x : E} (hp : DifferentiableAt ℝ p x) (h0 : p x ≠ 0) :
    jac (fun y => p y • y) x
      = p x ^ (Module.finrank ℝ E) * (1 + fderiv ℝ p x x / p x) := by
  have h : fderiv ℝ (fun y => p y • y) x
      = p x • ContinuousLinearMap.id ℝ E + (fderiv ℝ p x).smulRight x := by
    have := hp.hasFDerivAt.smul (hasFDerivAt_id x)
    exact this.fderiv
  exact jac_smul_rank h h0
lemma smooth_inverse {f g : E → E} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, jac f x ≠ 0)
    (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) : ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let A : E ≃L[ℝ] E := (fderiv ℝ f (g y)).toContinuousLinearEquivOfDetNeZero (hd _)
  have hA : HasFDerivAt f (A : E →L[ℝ] E) (g y) := by
    have e : (A : E →L[ℝ] E) = fderiv ℝ f (g y) :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
    rw [e]; exact (hf.differentiable (by simp) _).hasFDerivAt
  have h1 := hf.contDiffAt.to_localInverse (a := g y) hA (by simp)
  rw [fg] at h1
  refine h1.congr_of_eventuallyEq ?_
  have hs : HasStrictFDerivAt f (A : E →L[ℝ] E) (g y) :=
    hf.contDiffAt.hasStrictFDerivAt' hA (by simp)
  have h2 := hs.eventually_right_inverse
  rw [fg] at h2
  filter_upwards [h2] with z hz
  have : f (hf.contDiffAt.localInverse hA (by simp) z) = z := hz
  rw [← gf (hf.contDiffAt.localInverse hA (by simp) z), this]
structure Dif (U : Set E) (f g : E → E) : Prop where
  sf : ContDiff ℝ ∞ f
  sg : ContDiff ℝ ∞ g
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x
  pos : ∀ x, 0 < jac f x
  sup : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, f x = x
namespace Dif
variable {U V : Set E} {f g f' g' : E → E}
lemma mono (h : Dif U f g) (hUV : U ⊆ V) : Dif V f g :=
  ⟨h.sf, h.sg, h.gf, h.fg, h.pos, let ⟨K, a, b, c⟩ := h.sup; ⟨K, a, b.trans hUV, c⟩⟩
lemma jac_mul (h : Dif U f g) (x : E) : jac f (g x) * jac g x = 1 := by
  rw [← jac_comp (h.sf.differentiable (by simp) _) (h.sg.differentiable (by simp) _),
    jac_congr (f := f ∘ g) (g := fun y => y) (Eventually.of_forall h.fg), jac_id]
lemma posg (h : Dif U f g) (x : E) : 0 < jac g x := by
  have := h.jac_mul x
  have h2 := h.pos (g x)
  by_contra hc
  nlinarith [mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 hc))]
lemma jac_mul' (h : Dif U f g) (x : E) : jac g (f x) * jac f x = 1 := by
  have := h.jac_mul (f x); rw [h.gf] at this; rw [mul_comm]; exact this
lemma symm (h : Dif U f g) : Dif U g f := by
  refine ⟨h.sg, h.sf, h.fg, h.gf, h.posg, ?_⟩
  obtain ⟨K, a, b, c⟩ := h.sup
  refine ⟨K, a, b, fun x hx => ?_⟩
  have := h.gf x; rwa [c x hx] at this
lemma refl (U : Set E) : Dif U (fun x : E => x) (fun x => x) :=
  ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, fun x => by rw [jac_id]; exact one_pos,
    ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
lemma comp (h : Dif U f g) (h' : Dif U f' g') : Dif U (f ∘ f') (g' ∘ g) := by
  refine ⟨h.sf.comp h'.sf, h'.sg.comp h.sg, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · simp [h.gf, h'.gf]
  · simp [h.fg, h'.fg]
  · rw [jac_comp (h.sf.differentiable (by simp) _) (h'.sf.differentiable (by simp) _)]
    exact mul_pos (h.pos _) (h'.pos _)
  · obtain ⟨K, a, b, c⟩ := h.sup
    obtain ⟨K', a', b', c'⟩ := h'.sup
    refine ⟨K ∪ K', a.union a', union_subset b b', fun x hx => ?_⟩
    simp only [mem_union, not_or] at hx
    simp [c' x hx.2, c x hx.1]
lemma iterate (h : Dif U f g) (k : ℕ) : Dif U (f^[k]) (g^[k]) := by
  induction k with
  | zero => exact refl U
  | succ k ih =>
    rw [Function.iterate_succ, Function.iterate_succ']
    exact ih.comp h
lemma eq_off (h : Dif U f g) {x : E} (hx : x ∉ U) : f x = x := by
  obtain ⟨K, _, b, c⟩ := h.sup; exact c x fun hk => hx (b hk)
lemma mem_iff (h : Dif U f g) (x : E) : f x ∈ U ↔ x ∈ U := by
  constructor
  · intro hx; by_contra hc; rw [h.eq_off hc] at hx; exact hc hx
  · intro hx; by_contra hc
    have := h.symm.eq_off hc
    rw [h.gf] at this; rw [← this] at hc; exact hc hx
end Dif
noncomputable def push (G : E → ℝ) (g : E → E) (y : E) : ℝ := G (g y) * jac g y
lemma smooth_jac {f : E → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (jac f) := by
  have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ f x) := hf.fderiv_right (by simp)
  have h2 : jac f = fun x => LinearMap.det
      (fderiv ℝ f x).toLinearMap := rfl
  let b := stdOrthonormalBasis ℝ E
  have h3 : jac f = fun x => Matrix.det (Matrix.of fun i j => inner ℝ (b i) (fderiv ℝ f x (b j))) := by
    funext x
    rw [h2]; simp only
    rw [← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, b.repr_apply_apply]
  rw [h3]
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun s _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  simp only [Matrix.of_apply]
  exact contDiff_const.inner ℝ (h1.clm_apply contDiff_const)
lemma push_smooth {U : Set E} {G : E → ℝ} {f g : E → E} (h : Dif U f g) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (push G g) := (hG.comp h.sg).mul (smooth_jac h.sg)
lemma push_pull {U : Set E} {G : E → ℝ} {f g : E → E} (h : Dif U f g) (x : E) :
    push G g (f x) * jac f x = G x := by
  unfold push; rw [h.gf, mul_assoc, h.jac_mul', mul_one]
lemma push_eq_off {U : Set E} {G : E → ℝ} {f g : E → E} (h : Dif U f g) {x : E} (hx : x ∉ U) :
    push G g x = G x := by
  obtain ⟨K, a, b, c⟩ := h.symm.sup
  have h1 : g =ᶠ[𝓝 x] fun y => y := by
    filter_upwards [a.isClosed.isOpen_compl.mem_nhds (fun hk => hx (b hk))] with y hy
    exact c y hy
  unfold push; rw [jac_congr h1, jac_id, h1.eq_of_nhds, mul_one]
lemma integral_push [MeasurableSpace E] [BorelSpace E] {U : Set E} {f g : E → E} (h : Dif U f g)
    (F : E → ℝ) {S : Set E} (hS : MeasurableSet S) :
    ∫ y in S, F (g y) * jac g y = ∫ x in f ⁻¹' S, F x := by
  have hi : g '' S = f ⁻¹' S := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [h.fg] using hy
    · intro hx; exact ⟨f x, hx, h.gf x⟩
  rw [← hi, integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x _ => (h.sg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (fun a _ b _ hab => by rw [← h.fg a, ← h.fg b, hab])]
  refine setIntegral_congr_fun hS fun y _ => ?_
  have : |(fderiv ℝ g y).det| = jac g y := abs_of_pos (h.posg y)
  simp only [this, smul_eq_mul, mul_comm]
lemma small_family {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {P : ℝ → E → E}
    (hP : ContDiff ℝ ∞ (fun p : ℝ × E => P p.1 p.2)) (h0 : ∀ y, P 0 y = y)
    (hoff : ∀ t, ∀ y ∉ K, P t y = y) : ∀ᶠ t in 𝓝 (0:ℝ), ∃ g, Dif U (P t) g := by
  let D : ℝ × E → E →L[ℝ] E := fun p =>
    (fderiv ℝ (fun p : ℝ × E => P p.1 p.2) p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hD : ∀ t y, HasFDerivAt (P t) (D (t, y)) y := fun t y =>
    ((hP.differentiable (by simp) (t, y)).hasFDerivAt).comp y (hasFDerivAt_prodMk_right t y)
  have cD : Continuous D := (hP.continuous_fderiv (by simp)).clm_comp continuous_const
  have D0 : ∀ y, D (0, y) = ContinuousLinearMap.id ℝ E := fun y => by
    have h1 : P 0 = id := funext h0
    have := hD 0 y; rw [h1] at this; exact this.unique (hasFDerivAt_id y)
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ K,
      ‖D (t, y) - ContinuousLinearMap.id ℝ E‖ < 1/2 ∧ 0 < (D (t, y)).det := by
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have c1 : Continuous fun p : ℝ × E => ‖D p - ContinuousLinearMap.id ℝ E‖ :=
      (cD.sub continuous_const).norm
    have c2 : Continuous fun p : ℝ × E => (D p).det := ContinuousLinearMap.continuous_det.comp cD
    refine (c1.continuousAt.eventually_lt continuousAt_const ?_).and
      (continuousAt_const.eventually_lt c2.continuousAt ?_)
    · rw [D0]; norm_num
    · rw [D0]; simp [ContinuousLinearMap.det]
  filter_upwards [ev] with t ht
  have all : ∀ y, ‖D (t, y) - ContinuousLinearMap.id ℝ E‖ ≤ 1/2 ∧ 0 < (D (t, y)).det := by
    intro y
    by_cases hy : y ∈ K
    · exact ⟨(ht y hy).1.le, (ht y hy).2⟩
    · have h1 : P t =ᶠ[𝓝 y] id := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
        exact hoff t z hz
      have : D (t, y) = ContinuousLinearMap.id ℝ E :=
        (hD t y).unique ((hasFDerivAt_id y).congr_of_eventuallyEq h1)
      rw [this]; simp [ContinuousLinearMap.det]
  have st : ContDiff ℝ ∞ (P t) := hP.comp (contDiff_const.prodMk contDiff_id)
  have jj : ∀ y, jac (P t) y = (D (t, y)).det := fun y => by unfold jac; rw [(hD t y).fderiv]
  have lip : LipschitzWith (1/2) (fun y => P t y - y) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      ((st.differentiable (by simp)).sub differentiable_id) fun y => ?_
    have : fderiv ℝ (fun y => P t y - y) y = D (t, y) - ContinuousLinearMap.id ℝ E :=
      ((hD t y).sub (hasFDerivAt_id y)).fderiv
    rw [this, ← NNReal.coe_le_coe]; simpa using (all y).1
  have app : ApproximatesLinearOn (P t) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ (1/2) := by
    intro x _ y _
    have := lip.norm_sub_le x y
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    have e : P t x - P t y - (x - y) = P t x - x - (P t y - y) := by abel
    rw [e]; exact this
  have hc : Subsingleton E ∨ (1/2 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        rw [← NNReal.coe_inj]; simp
      rw [this, inv_one, ← NNReal.coe_lt_coe]; norm_num
  let e := app.toHomeomorph (P t) hc
  have he : ∀ y, e y = P t y := fun y => rfl
  have i1 : ∀ x, e.symm (P t x) = x := fun x => e.symm_apply_apply x
  have i2 : ∀ x, P t (e.symm x) = x := fun x => e.apply_symm_apply x
  exact ⟨e.symm, st, smooth_inverse st (fun x => by rw [jj]; exact (all x).2.ne') i1 i2, i1, i2,
    fun x => by rw [jj]; exact (all x).2, K, hK, hKU, hoff t⟩
end JS
end PartA1
section PartB1
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
lemma smooth_inverse' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x)
    (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) : ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨A, hA⟩ := hd (g y)
  have h1 := hf.contDiffAt.to_localInverse (a := g y) hA (by simp)
  rw [fg] at h1
  refine h1.congr_of_eventuallyEq ?_
  have hs : HasStrictFDerivAt f (A : E →L[ℝ] F) (g y) :=
    hf.contDiffAt.hasStrictFDerivAt' hA (by simp)
  have h2 := hs.eventually_right_inverse
  rw [fg] at h2
  filter_upwards [h2] with z hz
  have : f (hf.contDiffAt.localInverse hA (by simp) z) = z := hz
  rw [← gf (hf.contDiffAt.localInverse hA (by simp) z), this]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
noncomputable def lineI (b : E → ℝ) (e : E) (x : E) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, b (x + s • e)
lemma lineI_cont {b : E → ℝ} (hb : Continuous b) (e x : E) : Continuous fun s : ℝ => b (x + s • e) := by
  fun_prop
lemma lineI_deriv {b : E → ℝ} (hb : Continuous b) (e x : E) (t : ℝ) :
    HasDerivAt (lineI b e x) (b (x + t • e)) t :=
  (lineI_cont hb e x).integral_hasStrictDerivAt 0 t |>.hasDerivAt
lemma lineI_zero (b : E → ℝ) (e x : E) : lineI b e x 0 = 0 := by simp [lineI]
lemma lineI_add {b : E → ℝ} (hb : Continuous b) (e x : E) (s r : ℝ) :
    lineI b e (x + s • e) r = lineI b e x (s + r) - lineI b e x s := by
  unfold lineI
  have h1 : ∀ u : ℝ, b (x + s • e + u • e) = (fun v => b (x + v • e)) (s + u) := fun u => by
    simp only [add_smul, add_assoc]
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_add_left (fun v => b (x + v • e)) s, add_zero,
    intervalIntegral.integral_interval_sub_left]
  · exact (lineI_cont hb e x).intervalIntegrable _ _
  · exact (lineI_cont hb e x).intervalIntegrable _ _
lemma lineI_smooth {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (e : E) :
    ContDiff ℝ ∞ (fun p : E × ℝ => lineI b e p.1 p.2) := by
  have h1 : (fun p : E × ℝ => lineI b e p.1 p.2)
      = fun p => p.2 * ∫ s in Icc (0:ℝ) 1, b (p.1 + (s * p.2) • e) := by
    funext p
    unfold lineI
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
      (f := fun s => b (p.1 + s • e)) p.2
    simp only [zero_mul, one_mul] at this
    rw [← this]
  rw [h1]
  refine contDiff_snd.mul ?_
  exact OMA.R_mo_115427_R2.param_smooth (A := fun q : (E × ℝ) × ℝ => b (q.1.1 + (q.2 * q.1.2) • e))
    isCompact_Icc (by fun_prop)
lemma lineI_ftc {a b z : E → ℝ} (ha : Continuous a) (hb : Continuous b) (hz : ContDiff ℝ ∞ z) {e : E}
    (h : ∀ x, b x = a x + fderiv ℝ z x e) (x : E) (t : ℝ) :
    lineI b e x t = lineI a e x t + z (x + t • e) - z x := by
  have hd : ∀ s, HasDerivAt (fun s : ℝ => z (x + s • e)) (fderiv ℝ z (x + s • e) e) s := fun s => by
    have h1 := (hz.differentiable (by simp) (x + s • e)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    exact h1.comp_hasDerivAt s h2
  have key : ∀ s, HasDerivAt (fun s => lineI b e x s - lineI a e x s - z (x + s • e)) 0 s := fun s => by
    have := ((lineI_deriv hb e x s).sub (lineI_deriv ha e x s)).sub (hd s)
    rw [h] at this
    have e2 : a (x + s • e) + fderiv ℝ z (x + s • e) e - a (x + s • e) - fderiv ℝ z (x + s • e) e = 0 := by ring
    rw [e2] at this; exact this
  have := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt) (fun s => (key s).deriv) t 0
  simp only [lineI_zero, zero_smul, add_zero] at this
  linarith
lemma lineI_strictMono {b : E → ℝ} (hb : Continuous b) (h0 : ∀ x, 0 < b x) (e x : E) :
    StrictMono (lineI b e x) :=
  strictMono_of_deriv_pos fun t => by rw [(lineI_deriv hb e x t).deriv]; exact h0 _
lemma lineI_surj {b : E → ℝ} (hb : Continuous b) {d : ℝ} (hd : 0 < d) (h0 : ∀ x, d ≤ b x) (e x : E) :
    Function.Surjective (lineI b e x) := by
  have mono : Monotone fun t => lineI b e x t - d * t := by
    refine monotone_of_deriv_nonneg
      (fun t => ((lineI_deriv hb e x t).sub ((hasDerivAt_id t).const_mul d)).differentiableAt) fun t => ?_
    have := ((lineI_deriv hb e x t).sub ((hasDerivAt_id t).const_mul d)).deriv
    have h2 : deriv (fun t => lineI b e x t - d * t) t = b (x + t • e) - d * 1 := this
    rw [h2]; linarith [h0 (x + t • e)]
  have c : Continuous (lineI b e x) :=
    continuous_iff_continuousAt.2 fun t => (lineI_deriv hb e x t).continuousAt
  refine c.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hd)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := mono ht; simp only [lineI_zero, mul_zero, sub_zero] at this
    simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hd)
    filter_upwards [eventually_le_atBot 0] with t ht
    have := mono ht; simp only [lineI_zero, mul_zero, sub_zero] at this
    simp only [id]; linarith
lemma exists_phi {b z : E → ℝ} (hb : ContDiff ℝ ∞ b) {d : ℝ} (hd : 0 < d) (h0 : ∀ x, d ≤ b x)
    (hz : ContDiff ℝ ∞ z) (e : E) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ x, lineI b e x (p x) = - z x := by
  choose T hT using fun x => lineI_surj hb.continuous hd h0 e x
  let f : E × ℝ → E × ℝ := fun p => (p.1, lineI b e p.1 p.2)
  let g : E × ℝ → E × ℝ := fun p => (p.1, T p.1 p.2)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (lineI_smooth hb e)
  have hp : ∀ x, 0 < b x := fun x => hd.trans_le (h0 x)
  have hg : ContDiff ℝ ∞ g := by
    refine smooth_inverse' hf (fun q => ?_) (fun q => ?_) (fun q => ?_)
    · let L := fderiv ℝ (fun p : E × ℝ => lineI b e p.1 p.2) q
      have hL : HasFDerivAt (fun p : E × ℝ => lineI b e p.1 p.2) L q :=
        ((lineI_smooth hb e).differentiable (by simp) q).hasFDerivAt
      have hL1 : L (0, 1) = b (q.1 + q.2 • e) := by
        have h1 := hL.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
        exact h1.unique (lineI_deriv hb.continuous e q.1 q.2)
      have hL2 : ∀ v : E, ∀ r : ℝ, L (v, r) = L (v, 0) + r * b (q.1 + q.2 • e) := fun v r => by
        have : ((v, r) : E × ℝ) = (v, 0) + r • (0, 1) := by simp
        rw [this, map_add, map_smul, hL1]; rfl
      have hq := (hp (q.1 + q.2 • e)).ne'
      let A1 : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod L
      let A2 : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod
        ((b (q.1 + q.2 • e))⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
          L.comp ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))))
      refine ⟨ContinuousLinearEquiv.equivOfInverse A1 A2 (fun v => ?_) (fun v => ?_), ?_⟩
      · obtain ⟨v, r⟩ := v
        ext
        · simp [A1, A2]
        · simp [A1, A2, hL2 v r]; field_simp
      · obtain ⟨v, r⟩ := v
        ext
        · simp [A1, A2]
        · simp [A1, A2, hL2 v (_ * _)]; field_simp; ring
      · exact hasFDerivAt_fst.prodMk hL
    · refine Prod.ext rfl ?_
      exact (lineI_strictMono hb.continuous hp e q.1).injective (hT _ _)
    · exact Prod.ext rfl (hT _ _)
  refine ⟨fun x => T x (- z x), ?_, fun x => hT _ _⟩
  exact contDiff_snd.comp (hg.comp (contDiff_id.prodMk hz.neg))
lemma one_step {a b z : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hz : ContDiff ℝ ∞ z)
    {d : ℝ} (hd : 0 < d) (a0 : ∀ x, d ≤ a x) (b0 : ∀ x, d ≤ b x) {e : E}
    (h : ∀ x, b x = a x + fderiv ℝ z x e) {U : Set E} (cz : HasCompactSupport z) (sz : tsupport z ⊆ U) :
    ∃ f g, Dif U f g ∧ ∀ x, a x = b (f x) * jac f x := by
  have h' : ∀ x, a x = b x + fderiv ℝ (fun y => - z y) x e := fun x => by
    rw [fderiv_fun_neg, h x]; simp
  obtain ⟨p, sp, hp⟩ := exists_phi hb hd b0 hz e
  obtain ⟨q, sq, hq⟩ := exists_phi ha hd a0 hz.neg e
  have ap : ∀ x, 0 < a x := fun x => hd.trans_le (a0 x)
  have bp : ∀ x, 0 < b x := fun x => hd.trans_le (b0 x)
  have gen : ∀ {a b z p q : E → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ z →
      (∀ x, 0 < a x) → (∀ x, b x = a x + fderiv ℝ z x e) → (∀ x, lineI b e x (p x) = - z x) →
      (∀ x, lineI a e x (q x) = z x) → ∀ x, x + p x • e + q (x + p x • e) • e = x := by
    intro a b z p q ha hb hz ap h hp hq x
    have h1 := lineI_ftc ha.continuous hb.continuous hz h x (p x)
    rw [hp] at h1
    have h2 := lineI_add ha.continuous e x (p x) (- p x)
    rw [add_neg_cancel, lineI_zero] at h2
    have h3 : q (x + p x • e) = - p x := by
      apply (lineI_strictMono ha.continuous ap e (x + p x • e)).injective
      rw [hq, h2]; linarith
    rw [h3]; simp
  have eq : ∀ x, a x = b (x + p x • e) * jac (fun y => y + p y • e) x := by
    intro x
    have dp := sp.differentiable (by simp) x
    rw [jac_shift dp]
    have h1 : ∀ s : ℝ, lineI b e x (s + p (x + s • e)) = lineI a e x s - z x := fun s => by
      have h2 := lineI_add hb.continuous e x s (p (x + s • e))
      rw [hp] at h2
      have h3 := lineI_ftc ha.continuous hb.continuous hz h x s
      linarith
    have l1 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
    have l2 : HasDerivAt (fun s : ℝ => s + p (x + s • e)) (1 + fderiv ℝ p x e) 0 := by
      have dp' : HasFDerivAt p (fderiv ℝ p x) (x + (0:ℝ) • e) := by simpa using dp.hasFDerivAt
      exact (hasDerivAt_id (0:ℝ)).add (dp'.comp_hasDerivAt 0 l1)
    have l3 := (lineI_deriv hb.continuous e x (0 + p (x + (0:ℝ) • e))).comp (0:ℝ) l2
    have l4 := ((lineI_deriv ha.continuous e x 0).sub_const (z x))
    have l5 : (lineI b e x ∘ fun s : ℝ => s + p (x + s • e)) = fun s => lineI a e x s - z x := funext h1
    rw [l5] at l3
    have := l4.unique l3
    simpa using this
  refine ⟨fun x => x + p x • e, fun x => x + q x • e,
    ⟨contDiff_id.add (sp.smul contDiff_const), contDiff_id.add (sq.smul contDiff_const), ?_, ?_, ?_, ?_⟩, eq⟩
  · exact gen ha hb hz ap h hp (fun x => by rw [hq]; simp)
  · exact gen hb ha hz.neg bp h' hq (fun x => hp x)
  · intro x
    have h1 := eq x
    have h2 := ap x
    rw [h1] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (bp _)
  · refine ⟨tsupport z, cz, sz, fun x hx => ?_⟩
    have h1 := hp x
    rw [image_eq_zero_of_notMem_tsupport hx, neg_zero, ← lineI_zero b e x] at h1
    rw [(lineI_strictMono hb.continuous bp e x).injective h1]; simp
end JS
end PartB1
section PartB2
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
def Rel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (a b : E → ℝ) : Prop :=
  ∃ f g, Dif U f g ∧ ∀ x, a x = b (f x) * jac f x
lemma Rel.refl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (a : E → ℝ) : Rel U a a := ⟨_, _, Dif.refl U, fun x => by rw [jac_id, mul_one]⟩
lemma Rel.trans {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {a b c : E → ℝ} (h : Rel U a b) (h' : Rel U b c) : Rel U a c := by
  obtain ⟨f, g, d, e⟩ := h
  obtain ⟨f', g', d', e'⟩ := h'
  refine ⟨f' ∘ f, g ∘ g', d'.comp d, fun x => ?_⟩
  rw [e, e', jac_comp (d'.sf.differentiable (by simp) _) (d.sf.differentiable (by simp) _)]
  simp only [Function.comp]; ring
variable {n : ℕ}
lemma moser_div {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {d : ℝ} (hd : 0 < d)
    (a0 : ∀ x, d ≤ a x) (b0 : ∀ x, d ≤ b x) {U : Set (Space n)} {g : Fin n → Space n → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ U)
    (h : ∀ x, ∑ i, fderiv ℝ (g i) x (EuclideanSpace.single i 1) = b x - a x) : Rel U a b := by
  let e : Fin n → Space n := fun i => EuclideanSpace.single i 1
  have sd : ∀ i, ContDiff ℝ ∞ fun x => fderiv ℝ (g i) x (e i) := fun i =>
    ((hg i).1.fderiv_right (by simp)).clm_apply contDiff_const
  have bd : ∀ i, ∃ C, ∀ x, ‖fderiv ℝ (g i) x (e i)‖ ≤ C := fun i => by
    have c1 : HasCompactSupport fun x => fderiv ℝ (g i) x (e i) := (hg i).2.1.fderiv_apply ℝ (e i)
    exact c1.exists_bound_of_continuous (sd i).continuous
  choose C hC using bd
  let M := ∑ i, |C i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / d)
  have N0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNM : M / N ≤ d / 2 := by
    rw [div_lt_iff₀ hd] at hN
    rw [div_le_iff₀ N0]; linarith
  let c : ℕ → ℕ → Space n → ℝ := fun k j x => a x + (k / N : ℝ) * (b x - a x) +
    (1 / N : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j), fderiv ℝ (g i) x (e i)
  have sc : ∀ k j, ContDiff ℝ ∞ (c k j) := fun k j =>
    (ha.add (contDiff_const.mul (hb.sub ha))).add
      (contDiff_const.mul (ContDiff.sum fun i _ => sd i))
  have lc : ∀ k ≤ N, ∀ j x, d / 2 ≤ c k j x := by
    intro k hk j x
    have h1 : |∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j), fderiv ℝ (g i) x (e i)| ≤ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => abs_nonneg _)).trans ?_
      exact Finset.sum_le_sum fun i _ => (hC i x).trans (le_abs_self _)
    have h2 : -(d/2) ≤ (1 / N : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j),
        fderiv ℝ (g i) x (e i) := by
      have h3 := (abs_le.1 h1).1
      have h4 : (1 / N : ℝ) * (-M) ≤ (1 / N : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j),
        fderiv ℝ (g i) x (e i) := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : (1 / N : ℝ) * (-M) = - (M / N) := by ring
      linarith
    have t0 : (0:ℝ) ≤ k / N := by positivity
    have t1 : (k / N : ℝ) ≤ 1 := by rw [div_le_one N0]; exact_mod_cast hk
    have h6 : d ≤ a x + (k / N : ℝ) * (b x - a x) := by nlinarith [a0 x, b0 x]
    simp only [c]; linarith
  have step : ∀ k ≤ N, ∀ j < n, Rel U (c k j) (c k (j+1)) := by
    intro k hk j hj
    let i : Fin n := ⟨j, hj⟩
    have hz : ContDiff ℝ ∞ fun x => (1 / N : ℝ) * g i x := contDiff_const.mul (hg i).1
    refine one_step (sc k j) (sc k (j+1)) hz (half_pos hd) (lc k hk j) (lc k hk (j+1)) (e := e i)
      (fun x => ?_) (hg i).2.1.mul_left ?_
    · have h1 : Finset.univ.filter (fun i : Fin n => (i:ℕ) < j + 1)
          = insert i (Finset.univ.filter (fun i : Fin n => (i:ℕ) < j)) := by
        ext l; simp [i, Fin.ext_iff]; omega
      have h2 : i ∉ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j) := by simp [i]
      simp only [c]
      rw [h1, Finset.sum_insert h2, fderiv_const_mul ((hg i).1.differentiable (by simp) x)]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    · exact (closure_mono (Function.support_mul_subset_right _ _)).trans (hg i).2.2
  have row : ∀ k ≤ N, ∀ j ≤ n, Rel U (c k 0) (c k j) := by
    intro k hk j
    induction j with
    | zero => intro _; exact Rel.refl _ _
    | succ j ih => intro hj; exact (ih (by omega)).trans (step k hk j (by omega))
  have next : ∀ k, c k n = c (k+1) 0 := by
    intro k; funext x
    have h1 : Finset.univ.filter (fun i : Fin n => (i:ℕ) < n) = Finset.univ := by
      ext l; simp
    simp only [c, h1, e, h]
    simp; ring
  have all : ∀ k ≤ N, Rel U (c 0 0) (c k 0) := by
    intro k
    induction k with
    | zero => intro _; exact Rel.refl _ _
    | succ k ih =>
      intro hk; have := row k (by omega) n le_rfl
      rw [next] at this; exact (ih (by omega)).trans this
  have e0 : c 0 0 = a := by funext x; simp [c]
  have e1 : c N 0 = b := by funext x; simp [c, N0.ne']
  have := all N le_rfl
  rwa [e0, e1] at this
lemma moser {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {d : ℝ} (hd : 0 < d)
    (a0 : ∀ x, d ≤ a x) (b0 : ∀ x, d ≤ b x) {U : Set (Space n)} (hU : IsOpen U) (cU : IsConnected U)
    {K : Set (Space n)} (hK : IsCompact K) (hKU : K ⊆ U) (off : ∀ x ∉ K, b x = a x)
    (hi : ∫ x in U, (b x - a x) = 0) : Rel U a b := by
  have ts : tsupport (fun x => b x - a x) ⊆ K :=
    closure_minimal (fun x hx => by by_contra hc; exact hx (by simp [off x hc])) hK.isClosed
  obtain ⟨g, h1, h2⟩ := OMA.R_mo_115427_R2.divergence_representation hU cU (fun x => b x - a x)
    (hb.sub ha) (HasCompactSupport.of_support_subset_isCompact hK
      (subset_tsupport _ |>.trans ts)) (ts.trans hKU) hi
  exact moser_div ha hb hd a0 b0 h1 h2
end JS
end PartB2
section PartC1
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
variable {n : ℕ}
noncomputable def iv (y : Space n) : Space n := (‖y‖ ^ 2)⁻¹ • y
noncomputable def J (y : Space n) : ℝ := - ((‖y‖ ^ 2)⁻¹) ^ n
lemma iv_eq (y : Space n) : EuclideanGeometry.inversion 0 1 y = iv y := by
  simp [EuclideanGeometry.inversion, iv]
lemma nsq {y : Space n} (hy : y ≠ 0) : ‖y‖ ^ 2 ≠ 0 := by simpa using hy
lemma norm_iv {y : Space n} : ‖iv y‖ = ‖y‖⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, iv]
  have : ‖y‖ ≠ 0 := by simpa using hy
  unfold iv; rw [norm_smul, norm_inv, norm_pow, norm_norm]; field_simp
lemma iv_ne {y : Space n} (hy : y ≠ 0) : iv y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_iv]; simpa using hy
lemma iv_iv (y : Space n) : iv (iv y) = y := by
  by_cases hy : y = 0
  · simp [hy, iv]
  have h := norm_iv (y := y)
  conv_lhs => unfold iv
  have h2 : (‖y‖) ≠ 0 := by simpa using hy
  rw [show (‖y‖ ^ 2)⁻¹ • y = iv y from rfl, h]
  unfold iv; rw [smul_smul]; field_simp; simp
lemma sm_nsq : ContDiff ℝ ∞ (fun y : Space n => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
lemma sm_nsqi {y : Space n} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun y : Space n => (‖y‖ ^ 2)⁻¹) y :=
  sm_nsq.contDiffAt.inv (nsq hy)
lemma sm_iv {y : Space n} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (iv (n := n)) y :=
  (sm_nsqi hy).smul contDiffAt_id
lemma sm_J {y : Space n} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (J (n := n)) y := ((sm_nsqi hy).pow n).neg
lemma J_neg {y : Space n} (hy : y ≠ 0) : J y < 0 := by
  have := norm_pos_iff.2 hy
  unfold J; have : 0 < ((‖y‖ ^ 2)⁻¹) ^ n := by positivity
  linarith
lemma J_mul {y : Space n} (hy : y ≠ 0) : J (iv y) * J y = 1 := by
  have h2 : (‖y‖) ≠ 0 := by simpa using hy
  unfold J; rw [norm_iv, neg_mul_neg, ← mul_pow]; field_simp; simp
lemma jac_iv {y : Space n} (hy : y ≠ 0) : jac iv y = J y := by
  have h2 : (‖y‖) ≠ 0 := by simpa using hy
  have h3 := (sm_nsqi hy).differentiableAt (by simp)
  have h1 := jac_radial h3 (inv_ne_zero (nsq hy))
  have h4 : fderiv ℝ (fun y : Space n => (‖y‖ ^ 2)⁻¹) y y = -2 * (‖y‖ ^ 2)⁻¹ := by
    have := ((hasDerivAt_inv (nsq hy)).comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv
    have e : (fun y : Space n => (‖y‖ ^ 2)⁻¹) = (fun t : ℝ => t⁻¹) ∘ fun y => ‖y‖ ^ 2 := rfl
    rw [e, this]
    simp; field_simp
  have h5 : jac iv y = jac (fun y : Space n => (‖y‖ ^ 2)⁻¹ • y) y := rfl
  rw [h5, h1, h4, finrank_euclideanSpace_fin]
  unfold J; field_simp; ring
lemma glue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F V : Space n → X} {r : ℝ} (hr : 0 < r)
    (hF : ∀ y ≠ 0, ContDiffAt ℝ ∞ F y) (hV : ∀ y ∈ ball (0 : Space n) r, ContDiffAt ℝ ∞ V y)
    (h : ∀ y ≠ 0, ‖y‖ < r → V y = F y) :
    ∃ V' : Space n → X, ContDiff ℝ ∞ V' ∧ (∀ y ≠ 0, V' y = F y) ∧ ∀ y, ‖y‖ < r → V' y = V y := by
  classical
  have h2 : ∀ y, ‖y‖ < r → (if y = 0 then V 0 else F y) = V y := fun y hy => by
    split_ifs with h0
    · rw [h0]
    · exact (h y h0 hy).symm
  refine ⟨fun y => if y = 0 then V 0 else F y, ?_, fun y hy => by simp [hy], h2⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    refine (hV 0 (mem_ball_self hr)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : Space n) hr] with z hz
    exact h2 z (by simpa using hz)
  · refine (hF y hy).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact if_neg hz
structure Pair (G H : Space n → ℝ) : Prop where
  sG : ContDiff ℝ ∞ G
  sH : ContDiff ℝ ∞ H
  link : ∀ y ≠ 0, H y = G (iv y) * J y
lemma Pair.symm {G H : Space n → ℝ} (h : Pair G H) : Pair H G :=
  ⟨h.sH, h.sG, fun y hy => by rw [h.link _ (iv_ne hy), iv_iv, mul_assoc, J_mul hy, mul_one]⟩
def Rz (G : Space n → ℝ) : Prop :=
  ∃ W V : Space n → Space n, ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ V ∧ (∀ y ≠ 0, V y = W (iv y)) ∧
    ∀ x, jac W x = G x
lemma dense_ne (hn : 0 < n) : Dense {y : Space n | y ≠ 0} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact dense_compl_singleton 0
lemma Rz.swap (hn : 0 < n) {G H : Space n → ℝ} (h : Pair G H) (hr : Rz H) : Rz G := by
  obtain ⟨W, V, sW, sV, l, e⟩ := hr
  refine ⟨V, W, sV, sW, fun y hy => by rw [l _ (iv_ne hy), iv_iv], ?_⟩
  have : jac V = G := by
    refine Continuous.ext_on (dense_ne hn) (continuous_jac sV) h.sG.continuous fun y hy => ?_
    have hy : y ≠ 0 := hy
    have h1 : V =ᶠ[𝓝 y] W ∘ iv := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz using l z hz
    rw [jac_congr h1, jac_comp (sW.differentiable (by simp) _) ((sm_iv hy).differentiableAt (by simp)),
      e, jac_iv hy, h.symm.link y hy]
  exact fun x => congrFun this x
lemma iv_out {R : ℝ} (hR : 0 < R) {y : Space n} (hy : y ≠ 0) (h : ‖y‖ < R⁻¹) : iv y ∉ ball (0:Space n) R := by
  rw [mem_ball_zero_iff, norm_iv, not_lt]
  exact ((lt_inv_comm₀ (norm_pos_iff.2 hy) hR).1 h).le
lemma pull {R : ℝ} (hR : 0 < R) {f g : Space n → Space n} (d : Dif (ball 0 R) f g)
    {G H : Space n → ℝ} (h : Pair G H) :
    ∃ H', Pair (push G g) H' ∧ (∀ z, ‖z‖ < R⁻¹ → H' z = H z) ∧ (Rz (push G g) → Rz G) := by
  have sp := push_smooth d h.sG
  obtain ⟨H', s, a, b⟩ := glue (F := fun y => push G g (iv y) * J y) (V := H) (inv_pos.2 hR)
    (fun y hy => (sp.contDiffAt.comp y (sm_iv hy)).mul (sm_J hy)) (fun y _ => h.sH.contDiffAt)
    (fun y hy hy' => by simp only [push_eq_off d (iv_out hR hy hy'), h.link y hy])
  refine ⟨H', ⟨sp, s, a⟩, b, ?_⟩
  rintro ⟨W, V, sW, sV, l, e⟩
  obtain ⟨V', s', a', -⟩ := glue (F := fun y => W (f (iv y))) (V := V) (inv_pos.2 hR)
    (fun y hy => sW.contDiffAt.comp y (d.sf.contDiffAt.comp y (sm_iv hy))) (fun y _ => sV.contDiffAt)
    (fun y hy hy' => by simp only [d.eq_off (iv_out hR hy hy'), l y hy])
  refine ⟨W ∘ f, V', sW.comp d.sf, s', a', fun x => ?_⟩
  rw [jac_comp (sW.differentiable (by simp) _) (d.sf.differentiable (by simp) _), e, push_pull d]
noncomputable def ray (G : Space n → ℝ) (x : Space n) (r : ℝ) : ℝ := ∫ s in (0:ℝ)..r, G (s • x) * s ^ (n - 1)
noncomputable def kap (G : Space n → ℝ) (x : Space n) : ℝ := ∫ s in Icc (0:ℝ) 1, G (s • x) * s ^ (n - 1)
lemma ray_deriv {G : Space n → ℝ} (hG : Continuous G) (x : Space n) (r : ℝ) :
    HasDerivAt (ray G x) (G (r • x) * r ^ (n - 1)) r :=
  (show Continuous fun s : ℝ => G (s • x) * s ^ (n - 1) by fun_prop).integral_hasStrictDerivAt 0 r
    |>.hasDerivAt
lemma ray_kap (hn : 0 < n) (G : Space n → ℝ) (x : Space n) (r : ℝ) : ray G x r = r ^ n * kap G (r • x) := by
  unfold ray kap
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
      (f := fun s => G (s • x) * s ^ (n - 1)) r
  simp only [zero_mul, one_mul] at this
  rw [← this, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext s
  rw [smul_smul, mul_pow]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring
lemma kap_smooth {G : Space n → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (kap G) :=
  OMA.R_mo_115427_R2.param_smooth (A := fun q : Space n × ℝ => G (q.2 • q.1) * q.2 ^ (n - 1))
    isCompact_Icc (by fun_prop)
lemma kap_euler (hn : 0 < n) {G : Space n → ℝ} (hG : ContDiff ℝ ∞ G) (x : Space n) :
    n * kap G x + fderiv ℝ (kap G) x x = G x := by
  have h1 := ray_deriv hG.continuous x 1
  have h2 : HasDerivAt (fun r : ℝ => r • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have h3 : HasFDerivAt (kap G) (fderiv ℝ (kap G) x) ((1:ℝ) • x) := by
    rw [one_smul]; exact ((kap_smooth hG).differentiable (by simp) x).hasFDerivAt
  have h4 := (hasDerivAt_pow n (1:ℝ)).mul (h3.comp_hasDerivAt 1 h2)
  have h5 : ray G x = (fun r : ℝ => r ^ n) * (kap G ∘ fun r : ℝ => r • x) :=
    funext fun r => ray_kap hn G x r
  rw [h5] at h1
  have := h4.unique h1
  simpa using this
lemma ray_link {G H : Space n → ℝ} (hn : 0 < n) (h : Pair G H) {x : Space n} (hx : ‖x‖ = 1)
    (h1 : ray G x 1 = ray H x 1) {r : ℝ} (hr : 0 < r) : ray G x r = ray H x r⁻¹ := by
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (fun t => ray G x t - ray H x t⁻¹) 0 t := by
    intro t ht
    have ht : 0 < t := ht
    have h2 := (ray_deriv h.sG.continuous x t).sub
      ((ray_deriv h.sH.continuous x t⁻¹).comp t (hasDerivAt_inv ht.ne'))
    have h3 : t⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero ht.ne') (norm_ne_zero_iff.1 (by rw [hx]; simp))
    have h4 : ‖t⁻¹ • x‖ = t⁻¹ := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    have h5 : iv (t⁻¹ • x) = t • x := by
      unfold iv; rw [h4, smul_smul]; congr 1; field_simp
    have h6 : J (t⁻¹ • x) = - (t ^ 2) ^ n := by unfold J; rw [h4]; simp
    rw [h.link _ h3, h5, h6] at h2
    have h7 : G (t • x) * t ^ (n - 1) - G (t • x) * -(t ^ 2) ^ n * t⁻¹ ^ (n - 1) * -(t ^ 2)⁻¹ = 0 := by
      generalize G (t • x) = u
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e1 : t ^ m * t⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
      have e2 : t ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      simp only [Nat.add_sub_cancel]
      linear_combination (-u * t ^ m * (t ^ 2 * (t ^ 2)⁻¹)) * e1 - u * t ^ m * e2
    rw [h7] at h2; exact h2
  have h2 := (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun t => ray G x t - ray H x t⁻¹)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have h7 := (hd t ht).hasFDerivAt.hasFDerivWithinAt (s := Ioi 0)
      rw [h7.fderivWithin (uniqueDiffOn_Ioi 0 t ht)]; ext; simp) (x := r) (y := 1) hr (mem_Ioi.2 one_pos)
  simp only [inv_one, h1, sub_self] at h2
  linarith
lemma formula (hn : 0 < n) {G H : Space n → ℝ} (h : Pair G H) (G0 : 0 < G 0) (H0 : 0 < H 0)
    (rG : ∀ x, ‖x‖ = 1 → ∀ r, 0 < r → r ≤ 1 → 0 < ray G x r)
    (rH : ∀ x, ‖x‖ = 1 → ∀ r, 0 < r → r ≤ 1 → 0 < ray H x r)
    (tot : ∀ x, ‖x‖ = 1 → ray G x 1 = ray H x 1) : Rz G := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have pos : ∀ {G H : Space n → ℝ}, Pair G H → 0 < G 0 →
      (∀ x, ‖x‖ = 1 → ∀ r, 0 < r → r ≤ 1 → 0 < ray G x r) →
      (∀ x, ‖x‖ = 1 → ∀ r, 0 < r → r ≤ 1 → 0 < ray H x r) →
      (∀ x, ‖x‖ = 1 → ray G x 1 = ray H x 1) → ∀ y, 0 < kap G y := by
    intro G H h G0 rG rH tot y
    by_cases hy : y = 0
    · subst hy
      have := kap_euler hn h.sG 0
      simp only [map_zero, add_zero] at this
      rw [← this] at G0; exact (pos_iff_pos_of_mul_pos G0).1 n0
    · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
      have e1 : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']
      have e2 : ‖y‖ • ‖y‖⁻¹ • y = y := by rw [smul_smul, mul_inv_cancel₀ hy'.ne', one_smul]
      have e3 := ray_kap hn G (‖y‖⁻¹ • y) ‖y‖
      rw [e2] at e3
      have : 0 < ray G (‖y‖⁻¹ • y) ‖y‖ := by
        rcases le_total ‖y‖ 1 with h1 | h1
        · exact rG _ e1 _ hy' h1
        · rw [ray_link hn h e1 (tot _ e1) hy']
          exact rH _ e1 _ (inv_pos.2 hy') (inv_le_one_of_one_le₀ h1)
      rw [e3] at this; exact (pos_iff_pos_of_mul_pos this).1 (by positivity)
  have pG := pos h G0 rG rH tot
  have pH := pos h.symm H0 rH rG (fun x hx => (tot x hx).symm)
  have sm : ∀ {G : Space n → ℝ}, ContDiff ℝ ∞ G → (∀ y, 0 < kap G y) →
      ContDiff ℝ ∞ (fun y => (n * kap G y) ^ ((1:ℝ)/n)) := by
    intro G hG hp
    exact (contDiff_const.mul (kap_smooth hG)).rpow_const_of_ne fun y => (mul_pos n0 (hp y)).ne'
  refine ⟨fun y => (n * kap G y) ^ ((1:ℝ)/n) • y, fun y => (n * kap H y) ^ ((1:ℝ)/n) • y,
    (sm h.sG pG).smul contDiff_id, (sm h.sH pH).smul contDiff_id, ?_, ?_⟩
  · intro y hy
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have e1 : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']
    have e2 : ‖y‖ • ‖y‖⁻¹ • y = y := by rw [smul_smul, mul_inv_cancel₀ hy'.ne', one_smul]
    have e3 := ray_kap hn H (‖y‖⁻¹ • y) ‖y‖
    have e4 := ray_kap hn G (‖y‖⁻¹ • y) ‖y‖⁻¹
    have e5 : ‖y‖⁻¹ • ‖y‖⁻¹ • y = iv y := by unfold iv; rw [smul_smul]; congr 1; field_simp
    rw [e2] at e3
    rw [e5, ray_link hn h e1 (tot _ e1) (inv_pos.2 hy'), inv_inv, e3] at e4
    have e6 : kap G (iv y) = (‖y‖ ^ 2) ^ n * kap H y := by
      have : (‖y‖⁻¹) ^ n ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      rw [← e4]; rw [inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]; field_simp
    have e7 : ((n:ℝ) * kap G (iv y)) ^ ((1:ℝ)/n) = ‖y‖ ^ 2 * (n * kap H y) ^ ((1:ℝ)/n) := by
      rw [e6, show (n:ℝ) * ((‖y‖ ^ 2) ^ n * kap H y) = (‖y‖ ^ 2) ^ n * (n * kap H y) by ring,
        Real.mul_rpow (by positivity) (mul_pos n0 (pH y)).le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      rw [mul_one_div_cancel n0.ne', Real.rpow_one]
    simp only [e7]
    unfold iv; rw [smul_smul]; congr 1; field_simp
  · intro x
    let m := fun y => (n * kap G y) ^ ((1:ℝ)/n)
    have sm' := sm h.sG pG
    have mp : ∀ y, 0 < m y := fun y => Real.rpow_pos_of_pos (mul_pos n0 (pG y)) _
    have mn : ∀ y, m y ^ n = n * kap G y := fun y => by
      simp only [m]; rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos n0 (pG y)).le,
        one_div_mul_cancel n0.ne', Real.rpow_one]
    have dm : DifferentiableAt ℝ m x := sm'.differentiable (by simp) x
    have h1 := jac_radial dm (mp x).ne'
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : fderiv ℝ (fun y => m y ^ n) x x = n * m x ^ (n-1) * fderiv ℝ m x x := by
      rw [(dm.hasFDerivAt.pow n).fderiv]; simp
    have h3 : fderiv ℝ (fun y => m y ^ n) x x = n * fderiv ℝ (kap G) x x := by
      rw [funext mn, fderiv_const_mul ((kap_smooth h.sG).differentiable (by simp) x)]; simp
    have h4 : m x ^ (n-1) * fderiv ℝ m x x = fderiv ℝ (kap G) x x := by
      apply mul_left_cancel₀ n0.ne'
      rw [← h3, h2]; ring
    have h5 : m x ^ n = m x ^ (n-1) * m x := by
      rw [← pow_succ]; congr 1; omega
    show jac (fun y => m y • y) x = G x
    rw [h1, ← kap_euler hn h.sG x, ← h4, ← mn x, mul_add, mul_one]
    congr 1
    rw [h5]; have := (mp x).ne'; field_simp
end JS
end PartC1
section PartD1
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
lemma dyn {K : ℝ → ℝ} (hK : Continuous K) {b : ℕ → ℝ} (b0 : b 0 ∈ Ioo 0 Real.pi)
    (Kp : ∀ x ∈ Icc 0 Real.pi, 0 < K x) (K1 : ∀ x, K x < 1)
    (hb : ∀ m, b (m+1) = b m - K (b m) * Real.sin (b m)) : Tendsto b atTop (𝓝 0) := by
  have inv : ∀ m, 0 < b m ∧ b m ≤ b 0 := by
    intro m
    induction m with
    | zero => exact ⟨b0.1, le_rfl⟩
    | succ m ih =>
      have h1 : b m < Real.pi := ih.2.trans_lt b0.2
      have h2 := Real.sin_pos_of_pos_of_lt_pi ih.1 h1
      have h3 := Real.sin_lt ih.1
      have h4 := Kp (b m) ⟨ih.1.le, h1.le⟩
      have h5 := K1 (b m)
      rw [hb]
      constructor
      · nlinarith
      · nlinarith [mul_pos h4 h2, ih.2]
  have anti : Antitone b := antitone_nat_of_succ_le fun m => by
    have h1 : b m < Real.pi := (inv m).2.trans_lt b0.2
    have h2 := Real.sin_pos_of_pos_of_lt_pi (inv m).1 h1
    have h4 := Kp (b m) ⟨(inv m).1.le, h1.le⟩
    rw [hb]; nlinarith [mul_pos h4 h2]
  have bb : BddBelow (range b) := ⟨0, by rintro _ ⟨m, rfl⟩; exact (inv m).1.le⟩
  have hL := tendsto_atTop_ciInf anti bb
  set L := ⨅ m, b m
  have L0 : 0 ≤ L := ge_of_tendsto' hL fun m => (inv m).1.le
  have L1 : L ≤ b 0 := le_of_tendsto' hL fun m => (inv m).2
  have h1 : Tendsto (fun m => b (m+1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m => b (m+1)) atTop (𝓝 (L - K L * Real.sin L)) := by
    simp_rw [hb]
    exact hL.sub (((hK.tendsto L).comp hL).mul ((Real.continuous_sin.tendsto L).comp hL))
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : K L * Real.sin L = 0 := by linarith
  have h5 : L = 0 := by
    by_contra hc
    have hp : 0 < L := lt_of_le_of_ne L0 (Ne.symm hc)
    have h6 := Real.sin_pos_of_pos_of_lt_pi hp (L1.trans_lt b0.2)
    have h7 := Kp L ⟨L0, (L1.trans_lt b0.2).le⟩
    exact absurd h4 (mul_pos h7 h6).ne'
  rwa [h5] at hL
lemma dyn_pos {K : ℝ → ℝ} (hK : Continuous K) {b : ℕ → ℝ} (b0 : b 0 ∈ Ioo (-Real.pi) Real.pi) (b00 : b 0 ≠ 0)
    (Kp : ∀ x ∈ Icc (-Real.pi) Real.pi, 0 < K x) (K1 : ∀ x, K x < 1)
    (hb : ∀ m, b (m+1) = b m - K (b m) * Real.sin (b m)) : ∀ᶠ m in atTop, 0 < Real.cos (b m) := by
  have fin : Tendsto b atTop (𝓝 0) → ∀ᶠ m in atTop, 0 < Real.cos (b m) := fun h => by
    have := (Real.continuous_cos.tendsto 0).comp h
    rw [Real.cos_zero] at this
    exact this.eventually (lt_mem_nhds one_pos)
  rcases lt_or_gt_of_ne b00 with h | h
  · have := dyn (K := fun x => K (-x)) (b := fun m => - b m) (by fun_prop)
      ⟨by linarith, by linarith [b0.1]⟩ (fun x hx => Kp _ ⟨by linarith [hx.2], by linarith [hx.1, Real.pi_pos]⟩)
      (fun x => K1 _) (fun m => by rw [hb, neg_neg, Real.sin_neg]; ring)
    exact fin (by simpa using this.neg)
  · exact fin (dyn hK ⟨h, b0.2⟩ (fun x hx => Kp _ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩) K1 hb)
lemma dyn_neg {K : ℝ → ℝ} (hK : Continuous K) {b : ℕ → ℝ} (b0 : b 0 ∈ Ioo (-Real.pi) Real.pi) (b00 : b 0 ≠ 0)
    (Kp : ∀ x ∈ Icc (-Real.pi) Real.pi, K x < 0) (K1 : ∀ x, -1 < K x)
    (hb : ∀ m, b (m+1) = b m - K (b m) * Real.sin (b m)) : ∀ᶠ m in atTop, Real.cos (b m) < 0 := by
  rcases lt_or_gt_of_ne b00 with h | h
  · have := dyn (K := fun x => - K (x - Real.pi)) (b := fun m => b m + Real.pi) (by fun_prop)
      ⟨by linarith [b0.1], by linarith⟩
      (fun x hx => by have := Kp (x - Real.pi) ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩; linarith)
      (fun x => by linarith [K1 (x - Real.pi)])
      (fun m => by rw [hb, add_sub_cancel_right, Real.sin_add_pi]; ring)
    have h2 := (Real.continuous_cos.tendsto 0).comp this
    rw [Real.cos_zero] at h2
    filter_upwards [h2.eventually (lt_mem_nhds one_pos)] with m hm
    simp only [Function.comp, Real.cos_add_pi] at hm; linarith
  · have := dyn (K := fun x => - K (Real.pi - x)) (b := fun m => Real.pi - b m) (by fun_prop)
      ⟨by linarith [b0.2], by linarith⟩
      (fun x hx => by have := Kp (Real.pi - x) ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩; linarith)
      (fun x => by linarith [K1 (Real.pi - x)])
      (fun m => by rw [hb, sub_sub_cancel, Real.sin_pi_sub]; ring)
    have h2 := (Real.continuous_cos.tendsto 0).comp this
    rw [Real.cos_zero] at h2
    filter_upwards [h2.eventually (lt_mem_nhds one_pos)] with m hm
    simp only [Function.comp, Real.cos_pi_sub] at hm; linarith
variable {n : ℕ}
noncomputable def bmp (ρ : ℝ) (y : Space n) : ℝ :=
  expNegInvGlue (‖y‖ ^ 2 - ρ ^ 2) * expNegInvGlue ((ρ⁻¹) ^ 2 - ‖y‖ ^ 2)
lemma bmp_smooth (ρ : ℝ) : ContDiff ℝ ∞ (bmp (n := n) ρ) := by
  unfold bmp
  exact (expNegInvGlue.contDiff.comp (sm_nsq.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub sm_nsq))
lemma bmp_nonneg (ρ : ℝ) (y : Space n) : 0 ≤ bmp ρ y :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
lemma bmp_pos {ρ : ℝ} (hρ : 0 < ρ) {y : Space n} (h1 : ρ < ‖y‖) (h2 : ‖y‖ < ρ⁻¹) : 0 < bmp ρ y := by
  unfold bmp
  refine mul_pos (expNegInvGlue.pos_of_pos ?_) (expNegInvGlue.pos_of_pos ?_)
  · have := pow_lt_pow_left₀ h1 hρ.le two_ne_zero; linarith
  · have := pow_lt_pow_left₀ h2 (norm_nonneg y) two_ne_zero; linarith
lemma bmp_zero {ρ : ℝ} (hρ : 0 < ρ) {y : Space n} (h : ‖y‖ ≤ ρ ∨ ρ⁻¹ ≤ ‖y‖) : bmp ρ y = 0 := by
  unfold bmp
  rcases h with h | h
  · rw [expNegInvGlue.zero_of_nonpos, zero_mul]
    have := pow_le_pow_left₀ (norm_nonneg y) h 2; linarith
  · rw [mul_comm, expNegInvGlue.zero_of_nonpos, zero_mul]
    have := pow_le_pow_left₀ (inv_nonneg.2 hρ.le) h 2; linarith
noncomputable def Rm (ρ : ℝ) (p : Space n → ℝ) (t : ℝ) (y : Space n) : Space n := (1 - t * (bmp ρ y * p y)) • y
lemma radial_dyn {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) {p : Space n → ℝ} {N : ℕ} (cp : Continuous p)
    (hp : ∀ r : ℝ, ∀ y, p (r • y) = r ^ N * p y) {t : ℝ} (ht : 0 < t) (hs : ∀ y, t * |bmp ρ y * p y| < 1)
    {x : Space n} (x1 : ρ < ‖x‖) (x2 : ‖x‖ < ρ⁻¹) :
    (0 < p x → ∀ᶠ k in atTop, ‖(Rm ρ p t)^[k] x‖ < 1) ∧
    (p x < 0 → ∀ᶠ k in atTop, 1 < ‖(Rm ρ p t)^[k] x‖) := by
  let r : ℕ → ℝ := fun k => Nat.rec 1 (fun _ r => r * (1 - t * (bmp ρ (r • x) * p (r • x)))) k
  have r0 : r 0 = 1 := rfl
  have rs : ∀ k, r (k+1) = r k * (1 - t * (bmp ρ (r k • x) * p (r k • x))) := fun k => rfl
  have hr : ∀ k, (Rm ρ p t)^[k] x = r k • x := by
    intro k
    induction k with
    | zero => simp [r0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, rs, Rm, smul_smul, mul_comm]
  have fac : ∀ y, 0 < 1 - t * (bmp ρ y * p y) := fun y => by
    have h2 := hs y
    have h3 : t * (bmp ρ y * p y) ≤ t * |bmp ρ y * p y| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
    linarith
  have rp : ∀ k, 0 < r k := by
    intro k; induction k with
    | zero => rw [r0]; exact one_pos
    | succ k ih => rw [rs]; exact mul_pos ih (fac _)
  have xp : 0 < ‖x‖ := hρ.trans x1
  have nr : ∀ k, ‖(Rm ρ p t)^[k] x‖ = r k * ‖x‖ := fun k => by
    rw [hr, norm_smul, Real.norm_of_nonneg (rp k).le]
  have lim : ∀ L, Tendsto r atTop (𝓝 L) → p x ≠ 0 → L = 0 ∨ (0 ≤ L ∧ (L * ‖x‖ ≤ ρ ∨ ρ⁻¹ ≤ L * ‖x‖)) := by
    intro L hL hpx
    have L0 : 0 ≤ L := ge_of_tendsto' hL fun m => (rp m).le
    have a1 : Tendsto (fun m => r (m+1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
    have c : Continuous fun s : ℝ => s * (1 - t * (bmp ρ (s • x) * p (s • x))) := by
      have := (bmp_smooth (n := n) ρ).continuous
      fun_prop
    have a2 : Tendsto (fun m => r (m+1)) atTop (𝓝 (L * (1 - t * (bmp ρ (L • x) * p (L • x))))) := by
      simp_rw [rs]; exact (c.tendsto L).comp hL
    have a3 := tendsto_nhds_unique a1 a2
    by_cases hz : L = 0
    · exact Or.inl hz
    · right; refine ⟨L0, ?_⟩
      by_contra hc
      simp only [not_or, not_le] at hc
      have n1 : ‖L • x‖ = L * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg L0]
      have b1 : 0 < bmp ρ (L • x) := bmp_pos hρ (by rw [n1]; exact hc.1) (by rw [n1]; exact hc.2)
      have a4 : L * (t * (bmp ρ (L • x) * (L ^ N * p x))) = 0 := by rw [← hp]; linarith
      have : L * (t * (bmp ρ (L • x) * (L ^ N * p x))) ≠ 0 := by
        have := pow_ne_zero N hz
        have := b1.ne'; have := ht.ne'
        positivity
      exact this a4
  have ri : 1 < ρ⁻¹ := (one_lt_inv₀ hρ).2 h1
  constructor
  · intro hpx
    have anti : Antitone r := antitone_nat_of_succ_le fun k => by
      rw [rs, hp]
      have : 0 ≤ t * (bmp ρ (r k • x) * (r k ^ N * p x)) := by
        have := bmp_nonneg ρ (r k • x); have := rp k; positivity
      nlinarith [rp k]
    have hL := tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨m, rfl⟩; exact (rp m).le⟩
    set L := ⨅ m, r m
    have L1 : L ≤ 1 := le_of_tendsto' hL fun m => by rw [← r0]; exact anti (Nat.zero_le m)
    have h3 : L * ‖x‖ < 1 := by
      rcases lim L hL hpx.ne' with h | ⟨h0, h | h⟩
      · rw [h]; simp
      · linarith
      · exfalso; nlinarith
    filter_upwards [(hL.mul_const ‖x‖).eventually (gt_mem_nhds h3)] with k hk
    rw [nr]; exact hk
  · intro hpx
    have mono : Monotone r := monotone_nat_of_le_succ fun k => by
      rw [rs, hp]
      have : 0 ≤ t * (bmp ρ (r k • x) * (r k ^ N * (-p x))) := by
        have := bmp_nonneg ρ (r k • x); have := rp k; have : 0 < - p x := by linarith
        positivity
      nlinarith [rp k]
    rcases tendsto_of_monotone mono with h | ⟨L, hL⟩
    · filter_upwards [(h.atTop_mul_const xp).eventually (eventually_gt_atTop 1)] with k hk
      rw [nr]; exact hk
    · have L1 : 1 ≤ L := ge_of_tendsto' hL fun m => by rw [← r0]; exact mono (Nat.zero_le m)
      have h3 : 1 < L * ‖x‖ := by
        rcases lim L hL hpx.ne with h | ⟨h0, h | h⟩
        · linarith
        · exfalso; nlinarith
        · linarith
      filter_upwards [(hL.mul_const ‖x‖).eventually (lt_mem_nhds h3)] with k hk
      rw [nr]; exact hk
end JS
end PartD1
section PartD2
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427 Complex
variable {n : ℕ} (hn : 2 ≤ n)
noncomputable def zt (y : Space n) : ℂ := (y ⟨0, by omega⟩ : ℂ) + (y ⟨1, by omega⟩ : ℂ) * I
noncomputable def jt (w : ℂ) : Space n :=
  EuclideanSpace.single ⟨0, by omega⟩ w.re + EuclideanSpace.single ⟨1, by omega⟩ w.im
lemma zt_re (y : Space n) : (zt hn y).re = y ⟨0, by omega⟩ := by simp [zt]
lemma zt_im (y : Space n) : (zt hn y).im = y ⟨1, by omega⟩ := by simp [zt]
lemma zt_smooth : ContDiff ℝ ∞ (zt (n := n) hn) := by
  unfold zt
  have h : ∀ i : Fin n, ContDiff ℝ ∞ fun y : Space n => ((y i : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id i)
  exact (h _).add ((h _).mul contDiff_const)
lemma jt_smooth : ContDiff ℝ ∞ (jt (n := n) hn) := by
  have e : jt (n := n) hn = fun w => w.re • EuclideanSpace.single ⟨0, by omega⟩ (1:ℝ)
      + w.im • EuclideanSpace.single ⟨1, by omega⟩ (1:ℝ) := by
    funext w; unfold jt; ext i; simp [Pi.single_apply]
  rw [e]
  exact (Complex.reCLM.contDiff.smul contDiff_const).add (Complex.imCLM.contDiff.smul contDiff_const)
lemma jt_add (w v : ℂ) : jt (n := n) hn (w + v) = jt hn w + jt hn v := by
  unfold jt; ext i; simp [Pi.single_apply]; split_ifs <;> ring
lemma zt_jt (y : Space n) (w : ℂ) : zt hn (y + jt hn w) = zt hn y + w := by
  apply Complex.ext
  · rw [Complex.add_re, zt_re, zt_re]; simp [jt, Pi.single_apply]
  · rw [Complex.add_im, zt_im, zt_im]; simp [jt, Pi.single_apply]
lemma zt_smul (r : ℝ) (y : Space n) : zt hn (r • y) = r * zt hn y := by
  apply Complex.ext
  · rw [zt_re]; simp [zt_re]
  · rw [zt_im]; simp [zt_im]
lemma norm_jt (y : Space n) (w : ℂ) (h : normSq (zt hn y + w) = normSq (zt hn y)) :
    ‖y + jt hn w‖ = ‖y‖ := by
  have h1 : ‖y + jt hn w‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [@norm_add_sq_real]
    have h2 : inner ℝ y (jt hn w) = (zt hn y).re * w.re + (zt hn y).im * w.im := by
      unfold jt
      rw [inner_add_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, zt_re, zt_im]
      simp; ring
    have h3 : ‖jt (n := n) hn w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      unfold jt
      rw [@norm_add_sq_real, EuclideanSpace.inner_single_right]
      simp [Pi.single_apply]
    rw [h2, h3]
    simp only [normSq_apply, add_re, add_im] at h
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
noncomputable def rot (φ : ℝ) (y : Space n) : Space n := y + jt hn ((exp (φ * I) - 1) * zt hn y)
lemma zt_rot (φ : ℝ) (y : Space n) : zt hn (rot hn φ y) = exp (φ * I) * zt hn y := by
  unfold rot; rw [zt_jt]; ring
lemma norm_rot (φ : ℝ) (y : Space n) : ‖rot hn φ y‖ = ‖y‖ := by
  apply norm_jt
  have : zt hn y + (exp (φ * I) - 1) * zt hn y = exp (φ * I) * zt hn y := by ring
  rw [this, normSq_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I]; simp
lemma rot_zero (y : Space n) : rot hn 0 y = y := by
  unfold rot; ext i; simp [jt]
lemma rot_rot (a b : ℝ) (y : Space n) : rot hn a (rot hn b y) = rot hn (a + b) y := by
  have h : rot hn a (rot hn b y) = rot hn b y + jt hn ((exp (a * I) - 1) * zt hn (rot hn b y)) := rfl
  rw [h, zt_rot]
  unfold rot
  rw [add_assoc, ← jt_add]
  congr 2
  push_cast; rw [add_mul, Complex.exp_add]; ring
lemma rot_smooth : ContDiff ℝ ∞ (fun p : ℝ × Space n => rot hn p.1 p.2) := by
  unfold rot
  refine contDiff_snd.add ((jt_smooth hn).comp (ContDiff.mul (ContDiff.sub ?_ contDiff_const)
    ((zt_smooth hn).comp contDiff_snd)))
  exact ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
noncomputable def Sm (ρ : ℝ) (G : Space n → ℝ) (N : ℕ) (t : ℝ) (y : Space n) : Space n :=
  rot hn (- (t * (bmp ρ y * G y * (zt hn y ^ N).im))) y
lemma angular_dyn {ρ : ℝ} (hρ : 0 < ρ) {G : Space n → ℝ} (cG : Continuous G) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (hs : ∀ y, N * t * (|bmp ρ y * G y| * ‖zt hn y‖ ^ N) < 1)
    {x : Space n} (x1 : ρ < ‖x‖) (x2 : ‖x‖ < ρ⁻¹) (hx : (zt hn x ^ N).im ≠ 0) :
    (∀ m, ‖(Sm hn ρ G N t)^[m] x‖ = ‖x‖) ∧
    ((∀ φ : ℝ, |φ| ≤ 2 * Real.pi / N → 0 < G (rot hn φ x)) →
      ∀ᶠ m in atTop, 0 < (zt hn ((Sm hn ρ G N t)^[m] x) ^ N).re) ∧
    ((∀ φ : ℝ, |φ| ≤ 2 * Real.pi / N → G (rot hn φ x) < 0) →
      ∀ᶠ m in atTop, (zt hn ((Sm hn ρ G N t)^[m] x) ^ N).re < 0) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  let φ : ℕ → ℝ := fun k => Nat.rec 0 (fun _ f => f + (- (t * (bmp ρ (rot hn f x) * G (rot hn f x) *
    (zt hn (rot hn f x) ^ N).im)))) k
  have f0 : φ 0 = 0 := rfl
  have fs : ∀ k, φ (k+1) = φ k + (- (t * (bmp ρ (rot hn (φ k) x) * G (rot hn (φ k) x) *
    (zt hn (rot hn (φ k) x) ^ N).im))) := fun k => rfl
  have hf : ∀ k, (Sm hn ρ G N t)^[k] x = rot hn (φ k) x := by
    intro k
    induction k with
    | zero => rw [f0, rot_zero]; rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, fs, Sm, rot_rot, add_comm]
  set z := zt hn x with hz
  have z0 : z ≠ 0 := fun h => hx (by rw [h, zero_pow hN.ne']; simp)
  have zp : 0 < ‖z‖ := norm_pos_iff.2 z0
  let b : ℕ → ℝ := fun k => arg (z ^ N) + N * φ k
  have b0 : b 0 = arg (z ^ N) := by simp [b, f0]
  have pw : ∀ φ : ℝ, zt hn (rot hn φ x) ^ N = (‖z‖ ^ N : ℝ) * exp ((arg (z ^ N) + N * φ : ℝ) * I) := by
    intro φ
    rw [zt_rot, mul_pow, ← Complex.exp_nat_mul]
    conv_lhs => rw [← hz, ← norm_mul_exp_arg_mul_I (z ^ N), norm_pow]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have im' : ∀ k, (zt hn (rot hn (φ k) x) ^ N).im = ‖z‖ ^ N * Real.sin (b k) := fun k => by
    rw [pw, im_ofReal_mul, exp_ofReal_mul_I_im]
  have re' : ∀ k, (zt hn (rot hn (φ k) x) ^ N).re = ‖z‖ ^ N * Real.cos (b k) := fun k => by
    rw [pw, re_ofReal_mul, exp_ofReal_mul_I_re]
  let K : ℝ → ℝ := fun β => N * t * (bmp ρ (rot hn ((β - b 0) / N) x) * G (rot hn ((β - b 0) / N) x) * ‖z‖ ^ N)
  have cK : Continuous K := by
    have h1 : Continuous fun β : ℝ => rot hn ((β - b 0) / N) x :=
      (rot_smooth hn).continuous.comp (by fun_prop : Continuous fun β : ℝ => (((β - b 0) / N : ℝ), x))
    have h2 := (bmp_smooth (n := n) ρ).continuous
    fun_prop
  have hK : ∀ β, |K β| < 1 := fun β => by
    have h1 := hs (rot hn ((β - b 0) / N) x)
    have h2 : ‖zt hn (rot hn ((β - b 0) / N) x)‖ = ‖z‖ := by
      rw [zt_rot, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    rw [h2] at h1
    have : |K β| = N * t * (|bmp ρ (rot hn ((β - b 0) / N) x) * G (rot hn ((β - b 0) / N) x)| * ‖z‖ ^ N) := by
      simp only [K]; rw [abs_mul, abs_mul _ (‖z‖ ^ N), abs_of_pos (mul_pos N0 ht), abs_of_pos (pow_pos zp N)]
    rw [this]; exact h1
  have bs : ∀ k, b (k+1) = b k - K (b k) * Real.sin (b k) := fun k => by
    have h1 : (b k - b 0) / N = φ k := by simp only [b, f0]; field_simp; ring
    simp only [K, h1]
    have : b (k+1) = arg (z ^ N) + N * φ (k+1) := rfl
    rw [this, fs, im']; simp only [b]; ring
  have bI : b 0 ∈ Ioo (-Real.pi) Real.pi := by
    rw [b0]
    refine ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) fun h => hx ?_⟩
    exact (arg_eq_pi_iff.1 h).2
  have bne : b 0 ≠ 0 := by
    rw [b0]; intro h
    exact hx (arg_eq_zero_iff.1 h).2
  have small : ∀ β ∈ Icc (-Real.pi) Real.pi, |(β - b 0) / N| ≤ 2 * Real.pi / N := fun β hβ => by
    rw [abs_div, abs_of_pos N0]
    refine div_le_div_of_nonneg_right ?_ N0.le
    rw [abs_le]; constructor <;> linarith [hβ.1, hβ.2, bI.1, bI.2]
  have bp : ∀ φ, 0 < bmp ρ (rot hn φ x) := fun φ =>
    bmp_pos hρ (by rw [norm_rot]; exact x1) (by rw [norm_rot]; exact x2)
  refine ⟨fun m => by rw [hf, norm_rot], fun h => ?_, fun h => ?_⟩
  · have := dyn_pos cK bI bne (fun β hβ => by
      have h1 := h _ (small β hβ); have h2 := bp ((β - b 0) / N); positivity)
      (fun β => (abs_lt.1 (hK β)).2) bs
    filter_upwards [this] with m hm
    rw [hf, re']; positivity
  · have := dyn_neg cK bI bne (fun β hβ => by
      have h1 := h _ (small β hβ); have h2 := bp ((β - b 0) / N)
      have h3 : 0 < N * t * (bmp ρ (rot hn ((β - b 0) / N) x) * (- G (rot hn ((β - b 0) / N) x)) * ‖z‖ ^ N) := by
        have : 0 < - G (rot hn ((β - b 0) / N) x) := by linarith
        positivity
      simp only [K]; linarith)
      (fun β => (abs_lt.1 (hK β)).1) bs
    filter_upwards [this] with m hm
    rw [hf, re']; exact mul_neg_of_pos_of_neg (pow_pos zp N) hm
lemma null_dirs : ∀ᵐ x : Space n, ∀ N : ℕ, 0 < N → (zt hn x ^ N).im ≠ 0 := by
  have key : ∀ c : ℚ, ∀ᵐ x : Space n, (exp ((-(Real.pi * c) : ℝ) * I) * zt hn x).im ≠ 0 := by
    intro c
    let L : Space n →ₗ[ℝ] ℝ :=
      { toFun := fun x => (exp ((-(Real.pi * c) : ℝ) * I) * zt hn x).im
        map_add' := fun x y => by
          simp only [mul_im, zt_re, zt_im, PiLp.add_apply]; ring
        map_smul' := fun r x => by
          simp only [mul_im, zt_re, zt_im, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL : LinearMap.ker L ≠ ⊤ := by
      intro h
      rw [LinearMap.ker_eq_top] at h
      have h1 : L (jt hn (exp ((Real.pi * c : ℝ) * I) * I)) = 1 := by
        show (_ * zt hn _).im = 1
        have : zt hn (jt hn (exp ((Real.pi * c : ℝ) * I) * I)) = exp ((Real.pi * c : ℝ) * I) * I := by
          have h2 := zt_jt hn 0 (exp ((Real.pi * c : ℝ) * I) * I)
          have h3 : zt (n := n) hn 0 = 0 := by simp [zt]
          rwa [zero_add, h3, zero_add] at h2
        rw [this, ← mul_assoc, ← Complex.exp_add]
        have : ((-(Real.pi * c) : ℝ) * I + (Real.pi * c : ℝ) * I : ℂ) = 0 := by push_cast; ring
        rw [this]; simp
      rw [h] at h1; simp at h1
    have := Measure.addHaar_submodule (volume : Measure (Space n)) _ hL
    rw [ae_iff]
    refine (congrArg _ ?_).trans this
    ext x
    simp only [mem_setOf_eq, not_not, SetLike.mem_coe, LinearMap.mem_ker]
    rfl
  filter_upwards [ae_all_iff.2 key] with x hx N hN h0
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set z := zt hn x with hz
  have h1 : z ^ N = (‖z‖ ^ N : ℝ) * exp ((N * arg z : ℝ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.exp_nat_mul]
    push_cast; congr 2; ring
  rw [h1, im_ofReal_mul, exp_ofReal_mul_I_im] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · have : z = 0 := by simpa using (pow_eq_zero_iff hN.ne').1 h
    exact hx 0 (by rw [this]; simp)
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
    apply hx (m / N)
    have h2 : arg z = Real.pi * ((m / N : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, h2]
    rw [mul_left_comm, ← Complex.exp_add]
    have : ((-(Real.pi * ((m / N : ℚ) : ℝ)) : ℝ) * I + (Real.pi * ((m / N : ℚ) : ℝ) : ℝ) * I : ℂ) = 0 := by
      push_cast; ring
    rw [this]; simp
end JS
end PartD2
section PartD3
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
lemma meas_ev {α : Type*} [MeasurableSpace α] {E : ℕ → Set α} (hE : ∀ k, MeasurableSet (E k)) :
    MeasurableSet {x | ∀ᶠ k in atTop, x ∈ E k} := by
  have : {x | ∀ᶠ k in atTop, x ∈ E k} = ⋃ j, ⋂ k, ⋂ (_ : j ≤ k), E k := by
    ext x; simp [eventually_atTop]
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hE k
lemma select1 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {E : ℕ → Set α}
    (hE : ∀ k, MeasurableSet (E k)) {δ : ENNReal} (h : μ {x | ∀ᶠ k in atTop, x ∈ E k}ᶜ < δ) :
    ∃ k, μ (E k)ᶜ < δ := by
  let T : ℕ → Set α := fun j => (⋂ k, ⋂ (_ : j ≤ k), E k)ᶜ
  have hT : ∀ j, MeasurableSet (T j) := fun j =>
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hE k).compl
  have anti : Antitone T := fun i j hij => compl_subset_compl.2 fun x hx => by
    simp only [mem_iInter] at hx ⊢; exact fun k hk => hx k (hij.trans hk)
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun j => (hT j).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have e : ⋂ j, T j = {x | ∀ᶠ k in atTop, x ∈ E k}ᶜ := by
    ext x; simp [T, eventually_atTop]
  rw [e] at lim
  obtain ⟨j, hj⟩ := (lim.eventually (gt_mem_nhds h)).exists
  refine ⟨j, (measure_mono ?_).trans_lt hj⟩
  exact compl_subset_compl.2 fun x hx => by simp only [mem_iInter] at hx; exact hx j le_rfl
lemma select3 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {E : ℕ → ℕ → ℕ → Set α}
    (hE : ∀ i j k, MeasurableSet (E i j k))
    (h : ∀ᵐ x ∂μ, ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ᶠ k in atTop, x ∈ E i j k) {δ : ENNReal} (hδ : 0 < δ) :
    ∃ i j k, μ (E i j k)ᶜ < δ := by
  have h1 : ∀ i j, MeasurableSet {x | ∀ᶠ k in atTop, x ∈ E i j k} := fun i j => meas_ev (hE i j)
  have h2 : ∀ i, MeasurableSet {x | ∀ᶠ j in atTop, x ∈ {x | ∀ᶠ k in atTop, x ∈ E i j k}} :=
    fun i => meas_ev (h1 i)
  have h0 : μ {x | ∀ᶠ i in atTop, x ∈ {x | ∀ᶠ j in atTop, x ∈ {x | ∀ᶠ k in atTop, x ∈ E i j k}}}ᶜ < δ := by
    have := ae_iff.1 h
    refine lt_of_eq_of_lt ?_ hδ
    exact this
  obtain ⟨i, hi⟩ := select1 μ h2 h0
  obtain ⟨j, hj⟩ := select1 μ (h1 i) hi
  obtain ⟨k, hk⟩ := select1 μ (hE i j) hj
  exact ⟨i, j, k, hk⟩
variable {n : ℕ}
lemma annulus_compact (a b : ℝ) : IsCompact {y : Space n | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} := by
  refine (isCompact_closedBall (0 : Space n) b).of_isClosed_subset ?_ fun y hy => by simpa using hy.2
  exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
lemma comb (hn : 2 ≤ n) {G : Space n → ℝ} (hG : ContDiff ℝ ∞ G) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1)
    {δ : ENNReal} (hδ : 0 < δ) :
    ∃ f g, Dif {y : Space n | ρ / 2 < ‖y‖ ∧ ‖y‖ < (ρ / 2)⁻¹} f g ∧
      (∀ x, (‖x‖ ≤ ρ ∨ ρ⁻¹ ≤ ‖x‖) → f x = x) ∧
      volume {x : Space n | (ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹) ∧
        ¬ ((0 < G x → ‖f x‖ < 1) ∧ (G x < 0 → 1 < ‖f x‖))} < δ := by
  set K : Set (Space n) := {y | ρ ≤ ‖y‖ ∧ ‖y‖ ≤ ρ⁻¹} with hK
  set U : Set (Space n) := {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < (ρ / 2)⁻¹} with hU
  have cK : IsCompact K := annulus_compact _ _
  have KU : K ⊆ U := fun y hy => ⟨by linarith [hy.1], hy.2.trans_lt (inv_strictAnti₀ (by linarith) (by linarith))⟩
  have off : ∀ y ∉ K, bmp ρ y = 0 := fun y hy => by
    apply bmp_zero hρ
    by_contra hc; push Not at hc
    exact hy ⟨hc.1.le, hc.2.le⟩
  let p : ℕ → Space n → ℝ := fun N y => (zt hn y ^ N).re
  have sp : ∀ N, ContDiff ℝ ∞ (p N) := fun N =>
    Complex.reCLM.contDiff.comp ((zt_smooth hn).pow N)
  have sq : ∀ N, ContDiff ℝ ∞ (fun y : Space n => (zt hn y ^ N).im) := fun N =>
    Complex.imCLM.contDiff.comp ((zt_smooth hn).pow N)
  have hp : ∀ N, ∀ r : ℝ, ∀ y, p N (r • y) = r ^ N * p N y := fun N r y => by
    simp only [p]; rw [zt_smul, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have sb := bmp_smooth (n := n) ρ
  have bdd : ∀ F : Space n → ℝ, Continuous F → ∃ C, 0 < C ∧ ∀ y, |bmp ρ y * F y| ≤ C := by
    intro F hF
    obtain ⟨C, hC⟩ := cK.exists_bound_of_continuousOn (sb.continuous.mul hF).continuousOn
    refine ⟨|C| + 1, by positivity, fun y => ?_⟩
    by_cases hy : y ∈ K
    · exact (hC y hy).trans ((le_abs_self C).trans (by linarith))
    · rw [off y hy, zero_mul, abs_zero]; positivity
  have ex : ∀ N : ℕ, ∃ t : ℝ, 0 < N → (0 < t ∧ (∃ g, Dif U (Sm hn ρ G N t) g) ∧ (∃ g, Dif U (Rm ρ (p N) t) g) ∧
      (∀ y, N * t * (|bmp ρ y * G y| * ‖zt hn y‖ ^ N) < 1) ∧ ∀ y, t * |bmp ρ y * p N y| < 1) := by
    intro N
    have a1 : ∀ᶠ t in 𝓝 (0:ℝ), ∃ g, Dif U (Sm hn ρ G N t) g := by
      refine small_family cK KU ?_ ?_ ?_
      · unfold Sm
        exact (rot_smooth hn).comp (ContDiff.prodMk (ContDiff.neg (contDiff_fst.mul
          (((sb.comp contDiff_snd).mul (hG.comp contDiff_snd)).mul ((sq N).comp contDiff_snd)))) contDiff_snd)
      · intro y; unfold Sm; rw [zero_mul, neg_zero, rot_zero]
      · intro t y hy; unfold Sm; rw [off y hy]; simp [rot_zero]
    have a2 : ∀ᶠ t in 𝓝 (0:ℝ), ∃ g, Dif U (Rm ρ (p N) t) g := by
      refine small_family cK KU ?_ ?_ ?_
      · unfold Rm
        exact (contDiff_const.sub (contDiff_fst.mul
          ((sb.comp contDiff_snd).mul ((sp N).comp contDiff_snd)))).smul contDiff_snd
      · intro y; unfold Rm; simp
      · intro t y hy; unfold Rm; rw [off y hy]; simp
    obtain ⟨C1, c1, b1⟩ := bdd (fun y => G y * ‖zt hn y‖ ^ N)
      (hG.continuous.mul ((zt_smooth hn).continuous.norm.pow N))
    obtain ⟨C2, c2, b2⟩ := bdd (p N) (sp N).continuous
    have a3 : ∀ᶠ t in 𝓝 (0:ℝ), N * t * C1 < 1 :=
      (by fun_prop : Continuous fun t : ℝ => N * t * C1).continuousAt.eventually_lt continuousAt_const (by simp)
    have a4 : ∀ᶠ t in 𝓝 (0:ℝ), t * C2 < 1 :=
      (by fun_prop : Continuous fun t : ℝ => t * C2).continuousAt.eventually_lt continuousAt_const (by simp)
    have a5 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, t0, h1, h2, h3, h4⟩ := (a5.and ((a1.and (a2.and (a3.and a4))).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨t, fun hN => ⟨t0, h1, h2, fun y => ?_, fun y => ?_⟩⟩
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h3
      have := b1 y
      rwa [← mul_assoc, abs_mul _ (‖zt hn y‖ ^ N), abs_of_nonneg (pow_nonneg (norm_nonneg _) N)] at this
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (b2 y) t0.le) h4
  choose t ht using ex
  let f : ℕ → ℕ → ℕ → Space n → Space n := fun N m k =>
    (Rm ρ (p (N+1)) (t (N+1)))^[k] ∘ (Sm hn ρ G (N+1) (t (N+1)))^[m]
  have hf : ∀ N m k, ∃ g, Dif U (f N m k) g := fun N m k => by
    obtain ⟨-, ⟨g1, d1⟩, ⟨g2, d2⟩, -⟩ := ht (N+1) N.succ_pos
    exact ⟨_, (d2.iterate k).comp (d1.iterate m)⟩
  let E : ℕ → ℕ → ℕ → Set (Space n) := fun N m k =>
    {x | (0 < G x → ‖f N m k x‖ < 1) ∧ (G x < 0 → 1 < ‖f N m k x‖)}
  have mE : ∀ N m k, MeasurableSet (E N m k) := by
    intro N m k
    obtain ⟨g, d⟩ := hf N m k
    have c1 : Measurable fun x => ‖f N m k x‖ := d.sf.continuous.norm.measurable
    have c2 : Measurable G := hG.continuous.measurable
    have e : E N m k = ({x | 0 < G x}ᶜ ∪ {x | ‖f N m k x‖ < 1}) ∩ ({x | G x < 0}ᶜ ∪ {x | 1 < ‖f N m k x‖}) := by
      ext x; simp only [E, mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact ((measurableSet_lt measurable_const c2).compl.union (measurableSet_lt c1 measurable_const)).inter
      ((measurableSet_lt c2 measurable_const).compl.union (measurableSet_lt measurable_const c1))
  let A : Set (Space n) := {x | ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹}
  have mA : MeasurableSet A := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have fin : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (fun x hx => ⟨hx.1.le, hx.2.le⟩ : A ⊆ K)).trans_lt cK.measure_lt_top⟩
  have good : ∀ᵐ x ∂(volume.restrict A), ∀ᶠ N in atTop, ∀ᶠ m in atTop, ∀ᶠ k in atTop, x ∈ E N m k := by
    rw [ae_restrict_iff' mA]
    filter_upwards [null_dirs hn] with x hx hA
    have arc : ∀ V : Set ℝ, IsOpen V → G x ∈ V →
        ∀ᶠ N : ℕ in atTop, ∀ φ : ℝ, |φ| ≤ 2 * Real.pi / ((N+1 : ℕ) : ℝ) → G (rot hn φ x) ∈ V := by
      intro V hV hG'
      have c : Continuous fun φ : ℝ => G (rot hn φ x) :=
        hG.continuous.comp ((rot_smooth hn).continuous.comp (by fun_prop : Continuous fun φ : ℝ => (φ, x)))
      have h2 : ∀ᶠ φ in 𝓝 (0:ℝ), G (rot hn φ x) ∈ V :=
        c.continuousAt.eventually (hV.mem_nhds (by simpa [rot_zero] using hG'))
      obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h2
      have h3 : Tendsto (fun N : ℕ => 2 * Real.pi / ((N+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
      filter_upwards [h3.eventually (gt_mem_nhds r0)] with N hN φ hφ
      exact hr (by rw [Real.dist_eq, sub_zero]; exact hφ.trans_lt hN)
    have rad : ∀ N m, (∀ k, ‖(Sm hn ρ G (N+1) (t (N+1)))^[k] x‖ = ‖x‖) →
        (0 < p (N+1) ((Sm hn ρ G (N+1) (t (N+1)))^[m] x) → ∀ᶠ k in atTop, ‖f N m k x‖ < 1) ∧
        (p (N+1) ((Sm hn ρ G (N+1) (t (N+1)))^[m] x) < 0 → ∀ᶠ k in atTop, 1 < ‖f N m k x‖) := by
      intro N m hm
      obtain ⟨t0, -, -, -, h4⟩ := ht (N+1) N.succ_pos
      exact radial_dyn hρ h1 (sp (N+1)).continuous (hp (N+1)) t0 h4 (by rw [hm]; exact hA.1) (by rw [hm]; exact hA.2)
    rcases lt_trichotomy (G x) 0 with h | h | h
    · filter_upwards [arc (Iio 0) isOpen_Iio h] with N hN
      obtain ⟨t0, -, -, h3, -⟩ := ht (N+1) N.succ_pos
      obtain ⟨q1, -, q2⟩ := angular_dyn hn hρ hG.continuous N.succ_pos t0 h3 hA.1 hA.2 (hx (N+1) N.succ_pos)
      filter_upwards [q2 hN] with m hm
      filter_upwards [(rad N m q1).2 hm] with k hk
      exact ⟨fun h' => absurd h' (not_lt.2 h.le), fun _ => hk⟩
    · exact Eventually.of_forall fun N => Eventually.of_forall fun m => Eventually.of_forall fun k =>
        ⟨fun h' => absurd h' (by rw [h]; exact lt_irrefl _), fun h' => absurd h' (by rw [h]; exact lt_irrefl _)⟩
    · filter_upwards [arc (Ioi 0) isOpen_Ioi h] with N hN
      obtain ⟨t0, -, -, h3, -⟩ := ht (N+1) N.succ_pos
      obtain ⟨q1, q2, -⟩ := angular_dyn hn hρ hG.continuous N.succ_pos t0 h3 hA.1 hA.2 (hx (N+1) N.succ_pos)
      filter_upwards [q2 hN] with m hm
      filter_upwards [(rad N m q1).1 hm] with k hk
      exact ⟨fun _ => hk, fun h' => absurd h' (not_lt.2 h.le)⟩
  obtain ⟨N, m, k, hh⟩ := select3 (volume.restrict A) mE good hδ
  obtain ⟨g, d⟩ := hf N m k
  refine ⟨f N m k, g, d, fun x hx => ?_, ?_⟩
  · have b0 := bmp_zero hρ hx
    have s1 : Sm hn ρ G (N+1) (t (N+1)) x = x := by unfold Sm; rw [b0]; simp [rot_zero]
    have s2 : Rm ρ (p (N+1)) (t (N+1)) x = x := by unfold Rm; rw [b0]; simp
    simp only [f, Function.comp]
    rw [Function.iterate_fixed s1, Function.iterate_fixed s2]
  · rw [Measure.restrict_apply (mE N m k).compl] at hh
    refine lt_of_le_of_lt (measure_mono ?_) hh
    rintro x ⟨hA, hx⟩
    exact ⟨hx, hA⟩
end JS
end PartD3
section PartE1
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
variable {n : ℕ}
abbrev Sp (n : ℕ) := sphere (0 : Space n) 1
noncomputable abbrev sg (n : ℕ) : Measure (Sp n) := (volume : Measure (Space n)).toSphere
lemma polar0 (hn : 0 < n) {F : Space n → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ θ : Sp n, (∫ s in Ioi (0:ℝ), F (s • θ.1) * s ^ (n - 1)) ∂(sg n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have d : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have mp := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  rw [d] at mp
  let F' : Sp n × Ioi (0:ℝ) → ℝ := fun p => F (p.2.1 • p.1.1)
  have hc : ∀ x : ({(0 : Space n)}ᶜ : Set (Space n)), F' (homeomorphUnitSphereProd (Space n) x) = F x.1 := by
    intro x
    have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [F', homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have i1 : Integrable F' ((sg n).prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← mp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have : F' ∘ homeomorphUnitSphereProd (Space n) = F ∘ Subtype.val := funext hc
    rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  calc ∫ x, F x = ∫ x : ({(0 : Space n)}ᶜ : Set (Space n)), F x.1 ∂(volume.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl fun x => F x, restrict_compl_singleton]
    _ = ∫ p, F' p ∂((sg n).prod (Measure.volumeIoiPow (n - 1))) := by
        rw [← mp.integral_comp (Homeomorph.measurableEmbedding _) F']
        exact integral_congr_ae (Eventually.of_forall fun x => (hc x).symm)
    _ = ∫ θ : Sp n, (∫ r, F' (θ, r) ∂(Measure.volumeIoiPow (n - 1))) ∂(sg n) := integral_prod _ i1
    _ = _ := by
        congr 1; funext θ
        simp only [Measure.volumeIoiPow, ENNReal.ofReal, F']
        rw [integral_withDensity_eq_integral_smul (by fun_prop),
          integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (r ^ (n-1)).toNNReal • F (r • θ.1))]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr : 0 < r := hr
        simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul]; ring
def Ann (n : ℕ) (a b : ℝ) : Set (Space n) := {y | a < ‖y‖ ∧ ‖y‖ < b}
lemma Ann_meas (a b : ℝ) : MeasurableSet (Ann n a b) :=
  (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)
lemma Ann_open (a b : ℝ) : IsOpen (Ann n a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
lemma cont_int {F : Space n → ℝ} (hF : Continuous F) {S : Set (Space n)} {b : ℝ} (hS : S ⊆ closedBall 0 b) :
    IntegrableOn F S :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 b)).mono_set hS
lemma Ann_sub (a b : ℝ) : Ann n a b ⊆ closedBall 0 b := fun y hy => by simpa using hy.2.le
noncomputable def rI (a b : ℝ) (F : Space n → ℝ) (x : Space n) : ℝ := ∫ s in Icc a b, F (s • x) * s ^ (n - 1)
lemma rI_smooth (a b : ℝ) {F : Space n → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (rI a b F) :=
  OMA.R_mo_115427_R2.param_smooth (A := fun q : Space n × ℝ => F (q.2 • q.1) * q.2 ^ (n - 1))
    isCompact_Icc (by fun_prop)
lemma rI_cont {F : Space n → ℝ} (hF : Continuous F) (x : Space n) :
    Continuous fun s : ℝ => F (s • x) * s ^ (n - 1) := by fun_prop
lemma rI_intOn {F : Space n → ℝ} (hF : Continuous F) (x : Space n) (a b : ℝ) :
    IntegrableOn (fun s : ℝ => F (s • x) * s ^ (n - 1)) (Icc a b) :=
  (rI_cont hF x).continuousOn.integrableOn_compact isCompact_Icc
lemma rI_split {F : Space n → ℝ} (hF : Continuous F) (x : Space n) {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    rI a c F x = rI a b F x + rI b c F x := by
  unfold rI
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2,
    ← intervalIntegral.integral_of_le (h1.trans h2)]
  exact (intervalIntegral.integral_add_adjacent_intervals ((rI_cont hF x).intervalIntegrable _ _)
    ((rI_cont hF x).intervalIntegrable _ _)).symm
lemma ray_eq (F : Space n → ℝ) (x : Space n) {r : ℝ} (hr : 0 ≤ r) : ray F x r = rI 0 r F x := by
  unfold ray rI; rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr]
lemma polar (hn : 0 < n) {F : Space n → ℝ} (hF : Continuous F) {a b : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ann n a b, F x = ∫ θ : Sp n, rI a b F θ.1 ∂(sg n) := by
  rw [← integral_indicator (Ann_meas a b), polar0 hn
    ((integrable_indicator_iff (Ann_meas a b)).2 (cont_int hF (Ann_sub a b)))]
  congr 1; funext θ
  have hθ : ‖θ.1‖ = 1 := by simp
  unfold rI
  rw [integral_Icc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1; funext s
  by_cases hs : s ∈ Ioo a b
  · have h0 : s ∈ Ioi (0:ℝ) := ha.trans_lt hs.1
    have h1 : s • θ.1 ∈ Ann n a b := by
      have : ‖s • θ.1‖ = s := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (le_of_lt h0)]
      exact ⟨by rw [this]; exact hs.1, by rw [this]; exact hs.2⟩
    rw [indicator_of_mem h0, indicator_of_mem hs, indicator_of_mem h1]
  · rw [indicator_of_notMem hs]
    by_cases h0 : s ∈ Ioi (0:ℝ)
    · have h1 : s • θ.1 ∉ Ann n a b := by
        have : ‖s • θ.1‖ = s := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (le_of_lt h0)]
        intro h; exact hs ⟨by rw [← this]; exact h.1, by rw [← this]; exact h.2⟩
      rw [indicator_of_mem h0, indicator_of_notMem h1, zero_mul]
    · rw [indicator_of_notMem h0]
lemma sph_int {F : Space n → ℝ} (hF : ContinuousOn F {y | y ≠ 0}) : Integrable (fun θ : Sp n => F θ.1) (sg n) := by
  have : Continuous fun θ : Sp n => F θ.1 :=
    hF.comp_continuous continuous_subtype_val fun θ => by
      have hθ : ‖θ.1‖ = 1 := by simp
      exact norm_ne_zero_iff.1 (by rw [hθ]; exact one_ne_zero)
  exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma ball_ann (hn : 0 < n) (F : Space n → ℝ) (b : ℝ) : ∫ x in ball 0 b, F x = ∫ x in Ann n 0 b, F x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine setIntegral_congr_set ?_
  have h0 : ∀ᵐ x : Space n, x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h0] with x hx
  apply propext
  show x ∈ ball 0 b ↔ x ∈ Ann n 0 b
  simp [Ann, hx]
lemma invI (hn : 0 < n) (F : Space n → ℝ) :
    ∫ y in {y : Space n | 1 < ‖y‖}, F y = ∫ z in ball 0 1, F (iv z) * (- J z) := by
  rw [ball_ann hn]
  have hi : iv '' (Ann n 0 1) = {y : Space n | 1 < ‖y‖} := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      show 1 < ‖iv z‖
      rw [norm_iv]; exact (one_lt_inv₀ hz.1).2 hz.2
    · intro hy
      have hy : 1 < ‖y‖ := hy
      refine ⟨iv y, ⟨?_, ?_⟩, iv_iv y⟩
      · rw [norm_iv]; positivity
      · rw [norm_iv]; exact inv_lt_one_of_one_lt₀ hy
  have ne : ∀ z ∈ Ann n 0 1, z ≠ 0 := fun z hz => norm_pos_iff.1 hz.1
  rw [← hi, integral_image_eq_integral_abs_det_fderiv_smul volume (Ann_meas 0 1)
    (fun x hx => ((sm_iv (ne x hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun a _ b _ hab => by rw [← iv_iv a, ← iv_iv b, hab])]
  refine setIntegral_congr_fun (Ann_meas 0 1) fun z hz => ?_
  have h1 : (fderiv ℝ iv z).det = J z := jac_iv (ne z hz)
  simp only [h1, abs_of_neg (J_neg (ne z hz)), smul_eq_mul, mul_comm]
lemma sphere_null : volume {y : Space n | ‖y‖ = 1} = 0 := by
  have : {y : Space n | ‖y‖ = 1} = sphere 0 1 := by ext; simp
  rw [this]; exact Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero
lemma total (hn : 0 < n) {G H : Space n → ℝ} (h : Pair G H) :
    ∫ x, G x = (∫ x in ball 0 1, G x) - ∫ x in ball 0 1, H x := by
  have key : ∫ y in {y : Space n | 1 < ‖y‖}, G y = - ∫ x in ball 0 1, H x := by
    rw [invI hn, ← integral_neg]
    rw [ball_ann hn, ball_ann hn]
    refine setIntegral_congr_fun (Ann_meas 0 1) fun z hz => ?_
    simp only [h.link z (norm_pos_iff.1 hz.1)]; ring
  have m1 : MeasurableSet {y : Space n | 1 < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  have i1 : IntegrableOn G {y : Space n | 1 < ‖y‖} := by
    have hi : iv '' (Ann n 0 1) = {y : Space n | 1 < ‖y‖} := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        show 1 < ‖iv z‖
        rw [norm_iv]; exact (one_lt_inv₀ hz.1).2 hz.2
      · intro hy
        have hy : 1 < ‖y‖ := hy
        refine ⟨iv y, ⟨?_, ?_⟩, iv_iv y⟩
        · rw [norm_iv]; positivity
        · rw [norm_iv]; exact inv_lt_one_of_one_lt₀ hy
    have ne : ∀ z ∈ Ann n 0 1, z ≠ 0 := fun z hz => norm_pos_iff.1 hz.1
    rw [← hi, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (Ann_meas 0 1)
      (fun x hx => ((sm_iv (ne x hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun a _ b _ hab => by rw [← iv_iv a, ← iv_iv b, hab])]
    refine (cont_int h.sH.continuous.neg (Ann_sub 0 1)).congr_fun (fun z hz => ?_) (Ann_meas 0 1)
    have h1 : (fderiv ℝ iv z).det = J z := jac_iv (ne z hz)
    simp only [h1, abs_of_neg (J_neg (ne z hz)), smul_eq_mul, Pi.neg_apply]; rw [h.link z (ne z hz)]; ring
  have e : ({y : Space n | 1 < ‖y‖} ∪ ball 0 1 : Set (Space n)) =ᵐ[volume] univ := by
    have h0 : ∀ᵐ x : Space n, ‖x‖ ≠ 1 := by rw [ae_iff]; simpa using sphere_null
    filter_upwards [h0] with x hx
    apply propext
    show (x ∈ ({y : Space n | 1 < ‖y‖} ∪ ball 0 1 : Set (Space n))) ↔ x ∈ univ
    simp only [mem_union, mem_setOf_eq, mem_ball_zero_iff, mem_univ, iff_true]
    exact (lt_or_gt_of_ne hx).symm
  rw [← setIntegral_univ, ← setIntegral_congr_set e, setIntegral_union ?_ measurableSet_ball i1
    (cont_int h.sG.continuous ball_subset_closedBall), key]
  · ring
  · rw [Set.disjoint_left]; intro x hx hx'
    have : ‖x‖ < 1 := by simpa using hx'
    exact absurd hx (not_lt.2 this.le)
lemma radcut {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ x : ℝ → ℝ, ∃ τ > 0, τ ≤ (b - a) / 8 ∧ ContDiff ℝ ∞ x ∧ (∀ s, 0 ≤ x s ∧ x s ≤ 1) ∧
      (∀ s, x s ≠ 0 → a + τ ≤ s ∧ s ≤ b - τ) ∧ (∀ s ∈ Ioo (a + 2 * τ) (b - 2 * τ), x s = 1) ∧
      ∫ s in Icc a b, (1 - x s) ≤ δ := by
  let τ := min (δ / 4) ((b - a) / 8)
  have t0 : 0 < τ := lt_min (by positivity) (by linarith)
  have t1 : τ ≤ δ / 4 := min_le_left _ _
  have t2 : τ ≤ (b - a) / 8 := min_le_right _ _
  let x : ℝ → ℝ := fun s => Real.smoothTransition ((s - a - τ) / τ) * Real.smoothTransition ((b - τ - s) / τ)
  have sx : ContDiff ℝ ∞ x :=
    (Real.smoothTransition.contDiff.comp ((((contDiff_id.sub contDiff_const).sub contDiff_const)).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have one : ∀ s ∈ Icc (a + 2 * τ) (b - 2 * τ), x s = 1 := fun s hs => by
    simp only [x]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
    · rw [le_div_iff₀ t0]; linarith [hs.2]
    · rw [le_div_iff₀ t0]; linarith [hs.1]
  refine ⟨x, τ, t0, t2, sx, bx, fun s hs => ?_, fun s hs => one s ⟨hs.1.le, hs.2.le⟩, ?_⟩
  · by_contra hc
    apply hs
    simp only [x]
    rw [not_and_or, not_le, not_le] at hc
    rcases hc with h | h
    · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) t0.le
    · rw [mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) t0.le
  · have c : Continuous fun s => 1 - x s := continuous_const.sub sx.continuous
    have ii : ∀ u v : ℝ, IntervalIntegrable (fun s => 1 - x s) volume u v := fun u v => c.intervalIntegrable _ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_add_adjacent_intervals (ii a (a + 2 * τ)) (ii _ b),
      ← intervalIntegral.integral_add_adjacent_intervals (ii (a + 2 * τ) (b - 2 * τ)) (ii _ b)]
    have bd : ∀ s, |1 - x s| ≤ 1 := fun s => by rw [abs_le]; constructor <;> linarith [(bx s).1, (bx s).2]
    have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 2 * τ) (f := fun s => 1 - x s)
      (C := 1) fun s _ => bd s
    have i3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b - 2 * τ) (b := b) (f := fun s => 1 - x s)
      (C := 1) fun s _ => bd s
    have i2 : ∫ s in (a + 2 * τ)..(b - 2 * τ), (1 - x s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0)]
      · simp
      · intro s hs
        rw [uIcc_of_le (by linarith)] at hs
        simp only [one s hs, sub_self]
    rw [i2]
    rw [show a + 2 * τ - a = 2 * τ by ring, abs_of_pos (by linarith)] at i1
    rw [show b - (b - 2 * τ) = 2 * τ by ring, abs_of_pos (by linarith)] at i3
    have := le_abs_self (∫ s in a..(a + 2 * τ), (1 - x s))
    have := le_abs_self (∫ s in (b - 2 * τ)..b, (1 - x s))
    rw [Real.norm_eq_abs] at i1 i3
    linarith
lemma radcut_smooth {a b τ : ℝ} (ha : 0 ≤ a) (t0 : 0 < τ) {x : ℝ → ℝ} (sx : ContDiff ℝ ∞ x)
    (h : ∀ s, x s ≠ 0 → a + τ ≤ s ∧ s ≤ b - τ) : ContDiff ℝ ∞ (fun y : Space n => x ‖y‖) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · have : (fun y : Space n => x ‖y‖) =ᶠ[𝓝 y] fun _ => 0 := by
      subst hy
      filter_upwards [ball_mem_nhds (0 : Space n) t0] with z hz
      by_contra hc
      have := (h _ hc).1
      have hz : ‖z‖ < τ := by simpa using hz
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact sx.contDiffAt.comp y (contDiffAt_norm ℝ hy)
end JS
end PartE1
section PartE2
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
variable {n : ℕ}
structure St (ρ : ℝ) (G H : Space n → ℝ) : Prop where
  pair : Pair G H
  posG : ∀ y, ‖y‖ ≤ ρ → 0 < G y
  posH : ∀ y, ‖y‖ ≤ ρ → 0 < H y
  bal : ∫ x in ball 0 1, G x = ∫ x in ball 0 1, H x
lemma St.symm {ρ : ℝ} {G H : Space n → ℝ} (h : St ρ G H) : St ρ H G :=
  ⟨h.pair.symm, h.posH, h.posG, h.bal.symm⟩
lemma push_bal (hn : 0 < n) {G H H' : Space n → ℝ} {U : Set (Space n)} {f g : Space n → Space n} (d : Dif U f g)
    (h : Pair G H) (h' : Pair (push G g) H') (b : ∫ x in ball 0 1, G x = ∫ x in ball 0 1, H x) :
    ∫ x in ball 0 1, push G g x = ∫ x in ball 0 1, H' x := by
  have h1 := total hn h
  have h2 := total hn h'
  have h3 := integral_push d G MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ] at h3
  have h4 : ∫ x, push G g x = ∫ x, G x := h3
  rw [b, sub_self] at h1
  linarith
lemma small_int {F : Space n → ℝ} (hF : Continuous F) {S T : Set (Space n)} (hS : MeasurableSet S)
    {b C : ℝ} (hT : MeasurableSet T) (hTb : T ⊆ closedBall 0 b)
    (h0 : ∀ x ∈ S, x ∉ T → F x = 0) (hC : ∀ x ∈ T, |F x| ≤ C) :
    ∫ x in S, F x ≤ C * volume.real T := by
  have fin : volume T < ⊤ := (measure_mono hTb).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have C0 : 0 ≤ C * volume.real T := by
    by_cases hne : T.Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact mul_nonneg ((abs_nonneg _).trans (hC x hx)) measureReal_nonneg
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  have e : ∫ x in S, F x = ∫ x in S ∩ T, F x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS inter_subset_left fun x hx =>
      h0 x hx.1 fun ht => hx.2 ⟨hx.1, ht⟩
  rw [e]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := F) (s := S ∩ T) (C := C)
    ((measure_mono inter_subset_right).trans_lt fin) fun x hx => hC x hx.2
  refine (le_abs_self _).trans (this.trans ?_)
  by_cases hne : T.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right fin.ne) ((abs_nonneg _).trans (hC x hx))
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp
lemma comb_app (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) {G H : Space n → ℝ} (s : St ρ G H) {η : ℝ}
    (hη : 0 < η) :
    ∃ G' H', St (ρ / 4) G' H' ∧ (∀ y, ‖y‖ ≤ ρ / 4 → G' y = G y ∧ H' y = H y) ∧
      ∫ x in ball 0 1, max (- G' x) 0 ≤ η ∧ ∫ x in ball 0 1, max (- H' x) 0 ≤ η ∧ (Rz G' → Rz G) := by
  have hn0 : 0 < n := by omega
  have cG := s.pair.sG.continuous
  obtain ⟨C, hC⟩ := (annulus_compact (n := n) ρ ρ⁻¹).exists_bound_of_continuousOn cG.continuousOn
  have C0 : 0 < |C| + 1 := by positivity
  let A : Set (Space n) := {x | ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹}
  obtain ⟨f, g, d, hoff, hbad⟩ := comb hn s.pair.sG hρ h1 (δ := ENNReal.ofReal (η / (|C| + 1)))
    (ENNReal.ofReal_pos.2 (by positivity))
  set T : Set (Space n) := {x | (ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹) ∧ ¬ ((0 < G x → ‖f x‖ < 1) ∧ (G x < 0 → 1 < ‖f x‖))} with hT
  have mT : MeasurableSet T := by
    have c1 : Measurable fun x => ‖f x‖ := d.sf.continuous.norm.measurable
    have c2 : Measurable G := cG.measurable
    have e : T = {x | ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹} ∩
        (({x | 0 < G x}ᶜ ∪ {x | ‖f x‖ < 1}) ∩ ({x | G x < 0}ᶜ ∪ {x | 1 < ‖f x‖}))ᶜ := by
      ext x; simp only [hT, mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact (Ann_meas _ _).inter (((measurableSet_lt measurable_const c2).compl.union
      (measurableSet_lt c1 measurable_const)).inter
      ((measurableSet_lt c2 measurable_const).compl.union (measurableSet_lt measurable_const c1))).compl
  have Tb : T ⊆ closedBall 0 ρ⁻¹ := fun x hx => by simpa using hx.1.2.le
  have CT : ∀ x ∈ T, |G x| ≤ |C| + 1 := fun x hx =>
    (hC x ⟨hx.1.1.le, hx.1.2.le⟩).trans ((le_abs_self C).trans (by linarith))
  have vT : (|C| + 1) * volume.real T ≤ η := by
    have : volume.real T ≤ η / (|C| + 1) := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbad.le
    calc (|C| + 1) * volume.real T ≤ (|C| + 1) * (η / (|C| + 1)) := mul_le_mul_of_nonneg_left this C0.le
      _ = η := by field_simp
  have R0 : 0 < (ρ / 2)⁻¹ := by positivity
  have ri : 1 < ρ⁻¹ := (one_lt_inv₀ hρ).2 h1
  have d' : Dif (ball 0 (ρ / 2)⁻¹) f g := d.mono fun y hy => by simpa using hy.2
  obtain ⟨H', p, eH, rz⟩ := pull R0 d' s.pair
  rw [inv_inv] at eH
  have eG : ∀ y, ‖y‖ ≤ ρ / 2 → push G g y = G y := fun y hy =>
    push_eq_off d fun h => absurd h.1 (not_lt.2 hy)
  have max_push : ∀ (F : ℝ → ℝ), (∀ a c, 0 ≤ c → F (a * c) = F a * c) → ∀ y, F (push G g y) = F (G (g y)) * jac g y :=
    fun F hF y => hF _ _ (d.posg y).le
  have hm1 : ∀ a c : ℝ, 0 ≤ c → max (-(a * c)) 0 = max (-a) 0 * c := fun a c hc => by
    rw [max_mul_of_nonneg _ _ hc]; simp
  have hm2 : ∀ a c : ℝ, 0 ≤ c → max (a * c) 0 = max a 0 * c := fun a c hc => by
    rw [max_mul_of_nonneg _ _ hc]; simp
  refine ⟨push G g, H', ⟨p, ?_, ?_, push_bal hn0 d s.pair p s.bal⟩, ?_, ?_, ?_, rz⟩
  · intro y hy; rw [eG y (by linarith)]; exact s.posG y (by linarith)
  · intro y hy; rw [eH y (by linarith)]; exact s.posH y (by linarith)
  · intro y hy; exact ⟨eG y (by linarith), eH y (by linarith)⟩
  · have e1 : ∫ x in ball 0 1, max (- push G g x) 0 = ∫ x in f ⁻¹' ball 0 1, max (- G x) 0 := by
      rw [← integral_push d (fun x => max (- G x) 0) measurableSet_ball]
      exact integral_congr_ae (Eventually.of_forall fun y => max_push (fun a => max (-a) 0) hm1 y)
    rw [e1]
    refine (small_int (F := fun x => max (- G x) 0) (T := T) (b := ρ⁻¹) (C := |C| + 1) (cG.neg.max continuous_const)
      (d.sf.continuous.measurable measurableSet_ball) mT Tb ?_ ?_).trans vT
    · intro x hx hxT
      have hx : ‖f x‖ < 1 := by simpa using hx
      apply max_eq_right
      by_contra hc
      have hG : G x < 0 := by have := not_le.1 hc; linarith
      by_cases hA : ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹
      · exact hxT ⟨hA, fun h => absurd (h.2 hG) (not_lt.2 hx.le)⟩
      · rw [not_and_or, not_lt, not_lt] at hA
        rcases hA with h | h
        · linarith [s.posG x h]
        · rw [hoff x (Or.inr h)] at hx; linarith
    · intro x hx
      refine (abs_max_le_max_abs_abs).trans ?_
      rw [abs_neg, abs_zero, max_eq_left (abs_nonneg _)]; exact CT x hx
  · have e0 : ∫ x in ball 0 1, max (- H' x) 0 = ∫ y in {y : Space n | 1 < ‖y‖}, max (push G g y) 0 := by
      rw [invI hn0, ball_ann hn0, ball_ann hn0]
      refine setIntegral_congr_fun (Ann_meas 0 1) fun z hz => ?_
      have hz0 := norm_pos_iff.1 hz.1
      simp only [p.link z hz0]
      rw [← hm2 _ _ (by linarith [J_neg hz0])]; congr 1; ring
    have m1 : MeasurableSet {y : Space n | 1 < ‖y‖} := measurableSet_lt measurable_const measurable_norm
    have e1 : ∫ y in {y : Space n | 1 < ‖y‖}, max (push G g y) 0 =
        ∫ x in f ⁻¹' {y : Space n | 1 < ‖y‖}, max (G x) 0 := by
      rw [← integral_push d (fun x => max (G x) 0) m1]
      exact integral_congr_ae (Eventually.of_forall fun y => max_push (fun a => max a 0) hm2 y)
    rw [e0, e1]
    refine (small_int (F := fun x => max (G x) 0) (T := T) (b := ρ⁻¹) (C := |C| + 1) (cG.max continuous_const)
      (d.sf.continuous.measurable m1) mT Tb ?_ ?_).trans vT
    · intro x hx hxT
      have hx : 1 < ‖f x‖ := hx
      apply max_eq_right
      by_contra hc
      have hG : 0 < G x := not_le.1 hc
      by_cases hA : ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹
      · exact hxT ⟨hA, fun h => absurd (h.1 hG) (not_lt.2 hx.le)⟩
      · rw [not_and_or, not_lt, not_lt] at hA
        rcases hA with h | h
        · rw [hoff x (Or.inl h)] at hx; linarith
        · have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)
          have h3 := s.pair.symm.link x hx0
          have h4 := s.posH (iv x) (by rw [norm_iv]; exact inv_le_of_inv_le₀ hρ h)
          have h5 := mul_neg_of_pos_of_neg h4 (J_neg hx0)
          linarith
    · intro x hx
      refine (abs_max_le_max_abs_abs).trans ?_
      rw [abs_zero, max_eq_left (abs_nonneg _)]; exact CT x hx
lemma Ann_conn (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : IsConnected (Ann n a b) := by
  have r : 1 < Module.rank ℝ (Space n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n)
  have c1 : IsConnected (sphere (0 : Space n) 1) := isConnected_sphere r 0 zero_le_one
  have c2 := (isConnected_Ioo hab).prod c1
  have e : Ann n a b = (fun p : ℝ × Space n => p.1 • p.2) '' (Ioo a b ×ˢ sphere 0 1) := by
    ext y; constructor
    · intro hy
      have : ‖y‖ ≠ 0 := (ha.trans_lt hy.1).ne'
      refine ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨hy, ?_⟩, ?_⟩
      · simp [norm_smul, this]
      · simp only [smul_smul]; rw [mul_inv_cancel₀ this, one_smul]
    · rintro ⟨⟨s, θ⟩, ⟨hs, hθ⟩, rfl⟩
      have hs : a < s ∧ s < b := hs
      have hθ : ‖θ‖ = 1 := by simpa using hθ
      have : ‖s • θ‖ = s := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (ha.trans hs.1.le)]
      exact ⟨by simp only [this]; exact hs.1, by simp only [this]; exact hs.2⟩
  rw [e]; exact c2.image _ (by fun_prop)
lemma unif (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) {G : Space n → ℝ} (sG : ContDiff ℝ ∞ G)
    {χ : Space n → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ0 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) {K : Set (Space n)} (cK : IsCompact K)
    (hK : K ⊆ Ann n ρ 1) (χK : ∀ y ∉ K, χ y = 0) (χp : 0 < ∫ x in Ann n ρ 1, χ x) {η : ℝ} (hη : 0 < η)
    (neg : ∫ x in ball 0 1, max (- G x) 0 ≤ η) (rest : ∫ x in Ann n ρ 1, (1 - χ x) * (|G x| + 1) ≤ η) :
    ∃ f g, Dif (Ann n ρ 1) f g ∧ ∃ c, 0 ≤ c ∧ ∫ x in Ann n ρ 1, |push G g x - c * χ x| ≤ 4 * η := by
  set A := Ann n ρ 1 with hA
  have mA : MeasurableSet A := Ann_meas _ _
  have Ab : A ⊆ closedBall 0 1 := Ann_sub _ _
  have fA : volume A ≠ ⊤ := ((measure_mono Ab).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have ne : A.Nonempty := by
    by_contra hc; rw [not_nonempty_iff_eq_empty.1 hc] at χp; simp at χp
  have hρ1 : ρ < 1 := by obtain ⟨x, hx⟩ := ne; exact hx.1.trans hx.2
  obtain ⟨κ, k0, k1, k2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ * volume.real A ≤ η := by
    refine ⟨min 1 (η / (volume.real A + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc _ ≤ η / (volume.real A + 1) * (volume.real A + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) measureReal_nonneg (by positivity)
      _ = η := by field_simp
  let P : Space n → ℝ := fun x => Real.sqrt (G x ^ 2 + κ ^ 2)
  have sP : ContDiff ℝ ∞ P := (((sG.pow 2).add contDiff_const)).sqrt fun x => by positivity
  have P1 : ∀ x, κ ≤ P x := fun x => Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (G x)])
  have P2 : ∀ x, |G x| ≤ P x := fun x => Real.abs_le_sqrt (by nlinarith [sq_nonneg κ])
  have P3 : ∀ x, P x ≤ |G x| + κ := fun x => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := mul_nonneg (abs_nonneg (G x)) k0.le
    nlinarith [sq_abs (G x)]
  have iC : ∀ {F : Space n → ℝ}, Continuous F → IntegrableOn F A := fun hF => cont_int hF Ab
  let c := (∫ x in A, χ x * P x) / ∫ x in A, χ x
  have cp : 0 < c := by
    refine div_pos ?_ χp
    calc 0 < κ * ∫ x in A, χ x := mul_pos k0 χp
      _ = ∫ x in A, κ * χ x := (integral_const_mul _ _).symm
      _ ≤ ∫ x in A, χ x * P x := by
        refine setIntegral_mono_on (iC (continuous_const.mul sχ.continuous)) (iC (sχ.continuous.mul sP.continuous)) mA
          fun x _ => ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (P1 x) (χ0 x).1
  let Q : Space n → ℝ := fun x => (1 - χ x) * P x + c * χ x
  have sQ : ContDiff ℝ ∞ Q := ((contDiff_const.sub sχ).mul sP).add (contDiff_const.mul sχ)
  have Q1 : ∀ x, min κ c ≤ Q x := fun x => by
    have h1 := (χ0 x).1
    have h2 := (χ0 x).2
    have h3 : (1 - χ x) * min κ c ≤ (1 - χ x) * P x :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (P1 x)) (by linarith)
    have h4 : χ x * min κ c ≤ χ x * c := mul_le_mul_of_nonneg_left (min_le_right _ _) h1
    simp only [Q]; nlinarith
  have bal : ∫ x in A, (Q x - P x) = 0 := by
    have : ∀ x, Q x - P x = c * χ x - χ x * P x := fun x => by simp only [Q]; ring
    simp_rw [this]
    rw [integral_sub (iC (F := fun x => c * χ x) (continuous_const.mul sχ.continuous))
      (iC (F := fun x => χ x * P x) (sχ.continuous.mul sP.continuous)), integral_const_mul]
    simp only [c]; rw [div_mul_cancel₀ _ χp.ne', sub_self]
  obtain ⟨f, g, d, e⟩ := moser sP sQ (lt_min k0 cp) (fun x => (min_le_left _ _).trans (P1 x)) Q1
    (Ann_open ρ 1) (Ann_conn hn hρ.le hρ1) cK hK (fun x hx => by simp only [Q, χK x hx]; ring) bal
  refine ⟨f, g, d, c, cp.le, ?_⟩
  have pre : f ⁻¹' A = A := by ext x; exact d.mem_iff x
  have pQ : ∀ y, P (g y) * jac g y = Q y := fun y => by
    rw [e (g y), d.fg, mul_assoc, d.jac_mul, mul_one]
  have b1 : ∫ y in A, |G (g y) - P (g y)| * jac g y ≤ 3 * η := by
    rw [integral_push d (fun x => |G x - P x|) mA, pre]
    have b2 : ∫ x in A, |G x - P x| ≤ ∫ x in A, (κ + 2 * max (- G x) 0) := by
      refine setIntegral_mono_on (iC (sG.continuous.sub sP.continuous).abs)
        (iC (continuous_const.add (continuous_const.mul (sG.continuous.neg.max continuous_const)))) mA fun x _ => ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith [P2 x, le_abs_self (G x)])]
      have := P3 x
      rcases le_total 0 (G x) with h | h
      · rw [abs_of_nonneg h] at this; rw [max_eq_right (by linarith)]; linarith
      · rw [abs_of_nonpos h] at this; rw [max_eq_left (by linarith)]; linarith
    rw [integral_add (iC (F := fun _ => κ) continuous_const) (iC (F := fun x => 2 * max (- G x) 0)
      (continuous_const.mul (sG.continuous.neg.max continuous_const))),
      integral_const_mul] at b2
    have b3 : ∫ x in A, max (- G x) 0 ≤ ∫ x in ball 0 1, max (- G x) 0 := by
      refine setIntegral_mono_set (cont_int (sG.continuous.neg.max continuous_const) ball_subset_closedBall)
        (Eventually.of_forall fun x => le_max_right _ _) (Eventually.of_forall fun x hx => ?_)
      have hx : x ∈ A := hx
      show x ∈ ball 0 1
      simpa using hx.2
    have b4 : ∫ _x in A, κ = κ * volume.real A := by simp [mul_comm]
    rw [b4] at b2; linarith
  have b5 : ∫ x in A, (1 - χ x) * P x ≤ η := by
    refine le_trans (setIntegral_mono_on (iC ((continuous_const.sub sχ.continuous).mul sP.continuous))
      (iC ((continuous_const.sub sχ.continuous).mul (sG.continuous.abs.add continuous_const))) mA fun x _ => ?_) rest
    exact mul_le_mul_of_nonneg_left ((P3 x).trans (add_le_add le_rfl k1)) (sub_nonneg.2 (χ0 x).2)
  have cg := d.sg.continuous
  have cj := continuous_jac d.sg
  have c1 : Continuous fun y => |G (g y) - P (g y)| * jac g y :=
    ((sG.continuous.comp cg).sub (sP.continuous.comp cg)).abs.mul cj
  have c2 : Continuous fun x => (1 - χ x) * P x := (continuous_const.sub sχ.continuous).mul sP.continuous
  have fin : ∫ x in A, |push G g x - c * χ x| ≤ ∫ y in A, (|G (g y) - P (g y)| * jac g y + (1 - χ y) * P y) := by
    refine setIntegral_mono_on (iC ((push_smooth d sG).continuous.sub (continuous_const.mul sχ.continuous)).abs)
      (iC (c1.add c2)) mA fun y _ => ?_
    have h1 : push G g y - c * χ y = (G (g y) - P (g y)) * jac g y + (1 - χ y) * P y := by
      unfold push; have := pQ y; simp only [Q] at this; linarith
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (d.posg y), abs_of_nonneg (mul_nonneg (by linarith [(χ0 y).2]) (k0.le.trans (P1 y)))]
  rw [integral_add (iC c1) (iC c2)] at fin
  linarith
lemma cap (hn : 0 < n) {r ρ : ℝ} (r0 : 0 < r) (hr : r < ρ) {G : Space n → ℝ} (sG : ContDiff ℝ ∞ G)
    (pG : ∀ y, ‖y‖ ≤ ρ → 0 < G y) {χ b : Space n → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ0 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    {K : Set (Space n)} (cK : IsCompact K) (hK : K ⊆ ball 0 r) (χK : ∀ y ∉ K, χ y = 0)
    (sb : ContDiff ℝ ∞ fun y => χ y * b y) (b0 : ∀ y, χ y ≠ 0 → 0 < b y)
    (bal : ∫ x in ball 0 ρ, χ x * G x = ∫ x in ball 0 ρ, χ x * b x) :
    ∃ f g, Dif (ball 0 r) f g ∧ ∀ y, push G g y = (1 - χ y) * G y + χ y * b y := by
  let h : ContDiffBump (0 : Space n) := ⟨r, ρ, r0, hr⟩
  have sh : ContDiff ℝ ∞ h := h.contDiff
  have h1 : ∀ y, ‖y‖ ≤ r → h y = 1 := fun y hy => h.one_of_mem_closedBall (by simpa using hy)
  have h2 : ∀ y, ρ ≤ ‖y‖ → h y = 0 := fun y hy => h.zero_of_le_dist (by simpa using hy)
  let P : Space n → ℝ := fun y => h y * G y + (1 - h y)
  let Q : Space n → ℝ := fun y => P y + (χ y * b y - χ y * G y)
  have sP : ContDiff ℝ ∞ P := (sh.mul sG).add (contDiff_const.sub sh)
  have sQ : ContDiff ℝ ∞ Q := sP.add (sb.sub (sχ.mul sG))
  have Pp : ∀ y, 0 < P y := fun y => by
    rcases le_or_gt ‖y‖ ρ with hy | hy
    · have a1 := pG y hy
      have a2 := h.nonneg (x := y)
      have a3 := h.le_one (x := y)
      simp only [P]
      rcases eq_or_lt_of_le a2 with h0 | h0
      · rw [← h0]; norm_num
      · have := mul_pos h0 a1; linarith
    · simp only [P, h2 y hy.le]; norm_num
  have cχ : ∀ y, χ y ≠ 0 → ‖y‖ < r := fun y hy => by
    by_contra hc
    exact hy (χK y fun hk => hc (by simpa using hK hk))
  have PG : ∀ y, ‖y‖ ≤ r → P y = G y := fun y hy => by simp only [P, h1 y hy]; ring
  have Qp : ∀ y, 0 < Q y := fun y => by
    by_cases hy : χ y = 0
    · simp only [Q, hy]; simpa using Pp y
    · have a1 := cχ y hy
      have a2 := b0 y hy
      have a3 := pG y (a1.le.trans hr.le)
      simp only [Q]; rw [PG y a1.le]
      have a4 : 0 < χ y := lt_of_le_of_ne (χ0 y).1 (Ne.symm hy)
      have a5 := mul_pos a4 a2
      have a6 := mul_nonneg (sub_nonneg.2 (χ0 y).2) a3.le
      nlinarith
  have low : ∀ F : Space n → ℝ, Continuous F → (∀ y, 0 < F y) → (∀ y, ρ ≤ ‖y‖ → F y = 1) →
      ∃ d > 0, ∀ y, d ≤ F y := by
    intro F cF hF h3
    obtain ⟨m, -, hm⟩ := (isCompact_closedBall (0 : Space n) ρ).exists_isMinOn
      ⟨0, by simpa using (r0.trans hr).le⟩ cF.continuousOn
    refine ⟨min (F m) 1, lt_min (hF m) one_pos, fun y => ?_⟩
    rcases le_or_gt ‖y‖ ρ with hy | hy
    · exact (min_le_left _ _).trans (hm (by simpa using hy))
    · rw [h3 y hy.le]; exact min_le_right _ _
  have Pout : ∀ y, ρ ≤ ‖y‖ → P y = 1 := fun y hy => by simp only [P, h2 y hy]; ring
  have χout : ∀ y, r ≤ ‖y‖ → χ y = 0 := fun y hy => by by_contra hc; linarith [cχ y hc]
  obtain ⟨d1, d10, d1P⟩ := low P sP.continuous Pp Pout
  obtain ⟨d2, d20, d2Q⟩ := low Q sQ.continuous Qp fun y hy => by
    simp only [Q, Pout y hy, χout y (hr.le.trans hy)]; ring
  have bal' : ∫ x in ball 0 r, (Q x - P x) = 0 := by
    have e1 : ∀ F : Space n → ℝ, (∀ y, r ≤ ‖y‖ → F y = 0) → ∫ x in ball 0 r, F x = ∫ x in ball 0 ρ, F x := by
      intro F hF
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball (ball_subset_ball hr.le)
        fun x hx => hF x ?_).symm
      simpa using hx.2
    rw [e1 _ fun y hy => by simp only [Q, χout y hy]; ring]
    have : ∀ x, Q x - P x = χ x * b x - χ x * G x := fun x => by simp only [Q]; ring
    simp_rw [this]
    rw [integral_sub (cont_int sb.continuous ball_subset_closedBall)
      (cont_int (F := fun x => χ x * G x) (sχ.mul sG).continuous ball_subset_closedBall), bal, sub_self]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨f, g, d, e⟩ := moser sP sQ (lt_min d10 d20) (fun x => (min_le_left _ _).trans (d1P x))
    (fun x => (min_le_right _ _).trans (d2Q x)) isOpen_ball
    ((convex_ball (0 : Space n) r).isConnected ⟨0, by simpa using r0⟩) cK hK
    (fun x hx => by simp only [Q, χK x hx]; ring) bal'
  refine ⟨f, g, d, fun y => ?_⟩
  by_cases hy : y ∈ ball (0 : Space n) r
  · have hg : g y ∈ ball (0 : Space n) r := (d.symm.mem_iff y).2 hy
    have a1 := e (g y)
    rw [d.fg, PG _ (by simpa using (mem_ball_zero_iff.1 hg).le)] at a1
    unfold push
    rw [a1, mul_assoc, d.jac_mul, mul_one]
    simp only [Q]; rw [PG y (mem_ball_zero_iff.1 hy).le]; ring
  · rw [push_eq_off d hy, χout y (by simpa using hy)]; ring
end JS
end PartE2
section PartE3
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
variable {n : ℕ}
lemma nsm {θ : Space n} (h : ‖θ‖ = 1) {s : ℝ} (hs : 0 ≤ s) : ‖s • θ‖ = s := by
  rw [norm_smul, h, mul_one, Real.norm_of_nonneg hs]
lemma rI_mono {F F' : Space n → ℝ} (hF : Continuous F) (hF' : Continuous F') {θ : Space n} (hθ : ‖θ‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ y, a ≤ ‖y‖ → ‖y‖ ≤ b → F y ≤ F' y) : rI a b F θ ≤ rI a b F' θ := by
  refine setIntegral_mono_on (rI_intOn hF θ a b) (rI_intOn hF' θ a b) measurableSet_Icc fun s hs => ?_
  have s0 := ha.trans hs.1
  exact mul_le_mul_of_nonneg_right (h _ (by rw [nsm hθ s0]; exact hs.1) (by rw [nsm hθ s0]; exact hs.2))
    (pow_nonneg s0 _)
lemma rI_congr {F F' : Space n → ℝ} {θ : Space n} (hθ : ‖θ‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ y, a < ‖y‖ → ‖y‖ < b → F y = F' y) : rI a b F θ = rI a b F' θ := by
  unfold rI
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have s0 := ha.trans hs.1.le
  rw [h _ (by rw [nsm hθ s0]; exact hs.1) (by rw [nsm hθ s0]; exact hs.2)]
lemma rI_add {F F' : Space n → ℝ} (hF : Continuous F) (hF' : Continuous F') (θ : Space n) (a b : ℝ) :
    rI a b (fun y => F y + F' y) θ = rI a b F θ + rI a b F' θ := by
  unfold rI
  rw [← integral_add (rI_intOn hF θ a b) (rI_intOn hF' θ a b)]
  congr 1; funext s; ring
lemma rI_smul (c : ℝ) (F : Space n → ℝ) (θ : Space n) (a b : ℝ) :
    rI a b (fun y => c * F y) θ = c * rI a b F θ := by
  unfold rI; rw [← integral_const_mul]; congr 1; funext s; ring
noncomputable def wt (n : ℕ) (a b : ℝ) (x : ℝ → ℝ) : ℝ := ∫ s in Icc a b, x s * s ^ (n - 1)
lemma rI_rad (x : ℝ → ℝ) {p : Space n → ℝ} {θ : Space n} (hθ : ‖θ‖ = 1) {a b : ℝ} (ha : 0 ≤ a)
    (hp : ∀ s : ℝ, 0 < s → p (s • θ) = p θ) :
    rI a b (fun y => x ‖y‖ * p y) θ = wt n a b x * p θ := by
  unfold rI wt
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have s0 := ha.trans_lt hs.1
  simp only [nsm hθ s0.le, hp s s0]; ring
lemma rI_rad1 (x : ℝ → ℝ) {θ : Space n} (hθ : ‖θ‖ = 1) {a b : ℝ} (ha : 0 ≤ a) :
    rI a b (fun y => x ‖y‖) θ = wt n a b x := by
  have := rI_rad x (p := fun _ : Space n => 1) hθ (a := a) (b := b) ha (fun _ _ => rfl)
  simpa using this
lemma rI_abs {F E : Space n → ℝ} (hF : Continuous F) (hE : Continuous E) {θ : Space n} (hθ : ‖θ‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ y, |F y| ≤ E y) : |rI a b F θ| ≤ rI a b E θ := by
  rw [abs_le]
  constructor
  · have := rI_mono (hE.neg) hF hθ (b := b) ha fun y _ _ => (abs_le.1 (h y)).1
    have e : rI a b (-E) θ = - rI a b E θ := by
      have := rI_smul (-1) E θ a b
      have e2 : (-E) = fun y => -1 * E y := by funext y; simp
      rw [e2, this]; ring
    rwa [e] at this
  · exact rI_mono hF hE hθ ha fun y _ _ => (abs_le.1 (h y)).2
lemma rI_sub_mono {E : Space n → ℝ} (hE : Continuous E) {θ : Space n} (hθ : ‖θ‖ = 1)
    {a a' b b' : ℝ} (ha : 0 ≤ a) (h1 : a ≤ a') (h2 : b' ≤ b) (h : ∀ y, 0 ≤ E y) : rI a' b' E θ ≤ rI a b E θ := by
  refine setIntegral_mono_set (rI_intOn hE θ a b) ?_ (Eventually.of_forall fun s hs => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact mul_nonneg (h _) (pow_nonneg (ha.trans hs.1) _)
  · have hs : a' ≤ s ∧ s ≤ b' := hs
    exact (⟨h1.trans hs.1, hs.2.trans h2⟩ : a ≤ s ∧ s ≤ b)
lemma rI_pos {F : Space n → ℝ} (hF : Continuous F) {θ : Space n} (hθ : ‖θ‖ = 1) {r ρ : ℝ} (hr : 0 < r)
    (h2 : r ≤ ρ) (h : ∀ y, ‖y‖ ≤ ρ → 0 < F y) : 0 < rI 0 r F θ := by
  unfold rI
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((rI_cont hF θ).intervalIntegrable _ _) (fun s hs => ?_) hr
  exact mul_pos (h _ (by rw [nsm hθ hs.1.le]; exact hs.2.le.trans h2)) (pow_pos hs.1 _)
noncomputable def dr (y : Space n) : Space n := ‖y‖⁻¹ • y
lemma dr_unit {θ : Space n} (h : ‖θ‖ = 1) : dr θ = θ := by unfold dr; rw [h]; simp
lemma dr_smul {y : Space n} {s : ℝ} (hs : 0 < s) : dr (s • y) = dr y := by
  unfold dr; rw [norm_smul, Real.norm_of_nonneg hs.le, smul_smul, mul_inv]
  congr 1; field_simp
lemma dr_norm {y : Space n} (hy : y ≠ 0) : ‖dr y‖ = 1 := by
  unfold dr; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
lemma dr_smooth {y : Space n} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (dr (n := n)) y :=
  ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
lemma rad_mul_smooth {x : ℝ → ℝ} {p : Space n → ℝ} {τ : ℝ} (t0 : 0 < τ) (sx : ContDiff ℝ ∞ (fun y : Space n => x ‖y‖))
    (h : ∀ s, x s ≠ 0 → τ ≤ s) (sp : ∀ y ≠ 0, ContDiffAt ℝ ∞ p y) :
    ContDiff ℝ ∞ (fun y : Space n => x ‖y‖ * p y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · have : (fun y : Space n => x ‖y‖ * p y) =ᶠ[𝓝 y] fun _ => 0 := by
      subst hy
      filter_upwards [ball_mem_nhds (0 : Space n) t0] with z hz
      have : x ‖z‖ = 0 := by
        by_contra hc
        have := h _ hc
        have hz : ‖z‖ < τ := by simpa using hz
        linarith
      rw [this, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact sx.contDiffAt.mul (sp y hy)
lemma wt_pos {x : ℝ → ℝ} (cx : Continuous x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h0 : ∀ s, 0 ≤ x s)
    (h1 : ∃ s ∈ Ioo a b, 0 < x s) : 0 < wt n a b x := by
  obtain ⟨s, hs, hx⟩ := h1
  unfold wt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  refine intervalIntegral.integral_pos hab (by fun_prop) (fun s hs => ?_) ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  · exact mul_nonneg (h0 s) (pow_nonneg (ha.trans hs.1.le) _)
  · exact mul_pos hx (pow_pos (ha.trans_lt hs.1) _)
lemma cut_small {F : Space n → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ y, ‖y‖ ≤ 1 → |F y| ≤ C) {x : ℝ → ℝ}
    (sx : Continuous x) (bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : ∫ s in Icc a b, (1 - x s) ≤ δ) {θ : Space n} (hθ : ‖θ‖ = 1) :
    rI a b (fun y => (1 - x ‖y‖) * F y) θ ≤ C * δ := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx C0)
  rw [← integral_const_mul]
  have c1 : Continuous fun y : Space n => (1 - x ‖y‖) * F y := by fun_prop
  refine setIntegral_mono_on (rI_intOn c1 θ a b)
    ((continuous_const.mul (continuous_const.sub sx)).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc fun s hs => ?_
  have s0 := ha.trans hs.1
  have s1 := hs.2.trans hb
  simp only [nsm hθ s0]
  have h1 := (abs_le.1 (hC (s • θ) (by rw [nsm hθ s0]; exact s1))).2
  have h2 : 0 ≤ 1 - x s := by linarith [(bx s).2]
  have h3 : s ^ (n-1) ≤ 1 := pow_le_one₀ s0 s1
  have h4 := pow_nonneg s0 (n-1)
  calc (1 - x s) * F (s • θ) * s ^ (n-1) ≤ (1 - x s) * C * s ^ (n-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h4
    _ ≤ (1 - x s) * C * 1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h2 C0)
    _ = C * (1 - x s) := by ring
lemma cut_small_int (hn : 0 < n) {F : Space n → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ y, ‖y‖ ≤ 1 → |F y| ≤ C)
    {x : ℝ → ℝ} (sx : Continuous x) (bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : ∫ s in Icc a b, (1 - x s) ≤ δ) :
    ∫ y in Ann n a b, (1 - x ‖y‖) * F y ≤ (sg n).real univ * (C * δ) := by
  have c1 : Continuous fun y : Space n => (1 - x ‖y‖) * F y := by fun_prop
  rw [polar hn c1 ha]
  have c2 : Continuous (rI a b fun y : Space n => (1 - x ‖y‖) * F y) := by
    unfold rI
    exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
  calc _ ≤ ∫ _θ : Sp n, C * δ ∂(sg n) := by
        refine integral_mono (sph_int c2.continuousOn) (integrable_const _) fun θ => ?_
        exact cut_small hF hC sx bx ha hb hx (by simp)
    _ = _ := by simp
lemma ball_split (hn : 0 < n) {F : Space n → ℝ} (hF : Continuous F) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫ x in ball 0 1, F x = (∫ x in ball 0 ρ, F x) + ∫ x in Ann n ρ 1, F x := by
  have c2 : ∀ a b, Continuous (rI a b F) := fun a b => by
    unfold rI
    exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
  rw [ball_ann hn, ball_ann hn, polar hn hF le_rfl, polar hn hF le_rfl, polar hn hF h0,
    ← integral_add (sph_int (c2 _ _).continuousOn) (sph_int (c2 _ _).continuousOn)]
  congr 1; funext θ; exact rI_split hF _ h0 h1
end JS
end PartE3
section PartE4
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
variable {n : ℕ}
lemma ray_low {G χ E : Space n → ℝ} (cG : Continuous G) (cχ : Continuous χ) (cE : Continuous E) {c : ℝ}
    (h : ∀ y, |G y - c * χ y| ≤ E y) {θ : Space n} (hθ : ‖θ‖ = 1) {ρ a b : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ ≤ a) (h2 : b ≤ 1) :
    |rI a b G θ - c * rI a b χ θ| ≤ rI ρ 1 E θ := by
  have e : rI a b G θ - c * rI a b χ θ = rI a b (fun y => G y - c * χ y) θ := by
    have h3 := rI_add (F := fun y => G y - c * χ y) (F' := fun y => c * χ y) (by fun_prop) (by fun_prop) θ a b
    rw [rI_smul] at h3
    have h4 : (fun y => (fun y => G y - c * χ y) y + c * χ y) = G := by funext y; simp
    have h5 : rI a b G θ = rI a b (fun y => G y - c * χ y) θ + c * rI a b χ θ := by
      rw [← h3]; congr 1; funext y; simp
    linarith
  rw [e]
  have E0 : ∀ y, 0 ≤ E y := fun y => (abs_nonneg _).trans (h y)
  exact (rI_abs (F := fun y => G y - c * χ y) (by fun_prop) cE hθ (hρ.trans h1) h).trans (rI_sub_mono cE hθ hρ h1 h2 E0)
lemma rays_ok {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) {G H G4 H4 χ EG EH : Space n → ℝ}
    (cG : Continuous G) (cH : Continuous H) (c4 : Continuous G4) (d4 : Continuous H4) (cχ : Continuous χ)
    (cE : Continuous EG) (cF : Continuous EH) {a b s κ : ℝ} (hs : 0 < s)
    (hG : ∀ y, |G y - a * χ y| ≤ EG y) (hH : ∀ y, |H y - b * χ y| ≤ EH y) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (χ0 : ∀ y, 0 ≤ χ y) {θ : Space n} (hθ : ‖θ‖ = 1) (hκ : rI ρ 1 χ θ = κ)
    (p4 : ∀ y, ‖y‖ ≤ ρ → 0 < G4 y) (q4 : ∀ y, ‖y‖ ≤ ρ → 0 < H4 y)
    (o4 : ∀ y, ρ < ‖y‖ → ‖y‖ < 1 → G4 y = G y) (o5 : ∀ y, ρ < ‖y‖ → ‖y‖ < 1 → H4 y = H y)
    (cap : s + κ * max 0 (b - a) + rI ρ 1 EG θ + rI ρ 1 EH θ ≤ rI 0 ρ G4 θ)
    (tot : rI 0 1 G4 θ = rI 0 1 H4 θ) :
    (∀ r, 0 < r → r ≤ 1 → 0 < ray G4 θ r) ∧ (∀ r, 0 < r → r ≤ 1 → 0 < ray H4 θ r) := by
  have E0 : ∀ y, 0 ≤ EG y := fun y => (abs_nonneg _).trans (hG y)
  have F0 : ∀ y, 0 ≤ EH y := fun y => (abs_nonneg _).trans (hH y)
  have ann0 : ∀ {F : Space n → ℝ} {u v : ℝ}, (∀ y, 0 ≤ F y) → 0 ≤ u → 0 ≤ rI u v F θ := fun h hu =>
    setIntegral_nonneg measurableSet_Icc fun s hs => mul_nonneg (h _) (pow_nonneg (hu.trans hs.1) _)
  have e0 := ann0 (v := 1) E0 r0.le
  have f0 := ann0 (v := 1) F0 r0.le
  have κ0 : 0 ≤ κ := by rw [← hκ]; exact ann0 χ0 r0.le
  have m1 := le_max_left 0 (b - a)
  have m2 := le_max_right 0 (b - a)
  have low : s ≤ rI 0 1 G4 θ - b * κ - rI ρ 1 EH θ := by
    rw [rI_split c4 θ r0.le r1.le, rI_congr (F := G4) (F' := G) hθ r0.le o4]
    have h1 := (abs_le.1 (ray_low cG cχ cE hG hθ r0.le le_rfl le_rfl)).1
    rw [hκ] at h1
    have h2 : κ * (b - a) ≤ κ * max 0 (b - a) := mul_le_mul_of_nonneg_left m2 κ0
    nlinarith
  constructor
  · intro r h0 h1
    rw [ray_eq _ _ h0.le]
    rcases le_total r ρ with h | h
    · exact rI_pos c4 hθ h0 h p4
    · rw [rI_split c4 θ r0.le h, rI_congr (F := G4) (F' := G) (a := ρ) (b := r) hθ r0.le
        fun y h2 h3 => o4 y h2 (h3.trans_le h1)]
      have h2 := (abs_le.1 (ray_low (a := ρ) (b := r) cG cχ cE hG hθ r0.le le_rfl h1)).1
      have h3 := mul_nonneg a0 (ann0 (u := ρ) (v := r) χ0 r0.le)
      have h4 := mul_nonneg κ0 m1
      linarith
  · intro r h0 h1
    rw [ray_eq _ _ h0.le]
    rcases le_total r ρ with h | h
    · exact rI_pos d4 hθ h0 h q4
    · have h5 := rI_split d4 θ h0.le h1
      rw [← tot, rI_congr (F := H4) (F' := H) (a := r) (b := 1) hθ h0.le
        fun y h2 h3 => o5 y (h.trans_lt h2) h3] at h5
      have h2 := (abs_le.1 (ray_low (a := r) (b := 1) cH cχ cF hH hθ r0.le h le_rfl)).2
      have h3 : b * rI r 1 χ θ ≤ b * κ := by
        rw [← hκ]; exact mul_le_mul_of_nonneg_left (rI_sub_mono cχ hθ r0.le h le_rfl χ0) b0
      linarith
lemma rI_dr_smooth (a b : ℝ) {F : Space n → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∀ y ≠ 0, ContDiffAt ℝ ∞ (fun y => rI a b F (dr y)) y := fun y hy =>
  (rI_smooth a b hF).contDiffAt.comp y (dr_smooth hy)
lemma rI_cont' (a b : ℝ) {F : Space n → ℝ} (hF : Continuous F) : Continuous (rI a b F) := by
  unfold rI
  exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
lemma cap' (hn : 0 < n) {ρ τ : ℝ} (_r0 : 0 < ρ) (r1 : ρ < 1) (t0 : 0 < τ) (t1 : τ ≤ ρ / 8) {x : ℝ → ℝ}
    (sx : ContDiff ℝ ∞ (fun y : Space n => x ‖y‖)) (bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1)
    (hx : ∀ s, x s ≠ 0 → τ ≤ s ∧ s ≤ ρ - τ) (wp : 0 < wt n 0 ρ x)
    {G H : Space n → ℝ} (st : St ρ G H) {q : Space n → ℝ} (sq : ∀ y ≠ 0, ContDiffAt ℝ ∞ q y)
    (hq : ∀ y, ∀ s : ℝ, 0 < s → q (s • y) = q y) (q0 : ∀ θ, ‖θ‖ = 1 → 0 < q θ)
    (bal : ∫ y in ball 0 ρ, x ‖y‖ * G y = ∫ θ : Sp n, q θ.1 ∂(sg n)) :
    ∃ G' H', St ρ G' H' ∧ (∀ y, G' y = (1 - x ‖y‖) * G y + x ‖y‖ * (q y / wt n 0 ρ x)) ∧
      (∀ y, ‖y‖ < 1 → H' y = H y) ∧ (Rz G' → Rz G) := by
  set w := wt n 0 ρ x
  have sb : ContDiff ℝ ∞ fun y : Space n => x ‖y‖ * (q y / w) :=
    rad_mul_smooth t0 sx (fun s hs => (hx s hs).1) fun y hy => (sq y hy).div_const _
  have qpos : ∀ y, y ≠ 0 → 0 < q y := fun y hy => by
    have h1 := q0 (dr y) (dr_norm hy)
    unfold dr at h1; rwa [hq _ _ (by positivity)] at h1
  have b1 : ∀ y : Space n, x ‖y‖ ≠ 0 → 0 < q y / w := fun y hy =>
    div_pos (qpos y (norm_pos_iff.1 (t0.trans_le (hx _ hy).1))) wp
  have K : IsCompact {y : Space n | τ ≤ ‖y‖ ∧ ‖y‖ ≤ ρ - τ} := annulus_compact _ _
  obtain ⟨f, g, d, e⟩ := cap hn (r := ρ - τ / 2) (ρ := ρ) (by linarith) (by linarith) st.pair.sG st.posG
    sx (fun y => bx _) K (fun y hy => by simpa using (show ‖y‖ < ρ - τ/2 by linarith [hy.2]))
    (fun y hy => by by_contra hc; exact hy (hx _ hc)) sb b1 (by
      rw [bal, ball_ann hn (fun y => x ‖y‖ * (q y / w)), polar hn sb.continuous le_rfl]
      congr 1; funext θ
      have hθ : ‖θ.1‖ = 1 := by simp
      rw [rI_rad x hθ le_rfl fun s hs => by rw [hq _ _ hs]]
      show q θ.1 = w * (q θ.1 / w)
      field_simp)
  have d' : Dif (ball 0 1) f g := d.mono (ball_subset_ball (by linarith))
  obtain ⟨H', p, eH, rz⟩ := pull one_pos d' st.pair
  rw [inv_one] at eH
  refine ⟨push G g, H', ⟨p, fun y hy => ?_, fun y hy => ?_, push_bal hn d st.pair p st.bal⟩, e, eH, rz⟩
  · rw [e]
    have h1 := st.posG y hy
    have h2 := bx ‖y‖
    by_cases h3 : x ‖y‖ = 0
    · rw [h3]; simpa using h1
    · have h4 := mul_pos (lt_of_le_of_ne h2.1 (Ne.symm h3)) (b1 y h3)
      have h5 := mul_nonneg (sub_nonneg.2 h2.2) h1.le
      linarith
  · rw [eH y (by linarith)]; exact st.posH y hy
lemma err_fun {F : Space n → ℝ} (sF : ContDiff ℝ ∞ F) {ρ η : ℝ} (hη : 0 < η)
    (h : ∫ y in Ann n ρ 1, |F y| ≤ 4 * η) :
    ∃ E : Space n → ℝ, ContDiff ℝ ∞ E ∧ (∀ y, |F y| ≤ E y) ∧ ∫ y in Ann n ρ 1, E y ≤ 5 * η := by
  obtain ⟨κ, k0, k2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * volume.real (Ann n ρ 1) ≤ η := by
    refine ⟨η / (volume.real (Ann n ρ 1) + 1), by positivity, ?_⟩
    calc _ ≤ η / (volume.real (Ann n ρ 1) + 1) * (volume.real (Ann n ρ 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η := by field_simp
  let P : Space n → ℝ := fun x => Real.sqrt (F x ^ 2 + κ ^ 2)
  have sP : ContDiff ℝ ∞ P := (((sF.pow 2).add contDiff_const)).sqrt fun x => by positivity
  refine ⟨P, sP, fun x => Real.abs_le_sqrt (by nlinarith [sq_nonneg κ]), ?_⟩
  have c : Continuous F := sF.continuous
  have h1 : ∫ y in Ann n ρ 1, P y ≤ ∫ y in Ann n ρ 1, (|F y| + κ) := by
    refine setIntegral_mono_on (cont_int sP.continuous (Ann_sub _ _))
      (cont_int (by fun_prop) (Ann_sub _ _)) (Ann_meas _ _) fun x _ => ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := mul_nonneg (abs_nonneg (F x)) k0.le
    nlinarith [sq_abs (F x)]
  rw [integral_add (cont_int c.abs (Ann_sub _ _)) (cont_int continuous_const (Ann_sub _ _))] at h1
  have : ∫ _y in Ann n ρ 1, κ = κ * volume.real (Ann n ρ 1) := by simp [mul_comm]
  linarith
lemma sg_pos (hn : 0 < n) : 0 < (sg n).real univ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : 0 < volume.real (ball (0 : Space n) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  positivity
lemma prof_mass (hn : 0 < n) {ρ : ℝ} (r0 : 0 < ρ) {x1 : ℝ → ℝ} (cx1 : Continuous (fun y : Space n => x1 ‖y‖))
    {F : Space n → ℝ} (hF : Continuous F) {c η : ℝ} (h : ∫ y in Ann n ρ 1, |F y - c * x1 ‖y‖| ≤ 4 * η) :
    |(∫ y in Ann n ρ 1, F y) - c * ((sg n).real univ * wt n ρ 1 x1)| ≤ 4 * η := by
  have iκ : ∫ y in Ann n ρ 1, x1 ‖y‖ = (sg n).real univ * wt n ρ 1 x1 := by
    rw [polar hn cx1 r0.le,
      integral_congr_ae (g := fun _ => wt n ρ 1 x1) (Eventually.of_forall fun θ => rI_rad1 x1 (by simp) r0.le),
      integral_const, smul_eq_mul]
  have iC : ∀ {F : Space n → ℝ}, Continuous F → IntegrableOn F (Ann n ρ 1) := fun hF => cont_int hF (Ann_sub _ _)
  rw [← iκ, ← integral_const_mul, ← integral_sub (iC hF) (iC (F := fun y => c * x1 ‖y‖) (continuous_const.mul cx1))]
  exact (abs_integral_le_integral_abs).trans h
lemma split_cut {ρ : ℝ} {x : ℝ → ℝ} (cx : Continuous x) {F : Space n → ℝ} (hF : Continuous F) :
    ∫ y in ball 0 ρ, F y = (∫ y in ball 0 ρ, (1 - x ‖y‖) * F y) + ∫ y in ball 0 ρ, x ‖y‖ * F y := by
  rw [← integral_add (cont_int (F := fun y => (1 - x ‖y‖) * F y) (by fun_prop) ball_subset_closedBall)
    (cont_int (F := fun y => x ‖y‖ * F y) (by fun_prop) ball_subset_closedBall)]
  congr 1; funext y; ring
lemma bound_num {a b κ om mg mh ag ah η : ℝ} (o0 : 0 < om) (κ0 : 0 ≤ κ)
    (h1 : |ag - a * (om * κ)| ≤ 4 * η) (h2 : |ah - b * (om * κ)| ≤ 4 * η) (bal : mg + ag = mh + ah) :
    om * (κ * max 0 (b - a)) ≤ max 0 (mg - mh + 8 * η) := by
  have m1 := abs_le.1 h1
  have m2 := abs_le.1 h2
  rcases le_total (b - a) 0 with h | h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    have : om * (κ * (b - a)) = b * (om * κ) - a * (om * κ) := by ring
    rw [this]; linarith [m1.2, m2.1]
structure Cut (n : ℕ) (ρ τ : ℝ) (x : ℝ → ℝ) : Prop where
  t0 : 0 < τ
  t1 : τ ≤ ρ / 8
  sX : ContDiff ℝ ∞ (fun y : Space n => x ‖y‖)
  cx : Continuous x
  bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1
  hx : ∀ s, x s ≠ 0 → τ ≤ s ∧ s ≤ ρ - τ
  wp : 0 < wt n 0 ρ x
lemma exists_cut {ρ δ : ℝ} (r0 : 0 < ρ) (hδ : 0 < δ) :
    ∃ x τ, Cut n ρ τ x ∧ ∫ s in Icc 0 ρ, (1 - x s) ≤ δ := by
  obtain ⟨x, τ, t0, t1, sx, bx, hx, ox, ix⟩ := radcut (a := 0) (b := ρ) r0 hδ
  have t1' : τ ≤ ρ / 8 := by simpa using t1
  refine ⟨x, τ, ⟨t0, t1', radcut_smooth (n := n) (a := 0) (b := ρ) le_rfl t0 sx hx, sx.continuous, bx,
    fun s hs => by simpa using hx s hs, ?_⟩, ix⟩
  refine wt_pos sx.continuous le_rfl r0 (fun s => (bx s).1) ⟨ρ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [ox _ ⟨by linarith, by linarith⟩]; exact one_pos
lemma both_bound {G H : Space n → ℝ} (cG : Continuous G) (cH : Continuous H) :
    ∃ C : ℝ, 0 < C ∧ (∀ y, ‖y‖ ≤ 1 → |G y| ≤ C) ∧ (∀ y, ‖y‖ ≤ 1 → |H y| ≤ C) := by
  obtain ⟨C1, h1⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn cG.continuousOn
  obtain ⟨C2, h2⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn cH.continuousOn
  refine ⟨|C1| + |C2| + 1, by positivity, fun y hy => ?_, fun y hy => ?_⟩
  · have := h1 y (by simpa using hy); rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C1, abs_nonneg C2]
  · have := h2 y (by simpa using hy); rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C2, abs_nonneg C1]
lemma E_nonneg {E F : Space n → ℝ} {ρ : ℝ} (r0 : 0 ≤ ρ) (h : ∀ y, |F y| ≤ E y) (θ : Space n) : 0 ≤ rI ρ 1 E θ :=
  setIntegral_nonneg measurableSet_Icc fun _ hs =>
    mul_nonneg ((abs_nonneg _).trans (h _)) (pow_nonneg (r0.trans hs.1) _)
lemma cap_ray {ρ τ : ℝ} {x : ℝ → ℝ} (c : Cut n ρ τ x) {q : Space n → ℝ}
    (hq : ∀ y, ∀ s : ℝ, 0 < s → q (s • y) = q y) {θ : Space n} (hθ : ‖θ‖ = 1) :
    rI 0 ρ (fun y => x ‖y‖ * (q y / wt n 0 ρ x)) θ = q θ := by
  have wp := c.wp
  rw [rI_rad x hθ le_rfl fun s hs => by rw [hq _ _ hs]]
  exact mul_div_cancel₀ _ wp.ne'
lemma final1 (hn : 0 < n) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) {G H EG EH : Space n → ℝ} (st : St ρ G H)
    {M η : ℝ} (hη : 0 < η) (M0 : 0 ≤ M) (sEG : ContDiff ℝ ∞ EG) (sEH : ContDiff ℝ ∞ EH)
    (EG1 : ∀ θ, 0 ≤ rI ρ 1 EG θ) (EH1 : ∀ θ, 0 ≤ rI ρ 1 EH θ)
    (EG2 : ∫ y in Ann n ρ 1, EG y ≤ 5 * η) (EH2 : ∫ y in Ann n ρ 1, EH y ≤ 5 * η)
    (hM : (sg n).real univ * M ≤ max 0 ((∫ y in ball 0 ρ, G y) - (∫ y in ball 0 ρ, H y) + 8 * η))
    (mG : 40 * η ≤ ∫ y in ball 0 ρ, G y) (mH : 40 * η ≤ ∫ y in ball 0 ρ, H y) :
    ∃ x τ, Cut n ρ τ x ∧ ∃ s, 0 < s ∧ (∀ θ : Space n, ‖θ‖ = 1 → rI 0 ρ (fun y => (1 - x ‖y‖) * H y) θ < s) ∧
      ∃ G3 H3, St ρ G3 H3 ∧ (∀ y, ρ < ‖y‖ → G3 y = G y) ∧ (∀ y, ‖y‖ < 1 → H3 y = H y) ∧ (Rz G3 → Rz G) ∧
      ∀ θ : Space n, ‖θ‖ = 1 → s + M + rI ρ 1 EG θ + rI ρ 1 EH θ ≤ rI 0 ρ G3 θ := by
  have cG := st.pair.sG.continuous
  have cH := st.pair.sH.continuous
  have o0 := sg_pos hn
  obtain ⟨C, C0, hCG, hCH⟩ := both_bound cG cH
  obtain ⟨x, τ, c, ix⟩ := exists_cut (n := n) (δ := η / ((sg n).real univ * C)) r0 (by positivity)
  have small := cut_small_int hn cG hCG c.cx c.bx le_rfl r1.le ix
  have iE1 := polar hn sEG.continuous (a := ρ) (b := 1) r0.le
  have iE2 := polar hn sEH.continuous (a := ρ) (b := 1) r0.le
  have hom : (sg n).real univ = (∫ _θ : Sp n, (1:ℝ) ∂(sg n)) := by simp
  generalize homd : (sg n).real univ = om at *
  have Cd : om * (C * (η / (om * C))) = η := by field_simp
  have Cd' : C * (η / (om * C)) = η / om := by field_simp
  rw [Cd, ← ball_ann hn] at small
  let s : ℝ := ((∫ y in ball 0 ρ, x ‖y‖ * G y) - om * M - (∫ y in Ann n ρ 1, EG y) - ∫ y in Ann n ρ 1, EH y) / om
  have hs : 20 * η / om ≤ s := by
    refine div_le_div_of_nonneg_right ?_ o0.le
    have h1 := split_cut (ρ := ρ) c.cx cG
    rcases le_total ((∫ y in ball 0 ρ, G y) - (∫ y in ball 0 ρ, H y) + 8 * η) 0 with h | h
    · rw [max_eq_left h] at hM; linarith
    · rw [max_eq_right h] at hM; linarith
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  let q : Space n → ℝ := fun y => s + M + rI ρ 1 EG (dr y) + rI ρ 1 EH (dr y)
  have q0 : ∀ y, 0 < q y := fun y => by have := EG1 (dr y); have := EH1 (dr y); simp only [q]; linarith
  have sq : ∀ y ≠ 0, ContDiffAt ℝ ∞ q y := fun y hy =>
    ((contDiffAt_const.add (rI_dr_smooth ρ 1 sEG y hy)).add (rI_dr_smooth ρ 1 sEH y hy))
  have hq : ∀ y, ∀ s : ℝ, 0 < s → q (s • y) = q y := fun y s hs => by simp only [q]; rw [dr_smul hs]
  have iq : ∫ y in ball 0 ρ, x ‖y‖ * G y = ∫ θ : Sp n, q θ.1 ∂(sg n) := by
    have e : ∀ θ : Sp n, q θ.1 = (s + M + rI ρ 1 EG θ.1) + rI ρ 1 EH θ.1 := fun θ => by
      simp only [q]; rw [dr_unit (by simp)]
    have i1 := sph_int (rI_cont' ρ 1 sEG.continuous).continuousOn
    have i2 := sph_int (rI_cont' ρ 1 sEH.continuous).continuousOn
    have i12 : Integrable (fun θ : Sp n => s + M + rI ρ 1 EG θ.1) (sg n) := (integrable_const _).add i1
    rw [integral_congr_ae (Eventually.of_forall e), integral_add i12 i2,
      integral_add (integrable_const _) i1, ← iE1, ← iE2, integral_const, homd, smul_eq_mul]
    have : om * s = (∫ y in ball 0 ρ, x ‖y‖ * G y) - om * M - (∫ y in Ann n ρ 1, EG y) - ∫ y in Ann n ρ 1, EH y :=
      mul_div_cancel₀ _ o0.ne'
    linarith
  obtain ⟨G3, H3, st3, e3, eH3, rz3⟩ := cap' hn r0 r1 c.t0 c.t1 c.sX c.bx c.hx c.wp st sq hq (fun θ _ => q0 θ) iq
  refine ⟨x, τ, c, s, s0, fun θ hθ => ?_, G3, H3, st3, fun y h1 => ?_, eH3, rz3, fun θ hθ => ?_⟩
  · have h1 := cut_small cH hCH c.cx c.bx le_rfl r1.le ix hθ
    rw [Cd'] at h1
    refine (h1.trans_lt ?_).trans_le hs
    exact div_lt_div_of_pos_right (by linarith) o0
  · have : x ‖y‖ = 0 := by by_contra hc; linarith [(c.hx _ hc).2, c.t0]
    rw [e3, this]; ring
  · have qθ : q θ = s + M + rI ρ 1 EG θ + rI ρ 1 EH θ := by simp only [q]; rw [dr_unit hθ]
    have sb : ContDiff ℝ ∞ fun y : Space n => x ‖y‖ * (q y / wt n 0 ρ x) :=
      rad_mul_smooth c.t0 c.sX (fun s hs => (c.hx s hs).1) fun y hy => (sq y hy).div_const _
    rw [← qθ, ← cap_ray c hq hθ]
    refine rI_mono sb.continuous st3.pair.sG.continuous hθ le_rfl fun y _ h2 => ?_
    rw [e3]
    have := mul_nonneg (sub_nonneg.2 (c.bx ‖y‖).2) (st.posG y h2).le
    linarith
lemma final2 (hn : 0 < n) {ρ τ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) {G H : Space n → ℝ} (st : St ρ G H)
    {x : ℝ → ℝ} (c : Cut n ρ τ x)
    (pos : ∀ θ : Space n, ‖θ‖ = 1 → 0 < rI 0 1 G θ - rI ρ 1 H θ - rI 0 ρ (fun y => (1 - x ‖y‖) * H y) θ) :
    ∃ G4 H4, St ρ G4 H4 ∧ (∀ y, ρ < ‖y‖ → H4 y = H y) ∧ (∀ y, ‖y‖ < 1 → G4 y = G y) ∧ (Rz H4 → Rz H) ∧
      ∀ θ : Space n, ‖θ‖ = 1 → rI 0 1 G4 θ = rI 0 1 H4 θ := by
  have cG := st.pair.sG.continuous
  have cH := st.pair.sH.continuous
  let T : Space n → ℝ := fun y => rI 0 1 G (dr y) - rI ρ 1 H (dr y) - rI 0 ρ (fun y => (1 - x ‖y‖) * H y) (dr y)
  have sH' : ContDiff ℝ ∞ (fun y : Space n => (1 - x ‖y‖) * H y) := (contDiff_const.sub c.sX).mul st.pair.sH
  have sT : ∀ y ≠ 0, ContDiffAt ℝ ∞ T y := fun y hy =>
    ((rI_dr_smooth 0 1 st.pair.sG y hy).sub (rI_dr_smooth ρ 1 st.pair.sH y hy)).sub (rI_dr_smooth 0 ρ sH' y hy)
  have Tθ : ∀ θ : Space n, ‖θ‖ = 1 → T θ = rI 0 1 G θ - rI ρ 1 H θ - rI 0 ρ (fun y => (1 - x ‖y‖) * H y) θ :=
    fun θ hθ => by simp only [T]; rw [dr_unit hθ]
  have hT : ∀ y, ∀ s : ℝ, 0 < s → T (s • y) = T y := fun y s hs => by simp only [T]; rw [dr_smul hs]
  have iT : ∫ y in ball 0 ρ, x ‖y‖ * H y = ∫ θ : Sp n, T θ.1 ∂(sg n) := by
    have i1 := sph_int (rI_cont' 0 1 cG).continuousOn
    have i2 := sph_int (rI_cont' ρ 1 cH).continuousOn
    have i3 := sph_int (rI_cont' 0 ρ sH'.continuous).continuousOn
    have i12 : Integrable (fun θ : Sp n => rI 0 1 G θ.1 - rI ρ 1 H θ.1) (sg n) := i1.sub i2
    rw [integral_congr_ae (Eventually.of_forall fun θ : Sp n => Tθ θ.1 (by simp)), integral_sub i12 i3,
      integral_sub i1 i2, ← polar hn cG le_rfl, ← polar hn cH r0.le,
      ← polar hn sH'.continuous le_rfl, ← ball_ann hn, ← ball_ann hn, st.bal]
    have h2 := split_cut (ρ := ρ) c.cx cH
    have h3 := ball_split hn cH r0.le r1.le
    linarith
  obtain ⟨H4, G4, st4, e4, eG4, rz4⟩ := cap' hn r0 r1 c.t0 c.t1 c.sX c.bx c.hx c.wp st.symm sT hT
    (fun θ hθ => by rw [Tθ θ hθ]; exact pos θ hθ) iT
  have o5 : ∀ y, ρ < ‖y‖ → H4 y = H y := fun y h => by
    have : x ‖y‖ = 0 := by by_contra hc; linarith [(c.hx _ hc).2, c.t0]
    rw [e4, this]; ring
  refine ⟨G4, H4, st4.symm, o5, eG4, rz4, fun θ hθ => ?_⟩
  have sb : ContDiff ℝ ∞ fun y : Space n => x ‖y‖ * (T y / wt n 0 ρ x) :=
    rad_mul_smooth c.t0 c.sX (fun s hs => (c.hx s hs).1) fun y hy => (sT y hy).div_const _
  have h2 : rI 0 ρ H4 θ = rI 0 ρ (fun y => (1 - x ‖y‖) * H y) θ + T θ := by
    rw [← cap_ray c hT hθ, ← rI_add sH'.continuous sb.continuous]
    exact congrArg (fun F => rI 0 ρ F θ) (funext e4)
  rw [rI_congr (F := G4) (F' := G) hθ le_rfl fun y _ h => eG4 y h,
    rI_split st4.pair.sG.continuous θ r0.le r1.le, h2, rI_congr (F := H4) (F' := H) hθ r0.le fun y h _ => o5 y h, Tθ θ hθ]
  ring
lemma final (hn : 0 < n) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) {G H : Space n → ℝ} (st : St ρ G H)
    {x1 : ℝ → ℝ} (s1 : ContDiff ℝ ∞ (fun y : Space n => x1 ‖y‖)) (b1 : ∀ s, 0 ≤ x1 s)
    {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) {η : ℝ} (hη : 0 < η)
    (eG : ∫ y in Ann n ρ 1, |G y - a * x1 ‖y‖| ≤ 4 * η) (eH : ∫ y in Ann n ρ 1, |H y - b * x1 ‖y‖| ≤ 4 * η)
    (mG : 40 * η ≤ ∫ y in ball 0 ρ, G y) (mH : 40 * η ≤ ∫ y in ball 0 ρ, H y) : Rz G := by
  have cG := st.pair.sG.continuous
  have cH := st.pair.sH.continuous
  obtain ⟨EG, sEG, EG1, EG2⟩ := err_fun (st.pair.sG.sub (contDiff_const.mul s1)) hη eG
  obtain ⟨EH, sEH, EH1, EH2⟩ := err_fun (st.pair.sH.sub (contDiff_const.mul s1)) hη eH
  have cx1 : Continuous fun y : Space n => x1 ‖y‖ := s1.continuous
  have rκ : ∀ θ : Space n, ‖θ‖ = 1 → rI ρ 1 (fun y => x1 ‖y‖) θ = wt n ρ 1 x1 := fun θ hθ => rI_rad1 x1 hθ r0.le
  have κ0 : 0 ≤ wt n ρ 1 x1 :=
    setIntegral_nonneg measurableSet_Icc fun s hs => mul_nonneg (b1 s) (pow_nonneg (r0.le.trans hs.1) _)
  have hM := bound_num (sg_pos hn) κ0 (prof_mass hn r0 cx1 cG eG) (prof_mass hn r0 cx1 cH eH)
    (by rw [← ball_split hn cG r0.le r1.le, ← ball_split hn cH r0.le r1.le]; exact st.bal)
  have M0 : 0 ≤ wt n ρ 1 x1 * max 0 (b - a) := mul_nonneg κ0 (le_max_left _ _)
  obtain ⟨x, τ, c, s, s0, small, G3, H3, st3, o3, eH3, rz3, cap3⟩ := final1 hn r0 r1 st hη M0 sEG sEH
    (E_nonneg r0.le EG1) (E_nonneg r0.le EH1) EG2 EH2 hM mG mH
  refine rz3 ?_
  have c3 := st3.pair.sG.continuous
  obtain ⟨G4, H4, st4, o5, eG4, rz4, tot⟩ := final2 hn r0 r1 st3 c fun θ hθ => by
    have h2 := (abs_le.1 (ray_low (a := ρ) (b := 1) cG cx1 sEG.continuous EG1 hθ r0.le le_rfl le_rfl)).1
    have h3 := (abs_le.1 (ray_low (a := ρ) (b := 1) cH cx1 sEH.continuous EH1 hθ r0.le le_rfl le_rfl)).2
    rw [rκ θ hθ] at h2 h3
    have h4 := cap3 θ hθ
    have h5 : wt n ρ 1 x1 * (b - a) ≤ wt n ρ 1 x1 * max 0 (b - a) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) κ0
    have h6 := small θ hθ
    rw [rI_split c3 θ r0.le r1.le, rI_congr (F := G3) (F' := G) hθ r0.le fun y h _ => o3 y h,
      rI_congr (F := H3) (F' := H) hθ r0.le fun y _ h => eH3 y h,
      rI_congr (F := fun y => (1 - x ‖y‖) * H3 y) (F' := fun y => (1 - x ‖y‖) * H y) hθ le_rfl
        fun y _ h => by simp only [eH3 y (h.trans r1)]]
    have h7 : wt n ρ 1 x1 * (b - a) = b * wt n ρ 1 x1 - a * wt n ρ 1 x1 := by ring
    linarith
  refine Rz.swap hn st3.pair (rz4 (Rz.swap hn st4.pair.symm ?_))
  have ok := fun (θ : Space n) (hθ : ‖θ‖ = 1) => rays_ok r0 r1 cG cH st4.pair.sG.continuous st4.pair.sH.continuous cx1
    sEG.continuous sEH.continuous s0 EG1 EH1 a0 b0 (fun y => b1 _) hθ (rκ θ hθ) st4.posG st4.posH
    (fun y h h' => by rw [eG4 y h', o3 y h]) (fun y h h' => by rw [o5 y h, eH3 y h'])
    (by rw [rI_congr (F := G4) (F' := G3) hθ le_rfl fun y _ h => eG4 y (h.trans r1)]; exact cap3 θ hθ) (tot θ hθ)
  refine formula hn st4.pair (st4.posG 0 (by simpa using r0.le)) (st4.posH 0 (by simpa using r0.le))
    (fun θ hθ => (ok θ hθ).1) (fun θ hθ => (ok θ hθ).2) fun θ hθ => ?_
  rw [ray_eq _ _ zero_le_one, ray_eq _ _ zero_le_one, tot θ hθ]
end JS
end PartE4
section PartE5
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
variable {n : ℕ}
lemma stepU (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) {G H : Space n → ℝ} (st : St ρ G H)
    {χ : Space n → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ0 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) {K : Set (Space n)} (cK : IsCompact K)
    (hK : K ⊆ Ann n ρ 1) (χK : ∀ y ∉ K, χ y = 0) (χp : 0 < ∫ x in Ann n ρ 1, χ x) {η : ℝ} (hη : 0 < η)
    (neg : ∫ x in ball 0 1, max (- G x) 0 ≤ η) (rest : ∫ x in Ann n ρ 1, (1 - χ x) * (|G x| + 1) ≤ η) :
    ∃ G' H', St ρ G' H' ∧ (∀ y, ‖y‖ ≤ ρ → G' y = G y) ∧ (∀ y, ‖y‖ < 1 → H' y = H y) ∧ (Rz G' → Rz G) ∧
      ∃ c, 0 ≤ c ∧ ∫ x in Ann n ρ 1, |G' x - c * χ x| ≤ 4 * η := by
  obtain ⟨f, g, d, c, c0, e⟩ := unif hn hρ st.pair.sG sχ χ0 cK hK χK χp hη neg rest
  have d' : Dif (ball 0 1) f g := d.mono fun y hy => by simpa using hy.2
  obtain ⟨H', p, eH, rz⟩ := pull one_pos d' st.pair
  rw [inv_one] at eH
  have eG : ∀ y, ‖y‖ ≤ ρ → push G g y = G y := fun y hy => push_eq_off d fun h => absurd h.1 (not_lt.2 hy)
  exact ⟨push G g, H', ⟨p, fun y hy => by rw [eG y hy]; exact st.posG y hy,
    fun y hy => by rw [eH y (by linarith)]; exact st.posH y hy, push_bal (by omega) d st.pair p st.bal⟩,
    eG, eH, rz, c, c0, e⟩
lemma balance (hn : 2 ≤ n) {ρ0 : ℝ} (hρ : 0 < ρ0) (h1 : ρ0 < 1) {G H : Space n → ℝ} (st : St ρ0 G H) : Rz G := by
  have hn0 : 0 < n := by omega
  set ρ := ρ0 / 4 with hρ'
  have r0 : 0 < ρ := by positivity
  have r1 : ρ < 1 := by linarith
  have mp : ∀ {F : Space n → ℝ}, Continuous F → (∀ y, ‖y‖ ≤ ρ0 → 0 < F y) → 0 < ∫ y in ball 0 ρ, F y := by
    intro F hF h
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support F ∩ ball 0 ρ = ball 0 ρ := by
        apply inter_eq_right.2
        intro y hy
        have hy : ‖y‖ < ρ := by simpa using hy
        exact (h y (by linarith)).ne'
      rw [this]; exact measure_ball_pos _ _ r0
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hy : ‖y‖ < ρ := by simpa using hy
      exact (h y (by linarith)).le
    · exact cont_int hF ball_subset_closedBall
  have m1 := mp st.pair.sG.continuous st.posG
  have m2 := mp st.pair.sH.continuous st.posH
  set mG := ∫ y in ball 0 ρ, G y
  set mH := ∫ y in ball 0 ρ, H y
  obtain ⟨η, η0, e1, e2⟩ : ∃ η : ℝ, 0 < η ∧ 40 * η ≤ mG ∧ 40 * η ≤ mH :=
    ⟨min mG mH / 40, by have := lt_min m1 m2; positivity, by linarith [min_le_left mG mH], by linarith [min_le_right mG mH]⟩
  obtain ⟨G1, H1, st1, q1, n1, n2, rz1⟩ := comb_app hn hρ h1 st η0
  refine rz1 ?_
  obtain ⟨C, C0, hC1, hC2⟩ := both_bound st1.pair.sG.continuous st1.pair.sH.continuous
  have o0 := sg_pos hn0
  obtain ⟨x, τ, t0, t1, sx, bx, hx, ox, ix⟩ := radcut (a := ρ) (b := 1)
    (δ := η / ((sg n).real univ * (C + 1))) r1 (by positivity)
  have sX := radcut_smooth (n := n) r0.le t0 sx hx
  have cX : Continuous fun y : Space n => x ‖y‖ := sX.continuous
  have rest : ∀ {F : Space n → ℝ}, Continuous F → (∀ y, ‖y‖ ≤ 1 → |F y| ≤ C) →
      ∫ y in Ann n ρ 1, (1 - x ‖y‖) * (|F y| + 1) ≤ η := by
    intro F hF hb
    refine (cut_small_int hn0 (F := fun y => |F y| + 1) (C := C + 1) (by fun_prop) (fun y hy => ?_) sx.continuous bx r0.le le_rfl ix).trans
      (le_of_eq ?_)
    · rw [abs_of_nonneg (by positivity)]; linarith [hb y hy]
    · field_simp
  have χp : 0 < ∫ y in Ann n ρ 1, x ‖y‖ := by
    have wp : 0 < wt n ρ 1 x := wt_pos sx.continuous r0.le r1 (fun s => (bx s).1)
      ⟨(ρ + 1) / 2, ⟨by linarith, by linarith⟩, by rw [ox _ ⟨by linarith, by linarith⟩]; exact one_pos⟩
    rw [polar hn0 cX r0.le,
      integral_congr_ae (g := fun _ => wt n ρ 1 x) (Eventually.of_forall fun θ => rI_rad1 x (by simp) r0.le),
      integral_const, smul_eq_mul]
    exact mul_pos o0 wp
  have cK : IsCompact {y : Space n | ρ + τ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 - τ} := annulus_compact _ _
  have hK : {y : Space n | ρ + τ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 - τ} ⊆ Ann n ρ 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have χK : ∀ y : Space n, y ∉ {y : Space n | ρ + τ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 - τ} → x ‖y‖ = 0 := fun y hy => by
    by_contra hc; exact hy (hx _ hc)
  obtain ⟨G2, H2, st2, a1, a2, rz2, c, c0, b1⟩ := stepU hn r0 r1 st1 sX (fun y => bx _) cK hK χK χp η0 n1
    (rest st1.pair.sG.continuous hC1)
  refine rz2 (Rz.swap hn0 st2.pair ?_)
  have n2' : ∫ y in ball 0 1, max (- H2 y) 0 ≤ η := by
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_ball fun y hy => ?_) n2
    simp only [a2 y (by simpa using hy)]
  have rest2 : ∫ y in Ann n ρ 1, (1 - x ‖y‖) * (|H2 y| + 1) ≤ η := by
    refine le_of_eq_of_le (setIntegral_congr_fun (Ann_meas _ _) fun y hy => ?_) (rest st1.pair.sH.continuous hC2)
    simp only [a2 y hy.2]
  obtain ⟨H3, G3, st3, a3, a4, rz3, c', c0', b2⟩ := stepU hn r0 r1 st2.symm sX (fun y => bx _) cK hK χK χp η0 n2' rest2
  refine rz3 ?_
  refine final hn0 r0 r1 st3 sX (fun s => (bx s).1) c0' c0 η0 b2 ?_ ?_ ?_
  · refine le_of_eq_of_le (setIntegral_congr_fun (Ann_meas _ _) fun y hy => ?_) b1
    simp only [a4 y hy.2]
  · refine e2.trans (le_of_eq (setIntegral_congr_fun measurableSet_ball fun y hy => ?_))
    have hy : ‖y‖ < ρ := by simpa using hy
    simp only [a3 y hy.le, a2 y (hy.trans r1), (q1 y hy.le).2]
  · refine e1.trans (le_of_eq (setIntegral_congr_fun measurableSet_ball fun y hy => ?_))
    have hy : ‖y‖ < ρ := by simpa using hy
    simp only [a4 y (hy.trans r1), a1 y hy.le, (q1 y hy.le).1]
end JS
end PartE5
section PartF1
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
variable {n : ℕ}
lemma mob (c : Space n) : ∃ r > 0, ∃ φ : Space n → Space n, ∃ ψ : Space n → ℝ,
    (∀ y ∈ ball (0 : Space n) r, ContDiffAt ℝ ∞ φ y ∧ ContDiffAt ℝ ∞ ψ y) ∧ φ 0 = 0 ∧ ψ 0 = 1 ∧
    ∀ y ≠ 0, ‖y‖ < r → iv y + c ≠ 0 ∧ φ y = iv (iv y + c) ∧ ψ y = J (iv y + c) * J y := by
  let D : Space n → ℝ := fun y => 1 + 2 * inner ℝ c y + ‖c‖ ^ 2 * ‖y‖ ^ 2
  have sD : ContDiff ℝ ∞ D :=
    (contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))).add (contDiff_const.mul sm_nsq)
  have D0 : D 0 = 1 := by simp [D]
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1
    (sD.continuous.continuousAt.eventually (lt_mem_nhds (by rw [D0]; exact one_pos : (0:ℝ) < D 0)))
  have hr' : ∀ y : Space n, ‖y‖ < r → 0 < D y := fun y hy => hr (by simpa using hy)
  refine ⟨r, r0, fun y => (D y)⁻¹ • (y + ‖y‖ ^ 2 • c), fun y => ((D y)⁻¹) ^ n, fun y hy => ?_, by simp, by simp [D0], ?_⟩
  · have h := (hr' y (by simpa using hy)).ne'
    have h1 := sD.contDiffAt.inv h
    exact ⟨h1.smul (contDiffAt_id.add (sm_nsq.contDiffAt.smul contDiffAt_const)), h1.pow n⟩
  · intro y hy hyr
    have Dp := hr' y hyr
    have ny : ‖y‖ ^ 2 ≠ 0 := nsq hy
    have key : ‖iv y + c‖ ^ 2 = D y * (‖y‖ ^ 2)⁻¹ := by
      rw [@norm_add_sq_real, norm_iv]
      unfold iv
      rw [inner_smul_left, real_inner_comm]
      simp only [D, conj_trivial]
      field_simp
    have ne : iv y + c ≠ 0 := by
      intro h; rw [h] at key; simp at key
      rcases key with h | h
      · exact Dp.ne' h
      · exact hy h
    refine ⟨ne, ?_, ?_⟩
    · have : iv (iv y + c) = (‖iv y + c‖ ^ 2)⁻¹ • (iv y + c) := rfl
      rw [this, key]
      unfold iv
      simp only [smul_add, smul_smul, mul_inv, inv_inv]
      congr 1
      rw [mul_assoc, mul_inv_cancel₀ ny, mul_one]
    · unfold J
      rw [key, neg_mul_neg, ← mul_pow, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ ny, mul_one]
lemma Rz.translate {G : Space n → ℝ} (h : Rz G) (c : Space n) : Rz (fun y => G (y + c)) := by
  obtain ⟨W, V, sW, sV, l, e⟩ := h
  obtain ⟨r, r0, φ, ψ, sm, φ0, -, hm⟩ := mob c
  obtain ⟨V', s', a', -⟩ := glue (F := fun y => W (iv y + c)) (V := fun y => V (φ y)) r0
    (fun y hy => sW.contDiffAt.comp y ((sm_iv hy).add contDiffAt_const))
    (fun y hy => sV.contDiffAt.comp y (sm y hy).1)
    (fun y hy hyr => by
      obtain ⟨h1, h2, -⟩ := hm y hy hyr
      simp only [h2]; rw [l _ (iv_ne h1), iv_iv])
  refine ⟨fun y => W (y + c), V', sW.comp (contDiff_id.add contDiff_const), s', a', fun x => ?_⟩
  simp only; rw [← e]; unfold jac
  rw [fderiv_comp_add_right]
lemma Pair.translate {G H : Space n → ℝ} (h : Pair G H) (c : Space n) :
    ∃ H', Pair (fun y => G (y + c)) H' ∧ H' 0 = H 0 := by
  obtain ⟨r, r0, φ, ψ, sm, φ0, ψ0, hm⟩ := mob c
  obtain ⟨H', s', a', b'⟩ := glue (F := fun y => G (iv y + c) * J y) (V := fun y => H (φ y) * ψ y) r0
    (fun y hy => (h.sG.contDiffAt.comp y ((sm_iv hy).add contDiffAt_const)).mul (sm_J hy))
    (fun y hy => (h.sH.contDiffAt.comp y (sm y hy).1).mul (sm y hy).2)
    (fun y hy hyr => by
      obtain ⟨h1, h2, h3⟩ := hm y hy hyr
      simp only [h2, h3]; rw [h.symm.link _ h1]; ring)
  refine ⟨H', ⟨h.sG.comp (contDiff_id.add contDiff_const), s', a'⟩, ?_⟩
  rw [b' 0 (by simpa using r0), φ0, ψ0, mul_one]
lemma pair_of_compact {f : Space n → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) : ∃ G, Pair f G := by
  obtain ⟨R, hR⟩ := cf.isCompact.isBounded.subset_closedBall 0
  have R0 : 0 < |R| + 1 := by positivity
  have out : ∀ y, |R| + 1 ≤ ‖y‖ → f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR h
    have : ‖y‖ ≤ R := by simpa using this
    linarith [le_abs_self R]
  obtain ⟨G, s, a, -⟩ := glue (F := fun y => f (iv y) * J y) (V := fun _ => (0:ℝ)) (inv_pos.2 R0)
    (fun y hy => (sf.contDiffAt.comp y (sm_iv hy)).mul (sm_J hy)) (fun y _ => contDiffAt_const)
    (fun y hy hyr => by
      have := iv_out R0 hy hyr
      rw [mem_ball_zero_iff, not_lt] at this
      simp only [out _ this, zero_mul])
  exact ⟨G, sf, s, a⟩
theorem sphere_main (hn : 2 ≤ n) {f : Space n → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hi : ∫ x, f x = 0) : Rz f := by
  have hn0 : 0 < n := by omega
  have int : Integrable f := sf.continuous.integrable_of_hasCompactSupport cf
  by_cases h0 : ∀ x, f x = 0
  · refine ⟨fun _ => 0, fun _ => 0, contDiff_const, contDiff_const, fun _ _ => rfl, fun x => ?_⟩
    rw [h0]; unfold jac
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    simp [LinearMap.det_zero, hn0.ne']
  have sgn : ∀ {f : Space n → ℝ}, ContDiff ℝ ∞ f → Integrable f → ∫ x, f x = 0 → ¬ (∀ x, f x = 0) → ∃ q, 0 < f q := by
    intro f sf int hi h0
    by_contra hc; push Not at hc
    have h1 : ∫ x, - f x = 0 := by rw [integral_neg, hi, neg_zero]
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => by simpa using hc x) int.neg).1 h1
    have h3 := (Continuous.ae_eq_iff_eq volume sf.continuous.neg (continuous_const (y := (0:ℝ)))).1 h2
    exact h0 fun x => by have h4 : - f x = 0 := congrFun h3 x; linarith
  obtain ⟨q, hq⟩ := sgn sf int hi h0
  obtain ⟨p, hp⟩ := sgn sf.neg int.neg (by simp [integral_neg, hi]) (fun h => h0 fun x => by simpa using h x)
  have hp : f p < 0 := by simpa using hp
  have hpq : p - q ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hp; linarith
  let g : Space n → ℝ := fun x => f (x + q)
  have sg : ContDiff ℝ ∞ g := sf.comp (contDiff_id.add contDiff_const)
  have cg : HasCompactSupport g := cf.comp_homeomorph (Homeomorph.addRight q)
  obtain ⟨G0, P0⟩ := pair_of_compact sg cg
  obtain ⟨H1, P1, e1⟩ := P0.symm.translate (iv (p - q))
  have hc := iv_ne hpq
  have a1 : 0 < G0 (0 + iv (p - q)) := by
    rw [zero_add, P0.link _ hc, iv_iv]
    have : g (p - q) = f p := by simp [g]
    rw [this]; exact mul_pos_of_neg_of_neg hp (J_neg hc)
  have a2 : 0 < H1 0 := by rw [e1]; simpa [g] using hq
  have i0 : ∫ x, g x = 0 := by rw [← hi]; exact integral_add_right_eq_self f q
  have b0 := total hn0 P0
  have b1 := total hn0 P0.symm
  have b2 := total hn0 P1
  have b3 : ∫ x, G0 (x + iv (p - q)) = ∫ x, G0 x := integral_add_right_eq_self G0 _
  have ev1 := P1.sG.continuous.continuousAt.eventually (lt_mem_nhds a1)
  have ev2 := P1.sH.continuous.continuousAt.eventually (lt_mem_nhds a2)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  have hm : ∀ y : Space n, ‖y‖ ≤ min (r / 2) (1 / 2) → dist y 0 < r := fun y hy => by
    rw [dist_zero_right]; linarith [min_le_left (r/2) (1/2:ℝ)]
  have st : St (min (r / 2) (1 / 2)) (fun y => G0 (y + iv (p - q))) H1 :=
    ⟨P1, fun y hy => (hr (hm y hy)).1, fun y hy => (hr (hm y hy)).2, by linarith⟩
  have z1 := balance hn (by positivity) ((min_le_right _ _).trans_lt (by norm_num)) st
  have z2 := z1.translate (- iv (p - q))
  simp only [neg_add_cancel_right] at z2
  have z3 := (Rz.swap hn0 P0 z2).translate (-q)
  simpa [g] using z3
end JS
end PartF1
section PartF2
namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427
lemma det_comb {n : ℕ} (hn : 0 < n) {v : ℕ → ℝ} (hv : Function.Injective v) :
    ∃ l : ℕ → ℝ, ∑ i ∈ Finset.range (n+1), l i = 0 ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det = ∑ i ∈ Finset.range (n+1), l i * (1 + v i • A).det := by
  let s := Finset.range (n+1)
  have cs : s.card - 1 = n := by simp [s]
  have inj : Set.InjOn v s := hv.injOn
  refine ⟨fun i => (∏ j ∈ s.erase i, (v i - v j))⁻¹, ?_, fun A => ?_⟩
  · have h := Lagrange.coeff_eq_sum inj (P := (1 : Polynomial ℝ)) (by
      rw [Polynomial.degree_one]; simp [s]; exact_mod_cast Nat.succ_pos n)
    rw [cs, Polynomial.coeff_one, if_neg hn.ne'] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by simp
  · let P : Polynomial ℝ := Matrix.det ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C + (1 : Matrix (Fin n) (Fin n) ℝ).map Polynomial.C)
    have h1 : P.natDegree ≤ n := by
      have := Polynomial.natDegree_det_X_add_C_le A 1
      rwa [Fintype.card_fin] at this
    have h2 : P.coeff n = A.det := by
      have := Polynomial.coeff_det_X_add_C_card A 1
      rwa [Fintype.card_fin] at this
    have h3 : ∀ t : ℝ, P.eval t = (1 + t • A).det := fun t => by
      simp only [P]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    have h := Lagrange.coeff_eq_sum inj (P := P) (by
      refine (Polynomial.degree_le_of_natDegree_le h1).trans_lt ?_
      rw [Finset.card_range]; exact_mod_cast Nat.lt_succ_self n)
    rw [cs, h2] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [h3]; ring
variable {n : ℕ}
lemma jac_supp {u : Space n → Space n} (hn : 0 < n) {x : Space n} (hx : x ∉ tsupport u) : jac u x = 0 := by
  have h : u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [jac_congr h]; unfold jac
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [LinearMap.det_zero, hn.ne']
lemma jac_int (hn : 0 < n) {u : Space n → Space n} (su : ContDiff ℝ ∞ u) (hu : tsupport u ⊆ ball 0 1) :
    ∫ x, jac u x = 0 := by
  have cK : IsCompact (tsupport u) :=
    (isCompact_closedBall (0 : Space n) 1).of_isClosed_subset (isClosed_tsupport u) (hu.trans ball_subset_closedBall)
  have ev := small_family (P := fun t y => y + t • u y) cK hu (by fun_prop) (by simp)
    (fun t y hy => by rw [image_eq_zero_of_notMem_tsupport hy]; simp)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ev
  let v : ℕ → ℝ := fun i => r / (i + 2)
  have vp : ∀ i : ℕ, (0:ℝ) < i + 2 := fun i => by positivity
  have hv : Function.Injective v := fun i j h => by
    simp only [v] at h
    rw [div_eq_div_iff (vp i).ne' (vp j).ne'] at h
    have := mul_left_cancel₀ r0.ne' h
    have h2 : (i:ℝ) = j := by linarith
    exact_mod_cast h2
  have vs : ∀ i, dist (v i) 0 < r := fun i => by
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos r0 (vp i)), div_lt_iff₀ (vp i)]
    nlinarith [vp i, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  obtain ⟨l, l0, hl⟩ := det_comb hn hv
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have du := su.differentiable (by simp)
  have pt : ∀ x, jac u x = ∑ i ∈ Finset.range (n+1), l i * jac (fun y => y + v i • u y) x := by
    intro x
    unfold jac
    rw [← LinearMap.det_toMatrix b, hl]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : fderiv ℝ (fun y => y + v i • u y) x = ContinuousLinearMap.id ℝ (Space n) + v i • fderiv ℝ u x :=
      ((hasFDerivAt_id x).add ((du x).hasFDerivAt.const_smul (v i))).fderiv
    rw [h1, ← LinearMap.det_toMatrix b]
    congr 2
    have h2 : (ContinuousLinearMap.id ℝ (Space n) + v i • fderiv ℝ u x).toLinearMap
        = LinearMap.id + v i • (fderiv ℝ u x).toLinearMap := rfl
    rw [h2, map_add, map_smul, LinearMap.toMatrix_id]
  have iv' : ∀ i, ∫ x in ball 0 1, jac (fun y => y + v i • u y) x = volume.real (ball (0 : Space n) 1) := by
    intro i
    obtain ⟨g, d⟩ := hr (vs i)
    have h := integral_push d.symm (fun _ => (1:ℝ)) (S := ball 0 1) measurableSet_ball
    have pre : g ⁻¹' ball 0 1 = ball 0 1 := by ext x; exact d.symm.mem_iff x
    rw [pre] at h
    simpa using h
  have ci : ∀ i, IntegrableOn (fun x => l i * jac (fun y => y + v i • u y) x) (ball 0 1) := fun i =>
    cont_int (F := fun x => l i * jac (fun y => y + v i • u y) x)
      (continuous_const.mul (continuous_jac (by fun_prop))) ball_subset_closedBall
  have e : ∫ x, jac u x = ∫ x in ball 0 1, jac u x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => jac_supp hn fun h => hx (hu h)).symm
  rw [e]
  simp_rw [pt]
  rw [integral_finsetSum _ fun i _ => ci i]
  simp_rw [integral_const_mul, iv']
  rw [← Finset.sum_mul, l0, zero_mul]
theorem step : OMA.R_mo_115427_R2.H1 := by
  intro n hn u v su hu sv hv
  have hn0 : 0 < n := by omega
  have cs : ∀ w : Space n → Space n, tsupport w ⊆ ball 0 1 → HasCompactSupport (jac w) := fun w hw =>
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space n) 1).of_isClosed_subset (isClosed_tsupport w)
        (hw.trans ball_subset_closedBall)) fun x hx => by
      by_contra hc; exact hx (jac_supp hn0 hc)
  have i1 : Integrable (jac u) := (continuous_jac su).integrable_of_hasCompactSupport (cs u hu)
  have i2 : Integrable (jac v) := (continuous_jac sv).integrable_of_hasCompactSupport (cs v hv)
  obtain ⟨W, V, sW, sV, h1, h2⟩ := sphere_main hn (f := fun x => jac u x + jac v x)
    ((smooth_jac su).add (smooth_jac sv)) ((cs u hu).add (cs v hv))
    (by rw [integral_add i1 i2, jac_int hn0 su hu, jac_int hn0 sv hv, add_zero])
  exact ⟨W, V, sW, sV, fun y hy => by rw [iv_eq]; exact h1 y hy, h2⟩
end JS
end PartF2
theorem sub_H1 : OMA.R_mo_115427_R2.H1 := JS.step
end
section
namespace OMA.P_mo_115427_R2_H2
open Set Filter Metric Topology
open OMA.S_mo_115427
abbrev Lat (n : ℕ) := Fin n → ℤ
noncomputable def latToSpace {n : ℕ} (v : Lat n) : Space n :=
  WithLp.toLp 2 (fun i : Fin n => (v i : ℝ))
@[simp] lemma latToSpace_apply {n : ℕ} (v : Lat n) (i : Fin n) :
    latToSpace v i = (v i : ℝ) := rfl
lemma latToSpace_injective {n : ℕ} : Function.Injective (latToSpace (n := n)) := by
  intro u v h
  funext i
  have hi : (u i : ℝ) = (v i : ℝ) := congrArg (fun x : Space n => x i) h
  exact_mod_cast hi
lemma isPathConnected_of_isOpen_isConnected {n : ℕ} {U : Set (Space n)}
    (hU : IsOpen U) (hc : IsConnected U) : IsPathConnected U := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  refine ⟨x₀, hx₀, ?_⟩
  let S : Set (Space n) := {y ∈ U | JoinedIn U x₀ y}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hyJ⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    refine Filter.mem_of_superset (Metric.ball_mem_nhds y hr) ?_
    intro z hz
    have hzU : z ∈ U := hball hz
    have hseg : JoinedIn U y z := by
      have hconv : Convex ℝ (Metric.ball y r) := convex_ball y r
      have hj : JoinedIn (Metric.ball y r) y z :=
        hconv.isPathConnected ⟨y, Metric.mem_ball_self hr⟩ |>.joinedIn y
          (Metric.mem_ball_self hr) z hz
      exact hj.mono hball
    exact ⟨hzU, hyJ.trans hseg⟩
  have hSc_open : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hyNS⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    refine Filter.mem_of_superset (Metric.ball_mem_nhds y hr) ?_
    intro z hz
    refine ⟨hball hz, fun ⟨_, hzJ⟩ => hyNS ⟨hyU, ?_⟩⟩
    have hconv : Convex ℝ (Metric.ball y r) := convex_ball y r
    have hj : JoinedIn (Metric.ball y r) z y :=
      (hconv.isPathConnected ⟨y, Metric.mem_ball_self hr⟩).joinedIn z hz y
        (Metric.mem_ball_self hr)
    exact hzJ.trans (hj.mono hball)
  intro y hyU
  by_contra hyNS
  have hcov : U ⊆ S ∪ (U \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hne1 : (U ∩ S).Nonempty := ⟨x₀, hx₀, hx₀, JoinedIn.refl hx₀⟩
  have hne2 : (U ∩ (U \ S)).Nonempty := ⟨y, hyU, hyU, fun h => hyNS h.2⟩
  obtain ⟨z, _, hzS, hzNS⟩ := hc.isPreconnected S (U \ S) hS_open hSc_open hcov hne1 hne2
  exact hzNS.2 hzS
lemma exists_compact_connected_carrier {n : ℕ} {U K : Set (Space n)}
    (hU : IsOpen U) (hc : IsConnected U) (hK : IsCompact K) (hKU : K ⊆ U) (hKne : K.Nonempty) :
    ∃ C₀ : Set (Space n), IsCompact C₀ ∧ IsConnected C₀ ∧ C₀ ⊆ U ∧ K ⊆ interior C₀ := by
  classical
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hball
  have hcov : K ⊆ ⋃ x : K, ball x.1 (r x.1 x.2 / 2) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by have := hr_pos x hx; positivity)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball x.1 (r x.1 x.2 / 2))
    (fun _ => isOpen_ball) hcov
  obtain ⟨x₀, hx₀⟩ := hKne
  have hsne : s.Nonempty := by
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs hx₀)
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hsne
  have hpath := isPathConnected_of_isOpen_isConnected hU hc
  have hjoin : ∀ i : K, ∃ γ : Path i₀.1 i.1, range γ ⊆ U := by
    intro i
    obtain ⟨γ, hγ⟩ := hpath.joinedIn i₀.1 (hKU i₀.2) i.1 (hKU i.2)
    exact ⟨γ, by rintro _ ⟨t, rfl⟩; exact hγ t⟩
  choose γ hγ using hjoin
  let C₀ : Set (Space n) :=
    (⋃ i ∈ s, closedBall i.1 (r i.1 i.2)) ∪ (⋃ i ∈ s, range (γ i))
  refine ⟨C₀, ?_, ?_, ?_, ?_⟩
  · refine IsCompact.union ?_ ?_
    · exact s.isCompact_biUnion fun i _ => isCompact_closedBall i.1 (r i.1 i.2)
    · exact s.isCompact_biUnion fun i _ => isCompact_range (γ i).continuous
  · refine ⟨⟨i₀.1, Or.inl (mem_biUnion hi₀ (mem_closedBall_self (hr_pos i₀.1 i₀.2).le))⟩, ?_⟩
    have hbase : i₀.1 ∈ C₀ :=
      Or.inl (mem_biUnion hi₀ (mem_closedBall_self (hr_pos i₀.1 i₀.2).le))
    have hpiece : ∀ i ∈ s,
        IsPreconnected (closedBall i.1 (r i.1 i.2) ∪ range (γ i)) ∧
        i₀.1 ∈ closedBall i.1 (r i.1 i.2) ∪ range (γ i) := by
      intro i _
      have hc1 : IsPreconnected (closedBall i.1 (r i.1 i.2)) :=
        (convex_closedBall i.1 (r i.1 i.2)).isPreconnected
      have hc2 : IsPreconnected (range (γ i)) :=
        isPreconnected_range (γ i).continuous
      have hmeet : (closedBall i.1 (r i.1 i.2) ∩ range (γ i)).Nonempty :=
        ⟨i.1, mem_closedBall_self (hr_pos i.1 i.2).le, ⟨1, (γ i).target⟩⟩
      exact ⟨hc1.union' hmeet hc2, Or.inr ⟨0, (γ i).source⟩⟩
    have hC₀eq : C₀ = ⋃₀ ((fun i : K => closedBall i.1 (r i.1 i.2) ∪ range (γ i)) '' (s : Set K)) := by
      ext y
      simp only [C₀, mem_union, mem_iUnion, mem_sUnion, mem_image, Finset.mem_coe, exists_prop]
      constructor
      · rintro (⟨i, hi, hy⟩ | ⟨i, hi, hy⟩)
        · exact ⟨_, ⟨i, hi, rfl⟩, Or.inl hy⟩
        · exact ⟨_, ⟨i, hi, rfl⟩, Or.inr hy⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hy | hy⟩
        · exact Or.inl ⟨i, hi, hy⟩
        · exact Or.inr ⟨i, hi, hy⟩
    rw [hC₀eq]
    refine isPreconnected_sUnion i₀.1 _ ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩; exact (hpiece i hi).2
    · rintro _ ⟨i, hi, rfl⟩; exact (hpiece i hi).1
  · refine union_subset ?_ ?_
    · exact iUnion₂_subset fun i _ => hr_sub i.1 i.2
    · exact iUnion₂_subset fun i _ => hγ i
  · have hopen : IsOpen (⋃ i ∈ s, ball i.1 (r i.1 i.2 / 2)) :=
      isOpen_biUnion fun _ _ => isOpen_ball
    have hsub : (⋃ i ∈ s, ball i.1 (r i.1 i.2 / 2)) ⊆ C₀ :=
      iUnion₂_subset fun i hi => by
        intro y hy
        have h1 : dist y i.1 ≤ r i.1 i.2 := by
          have := Metric.mem_ball.mp hy
          have := hr_pos i.1 i.2
          linarith
        exact Or.inl (mem_biUnion hi (Metric.mem_closedBall.mpr h1))
    exact hs.trans (interior_maximal hsub hopen)
noncomputable def phi {n : ℕ} [NeZero n] (v : Lat n) (x : Space n) : ℝ :=
  max 0 (min 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (v i : ℝ))) -
         max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (v i : ℝ))))
lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (t.inf' ht (fun i => f i x)) := by
        funext x; exact Finset.inf'_insert ht (fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)
lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
        funext x; exact Finset.sup'_insert ht (fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)
lemma continuous_phi {n : ℕ} [NeZero n] (v : Lat n) : Continuous (phi v) := by
  unfold phi
  have hcoord : ∀ i : Fin n, Continuous (fun x : Space n => x i - (v i : ℝ)) := fun i =>
    (EuclideanSpace.proj i).continuous.sub continuous_const
  have hinf : Continuous (fun x : Space n =>
      Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (v i : ℝ))) :=
    continuous_finset_inf' Finset.univ Finset.univ_nonempty _ (fun i _ => hcoord i)
  have hsup : Continuous (fun x : Space n =>
      Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (v i : ℝ))) :=
    continuous_finset_sup' Finset.univ Finset.univ_nonempty _ (fun i _ => hcoord i)
  exact continuous_const.max
    ((continuous_const.min (continuous_const.add hinf)).sub (continuous_const.max hsup))
lemma phi_nonneg {n : ℕ} [NeZero n] (v : Lat n) (x : Space n) : 0 ≤ phi v x :=
  le_max_left 0 _
def kuhnVert {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Lat n :=
  fun i => c i + if (π.symm i).val < k.val then 1 else 0
def kuhnSet {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) : Finset (Lat n) :=
  Finset.univ.image (kuhnVert c π)
lemma kuhnVert_injective {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    Function.Injective (kuhnVert c π) := by
  have haux : ∀ k₁ k₂ : Fin (n + 1), k₁.val < k₂.val → kuhnVert c π k₁ ≠ kuhnVert c π k₂ := by
    intro k₁ k₂ hlt h
    have hk1 : k₁.val < n := by omega
    have hi := congrFun h (π ⟨k₁.val, hk1⟩)
    simp only [kuhnVert, Equiv.symm_apply_apply] at hi
    rw [if_neg (lt_irrefl _), if_pos hlt] at hi
    omega
  intro k₁ k₂ h
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · exact absurd h (haux k₁ k₂ hlt)
  · exact Fin.ext heq
  · exact absurd h.symm (haux k₂ k₁ hgt)
lemma card_kuhnSet {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    (kuhnSet c π).card = n + 1 := by
  rw [kuhnSet, Finset.card_image_of_injective _ (kuhnVert_injective c π), Finset.card_fin]
def kuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) : Set (Space n) :=
  {x | (∀ i : Fin n, (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1) ∧
       (∀ a b : Fin n, a ≤ b → x (π b) - (c (π b) : ℝ) ≤ x (π a) - (c (π a) : ℝ))}
lemma isClosed_kuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    IsClosed (kuhnSimp c π) := by
  have h1 : IsClosed {x : Space n | ∀ i : Fin n, (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (EuclideanSpace.proj i).continuous
    · exact isClosed_le (EuclideanSpace.proj i).continuous continuous_const
  have h2 : IsClosed {x : Space n | ∀ a b : Fin n, a ≤ b →
      x (π b) - (c (π b) : ℝ) ≤ x (π a) - (c (π a) : ℝ)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    exact isClosed_le ((EuclideanSpace.proj (π b)).continuous.sub continuous_const)
      ((EuclideanSpace.proj (π a)).continuous.sub continuous_const)
  exact h1.inter h2
lemma convex_kuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    Convex ℝ (kuhnSimp c π) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun j₁ j₂ hle => ?_⟩
  · obtain ⟨hxi1, hxi2⟩ := hx.1 i
    obtain ⟨hyi1, hyi2⟩ := hy.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hxi1 ha
      have h2 := mul_le_mul_of_nonneg_left hyi1 hb
      have h3 : a * (c i : ℝ) + b * (c i : ℝ) = (c i : ℝ) := by rw [← add_mul, hab, one_mul]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hxi2 ha
      have h2 := mul_le_mul_of_nonneg_left hyi2 hb
      have h3 : a * ((c i : ℝ) + 1) + b * ((c i : ℝ) + 1) = (c i : ℝ) + 1 := by
        rw [← add_mul, hab, one_mul]
      linarith
  · have hxj := hx.2 j₁ j₂ hle; have hyj := hy.2 j₁ j₂ hle
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hxj ha
    have h2 := mul_le_mul_of_nonneg_left hyj hb
    have h3 : a * (c (π j₁) : ℝ) + b * (c (π j₁) : ℝ) = (c (π j₁) : ℝ) := by
      rw [← add_mul, hab, one_mul]
    have h4 : a * (c (π j₂) : ℝ) + b * (c (π j₂) : ℝ) = (c (π j₂) : ℝ) := by
      rw [← add_mul, hab, one_mul]
    linarith
lemma latToSpace_kuhnVert_mem {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    latToSpace (kuhnVert c π k) ∈ kuhnSimp c π := by
  refine ⟨fun i => ?_, fun a b hle => ?_⟩
  · simp only [latToSpace_apply, kuhnVert]
    split_ifs <;> push_cast <;> constructor <;> linarith
  · simp only [latToSpace_apply, kuhnVert, Equiv.symm_apply_apply]
    have hab : a.val ≤ b.val := hle
    split_ifs with h1 h2 h2 <;> push_cast <;> linarith
lemma latToSpace_mem_kuhnSimp_of_mem {n : ℕ} {c : Lat n} {π : Equiv.Perm (Fin n)} {v : Lat n}
    (hv : v ∈ kuhnSet c π) : latToSpace v ∈ kuhnSimp c π := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  exact latToSpace_kuhnVert_mem c π k
lemma phi_kuhnVert_eq {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)} {x : Space n}
    (hx : x ∈ kuhnSimp c π) (k : Fin (n + 1)) :
    phi (kuhnVert c π k) x =
      (if hk : 0 < k.val then x (π ⟨k.val - 1, by omega⟩) - (c (π ⟨k.val - 1, by omega⟩) : ℝ) else 1) -
      (if hk : k.val < n then x (π ⟨k.val, hk⟩) - (c (π ⟨k.val, hk⟩) : ℝ) else 0) := by
  let f : Fin n → ℝ := fun j => x (π j) - (c (π j) : ℝ)
  have hf_bounds : ∀ j : Fin n, 0 ≤ f j ∧ f j ≤ 1 := fun j => by
    have := hx.1 (π j); dsimp [f]; constructor <;> linarith
  have hf_anti : ∀ a b : Fin n, a ≤ b → f b ≤ f a := fun a b h => hx.2 a b h
  have hdiff : ∀ i : Fin n,
      x i - ((kuhnVert c π k i : ℤ) : ℝ) =
        f (π.symm i) - (if (π.symm i).val < k.val then (1 : ℝ) else 0) := by
    intro i
    simp only [f, Equiv.apply_symm_apply, kuhnVert]
    split_ifs <;> push_cast <;> ring
  have hinf_eq :
      min 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (kuhnVert c π k i : ℝ))) =
      (if hk : 0 < k.val then f ⟨k.val - 1, by omega⟩ else 1) := by
    split_ifs with hk
    · have hle_inf : f ⟨k.val - 1, by omega⟩ ≤
          1 + Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (kuhnVert c π k i : ℝ)) := by
        rw [← sub_le_iff_le_add', Finset.le_inf'_iff]
        intro i _
        rw [hdiff i]
        by_cases hi : (π.symm i).val < k.val
        · rw [if_pos hi]
          have : (π.symm i) ≤ ⟨k.val - 1, by omega⟩ := by
            change (π.symm i).val ≤ k.val - 1; omega
          linarith [hf_anti _ _ this]
        · rw [if_neg hi]
          linarith [(hf_bounds (π.symm i)).1, (hf_bounds ⟨k.val - 1, by omega⟩).2]
      have hge_inf : 1 + Finset.univ.inf' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) ≤ f ⟨k.val - 1, by omega⟩ := by
        have hmem := Finset.inf'_le (fun i => x i - (kuhnVert c π k i : ℝ))
          (Finset.mem_univ (π ⟨k.val - 1, by omega⟩))
        rw [hdiff, Equiv.symm_apply_apply] at hmem
        have hlt_k : (⟨k.val - 1, by omega⟩ : Fin n).val < k.val := by
          change k.val - 1 < k.val; omega
        rw [if_pos hlt_k] at hmem
        linarith
      have h1 : f ⟨k.val - 1, by omega⟩ ≤ 1 := (hf_bounds _).2
      have heq : 1 + Finset.univ.inf' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) = f ⟨k.val - 1, by omega⟩ :=
        le_antisymm hge_inf hle_inf
      rw [heq, min_eq_right h1]
    · have hge1 : 1 ≤ 1 + Finset.univ.inf' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) := by
        have h0 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
            (fun i => x i - (kuhnVert c π k i : ℝ)) := by
          rw [Finset.le_inf'_iff]
          intro i _
          rw [hdiff i, if_neg (by omega)]
          linarith [(hf_bounds (π.symm i)).1]
        linarith
      exact min_eq_left hge1
  have hsup_eq :
      max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (kuhnVert c π k i : ℝ))) =
      (if hk : k.val < n then f ⟨k.val, hk⟩ else 0) := by
    split_ifs with hk
    · have hge_sup : Finset.univ.sup' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) ≤ f ⟨k.val, hk⟩ := by
        rw [Finset.sup'_le_iff]
        intro i _
        rw [hdiff i]
        by_cases hi : (π.symm i).val < k.val
        · rw [if_pos hi]
          linarith [(hf_bounds (π.symm i)).2, (hf_bounds ⟨k.val, hk⟩).1]
        · rw [if_neg hi]
          have : (⟨k.val, hk⟩ : Fin n) ≤ π.symm i := by
            change k.val ≤ (π.symm i).val; omega
          linarith [hf_anti _ _ this]
      have hle_sup : f ⟨k.val, hk⟩ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (kuhnVert c π k i : ℝ)) := by
        have hmem := Finset.le_sup' (fun i => x i - (kuhnVert c π k i : ℝ))
          (Finset.mem_univ (π ⟨k.val, hk⟩))
        rw [hdiff, Equiv.symm_apply_apply, if_neg (lt_irrefl _)] at hmem
        linarith
      have h0 : 0 ≤ f ⟨k.val, hk⟩ := (hf_bounds _).1
      have heq : Finset.univ.sup' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) = f ⟨k.val, hk⟩ :=
        le_antisymm hge_sup hle_sup
      rw [heq, max_eq_right h0]
    · have hle0 : Finset.univ.sup' Finset.univ_nonempty
          (fun i => x i - (kuhnVert c π k i : ℝ)) ≤ 0 := by
        rw [Finset.sup'_le_iff]
        intro i _
        rw [hdiff i, if_pos (by have := (π.symm i).isLt; omega)]
        linarith [(hf_bounds (π.symm i)).2]
      exact max_eq_left hle0
  unfold phi
  rw [hinf_eq, hsup_eq]
  apply max_eq_right
  split_ifs with h1 h2 h2
  · have : (⟨k.val - 1, by omega⟩ : Fin n) ≤ ⟨k.val, h2⟩ := Fin.mk_le_mk.mpr (by omega)
    linarith [hf_anti _ _ this]
  · linarith [(hf_bounds ⟨k.val - 1, by omega⟩).1]
  · linarith [(hf_bounds ⟨k.val, h2⟩).2]
  · linarith
lemma phi_eq_zero_of_notMem_kuhnSet {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)}
    {x : Space n} (hx : x ∈ kuhnSimp c π) {v : Lat n} (hv : v ∉ kuhnSet c π) :
    phi v x = 0 := by
  unfold phi
  apply max_eq_left
  rw [sub_nonpos]
  by_cases hbox : ∀ i : Fin n, v i = c i ∨ v i = c i + 1
  · 
    have hex : ∃ j₁ j₂ : Fin n, j₁ < j₂ ∧ v (π j₁) = c (π j₁) ∧ v (π j₂) = c (π j₂) + 1 := by
      by_contra hall
      push Not at hall
      let S : Finset (Fin n) := Finset.univ.filter (fun j => v (π j) = c (π j) + 1)
      have hinit : ∀ j₁ j₂ : Fin n, j₁ < j₂ → j₂ ∈ S → j₁ ∈ S := by
        intro j₁ j₂ hlt hj₂
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂ ⊢
        rcases hbox (π j₁) with h | h
        · exact absurd hj₂ (hall j₁ j₂ hlt h)
        · exact h
      have hlt_iff : ∀ j : Fin n, j ∈ S ↔ j.val < S.card := by
        intro j
        constructor
        · intro hj
          have hsub : Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val) ⊆ S := by
            intro j' hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            rcases eq_or_lt_of_le hj' with heq | hlt
            · exact (Fin.ext heq) ▸ hj
            · exact hinit j' j hlt hj
          have hcard : (Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val)).card = j.val + 1 := by
            have heq : Finset.univ.filter (fun j' : Fin n => j'.val ≤ j.val) =
                (Finset.range (j.val + 1)).attach.image
                  (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
              ext j'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro h; exact ⟨j'.val, by omega, Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩; simp; omega
            rw [heq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro a b hab
            exact Subtype.ext (congrArg Fin.val hab)
          have := Finset.card_le_card hsub
          omega
        · intro hj
          by_contra hnj
          have hsub : S ⊆ Finset.univ.filter (fun j' : Fin n => j'.val < j.val) := by
            intro j' hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
            · exact hnj ((Fin.ext heq) ▸ hj')
            · exact hnj (hinit j j' hlt hj')
          have hcard : (Finset.univ.filter (fun j' : Fin n => j'.val < j.val)).card = j.val := by
            have heq : Finset.univ.filter (fun j' : Fin n => j'.val < j.val) =
                (Finset.range j.val).attach.image
                  (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
              ext j'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro h; exact ⟨j'.val, h, Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩; exact ha
            rw [heq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro a b hab
            exact Subtype.ext (congrArg Fin.val hab)
          have := Finset.card_le_card hsub
          omega
      have hScard : S.card < n + 1 := by
        have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
      apply hv
      rw [kuhnSet, Finset.mem_image]
      refine ⟨⟨S.card, hScard⟩, Finset.mem_univ _, ?_⟩
      funext i
      simp only [kuhnVert]
      by_cases hi : (π.symm i).val < S.card
      · rw [if_pos hi]
        have hm := (hlt_iff (π.symm i)).mpr hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hm
        exact hm.symm
      · rw [if_neg hi, add_zero]
        have hnm : π.symm i ∉ S := fun h => hi ((hlt_iff _).mp h)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hnm
        rcases hbox i with h | h
        · exact h.symm
        · exact absurd h hnm
    obtain ⟨j₁, j₂, hlt, hj₁, hj₂⟩ := hex
    have h1 := Finset.inf'_le (fun i => x i - (v i : ℝ)) (Finset.mem_univ (π j₂))
    have h2 := Finset.le_sup' (fun i => x i - (v i : ℝ)) (Finset.mem_univ (π j₁))
    have hmono := hx.2 j₁ j₂ hlt.le
    rw [hj₂] at h1; rw [hj₁] at h2
    push_cast at h1
    have hle : 1 + Finset.univ.inf' Finset.univ_nonempty (fun i => x i - (v i : ℝ)) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => x i - (v i : ℝ)) := by linarith
    exact (min_le_right _ _).trans (hle.trans (le_max_right _ _))
  · push Not at hbox
    obtain ⟨i, h1, h2⟩ := hbox
    have hxi := hx.1 i
    by_cases hlt : v i < c i
    · have hle : (v i : ℝ) + 1 ≤ (c i : ℝ) := by exact_mod_cast (show v i + 1 ≤ c i by omega)
      have hsup := Finset.le_sup' (fun j => x j - (v j : ℝ)) (Finset.mem_univ i)
      exact (min_le_left _ _).trans ((show (1 : ℝ) ≤ x i - (v i : ℝ) by linarith).trans
        (hsup.trans (le_max_right _ _)))
    · have hge : (c i : ℝ) + 2 ≤ (v i : ℝ) := by exact_mod_cast (show c i + 2 ≤ v i by omega)
      have hinf := Finset.inf'_le (fun j => x j - (v j : ℝ)) (Finset.mem_univ i)
      exact (min_le_right _ _).trans
        ((show 1 + Finset.univ.inf' Finset.univ_nonempty (fun j => x j - (v j : ℝ)) ≤ 0 by
          linarith).trans (le_max_left _ _))
lemma sum_phi_kuhnVert_le {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)} {x : Space n}
    (hx : x ∈ kuhnSimp c π) (m : ℕ) (hm : m ≤ n) :
    ∑ k : Fin (n + 1) with k.val ≤ m, phi (kuhnVert c π k) x =
      1 - (if hm' : m < n then x (π ⟨m, hm'⟩) - (c (π ⟨m, hm'⟩) : ℝ) else 0) := by
  induction m with
  | zero =>
    have hfilt : (Finset.univ.filter fun k : Fin (n + 1) => k.val ≤ 0) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext (Nat.eq_zero_of_le_zero h), fun h => by subst h; simp⟩
    rw [hfilt, Finset.sum_singleton, phi_kuhnVert_eq hx 0]
    have h0 : (0 : Fin (n + 1)).val = 0 := rfl
    simp only [h0, lt_irrefl, ↓reduceDIte]
  | succ m ih =>
    have hfilt : (Finset.univ.filter fun k : Fin (n + 1) => k.val ≤ m + 1) =
        insert ⟨m + 1, by omega⟩ (Finset.univ.filter fun k : Fin (n + 1) => k.val ≤ m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m + 1, by omega⟩ : Fin (n + 1)) ∉
        Finset.univ.filter (fun k : Fin (n + 1) => k.val ≤ m) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih (by omega), phi_kuhnVert_eq hx ⟨m + 1, by omega⟩]
    have hmlt : m < n := by omega
    simp only [hmlt, Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte]
    ring
lemma sum_phi_kuhnSet {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)} {x : Space n}
    (hx : x ∈ kuhnSimp c π) :
    ∑ v ∈ kuhnSet c π, phi v x = 1 := by
  rw [kuhnSet, Finset.sum_image (fun a _ b _ h => kuhnVert_injective c π h)]
  have hall : (Finset.univ : Finset (Fin (n + 1))) =
      Finset.univ.filter (fun k : Fin (n + 1) => k.val ≤ n) := by
    ext k; simp [Nat.le_of_lt_succ k.isLt]
  rw [hall, sum_phi_kuhnVert_le hx n le_rfl]
  simp
lemma sum_phi_smul_kuhnSet {n : ℕ} [NeZero n] {c : Lat n} {π : Equiv.Perm (Fin n)} {x : Space n}
    (hx : x ∈ kuhnSimp c π) :
    ∑ v ∈ kuhnSet c π, phi v x • latToSpace v = x := by
  ext i
  rw [kuhnSet, Finset.sum_image (fun a _ b _ h => kuhnVert_injective c π h)]
  have heval : (∑ k : Fin (n + 1), phi (kuhnVert c π k) x • latToSpace (kuhnVert c π k)) i =
      ∑ k : Fin (n + 1), phi (kuhnVert c π k) x * (kuhnVert c π k i : ℝ) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      latToSpace_apply]
  rw [heval]
  let j₀ := π.symm i
  have hsplit : ∀ k : Fin (n + 1),
      phi (kuhnVert c π k) x * (kuhnVert c π k i : ℝ) =
        phi (kuhnVert c π k) x * (c i : ℝ) +
        (if j₀.val < k.val then phi (kuhnVert c π k) x else 0) := by
    intro k
    simp only [kuhnVert, j₀]
    split_ifs <;> push_cast <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum1 : ∑ k : Fin (n + 1), phi (kuhnVert c π k) x = 1 := by
    have := sum_phi_kuhnSet hx
    rwa [kuhnSet, Finset.sum_image (fun a _ b _ h => kuhnVert_injective c π h)] at this
  rw [hsum1, one_mul]
  have hpart :
      ∑ k : Fin (n + 1), phi (kuhnVert c π k) x =
      (∑ k : Fin (n + 1) with k.val ≤ j₀.val, phi (kuhnVert c π k) x) +
      (∑ k : Fin (n + 1) with j₀.val < k.val, phi (kuhnVert c π k) x) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
  have hle_m := sum_phi_kuhnVert_le hx j₀.val j₀.isLt.le
  rw [dif_pos j₀.isLt] at hle_m
  have htail : ∑ k : Fin (n + 1) with j₀.val < k.val, phi (kuhnVert c π k) x =
      x (π ⟨j₀.val, j₀.isLt⟩) - (c (π ⟨j₀.val, j₀.isLt⟩) : ℝ) := by linarith
  rw [← Finset.sum_filter, htail]
  have heq : π ⟨j₀.val, j₀.isLt⟩ = i := by simp [j₀]
  rw [heq]
  ring
lemma exists_kuhnSimp_mem {n : ℕ} (x : Space n) :
    ∃ (c : Lat n) (π : Equiv.Perm (Fin n)), x ∈ kuhnSimp c π := by
  let c : Lat n := fun i => ⌊x i⌋
  let f : Fin n → ℝ := fun i => -(x i - (c i : ℝ))
  let π : Equiv.Perm (Fin n) := Tuple.sort f
  refine ⟨c, π, fun i => ?_, fun a b hle => ?_⟩
  · exact ⟨Int.floor_le (x i), (Int.lt_floor_add_one (x i)).le⟩
  · have hmono := Tuple.monotone_sort f hle
    simp only [Function.comp_apply, f, neg_le_neg_iff] at hmono
    exact hmono
lemma exists_kuhnSimp_mem_cube {n : ℕ} (N : ℕ) (hN : 1 ≤ N) {x : Space n}
    (hx : ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)) :
    ∃ (c : Lat n) (π : Equiv.Perm (Fin n)),
      (∀ i : Fin n, -(N : ℤ) ≤ c i ∧ c i < (N : ℤ)) ∧ x ∈ kuhnSimp c π := by
  let c : Lat n := fun i => if x i = (N : ℝ) then (N : ℤ) - 1 else ⌊x i⌋
  let f : Fin n → ℝ := fun i => -(x i - (c i : ℝ))
  let π : Equiv.Perm (Fin n) := Tuple.sort f
  refine ⟨c, π, fun i => ?_, fun i => ?_, fun a b hle => ?_⟩
  · dsimp [c]
    split_ifs with h
    · omega
    · have h1 : -(N : ℤ) ≤ ⌊x i⌋ := Int.le_floor.mpr (by exact_mod_cast (hx i).1)
      have h2 : ⌊x i⌋ < (N : ℤ) := by
        have hlt : x i < (N : ℝ) := lt_of_le_of_ne (hx i).2 h
        exact Int.floor_lt.mpr (by exact_mod_cast hlt)
      exact ⟨h1, h2⟩
  · dsimp [c]
    split_ifs with h
    · rw [h]; push_cast; constructor <;> linarith
    · exact ⟨Int.floor_le (x i), (Int.lt_floor_add_one (x i)).le⟩
  · have hmono := Tuple.monotone_sort f hle
    simp only [Function.comp_apply, f, neg_le_neg_iff] at hmono
    exact hmono
def Delta (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {lam | (∀ v, 0 ≤ lam v) ∧ ∑ v, lam v = 1}
noncomputable def bSupp {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => 0 < lam v)
def geomSimp {V : Type*} [Fintype V] (τ : Finset V) : Set (V → ℝ) :=
  {lam ∈ Delta V | ∀ v, v ∉ τ → lam v = 0}
def geomBdry {V : Type*} [Fintype V] (τ : Finset V) : Set (V → ℝ) :=
  {lam ∈ geomSimp τ | ∃ v ∈ τ, lam v = 0}
lemma isClosed_Delta {V : Type*} [Fintype V] : IsClosed (Delta V) := by
  have h1 : IsClosed {lam : V → ℝ | ∀ v, 0 ≤ lam v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  have h2 : IsClosed {lam : V → ℝ | ∑ v, lam v = 1} :=
    isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  exact h1.inter h2
lemma isClosed_geomSimp {V : Type*} [Fintype V] (τ : Finset V) : IsClosed (geomSimp τ) := by
  have h2 : IsClosed {lam : V → ℝ | ∀ v, v ∉ τ → lam v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const
  exact isClosed_Delta.inter h2
lemma mem_geomSimp_iff_bSupp {V : Type*} [Fintype V] [DecidableEq V] {τ : Finset V}
    {lam : V → ℝ} (hlam : lam ∈ Delta V) :
    lam ∈ geomSimp τ ↔ bSupp lam ⊆ τ := by
  constructor
  · intro ⟨_, h0⟩ v hv
    by_contra hnt
    have hpos := (Finset.mem_filter.mp hv).2
    linarith [h0 v hnt]
  · intro hsub
    refine ⟨hlam, fun v hnt => ?_⟩
    have hle : lam v ≤ 0 := by
      by_contra hgt
      exact hnt (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩))
    exact le_antisymm hle (hlam.1 v)
lemma sum_over_geomSimp {V : Type*} [Fintype V] [DecidableEq V] {τ : Finset V}
    {lam : V → ℝ} (hlam : lam ∈ geomSimp τ) :
    ∑ v ∈ τ, lam v = 1 := by
  rw [← hlam.1.2]
  exact Finset.sum_subset (Finset.subset_univ τ) (fun v _ hv => hlam.2 v hv)
abbrev KuhnIdx (n : ℕ) := Lat n × Equiv.Perm (Fin n)
lemma kuhnVert_zero {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    kuhnVert c π 0 = c := by
  funext i; simp [kuhnVert]
lemma kuhnVert_ge_base {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (i : Fin n) :
    c i ≤ kuhnVert c π k i := by
  simp only [kuhnVert]; split_ifs <;> omega
lemma kuhnVert_height {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    ∑ i : Fin n, (kuhnVert c π k i - c i) = (k.val : ℤ) := by
  have h1 : ∀ i : Fin n, kuhnVert c π k i - c i = if (π.symm i).val < k.val then 1 else 0 := by
    intro i; simp [kuhnVert]
  simp_rw [h1]
  rw [← Equiv.sum_comp π]
  simp only [Equiv.symm_apply_apply, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun j : Fin n => j.val < k.val)).card = k.val := by
    have heq : Finset.univ.filter (fun j : Fin n => j.val < k.val) =
        (Finset.range k.val).attach.image
          (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨j.val, h, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ => by subst h; exact ha⟩
    rw [heq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  rw [hcard]
lemma kuhnVert_eq_of_height {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) {v : Lat n}
    (hv : v ∈ kuhnSet c π) (k : Fin (n + 1)) (hh : ∑ i : Fin n, (v i - c i) = (k.val : ℤ)) :
    v = kuhnVert c π k := by
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
  have hm := kuhnVert_height c π m
  have heq : m = k := Fin.ext (by omega)
  rw [heq]
lemma kuhnSet_injective {n : ℕ} {c₁ c₂ : Lat n} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : kuhnSet c₁ π₁ = kuhnSet c₂ π₂) : c₁ = c₂ ∧ π₁ = π₂ := by
  have hc : c₁ = c₂ := by
    funext i
    have h1 : c₁ ∈ kuhnSet c₂ π₂ := h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, kuhnVert_zero c₁ π₁⟩
    have h2 : c₂ ∈ kuhnSet c₁ π₁ := h.symm ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, kuhnVert_zero c₂ π₂⟩
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp h1
    obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp h2
    have le1 : c₂ i ≤ c₁ i := hk₂ ▸ kuhnVert_ge_base c₂ π₂ k₂ i
    have le2 : c₁ i ≤ c₂ i := hk₁ ▸ kuhnVert_ge_base c₁ π₁ k₁ i
    omega
  subst hc
  refine ⟨rfl, ?_⟩
  have hveq : ∀ k : Fin (n + 1), kuhnVert c₁ π₁ k = kuhnVert c₁ π₂ k := fun k => by
    have hm : kuhnVert c₁ π₁ k ∈ kuhnSet c₁ π₂ :=
      h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    exact kuhnVert_eq_of_height c₁ π₂ hm k (kuhnVert_height c₁ π₁ k)
  ext j
  by_contra hne
  have h1 := congrFun (hveq ⟨j.val, by omega⟩) (π₁ j)
  have h2 := congrFun (hveq ⟨j.val + 1, by omega⟩) (π₁ j)
  simp only [kuhnVert, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, add_zero,
    Nat.lt_succ_self] at h1 h2
  have hlt1 : ¬ (π₂.symm (π₁ j)).val < j.val := by
    intro hl; rw [if_pos hl] at h1; omega
  have hlt2 : (π₂.symm (π₁ j)).val < j.val + 1 := by
    by_contra hl; rw [if_neg hl] at h2; omega
  have heq : π₂.symm (π₁ j) = j := Fin.ext (by omega)
  have heq' : π₁ j = π₂ j := by simpa using congrArg π₂ heq
  exact hne (congrArg Fin.val heq')
def cycleLeft {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun j := ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv j := by
    apply Fin.ext
    change ((j.val + 1) % n + n - 1) % n = j.val
    by_cases h : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show j.val + 1 + n - 1 = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hj : j.val + 1 = n := by omega
      rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv j := by
    apply Fin.ext
    change ((j.val + n - 1) % n + 1) % n = j.val
    by_cases h : j.val = 0
    · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h, zero_add, hmod, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have hmod : (j.val + n - 1) % n = j.val - 1 := by
        rw [show j.val + n - 1 = (j.val - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
def eVec {n : ℕ} (i : Fin n) : Lat n := fun j => if j = i then 1 else 0
def adjMove {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) : KuhnIdx n :=
  if hk0 : k.val = 0 then
    (fun i => σ.1 i + eVec (σ.2 ⟨0, hn⟩) i, σ.2 * cycleLeft hn)
  else if hkn : k.val = n then
    (fun i => σ.1 i - eVec (σ.2 ⟨n - 1, by omega⟩) i, σ.2 * (cycleLeft hn).symm)
  else
    (σ.1, σ.2 * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩)
def adjOpp {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) :=
  if k.val = 0 then ⟨n, Nat.lt_succ_self n⟩
  else if k.val = n then ⟨0, Nat.succ_pos n⟩
  else k
lemma kuhnVert_adjMove_zero {n : ℕ} (hn : 0 < n) (c : Lat n) (π : Equiv.Perm (Fin n))
    (m : Fin n) :
    kuhnVert (fun i => c i + eVec (π ⟨0, hn⟩) i) (π * cycleLeft hn) ⟨m.val, by omega⟩ =
      kuhnVert c π ⟨m.val + 1, by omega⟩ := by
  funext i
  simp only [kuhnVert, eVec, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  change c i + (if i = π ⟨0, hn⟩ then 1 else 0) +
      (if ((cycleLeft hn).symm (π.symm i)).val < m.val then 1 else 0) =
    c i + (if (π.symm i).val < m.val + 1 then 1 else 0)
  by_cases hi : i = π ⟨0, hn⟩
  · subst hi
    simp only [↓reduceIte, Equiv.symm_apply_apply]
    have hcl : ((cycleLeft hn).symm ⟨0, hn⟩).val = n - 1 := by
      change (0 + n - 1) % n = n - 1
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hcl, if_neg (by omega), if_pos (by simp)]
    omega
  · rw [if_neg hi, add_zero]
    have hpos : 0 < (π.symm i).val := by
      by_contra h0
      have hz : π.symm i = ⟨0, hn⟩ := Fin.ext (by change (π.symm i).val = 0; omega)
      exact hi (by simpa using congrArg π hz)
    have hcl : ((cycleLeft hn).symm (π.symm i)).val = (π.symm i).val - 1 := by
      change ((π.symm i).val + n - 1) % n = (π.symm i).val - 1
      rw [show (π.symm i).val + n - 1 = ((π.symm i).val - 1) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hcl]
    have hiff : (π.symm i).val - 1 < m.val ↔ (π.symm i).val < m.val + 1 := by omega
    by_cases h : (π.symm i).val < m.val + 1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
lemma kuhnVert_adjMove_last {n : ℕ} (hn : 0 < n) (c : Lat n) (π : Equiv.Perm (Fin n))
    (m : Fin n) :
    kuhnVert (fun i => c i - eVec (π ⟨n - 1, by omega⟩) i) (π * (cycleLeft hn).symm)
        ⟨m.val + 1, by omega⟩ =
      kuhnVert c π ⟨m.val, by omega⟩ := by
  let c' : Lat n := fun i => c i - eVec (π ⟨n - 1, by omega⟩) i
  let π' : Equiv.Perm (Fin n) := π * (cycleLeft hn).symm
  have h1 : π' * cycleLeft hn = π := by
    ext x; simp [π', Equiv.Perm.coe_mul]
  have h2 : π' ⟨0, hn⟩ = π ⟨n - 1, by omega⟩ := by
    simp only [π', Equiv.Perm.coe_mul, Function.comp_apply]
    congr 1; apply Fin.ext
    change (0 + n - 1) % n = n - 1
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have h3 : (fun i => c' i + eVec (π' ⟨0, hn⟩) i) = c := by
    funext i; simp [c', h2]
  have := kuhnVert_adjMove_zero hn c' π' m
  rw [h1, h3] at this
  exact this.symm
lemma adjMove_facet_eq {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) :
    (kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2).erase
      (kuhnVert (adjMove hn σ k).1 (adjMove hn σ k).2 (adjOpp k)) =
    (kuhnSet σ.1 σ.2).erase (kuhnVert σ.1 σ.2 k) := by
  rcases σ with ⟨c, π⟩
  by_cases hk0 : k.val = 0
  · simp only [adjMove, adjOpp, hk0, ↓reduceDIte, ↓reduceIte]
    have hk : k = 0 := Fin.ext hk0
    subst hk
    ext v
    simp only [Finset.mem_erase, kuhnSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, m, rfl⟩
      have hmlt : m.val < n := by
        by_contra hge
        have hm : m = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change m.val = n; omega)
        exact hne (hm ▸ rfl)
      have heq := kuhnVert_adjMove_zero hn c π ⟨m.val, hmlt⟩
      refine ⟨?_, ⟨m.val + 1, by omega⟩, heq.symm⟩
      rw [heq]
      exact fun h => by
        have := congrArg Fin.val (kuhnVert_injective c π h)
        simp at this
    · rintro ⟨hne, m, rfl⟩
      have hmpos : 0 < m.val := by
        by_contra h0
        have hm : m = 0 := Fin.ext (by change m.val = 0; omega)
        exact hne (hm ▸ rfl)
      have heq := kuhnVert_adjMove_zero hn c π ⟨m.val - 1, by omega⟩
      have hm' : (⟨m.val - 1 + 1, by omega⟩ : Fin (n + 1)) = m :=
        Fin.ext (by change m.val - 1 + 1 = m.val; omega)
      rw [hm'] at heq
      refine ⟨?_, ⟨m.val - 1, by omega⟩, heq⟩
      rw [← heq]
      exact fun h => by
        have := congrArg Fin.val (kuhnVert_injective _ _ h)
        simp at this; omega
  · by_cases hkn : k.val = n
    · have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      have hne0 : n ≠ 0 := by omega
      have hLHS : adjMove hn (c, π) k =
          (fun i => c i - eVec (π ⟨n - 1, by omega⟩) i, π * (cycleLeft hn).symm) := by
        unfold adjMove; rw [dif_neg hk0, dif_pos hkn]
      have hopp : adjOpp k = ⟨0, Nat.succ_pos n⟩ := by
        unfold adjOpp; rw [if_neg hk0, if_pos hkn]
      have hkv : kuhnVert (c, π).1 (c, π).2 k = kuhnVert c π ⟨n, Nat.lt_succ_self n⟩ :=
        congrArg (kuhnVert c π) hk
      rw [hLHS, hopp, hkv]
      ext v
      simp only [Finset.mem_erase, kuhnSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, m, rfl⟩
        have hmpos : 0 < m.val := by
          by_contra h0
          have hm : m = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by change m.val = 0; omega)
          exact hne (hm ▸ rfl)
        have heq := kuhnVert_adjMove_last hn c π ⟨m.val - 1, by omega⟩
        have hm' : (⟨m.val - 1 + 1, by omega⟩ : Fin (n + 1)) = m :=
          Fin.ext (by change m.val - 1 + 1 = m.val; omega)
        rw [hm'] at heq
        refine ⟨?_, ⟨m.val - 1, by omega⟩, heq.symm⟩
        rw [heq]
        exact fun h => by
          have := congrArg Fin.val (kuhnVert_injective c π h)
          simp at this; omega
      · rintro ⟨hne, m, rfl⟩
        have hmlt : m.val < n := by
          by_contra hge
          have hm : m = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change m.val = n; omega)
          exact hne (hm ▸ rfl)
        have heq := kuhnVert_adjMove_last hn c π ⟨m.val, hmlt⟩
        refine ⟨?_, ⟨m.val + 1, by omega⟩, heq⟩
        rw [← heq]
        exact fun h => by
          have := congrArg Fin.val (kuhnVert_injective _ _ h)
          simp at this
    · have hLHS : adjMove hn (c, π) k =
          (c, π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) := by
        simp only [adjMove, hk0, hkn, ↓reduceDIte]
      have hopp : adjOpp k = k := by
        simp only [adjOpp, hk0, hkn, ↓reduceIte]
      rw [hLHS, hopp]
      let sw := Equiv.swap (⟨k.val - 1, by omega⟩ : Fin n) ⟨k.val, by omega⟩
      have hvert : ∀ m : Fin (n + 1), m ≠ k → kuhnVert c (π * sw) m = kuhnVert c π m := by
        intro m hm
        funext i
        simp only [kuhnVert, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
        change c i + (if (sw.symm (π.symm i)).val < m.val then 1 else 0) =
          c i + (if (π.symm i).val < m.val then 1 else 0)
        have hsw_symm : sw.symm = sw := Equiv.symm_swap _ _
        rw [hsw_symm]
        have hmval : m.val ≠ k.val := fun h => hm (Fin.ext h)
        have hiff : (sw (π.symm i)).val < m.val ↔ (π.symm i).val < m.val := by
          dsimp [sw]
          by_cases h1 : π.symm i = ⟨k.val - 1, by omega⟩
          · rw [h1, Equiv.swap_apply_left]; simp; omega
          · by_cases h2 : π.symm i = ⟨k.val, by omega⟩
            · rw [h2, Equiv.swap_apply_right]; simp; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        by_cases h : (π.symm i).val < m.val
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (mt hiff.mp h), if_neg h]
      ext v
      simp only [Finset.mem_erase, kuhnSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, m, rfl⟩
        have hmk : m ≠ k := fun h => hne (congrArg (kuhnVert c (π * sw)) h)
        rw [hvert m hmk]
        exact ⟨fun h => hmk (kuhnVert_injective c π h), m, rfl⟩
      · rintro ⟨hne, m, rfl⟩
        have hmk : m ≠ k := fun h => hne (congrArg (kuhnVert c π) h)
        rw [← hvert m hmk]
        exact ⟨fun h => hmk (kuhnVert_injective c (π * sw) h), m, rfl⟩
lemma adjMove_ne_self {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) :
    adjMove hn σ k ≠ σ := by
  rcases σ with ⟨c, π⟩
  unfold adjMove
  split_ifs with hk0 hkn
  · intro h
    have hc := congrFun (congrArg Prod.fst h) (π ⟨0, hn⟩)
    simp [eVec] at hc
  · intro h
    have hc := congrFun (congrArg Prod.fst h) (π ⟨n - 1, by omega⟩)
    simp [eVec] at hc
  · intro h
    have hπ := congrArg Prod.snd h
    have h1 := Equiv.Perm.ext_iff.mp hπ ⟨k.val - 1, by omega⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at h1
    have h2 := π.injective h1
    have h3 := congrArg Fin.val h2
    simp at h3; omega
lemma adjMove_involutive {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) :
    adjMove hn (adjMove hn σ k) (adjOpp k) = σ := by
  rcases σ with ⟨c, π⟩
  by_cases hk0 : k.val = 0
  · have h1 : adjMove hn (c, π) k =
        (fun i => c i + eVec (π ⟨0, hn⟩) i, π * cycleLeft hn) := by
      unfold adjMove; rw [dif_pos hk0]
    have hopp : adjOpp k = ⟨n, Nat.lt_succ_self n⟩ := by
      unfold adjOpp; rw [if_pos hk0]
    rw [h1, hopp]
    have hne0 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val ≠ 0 := by change n ≠ 0; omega
    have h2 : adjMove hn (fun i => c i + eVec (π ⟨0, hn⟩) i, π * cycleLeft hn)
        ⟨n, Nat.lt_succ_self n⟩ =
        (fun i => (c i + eVec (π ⟨0, hn⟩) i) - eVec ((π * cycleLeft hn) ⟨n - 1, by omega⟩) i,
          (π * cycleLeft hn) * (cycleLeft hn).symm) := by
      unfold adjMove; rw [dif_neg hne0, dif_pos rfl]
    rw [h2]
    have hπ : (π * cycleLeft hn) ⟨n - 1, by omega⟩ = π ⟨0, hn⟩ := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      congr 1; apply Fin.ext
      change (n - 1 + 1) % n = 0
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    refine Prod.ext ?_ ?_
    · funext i; simp [hπ]
    · ext x; simp [Equiv.Perm.coe_mul]
  · by_cases hkn : k.val = n
    · have h1 : adjMove hn (c, π) k =
          (fun i => c i - eVec (π ⟨n - 1, by omega⟩) i, π * (cycleLeft hn).symm) := by
        unfold adjMove; rw [dif_neg hk0, dif_pos hkn]
      have hopp : adjOpp k = ⟨0, Nat.succ_pos n⟩ := by
        unfold adjOpp; rw [if_neg hk0, if_pos hkn]
      rw [h1, hopp]
      have h2 : adjMove hn (fun i => c i - eVec (π ⟨n - 1, by omega⟩) i, π * (cycleLeft hn).symm)
          ⟨0, Nat.succ_pos n⟩ =
          (fun i => (c i - eVec (π ⟨n - 1, by omega⟩) i) +
              eVec ((π * (cycleLeft hn).symm) ⟨0, hn⟩) i,
            (π * (cycleLeft hn).symm) * cycleLeft hn) := by
        unfold adjMove; rw [dif_pos rfl]
      rw [h2]
      have hπ : (π * (cycleLeft hn).symm) ⟨0, hn⟩ = π ⟨n - 1, by omega⟩ := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        congr 1; apply Fin.ext
        change (0 + n - 1) % n = n - 1
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      refine Prod.ext ?_ ?_
      · funext i; simp [hπ]
      · ext x; simp [Equiv.Perm.coe_mul]
    · have h1 : adjMove hn (c, π) k =
          (c, π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) := by
        unfold adjMove; rw [dif_neg hk0, dif_neg hkn]
      have hopp : adjOpp k = k := by
        unfold adjOpp; rw [if_neg hk0, if_neg hkn]
      rw [h1, hopp]
      have h2 : adjMove hn (c, π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) k =
          (c, (π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) *
            Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) := by
        unfold adjMove; rw [dif_neg hk0, dif_neg hkn]
      rw [h2]
      refine Prod.ext rfl ?_
      ext j
      simp
lemma kuhn_facet_unique_neighbor {n : ℕ} (hn : 0 < n) (σ₁ σ₂ : KuhnIdx n) (k₁ : Fin (n + 1))
    (hsub : (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 k₁) ⊆ kuhnSet σ₂.1 σ₂.2) :
    σ₂ = σ₁ ∨ σ₂ = adjMove hn σ₁ k₁ := by
  have hpos : ∀ (τ₁ τ₂ : KuhnIdx n) (m₁ m₂ : Fin (n + 1)),
      0 < m₁.val → 0 < m₂.val →
      (kuhnSet τ₁.1 τ₁.2).erase (kuhnVert τ₁.1 τ₁.2 m₁) =
        (kuhnSet τ₂.1 τ₂.2).erase (kuhnVert τ₂.1 τ₂.2 m₂) →
      τ₂ = τ₁ ∨ τ₂ = adjMove hn τ₁ m₁ := by
    intro ⟨c₁, π₁⟩ ⟨c₂, π₂⟩ m₁ m₂ hm₁ hm₂ hfeq
    have hc₁F : c₁ ∈ (kuhnSet c₁ π₁).erase (kuhnVert c₁ π₁ m₁) := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, kuhnVert_zero c₁ π₁⟩⟩
      intro h
      have h' : kuhnVert c₁ π₁ 0 = kuhnVert c₁ π₁ m₁ := (kuhnVert_zero c₁ π₁).trans h
      have := congrArg Fin.val (kuhnVert_injective c₁ π₁ h'); simp at this; omega
    have hc₂F : c₂ ∈ (kuhnSet c₂ π₂).erase (kuhnVert c₂ π₂ m₂) := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, kuhnVert_zero c₂ π₂⟩⟩
      intro h
      have h' : kuhnVert c₂ π₂ 0 = kuhnVert c₂ π₂ m₂ := (kuhnVert_zero c₂ π₂).trans h
      have := congrArg Fin.val (kuhnVert_injective c₂ π₂ h'); simp at this; omega
    have hc : c₁ = c₂ := by
      funext i
      have h1 : c₁ ∈ kuhnSet c₂ π₂ := Finset.mem_of_mem_erase (hfeq ▸ hc₁F)
      have h2 : c₂ ∈ kuhnSet c₁ π₁ := Finset.mem_of_mem_erase (hfeq.symm ▸ hc₂F)
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp h1
      obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp h2
      have le1 := hr₂ ▸ kuhnVert_ge_base c₂ π₂ r₂ i
      have le2 := hr₁ ▸ kuhnVert_ge_base c₁ π₁ r₁ i
      omega
    subst hc
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      have hmem : kuhnVert c₁ π₂ m₁ ∈ (kuhnSet c₁ π₂).erase (kuhnVert c₁ π₂ m₂) := by
        rw [Finset.mem_erase]
        exact ⟨fun h => hne (kuhnVert_injective c₁ π₂ h),
          Finset.mem_image.mpr ⟨m₁, Finset.mem_univ _, rfl⟩⟩
      rw [← hfeq, Finset.mem_erase] at hmem
      have hEq := kuhnVert_eq_of_height c₁ π₁ hmem.2 m₁ (kuhnVert_height c₁ π₂ m₁)
      exact hmem.1 hEq
    subst hm_eq
    have hveq : ∀ m : Fin (n + 1), m ≠ m₁ → kuhnVert c₁ π₂ m = kuhnVert c₁ π₁ m := by
      intro m hm
      have hmem : kuhnVert c₁ π₂ m ∈ (kuhnSet c₁ π₂).erase (kuhnVert c₁ π₂ m₁) :=
        Finset.mem_erase.mpr ⟨fun h => hm (kuhnVert_injective c₁ π₂ h),
          Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩⟩
      rw [← hfeq, Finset.mem_erase] at hmem
      exact kuhnVert_eq_of_height c₁ π₁ hmem.2 m (kuhnVert_height c₁ π₂ m)
    by_cases hmn : m₁.val = n
    · left; congr 1
      ext j
      by_cases hj : j.val + 1 < n
      · have h1 := congrFun (hveq ⟨j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        have h2 := congrFun (hveq ⟨j.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        simp only [kuhnVert, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, add_zero,
          Nat.lt_succ_self] at h1 h2
        have a1 : ¬ (π₁.symm (π₂ j)).val < j.val := by intro hl; rw [if_pos hl] at h1; omega
        have a2 : (π₁.symm (π₂ j)).val < j.val + 1 := by by_contra hl; rw [if_neg hl] at h2; omega
        have : π₁.symm (π₂ j) = j := Fin.ext (by omega)
        exact congrArg Fin.val (by simpa using congrArg π₁ this)
      · 
        have h1 := congrFun (hveq ⟨j.val, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        simp only [kuhnVert, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, add_zero] at h1
        have a1 : ¬ (π₁.symm (π₂ j)).val < j.val := by intro hl; rw [if_pos hl] at h1; omega
        have hj' : j.val = n - 1 := by omega
        have : π₁.symm (π₂ j) = j := Fin.ext (by have := (π₁.symm (π₂ j)).isLt; omega)
        exact congrArg Fin.val (by simpa using congrArg π₁ this)
    · 
      have hother : ∀ j : Fin n, j.val ≠ m₁.val - 1 → j.val ≠ m₁.val → π₂ j = π₁ j := by
        intro j hj1 hj2
        have h1 := congrFun (hveq ⟨j.val, by omega⟩ (fun h => hj2 (congrArg Fin.val h))) (π₂ j)
        have h2 := congrFun (hveq ⟨j.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        simp only [kuhnVert, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte, add_zero,
          Nat.lt_succ_self] at h1 h2
        have a1 : ¬ (π₁.symm (π₂ j)).val < j.val := by intro hl; rw [if_pos hl] at h1; omega
        have a2 : (π₁.symm (π₂ j)).val < j.val + 1 := by by_contra hl; rw [if_neg hl] at h2; omega
        have : π₁.symm (π₂ j) = j := Fin.ext (by omega)
        simpa using congrArg π₁ this
      have hpair : ∀ j : Fin n, (j.val = m₁.val - 1 ∨ j.val = m₁.val) →
          (π₁.symm (π₂ j)).val = m₁.val - 1 ∨ (π₁.symm (π₂ j)).val = m₁.val := by
        intro j hj
        have h1 := congrFun (hveq ⟨m₁.val - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)) (π₂ j)
        have h2 := congrFun (hveq ⟨m₁.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this)) (π₂ j)
        simp only [kuhnVert, Equiv.symm_apply_apply] at h1 h2
        rw [if_neg (by omega)] at h1
        rw [if_pos (by omega)] at h2
        have a1 : ¬ (π₁.symm (π₂ j)).val < m₁.val - 1 := by intro hl; rw [if_pos hl] at h1; omega
        have a2 : (π₁.symm (π₂ j)).val < m₁.val + 1 := by by_contra hl; rw [if_neg hl] at h2; omega
        omega
      let jA : Fin n := ⟨m₁.val - 1, by omega⟩
      let jB : Fin n := ⟨m₁.val, by omega⟩
      rcases hpair jA (Or.inl rfl) with hA | hA
      · left; congr 1
        ext j
        by_cases h1 : j = jA
        · subst h1
          have : π₁.symm (π₂ jA) = jA := Fin.ext hA
          exact congrArg Fin.val (by simpa using congrArg π₁ this)
        · by_cases h2 : j = jB
          · subst h2
            rcases hpair jB (Or.inr rfl) with hB | hB
            · exfalso
              have heq : π₁.symm (π₂ jA) = π₁.symm (π₂ jB) := Fin.ext (hA.trans hB.symm)
              have := π₂.injective (π₁.symm.injective heq)
              have := congrArg Fin.val this; simp [jA, jB] at this; omega
            · have : π₁.symm (π₂ jB) = jB := Fin.ext hB
              exact congrArg Fin.val (by simpa using congrArg π₁ this)
          · exact congrArg Fin.val (hother j (fun h => h1 (Fin.ext h)) (fun h => h2 (Fin.ext h)))
      · right
        have hm0 : m₁.val ≠ 0 := by omega
        simp only [adjMove, hm0, hmn, ↓reduceDIte]
        congr 1
        ext j
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases h1 : j = jA
        · subst h1
          rw [Equiv.swap_apply_left]
          have : π₁.symm (π₂ jA) = jB := Fin.ext hA
          exact congrArg Fin.val (by simpa using congrArg π₁ this)
        · by_cases h2 : j = jB
          · subst h2
            rw [Equiv.swap_apply_right]
            rcases hpair jB (Or.inr rfl) with hB | hB
            · have : π₁.symm (π₂ jB) = jA := Fin.ext hB
              exact congrArg Fin.val (by simpa using congrArg π₁ this)
            · exfalso
              have heq : π₁.symm (π₂ jA) = π₁.symm (π₂ jB) := Fin.ext (hA.trans hB.symm)
              have := π₂.injective (π₁.symm.injective heq)
              have := congrArg Fin.val this; simp [jA, jB] at this; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact congrArg Fin.val (hother j (fun h => h1 (Fin.ext h)) (fun h => h2 (Fin.ext h)))
  let F := (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 k₁)
  have hFcard : F.card = n := by
    have hmem : kuhnVert σ₁.1 σ₁.2 k₁ ∈ kuhnSet σ₁.1 σ₁.2 :=
      Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩
    dsimp only [F]
    rw [Finset.card_erase_of_mem hmem, card_kuhnSet]
    omega
  have hdiff : (kuhnSet σ₂.1 σ₂.2 \ F).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_kuhnSet, hFcard]
    omega
  obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp hdiff
  have hv₂mem : v₂ ∈ kuhnSet σ₂.1 σ₂.2 := (Finset.mem_sdiff.mp (hv₂ ▸ Finset.mem_singleton_self v₂)).1
  obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hv₂mem
  have hFeq : F = (kuhnSet σ₂.1 σ₂.2).erase (kuhnVert σ₂.1 σ₂.2 k₂) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_erase]
      refine ⟨fun he => ?_, hsub hx⟩
      have hmem : x ∈ kuhnSet σ₂.1 σ₂.2 \ F := by rw [hv₂, Finset.mem_singleton]; exact he
      exact (Finset.mem_sdiff.mp hmem).2 hx
    · intro hx
      rw [Finset.mem_erase] at hx
      by_contra hnx
      have hmem : x ∈ kuhnSet σ₂.1 σ₂.2 \ F := Finset.mem_sdiff.mpr ⟨hx.2, hnx⟩
      rw [hv₂, Finset.mem_singleton] at hmem
      exact hx.1 hmem
  by_cases hk₁ : k₁.val = 0
  · let σ₁' := adjMove hn σ₁ k₁
    have h1' : (kuhnSet σ₁'.1 σ₁'.2).erase (kuhnVert σ₁'.1 σ₁'.2 ⟨n, Nat.lt_succ_self n⟩) = F := by
      have := adjMove_facet_eq hn σ₁ k₁
      have hopp : adjOpp k₁ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₁]
      rwa [hopp] at this
    by_cases hk₂ : k₂.val = 0
    · let σ₂' := adjMove hn σ₂ k₂
      have h2' : (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) = F := by
        have := adjMove_facet_eq hn σ₂ k₂
        have hopp : adjOpp k₂ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₂]
        rw [hopp] at this; exact this.trans hFeq.symm
      rcases hpos σ₁' σ₂' ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ hn hn (h1'.trans h2'.symm) with h | h
      · 
        have hinv1 := adjMove_involutive hn σ₁ k₁
        have hinv2 := adjMove_involutive hn σ₂ k₂
        have hopp1 : adjOpp k₁ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₁]
        have hopp2 : adjOpp k₂ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₂]
        rw [hopp1] at hinv1; rw [hopp2] at hinv2
        left; calc σ₂ = adjMove hn σ₂' ⟨n, Nat.lt_succ_self n⟩ := hinv2.symm
          _ = adjMove hn σ₁' ⟨n, Nat.lt_succ_self n⟩ := by rw [h]
          _ = σ₁ := hinv1
      · 
        have hinv1 := adjMove_involutive hn σ₁ k₁
        have hopp1 : adjOpp k₁ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₁]
        rw [hopp1] at hinv1
        rw [hinv1] at h
        exfalso
        have hEq : (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩) =
            (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 k₁) := by
          calc (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩)
              = (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) := by rw [h]
            _ = F := h2'
            _ = (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 k₁) := rfl
        have hm0 : kuhnVert σ₁.1 σ₁.2 k₁ ∈ (kuhnSet σ₁.1 σ₁.2).erase (kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩) := by
          rw [Finset.mem_erase]
          exact ⟨fun he => by have := congrArg Fin.val (kuhnVert_injective _ _ he); simp [hk₁] at this; omega,
            Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩⟩
        rw [hEq] at hm0
        exact (Finset.mem_erase.mp hm0).1 rfl
    · rcases hpos σ₁' σ₂ ⟨n, Nat.lt_succ_self n⟩ k₂ hn (by omega) (h1'.trans hFeq) with h | h
      · right; exact h
      · left
        have hinv1 := adjMove_involutive hn σ₁ k₁
        have hopp1 : adjOpp k₁ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₁]
        rw [hopp1] at hinv1
        exact h.trans hinv1
  · by_cases hk₂ : k₂.val = 0
    · let σ₂' := adjMove hn σ₂ k₂
      have h2' : (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) = F := by
        have := adjMove_facet_eq hn σ₂ k₂
        have hopp : adjOpp k₂ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₂]
        rw [hopp] at this; exact this.trans hFeq.symm
      rcases hpos σ₁ σ₂' k₁ ⟨n, Nat.lt_succ_self n⟩ (by omega) hn h2'.symm with h | h
      · 
        have hinv2 := adjMove_involutive hn σ₂ k₂
        have hopp2 : adjOpp k₂ = ⟨n, Nat.lt_succ_self n⟩ := by simp [adjOpp, hk₂]
        rw [hopp2] at hinv2
        have hk₁n : k₁ = ⟨n, Nat.lt_succ_self n⟩ := by
          by_contra hne
          have hmem : kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩ ∈ F := by
            rw [Finset.mem_erase]
            exact ⟨fun he => hne (kuhnVert_injective _ _ he).symm,
              Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_univ _, rfl⟩⟩
          rw [← h2', h] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        right
        rw [hk₁n, ← h]; exact hinv2.symm
      · 
        exfalso
        have hk₁n : k₁.val = n := by
          by_contra hne
          have hmem : kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩ ∈ F := by
            rw [Finset.mem_erase]
            exact ⟨fun he => hne (by have := congrArg Fin.val (kuhnVert_injective _ _ he); simp at this; exact this.symm),
              Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_univ _, rfl⟩⟩
          have hsame : (adjMove hn σ₁ k₁).1 = σ₁.1 := by simp [adjMove, hk₁, hne]
          have htop : kuhnVert (adjMove hn σ₁ k₁).1 (adjMove hn σ₁ k₁).2 ⟨n, Nat.lt_succ_self n⟩ =
              kuhnVert σ₁.1 σ₁.2 ⟨n, Nat.lt_succ_self n⟩ := by
            funext i; simp only [kuhnVert, hsame]
            rw [if_pos (by exact ((adjMove hn σ₁ k₁).2.symm i).isLt), if_pos (by exact (σ₁.2.symm i).isLt)]
          rw [← h2', h, htop] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        have hEq : (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) =
            (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 0) := by
          rw [h2', h]
          have := adjMove_facet_eq hn σ₁ k₁
          have hopp : adjOpp k₁ = 0 := Fin.ext (by simp [adjOpp, hk₁n])
          rw [hopp] at this; exact this.symm
        have hm0 : kuhnVert σ₂'.1 σ₂'.2 0 ∈ (kuhnSet σ₂'.1 σ₂'.2).erase (kuhnVert σ₂'.1 σ₂'.2 ⟨n, Nat.lt_succ_self n⟩) := by
          rw [Finset.mem_erase]
          exact ⟨fun he => by have := congrArg Fin.val (kuhnVert_injective _ _ he); simp at this; omega,
            Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
        rw [hEq] at hm0
        exact (Finset.mem_erase.mp hm0).1 rfl
    · exact hpos σ₁ σ₂ k₁ k₂ (by omega) (by omega) hFeq
def FacetAdj {n : ℕ} (σ₁ σ₂ : KuhnIdx n) : Prop :=
  (kuhnSet σ₁.1 σ₁.2 ∩ kuhnSet σ₂.1 σ₂.2).card = n
lemma facetAdj_adjMove {n : ℕ} (hn : 0 < n) (σ : KuhnIdx n) (k : Fin (n + 1)) :
    FacetAdj σ (adjMove hn σ k) := by
  unfold FacetAdj
  have hsub : (kuhnSet σ.1 σ.2).erase (kuhnVert σ.1 σ.2 k) ⊆
      kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2 := by
    intro v hv
    rw [Finset.mem_inter]
    refine ⟨Finset.mem_of_mem_erase hv, ?_⟩
    rw [← adjMove_facet_eq hn σ k] at hv
    exact Finset.mem_of_mem_erase hv
  have hne : kuhnSet σ.1 σ.2 ≠ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2 := fun h =>
    adjMove_ne_self hn σ k (Prod.ext (kuhnSet_injective h).1.symm (kuhnSet_injective h).2.symm)
  have hlt : (kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2).card < n + 1 := by
    by_contra hge
    have hle : (kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2).card ≤
        (kuhnSet σ.1 σ.2).card := Finset.card_le_card Finset.inter_subset_left
    rw [card_kuhnSet] at hle
    have heq1 : kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2 = kuhnSet σ.1 σ.2 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [card_kuhnSet]; omega)
    have hsub1 : kuhnSet σ.1 σ.2 ⊆ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2 :=
      heq1 ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hsub1 (by rw [card_kuhnSet, card_kuhnSet]))
  have hge : n ≤ (kuhnSet σ.1 σ.2 ∩ kuhnSet (adjMove hn σ k).1 (adjMove hn σ k).2).card := by
    have hmem : kuhnVert σ.1 σ.2 k ∈ kuhnSet σ.1 σ.2 :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem, card_kuhnSet] at this
    omega
  omega
lemma star_shift_to_min {n : ℕ} (hn : 0 < n) (τ : Finset (Lat n)) (hτ : τ.Nonempty) :
    ∀ σ : KuhnIdx n, τ ⊆ kuhnSet σ.1 σ.2 →
      ∃ π' : Equiv.Perm (Fin n),
        ∃ u₀ ∈ τ, (∀ v ∈ τ, ∀ i, u₀ i ≤ v i) ∧
        τ ⊆ kuhnSet u₀ π' ∧
        Relation.ReflTransGen (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
          σ (u₀, π') := by
  classical
  have haux : ∀ m : ℕ, ∀ σ : KuhnIdx n, τ ⊆ kuhnSet σ.1 σ.2 →
      (∃ k : Fin (n + 1), k.val = m ∧ kuhnVert σ.1 σ.2 k ∈ τ) →
      (∀ k : Fin (n + 1), kuhnVert σ.1 σ.2 k ∈ τ → m ≤ k.val) →
      ∃ π' : Equiv.Perm (Fin n),
        ∃ u₀ ∈ τ, (∀ v ∈ τ, ∀ i, u₀ i ≤ v i) ∧
        τ ⊆ kuhnSet u₀ π' ∧
        Relation.ReflTransGen (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
          σ (u₀, π') := by
    intro m
    induction m with
    | zero =>
      intro ⟨c, π⟩ hsub ⟨k, hk, hmem⟩ _
      have hk0 : k = 0 := Fin.ext hk
      rw [hk0, kuhnVert_zero] at hmem
      refine ⟨π, c, hmem, ?_, hsub, Relation.ReflTransGen.refl⟩
      intro v hv i
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsub hv)
      exact kuhnVert_ge_base c π r i
    | succ m ih =>
      intro σ hsub ⟨k, hk, hmem⟩ hmin
      let σ' := adjMove hn σ 0
      have h0not : kuhnVert σ.1 σ.2 0 ∉ τ := by
        intro h0; have := hmin 0 h0; simp at this
      have hsub' : τ ⊆ kuhnSet σ'.1 σ'.2 := by
        intro v hv
        have hv1 : v ∈ (kuhnSet σ.1 σ.2).erase (kuhnVert σ.1 σ.2 0) :=
          Finset.mem_erase.mpr ⟨fun he => h0not (he ▸ hv), hsub hv⟩
        rw [← adjMove_facet_eq hn σ 0] at hv1
        exact Finset.mem_of_mem_erase hv1
      have hstep : Relation.ReflTransGen
          (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
          σ σ' :=
        Relation.ReflTransGen.single ⟨hsub, hsub', facetAdj_adjMove hn σ 0⟩
      have hshift : ∀ r : Fin n,
          kuhnVert σ'.1 σ'.2 ⟨r.val, by omega⟩ = kuhnVert σ.1 σ.2 ⟨r.val + 1, by omega⟩ := by
        intro r
        have h0eq : (0 : Fin (n + 1)).val = 0 := rfl
        simp only [σ', adjMove, h0eq, ↓reduceDIte]
        exact kuhnVert_adjMove_zero hn σ.1 σ.2 r
      have hex' : ∃ k' : Fin (n + 1), k'.val = m ∧ kuhnVert σ'.1 σ'.2 k' ∈ τ := by
        have hmlt : m < n := by omega
        refine ⟨⟨m, by omega⟩, rfl, ?_⟩
        rw [hshift ⟨m, hmlt⟩]
        have heq : (⟨m + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
        rwa [heq]
      have hmin' : ∀ k' : Fin (n + 1), kuhnVert σ'.1 σ'.2 k' ∈ τ → m ≤ k'.val := by
        intro k' hk'
        by_cases hlt : k'.val < n
        · rw [show k' = ⟨k'.val, by omega⟩ from rfl, hshift ⟨k'.val, hlt⟩] at hk'
          have := hmin ⟨k'.val + 1, by omega⟩ hk'
          simp at this; omega
        · omega
      obtain ⟨π', u₀, hu₀, hle, hsub'', hpath⟩ := ih σ' hsub' hex' hmin'
      exact ⟨π', u₀, hu₀, hle, hsub'', hstep.trans hpath⟩
  intro σ hsub
  let S : Finset ℕ := (Finset.univ.filter (fun k : Fin (n + 1) => kuhnVert σ.1 σ.2 k ∈ τ)).image Fin.val
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hτ
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hsub hv)
    exact ⟨k.val, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩
  let m := S.min' hSne
  have hm_mem : m ∈ S := Finset.min'_mem S hSne
  obtain ⟨k, hk, hkm⟩ := Finset.mem_image.mp hm_mem
  refine haux m σ hsub ⟨k, hkm, (Finset.mem_filter.mp hk).2⟩ ?_
  intro k' hk'
  exact Finset.min'_le S k'.val
    (Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩)
lemma star_same_base_connected {n : ℕ} (hn : 0 < n) (τ : Finset (Lat n)) (u₀ : Lat n)
    (π₁ π₂ : Equiv.Perm (Fin n)) (h₁ : τ ⊆ kuhnSet u₀ π₁) (h₂ : τ ⊆ kuhnSet u₀ π₂) :
    Relation.ReflTransGen
      (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
      (u₀, π₁) (u₀, π₂) := by
  classical
  let invSet (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 < p.2 ∧ π₂.symm (π p.2) < π₂.symm (π p.1))
  have hmain : ∀ M : ℕ, ∀ π : Equiv.Perm (Fin n),
      τ ⊆ kuhnSet u₀ π → (invSet π).card = M →
      Relation.ReflTransGen
        (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
        (u₀, π) (u₀, π₂) := by
    intro M
    induction M with
    | zero =>
      intro π _ hcard
      have hemp : invSet π = ∅ := Finset.card_eq_zero.mp hcard
      have hmono : StrictMono (fun j : Fin n => π₂.symm (π j)) := by
        intro a b hab
        by_contra hge
        have hlt : π₂.symm (π b) < π₂.symm (π a) :=
          lt_of_le_of_ne (not_lt.mp hge) (fun he => hab.ne (π.injective (π₂.symm.injective he.symm)))
        have hmem : (a, b) ∈ invSet π :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have hid : ∀ j : Fin n, π₂.symm (π j) = j := by
        have hge_id : ∀ j : Fin n, j.val ≤ (π₂.symm (π j)).val := by
          have haux_j : ∀ m : ℕ, ∀ (hm : m < n), m ≤ (π₂.symm (π ⟨m, hm⟩)).val := by
            intro m
            induction m with
            | zero => intro _; exact Nat.zero_le _
            | succ m ihm =>
              intro hm
              have h1 := ihm (by omega)
              have hlt : π₂.symm (π ⟨m, by omega⟩) < π₂.symm (π ⟨m + 1, hm⟩) :=
                hmono (by change m < m + 1; omega)
              change (π₂.symm (π ⟨m, by omega⟩)).val < (π₂.symm (π ⟨m + 1, hm⟩)).val at hlt
              omega
          intro j; exact haux_j j.val j.isLt
        have hle_id : ∀ j : Fin n, (π₂.symm (π j)).val ≤ j.val := by
          intro j
          by_contra hgt
          have hsum : ∑ i : Fin n, (π₂.symm (π i)).val = ∑ i : Fin n, i.val :=
            Equiv.sum_comp (π.trans π₂.symm) Fin.val
          have hlt_sum : ∑ i : Fin n, i.val < ∑ i : Fin n, (π₂.symm (π i)).val :=
            Finset.sum_lt_sum (fun i _ => hge_id i) ⟨j, Finset.mem_univ _, not_le.mp hgt⟩
          omega
        intro j; exact Fin.ext (le_antisymm (hle_id j) (hge_id j))
      have heq : π = π₂ := by
        ext j; exact congrArg Fin.val (by simpa using congrArg π₂ (hid j))
      rw [heq]
    | succ M ih =>
      intro π hsub hcard
      have hadj_inv : ∃ j : Fin n, ∃ hj : j.val + 1 < n,
          π₂.symm (π ⟨j.val + 1, hj⟩) < π₂.symm (π j) := by
        by_contra hall
        push Not at hall
        have hmono : ∀ a b : Fin n, a ≤ b → π₂.symm (π a) ≤ π₂.symm (π b) := by
          intro a b hab
          have hdiff : ∀ d : ℕ, ∀ a : Fin n, ∀ h : a.val + d < n,
              π₂.symm (π a) ≤ π₂.symm (π ⟨a.val + d, h⟩) := by
            intro d
            induction d with
            | zero => intro a _; exact le_rfl
            | succ d ihd =>
              intro a h
              have h1 := ihd a (by omega)
              have h2 := hall ⟨a.val + d, by omega⟩ (by change a.val + d + 1 < n; omega)
              have heq : (⟨(⟨a.val + d, by omega⟩ : Fin n).val + 1, by change a.val + d + 1 < n; omega⟩ : Fin n) =
                  ⟨a.val + (d + 1), h⟩ := Fin.ext (by change a.val + d + 1 = a.val + (d + 1); omega)
              rw [heq] at h2
              exact h1.trans h2
          have hd := hdiff (b.val - a.val) a (by omega)
          have heqb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b :=
            Fin.ext (by change a.val + (b.val - a.val) = b.val; have : a.val ≤ b.val := hab; omega)
          rwa [heqb] at hd
        have hne : (invSet π).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨⟨a, b⟩, hab⟩ := hne
        obtain ⟨_, hlt1, hlt2⟩ := Finset.mem_filter.mp hab
        exact (not_le_of_gt hlt2) (hmono a b hlt1.le)
      obtain ⟨j, hj, hinv⟩ := hadj_inv
      let k : Fin (n + 1) := ⟨j.val + 1, by omega⟩
      have hknot : kuhnVert u₀ π k ∉ τ := by
        intro hmem
        have hmem2 : kuhnVert u₀ π k ∈ kuhnSet u₀ π₂ := h₂ hmem
        have heq2 : kuhnVert u₀ π k = kuhnVert u₀ π₂ k :=
          kuhnVert_eq_of_height u₀ π₂ hmem2 k (kuhnVert_height u₀ π k)
        have ha := congrFun heq2 (π j)
        have hb := congrFun heq2 (π ⟨j.val + 1, hj⟩)
        simp only [kuhnVert, Equiv.symm_apply_apply, k] at ha hb
        rw [if_pos (Nat.lt_succ_self j.val)] at ha
        rw [if_neg (lt_irrefl _)] at hb
        have h1 : (π₂.symm (π j)).val < j.val + 1 := by
          by_contra hl; rw [if_neg hl] at ha; omega
        have h2 : ¬ (π₂.symm (π ⟨j.val + 1, hj⟩)).val < j.val + 1 := by
          intro hl; rw [if_pos hl] at hb; omega
        have hinv' : (π₂.symm (π ⟨j.val + 1, hj⟩)).val < (π₂.symm (π j)).val := hinv
        omega
      let σ' := adjMove hn (u₀, π) k
      have hk0 : k.val ≠ 0 := by simp [k]
      have hkn : k.val ≠ n := by simp [k]; omega
      let j1 : Fin n := ⟨j.val, j.isLt⟩
      let j2 : Fin n := ⟨j.val + 1, hj⟩
      let sw := Equiv.swap j1 j2
      have hσ' : σ' = (u₀, π * sw) := by
        simp only [σ', adjMove, hk0, hkn, ↓reduceDIte, Prod.mk.injEq, true_and]
        congr 1
      have hsub' : τ ⊆ kuhnSet u₀ (π * sw) := by
        intro v hv
        have hv1 : v ∈ (kuhnSet u₀ π).erase (kuhnVert u₀ π k) :=
          Finset.mem_erase.mpr ⟨fun he => hknot (he ▸ hv), hsub hv⟩
        rw [← adjMove_facet_eq hn (u₀, π) k] at hv1
        change v ∈ (kuhnSet σ'.1 σ'.2).erase (kuhnVert σ'.1 σ'.2 (adjOpp k)) at hv1
        rw [hσ'] at hv1
        exact Finset.mem_of_mem_erase hv1
      have hstep : Relation.ReflTransGen
          (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
          (u₀, π) (u₀, π * sw) := by
        rw [← hσ']
        exact Relation.ReflTransGen.single ⟨hsub, hσ' ▸ hsub', facetAdj_adjMove hn (u₀, π) k⟩
      have hcard' : (invSet (π * sw)).card = M := by
        let φ : Fin n × Fin n → Fin n × Fin n := fun p => (sw p.1, sw p.2)
        have hbij : invSet (π * sw) = ((invSet π).erase (j1, j2)).image φ := by
          ext ⟨a, b⟩
          have hmemL : (a, b) ∈ invSet (π * sw) ↔
              a < b ∧ π₂.symm (π (sw b)) < π₂.symm (π (sw a)) := by
            dsimp only [invSet]
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply]
          have hmemR : (a, b) ∈ ((invSet π).erase (j1, j2)).image φ ↔
              ∃ x y : Fin n, ((x, y) ≠ (j1, j2) ∧ x < y ∧ π₂.symm (π y) < π₂.symm (π x)) ∧
                sw x = a ∧ sw y = b := by
            dsimp only [invSet, φ]
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
              Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
          rw [hmemL, hmemR]
          have hsw_inv : ∀ x, sw (sw x) = x := fun x => Equiv.swap_apply_self j1 j2 x
          have hord : ∀ x y : Fin n, x < y → (x = j1 ∧ y = j2) ∨ sw x < sw y := by
            intro x y hxy
            by_cases hx1 : x = j1
            · subst hx1
              by_cases hy2 : y = j2
              · left; exact ⟨rfl, hy2⟩
              · right; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hxy) hy2]
                change j2.val < y.val; have : j1.val < y.val := hxy; have : y.val ≠ j2.val := fun h => hy2 (Fin.ext h)
                simp [j1, j2] at *; omega
            · by_cases hx2 : x = j2
              · subst hx2
                right; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; exact not_lt_of_gt hxy (by change j1.val < j2.val; simp [j1, j2])) (ne_of_gt hxy)]
                change j1.val < y.val; have : j2.val < y.val := hxy; simp [j1, j2] at *; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
                by_cases hy1 : y = j1
                · subst hy1; right; rw [Equiv.swap_apply_left]
                  change x.val < j2.val; have : x.val < j1.val := hxy; simp [j1, j2] at *; omega
                · by_cases hy2 : y = j2
                  · subst hy2; right; rw [Equiv.swap_apply_right]
                    change x.val < j1.val; have : x.val < j2.val := hxy; have : x.val ≠ j1.val := fun h => hx1 (Fin.ext h)
                    simp [j1, j2] at *; omega
                  · right; rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hxy
          constructor
          · rintro ⟨hab, hlt⟩
            refine ⟨sw a, sw b, ⟨?_, ?_, ?_⟩, hsw_inv a, hsw_inv b⟩
            · intro he
              have ha : sw a = j1 := congrArg Prod.fst he
              have hb : sw b = j2 := congrArg Prod.snd he
              have ha' : a = j2 := by rw [← hsw_inv a, ha]; exact Equiv.swap_apply_left j1 j2
              have hb' : b = j1 := by rw [← hsw_inv b, hb]; exact Equiv.swap_apply_right j1 j2
              subst ha' hb'
              have : j2.val < j1.val := hab; simp [j1, j2] at this
            · rcases hord a b hab with ⟨rfl, rfl⟩ | hlt'
              · exfalso
                rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
                exact (not_lt_of_gt hinv) hlt
              · exact hlt'
            · exact hlt
          · rintro ⟨x, y, ⟨hne, hxy, hlt⟩, rfl, rfl⟩
            refine ⟨?_, by simp [hsw_inv, hlt]⟩
            rcases hord x y hxy with ⟨rfl, rfl⟩ | hlt'
            · exact absurd rfl hne
            · exact hlt'
        have hinj : Function.Injective φ := fun p q h => by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          exact Prod.ext (sw.injective h1) (sw.injective h2)
        have hmem_pair : (j1, j2) ∈ invSet π :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j1.val < j2.val; simp [j1, j2], hinv⟩
        rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hmem_pair, hcard]
        omega
      exact hstep.trans (ih (π * sw) hsub' hcard')
  exact hmain (invSet π₁).card π₁ h₁ rfl
lemma star_facet_connected {n : ℕ} (hn : 0 < n) (τ : Finset (Lat n)) (hτ : τ.Nonempty)
    (σ₁ σ₂ : KuhnIdx n) (h₁ : τ ⊆ kuhnSet σ₁.1 σ₁.2) (h₂ : τ ⊆ kuhnSet σ₂.1 σ₂.2) :
    Relation.ReflTransGen
      (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
      σ₁ σ₂ := by
  obtain ⟨π₁', u₁, hu₁, hle₁, hsub₁', hp₁⟩ := star_shift_to_min hn τ hτ σ₁ h₁
  obtain ⟨π₂', u₂, hu₂, hle₂, hsub₂', hp₂⟩ := star_shift_to_min hn τ hτ σ₂ h₂
  have hu : u₁ = u₂ := by
    funext i; exact le_antisymm (hle₁ u₂ hu₂ i) (hle₂ u₁ hu₁ i)
  subst hu
  have hmid := star_same_base_connected hn τ u₁ π₁' π₂' hsub₁' hsub₂'
  have hp₂_symm : Relation.ReflTransGen
      (fun a b : KuhnIdx n => τ ⊆ kuhnSet a.1 a.2 ∧ τ ⊆ kuhnSet b.1 b.2 ∧ FacetAdj a b)
      (u₁, π₂') σ₂ := by
    have hsymm : ∀ a b : KuhnIdx n,
        Relation.ReflTransGen
          (fun x y : KuhnIdx n => τ ⊆ kuhnSet x.1 x.2 ∧ τ ⊆ kuhnSet y.1 y.2 ∧ FacetAdj x y) a b →
        Relation.ReflTransGen
          (fun x y : KuhnIdx n => τ ⊆ kuhnSet x.1 x.2 ∧ τ ⊆ kuhnSet y.1 y.2 ∧ FacetAdj x y) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.head ?_ ih
        refine ⟨hstep.2.1, hstep.1, ?_⟩
        unfold FacetAdj at *; rw [Finset.inter_comm]; exact hstep.2.2
    exact hsymm σ₂ (u₁, π₂') hp₂
  exact hp₁.trans (hmid.trans hp₂_symm)
lemma exists_spanning_order {α : Type*} [DecidableEq α] (R : α → α → Prop)
    (S : Finset α) (hSne : S.Nonempty)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ R x y) a b) :
    ∃ L : List α, L.Nodup ∧ L.toFinset = S ∧ L ≠ [] ∧
      ∀ (j : ℕ) (hj : j < L.length), 0 < j →
        ∃ (p : ℕ) (hp : p < j), R (L[p]'(hp.trans hj)) (L[j]'hj) := by
  classical
  have hgrow : ∀ k : ℕ, k ≤ S.card → 1 ≤ k →
      ∃ L : List α, L.Nodup ∧ L.length = k ∧ L.toFinset ⊆ S ∧
        ∀ (j : ℕ) (hj : j < L.length), 0 < j →
          ∃ (p : ℕ) (hp : p < j), R (L[p]'(hp.trans hj)) (L[j]'hj) := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hle _
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨a, ha⟩ := hSne
        refine ⟨[a], List.nodup_singleton a, rfl, by simp [ha], fun j hj hpos => by simp at hj; omega⟩
      · obtain ⟨L, hnd, hlen, hsub, htree⟩ := ih (by omega) (by omega)
        have hssub : L.toFinset ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => by
            have := congrArg Finset.card he
            rw [List.toFinset_card_of_nodup hnd, hlen] at this; omega⟩
        obtain ⟨b, hbS, hbL⟩ := Finset.exists_of_ssubset hssub
        have hLne : L ≠ [] := by intro h; simp [h] at hlen; omega
        let a := L[0]'(by omega)
        have haL : a ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hpath := hconn a (hsub haL) b hbS
        have hcross : ∀ x y : α,
            Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ R u v) x y →
            x ∈ L.toFinset → y ∉ L.toFinset →
            ∃ u ∈ L.toFinset, ∃ v ∈ S, v ∉ L.toFinset ∧ R u v := by
          intro x y hp
          induction hp with
          | refl => intro hx hnx; exact absurd hx hnx
          | @tail y' z _ hstep ihp =>
            intro hx hnz
            by_cases hy' : y' ∈ L.toFinset
            · exact ⟨y', hy', z, hstep.2.1, hnz, hstep.2.2⟩
            · exact ihp hx hy'
        obtain ⟨u, huL, v, hvS, hvL, huv⟩ := hcross a b hpath haL hbL
        have hu_mem : u ∈ L := List.mem_toFinset.mp huL
        obtain ⟨p, hp, hup⟩ := List.getElem_of_mem hu_mem
        have hv_not : v ∉ L := fun h => hvL (List.mem_toFinset.mpr h)
        refine ⟨L ++ [v], ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton v, fun x hx y hy he => by
            simp at hy; subst hy; exact hv_not (he ▸ hx)⟩
        · simp [hlen]
        · intro x hx
          simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hsub (List.mem_toFinset.mpr hx)
          · exact hvS
        · intro j hj hpos
          by_cases hlt : j < L.length
          · obtain ⟨p', hp', hr⟩ := htree j hlt hpos
            refine ⟨p', hp', ?_⟩
            simp only [List.getElem_append_left (hp'.trans hlt), List.getElem_append_left hlt]
            exact hr
          · have hjeq : j = L.length := by simp at hj; omega
            refine ⟨p, by omega, ?_⟩
            simp only [List.getElem_append_left hp, hjeq, List.getElem_append_right le_rfl,
              Nat.sub_self, List.getElem_singleton]
            rwa [hup]
  obtain ⟨L, hnd, hlen, hsub, htree⟩ := hgrow S.card le_rfl (Finset.card_pos.mpr hSne)
  refine ⟨L, hnd, ?_, ?_, htree⟩
  · exact Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hnd, hlen])
  · intro h; simp [h] at hlen; exact (Finset.card_pos.mpr hSne).ne' hlen.symm
noncomputable def collapseStep {V : Type*} [DecidableEq V] (F : Finset V) (hF : F.Nonempty)
    (a : V) (lam : V → ℝ) : V → ℝ :=
  let m := F.inf' hF lam
  fun v => if v ∈ F then lam v - m else if v = a then lam a + (F.card : ℝ) * m else lam v
lemma continuous_collapseStep {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (a : V) : Continuous (collapseStep F hF a) := by
  have hm : Continuous (fun lam : V → ℝ => F.inf' hF lam) := by
    induction F using Finset.induction_on with
    | empty => exact absurd hF Finset.not_nonempty_empty
    | @insert x t hxt ih =>
      by_cases ht : t.Nonempty
      · have heq : (fun lam : V → ℝ => (insert x t).inf' hF lam) =
            fun lam => min (lam x) (t.inf' ht lam) := by
          funext lam; exact Finset.inf'_insert ht lam
        rw [heq]
        exact (continuous_apply x).min (ih ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        simpa using continuous_apply x
  rw [continuous_pi_iff]
  intro v
  unfold collapseStep
  split_ifs
  · exact (continuous_apply v).sub hm
  · exact (continuous_apply a).add (continuous_const.mul hm)
  · exact continuous_apply v
lemma collapseStep_mem_Delta {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (a : V) (ha : a ∉ F) {lam : V → ℝ} (hlam : lam ∈ Delta V) :
    collapseStep F hF a lam ∈ Delta V := by
  let m := F.inf' hF lam
  have hm_nonneg : 0 ≤ m := (Finset.le_inf'_iff hF lam).mpr (fun v _ => hlam.1 v)
  refine ⟨fun v => ?_, ?_⟩
  · unfold collapseStep
    split_ifs with hv hva
    · have := Finset.inf'_le lam hv; linarith
    · have := hlam.1 a; positivity
    · exact hlam.1 v
  · have hsum_F : ∑ v ∈ F, collapseStep F hF a lam v = (∑ v ∈ F, lam v) - (F.card : ℝ) * m := by
      have h1 : ∑ v ∈ F, collapseStep F hF a lam v = ∑ v ∈ F, (lam v - m) :=
        Finset.sum_congr rfl fun v hv => by simp [collapseStep, hv, m]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_compl : ∑ v ∈ Finset.univ \ F, collapseStep F hF a lam v =
        (∑ v ∈ Finset.univ \ F, lam v) + (F.card : ℝ) * m := by
      have ha_mem : a ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
      rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ lam ha_mem]
      have ha_val : collapseStep F hF a lam a = lam a + (F.card : ℝ) * m := by
        simp [collapseStep, ha, m]
      have hrest : ∑ v ∈ (Finset.univ \ F).erase a, collapseStep F hF a lam v =
          ∑ v ∈ (Finset.univ \ F).erase a, lam v :=
        Finset.sum_congr rfl fun v hv => by
          have h1 := Finset.mem_erase.mp hv
          have h2 := (Finset.mem_sdiff.mp h1.2).2
          simp [collapseStep, h2, h1.1]
      rw [ha_val, hrest]; ring
    have hpart : ∑ v : V, collapseStep F hF a lam v =
        (∑ v ∈ F, collapseStep F hF a lam v) + ∑ v ∈ Finset.univ \ F, collapseStep F hF a lam v := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ F)]
    have hpart0 : ∑ v : V, lam v = (∑ v ∈ F, lam v) + ∑ v ∈ Finset.univ \ F, lam v := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ F)]
    rw [hpart, hsum_F, hsum_compl]
    linarith [hlam.2]
lemma collapseStep_eq_self_of_not_subset {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (a : V) {lam : V → ℝ} (hlam : lam ∈ Delta V)
    (hnot : ¬ F ⊆ bSupp lam) :
    collapseStep F hF a lam = lam := by
  have hm0 : F.inf' hF lam = 0 := by
    rw [Finset.not_subset] at hnot
    obtain ⟨v, hvF, hv0⟩ := hnot
    simp only [bSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv0
    have hle : F.inf' hF lam ≤ 0 := (Finset.inf'_le lam hvF).trans hv0
    have hge : 0 ≤ F.inf' hF lam := (Finset.le_inf'_iff hF lam).mpr (fun w _ => hlam.1 w)
    linarith
  funext v; unfold collapseStep
  split_ifs with h1 h2
  · simp [hm0]
  · subst h2; simp [hm0]
  · rfl
lemma collapseStep_supp_horn {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (a : V) {lam : V → ℝ}
    (hsub : bSupp lam ⊆ insert a F) :
    bSupp (collapseStep F hF a lam) ⊆ insert a F ∧ ¬ F ⊆ bSupp (collapseStep F hF a lam) := by
  let m := F.inf' hF lam
  constructor
  · intro v hv
    simp only [bSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hnot
    have hvF : v ∉ F := fun h => hnot (Finset.mem_insert_of_mem h)
    have hva : v ≠ a := fun h => hnot (h ▸ Finset.mem_insert_self a F)
    have hval : collapseStep F hF a lam v = lam v := by simp [collapseStep, hvF, hva]
    rw [hval] at hv
    exact hnot (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  · intro hFsub
    obtain ⟨v, hvF, hvm⟩ := Finset.exists_mem_eq_inf' hF lam
    have hvpos := (Finset.mem_filter.mp (hFsub hvF)).2
    have hval : collapseStep F hF a lam v = 0 := by simp [collapseStep, hvF, ← hvm]
    linarith
def deltaPt {W : Type*} [DecidableEq W] (p : W) : W → ℝ :=
  fun w => if w = p then 1 else 0
lemma deltaPt_mem_Delta {W : Type*} [Fintype W] [DecidableEq W] (p : W) :
    deltaPt p ∈ Delta W := by
  refine ⟨fun w => by unfold deltaPt; split_ifs <;> norm_num, ?_⟩
  simp [deltaPt]
noncomputable def oneSimpExt {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (A : Set (V → ℝ)) (τ : Finset V) (hτ : τ.Nonempty) (P : W)
    (g : (V → ℝ) → (W → ℝ)) (lam : V → ℝ) : W → ℝ :=
  letI := Classical.decPred (· ∈ A)
  if lam ∈ A then g lam
  else
    let μ := τ.inf' hτ lam
    let m := (τ.card : ℝ) * μ
    if m = 1 then deltaPt P
    else
      let lam' : V → ℝ := fun v => if v ∈ τ then (lam v - μ) / (1 - m) else 0
      fun w => m * deltaPt P w + (1 - m) * g lam' w
lemma oneSimpExt_eq_on_A {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {A : Set (V → ℝ)} {τ : Finset V} {hτ : τ.Nonempty} {P : W}
    {g : (V → ℝ) → (W → ℝ)} {lam : V → ℝ} (hlam : lam ∈ A) :
    oneSimpExt A τ hτ P g lam = g lam := by
  classical
  unfold oneSimpExt
  rw [if_pos hlam]
lemma projBdry_mem {V : Type*} [Fintype V] [DecidableEq V]
    {τ : Finset V} (hτ : τ.Nonempty) {lam : V → ℝ} (hlam : lam ∈ geomSimp τ)
    (hm : (τ.card : ℝ) * τ.inf' hτ lam < 1) :
    (fun v => if v ∈ τ then (lam v - τ.inf' hτ lam) / (1 - (τ.card : ℝ) * τ.inf' hτ lam) else 0) ∈
      geomBdry τ := by
  let μ := τ.inf' hτ lam
  let m := (τ.card : ℝ) * μ
  have h1m : 0 < 1 - m := by linarith
  have hDelta : (fun v => if v ∈ τ then (lam v - μ) / (1 - m) else 0) ∈ Delta V := by
    refine ⟨fun v => ?_, ?_⟩
    · dsimp only
      split_ifs with hv
      · exact div_nonneg (sub_nonneg.mpr (Finset.inf'_le lam hv)) h1m.le
      · exact le_rfl
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : Finset.univ.filter (· ∈ τ) = τ := by ext v; simp
      rw [hfilt, ← Finset.sum_div, Finset.sum_sub_distrib, sum_over_geomSimp hlam,
        Finset.sum_const, nsmul_eq_mul]
      exact div_self h1m.ne'
  refine ⟨⟨hDelta, fun v hv => by simp [hv]⟩, ?_⟩
  obtain ⟨v₀, hv₀, hv₀eq⟩ := Finset.exists_mem_eq_inf' hτ lam
  exact ⟨v₀, hv₀, by simp [hv₀, ← hv₀eq]⟩
lemma inf'_mul_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {τ : Finset V} (hτ : τ.Nonempty) {lam : V → ℝ} (hlam : lam ∈ geomSimp τ) :
    0 ≤ (τ.card : ℝ) * τ.inf' hτ lam ∧ (τ.card : ℝ) * τ.inf' hτ lam ≤ 1 := by
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) ((Finset.le_inf'_iff hτ lam).mpr fun v _ => hlam.1.1 v)
  · calc (τ.card : ℝ) * τ.inf' hτ lam
        = ∑ _v ∈ τ, τ.inf' hτ lam := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ τ, lam v := Finset.sum_le_sum fun v hv => Finset.inf'_le lam hv
      _ = 1 := sum_over_geomSimp hlam
lemma oneSimpExt_maps_into {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Set (V → ℝ)} {τ : Finset V} (hτ : τ.Nonempty) {P : W}
    {C : Set (W → ℝ)} (hP : deltaPt P ∈ C)
    (hcone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun w => t * deltaPt P w + (1 - t) * y w) ∈ C)
    {g : (V → ℝ) → (W → ℝ)} (hg : ∀ x ∈ geomBdry τ, g x ∈ C)
    {lam : V → ℝ} (hlam : lam ∈ geomSimp τ) (hA : lam ∈ A → g lam ∈ C) :
    oneSimpExt A τ hτ P g lam ∈ C := by
  classical
  unfold oneSimpExt
  by_cases h1 : lam ∈ A
  · rw [if_pos h1]; exact hA h1
  · rw [if_neg h1]
    dsimp only
    by_cases h2 : (τ.card : ℝ) * τ.inf' hτ lam = 1
    · rw [if_pos h2]; exact hP
    · rw [if_neg h2]
      have hm := inf'_mul_card_le_one hτ hlam
      have hmlt : (τ.card : ℝ) * τ.inf' hτ lam < 1 := lt_of_le_of_ne hm.2 h2
      have hproj := projBdry_mem hτ hlam hmlt
      exact hcone _ (hg _ hproj) _ hm.1 hm.2
lemma continuousOn_oneSimpExt {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Set (V → ℝ)} (hAclosed : IsClosed A)
    {τ : Finset V} (hτ : τ.Nonempty) {P : W}
    {g : (V → ℝ) → (W → ℝ)} (hg : ContinuousOn g A)
    (hgDelta : ∀ x ∈ geomBdry τ, g x ∈ Delta W)
    (hbdry : geomBdry τ ⊆ A)
    (hinter : A ∩ geomSimp τ ⊆ geomBdry τ) :
    ContinuousOn (oneSimpExt A τ hτ P g) (A ∪ geomSimp τ) := by
  classical
  let F : (V → ℝ) → (W → ℝ) := fun lam =>
    let μ := τ.inf' hτ lam
    let m := (τ.card : ℝ) * μ
    if m = 1 then deltaPt P
    else
      let lam' : V → ℝ := fun v => if v ∈ τ then (lam v - μ) / (1 - m) else 0
      fun w => m * deltaPt P w + (1 - m) * g lam' w
  have hF_eq : ∀ lam ∈ geomSimp τ, oneSimpExt A τ hτ P g lam = F lam := by
    intro lam hlam
    unfold oneSimpExt
    by_cases hmem : lam ∈ A
    · rw [if_pos hmem]
      have hbd : lam ∈ geomBdry τ := hinter ⟨hmem, hlam⟩
      obtain ⟨_, v₀, hv₀, hv₀eq⟩ := hbd
      have hμ0 : τ.inf' hτ lam = 0 := by
        apply le_antisymm
        · exact (Finset.inf'_le lam hv₀).trans hv₀eq.le
        · exact (Finset.le_inf'_iff hτ lam).mpr fun v _ => hlam.1.1 v
      have hm0 : (τ.card : ℝ) * τ.inf' hτ lam = 0 := by rw [hμ0, mul_zero]
      have hproj_eq : (fun v => if v ∈ τ then (lam v - τ.inf' hτ lam) /
          (1 - (τ.card : ℝ) * τ.inf' hτ lam) else 0) = lam := by
        funext v; rw [hμ0, mul_zero, sub_zero, sub_zero, div_one]
        split_ifs with hv
        · rfl
        · exact (hlam.2 v hv).symm
      dsimp only [F]
      rw [if_neg (by rw [hm0]; norm_num)]
      funext w
      rw [hproj_eq, hm0, zero_mul, zero_add, sub_zero, one_mul]
    · rw [if_neg hmem]
  have hcont_m : Continuous (fun lam : V → ℝ => (τ.card : ℝ) * τ.inf' hτ lam) :=
    continuous_const.mul
      (continuous_finset_inf' τ hτ (fun v (lam : V → ℝ) => lam v) (fun v _ => continuous_apply v))
  have hF_cont : ContinuousOn F (geomSimp τ) := by
    intro lam hlam
    have hm_bnds := inf'_mul_card_le_one hτ hlam
    by_cases hm1 : (τ.card : ℝ) * τ.inf' hτ lam = 1
    · 
      rw [ContinuousWithinAt, tendsto_pi_nhds]
      intro w
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hFl : F lam w = deltaPt P w := by dsimp only [F]; rw [if_pos hm1]
      rw [hFl]
      have hm_tend : Tendsto (fun y : V → ℝ => (τ.card : ℝ) * τ.inf' hτ y)
          (𝓝[geomSimp τ] lam) (𝓝 1) :=
        hm1 ▸ hcont_m.continuousWithinAt
      have h1m_tend : Tendsto (fun y : V → ℝ => 1 - (τ.card : ℝ) * τ.inf' hτ y)
          (𝓝[geomSimp τ] lam) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm_tend
      have hev1 : ∀ᶠ y in 𝓝[geomSimp τ] lam, |1 - (τ.card : ℝ) * τ.inf' hτ y| < ε / 2 := by
        have := Metric.tendsto_nhds.mp h1m_tend (ε / 2) (by positivity)
        simpa [Real.dist_eq] using this
      filter_upwards [hev1, self_mem_nhdsWithin] with y hy_small hy_mem
      have hym := inf'_mul_card_le_one hτ hy_mem
      rw [Real.dist_eq]
      dsimp only [F]
      by_cases hmy1 : (τ.card : ℝ) * τ.inf' hτ y = 1
      · rw [if_pos hmy1, sub_self, abs_zero]; exact hε
      · rw [if_neg hmy1]
        let y' : V → ℝ := fun v =>
          if v ∈ τ then (y v - τ.inf' hτ y) / (1 - (τ.card : ℝ) * τ.inf' hτ y) else 0
        have hproj : y' ∈ geomBdry τ := projBdry_mem hτ hy_mem (lt_of_le_of_ne hym.2 hmy1)
        have hgy : g y' ∈ Delta W := hgDelta y' hproj
        have hgy_le1 : g y' w ≤ 1 := by
          calc g y' w ≤ ∑ w' : W, g y' w' :=
                Finset.single_le_sum (fun w' _ => hgy.1 w') (Finset.mem_univ w)
            _ = 1 := hgy.2
        have hgy_nn : 0 ≤ g y' w := hgy.1 w
        have hP_le1 : deltaPt P w ≤ 1 := by unfold deltaPt; split_ifs <;> norm_num
        have hP_nn : 0 ≤ deltaPt P w := by unfold deltaPt; split_ifs <;> norm_num
        have hdiff_le : |g y' w - deltaPt P w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hsub_eq :
            ((τ.card : ℝ) * τ.inf' hτ y * deltaPt P w +
              (1 - (τ.card : ℝ) * τ.inf' hτ y) * g y' w) - deltaPt P w =
            (1 - (τ.card : ℝ) * τ.inf' hτ y) * (g y' w - deltaPt P w) := by ring
        change |((τ.card : ℝ) * τ.inf' hτ y * deltaPt P w +
              (1 - (τ.card : ℝ) * τ.inf' hτ y) * g y' w) - deltaPt P w| < ε
        rw [hsub_eq, abs_mul]
        have h1m_nn : 0 ≤ 1 - (τ.card : ℝ) * τ.inf' hτ y := by linarith
        have h1m_lt : 1 - (τ.card : ℝ) * τ.inf' hτ y < ε / 2 := by
          rwa [abs_of_nonneg h1m_nn] at hy_small
        calc |1 - (τ.card : ℝ) * τ.inf' hτ y| * |g y' w - deltaPt P w|
            ≤ |1 - (τ.card : ℝ) * τ.inf' hτ y| * 1 :=
              mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
          _ = 1 - (τ.card : ℝ) * τ.inf' hτ y := by rw [mul_one, abs_of_nonneg h1m_nn]
          _ < ε / 2 := h1m_lt
          _ < ε := by linarith
    · 
      have hmlt : (τ.card : ℝ) * τ.inf' hτ lam < 1 := lt_of_le_of_ne hm_bnds.2 hm1
      let proj : (V → ℝ) → (V → ℝ) := fun y v =>
        if v ∈ τ then (y v - τ.inf' hτ y) / (1 - (τ.card : ℝ) * τ.inf' hτ y) else 0
      let F₀ : (V → ℝ) → (W → ℝ) := fun y w =>
        (τ.card : ℝ) * τ.inf' hτ y * deltaPt P w +
        (1 - (τ.card : ℝ) * τ.inf' hτ y) * g (proj y) w
      have hopen : IsOpen {y : V → ℝ | (τ.card : ℝ) * τ.inf' hτ y < 1} :=
        isOpen_lt hcont_m continuous_const
      have hev_lt : ∀ᶠ y in 𝓝[geomSimp τ] lam, (τ.card : ℝ) * τ.inf' hτ y < 1 :=
        nhdsWithin_le_nhds (hopen.mem_nhds hmlt)
      have hev_eq : F =ᶠ[𝓝[geomSimp τ] lam] F₀ := by
        filter_upwards [hev_lt] with y hy
        dsimp only [F, F₀, proj]
        rw [if_neg hy.ne]
      have hF_lam : F lam = F₀ lam := by dsimp only [F, F₀, proj]; rw [if_neg hmlt.ne]
      rw [ContinuousWithinAt, hF_lam]
      refine Tendsto.congr' (hev_eq.symm) ?_
      have hproj_cont : ContinuousAt proj lam := by
        rw [continuousAt_pi]
        intro v
        dsimp only [proj]
        split_ifs
        · refine ContinuousAt.div ?_ ?_ (by linarith)
          · exact (continuous_apply v).continuousAt.sub
              (continuous_finset_inf' τ hτ (fun u (y : V → ℝ) => y u)
                (fun u _ => continuous_apply u)).continuousAt
          · exact continuousAt_const.sub hcont_m.continuousAt
        · exact continuousAt_const
      have hproj_maps : ∀ᶠ y in 𝓝[geomSimp τ] lam, proj y ∈ A := by
        filter_upwards [hev_lt, self_mem_nhdsWithin] with y hylt hy_mem
        exact hbdry (projBdry_mem hτ hy_mem hylt)
      have hproj_lam_A : proj lam ∈ A := hbdry (projBdry_mem hτ hlam hmlt)
      have hg_comp : Tendsto (fun y => g (proj y)) (𝓝[geomSimp τ] lam) (𝓝 (g (proj lam))) := by
        have h1 : Tendsto proj (𝓝[geomSimp τ] lam) (𝓝[A] (proj lam)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within proj
            (hproj_cont.tendsto.mono_left nhdsWithin_le_nhds) hproj_maps
        exact (hg (proj lam) hproj_lam_A).tendsto.comp h1
      rw [tendsto_pi_nhds]
      intro w
      have hm_t : Tendsto (fun y => (τ.card : ℝ) * τ.inf' hτ y) (𝓝[geomSimp τ] lam)
          (𝓝 ((τ.card : ℝ) * τ.inf' hτ lam)) := hcont_m.continuousWithinAt
      have hg_w : Tendsto (fun y => g (proj y) w) (𝓝[geomSimp τ] lam) (𝓝 (g (proj lam) w)) :=
        (continuous_apply w).continuousAt.tendsto.comp hg_comp
      exact (hm_t.mul tendsto_const_nhds).add ((tendsto_const_nhds.sub hm_t).mul hg_w)
  have hOnA : ContinuousOn (oneSimpExt A τ hτ P g) A :=
    hg.congr (fun x hx => oneSimpExt_eq_on_A hx)
  have hOnT : ContinuousOn (oneSimpExt A τ hτ P g) (geomSimp τ) :=
    hF_cont.congr hF_eq
  exact hOnA.union_of_isClosed hOnT hAclosed (isClosed_geomSimp τ)
def geomReal {V : Type*} [Fintype V] (K : Finset (Finset V)) : Set (V → ℝ) :=
  ⋃ τ ∈ K, geomSimp τ
lemma isClosed_geomReal {V : Type*} [Fintype V] (K : Finset (Finset V)) :
    IsClosed (geomReal K) :=
  K.finite_toSet.isClosed_biUnion fun τ _ => isClosed_geomSimp τ
lemma mem_geomReal_iff {V : Type*} [Fintype V] [DecidableEq V]
    {K : Finset (Finset V)} {lam : V → ℝ} (hlam : lam ∈ Delta V) :
    lam ∈ geomReal K ↔ ∃ τ ∈ K, bSupp lam ⊆ τ := by
  simp only [geomReal, mem_iUnion, exists_prop]
  exact exists_congr fun τ => and_congr_right fun _ => mem_geomSimp_iff_bSupp hlam
theorem extend_list_into_cone {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (K₀ : Finset (Finset V)) (hK₀down : ∀ s ∈ K₀, ∀ η, η.Nonempty → η ⊆ s → η ∈ K₀) (P : W)
    (C : Set (W → ℝ)) (hCDelta : C ⊆ Delta W) (hP : deltaPt P ∈ C)
    (hcone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun w => t * deltaPt P w + (1 - t) * y w) ∈ C)
    (g₀ : (V → ℝ) → (W → ℝ)) (hg₀ : ContinuousOn g₀ (geomReal K₀)) :
    ∀ L : List (Finset V),
      (∀ τ ∈ L, τ.Nonempty) →
      (∀ τ ∈ L, τ ∉ K₀) →
      L.Nodup →
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → (L[i]'hi).card ≤ (L[j]'hj).card) →
      (∀ (j : ℕ) (hj : j < L.length), ∀ η : Finset V, η.Nonempty → η ⊂ L[j]'hj →
        η ∈ K₀ ∨ ∃ (i : ℕ) (hi : i < j), L[i]'(hi.trans hj) = η) →
      (∀ τ ∈ L, ∀ lam ∈ geomBdry τ, lam ∈ geomReal K₀ → g₀ lam ∈ C) →
      ∃ g : (V → ℝ) → (W → ℝ),
        ContinuousOn g (geomReal (K₀ ∪ L.toFinset)) ∧
        (∀ lam ∈ geomReal K₀, g lam = g₀ lam) ∧
        (∀ τ ∈ L, ∀ lam ∈ geomSimp τ, g lam ∈ C) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _ _ _ _ _
    refine ⟨g₀, by simpa using hg₀, fun _ _ => rfl, fun _ h => by simp at h⟩
  | append_singleton L τ ih =>
    intro hne hnotK hnd hsorted hfaces hbdryC
    have hnd_split := List.nodup_append.mp hnd
    have hLnd : L.Nodup := hnd_split.1
    have hτnotL : τ ∉ L := fun h => hnd_split.2.2 τ h τ (List.mem_singleton_self τ) rfl
    have hLne : ∀ s ∈ L, s.Nonempty := fun s hs => hne s (List.mem_append_left _ hs)
    have hLnotK : ∀ s ∈ L, s ∉ K₀ := fun s hs => hnotK s (List.mem_append_left _ hs)
    have hLsorted : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j → (L[i]'hi).card ≤ (L[j]'hj).card := by
      intro i j hi hj hij
      have hi' : i < (L ++ [τ]).length := by simp; omega
      have hj' : j < (L ++ [τ]).length := by simp; omega
      have h := hsorted i j hi' hj' hij
      rwa [List.getElem_append_left hi, List.getElem_append_left hj] at h
    have hLfaces : ∀ (j : ℕ) (hj : j < L.length), ∀ η : Finset V, η.Nonempty → η ⊂ L[j]'hj →
        η ∈ K₀ ∨ ∃ (i : ℕ) (hi : i < j), L[i]'(hi.trans hj) = η := by
      intro j hj η hηne hη
      have hj' : j < (L ++ [τ]).length := by simp; omega
      have hget : (L ++ [τ])[j]'hj' = L[j]'hj := List.getElem_append_left hj
      rcases hfaces j hj' η hηne (hget.symm ▸ hη) with hK | ⟨i, hi, heq⟩
      · exact Or.inl hK
      · right; refine ⟨i, hi, ?_⟩
        rwa [List.getElem_append_left (hi.trans hj)] at heq
    have hLbdryC : ∀ s ∈ L, ∀ lam ∈ geomBdry s, lam ∈ geomReal K₀ → g₀ lam ∈ C :=
      fun s hs => hbdryC s (List.mem_append_left _ hs)
    obtain ⟨g₁, hg₁_cont, hg₁_eq, hg₁_C⟩ := ih hLne hLnotK hLnd hLsorted hLfaces hLbdryC
    let K₁ : Finset (Finset V) := K₀ ∪ L.toFinset
    have hτne : τ.Nonempty := hne τ (by simp)
    have hτnotK₁ : τ ∉ K₁ := by
      simp only [K₁, Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hnotK τ (by simp), hτnotL⟩
    have hτfaces : ∀ η : Finset V, η.Nonempty → η ⊂ τ → η ∈ K₁ := by
      intro η hηne hη
      have hlen : L.length < (L ++ [τ]).length := by simp
      have hget : (L ++ [τ])[L.length]'hlen = τ := by simp
      rcases hfaces L.length hlen η hηne (hget.symm ▸ hη) with hK | ⟨i, hi, heq⟩
      · exact Finset.mem_union_left _ hK
      · apply Finset.mem_union_right
        rw [List.mem_toFinset]
        rw [List.getElem_append_left hi] at heq
        exact heq ▸ List.getElem_mem hi
    have hbdry_sub : geomBdry τ ⊆ geomReal K₁ := by
      intro lam ⟨hlam, v₀, hv₀, hv₀eq⟩
      have hsub_erase : bSupp lam ⊆ τ.erase v₀ := by
        intro v hv
        rw [Finset.mem_erase]
        refine ⟨fun he => ?_, (mem_geomSimp_iff_bSupp hlam.1).mp hlam hv⟩
        have hpos := (Finset.mem_filter.mp hv).2
        rw [he, hv₀eq] at hpos; linarith
      have hsupp_ne : (bSupp lam).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∀ v : V, lam v = 0 := fun v => by
          have hle : lam v ≤ 0 := by
            by_contra hgt
            have : v ∈ bSupp lam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          exact le_antisymm hle (hlam.1.1 v)
        have hsum0 : ∑ v : V, lam v = 0 := Finset.sum_eq_zero fun v _ => h0 v
        linarith [hlam.1.2]
      have herase_ne : (τ.erase v₀).Nonempty := hsupp_ne.mono hsub_erase
      have hmemK₁ : τ.erase v₀ ∈ K₁ := hτfaces (τ.erase v₀) herase_ne (Finset.erase_ssubset hv₀)
      exact (mem_geomReal_iff hlam.1).mpr ⟨τ.erase v₀, hmemK₁, hsub_erase⟩
    have hinter_sub : geomReal K₁ ∩ geomSimp τ ⊆ geomBdry τ := by
      intro lam ⟨hK₁, hτmem⟩
      obtain ⟨s, hsK₁, hsub_s⟩ := (mem_geomReal_iff hτmem.1).mp hK₁
      refine ⟨hτmem, ?_⟩
      by_contra hall
      push Not at hall
      have hτsub : τ ⊆ bSupp lam := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hτmem.1.1 v) (Ne.symm (hall v hv))⟩
      have hτs : τ ⊆ s := hτsub.trans hsub_s
      rcases Finset.mem_union.mp hsK₁ with hsK₀ | hsL
      · exact hnotK τ (by simp) (hK₀down s hsK₀ τ hτne hτs)
      · rw [List.mem_toFinset] at hsL
        obtain ⟨i, hi, his⟩ := List.getElem_of_mem hsL
        have hi' : i < (L ++ [τ]).length := by simp; omega
        have hlen : L.length < (L ++ [τ]).length := by simp
        have hcard_le := hsorted i L.length hi' hlen hi
        rw [List.getElem_append_left hi, his] at hcard_le
        have hget : (L ++ [τ])[L.length]'hlen = τ := by simp
        rw [hget] at hcard_le
        have heq : τ = s := Finset.eq_of_subset_of_card_le hτs hcard_le
        exact hτnotL (heq ▸ hsL)
    have hg₁_bdry : ∀ lam ∈ geomBdry τ, g₁ lam ∈ C := by
      intro lam hlam
      have hmemK₁ := hbdry_sub hlam
      obtain ⟨s, hsK₁, hsub_s⟩ := (mem_geomReal_iff hlam.1.1).mp hmemK₁
      rcases Finset.mem_union.mp hsK₁ with hsK₀ | hsL
      · have hK₀ : lam ∈ geomReal K₀ := (mem_geomReal_iff hlam.1.1).mpr ⟨s, hsK₀, hsub_s⟩
        rw [hg₁_eq lam hK₀]
        exact hbdryC τ (by simp) lam hlam hK₀
      · exact hg₁_C s (List.mem_toFinset.mp hsL) lam ((mem_geomSimp_iff_bSupp hlam.1.1).mpr hsub_s)
    let g₂ := oneSimpExt (geomReal K₁) τ hτne P g₁
    have hK₂eq : geomReal (K₀ ∪ (L ++ [τ]).toFinset) = geomReal K₁ ∪ geomSimp τ := by
      ext lam
      simp only [geomReal, K₁, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        mem_union, mem_iUnion, exists_prop, Finset.mem_union, Finset.mem_insert,
        Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨s, (hs | hs | rfl), hmem⟩
        · exact Or.inl ⟨s, Or.inl hs, hmem⟩
        · exact Or.inl ⟨s, Or.inr hs, hmem⟩
        · exact Or.inr hmem
      · rintro (⟨s, (hs | hs), hmem⟩ | hmem)
        · exact ⟨s, Or.inl hs, hmem⟩
        · exact ⟨s, Or.inr (Or.inl hs), hmem⟩
        · exact ⟨τ, Or.inr (Or.inr rfl), hmem⟩
    refine ⟨g₂, ?_, ?_, ?_⟩
    · rw [hK₂eq]
      exact continuousOn_oneSimpExt (isClosed_geomReal K₁) hτne hg₁_cont
        (fun x hx => hCDelta (hg₁_bdry x hx)) hbdry_sub hinter_sub
    · intro lam hlam
      have hK₁ : lam ∈ geomReal K₁ := by
        obtain ⟨s, hs, hmem⟩ := mem_iUnion₂.mp hlam
        exact mem_iUnion₂.mpr ⟨s, Finset.mem_union_left _ hs, hmem⟩
      dsimp only [g₂]
      rw [oneSimpExt_eq_on_A hK₁, hg₁_eq lam hlam]
    · intro s hs lam hlam
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hsL | rfl
      · have hK₁ : lam ∈ geomReal K₁ :=
          mem_iUnion₂.mpr ⟨s, Finset.mem_union_right _ (List.mem_toFinset.mpr hsL), hlam⟩
        dsimp only [g₂]
        rw [oneSimpExt_eq_on_A hK₁]
        exact hg₁_C s hsL lam hlam
      · exact oneSimpExt_maps_into hτne hP hcone hg₁_bdry hlam fun hK₁ =>
          hg₁_bdry lam (hinter_sub ⟨hK₁, hlam⟩)
def intKuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) : Set (Space n) :=
  {x | (∀ i : Fin n, (c i : ℝ) < x i ∧ x i < (c i : ℝ) + 1) ∧
       (∀ a b : Fin n, a < b → x (π b) - (c (π b) : ℝ) < x (π a) - (c (π a) : ℝ))}
lemma convex_intKuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    Convex ℝ (intKuhnSimp c π) := by
  intro x hx y hy a b ha hb hab
  have hpos : 0 < a ∨ 0 < b := by
    by_contra h; push Not at h; linarith
  refine ⟨fun i => ?_, fun j₁ j₂ hlt => ?_⟩
  · obtain ⟨hx1, hx2⟩ := hx.1 i
    obtain ⟨hy1, hy2⟩ := hy.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hc1 : a * (c i : ℝ) + b * (c i : ℝ) = (c i : ℝ) := by rw [← add_mul, hab, one_mul]
    have hc2 : a * ((c i : ℝ) + 1) + b * ((c i : ℝ) + 1) = (c i : ℝ) + 1 := by
      rw [← add_mul, hab, one_mul]
    constructor
    · rcases hpos with ha' | hb'
      · linarith [mul_lt_mul_of_pos_left hx1 ha', mul_le_mul_of_nonneg_left hy1.le hb]
      · linarith [mul_le_mul_of_nonneg_left hx1.le ha, mul_lt_mul_of_pos_left hy1 hb']
    · rcases hpos with ha' | hb'
      · linarith [mul_lt_mul_of_pos_left hx2 ha', mul_le_mul_of_nonneg_left hy2.le hb]
      · linarith [mul_le_mul_of_nonneg_left hx2.le ha, mul_lt_mul_of_pos_left hy2 hb']
  · have hxj := hx.2 j₁ j₂ hlt; have hyj := hy.2 j₁ j₂ hlt
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * (c (π j₁) : ℝ) + b * (c (π j₁) : ℝ) = (c (π j₁) : ℝ) := by
      rw [← add_mul, hab, one_mul]
    have h2 : a * (c (π j₂) : ℝ) + b * (c (π j₂) : ℝ) = (c (π j₂) : ℝ) := by
      rw [← add_mul, hab, one_mul]
    rcases hpos with ha' | hb'
    · linarith [mul_lt_mul_of_pos_left hxj ha', mul_le_mul_of_nonneg_left hyj.le hb]
    · linarith [mul_le_mul_of_nonneg_left hxj.le ha, mul_lt_mul_of_pos_left hyj hb']
noncomputable def barycenter {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) : Space n :=
  WithLp.toLp 2 (fun i : Fin n =>
    (c i : ℝ) + ((n - (π.symm i).val : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
lemma barycenter_mem_intKuhnSimp {n : ℕ} (c : Lat n) (π : Equiv.Perm (Fin n)) :
    barycenter c π ∈ intKuhnSimp c π := by
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun i => ?_, fun a b hlt => ?_⟩
  · simp only [barycenter, WithLp.ofLp_toLp]
    have hi : (π.symm i).val < n := (π.symm i).isLt
    have h1 : (0 : ℝ) < ((n - (π.symm i).val : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - (π.symm i).val by omega)
    have h2 : ((n - (π.symm i).val : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show n - (π.symm i).val < n + 1 by omega)
    constructor
    · linarith [div_pos h1 hden]
    · linarith [(div_lt_one hden).mpr h2]
  · simp only [barycenter, WithLp.ofLp_toLp, Equiv.symm_apply_apply, add_sub_cancel_left]
    have ha : a.val < n := a.isLt
    have hb : b.val < n := b.isLt
    have hab : a.val < b.val := hlt
    have hnum : ((n - b.val : ℕ) : ℝ) < ((n - a.val : ℕ) : ℝ) := by
      exact_mod_cast (show n - b.val < n - a.val by omega)
    exact div_lt_div_of_pos_right hnum hden
lemma ray_out_notMem_intKuhnSimp {n : ℕ} {c : Lat n} {π : Equiv.Perm (Fin n)}
    {x : Space n} (hx : x ∉ intKuhnSimp c π) {s : ℝ} (hs : 1 ≤ s) :
    barycenter c π + s • (x - barycenter c π) ∉ intKuhnSimp c π := by
  intro hy
  have hspos : 0 < s := by linarith
  have hinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hx_eq : x = (1 - s⁻¹) • barycenter c π + s⁻¹ • (barycenter c π + s • (x - barycenter c π)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul, sub_smul, one_smul]
    abel
  apply hx
  rw [hx_eq]
  exact convex_intKuhnSimp c π (barycenter_mem_intKuhnSimp c π) hy (by linarith) (by positivity) (by ring)
noncomputable def cubeGauge {n : ℕ} [NeZero n] (N : ℕ) (b₀ : Space n) (x : Space n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n =>
    max ((x i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - x i) / ((N : ℝ) + b₀ i)))
lemma continuous_cubeGauge {n : ℕ} [NeZero n] (N : ℕ) (b₀ : Space n) :
    Continuous (cubeGauge N b₀) := by
  unfold cubeGauge
  have hsup : ∀ (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → Space n → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => s.sup' hs (fun i => f i x)) := by
    intro s hs f hf
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a t _ ih =>
      by_cases ht : t.Nonempty
      · have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) =
            fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
          funext x; exact Finset.sup'_insert ht (fun i => f i x)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a t)).max
          (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        simpa using hf a (Finset.mem_singleton_self a)
  exact hsup Finset.univ Finset.univ_nonempty _ fun i _ =>
    (((EuclideanSpace.proj i).continuous.sub continuous_const).div_const _).max
      ((continuous_const.sub (EuclideanSpace.proj i).continuous).div_const _)
lemma cubeGauge_pos_of_ne {n : ℕ} [NeZero n] {N : ℕ} {b₀ x : Space n}
    (hb : ∀ i : Fin n, -(N : ℝ) < b₀ i ∧ b₀ i < (N : ℝ)) (hne : x ≠ b₀) :
    0 < cubeGauge N b₀ x := by
  have hex : ∃ i : Fin n, x i ≠ b₀ i := by
    by_contra hall; push Not at hall
    apply hne; ext i; exact hall i
  obtain ⟨i, hi⟩ := hex
  have hpos1 : 0 < (N : ℝ) - b₀ i := by linarith [(hb i).2]
  have hpos2 : 0 < (N : ℝ) + b₀ i := by linarith [(hb i).1]
  have hlt : 0 < max ((x i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - x i) / ((N : ℝ) + b₀ i)) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact lt_of_lt_of_le (div_pos (by linarith) hpos2) (le_max_right _ _)
    · exact lt_of_lt_of_le (div_pos (by linarith) hpos1) (le_max_left _ _)
  exact lt_of_lt_of_le hlt (Finset.le_sup' (f := fun j : Fin n =>
    max ((x j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - x j) / ((N : ℝ) + b₀ j))) (Finset.mem_univ i))
lemma cubeGauge_le_one_iff {n : ℕ} [NeZero n] {N : ℕ} {b₀ x : Space n}
    (hb : ∀ i : Fin n, -(N : ℝ) < b₀ i ∧ b₀ i < (N : ℝ)) :
    cubeGauge N b₀ x ≤ 1 ↔ ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ) := by
  unfold cubeGauge
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hpos1 : 0 < (N : ℝ) - b₀ i := by linarith [(hb i).2]
    have hpos2 : 0 < (N : ℝ) + b₀ i := by linarith [(hb i).1]
    have h1 := (div_le_one hpos1).mp ((le_max_left _ _).trans hi)
    have h2 := (div_le_one hpos2).mp ((le_max_right _ _).trans hi)
    constructor <;> linarith
  · intro h i _
    have hpos1 : 0 < (N : ℝ) - b₀ i := by linarith [(hb i).2]
    have hpos2 : 0 < (N : ℝ) + b₀ i := by linarith [(hb i).1]
    exact max_le ((div_le_one hpos1).mpr (by linarith [(h i).2]))
      ((div_le_one hpos2).mpr (by linarith [(h i).1]))
lemma cubeGauge_scale_eq_one {n : ℕ} [NeZero n] {N : ℕ} {b₀ x : Space n}
    (hb : ∀ i : Fin n, -(N : ℝ) < b₀ i ∧ b₀ i < (N : ℝ)) (hne : x ≠ b₀) :
    let y := b₀ + (cubeGauge N b₀ x)⁻¹ • (x - b₀)
    (∀ i : Fin n, -(N : ℝ) ≤ y i ∧ y i ≤ (N : ℝ)) ∧
    ∃ i : Fin n, y i = (N : ℝ) ∨ y i = -(N : ℝ) := by
  have hgpos : 0 < cubeGauge N b₀ x := cubeGauge_pos_of_ne hb hne
  have hg_scale : ∀ s : ℝ, 0 < s → cubeGauge N b₀ (b₀ + s • (x - b₀)) = s * cubeGauge N b₀ x := by
    intro s hs
    unfold cubeGauge
    have hterm : ∀ i : Fin n,
        max (((b₀ + s • (x - b₀)) i - b₀ i) / ((N : ℝ) - b₀ i))
            ((b₀ i - (b₀ + s • (x - b₀)) i) / ((N : ℝ) + b₀ i)) =
        s * max ((x i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - x i) / ((N : ℝ) + b₀ i)) := by
      intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [mul_max_of_nonneg _ _ hs.le]
      congr 1 <;> ring
    simp_rw [hterm]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i hi
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun j : Fin n =>
        max ((x j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - x j) / ((N : ℝ) + b₀ j))) hi) hs.le
    · obtain ⟨i₀, hi₀, hi₀eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin n => max ((x j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - x j) / ((N : ℝ) + b₀ j)))
      rw [hi₀eq]
      exact Finset.le_sup' (f := fun j : Fin n =>
        s * max ((x j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - x j) / ((N : ℝ) + b₀ j))) hi₀
  intro y
  have hy1 : cubeGauge N b₀ y = 1 := by
    dsimp only [y]
    rw [hg_scale _ (inv_pos.mpr hgpos), inv_mul_cancel₀ hgpos.ne']
  refine ⟨(cubeGauge_le_one_iff hb).mp hy1.le, ?_⟩
  obtain ⟨i, _, hieq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n => max ((y j - b₀ j) / ((N : ℝ) - b₀ j)) ((b₀ j - y j) / ((N : ℝ) + b₀ j)))
  have hi1 : max ((y i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - y i) / ((N : ℝ) + b₀ i)) = 1 :=
    hieq.symm.trans hy1
  have hpos1 : 0 < (N : ℝ) - b₀ i := by linarith [(hb i).2]
  have hpos2 : 0 < (N : ℝ) + b₀ i := by linarith [(hb i).1]
  rcases max_choice ((y i - b₀ i) / ((N : ℝ) - b₀ i)) ((b₀ i - y i) / ((N : ℝ) + b₀ i)) with hm | hm
  · rw [hm] at hi1
    have := (div_eq_one_iff_eq hpos1.ne').mp hi1
    exact ⟨i, Or.inl (by linarith)⟩
  · rw [hm] at hi1
    have := (div_eq_one_iff_eq hpos2.ne').mp hi1
    exact ⟨i, Or.inr (by linarith)⟩
section Assembly
open Set Filter Metric Topology
open OMA.S_mo_115427
private lemma exists_pos_ball_subset_of_isCompact {n : ℕ} {C O : Set (Space n)}
    (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ball x δ ⊆ O := by
  classical
  by_cases hne : C.Nonempty
  · have hrad : ∀ x : C, ∃ r : ℝ, 0 < r ∧ ball x.1 r ⊆ O := fun x =>
      Metric.isOpen_iff.mp hO x.1 (hCO x.2)
    choose r hr_pos hr_sub using hrad
    have hcov : C ⊆ ⋃ x : C, ball x.1 (r x / 2) := fun y hy =>
      mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (by have := hr_pos ⟨y, hy⟩; positivity)⟩
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => ball x.1 (r x / 2))
      (fun _ => isOpen_ball) hcov
    obtain ⟨y₀, hy₀⟩ := hne
    have hsne : s.Nonempty := by
      obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hs hy₀); exact ⟨x, hx⟩
    let δ := s.inf' hsne (fun x => r x / 2)
    have hδpos : 0 < δ := (Finset.lt_inf'_iff hsne).mpr fun x _ => by
      have := hr_pos x; positivity
    refine ⟨δ, hδpos, fun y hy z hz => ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hs hy)
    have hδle : δ ≤ r x / 2 := Finset.inf'_le (fun x => r x / 2) hx
    have hzy : dist z y < δ := Metric.mem_ball.mp hz
    have hyx' : dist y x.1 < r x / 2 := Metric.mem_ball.mp hyx
    have hzx : dist z x.1 < r x := by
      calc dist z x.1 ≤ dist z y + dist y x.1 := dist_triangle z y x.1
        _ < δ + r x / 2 := add_lt_add hzy hyx'
        _ ≤ r x / 2 + r x / 2 := by linarith
        _ = r x := by ring
    exact hr_sub x (Metric.mem_ball.mpr hzx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨1, zero_lt_one, fun _ h => False.elim h⟩
private lemma exists_sorted_list_of_finset {α : Type*} [DecidableEq α]
    (f : α → ℕ) (S : Finset α) :
    ∃ L : List α, L.Nodup ∧ L.toFinset = S ∧
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        f (L[i]'hi) ≤ f (L[j]'hj) := by
  classical
  have haux : ∀ k : ℕ, ∀ S : Finset α, S.card = k →
      ∃ L : List α, L.Nodup ∧ L.toFinset = S ∧
        ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
          f (L[i]'hi) ≤ f (L[j]'hj) := by
    intro k
    induction k with
    | zero =>
      intro S hS
      rw [Finset.card_eq_zero.mp hS]
      exact ⟨[], List.nodup_nil, rfl, fun _ _ hi => by simp at hi⟩
    | succ k ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S f hSne
      have hcard' : (S.erase a).card = k := by rw [Finset.card_erase_of_mem haS, hS]; omega
      obtain ⟨L, hnd, hto, hsort⟩ := ih (S.erase a) hcard'
      have haL : a ∉ L := fun h => by
        have := List.mem_toFinset.mpr h; rw [hto] at this
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨a :: L, List.nodup_cons.mpr ⟨haL, hnd⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, hto, Finset.insert_erase haS]
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hmem : L[j]'(by simp at hj; omega) ∈ S.erase a := by
              rw [← hto]; exact List.mem_toFinset.mpr (List.getElem_mem _)
            exact hamin _ (Finset.mem_of_mem_erase hmem)
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact hsort i j (by simp at hi; omega) (by simp at hj; omega) (by omega)
  exact haux S.card S rfl
private lemma dist_le_sqrt_of_coord_le_one {n : ℕ} {x y : Space n}
    (h : ∀ i : Fin n, |x i - y i| ≤ 1) : dist x y ≤ Real.sqrt (n : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin n, dist (x i) (y i) ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [Real.dist_eq]
        have hi := h i
        nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
    _ = (n : ℝ) := by simp
private lemma kuhnSimp_diam_le {n : ℕ} {c : Lat n} {π : Equiv.Perm (Fin n)} {x y : Space n}
    (hx : x ∈ kuhnSimp c π) (hy : y ∈ kuhnSimp c π) : dist x y ≤ Real.sqrt (n : ℝ) := by
  apply dist_le_sqrt_of_coord_le_one
  intro i
  have h1 := hx.1 i; have h2 := hy.1 i
  exact abs_le.mpr ⟨by linarith, by linarith⟩
noncomputable def boxLat (n N : ℕ) : Finset (Lat n) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)
lemma mem_boxLat {n N : ℕ} {v : Lat n} :
    v ∈ boxLat n N ↔ ∀ i : Fin n, -(N : ℤ) ≤ v i ∧ v i ≤ (N : ℤ) := by
  simp [boxLat]
noncomputable def topQ (n N : ℕ) : Finset (KuhnIdx n) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Ico (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ
lemma mem_topQ {n N : ℕ} {σ : KuhnIdx n} :
    σ ∈ topQ n N ↔ ∀ i : Fin n, -(N : ℤ) ≤ σ.1 i ∧ σ.1 i < (N : ℤ) := by
  simp [topQ]
lemma kuhnSet_subset_boxLat {n N : ℕ} {σ : KuhnIdx n} (hσ : σ ∈ topQ n N) :
    kuhnSet σ.1 σ.2 ⊆ boxLat n N := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  rw [mem_boxLat]
  intro i
  have hci := (mem_topQ.mp hσ) i
  simp only [kuhnVert]
  split_ifs <;> omega
abbrev BoxVert (n N : ℕ) := {v : Lat n // v ∈ boxLat n N}
abbrev VertS (n N : ℕ) := Option (BoxVert n N)
abbrev VertY (n N : ℕ) := Option (Option (BoxVert n N))
def liftΔ {n N : ℕ} (lam : VertS n N → ℝ) : VertY n N → ℝ :=
  fun w => match w with
    | none => 0
    | some u => lam u
lemma continuous_liftΔ {n N : ℕ} : Continuous (liftΔ (n := n) (N := N)) := by
  rw [continuous_pi_iff]
  rintro (_ | u)
  · exact continuous_const
  · exact continuous_apply u
lemma liftΔ_mem_Delta {n N : ℕ} {lam : VertS n N → ℝ} (hlam : lam ∈ Delta (VertS n N)) :
    liftΔ lam ∈ Delta (VertY n N) := by
  refine ⟨fun w => by cases w with | none => exact le_rfl | some u => exact hlam.1 u, ?_⟩
  rw [Fintype.sum_option]
  simp [liftΔ, hlam.2]
def liftLat {n N : ℕ} (S : Finset (Lat n)) (hS : S ⊆ boxLat n N) : Finset (VertS n N) :=
  S.attach.image fun v => some ⟨v.1, hS v.2⟩
lemma mem_liftLat {n N : ℕ} {S : Finset (Lat n)} {hS : S ⊆ boxLat n N} {u : VertS n N} :
    u ∈ liftLat S hS ↔ ∃ (v : BoxVert n N), u = some v ∧ v.1 ∈ S := by
  unfold liftLat
  simp only [Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨⟨v, hS hv⟩, rfl, hv⟩
  · rintro ⟨⟨v, hvB⟩, rfl, hvS⟩; exact ⟨⟨v, hvS⟩, rfl⟩
lemma card_liftLat {n N : ℕ} {S : Finset (Lat n)} {hS : S ⊆ boxLat n N} :
    (liftLat S hS).card = S.card := by
  unfold liftLat
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b h
  have h1 : (⟨a.1, hS a.2⟩ : BoxVert n N) = ⟨b.1, hS b.2⟩ := Option.some.inj h
  exact Subtype.ext (congrArg (Subtype.val : BoxVert n N → Lat n) h1)
lemma none_notMem_liftLat {n N : ℕ} {S : Finset (Lat n)} {hS : S ⊆ boxLat n N} :
    (none : VertS n N) ∉ liftLat S hS := by
  rw [mem_liftLat]; rintro ⟨_, h, _⟩; exact Option.some_ne_none _ h.symm
def unliftLat {n N : ℕ} (τ : Finset (VertS n N)) : Finset (Lat n) :=
  τ.biUnion fun u => match u with | none => ∅ | some v => {v.1}
lemma mem_unliftLat {n N : ℕ} {τ : Finset (VertS n N)} {v : Lat n} :
    v ∈ unliftLat τ ↔ ∃ hv : v ∈ boxLat n N, (some ⟨v, hv⟩ : VertS n N) ∈ τ := by
  simp only [unliftLat, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, hv⟩
    cases u with
    | none => simp at hv
    | some w =>
      simp only [Finset.mem_singleton] at hv
      subst hv; exact ⟨w.2, hu⟩
  · rintro ⟨hv, hmem⟩
    exact ⟨some ⟨v, hv⟩, hmem, Finset.mem_singleton_self _⟩
lemma unliftLat_liftLat {n N : ℕ} {S : Finset (Lat n)} {hS : S ⊆ boxLat n N} :
    unliftLat (liftLat S hS) = S := by
  ext v; rw [mem_unliftLat]
  constructor
  · rintro ⟨hv, hmem⟩; obtain ⟨w, hw, hwS⟩ := mem_liftLat.mp hmem
    have : w.1 = v := congrArg Subtype.val (Option.some.inj hw).symm
    exact this ▸ hwS
  · intro hv; exact ⟨hS hv, mem_liftLat.mpr ⟨⟨v, hS hv⟩, rfl, hv⟩⟩
lemma card_unliftLat_eq {n N : ℕ} {τ : Finset (VertS n N)} (hnone : none ∉ τ) :
    (unliftLat τ).card = τ.card := by
  have heq : τ = liftLat (unliftLat τ) (fun v hv => (mem_unliftLat.mp hv).1) := by
    ext u
    rw [mem_liftLat]
    cases u with
    | none => simp [hnone]
    | some v =>
      constructor
      · intro h; exact ⟨v, rfl, mem_unliftLat.mpr ⟨v.2, h⟩⟩
      · rintro ⟨w, hw, hw'⟩
        have : w = v := (Option.some.inj hw).symm
        subst this
        exact (mem_unliftLat.mp hw').2
  conv_rhs => rw [heq]
  exact card_liftLat.symm
lemma subset_liftLat_iff {n N : ℕ} {τ : Finset (VertS n N)} {S : Finset (Lat n)}
    {hS : S ⊆ boxLat n N} :
    τ ⊆ liftLat S hS ↔ none ∉ τ ∧ unliftLat τ ⊆ S := by
  constructor
  · intro h
    refine ⟨fun h0 => none_notMem_liftLat (h h0), fun v hv => ?_⟩
    obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
    obtain ⟨w, hw, hwS⟩ := mem_liftLat.mp (h hmem)
    have : w.1 = v := congrArg Subtype.val (Option.some.inj hw).symm
    exact this ▸ hwS
  · rintro ⟨hnone, hsub⟩ u hu
    cases u with
    | none => exact absurd hu hnone
    | some v =>
      rw [mem_liftLat]
      exact ⟨v, rfl, hsub (mem_unliftLat.mpr ⟨v.2, hu⟩)⟩
def OnOneBdryFace {n : ℕ} (N : ℕ) (S : Finset (Lat n)) : Prop :=
  ∃ i : Fin n, (∀ v ∈ S, v i = (N : ℤ)) ∨ (∀ v ∈ S, v i = -(N : ℤ))
abbrev liftKuhn {n N : ℕ} (σ : KuhnIdx n) (hσ : σ ∈ topQ n N) : Finset (VertS n N) :=
  liftLat (kuhnSet σ.1 σ.2) (kuhnSet_subset_boxLat hσ)
open scoped Classical
noncomputable abbrev K0Cplx (n N : ℕ) (White : Finset (KuhnIdx n)) : Finset (Finset (VertS n N)) :=
  Finset.univ.filter fun τ : Finset (VertS n N) =>
    τ.Nonempty ∧
    ((none ∉ τ ∧ ∃ σ ∈ White, unliftLat τ ⊆ kuhnSet σ.1 σ.2) ∨
     (none ∈ τ ∧ OnOneBdryFace N (unliftLat τ) ∧
       (τ.erase none = ∅ ∨ ∃ σ ∈ White, unliftLat τ ⊆ kuhnSet σ.1 σ.2)))
noncomputable abbrev SAllCplx (n N : ℕ) (Black : Finset (KuhnIdx n)) : Finset (Finset (VertS n N)) :=
  K0Cplx n N (topQ n N \ Black) ∪
    Finset.univ.filter fun τ : Finset (VertS n N) =>
      τ.Nonempty ∧ none ∉ τ ∧ ∃ σ ∈ Black, unliftLat τ ⊆ kuhnSet σ.1 σ.2
noncomputable abbrev ZCplx (n N : ℕ) (Black : Finset (KuhnIdx n)) : Finset (Finset (VertS n N)) :=
  K0Cplx n N (topQ n N \ Black) ∪
    (SAllCplx n N Black).filter fun τ : Finset (VertS n N) => τ.Nonempty ∧ none ∉ τ ∧ τ.card ≤ n
def ConeCSet (n N : ℕ) (White : Finset (KuhnIdx n)) : Set (VertY n N → ℝ) :=
  {μ ∈ Delta (VertY n N) |
    μ (some none) = 0 ∧
    ∃ S : Finset (Lat n), S.card ≤ n - 1 ∧
      (∃ σ ∈ White, S ⊆ kuhnSet σ.1 σ.2) ∧
      ∀ v : BoxVert n N, 0 < μ (some (some v)) → v.1 ∈ S}
noncomputable abbrev embedPhi (n N : ℕ) [NeZero n] (y : Space n) : VertS n N → ℝ :=
  fun u => match u with | none => 0 | some v => phi v.1 y
private lemma continuous_embedPhi (n N : ℕ) [NeZero n] : Continuous (embedPhi n N) := by
  rw [continuous_pi_iff]
  rintro (_ | v)
  · exact continuous_const
  · exact continuous_phi v.1
private lemma K0Cplx_down {n N : ℕ} {White : Finset (KuhnIdx n)} :
    ∀ s ∈ K0Cplx n N White, ∀ η : Finset (VertS n N), η.Nonempty → η ⊆ s → η ∈ K0Cplx n N White := by
  classical
  intro s hs η hηne hηs
  simp only [K0Cplx, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  refine ⟨hηne, ?_⟩
  have hunlift : unliftLat η ⊆ unliftLat s := fun v hv => by
    obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
    exact mem_unliftLat.mpr ⟨hvB, hηs hmem⟩
  rcases hs.2 with ⟨hnone, σ, hσ, hsub⟩ | ⟨_, hface, hrest⟩
  · exact Or.inl ⟨fun h => hnone (hηs h), σ, hσ, hunlift.trans hsub⟩
  · by_cases h0 : none ∈ η
    · right
      refine ⟨h0, ?_, ?_⟩
      · obtain ⟨i, hi | hi⟩ := hface
        · exact ⟨i, Or.inl fun v hv => hi v (hunlift hv)⟩
        · exact ⟨i, Or.inr fun v hv => hi v (hunlift hv)⟩
      · rcases hrest with hemp | ⟨σ, hσ, hsub⟩
        · left
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro u hu
          have : u ∈ s.erase none := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hηs (Finset.mem_of_mem_erase hu)⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        · exact Or.inr ⟨σ, hσ, hunlift.trans hsub⟩
    · left
      refine ⟨h0, ?_⟩
      rcases hrest with hemp | ⟨σ, hσ, hsub⟩
      · exfalso
        obtain ⟨u, hu⟩ := hηne
        have hne : u ≠ none := fun h => h0 (h ▸ hu)
        have : u ∈ s.erase none := Finset.mem_erase.mpr ⟨hne, hηs hu⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · exact ⟨σ, hσ, hunlift.trans hsub⟩
private lemma exists_collapse_retraction {n N : ℕ} (hn : 2 ≤ n)
    (Black : Finset (KuhnIdx n)) (hBlack_sub : Black ⊆ topQ n N)
    (hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ))
    (L_B : List (KuhnIdx n)) (hLB_nd : L_B.Nodup) (hLB_to : L_B.toFinset = Black)
    (hLB_len_pos : 0 < L_B.length)
    (hLB_tree : ∀ (j : ℕ) (hj : j < L_B.length), 0 < j →
      ∃ p, ∃ hp : p < j, FacetAdj (L_B[p]'(hp.trans hj)) (L_B[j]'hj)) :
    let σ₀ := L_B[0]'hLB_len_pos
    have hσ₀_Black : σ₀ ∈ Black := by
      rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hLB_len_pos)
    ∃ r : (VertS n N → ℝ) → (VertS n N → ℝ),
      Continuous r ∧
      (∀ lam ∈ Delta (VertS n N), r lam ∈ Delta (VertS n N)) ∧
      (∀ lam ∈ geomReal (K0Cplx n N (topQ n N \ Black)), r lam = lam) ∧
      (∀ lam ∈ geomReal ((SAllCplx n N Black).erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black))),
        r lam ∈ geomReal (ZCplx n N Black)) := by
  classical
  have hn_pos : 0 < n := by omega
  let White : Finset (KuhnIdx n) := topQ n N \ Black
  let K₀ := K0Cplx n N White
  let S_all := SAllCplx n N Black
  let σ₀ := L_B[0]'hLB_len_pos
  have hσ₀_Black : σ₀ ∈ Black := by
    rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hLB_len_pos)
  have hcollapse : ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ L_B.length,
      ∃ (r : (VertS n N → ℝ) → (VertS n N → ℝ)) (Bad : Finset (Finset (VertS n N))),
        Continuous r ∧
        (∀ lam ∈ Delta (VertS n N), r lam ∈ Delta (VertS n N)) ∧
        (∀ lam ∈ geomReal K₀, r lam = lam) ∧
        (∀ (j : ℕ) (hj : j < k),
          liftKuhn (L_B[j]'(hj.trans_le hk))
            (hBlack_sub (by rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem _))) ∈ Bad) ∧
        (∀ τ ∈ Bad, ∀ σ ∈ Black, unliftLat τ ⊆ kuhnSet σ.1 σ.2 →
          ∃ (j : ℕ) (hj : j < k), L_B[j]'(hj.trans_le hk) = σ) ∧
        (∀ lam ∈ geomReal (S_all.erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black))),
          r lam ∈ geomReal (S_all \ Bad)) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkle
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨id, {liftKuhn σ₀ (hBlack_sub hσ₀_Black)}, continuous_id,
          fun _ h => h, fun _ _ => rfl, ?_, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0; exact Finset.mem_singleton_self _
        · intro τ hτ σ _ hsub
          rw [Finset.mem_singleton] at hτ; subst hτ
          rw [unliftLat_liftLat] at hsub
          have heq : kuhnSet σ₀.1 σ₀.2 = kuhnSet σ.1 σ.2 :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_kuhnSet, card_kuhnSet])
          exact ⟨0, Nat.zero_lt_one, Prod.ext (kuhnSet_injective heq).1 (kuhnSet_injective heq).2⟩
        · intro lam hlam
          have heq : S_all \ {liftKuhn σ₀ (hBlack_sub hσ₀_Black)} =
              S_all.erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black)) := by
            ext s; rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase, and_comm]
          rw [heq]; exact hlam
      · obtain ⟨r₁, Bad₁, hr₁_cont, hr₁_Delta, hr₁_fix, hr₁_in, hr₁_cof, hr₁_maps⟩ :=
          ih (by omega) (by omega)
        have hkj : k < L_B.length := by omega
        let σ_k := L_B[k]'hkj
        have hσk_Black : σ_k ∈ Black := by
          rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hkj)
        have hσk_top : σ_k ∈ topQ n N := hBlack_sub hσk_Black
        obtain ⟨p, hp, hpadj⟩ := hLB_tree k hkj (by omega)
        let σ_p := L_B[p]'(hp.trans hkj)
        have hσp_Black : σ_p ∈ Black := by
          rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem (hp.trans hkj))
        have hσp_top : σ_p ∈ topQ n N := hBlack_sub hσp_Black
        have hF_sub_box : kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 ⊆ boxLat n N :=
          Finset.inter_subset_right.trans (kuhnSet_subset_boxLat hσk_top)
        let F_k : Finset (VertS n N) := liftLat (kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2) hF_sub_box
        have hFk_card : F_k.card = n := by rw [card_liftLat]; exact hpadj
        have hFk_ne : F_k.Nonempty := Finset.card_pos.mp (by omega)
        have hFk_sub_k : F_k ⊆ liftKuhn σ_k hσk_top := by
          rw [subset_liftLat_iff]
          exact ⟨none_notMem_liftLat, by rw [unliftLat_liftLat]; exact Finset.inter_subset_right⟩
        have hdiff_card : (liftKuhn σ_k hσk_top \ F_k).card = 1 := by
          rw [Finset.card_sdiff_of_subset hFk_sub_k, card_liftLat, card_kuhnSet, hFk_card]
          omega
        obtain ⟨a_k, ha_k_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have ha_k_mem : a_k ∈ liftKuhn σ_k hσk_top :=
          (Finset.mem_sdiff.mp (ha_k_eq ▸ Finset.mem_singleton_self a_k)).1
        have ha_k_not : a_k ∉ F_k :=
          (Finset.mem_sdiff.mp (ha_k_eq ▸ Finset.mem_singleton_self a_k)).2
        have hinsert_eq : insert a_k F_k = liftKuhn σ_k hσk_top := by
          ext u
          rw [Finset.mem_insert]
          constructor
          · rintro (rfl | hu)
            · exact ha_k_mem
            · exact hFk_sub_k hu
          · intro hu
            by_cases hF : u ∈ F_k
            · exact Or.inr hF
            · left
              have : u ∈ liftKuhn σ_k hσk_top \ F_k := Finset.mem_sdiff.mpr ⟨hu, hF⟩
              rw [ha_k_eq, Finset.mem_singleton] at this; exact this
        have hFk_cofaces : ∀ σ : KuhnIdx n,
            kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 ⊆ kuhnSet σ.1 σ.2 →
            σ = σ_k ∨ σ = σ_p := by
          intro σ hsub
          obtain ⟨v_k, hv_k_eq, hv_k_mem⟩ := mem_liftLat.mp ha_k_mem
          obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hv_k_mem
          have hFeq_lat : kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 =
              (kuhnSet σ_k.1 σ_k.2).erase (kuhnVert σ_k.1 σ_k.2 k₁) := by
            apply Finset.eq_of_subset_of_card_le
            · intro v hv
              rw [Finset.mem_erase]
              refine ⟨fun he => ?_, (Finset.mem_inter.mp hv).2⟩
              have hv_in_F : (some v_k : VertS n N) ∈ F_k := by
                rw [mem_liftLat]; exact ⟨v_k, rfl, by rw [← hk₁, ← he]; exact hv⟩
              exact ha_k_not (hv_k_eq ▸ hv_in_F)
            · have hmem : kuhnVert σ_k.1 σ_k.2 k₁ ∈ kuhnSet σ_k.1 σ_k.2 :=
                Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩
              rw [Finset.card_erase_of_mem hmem, card_kuhnSet, hpadj]; omega
          have hσp_ne_k : σ_p ≠ σ_k := fun he => by
            have := (List.Nodup.getElem_inj_iff hLB_nd).mp he; omega
          have hσp_eq : σ_p = adjMove hn_pos σ_k k₁ :=
            (kuhn_facet_unique_neighbor hn_pos σ_k σ_p k₁ (hFeq_lat ▸ Finset.inter_subset_left)).resolve_left hσp_ne_k
          rcases kuhn_facet_unique_neighbor hn_pos σ_k σ k₁ (hFeq_lat ▸ hsub) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hσp_eq.symm
        have hFk_not_K₀ : ∀ s ∈ K₀, ¬ F_k ⊆ s := by
          intro s hs hsub
          simp only [K₀, K0Cplx, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hunlift : kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 ⊆ unliftLat s := by
            rw [← unliftLat_liftLat (hS := hF_sub_box)]
            intro v hv
            obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
            exact mem_unliftLat.mpr ⟨hvB, hsub hmem⟩
          rcases hs.2 with ⟨_, σ, hσW, hsubW⟩ | ⟨_, hface, _⟩
          · rcases hFk_cofaces σ (hunlift.trans hsubW) with rfl | rfl
            · exact (Finset.mem_sdiff.mp hσW).2 hσk_Black
            · exact (Finset.mem_sdiff.mp hσW).2 hσp_Black
          · obtain ⟨u, hu⟩ := hFk_ne
            obtain ⟨v, _, hvF⟩ := mem_liftLat.mp hu
            have hvk : v.1 ∈ kuhnSet σ_k.1 σ_k.2 := (Finset.mem_inter.mp hvF).2
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hvk
            obtain ⟨i, hi | hi⟩ := hface
            · have heq := hi v.1 (hunlift hvF)
              have hint := hBlack_int σ_k hσk_Black i
              have := congrFun hr i
              simp only [kuhnVert] at this; split_ifs at this <;> omega
            · have heq := hi v.1 (hunlift hvF)
              have hint := hBlack_int σ_k hσk_Black i
              have := congrFun hr i
              simp only [kuhnVert] at this; split_ifs at this <;> omega
        have hFk_unique_coface : ∀ s ∈ S_all \ Bad₁, F_k ⊆ s → s ⊆ insert a_k F_k := by
          intro s hs hFsub
          have hs_all := (Finset.mem_sdiff.mp hs).1
          have hs_notBad := (Finset.mem_sdiff.mp hs).2
          rcases Finset.mem_union.mp hs_all with hsK₀ | hsB
          · exact absurd hFsub (hFk_not_K₀ s hsK₀)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsB
            obtain ⟨_, hnone, σ, _, hsubσ⟩ := hsB
            have hunlift : kuhnSet σ_p.1 σ_p.2 ∩ kuhnSet σ_k.1 σ_k.2 ⊆ kuhnSet σ.1 σ.2 := by
              intro v hv
              have hvF : (some ⟨v, hF_sub_box hv⟩ : VertS n N) ∈ F_k :=
                mem_liftLat.mpr ⟨⟨v, hF_sub_box hv⟩, rfl, hv⟩
              exact hsubσ (mem_unliftLat.mpr ⟨hF_sub_box hv, hFsub hvF⟩)
            rcases hFk_cofaces σ hunlift with rfl | rfl
            · rw [hinsert_eq, subset_liftLat_iff]; exact ⟨hnone, hsubσ⟩
            · have hs_sub_p : s ⊆ liftKuhn σ_p hσp_top := subset_liftLat_iff.mpr ⟨hnone, hsubσ⟩
              have hcard_le : s.card ≤ n + 1 :=
                (Finset.card_le_card hs_sub_p).trans (by rw [card_liftLat, card_kuhnSet])
              have hcard_ge : n ≤ s.card := by have := Finset.card_le_card hFsub; omega
              by_cases hsn : s.card = n
              · have heq : s = F_k := (Finset.eq_of_subset_of_card_le hFsub (by omega)).symm
                rw [heq]; exact Finset.subset_insert _ _
              · exfalso
                have heq : s = liftKuhn σ_p hσp_top :=
                  Finset.eq_of_subset_of_card_le hs_sub_p (by rw [card_liftLat, card_kuhnSet]; omega)
                exact hs_notBad (heq ▸ hr₁_in p hp)
        let Bad₂ := insert (liftKuhn σ_k hσk_top) (insert F_k Bad₁)
        let r₂ := collapseStep F_k hFk_ne a_k ∘ r₁
        have hnot_Bad₂_of_horn : ∀ η : Finset (VertS n N),
            η ⊆ liftKuhn σ_k hσk_top → ¬ F_k ⊆ η → η ∉ Bad₂ := by
          intro η hηsub hηnotF hbad
          rcases Finset.mem_insert.mp hbad with heq | hbad
          · exact hηnotF (heq ▸ hFk_sub_k)
          · rcases Finset.mem_insert.mp hbad with heq | hbad
            · exact hηnotF (heq ▸ le_rfl)
            · obtain ⟨j, hj, hjeq⟩ := hr₁_cof η hbad σ_k hσk_Black (subset_liftLat_iff.mp hηsub).2
              have := (List.Nodup.getElem_inj_iff hLB_nd).mp hjeq; omega
        refine ⟨r₂, Bad₂, (continuous_collapseStep F_k hFk_ne a_k).comp hr₁_cont,
          fun lam hlam => collapseStep_mem_Delta F_k hFk_ne a_k ha_k_not (hr₁_Delta lam hlam),
          ?_, ?_, ?_, ?_⟩
        · intro lam hlam
          dsimp only [r₂, Function.comp_apply]
          rw [hr₁_fix lam hlam]
          obtain ⟨s, hsK₀, hlam_s⟩ := mem_iUnion₂.mp hlam
          have hnot : ¬ F_k ⊆ bSupp lam := fun hsub =>
            hFk_not_K₀ s hsK₀ (hsub.trans ((mem_geomSimp_iff_bSupp hlam_s.1).mp hlam_s))
          exact collapseStep_eq_self_of_not_subset F_k hFk_ne a_k hlam_s.1 hnot
        · intro j hj
          by_cases hjk : j < k
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hr₁_in j hjk))
          · have hjeq : j = k := by omega
            subst hjeq; exact Finset.mem_insert_self _ _
        · intro τ hτ σ hσB hsub
          rcases Finset.mem_insert.mp hτ with rfl | hτ
          · rw [unliftLat_liftLat] at hsub
            have heq : kuhnSet σ_k.1 σ_k.2 = kuhnSet σ.1 σ.2 :=
              Finset.eq_of_subset_of_card_le hsub (by rw [card_kuhnSet, card_kuhnSet])
            exact ⟨k, Nat.lt_succ_self k, Prod.ext (kuhnSet_injective heq).1 (kuhnSet_injective heq).2⟩
          · rcases Finset.mem_insert.mp hτ with rfl | hτ
            · rw [unliftLat_liftLat] at hsub
              rcases hFk_cofaces σ hsub with rfl | rfl
              · exact ⟨k, Nat.lt_succ_self k, rfl⟩
              · exact ⟨p, hp.trans (Nat.lt_succ_self k), rfl⟩
            · obtain ⟨j, hj, hjeq⟩ := hr₁_cof τ hτ σ hσB hsub
              exact ⟨j, hj.trans (Nat.lt_succ_self k), hjeq⟩
        · intro lam hlam
          have hr1_mem := hr₁_maps lam hlam
          obtain ⟨s, hs, hr1_s⟩ := mem_iUnion₂.mp hr1_mem
          have hr1_Delta := hr1_s.1
          have hr2_Delta := collapseStep_mem_Delta F_k hFk_ne a_k ha_k_not hr1_Delta
          dsimp only [r₂, Function.comp_apply]
          have hsupp_ne : ∀ μ : VertS n N → ℝ, μ ∈ Delta (VertS n N) → (bSupp μ).Nonempty := by
            intro μ hμ; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have h0 : ∀ v, μ v = 0 := fun v => le_antisymm (by
              by_contra hpos
              have : v ∈ bSupp μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hpos⟩
              rw [hemp] at this; exact Finset.notMem_empty _ this) (hμ.1 v)
            linarith [hμ.2, Finset.sum_eq_zero (s := Finset.univ) fun v _ => h0 v]
          by_cases hFsub : F_k ⊆ bSupp (r₁ lam)
          · have hs_sub : s ⊆ insert a_k F_k :=
              hFk_unique_coface s hs (hFsub.trans ((mem_geomSimp_iff_bSupp hr1_Delta).mp hr1_s))
            have hsupp_sub : bSupp (r₁ lam) ⊆ insert a_k F_k :=
              ((mem_geomSimp_iff_bSupp hr1_Delta).mp hr1_s).trans hs_sub
            obtain ⟨hhorn_sub, hhorn_notF⟩ := collapseStep_supp_horn F_k hFk_ne a_k hsupp_sub
            let η := bSupp (collapseStep F_k hFk_ne a_k (r₁ lam))
            have hη_sub_k : η ⊆ liftKuhn σ_k hσk_top := hinsert_eq ▸ hhorn_sub
            have hη_in_all : η ∈ S_all := Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hsupp_ne _ hr2_Delta, (subset_liftLat_iff.mp hη_sub_k).1,
                σ_k, hσk_Black, (subset_liftLat_iff.mp hη_sub_k).2⟩)
            exact (mem_geomReal_iff hr2_Delta).mpr
              ⟨η, Finset.mem_sdiff.mpr ⟨hη_in_all, hnot_Bad₂_of_horn η hη_sub_k hhorn_notF⟩, le_rfl⟩
          · rw [collapseStep_eq_self_of_not_subset F_k hFk_ne a_k hr1_Delta hFsub]
            by_cases hsB2 : s ∈ Bad₂
            · have hs_sub_k : s ⊆ liftKuhn σ_k hσk_top := by
                rcases Finset.mem_insert.mp hsB2 with rfl | hrest
                · exact le_rfl
                · rcases Finset.mem_insert.mp hrest with rfl | hbad1
                  · exact hFk_sub_k
                  · exact absurd hbad1 (Finset.mem_sdiff.mp hs).2
              let η := bSupp (r₁ lam)
              have hη_sub_k : η ⊆ liftKuhn σ_k hσk_top :=
                ((mem_geomSimp_iff_bSupp hr1_Delta).mp hr1_s).trans hs_sub_k
              have hη_in_all : η ∈ S_all := Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hsupp_ne _ hr1_Delta, (subset_liftLat_iff.mp hη_sub_k).1,
                  σ_k, hσk_Black, (subset_liftLat_iff.mp hη_sub_k).2⟩)
              exact (mem_geomReal_iff hr1_Delta).mpr
                ⟨η, Finset.mem_sdiff.mpr ⟨hη_in_all, hnot_Bad₂_of_horn η hη_sub_k hFsub⟩, le_rfl⟩
            · exact (mem_geomReal_iff hr1_Delta).mpr
                ⟨s, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, hsB2⟩,
                  (mem_geomSimp_iff_bSupp hr1_Delta).mp hr1_s⟩
  obtain ⟨r, Bad, hr_cont, hr_Delta, hr_fix, hr_allB, hr_cof, hr_maps⟩ :=
    hcollapse L_B.length hLB_len_pos le_rfl
  let Z_raw : Finset (Finset (VertS n N)) := S_all \ Bad
  let Z : Finset (Finset (VertS n N)) := ZCplx n N Black
  have hZ_sup : Z_raw ⊆ Z := by
    intro τ hτ
    have hτ_all := (Finset.mem_sdiff.mp hτ).1
    have hτ_notBad := (Finset.mem_sdiff.mp hτ).2
    rcases Finset.mem_union.mp hτ_all with hK₀ | hB
    · exact Finset.mem_union_left _ hK₀
    · apply Finset.mem_union_right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      obtain ⟨hτne, hnone, σ, hσB, hsub⟩ := hB
      refine ⟨hτ_all, hτne, hnone, ?_⟩
      have hsub_lift : τ ⊆ liftKuhn σ (hBlack_sub hσB) := subset_liftLat_iff.mpr ⟨hnone, hsub⟩
      have hcard_le : τ.card ≤ n + 1 :=
        (Finset.card_le_card hsub_lift).trans (by rw [card_liftLat, card_kuhnSet])
      by_contra hgt
      have hcard_eq : τ.card = n + 1 := by omega
      have hτeq : τ = liftKuhn σ (hBlack_sub hσB) :=
        Finset.eq_of_subset_of_card_le hsub_lift (by rw [card_liftLat, card_kuhnSet, hcard_eq])
      have hσL : σ ∈ L_B := List.mem_toFinset.mp (hLB_to.symm ▸ hσB)
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hσL
      have hbad : liftKuhn σ (hBlack_sub hσB) ∈ Bad := by
        have := hr_allB j hj; convert this using 1; congr 1; exact hjeq.symm
      exact hτ_notBad (hτeq ▸ hbad)
  refine ⟨r, hr_cont, hr_Delta, hr_fix, fun lam hlam => ?_⟩
  obtain ⟨s, hs, hms⟩ := mem_iUnion₂.mp (hr_maps lam hlam)
  exact mem_iUnion₂.mpr ⟨s, hZ_sup hs, hms⟩
private lemma exists_cone_extension {n N : ℕ} (hn : 2 ≤ n) (hN4 : 4 ≤ N)
    (Black : Finset (KuhnIdx n))
    (hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ)) :
    ∃ ψ : (VertS n N → ℝ) → (VertY n N → ℝ),
      ContinuousOn ψ (geomReal (ZCplx n N Black)) ∧
      (∀ lam ∈ geomReal (K0Cplx n N (topQ n N \ Black)), ψ lam = liftΔ lam) ∧
      (∀ τ ∈ ZCplx n N Black \ K0Cplx n N (topQ n N \ Black),
        ∀ lam ∈ geomSimp τ, ψ lam ∈ ConeCSet n N (topQ n N \ Black)) := by
  classical
  have hn_pos : 0 < n := by omega
  let White := topQ n N \ Black
  let K₀ := K0Cplx n N White
  let S_all := SAllCplx n N Black
  let Z := ZCplx n N Black
  have hK₀_down := K0Cplx_down (n := n) (N := N) (White := White)
  let ConeC : Set (VertY n N → ℝ) := ConeCSet n N White
  have hConeC_Delta : ConeC ⊆ Delta (VertY n N) := fun _ h => h.1
  have hWhite_ne : White.Nonempty := by
    let c_bdry : Lat n := fun _ => (N : ℤ) - 1
    have htop : (c_bdry, 1) ∈ topQ n N := mem_topQ.mpr fun _ => by dsimp [c_bdry]; omega
    have hnotB : (c_bdry, 1) ∉ Black := fun hB => by
      have := hBlack_int (c_bdry, 1) hB ⟨0, hn_pos⟩; dsimp [c_bdry] at this; omega
    exact ⟨(c_bdry, 1), Finset.mem_sdiff.mpr ⟨htop, hnotB⟩⟩
  have hP_in_ConeC : deltaPt (none : VertY n N) ∈ ConeC := by
    obtain ⟨σw, hσw⟩ := hWhite_ne
    refine ⟨deltaPt_mem_Delta none, by simp [deltaPt], ∅, by simp, ⟨σw, hσw, Finset.empty_subset _⟩,
      fun v hv => by simp [deltaPt] at hv⟩
  have hConeC_cone : ∀ y ∈ ConeC, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun w => t * deltaPt (none : VertY n N) w + (1 - t) * y w) ∈ ConeC := by
    rintro y ⟨hyD, hyinf, S, hScard, hSW, hyS⟩ t ht0 ht1
    refine ⟨⟨fun w => ?_, ?_⟩, ?_, S, hScard, hSW, fun v hv => ?_⟩
    · have h1 := (deltaPt_mem_Delta (none : VertY n N)).1 w
      have h2 := hyD.1 w
      nlinarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (deltaPt_mem_Delta (none : VertY n N)).2, hyD.2]
      ring
    · simp [deltaPt, hyinf]
    · simp only [deltaPt, reduceCtorEq, ↓reduceIte, mul_zero, zero_add] at hv
      have hypos : 0 < y (some (some v)) := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - t by linarith) hle
        linarith
      exact hyS v hypos
  obtain ⟨L_E, hLE_nd, hLE_to, hLE_sort⟩ := exists_sorted_list_of_finset Finset.card (Z \ K₀)
  have hLE_ne : ∀ τ ∈ L_E, τ.Nonempty := by
    intro τ hτ
    have hZ := (Finset.mem_sdiff.mp (hLE_to ▸ List.mem_toFinset.mpr hτ)).1
    rcases Finset.mem_union.mp hZ with hK₀ | hF
    · exact absurd hK₀ (Finset.mem_sdiff.mp (hLE_to ▸ List.mem_toFinset.mpr hτ)).2
    · exact (Finset.mem_filter.mp hF).2.1
  have hLE_notK₀ : ∀ τ ∈ L_E, τ ∉ K₀ := fun τ hτ =>
    (Finset.mem_sdiff.mp (hLE_to ▸ List.mem_toFinset.mpr hτ)).2
  have hLE_faces : ∀ (j : ℕ) (hj : j < L_E.length), ∀ η : Finset (VertS n N),
      η.Nonempty → η ⊂ L_E[j]'hj →
      η ∈ K₀ ∨ ∃ (i : ℕ) (hi : i < j), L_E[i]'(hi.trans hj) = η := by
    intro j hj η hηne hηsub
    by_cases hK : η ∈ K₀
    · exact Or.inl hK
    · right
      have hZ_j : L_E[j]'hj ∈ Z \ K₀ := hLE_to ▸ List.mem_toFinset.mpr (List.getElem_mem hj)
      have hF_j := Finset.mem_filter.mp ((Finset.mem_union.mp (Finset.mem_sdiff.mp hZ_j).1).resolve_left
        (Finset.mem_sdiff.mp hZ_j).2)
      have hη_in_Z : η ∈ Z := by
        apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨?_, hηne, fun h0 => hF_j.2.2.1 (hηsub.subset h0),
          (Finset.card_lt_card hηsub).le.trans hF_j.2.2.2⟩
        rcases Finset.mem_union.mp hF_j.1 with hK' | hB'
        · exact Finset.mem_union_left _ (hK₀_down _ hK' η hηne hηsub.subset)
        · apply Finset.mem_union_right
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB' ⊢
          obtain ⟨_, hnone, σ, hσB, hsubσ⟩ := hB'
          refine ⟨hηne, fun h0 => hnone (hηsub.subset h0), σ, hσB, ?_⟩
          intro v hv; obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
          exact hsubσ (mem_unliftLat.mpr ⟨hvB, hηsub.subset hmem⟩)
      have hηL : η ∈ L_E := List.mem_toFinset.mp (hLE_to.symm ▸ Finset.mem_sdiff.mpr ⟨hη_in_Z, hK⟩)
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hηL
      have hij : i < j := by
        by_contra hge
        have hlt_card : η.card < (L_E[j]'hj).card := Finset.card_lt_card hηsub
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
        · rw [hieq] at hlt_card; exact lt_irrefl _ hlt_card
        · have := hLE_sort j i hj hi hji; rw [hieq] at this; omega
      exact ⟨i, hij, hieq⟩
  have hLE_bdry : ∀ τ ∈ L_E, ∀ lam ∈ geomBdry τ, lam ∈ geomReal K₀ → liftΔ lam ∈ ConeC := by
    intro τ hτ lam hbdry hK₀mem
    have hZ_τ := Finset.mem_sdiff.mp (hLE_to ▸ List.mem_toFinset.mpr hτ)
    have hF_τ := Finset.mem_filter.mp ((Finset.mem_union.mp hZ_τ.1).resolve_left hZ_τ.2)
    have hτnone : none ∉ τ := hF_τ.2.2.1
    have hτcard : τ.card ≤ n := hF_τ.2.2.2
    obtain ⟨hlam_τ, v₀, hv₀, hv₀eq⟩ := hbdry
    have hsupp_sub : bSupp lam ⊆ τ.erase v₀ := by
      intro u hu
      rw [Finset.mem_erase]
      refine ⟨fun he => by have := (Finset.mem_filter.mp hu).2; rw [he, hv₀eq] at this; linarith,
        (mem_geomSimp_iff_bSupp hlam_τ.1).mp hlam_τ hu⟩
    have hsupp_card : (bSupp lam).card ≤ n - 1 := by
      have h1 := Finset.card_le_card hsupp_sub
      rw [Finset.card_erase_of_mem hv₀] at h1; omega
    have hnone_supp : none ∉ bSupp lam := fun h => hτnone (Finset.erase_subset _ _ (hsupp_sub h))
    have hlam_inf0 : lam none = 0 := hlam_τ.2 none hτnone
    obtain ⟨s, hsK₀, hs_sub⟩ := (mem_geomReal_iff hlam_τ.1).mp hK₀mem
    have hK₀s := (Finset.mem_filter.mp hsK₀).2
    have hSW : ∃ σ ∈ White, unliftLat (bSupp lam) ⊆ kuhnSet σ.1 σ.2 := by
      have hunlift : unliftLat (bSupp lam) ⊆ unliftLat s := fun v hv => by
        obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv; exact mem_unliftLat.mpr ⟨hvB, hs_sub hmem⟩
      rcases hK₀s.2 with ⟨_, σ, hσW, hsubW⟩ | ⟨_, _, hemp | ⟨σ, hσW, hsubW⟩⟩
      · exact ⟨σ, hσW, hunlift.trans hsubW⟩
      · obtain ⟨σw, hσw⟩ := hWhite_ne
        refine ⟨σw, hσw, fun v hv => ?_⟩
        obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
        have : (some ⟨v, hvB⟩ : VertS n N) ∈ s.erase none :=
          Finset.mem_erase.mpr ⟨Option.some_ne_none _, hs_sub hmem⟩
        rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
      · exact ⟨σ, hσW, hunlift.trans hsubW⟩
    refine ⟨liftΔ_mem_Delta hlam_τ.1, hlam_inf0, unliftLat (bSupp lam),
      by rw [card_unliftLat_eq hnone_supp]; exact hsupp_card, hSW, fun v hv => ?_⟩
    exact mem_unliftLat.mpr ⟨v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨ψ, hψ_cont, hψ_eq_K₀, hψ_C⟩ := extend_list_into_cone K₀ hK₀_down (none : VertY n N)
    ConeC hConeC_Delta hP_in_ConeC hConeC_cone liftΔ continuous_liftΔ.continuousOn
    L_E hLE_ne hLE_notK₀ hLE_nd hLE_sort hLE_faces hLE_bdry
  have hZ_eq : K₀ ∪ L_E.toFinset = Z := by
    rw [hLE_to]; exact Finset.union_sdiff_of_subset Finset.subset_union_left
  rw [hZ_eq] at hψ_cont
  refine ⟨ψ, hψ_cont, hψ_eq_K₀, fun τ hτ lam hlam => ?_⟩
  exact hψ_C τ (List.mem_toFinset.mp (hLE_to.symm ▸ hτ)) lam hlam
private lemma exists_radContr_map {n N : ℕ} [NeZero n] (hn : 2 ≤ n) (hN4 : 4 ≤ N)
    (Black : Finset (KuhnIdx n)) (hBlack_sub : Black ⊆ topQ n N)
    (hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ))
    (σ₀ : KuhnIdx n) (hσ₀_Black : σ₀ ∈ Black) :
    let White := topQ n N \ Black
    let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
    ∃ radContr : Space n × ℝ → (VertS n N → ℝ),
      ContinuousOn radContr (W ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
        radContr (x, t) ∈ geomReal ((SAllCplx n N Black).erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black)))) ∧
      (∀ x ∈ W, radContr (x, 0) = embedPhi n N x) ∧
      (∀ x ∈ W, radContr (x, 1) = deltaPt (none : VertS n N)) ∧
      (∀ y : Space n, (∀ i : Fin n, -(N : ℝ) ≤ y i ∧ y i ≤ (N : ℝ)) → embedPhi n N y ∈ Delta (VertS n N)) := by
  classical
  have hn_pos : 0 < n := by omega
  let White := topQ n N \ Black
  let B : Set (Space n) := ⋃ σ ∈ Black, kuhnSimp σ.1 σ.2
  let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
  let K₀ := K0Cplx n N White
  let S_all := SAllCplx n N Black
  have hWhite_sub : White ⊆ topQ n N := Finset.sdiff_subset
  have hQ_eq : {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} = B ∪ W := by
    ext x; constructor
    · intro hx
      obtain ⟨c, π, hc, hxσ⟩ := exists_kuhnSimp_mem_cube N (by omega) hx
      by_cases hb : (c, π) ∈ Black
      · exact Or.inl (mem_iUnion₂.mpr ⟨(c, π), hb, hxσ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(c, π), Finset.mem_sdiff.mpr ⟨mem_topQ.mpr hc, hb⟩, hxσ⟩)
    · rintro (hx | hx)
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hBlack_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hWhite_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
  let b₀ : Space n := barycenter σ₀.1 σ₀.2
  have hb₀_int : ∀ i : Fin n, -(N : ℝ) < b₀ i ∧ b₀ i < (N : ℝ) := by
    intro i
    have hint := hBlack_int σ₀ hσ₀_Black i
    have hmem := (barycenter_mem_intKuhnSimp σ₀.1 σ₀.2).1 i
    have h1 : -(N : ℝ) ≤ (σ₀.1 i : ℝ) := by exact_mod_cast (show -(N : ℤ) ≤ σ₀.1 i by omega)
    have h2 : (σ₀.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ₀.1 i + 1 ≤ (N : ℤ) by omega)
    constructor <;> linarith
  have hW_not_int0 : ∀ x ∈ W, x ∉ intKuhnSimp σ₀.1 σ₀.2 := by
    intro x hxW hxint
    obtain ⟨σ, hσW, hxσ⟩ := mem_iUnion₂.mp hxW
    have hc_eq : σ.1 = σ₀.1 := by
      funext i
      have h1 := hxσ.1 i; have h2 := hxint.1 i
      have hlt1 : (σ₀.1 i : ℝ) < (σ.1 i : ℝ) + 1 := by linarith
      have hlt2 : (σ.1 i : ℝ) < (σ₀.1 i : ℝ) + 1 := by linarith
      have hi1 : σ₀.1 i < σ.1 i + 1 := by exact_mod_cast hlt1
      have hi2 : σ.1 i < σ₀.1 i + 1 := by exact_mod_cast hlt2
      omega
    have hπ_eq : σ.2 = σ₀.2 := by
      ext j
      have hmono : ∀ a b : Fin n, a < b → σ₀.2.symm (σ.2 a) < σ₀.2.symm (σ.2 b) := by
        intro a b hab
        by_contra hge
        have hlt : σ₀.2.symm (σ.2 b) < σ₀.2.symm (σ.2 a) :=
          lt_of_le_of_ne (not_lt.mp hge) fun he => hab.ne (σ.2.injective (σ₀.2.symm.injective he.symm))
        have hstrict := hxint.2 _ _ hlt
        simp only [Equiv.apply_symm_apply] at hstrict
        have hweak := hxσ.2 a b hab.le
        rw [hc_eq] at hweak
        linarith
      have hge_id : ∀ a : Fin n, a.val ≤ (σ₀.2.symm (σ.2 a)).val := by
        have haux : ∀ m : ℕ, ∀ hm : m < n, m ≤ (σ₀.2.symm (σ.2 ⟨m, hm⟩)).val := by
          intro m; induction m with
          | zero => intro _; exact Nat.zero_le _
          | succ m ihm =>
            intro hm
            have h1 := ihm (by omega)
            have h2 := hmono ⟨m, by omega⟩ ⟨m + 1, hm⟩ (by change m < m + 1; omega)
            change (σ₀.2.symm (σ.2 ⟨m, by omega⟩)).val < (σ₀.2.symm (σ.2 ⟨m + 1, hm⟩)).val at h2
            omega
        intro a; exact haux a.val a.isLt
      have hle_id : ∀ a : Fin n, (σ₀.2.symm (σ.2 a)).val ≤ a.val := by
        intro a; by_contra hgt
        have hsum : ∑ i : Fin n, (σ₀.2.symm (σ.2 i)).val = ∑ i : Fin n, i.val :=
          Equiv.sum_comp (σ.2.trans σ₀.2.symm) Fin.val
        have hlt := Finset.sum_lt_sum (fun i _ => hge_id i) ⟨a, Finset.mem_univ _, not_le.mp hgt⟩
        omega
      have heq : σ₀.2.symm (σ.2 j) = j := Fin.ext (le_antisymm (hle_id j) (hge_id j))
      exact congrArg Fin.val (by simpa using congrArg σ₀.2 heq)
    have hσeq : σ = σ₀ := Prod.ext hc_eq hπ_eq
    exact (Finset.mem_sdiff.mp hσW).2 (hσeq ▸ hσ₀_Black)
  have hcont_embedPhi : Continuous (embedPhi n N) := continuous_embedPhi n N
  have hembedPhi_mem : ∀ y : Space n, (∀ i : Fin n, -(N : ℝ) ≤ y i ∧ y i ≤ (N : ℝ)) →
      embedPhi n N y ∈ Delta (VertS n N) ∧
      ∃ σ, ∃ hσ : σ ∈ topQ n N, bSupp (embedPhi n N y) ⊆ liftKuhn σ hσ ∧ y ∈ kuhnSimp σ.1 σ.2 := by
    intro y hy
    obtain ⟨c, π, hc, hyσ⟩ := exists_kuhnSimp_mem_cube N (by omega) hy
    have htop : (c, π) ∈ topQ n N := mem_topQ.mpr hc
    have hsupp : bSupp (embedPhi n N y) ⊆ liftKuhn (c, π) htop := by
      intro u hu
      have hpos := (Finset.mem_filter.mp hu).2
      cases u with
      | none => simp [embedPhi] at hpos
      | some v =>
        rw [mem_liftLat]
        refine ⟨v, rfl, ?_⟩
        by_contra hnot
        linarith [phi_eq_zero_of_notMem_kuhnSet hyσ hnot]
    have hsum1 : ∑ u : VertS n N, embedPhi n N y u = 1 := by
      rw [Fintype.sum_option]
      simp only [embedPhi, zero_add]
      have hsub := kuhnSet_subset_boxLat htop
      have hsum_box : ∑ v : BoxVert n N, phi v.1 y = ∑ v ∈ kuhnSet c π, phi v y := by
        rw [Finset.sum_coe_sort (boxLat n N) (fun v => phi v y)]
        symm
        exact Finset.sum_subset hsub fun v _ hnv => phi_eq_zero_of_notMem_kuhnSet hyσ hnv
      rw [hsum_box, sum_phi_kuhnSet hyσ]
    exact ⟨⟨fun u => by cases u with | none => exact le_rfl | some v => exact phi_nonneg v.1 y, hsum1⟩,
      (c, π), htop, hsupp, hyσ⟩
  have hsupp_ne_σ₀ : ∀ y : Space n, y ∉ intKuhnSimp σ₀.1 σ₀.2 →
      bSupp (embedPhi n N y) ≠ liftKuhn σ₀ (hBlack_sub hσ₀_Black) := by
    intro y hynot heq
    apply hynot
    have hpos_all : ∀ k : Fin (n + 1), 0 < phi (kuhnVert σ₀.1 σ₀.2 k) y := fun k => by
      have hvB : kuhnVert σ₀.1 σ₀.2 k ∈ boxLat n N :=
        kuhnSet_subset_boxLat (hBlack_sub hσ₀_Black) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hu : (some ⟨kuhnVert σ₀.1 σ₀.2 k, hvB⟩ : VertS n N) ∈ liftKuhn σ₀ (hBlack_sub hσ₀_Black) :=
        mem_liftLat.mpr ⟨⟨_, hvB⟩, rfl, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      rw [← heq] at hu
      exact (Finset.mem_filter.mp hu).2
    have hbounds : ∀ i : Fin n, (σ₀.1 i : ℝ) < y i ∧ y i < (σ₀.1 i : ℝ) + 1 := by
      have h0 := hpos_all 0
      have hn' := hpos_all ⟨n, Nat.lt_succ_self n⟩
      unfold phi at h0 hn'
      rw [lt_max_iff] at h0 hn'
      have h0' := h0.resolve_left (lt_irrefl 0)
      have hn'' := hn'.resolve_left (lt_irrefl 0)
      intro i
      have hsup0 := Finset.le_sup' (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 0 j : ℝ)) (Finset.mem_univ i)
      have hinfn := Finset.inf'_le (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ j : ℝ)) (Finset.mem_univ i)
      have hk0_i : (kuhnVert σ₀.1 σ₀.2 0 i : ℝ) = (σ₀.1 i : ℝ) := by simp [kuhnVert]
      have hkn_i : (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ i : ℝ) = (σ₀.1 i : ℝ) + 1 := by
        simp [kuhnVert, (σ₀.2.symm i).isLt]
      rw [hk0_i] at hsup0
      rw [hkn_i] at hinfn
      have hlow : 0 < y i - (σ₀.1 i : ℝ) := by
        have h1 : 0 < 1 + Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ j : ℝ)) := by
          linarith [min_le_right 1 (1 + Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ j : ℝ))),
            le_max_left 0 (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨n, Nat.lt_succ_self n⟩ j : ℝ)))]
        linarith
      have hhigh : y i - (σ₀.1 i : ℝ) < 1 := by
        have h1 : Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 0 j : ℝ)) < 1 := by
          linarith [min_le_left 1 (1 + Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 0 j : ℝ))),
            le_max_right 0 (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 0 j : ℝ)))]
        linarith
      exact ⟨by linarith, by linarith⟩
    refine ⟨hbounds, fun a b hab => ?_⟩
    have hk := hpos_all ⟨b.val, by omega⟩
    unfold phi at hk
    rw [lt_max_iff] at hk
    have hk' := hk.resolve_left (lt_irrefl 0)
    have hinfk := Finset.inf'_le (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ))
      (Finset.mem_univ (σ₀.2 a))
    have hsupk := Finset.le_sup' (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ))
      (Finset.mem_univ (σ₀.2 b))
    have ha_lt : a.val < b.val := hab
    have hka_i : (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ (σ₀.2 a) : ℝ) = (σ₀.1 (σ₀.2 a) : ℝ) + 1 := by
      simp [kuhnVert, ha_lt]
    have hkb_i : (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ (σ₀.2 b) : ℝ) = (σ₀.1 (σ₀.2 b) : ℝ) := by
      simp [kuhnVert]
    rw [hka_i] at hinfk
    rw [hkb_i] at hsupk
    have hlt_is : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ)) <
        1 + Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ)) := by
      linarith [min_le_right 1 (1 + Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ))),
        le_max_right 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n => y j - (kuhnVert σ₀.1 σ₀.2 ⟨b.val, by omega⟩ j : ℝ)))]
    linarith
  let pushPt (x : Space n) (t : ℝ) : Space n :=
    b₀ + (1 + min 1 (2 * t) * ((cubeGauge N b₀ x)⁻¹ - 1)) • (x - b₀)
  let radContr (p : Space n × ℝ) : VertS n N → ℝ :=
    let w := max 0 (2 * p.2 - 1)
    fun u => (1 - w) * embedPhi n N (pushPt p.1 p.2) u + w * deltaPt (none : VertS n N) u
  have hrad_cont : ContinuousOn radContr (W ×ˢ Icc (0 : ℝ) 1) := by
    have hpush_cont : ContinuousOn (fun p : Space n × ℝ => pushPt p.1 p.2) (W ×ˢ Icc (0 : ℝ) 1) := by
      intro ⟨x, t⟩ ⟨hxW, _⟩
      have hne : x ≠ b₀ := fun h => hW_not_int0 x hxW (h ▸ barycenter_mem_intKuhnSimp σ₀.1 σ₀.2)
      have hgne : cubeGauge N b₀ x ≠ 0 := (cubeGauge_pos_of_ne hb₀_int hne).ne'
      have hg_at : ContinuousAt (fun p : Space n × ℝ => cubeGauge N b₀ p.1) (x, t) :=
        (continuous_cubeGauge N b₀).comp continuous_fst |>.continuousAt
      have hsc : ContinuousAt (fun p : Space n × ℝ =>
          1 + min 1 (2 * p.2) * ((cubeGauge N b₀ p.1)⁻¹ - 1)) (x, t) :=
        continuousAt_const.add
          ((continuousAt_const.min (continuousAt_const.mul continuous_snd.continuousAt)).mul
            ((hg_at.inv₀ hgne).sub continuousAt_const))
      exact (continuousAt_const.add (hsc.smul (continuous_fst.continuousAt.sub continuousAt_const))).continuousWithinAt
    rw [continuousOn_pi]
    intro u
    have hw : Continuous (fun p : Space n × ℝ => max (0 : ℝ) (2 * p.2 - 1)) :=
      continuous_const.max ((continuous_const.mul continuous_snd).sub continuous_const)
    have h1 : ContinuousOn (fun p : Space n × ℝ => embedPhi n N (pushPt p.1 p.2) u) (W ×ˢ Icc 0 1) :=
      ((continuous_apply u).comp hcont_embedPhi).comp_continuousOn hpush_cont
    exact ((continuous_const.sub hw).continuousOn.mul h1).add
      ((hw.mul continuous_const).continuousOn)
  have hrad_maps : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
      radContr (x, t) ∈ geomReal (S_all.erase (liftKuhn σ₀ (hBlack_sub hσ₀_Black))) := by
    intro x hxW t ⟨ht0, ht1⟩
    have hxQ : ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ) := by
      have : x ∈ B ∪ W := Or.inr hxW; rwa [← hQ_eq] at this
    have hgx_le : cubeGauge N b₀ x ≤ 1 := (cubeGauge_le_one_iff hb₀_int).mpr hxQ
    have hne : x ≠ b₀ := fun h => hW_not_int0 x hxW (h ▸ barycenter_mem_intKuhnSimp σ₀.1 σ₀.2)
    have hgx_pos : 0 < cubeGauge N b₀ x := cubeGauge_pos_of_ne hb₀_int hne
    have hinv_ge : 1 ≤ (cubeGauge N b₀ x)⁻¹ := one_le_inv₀ hgx_pos |>.mpr hgx_le
    let s := 1 + min 1 (2 * t) * ((cubeGauge N b₀ x)⁻¹ - 1)
    have hs_ge1 : 1 ≤ s := by
      have : 0 ≤ min 1 (2 * t) := le_min zero_le_one (by linarith)
      nlinarith
    have hs_le : s ≤ (cubeGauge N b₀ x)⁻¹ := by
      have : min 1 (2 * t) ≤ 1 := min_le_left _ _
      nlinarith
    have hpush_Q : ∀ i : Fin n, -(N : ℝ) ≤ pushPt x t i ∧ pushPt x t i ≤ (N : ℝ) := by
      have hscale := (cubeGauge_scale_eq_one hb₀_int hne).1
      have hconv : pushPt x t =
          (1 - min 1 (2 * t)) • x + min 1 (2 * t) • (b₀ + (cubeGauge N b₀ x)⁻¹ • (x - b₀)) := by
        dsimp only [pushPt]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      intro i
      rw [hconv]
      have hm0 : 0 ≤ min 1 (2 * t) := le_min zero_le_one (by linarith)
      have hm1 : min 1 (2 * t) ≤ 1 := min_le_left _ _
      have h1 := hxQ i; have h2 := hscale i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2 ⊢
      constructor <;> nlinarith
    obtain ⟨hembD, σ, hσtop, hσsupp, hpush_mem⟩ := hembedPhi_mem (pushPt x t) hpush_Q
    by_cases ht_half : t ≤ 1 / 2
    · have hw0 : max (0 : ℝ) (2 * t - 1) = 0 := max_eq_left (by linarith)
      have hrad_eq : radContr (x, t) = embedPhi n N (pushPt x t) := by
        funext u; simp [radContr, hw0]
      rw [hrad_eq]
      have hnot_int : pushPt x t ∉ intKuhnSimp σ₀.1 σ₀.2 :=
        ray_out_notMem_intKuhnSimp (hW_not_int0 x hxW) hs_ge1
      have hne_σ₀ : bSupp (embedPhi n N (pushPt x t)) ≠ liftKuhn σ₀ (hBlack_sub hσ₀_Black) :=
        hsupp_ne_σ₀ _ hnot_int
      have hsupp_ne : (bSupp (embedPhi n N (pushPt x t))).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∀ u, embedPhi n N (pushPt x t) u = 0 := fun u => le_antisymm (by
          by_contra hpos
          have : u ∈ bSupp (embedPhi n N (pushPt x t)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hpos⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this) (hembD.1 u)
        linarith [hembD.2, Finset.sum_eq_zero (s := Finset.univ) fun u _ => h0 u]
      have hsupp_in_all : bSupp (embedPhi n N (pushPt x t)) ∈ S_all := by
        by_cases hB : σ ∈ Black
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hsupp_ne, (subset_liftLat_iff.mp hσsupp).1, σ, hB,
              (subset_liftLat_iff.mp hσsupp).2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hsupp_ne, Or.inl ⟨(subset_liftLat_iff.mp hσsupp).1, σ,
              Finset.mem_sdiff.mpr ⟨hσtop, hB⟩, (subset_liftLat_iff.mp hσsupp).2⟩⟩)
      exact (mem_geomReal_iff hembD).mpr
        ⟨bSupp (embedPhi n N (pushPt x t)), Finset.mem_erase.mpr ⟨hne_σ₀, hsupp_in_all⟩, le_rfl⟩
    · 
      have hmin1 : min 1 (2 * t) = 1 := min_eq_left (by linarith)
      have hpush_bdry : pushPt x t = b₀ + (cubeGauge N b₀ x)⁻¹ • (x - b₀) := by
        dsimp only [pushPt]; rw [hmin1]; congr 1; ring_nf
      obtain ⟨_, i_b, hi_b⟩ := cubeGauge_scale_eq_one hb₀_int hne
      rw [← hpush_bdry] at hi_b
      have hbdry_face : OnOneBdryFace N (unliftLat (bSupp (embedPhi n N (pushPt x t)))) := by
        rcases hi_b with hhi | hlo
        · refine ⟨i_b, Or.inl fun v hv => ?_⟩
          obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
          have hvpos : 0 < phi v (pushPt x t) := (Finset.mem_filter.mp hmem).2
          have hvle : v i_b ≤ (N : ℤ) := (mem_boxLat.mp hvB i_b).2
          by_contra hne'
          have hlt : v i_b + 1 ≤ (N : ℤ) := by omega
          have hltR : (v i_b : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
          have hsup := Finset.le_sup' (fun j : Fin n => pushPt x t j - (v j : ℝ)) (Finset.mem_univ i_b)
          have h1 : (1 : ℝ) ≤ pushPt x t i_b - (v i_b : ℝ) := by linarith
          unfold phi at hvpos
          have : min 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))) -
              max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))) ≤ 0 := by
            linarith [min_le_left 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))),
              le_max_right 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ)))]
          linarith [max_eq_left this]
        · refine ⟨i_b, Or.inr fun v hv => ?_⟩
          obtain ⟨hvB, hmem⟩ := mem_unliftLat.mp hv
          have hvpos : 0 < phi v (pushPt x t) := (Finset.mem_filter.mp hmem).2
          have hvge : -(N : ℤ) ≤ v i_b := (mem_boxLat.mp hvB i_b).1
          by_contra hne'
          have hgt : -(N : ℤ) + 1 ≤ v i_b := by omega
          have hgtR : -(N : ℝ) + 1 ≤ (v i_b : ℝ) := by exact_mod_cast hgt
          have hinf := Finset.inf'_le (fun j : Fin n => pushPt x t j - (v j : ℝ)) (Finset.mem_univ i_b)
          have h1 : 1 + (pushPt x t i_b - (v i_b : ℝ)) ≤ 0 := by linarith
          unfold phi at hvpos
          have : min 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))) -
              max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))) ≤ 0 := by
            linarith [min_le_right 1 (1 + Finset.univ.inf' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ))),
              le_max_left 0 (Finset.univ.sup' Finset.univ_nonempty (fun j => pushPt x t j - (v j : ℝ)))]
          linarith [max_eq_left this]
      have hσW : σ ∈ White := by
        refine Finset.mem_sdiff.mpr ⟨hσtop, fun hB => ?_⟩
        have hint := hBlack_int σ hB i_b
        have hmem := hpush_mem.1 i_b
        have h1 : -(N : ℝ) + 2 ≤ (σ.1 i_b : ℝ) := by exact_mod_cast hint.1
        have h2 : (σ.1 i_b : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hint.2
        rcases hi_b with hhi | hlo <;> linarith
      let w := max (0 : ℝ) (2 * t - 1)
      have hw0 : 0 < w := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hw1 : w ≤ 1 := max_le zero_le_one (by linarith)
      have hradD : radContr (x, t) ∈ Delta (VertS n N) := by
        refine ⟨fun u => ?_, ?_⟩
        · dsimp only [radContr]
          have h1 := hembD.1 u; have h2 := (deltaPt_mem_Delta (none : VertS n N)).1 u
          nlinarith
        · dsimp only [radContr]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hembD.2,
            (deltaPt_mem_Delta (none : VertS n N)).2]
          ring
      let τ := insert (none : VertS n N) (bSupp (embedPhi n N (pushPt x t)))
      have hunlift_τ : unliftLat τ = unliftLat (bSupp (embedPhi n N (pushPt x t))) := by
        ext v; simp [τ, unliftLat]
      have hτK₀ : τ ∈ K₀ := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨Finset.mem_insert_self _ _,
          hunlift_τ ▸ hbdry_face, Or.inr ⟨σ, hσW, hunlift_τ ▸ (subset_liftLat_iff.mp hσsupp).2⟩⟩⟩
      have hτ_ne_σ₀ : τ ≠ liftKuhn σ₀ (hBlack_sub hσ₀_Black) := fun he => by
        have h0 : (none : VertS n N) ∈ liftKuhn σ₀ (hBlack_sub hσ₀_Black) := by
          rw [← he]; exact Finset.mem_insert_self none _
        exact none_notMem_liftLat h0
      have hrad_sub : bSupp (radContr (x, t)) ⊆ τ := by
        intro u hu
        have hpos := (Finset.mem_filter.mp hu).2
        cases u with
        | none => exact Finset.mem_insert_self _ _
        | some v =>
          apply Finset.mem_insert_of_mem
          dsimp only [bSupp]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [radContr, deltaPt, Option.some_ne_none, ↓reduceIte, mul_zero, add_zero] at hpos
          by_contra hle; push Not at hle
          have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - w by linarith) hle
          linarith
      exact (mem_geomReal_iff hradD).mpr
        ⟨τ, Finset.mem_erase.mpr ⟨hτ_ne_σ₀, Finset.mem_union_left _ hτK₀⟩, hrad_sub⟩
  refine ⟨radContr, hrad_cont, hrad_maps, ?_, ?_, fun y hy => (hembedPhi_mem y hy).1⟩
  · intro x _; funext u; simp [radContr, pushPt]
  · intro x _; funext u; dsimp only [radContr]; norm_num
private lemma exists_phi_map {n N : ℕ} [NeZero n] (hn : 2 ≤ n) (hN4 : 4 ≤ N)
    (Black : Finset (KuhnIdx n)) (hBlack_sub : Black ⊆ topQ n N)
    (hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ))
    (L_B : List (KuhnIdx n)) (hLB_nd : L_B.Nodup) (hLB_to : L_B.toFinset = Black)
    (hLB_len_pos : 0 < L_B.length)
    (hLB_tree : ∀ (j : ℕ) (hj : j < L_B.length), 0 < j →
      ∃ p, ∃ hp : p < j, FacetAdj (L_B[p]'(hp.trans hj)) (L_B[j]'hj)) :
    let White := topQ n N \ Black
    let B : Set (Space n) := ⋃ σ ∈ Black, kuhnSimp σ.1 σ.2
    let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
    ∃ Φ : Space n → (VertY n N → ℝ),
      ContinuousOn Φ W ∧
      (∀ x ∈ W,
        Φ x ∈ Delta (VertY n N) ∧
        (∃ σ ∈ White, ∀ v : BoxVert n N, 0 < Φ x (some (some v)) → v.1 ∈ kuhnSet σ.1 σ.2) ∧
        (0 < Φ x none → (Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).card ≤ n - 1) ∧
        (0 < Φ x (some none) →
          OnOneBdryFace N ((Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).image Subtype.val))) ∧
      (∀ x ∈ W, x ∈ B → Φ x = liftΔ (embedPhi n N x)) ∧
      (∀ x ∈ W, Real.sqrt (n : ℝ) ≤ Metric.infDist x B → Φ x = deltaPt (some none : VertY n N)) := by
  classical
  have hn_pos : 0 < n := by omega
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let White := topQ n N \ Black
  let B : Set (Space n) := ⋃ σ ∈ Black, kuhnSimp σ.1 σ.2
  let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
  let K₀ := K0Cplx n N White
  let Z := ZCplx n N Black
  have hWhite_sub : White ⊆ topQ n N := Finset.sdiff_subset
  have hWhite_ne : White.Nonempty := by
    let c_bdry : Lat n := fun _ => (N : ℤ) - 1
    have htop : (c_bdry, 1) ∈ topQ n N := mem_topQ.mpr fun _ => by dsimp [c_bdry]; omega
    have hnotB : (c_bdry, 1) ∉ Black := fun hB => by
      have := hBlack_int (c_bdry, 1) hB ⟨0, hn_pos⟩; dsimp [c_bdry] at this; omega
    exact ⟨(c_bdry, 1), Finset.mem_sdiff.mpr ⟨htop, hnotB⟩⟩
  have hQ_eq : {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} = B ∪ W := by
    ext x; constructor
    · intro hx
      obtain ⟨c, π, hc, hxσ⟩ := exists_kuhnSimp_mem_cube N (by omega) hx
      by_cases hb : (c, π) ∈ Black
      · exact Or.inl (mem_iUnion₂.mpr ⟨(c, π), hb, hxσ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(c, π), Finset.mem_sdiff.mpr ⟨mem_topQ.mpr hc, hb⟩, hxσ⟩)
    · rintro (hx | hx)
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hBlack_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hWhite_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
  let σ₀ := L_B[0]'hLB_len_pos
  have hσ₀_Black : σ₀ ∈ Black := by
    rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hLB_len_pos)
  obtain ⟨r, hr_cont, _, hr_fix, hr_maps⟩ :=
    exists_collapse_retraction hn Black hBlack_sub hBlack_int L_B hLB_nd hLB_to hLB_len_pos hLB_tree
  obtain ⟨ψ, hψ_cont, hψ_eq_K₀, hψ_C⟩ :=
    exists_cone_extension hn hN4 Black hBlack_int
  obtain ⟨radContr, hrad_cont, hrad_maps, hrad_0, hrad_1, hembedD⟩ :=
    exists_radContr_map hn hN4 Black hBlack_sub hBlack_int σ₀ hσ₀_Black
  let timeFn (x : Space n) : ℝ := min 1 (Metric.infDist x B / Real.sqrt (n : ℝ))
  have htime_cont : Continuous timeFn :=
    continuous_const.min ((Metric.continuous_infDist_pt B).div_const _)
  have htime_mem : ∀ x : Space n, timeFn x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_min zero_le_one (div_nonneg Metric.infDist_nonneg hsqn_pos.le), min_le_left _ _⟩
  let Φ (x : Space n) : VertY n N → ℝ := ψ (r (radContr (x, timeFn x)))
  have hΦ_cont : ContinuousOn Φ W := by
    have h1 : ContinuousOn (fun x : Space n => radContr (x, timeFn x)) W :=
      hrad_cont.comp (continuous_id.prodMk htime_cont).continuousOn fun x hx => ⟨hx, htime_mem x⟩
    have h2 : ContinuousOn (fun x : Space n => r (radContr (x, timeFn x))) W :=
      hr_cont.comp_continuousOn h1
    refine hψ_cont.comp h2 fun x hx => ?_
    exact hr_maps _ (hrad_maps x hx (timeFn x) (htime_mem x))
  have hΦ_props : ∀ x ∈ W,
      Φ x ∈ Delta (VertY n N) ∧
      (∃ σ ∈ White, ∀ v : BoxVert n N, 0 < Φ x (some (some v)) → v.1 ∈ kuhnSet σ.1 σ.2) ∧
      (0 < Φ x none → (Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).card ≤ n - 1) ∧
      (0 < Φ x (some none) →
        OnOneBdryFace N ((Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).image Subtype.val)) := by
    intro x hxW
    let lam := r (radContr (x, timeFn x))
    have hlam_Z : lam ∈ geomReal Z := hr_maps _ (hrad_maps x hxW (timeFn x) (htime_mem x))
    by_cases hK₀ : lam ∈ geomReal K₀
    · have hΦeq : Φ x = liftΔ lam := hψ_eq_K₀ lam hK₀
      rw [hΦeq]
      obtain ⟨s, hsK₀, hlams⟩ := mem_iUnion₂.mp hK₀
      have hs_spec := (Finset.mem_filter.mp hsK₀).2
      have hlamD := hlams.1
      have hP0 : liftΔ lam none = 0 := rfl
      refine ⟨liftΔ_mem_Delta hlamD, ?_, fun h => by linarith, fun hinf => ?_⟩
      · rcases hs_spec.2 with ⟨_, σ, hσW, hsub⟩ | ⟨_, _, hemp | ⟨σ, hσW, hsub⟩⟩
        · refine ⟨σ, hσW, fun v hv => hsub (mem_unliftLat.mpr ⟨v.2, (mem_geomSimp_iff_bSupp hlamD).mp hlams
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩)⟩
        · obtain ⟨σw, hσw⟩ := hWhite_ne
          refine ⟨σw, hσw, fun v hv => ?_⟩
          have hmem_s : (some v : VertS n N) ∈ s :=
            (mem_geomSimp_iff_bSupp hlamD).mp hlams (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
          have : (some v : VertS n N) ∈ s.erase none := Finset.mem_erase.mpr ⟨Option.some_ne_none _, hmem_s⟩
          rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
        · refine ⟨σ, hσW, fun v hv => hsub (mem_unliftLat.mpr ⟨v.2, (mem_geomSimp_iff_bSupp hlamD).mp hlams
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩)⟩
      · rcases hs_spec.2 with ⟨hnone, _, _, _⟩ | ⟨_, hface, _⟩
        · exfalso; have := hlams.2 none hnone; change lam none = 0 at this; change 0 < lam none at hinf; linarith
        · obtain ⟨i, hi | hi⟩ := hface
          · refine ⟨i, Or.inl fun v hv => ?_⟩
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            have hwpos : 0 < lam (some w) := (Finset.mem_filter.mp hw).2
            exact hi w.1 (mem_unliftLat.mpr ⟨w.2, (mem_geomSimp_iff_bSupp hlamD).mp hlams
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwpos⟩)⟩)
          · refine ⟨i, Or.inr fun v hv => ?_⟩
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            have hwpos : 0 < lam (some w) := (Finset.mem_filter.mp hw).2
            exact hi w.1 (mem_unliftLat.mpr ⟨w.2, (mem_geomSimp_iff_bSupp hlamD).mp hlams
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwpos⟩)⟩)
    · 
      obtain ⟨s, hsZ, hlams⟩ := mem_iUnion₂.mp hlam_Z
      have hsNotK₀ : s ∉ K₀ := fun h => hK₀ (mem_iUnion₂.mpr ⟨s, h, hlams⟩)
      obtain ⟨hD, hinf0, S, hScard, ⟨σw, hσw, hSW⟩, hΦS⟩ := hψ_C s (Finset.mem_sdiff.mpr ⟨hsZ, hsNotK₀⟩) lam hlams
      refine ⟨hD, ⟨σw, hσw, fun v hv => hSW (hΦS v hv)⟩, fun _ => ?_, fun hinf => by linarith⟩
      have hinj : Function.Injective (Subtype.val : BoxVert n N → Lat n) := Subtype.val_injective
      calc (Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).card
          = ((Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).image Subtype.val).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ S.card := Finset.card_le_card fun y hy => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
            exact hΦS v (Finset.mem_filter.mp hv).2
        _ ≤ n - 1 := hScard
  have hΦ_on_B : ∀ x ∈ W, x ∈ B → Φ x = liftΔ (embedPhi n N x) := by
    intro x hxW hxB
    have htime0 : timeFn x = 0 := by
      simp only [timeFn, Metric.infDist_zero_of_mem hxB, zero_div]
      exact min_eq_right zero_le_one
    have hrad0 : radContr (x, timeFn x) = embedPhi n N x := by
      rw [htime0]; exact hrad_0 x hxW
    have hxQ : ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ) := by
      have : x ∈ B ∪ W := Or.inr hxW; rwa [← hQ_eq] at this
    have hembD := hembedD x hxQ
    obtain ⟨σw, hσw, hxσw⟩ := mem_iUnion₂.mp hxW
    have hsupp_w : bSupp (embedPhi n N x) ⊆ liftKuhn σw (hWhite_sub hσw) := by
      intro u hu
      have hpos := (Finset.mem_filter.mp hu).2
      cases u with
      | none => simp [embedPhi] at hpos
      | some v =>
        rw [mem_liftLat]; refine ⟨v, rfl, ?_⟩
        by_contra hnot; linarith [phi_eq_zero_of_notMem_kuhnSet hxσw hnot]
    have hK₀_mem : embedPhi n N x ∈ geomReal K₀ := by
      have hsupp_ne : (bSupp (embedPhi n N x)).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : ∀ u, embedPhi n N x u = 0 := fun u => le_antisymm (by
          by_contra hpos
          have : u ∈ bSupp (embedPhi n N x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hpos⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this) (hembD.1 u)
        linarith [hembD.2, Finset.sum_eq_zero (s := Finset.univ) fun u _ => h0 u]
      have hinK₀ : bSupp (embedPhi n N x) ∈ K₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hsupp_ne, Or.inl ⟨(subset_liftLat_iff.mp hsupp_w).1, σw, hσw,
          (subset_liftLat_iff.mp hsupp_w).2⟩⟩
      exact (mem_geomReal_iff hembD).mpr ⟨bSupp (embedPhi n N x), hinK₀, le_rfl⟩
    dsimp only [Φ]
    rw [hrad0, hr_fix _ hK₀_mem, hψ_eq_K₀ _ hK₀_mem]
  have hΦ_far : ∀ x ∈ W, Real.sqrt (n : ℝ) ≤ Metric.infDist x B →
      Φ x = deltaPt (some none : VertY n N) := by
    intro x hxW hfar
    have htime1 : timeFn x = 1 := min_eq_left ((one_le_div hsqn_pos).mpr hfar)
    have hrad1 : radContr (x, timeFn x) = deltaPt (none : VertS n N) := by
      rw [htime1]; exact hrad_1 x hxW
    have hinf_K₀ : deltaPt (none : VertS n N) ∈ geomReal K₀ := by
      have h0inK₀ : ({none} : Finset (VertS n N)) ∈ K₀ := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.singleton_nonempty none,
          Or.inr ⟨Finset.mem_singleton_self none, ⟨⟨0, hn_pos⟩, Or.inl fun v hv => by
            simp [unliftLat] at hv⟩, Or.inl (by simp)⟩⟩
      refine mem_iUnion₂.mpr ⟨{none}, h0inK₀, deltaPt_mem_Delta none, fun u hu => ?_⟩
      simp [deltaPt, show u ≠ none from fun h => hu (Finset.mem_singleton.mpr h)]
    dsimp only [Φ]
    rw [hrad1, hr_fix _ hinf_K₀, hψ_eq_K₀ _ hinf_K₀]
    funext w; cases w with
    | none => rfl
    | some u => cases u <;> rfl
  exact ⟨Φ, hΦ_cont, hΦ_props, hΦ_on_B, hΦ_far⟩
private theorem h2_unit_grid (n : ℕ) (hn : 2 ≤ n)
    (U K C₀ : Set (Space n)) (_hU : IsOpen U) (_hK : IsCompact K) (hKne : K.Nonempty)
    (hC₀ : IsCompact C₀) (hC₀conn : IsConnected C₀) (hKC₀ : K ⊆ C₀)
    (hC₀U : ∀ y ∈ C₀, ball y (4 * Real.sqrt (n : ℝ)) ⊆ U)
    (_hKball : ∀ y ∈ K, ball y (2 * Real.sqrt (n : ℝ)) ⊆ C₀)
    (R : ℝ) (_hR : 0 < R) :
    ∃ (m : ℕ) (I D : Set (Space n)) (V : Fin m → Set (Space n)) (q : Fin m → Space n),
      IsOpen I ∧ K ⊆ I ∧ closure I ⊆ D ∧ IsCompact D ∧ D ⊆ U ∧
      (∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧ closure (V i) ⊆ U \ K) ∧
      (∀ x ∈ D, x ∈ I ∨ ∃ i, x ∈ V i) ∧
      ∀ (x : Space n) (a : ℝ) (w : Fin m → ℝ),
        0 ≤ a → (x ∉ I → a = 0) → (∀ i, 0 ≤ w i) → (∀ i, x ∉ V i → w i = 0) →
        let s := a + ∑ i, w i
        let z := s⁻¹ • (a • x + ∑ i, w i • q i)
        0 < s →
        (x ∈ D → x ∉ K → z ∉ K) ∧
        (x ∉ D → ‖z‖ ≤ R → ∃ A : Finset (Fin m), A.card < n ∧ ∀ i ∉ A, x ∉ closure (V i)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hn_pos : 0 < n := by omega
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨M, hM⟩ := hC₀.isBounded.subset_closedBall (0 : Space n)
  let N : ℕ := max 4 (Nat.ceil (max (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4)))
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN_R : R + 1 < (N : ℝ) := by
    have h1 : max (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4) ≤ (N : ℝ) := by
      have hle : Nat.ceil (max (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4)) ≤ N := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    linarith [le_max_left (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4)]
  have hN_C₀ : ∀ y ∈ C₀, ∀ i : Fin n,
      -(N : ℝ) + 4 * Real.sqrt (n : ℝ) + 3 ≤ y i ∧ y i ≤ (N : ℝ) - 4 * Real.sqrt (n : ℝ) - 3 := by
    intro y hy i
    have hnorm : ‖y‖ ≤ M := by
      have := Metric.mem_closedBall.mp (hM hy); rwa [dist_zero_right] at this
    have hcoord : |y i| ≤ max M 0 :=
      (PiLp.norm_apply_le y i).trans (hnorm.trans (le_max_left M 0))
    have hle : max M 0 + 4 * Real.sqrt (n : ℝ) + 4 ≤ (N : ℝ) := by
      have h1 : Nat.ceil (max (R + 2) (max M 0 + 4 * Real.sqrt (n : ℝ) + 4)) ≤ N := le_max_right _ _
      exact (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast h1))
    obtain ⟨h1, h2⟩ := abs_le.mp hcoord
    constructor <;> linarith
  let Black : Finset (KuhnIdx n) :=
    (topQ n N).filter (fun σ => (kuhnSimp σ.1 σ.2 ∩ C₀).Nonempty)
  let White : Finset (KuhnIdx n) := topQ n N \ Black
  let B : Set (Space n) := ⋃ σ ∈ Black, kuhnSimp σ.1 σ.2
  let W : Set (Space n) := ⋃ σ ∈ White, kuhnSimp σ.1 σ.2
  have hBlack_sub : Black ⊆ topQ n N := Finset.filter_subset _ _
  have hWhite_sub : White ⊆ topQ n N := Finset.sdiff_subset
  have hBlack_int : ∀ σ ∈ Black, ∀ i : Fin n, -(N : ℤ) + 2 ≤ σ.1 i ∧ σ.1 i + 2 ≤ (N : ℤ) := by
    intro σ hσ i
    obtain ⟨y, hyσ, hyC₀⟩ := (Finset.mem_filter.mp hσ).2
    have hyi := hN_C₀ y hyC₀ i
    have hσi := hyσ.1 i
    have h1 : -(N : ℝ) + 2 ≤ (σ.1 i : ℝ) := by linarith
    have h2 : (σ.1 i : ℝ) + 2 ≤ (N : ℝ) := by linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hBlack_ne : Black.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hKne
    have hyC : y₀ ∈ C₀ := hKC₀ hy₀
    have hcube : ∀ i : Fin n, -(N : ℝ) ≤ y₀ i ∧ y₀ i ≤ (N : ℝ) := fun i => by
      have := hN_C₀ y₀ hyC i; constructor <;> linarith
    obtain ⟨c, π, hc, hy⟩ := exists_kuhnSimp_mem_cube N (by omega) hcube
    exact ⟨(c, π), Finset.mem_filter.mpr ⟨mem_topQ.mpr hc, ⟨y₀, hy, hyC⟩⟩⟩
  have hB_closed : IsClosed B :=
    Black.finite_toSet.isClosed_biUnion fun σ _ => isClosed_kuhnSimp σ.1 σ.2
  have hW_closed : IsClosed W :=
    White.finite_toSet.isClosed_biUnion fun σ _ => isClosed_kuhnSimp σ.1 σ.2
  have hQ_eq : {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} = B ∪ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, π, hc, hxσ⟩ := exists_kuhnSimp_mem_cube N (by omega) hx
      have htop : (c, π) ∈ topQ n N := mem_topQ.mpr hc
      by_cases hb : (c, π) ∈ Black
      · exact Or.inl (mem_iUnion₂.mpr ⟨(c, π), hb, hxσ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(c, π), Finset.mem_sdiff.mpr ⟨htop, hb⟩, hxσ⟩)
    · rintro (hx | hx)
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hBlack_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
      · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
        intro i; have hci := mem_topQ.mp (hWhite_sub hσ) i; have hxi := hxσ.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by exact_mod_cast hci.1
        have h2 : (σ.1 i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show σ.1 i + 1 ≤ (N : ℤ) by omega)
        constructor <;> linarith
  have hQ_compact : IsCompact {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
        (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall (0 : Space n)]
      refine ⟨(N : ℝ) * Real.sqrt (n : ℝ), fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, (N : ℝ) ^ 2) := by
            apply Real.sqrt_le_sqrt; apply Finset.sum_le_sum; intro i _
            rw [Real.norm_eq_abs]
            have hi := hx i
            have habs : |x i| ≤ (N : ℝ) := abs_le.mpr ⟨hi.1, hi.2⟩
            nlinarith [abs_nonneg (x i), sq_abs (x i)]
        _ = Real.sqrt ((n : ℝ) * (N : ℝ) ^ 2) := by simp
        _ = (N : ℝ) * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (Nat.cast_nonneg N), mul_comm]
  have hB_compact : IsCompact B :=
    hQ_compact.of_isClosed_subset hB_closed (hQ_eq ▸ subset_union_left)
  have hW_compact : IsCompact W :=
    hQ_compact.of_isClosed_subset hW_closed (hQ_eq ▸ subset_union_right)
  have hB_ne : B.Nonempty := by
    obtain ⟨σ, hσ⟩ := hBlack_ne
    obtain ⟨y, hy, _⟩ := (Finset.mem_filter.mp hσ).2
    exact ⟨y, mem_iUnion₂.mpr ⟨σ, hσ, hy⟩⟩
  have hKB : K ⊆ B := by
    intro y hy
    have hyC := hKC₀ hy
    obtain ⟨c, π, hc, hyσ⟩ := exists_kuhnSimp_mem_cube N (by omega)
      (fun i => by have := hN_C₀ y hyC i; constructor <;> linarith)
    exact mem_iUnion₂.mpr ⟨(c, π), Finset.mem_filter.mpr ⟨mem_topQ.mpr hc, ⟨y, hyσ, hyC⟩⟩, hyσ⟩
  have hW_disj_K : ∀ x ∈ W, x ∉ K := by
    intro x hx hxK
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp hx
    have hσB : σ ∈ Black := Finset.mem_filter.mpr ⟨hWhite_sub hσ, ⟨x, hxσ, hKC₀ hxK⟩⟩
    exact (Finset.mem_sdiff.mp hσ).2 hσB
  have hB_margin : ∀ x : Space n, Metric.infDist x B < 2 * Real.sqrt (n : ℝ) →
      x ∈ U ∧ ∀ i : Fin n, -(N : ℝ) < x i ∧ x i < (N : ℝ) := by
    intro x hx
    obtain ⟨b, hbB, hxb⟩ := (Metric.infDist_lt_iff hB_ne).mp hx
    obtain ⟨σ, hσ, hbσ⟩ := mem_iUnion₂.mp hbB
    obtain ⟨y, hyσ, hyC⟩ := (Finset.mem_filter.mp hσ).2
    have hby : dist b y ≤ Real.sqrt (n : ℝ) := kuhnSimp_diam_le hbσ hyσ
    have hxy : dist x y < 3 * Real.sqrt (n : ℝ) := by
      calc dist x y ≤ dist x b + dist b y := dist_triangle x b y
        _ < 2 * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := by linarith
        _ = 3 * Real.sqrt (n : ℝ) := by ring
    refine ⟨hC₀U y hyC (Metric.mem_ball.mpr (by linarith)), fun i => ?_⟩
    have hcoord : |x i - y i| ≤ dist x y := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (x - y) i
    have hyi := hN_C₀ y hyC i
    obtain ⟨h1, h2⟩ := abs_le.mp hcoord
    constructor <;> linarith
  have hBlack_conn : ∀ σ₁ ∈ Black, ∀ σ₂ ∈ Black,
      Relation.ReflTransGen (fun a b => a ∈ Black ∧ b ∈ Black ∧ FacetAdj a b) σ₁ σ₂ := by
    intro σ₁ hσ₁ σ₂ hσ₂
    let Comp : Finset (KuhnIdx n) :=
      Black.filter (fun σ => Relation.ReflTransGen (fun a b => a ∈ Black ∧ b ∈ Black ∧ FacetAdj a b) σ₁ σ)
    by_contra hnot
    have hσ₂_not : σ₂ ∈ Black \ Comp :=
      Finset.mem_sdiff.mpr ⟨hσ₂, fun h => hnot (Finset.mem_filter.mp h).2⟩
    have hσ₁_in : σ₁ ∈ Comp :=
      Finset.mem_filter.mpr ⟨hσ₁, Relation.ReflTransGen.refl⟩
    let S₁ : Set (Space n) := ⋃ σ ∈ Comp, kuhnSimp σ.1 σ.2
    let S₂ : Set (Space n) := ⋃ σ ∈ Black \ Comp, kuhnSimp σ.1 σ.2
    have hS₁c : IsClosed S₁ := Comp.finite_toSet.isClosed_biUnion fun σ _ => isClosed_kuhnSimp σ.1 σ.2
    have hS₂c : IsClosed S₂ := (Black \ Comp).finite_toSet.isClosed_biUnion fun σ _ => isClosed_kuhnSimp σ.1 σ.2
    have hC₀cov : C₀ ⊆ S₁ ∪ S₂ := by
      intro y hy
      obtain ⟨c, π, hc, hyσ⟩ := exists_kuhnSimp_mem_cube N (by omega)
        (fun i => by have := hN_C₀ y hy i; constructor <;> linarith)
      have hb : (c, π) ∈ Black := Finset.mem_filter.mpr ⟨mem_topQ.mpr hc, ⟨y, hyσ, hy⟩⟩
      by_cases hcomp : (c, π) ∈ Comp
      · exact Or.inl (mem_iUnion₂.mpr ⟨(c, π), hcomp, hyσ⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨(c, π), Finset.mem_sdiff.mpr ⟨hb, hcomp⟩, hyσ⟩)
    have hne1 : (C₀ ∩ S₁).Nonempty := by
      obtain ⟨y, hyσ, hyC⟩ := (Finset.mem_filter.mp hσ₁).2
      exact ⟨y, hyC, mem_iUnion₂.mpr ⟨σ₁, hσ₁_in, hyσ⟩⟩
    have hne2 : (C₀ ∩ S₂).Nonempty := by
      obtain ⟨y, hyσ, hyC⟩ := (Finset.mem_filter.mp hσ₂).2
      exact ⟨y, hyC, mem_iUnion₂.mpr ⟨σ₂, hσ₂_not, hyσ⟩⟩
    have hmeet : (C₀ ∩ (S₁ ∩ S₂)).Nonempty := by
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have h1 := hC₀conn.isPreconnected S₁ᶜ S₂ᶜ hS₁c.isOpen_compl hS₂c.isOpen_compl
      have hdisj' : Disjoint (C₀ ∩ S₁) (C₀ ∩ S₂) := by
        rw [Set.disjoint_iff]; intro y ⟨⟨hyC, hy1⟩, ⟨_, hy2⟩⟩
        have : y ∈ C₀ ∩ (S₁ ∩ S₂) := ⟨hyC, hy1, hy2⟩
        rw [hdisj] at this; exact this
      have hcov_open : C₀ ⊆ S₂ᶜ ∪ S₁ᶜ := fun y hy => by
        by_cases h2 : y ∈ S₂
        · right; intro h1; have : y ∈ C₀ ∩ (S₁ ∩ S₂) := ⟨hy, h1, h2⟩; rw [hdisj] at this; exact this
        · exact Or.inl h2
      have hne1' : (C₀ ∩ S₂ᶜ).Nonempty := by
        obtain ⟨y, hyC, hy1⟩ := hne1
        refine ⟨y, hyC, fun hy2 => ?_⟩
        have : y ∈ C₀ ∩ (S₁ ∩ S₂) := ⟨hyC, hy1, hy2⟩; rw [hdisj] at this; exact this
      have hne2' : (C₀ ∩ S₁ᶜ).Nonempty := by
        obtain ⟨y, hyC, hy2⟩ := hne2
        refine ⟨y, hyC, fun hy1 => ?_⟩
        have : y ∈ C₀ ∩ (S₁ ∩ S₂) := ⟨hyC, hy1, hy2⟩; rw [hdisj] at this; exact this
      obtain ⟨y, hyC, hy2c, hy1c⟩ :=
        hC₀conn.isPreconnected S₂ᶜ S₁ᶜ hS₂c.isOpen_compl hS₁c.isOpen_compl hcov_open hne1' hne2'
      rcases hC₀cov hyC with h1 | h2
      · exact hy1c h1
      · exact hy2c h2
    obtain ⟨p, hpC, hp1, hp2⟩ := hmeet
    obtain ⟨σ_a, hσ_a, hp_a⟩ := mem_iUnion₂.mp hp1
    obtain ⟨σ_b, hσ_b, hp_b⟩ := mem_iUnion₂.mp hp2
    let τ : Finset (Lat n) := (kuhnSet σ_a.1 σ_a.2).filter (fun v => 0 < phi v p)
    have hτne : τ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∀ v ∈ kuhnSet σ_a.1 σ_a.2, phi v p = 0 := fun v hv => by
        apply le_antisymm _ (phi_nonneg v p)
        by_contra hpos
        have : v ∈ τ := Finset.mem_filter.mpr ⟨hv, not_le.mp hpos⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have hsum0 : ∑ v ∈ kuhnSet σ_a.1 σ_a.2, phi v p = 0 := Finset.sum_eq_zero h0
      linarith [sum_phi_kuhnSet hp_a]
    have hτ_a : τ ⊆ kuhnSet σ_a.1 σ_a.2 := Finset.filter_subset _ _
    have hτ_b : τ ⊆ kuhnSet σ_b.1 σ_b.2 := by
      intro v hv
      have hvpos := (Finset.mem_filter.mp hv).2
      by_contra hnotb
      linarith [phi_eq_zero_of_notMem_kuhnSet hp_b hnotb]
    have hstar_Black : ∀ σ : KuhnIdx n, τ ⊆ kuhnSet σ.1 σ.2 → σ ∈ Black := by
      intro σ hτσ
      have hsum_τ : ∑ v ∈ τ, phi v p = 1 := by
        rw [← sum_phi_kuhnSet hp_a]
        exact Finset.sum_subset hτ_a fun v hv hnv => by
          apply le_antisymm _ (phi_nonneg v p)
          by_contra hpos; exact hnv (Finset.mem_filter.mpr ⟨hv, not_le.mp hpos⟩)
      have hp_eq : ∑ v ∈ τ, phi v p • latToSpace v = p := by
        calc ∑ v ∈ τ, phi v p • latToSpace v
            = ∑ v ∈ kuhnSet σ_a.1 σ_a.2, phi v p • latToSpace v :=
              Finset.sum_subset hτ_a fun v hv hnv => by
                have h0 : phi v p = 0 := by
                  apply le_antisymm _ (phi_nonneg v p)
                  by_contra hpos; exact hnv (Finset.mem_filter.mpr ⟨hv, not_le.mp hpos⟩)
                rw [h0, zero_smul]
          _ = p := sum_phi_smul_kuhnSet hp_a
      have hp_mem : p ∈ kuhnSimp σ.1 σ.2 := by
        rw [← hp_eq]
        exact (convex_kuhnSimp σ.1 σ.2).sum_mem (fun v _ => phi_nonneg v p) hsum_τ
          (fun v hv => latToSpace_mem_kuhnSimp_of_mem (hτσ hv))
      have htop : σ ∈ topQ n N := by
        rw [mem_topQ]
        intro i
        have hpi := hN_C₀ p hpC i
        have hσi := hp_mem.1 i
        have h1 : -(N : ℝ) ≤ (σ.1 i : ℝ) := by linarith
        have h2 : (σ.1 i : ℝ) < (N : ℝ) := by linarith
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      exact Finset.mem_filter.mpr ⟨htop, ⟨p, hp_mem, hpC⟩⟩
    have hchain := star_facet_connected hn_pos τ hτne σ_a σ_b hτ_a hτ_b
    have hlift_B : ∀ a b : KuhnIdx n,
        Relation.ReflTransGen (fun x y => τ ⊆ kuhnSet x.1 x.2 ∧ τ ⊆ kuhnSet y.1 y.2 ∧ FacetAdj x y) a b →
        Relation.ReflTransGen (fun x y => x ∈ Black ∧ y ∈ Black ∧ FacetAdj x y) a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact ih.tail ⟨hstar_Black _ hstep.1, hstar_Black _ hstep.2.1, hstep.2.2⟩
    have hchain_B : Relation.ReflTransGen (fun a b => a ∈ Black ∧ b ∈ Black ∧ FacetAdj a b) σ_a σ_b :=
      hlift_B σ_a σ_b hchain
    have hσ_b_in : σ_b ∈ Comp :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hσ_b).1,
        (Finset.mem_filter.mp hσ_a).2.trans hchain_B⟩
    exact (Finset.mem_sdiff.mp hσ_b).2 hσ_b_in
  obtain ⟨L_B, hLB_nd, hLB_to, hLB_ne, hLB_tree⟩ :=
    exists_spanning_order FacetAdj Black hBlack_ne hBlack_conn
  have hLB_len_pos : 0 < L_B.length := List.length_pos_of_ne_nil hLB_ne
  let σ₀ : KuhnIdx n := L_B[0]'hLB_len_pos
  have hσ₀_Black : σ₀ ∈ Black := by
    rw [← hLB_to]; exact List.mem_toFinset.mpr (List.getElem_mem hLB_len_pos)
  obtain ⟨Φ, hΦ_cont, hΦ_props, hΦ_on_B, hΦ_far⟩ :=
    exists_phi_map hn hN4 Black hBlack_sub hBlack_int L_B hLB_nd hLB_to hLB_len_pos hLB_tree
  let ε : ℝ := 1 / ((n : ℝ) + 4)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
  have hε_pig : ε < (1 - 2 * ε) / ((n : ℝ) + 1) := by
    dsimp [ε]
    have hd1 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have hd2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have h1 : 1 - 2 * (1 / ((n : ℝ) + 4)) = ((n : ℝ) + 2) / ((n : ℝ) + 4) := by field_simp; ring
    rw [h1]
    have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 4) * ((n : ℝ) + 4) = (n : ℝ) + 2 := div_mul_cancel₀ _ hd1.ne'
    linarith
  have hδ₁_ex : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < Real.sqrt (n : ℝ) / 2 ∧
      ∀ x ∈ W, Metric.infDist x B ≤ δ₁ →
        (∀ v : BoxVert n N, |Φ x (some (some v)) - phi v.1 x| < ε) ∧
        Φ x none ≤ ε ∧ Φ x (some none) ≤ ε := by
    let BadSet : Set (Space n) :=
      {x ∈ W | (∃ v : BoxVert n N, ε ≤ |Φ x (some (some v)) - phi v.1 x|) ∨
               ε < Φ x none ∨ ε < Φ x (some none)}
    let BadClosed : Set (Space n) :=
      {x ∈ W | (∃ v : BoxVert n N, ε ≤ |Φ x (some (some v)) - phi v.1 x|) ∨
               ε / 2 ≤ Φ x none ∨ ε / 2 ≤ Φ x (some none)}
    have hBC_closed : IsClosed BadClosed := by
      have h1 : IsClosed (⋃ v : BoxVert n N,
          {x ∈ W | ε ≤ |Φ x (some (some v)) - phi v.1 x|}) :=
        isClosed_iUnion_of_finite fun v => by
          have hc : ContinuousOn (fun x => |Φ x (some (some v)) - phi v.1 x|) W :=
            (((continuous_apply (some (some v))).comp_continuousOn hΦ_cont).sub
              (continuous_phi v.1).continuousOn).abs
          exact hc.preimage_isClosed_of_isClosed hW_closed isClosed_Ici
      have h2 : IsClosed {x ∈ W | ε / 2 ≤ Φ x none} :=
        ((continuous_apply none).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
          hW_closed isClosed_Ici
      have h3 : IsClosed {x ∈ W | ε / 2 ≤ Φ x (some none)} :=
        ((continuous_apply (some none)).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
          hW_closed isClosed_Ici
      have heq : BadClosed = (⋃ v : BoxVert n N, {x ∈ W | ε ≤ |Φ x (some (some v)) - phi v.1 x|}) ∪
          {x ∈ W | ε / 2 ≤ Φ x none} ∪ {x ∈ W | ε / 2 ≤ Φ x (some none)} := by
        ext x; simp only [BadClosed, mem_union, mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨hxW, ⟨v, hv⟩ | hP | hinf⟩
          · exact Or.inl (Or.inl ⟨v, hxW, hv⟩)
          · exact Or.inl (Or.inr ⟨hxW, hP⟩)
          · exact Or.inr ⟨hxW, hinf⟩
        · rintro ((⟨v, hxW, hv⟩ | ⟨hxW, hP⟩) | ⟨hxW, hinf⟩)
          · exact ⟨hxW, Or.inl ⟨v, hv⟩⟩
          · exact ⟨hxW, Or.inr (Or.inl hP)⟩
          · exact ⟨hxW, Or.inr (Or.inr hinf)⟩
      rw [heq]; exact (h1.union h2).union h3
    have hBC_compact : IsCompact BadClosed :=
      hW_compact.of_isClosed_subset hBC_closed fun _ h => h.1
    have hBC_disj : ∀ x ∈ BadClosed, 0 < Metric.infDist x B := by
      intro x ⟨hxW, hbad⟩
      by_contra hle
      have h0 : Metric.infDist x B = 0 := le_antisymm (not_lt.mp hle) Metric.infDist_nonneg
      have hxB : x ∈ B := by
        rw [← hB_closed.closure_eq]; exact (Metric.mem_closure_iff_infDist_zero hB_ne).mpr h0
      have hΦx := hΦ_on_B x hxW hxB
      rcases hbad with ⟨v, hv⟩ | hP | hinf
      · rw [hΦx] at hv; simp [liftΔ, embedPhi] at hv; linarith
      · rw [hΦx] at hP; simp [liftΔ] at hP; linarith
      · rw [hΦx] at hinf; simp [liftΔ, embedPhi] at hinf; linarith
    by_cases hBC_ne : BadClosed.Nonempty
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := hBC_compact.exists_isMinOn hBC_ne
        (Metric.continuous_infDist_pt B).continuousOn
      have hmin_pos : 0 < Metric.infDist x₀ B := hBC_disj x₀ hx₀
      refine ⟨min (Real.sqrt (n : ℝ) / 4) (Metric.infDist x₀ B / 2), by positivity,
        lt_of_le_of_lt (min_le_left _ _) (by linarith), fun x hxW hle => ?_⟩
      have hx_not_BC : x ∉ BadClosed := fun hxBC => by
        have h1 : Metric.infDist x₀ B ≤ Metric.infDist x B := hx₀_min hxBC
        have h2 : Metric.infDist x B ≤ Metric.infDist x₀ B / 2 := hle.trans (min_le_right _ _)
        linarith
      simp only [BadClosed, mem_ofPred_eq, hxW, true_and, not_or, not_exists, not_le] at hx_not_BC
      exact ⟨hx_not_BC.1, by linarith [hx_not_BC.2.1], by linarith [hx_not_BC.2.2]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hBC_ne
      refine ⟨Real.sqrt (n : ℝ) / 4, by positivity, by linarith, fun x hxW _ => ?_⟩
      have hx_not_BC : x ∉ BadClosed := by rw [hBC_ne]; exact Set.notMem_empty x
      simp only [BadClosed, mem_ofPred_eq, hxW, true_and, not_or, not_exists, not_le] at hx_not_BC
      exact ⟨hx_not_BC.1, by linarith [hx_not_BC.2.1], by linarith [hx_not_BC.2.2]⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_close⟩ := hδ₁_ex
  let m := Fintype.card (BoxVert n N)
  let e : Fin m ≃ BoxVert n N := (Fintype.equivFin (BoxVert n N)).symm
  let I : Set (Space n) := {x : Space n | Metric.infDist x B < δ₁}
  let O_open : Set (Space n) :=
    {x : Space n | (∀ j : Fin n, -(N : ℝ) < x j ∧ x j < (N : ℝ)) ∧
      x ∉ B ∧ δ₁ / 2 < Metric.infDist x B}
  let V : Fin m → Set (Space n) := fun i =>
    {x ∈ O_open | ε < Φ x (some (some (e i)))}
  let q : Fin m → Space n := fun i => latToSpace (e i).1
  let D : Set (Space n) :=
    closure I ∪ {x ∈ W | Φ x none ≤ ε ∧ Φ x (some none) ≤ ε}
  have hI_open : IsOpen I := isOpen_lt (Metric.continuous_infDist_pt B) continuous_const
  have hI_cl_sub : closure I ⊆ {x : Space n | Metric.infDist x B ≤ δ₁} :=
    closure_minimal (fun x (hx : Metric.infDist x B < δ₁) => (le_of_lt hx : Metric.infDist x B ≤ δ₁)) (isClosed_le (Metric.continuous_infDist_pt B) continuous_const)
  have hO_open : IsOpen O_open := by
    have h1 : IsOpen {x : Space n | ∀ j : Fin n, -(N : ℝ) < x j ∧ x j < (N : ℝ)} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j =>
        (isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).inter
        (isOpen_lt (EuclideanSpace.proj j).continuous continuous_const)
    exact h1.inter (hB_closed.isOpen_compl.inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt B)))
  have hO_sub_W : O_open ⊆ W := by
    intro x ⟨hcube, hxnotB, _⟩
    have hxQ : x ∈ B ∪ W := hQ_eq ▸ fun j => ⟨(hcube j).1.le, (hcube j).2.le⟩
    exact hxQ.resolve_left hxnotB
  have hV_open : ∀ i : Fin m, IsOpen (V i) := by
    intro i
    have hcont_O : ContinuousOn (fun x => Φ x (some (some (e i)))) O_open :=
      ((continuous_apply (some (some (e i)))).comp_continuousOn hΦ_cont).mono hO_sub_W
    exact hcont_O.isOpen_inter_preimage hO_open isOpen_Ioi
  have hV_sub_closed : ∀ i : Fin m,
      V i ⊆ {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B ∧ Metric.infDist x B ≤ Real.sqrt (n : ℝ) ∧
        ε ≤ Φ x (some (some (e i)))} := by
    intro i x ⟨hxO, hΦgt⟩
    have hxW := hO_sub_W hxO
    refine ⟨hxW, hxO.2.2.le, ?_, hΦgt.le⟩
    by_contra hfar
    have h1 := hΦ_far x hxW (le_of_not_ge hfar)
    rw [h1] at hΦgt; simp [deltaPt] at hΦgt; linarith
  have hV_cl_sub : ∀ i : Fin m,
      closure (V i) ⊆ {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B ∧ Metric.infDist x B ≤ Real.sqrt (n : ℝ) ∧
        ε ≤ Φ x (some (some (e i)))} := by
    intro i
    apply closure_minimal (hV_sub_closed i)
    have h1 : IsClosed {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B} :=
      hW_closed.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt B))
    have h2 : IsClosed {x ∈ W | Metric.infDist x B ≤ Real.sqrt (n : ℝ)} :=
      hW_closed.inter (isClosed_le (Metric.continuous_infDist_pt B) continuous_const)
    have h3 : IsClosed {x ∈ W | ε ≤ Φ x (some (some (e i)))} :=
      ((continuous_apply (some (some (e i)))).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
        hW_closed isClosed_Ici
    have heq : {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B ∧ Metric.infDist x B ≤ Real.sqrt (n : ℝ) ∧
        ε ≤ Φ x (some (some (e i)))} =
        {x ∈ W | δ₁ / 2 ≤ Metric.infDist x B} ∩ {x ∈ W | Metric.infDist x B ≤ Real.sqrt (n : ℝ)} ∩
        {x ∈ W | ε ≤ Φ x (some (some (e i)))} := by ext x; simp; tauto
    rw [heq]; exact (h1.inter h2).inter h3
  have hD_closed : IsClosed D := by
    have h2 : IsClosed {x ∈ W | Φ x none ≤ ε ∧ Φ x (some none) ≤ ε} := by
      have ha : IsClosed {x ∈ W | Φ x none ≤ ε} :=
        ((continuous_apply none).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
          hW_closed isClosed_Iic
      have hb : IsClosed {x ∈ W | Φ x (some none) ≤ ε} :=
        ((continuous_apply (some none)).comp_continuousOn hΦ_cont).preimage_isClosed_of_isClosed
          hW_closed isClosed_Iic
      have heq : {x ∈ W | Φ x none ≤ ε ∧ Φ x (some none) ≤ ε} =
          {x ∈ W | Φ x none ≤ ε} ∩ {x ∈ W | Φ x (some none) ≤ ε} := by ext x; simp
      rw [heq]; exact ha.inter hb
    exact isClosed_closure.union h2
  have hD_sub_Q : D ⊆ {x : Space n | ∀ i : Fin n, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} := by
    intro x hx
    rcases hx with hxI | ⟨hxW, _⟩
    · have hle : Metric.infDist x B ≤ δ₁ := hI_cl_sub hxI
      have hm := (hB_margin x (by linarith)).2
      exact fun i => ⟨(hm i).1.le, (hm i).2.le⟩
    · have : x ∈ B ∪ W := Or.inr hxW; rwa [← hQ_eq] at this
  refine ⟨m, I, D, V, q, hI_open, fun y hy => by
      change Metric.infDist y B < δ₁
      rw [Metric.infDist_zero_of_mem (hKB hy)]; exact hδ₁_pos,
    subset_union_left, hQ_compact.of_isClosed_subset hD_closed hD_sub_Q, ?_, ?_, ?_, ?_⟩
  · 
    intro x hx
    rcases hx with hxI | ⟨hxW, _, hinf_le⟩
    · have hle : Metric.infDist x B ≤ δ₁ := hI_cl_sub hxI
      exact (hB_margin x (by linarith)).1
    · have hlt : Metric.infDist x B < Real.sqrt (n : ℝ) := by
        by_contra hge
        have h1 := hΦ_far x hxW (not_lt.mp hge)
        rw [h1] at hinf_le; simp [deltaPt] at hinf_le; linarith
      exact (hB_margin x (by linarith)).1
  · 
    intro i
    refine ⟨hV_open i,
      hW_compact.of_isClosed_subset isClosed_closure ((hV_cl_sub i).trans fun _ h => h.1),
      fun x hx => ?_⟩
    obtain ⟨hxW, _, hle_sq, _⟩ := hV_cl_sub i hx
    exact ⟨(hB_margin x (by linarith)).1, hW_disj_K x hxW⟩
  · 
    intro x hxD
    by_cases hxI : x ∈ I
    · exact Or.inl hxI
    · right
      have hge_δ₁ : δ₁ ≤ Metric.infDist x B := not_lt.mp hxI
      have hnotB : x ∉ B := fun hB => by
        rw [Metric.infDist_zero_of_mem hB] at hge_δ₁; linarith
      have hxW_and_bd : x ∈ W ∧ Φ x none ≤ ε ∧ Φ x (some none) ≤ ε ∧
          Metric.infDist x B < Real.sqrt (n : ℝ) := by
        rcases hxD with hxcl | ⟨hxW, hP, hinf⟩
        · have hle : Metric.infDist x B ≤ δ₁ := hI_cl_sub hxcl
          have hm := (hB_margin x (by linarith)).2
          have hxW : x ∈ W := (hQ_eq ▸ fun j => ⟨(hm j).1.le, (hm j).2.le⟩ : x ∈ B ∪ W).resolve_left hnotB
          have hcl := hδ₁_close x hxW hle
          exact ⟨hxW, hcl.2.1, hcl.2.2, by linarith⟩
        · have hlt : Metric.infDist x B < Real.sqrt (n : ℝ) := by
            by_contra hge
            have h1 := hΦ_far x hxW (not_lt.mp hge)
            rw [h1] at hinf; simp [deltaPt] at hinf; linarith
          exact ⟨hxW, hP, hinf, hlt⟩
      obtain ⟨hxW, hP_le, hinf_le, hlt_sq⟩ := hxW_and_bd
      obtain ⟨hΦD, ⟨σw, hσw, hΦσw⟩, _, _⟩ := hΦ_props x hxW
      let S_reg : Finset (BoxVert n N) := Finset.univ.filter fun v => v.1 ∈ kuhnSet σw.1 σw.2
      have hS_card : S_reg.card ≤ n + 1 := by
        calc S_reg.card = (S_reg.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (kuhnSet σw.1 σw.2).card := Finset.card_le_card fun y hy => by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
              exact (Finset.mem_filter.mp hv).2
          _ = n + 1 := card_kuhnSet σw.1 σw.2
      have hsum_reg : ∑ v ∈ S_reg, Φ x (some (some v)) = 1 - Φ x none - Φ x (some none) := by
        have htot := hΦD.2
        rw [Fintype.sum_option, Fintype.sum_option] at htot
        have hsub_sum : ∑ v : BoxVert n N, Φ x (some (some v)) = ∑ v ∈ S_reg, Φ x (some (some v)) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ S_reg)
          intro v _ hnv
          apply le_antisymm _ (hΦD.1 (some (some v)))
          by_contra hpos
          exact hnv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦσw v (not_le.mp hpos)⟩)
        linarith
      have hex_v : ∃ v ∈ S_reg, ε < Φ x (some (some v)) := by
        by_contra hall; push Not at hall
        have hle1 : ∑ v ∈ S_reg, Φ x (some (some v)) ≤ (S_reg.card : ℝ) * ε := by
          calc ∑ v ∈ S_reg, Φ x (some (some v))
              ≤ ∑ _v ∈ S_reg, ε := Finset.sum_le_sum hall
            _ = (S_reg.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
        have hle2 : (S_reg.card : ℝ) * ε ≤ ((n : ℝ) + 1) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) hε_pos.le
        have hgt : ((n : ℝ) + 1) * ε < 1 - 2 * ε := by linarith [(lt_div_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).mp hε_pig]
        linarith
      obtain ⟨v, _, hv_gt⟩ := hex_v
      refine ⟨e.symm v, ⟨(hB_margin x (by linarith)).2, hnotB, by linarith⟩, by simpa using hv_gt⟩
  · 
    intro x a w ha ha0 hw hw0 s z hs
    constructor
    · 
      intro hxD hxnotK
      by_cases hw_all0 : ∀ i : Fin m, w i = 0
      · have hzeq : z = x := by
          have hs_eq : s = a := by dsimp only [s]; rw [Finset.sum_eq_zero fun i _ => hw_all0 i, add_zero]
          have ha_pos : 0 < a := hs_eq ▸ hs
          dsimp only [z]
          simp only [hw_all0, zero_smul, Finset.sum_const_zero, add_zero, hs_eq,
            inv_smul_smul₀ ha_pos.ne']
        rwa [hzeq]
      · push Not at hw_all0
        obtain ⟨i₀, hi₀⟩ := hw_all0
        have hi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw i₀) (Ne.symm hi₀)
        have hxVi₀ : x ∈ V i₀ := by by_contra hnot; exact hi₀ (hw0 i₀ hnot)
        have hxW : x ∈ W := hO_sub_W hxVi₀.1
        by_cases ha_zero : a = 0
        · 
          obtain ⟨_, ⟨σw, hσw, hΦσw⟩, _, _⟩ := hΦ_props x hxW
          let Act : Finset (Fin m) := Finset.univ.filter fun i => 0 < w i
          have hsum_act : ∑ i ∈ Act, w i = ∑ i : Fin m, w i :=
            Finset.sum_subset (Finset.subset_univ Act) fun i _ hni => by
              simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
              exact le_antisymm hni (hw i)
          have hsum_w : ∑ i ∈ Act, s⁻¹ * w i = 1 := by
            have hs_eq : s = ∑ i : Fin m, w i := by dsimp only [s]; rw [ha_zero, zero_add]
            rw [← Finset.mul_sum, hsum_act, ← hs_eq]
            exact inv_mul_cancel₀ hs.ne'
          have hz_eq : z = ∑ i ∈ Act, (s⁻¹ * w i) • q i := by
            dsimp only [z]; rw [ha_zero, zero_smul, zero_add]
            have hsub_v : ∑ i : Fin m, w i • q i = ∑ i ∈ Act, w i • q i := by
              symm; apply Finset.sum_subset (Finset.subset_univ Act); intro i _ hni
              simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
              rw [le_antisymm hni (hw i), zero_smul]
            rw [hsub_v, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
          have hz_mem : z ∈ kuhnSimp σw.1 σw.2 := by
            rw [hz_eq]
            refine (convex_kuhnSimp σw.1 σw.2).sum_mem
              (fun i _ => mul_nonneg (inv_nonneg.mpr hs.le) (hw i)) hsum_w fun i hi => ?_
            have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
            have hxVi : x ∈ V i := by by_contra hnot; linarith [hw0 i hnot]
            exact latToSpace_mem_kuhnSimp_of_mem (hΦσw (e i) (lt_trans hε_pos hxVi.2))
          exact hW_disj_K z (mem_iUnion₂.mpr ⟨σw, hσw, hz_mem⟩)
        · 
          have hxI : x ∈ I := by by_contra hnot; exact ha_zero (ha0 hnot)
          have hclose := hδ₁_close x hxW (le_of_lt hxI)
          obtain ⟨σw, hσw, hxσw⟩ := mem_iUnion₂.mp hxW
          have hactive_mem : ∀ i : Fin m, 0 < w i → q i ∈ kuhnSimp σw.1 σw.2 := by
            intro i hwi
            have hxVi : x ∈ V i := by by_contra hnot; linarith [hw0 i hnot]
            have hΦgt : ε < Φ x (some (some (e i))) := hxVi.2
            have hdiff : |Φ x (some (some (e i))) - phi (e i).1 x| < ε := hclose.1 (e i)
            have hphipos : 0 < phi (e i).1 x := by linarith [(abs_lt.mp hdiff).2]
            have hin : (e i).1 ∈ kuhnSet σw.1 σw.2 := by
              by_contra hnot; linarith [phi_eq_zero_of_notMem_kuhnSet hxσw hnot]
            exact latToSpace_mem_kuhnSimp_of_mem hin
          let Act : Finset (Fin m) := Finset.univ.filter fun i => 0 < w i
          have hsum_act : ∑ i ∈ Act, w i = ∑ i : Fin m, w i :=
            Finset.sum_subset (Finset.subset_univ Act) fun i _ hni => by
              simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
              exact le_antisymm hni (hw i)
          have hsum_w_pos : 0 < ∑ i ∈ Act, w i := by
            rw [hsum_act]
            exact lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i₀))
          let wsum := ∑ i ∈ Act, w i
          let z_q : Space n := ∑ i ∈ Act, (wsum⁻¹ * w i) • q i
          have hz_q_mem : z_q ∈ kuhnSimp σw.1 σw.2 := by
            refine (convex_kuhnSimp σw.1 σw.2).sum_mem
              (fun i _ => mul_nonneg (inv_nonneg.mpr hsum_w_pos.le) (hw i))
              (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hsum_w_pos.ne')
              (fun i hi => hactive_mem i (Finset.mem_filter.mp hi).2)
          have hsum_vec : ∑ i : Fin m, w i • q i = wsum • z_q := by
            have hsub_v : ∑ i : Fin m, w i • q i = ∑ i ∈ Act, w i • q i := by
              symm; apply Finset.sum_subset (Finset.subset_univ Act); intro i _ hni
              simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
              rw [le_antisymm hni (hw i), zero_smul]
            rw [hsub_v]; dsimp only [z_q]; rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_inv_cancel_left₀ hsum_w_pos.ne']
          have hz_eq : z = (s⁻¹ * a) • x + (s⁻¹ * wsum) • z_q := by
            dsimp only [z]; rw [hsum_vec, smul_add, smul_smul, smul_smul]
          have hz_mem : z ∈ kuhnSimp σw.1 σw.2 := by
            rw [hz_eq]
            exact convex_kuhnSimp σw.1 σw.2 hxσw hz_q_mem
              (mul_nonneg (inv_nonneg.mpr hs.le) ha)
              (mul_nonneg (inv_nonneg.mpr hs.le) hsum_w_pos.le)
              (by have hs_eq : a + wsum = s := by dsimp only [s, wsum]; rw [hsum_act]
                  rw [← mul_add, hs_eq]; exact inv_mul_cancel₀ hs.ne')
          exact hW_disj_K z (mem_iUnion₂.mpr ⟨σw, hσw, hz_mem⟩)
    · 
      intro hxnotD hzR
      have hxnotI : x ∉ I := fun h => hxnotD (Or.inl (subset_closure h))
      have ha_zero : a = 0 := ha0 hxnotI
      have hsum_pos : 0 < ∑ i : Fin m, w i := by
        dsimp only [s] at hs; linarith
      have hex_w : ∃ i₀ : Fin m, 0 < w i₀ := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i]
      obtain ⟨i₀, hi₀_pos⟩ := hex_w
      have hxVi₀ : x ∈ V i₀ := by by_contra hnot; linarith [hw0 i₀ hnot]
      have hxW : x ∈ W := hO_sub_W hxVi₀.1
      have hP_or_inf : ε < Φ x none ∨ ε < Φ x (some none) := by
        by_contra hle; push Not at hle
        exact hxnotD (Or.inr ⟨hxW, hle.1, hle.2⟩)
      obtain ⟨_, _, hP_card, hinf_face⟩ := hΦ_props x hxW
      rcases hP_or_inf with hP_gt | hinf_gt
      · 
        let A : Finset (Fin m) := Finset.univ.filter fun i => 0 < Φ x (some (some (e i)))
        have hA_card : A.card < n := by
          have hbij : A.card = (Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v))).card := by
            have heq : A.image e = Finset.univ.filter fun v : BoxVert n N => 0 < Φ x (some (some v)) := by
              ext v
              simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hv => ⟨e.symm v, by simpa using hv, e.apply_symm_apply v⟩⟩
            rw [← heq, Finset.card_image_of_injective _ e.injective]
          have hle := hP_card (lt_trans hε_pos hP_gt)
          omega
        refine ⟨A, hA_card, fun i hi hcl => ?_⟩
        have hge_ε := (hV_cl_sub i hcl).2.2.2
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hε_pos hge_ε⟩)
      · 
        exfalso
        obtain ⟨j_b, hj_hi | hj_lo⟩ := hinf_face (lt_trans hε_pos hinf_gt)
        · have hz_coord : z j_b = (N : ℝ) := by
            dsimp only [z]
            rw [ha_zero, zero_smul, zero_add]
            simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
              WithLp.ofLp_smul, Pi.smul_apply]
            have hterm : ∀ i : Fin m, w i * (q i) j_b = w i * (N : ℝ) := fun i => by
              by_cases hwi : w i = 0
              · simp [hwi]
              · have hxVi : x ∈ V i := by by_contra hnot; exact hwi (hw0 i hnot)
                have hΦpos : 0 < Φ x (some (some (e i))) := lt_trans hε_pos hxVi.2
                have hv_in : (e i).1 ∈ (Finset.univ.filter fun v : BoxVert n N =>
                    0 < Φ x (some (some v))).image Subtype.val :=
                  Finset.mem_image.mpr ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦpos⟩, rfl⟩
                have heqN := hj_hi (e i).1 hv_in
                simp only [q, latToSpace_apply, heqN, Int.cast_natCast]
            simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc]
            have hs_eq : s = ∑ i : Fin m, w i := by dsimp only [s]; rw [ha_zero, zero_add]
            rw [← hs_eq, inv_mul_cancel₀ hs.ne', one_mul]
          have hnorm : (N : ℝ) ≤ ‖z‖ := by
            have := PiLp.norm_apply_le z j_b
            rw [hz_coord, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)] at this
            exact this
          linarith
        · have hz_coord : z j_b = -(N : ℝ) := by
            dsimp only [z]
            rw [ha_zero, zero_smul, zero_add]
            simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
              WithLp.ofLp_smul, Pi.smul_apply]
            have hterm : ∀ i : Fin m, w i * (q i) j_b = w i * -(N : ℝ) := fun i => by
              by_cases hwi : w i = 0
              · simp [hwi]
              · have hxVi : x ∈ V i := by by_contra hnot; exact hwi (hw0 i hnot)
                have hΦpos : 0 < Φ x (some (some (e i))) := lt_trans hε_pos hxVi.2
                have hv_in : (e i).1 ∈ (Finset.univ.filter fun v : BoxVert n N =>
                    0 < Φ x (some (some v))).image Subtype.val :=
                  Finset.mem_image.mpr ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦpos⟩, rfl⟩
                have heqN := hj_lo (e i).1 hv_in
                simp only [q, latToSpace_apply, heqN, Int.cast_neg, Int.cast_natCast]
            simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc]
            have hs_eq : s = ∑ i : Fin m, w i := by dsimp only [s]; rw [ha_zero, zero_add]
            rw [← hs_eq, inv_mul_cancel₀ hs.ne', one_mul]
          have hnorm : (N : ℝ) ≤ ‖z‖ := by
            have := PiLp.norm_apply_le z j_b
            rw [hz_coord, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)] at this
            exact this
          linarith
theorem h2_main : OMA.R_mo_115427_R2.H2 := by
  intro n hn U hU hUconn K hK hKU hnv R hR
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨c, hcU⟩ := hUconn.nonempty
    exact hnv ⟨c, hcU, fun y hy => by rw [hemp] at hy; exact False.elim hy⟩
  obtain ⟨C₀, hC₀comp, hC₀conn, hC₀U, hKint⟩ :=
    exists_compact_connected_carrier hU hUconn hK hKU hKne
  obtain ⟨δU, hδU_pos, hδU_sub⟩ := exists_pos_ball_subset_of_isCompact hC₀comp hU hC₀U
  obtain ⟨δK, hδK_pos, hδK_sub⟩ :=
    exists_pos_ball_subset_of_isCompact hK isOpen_interior hKint
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let h : ℝ := min (δU / (5 * Real.sqrt (n : ℝ))) (δK / (3 * Real.sqrt (n : ℝ)))
  have hh_pos : 0 < h := by positivity
  let sc : Space n ≃ₜ Space n := Homeomorph.smulOfNeZero h⁻¹ (inv_ne_zero hh_pos.ne')
  let sc_back : Space n ≃ₜ Space n := Homeomorph.smulOfNeZero h hh_pos.ne'
  have hsc_inv : ∀ x : Space n, sc_back (sc x) = x := fun x => smul_inv_smul₀ hh_pos.ne' x
  have hsc_inv' : ∀ x : Space n, sc (sc_back x) = x := fun x => inv_smul_smul₀ hh_pos.ne' x
  have hdist_sc : ∀ x y : Space n, dist (sc_back x) (sc_back y) = h * dist x y := fun x y => by
    change dist (h • x) (h • y) = h * dist x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hh_pos]
  let U' := sc '' U
  let K' := sc '' K
  let C₀' := sc '' C₀
  have hU'_open : IsOpen U' := sc.isOpenMap U hU
  have hK'_comp : IsCompact K' := hK.image sc.continuous
  have hK'_ne : K'.Nonempty := hKne.image sc
  have hC₀'_comp : IsCompact C₀' := hC₀comp.image sc.continuous
  have hC₀'_conn : IsConnected C₀' := hC₀conn.image sc sc.continuous.continuousOn
  have hKC₀' : K' ⊆ C₀' := image_mono (hKint.trans interior_subset)
  have hC₀'U' : ∀ y ∈ C₀', ball y (4 * Real.sqrt (n : ℝ)) ⊆ U' := by
    rintro _ ⟨y, hyC₀, rfl⟩ z hz
    have h1 : dist (sc_back z) y < δU := by
      have hz' : dist z (sc y) < 4 * Real.sqrt (n : ℝ) := Metric.mem_ball.mp hz
      rw [← hsc_inv y, hdist_sc]
      have hle : h ≤ δU / (5 * Real.sqrt (n : ℝ)) := min_le_left _ _
      calc h * dist z (sc y) < h * (4 * Real.sqrt (n : ℝ)) := mul_lt_mul_of_pos_left hz' hh_pos
        _ ≤ (δU / (5 * Real.sqrt (n : ℝ))) * (4 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (4 / 5) * δU := by field_simp
        _ < δU := by linarith
    exact ⟨sc_back z, hδU_sub y hyC₀ (Metric.mem_ball.mpr h1), hsc_inv' z⟩
  have hK'ball : ∀ y ∈ K', ball y (2 * Real.sqrt (n : ℝ)) ⊆ C₀' := by
    rintro _ ⟨y, hyK, rfl⟩ z hz
    have h1 : dist (sc_back z) y < δK := by
      have hz' : dist z (sc y) < 2 * Real.sqrt (n : ℝ) := Metric.mem_ball.mp hz
      rw [← hsc_inv y, hdist_sc]
      have hle : h ≤ δK / (3 * Real.sqrt (n : ℝ)) := min_le_right _ _
      calc h * dist z (sc y) < h * (2 * Real.sqrt (n : ℝ)) := mul_lt_mul_of_pos_left hz' hh_pos
        _ ≤ (δK / (3 * Real.sqrt (n : ℝ))) * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 / 3) * δK := by field_simp
        _ < δK := by linarith
    exact ⟨sc_back z, interior_subset (hδK_sub y hyK (Metric.mem_ball.mpr h1)), hsc_inv' z⟩
  obtain ⟨m, I', D', V', q', hI'_o, hKI', hclI', hD'_c, hD'U', hV', hcov', hrule'⟩ :=
    h2_unit_grid n hn U' K' C₀' hU'_open hK'_comp hK'_ne hC₀'_comp hC₀'_conn hKC₀'
      hC₀'U' hK'ball (h⁻¹ * R) (by positivity)
  refine ⟨m, sc_back '' I', sc_back '' D', fun i => sc_back '' V' i, fun i => sc_back (q' i),
    sc_back.isOpenMap _ hI'_o, ?_, ?_, hD'_c.image sc_back.continuous, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨sc x, hKI' ⟨x, hx, rfl⟩, hsc_inv x⟩
  · rw [← sc_back.image_closure]; exact image_mono hclI'
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxU, rfl⟩ := hD'U' hy
    rwa [hsc_inv x]
  · intro i
    refine ⟨sc_back.isOpenMap _ (hV' i).1, ?_, ?_⟩
    · rw [← sc_back.image_closure]; exact (hV' i).2.1.image sc_back.continuous
    · rw [← sc_back.image_closure]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hyU', hynotK'⟩ := (hV' i).2.2 hy
      obtain ⟨x, hxU, rfl⟩ := hyU'
      rw [hsc_inv x]
      exact ⟨hxU, fun hxK => hynotK' ⟨x, hxK, rfl⟩⟩
  · rintro _ ⟨y, hyD', rfl⟩
    rcases hcov' y hyD' with hyI' | ⟨i, hyV'⟩
    · exact Or.inl ⟨y, hyI', rfl⟩
    · exact Or.inr ⟨i, y, hyV', rfl⟩
  · intro x a w ha ha0 hw hw0 s z hs
    have hmem_iff : ∀ S : Set (Space n), x ∈ sc_back '' S ↔ sc x ∈ S := fun S =>
      ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, hsc_inv']; exact hy,
       fun h => ⟨sc x, h, hsc_inv x⟩⟩
    have ha0' : sc x ∉ I' → a = 0 := fun h => ha0 (mt (hmem_iff I').mp h)
    have hw0' : ∀ i, sc x ∉ V' i → w i = 0 := fun i h => hw0 i (mt (hmem_iff (V' i)).mp h)
    let z' : Space n := s⁻¹ • (a • sc x + ∑ i, w i • q' i)
    have hz_eq : z = sc_back z' := by
      ext i
      simp only [z, z', sc, sc_back, Homeomorph.smulOfNeZero_apply, PiLp.smul_apply,
        PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hh_pos.ne']
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hres := hrule' (sc x) a w ha ha0' hw hw0' hs
    constructor
    · intro hxD hxnotK hzK
      have hxD' : sc x ∈ D' := (hmem_iff D').mp hxD
      have hxnotK' : sc x ∉ K' := fun ⟨y, hyK, hyx⟩ =>
        hxnotK (sc.injective hyx ▸ hyK)
      exact hres.1 hxD' hxnotK' ⟨z, hzK, by rw [hz_eq, hsc_inv']⟩
    · intro hxnotD hzR
      have hxnotD' : sc x ∉ D' := mt (hmem_iff D').mpr hxnotD
      have hz'R : ‖z'‖ ≤ h⁻¹ * R := by
        have hnorm : ‖z‖ = h * ‖z'‖ := by
          rw [hz_eq]; change ‖h • z'‖ = h * ‖z'‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
        rw [hnorm] at hzR
        have := mul_le_mul_of_nonneg_left hzR (inv_nonneg.mpr hh_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hh_pos.ne', one_mul] at this
      obtain ⟨A, hAcard, hAout⟩ := hres.2 hxnotD' hz'R
      refine ⟨A, hAcard, fun i hi hcl => ?_⟩
      rw [← sc_back.image_closure] at hcl
      exact hAout i hi ((hmem_iff (closure (V' i))).mp hcl)
end Assembly
end OMA.P_mo_115427_R2_H2
theorem sub_H2 : OMA.R_mo_115427_R2.H2 :=
  OMA.P_mo_115427_R2_H2.h2_main
end
theorem OMA.solution : type_of% @OMA.S_mo_115427.main :=
  OMA.R_mo_115427_R2.main sub_H1 sub_H2
