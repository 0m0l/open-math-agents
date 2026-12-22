import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4
import Mathlib

/-! Smooth recognition of the two-sphere from compactness, isothermal coordinates and
Riemann–Roch. A marked regular singleton fiber propagates over the punctured sphere by
monodromy. The complex analytic power normal form controls all remaining fibers.
Credit: @para1lel. -/


namespace SurfaceAnalyticPower
open Filter
open scoped Topology

/-- A nonconstant analytic germ is a positive integral power of a local analytic coordinate,
    after subtracting its value at the center. -/
theorem normal_form {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hn : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ (e : ℕ) (u : ℂ → ℂ), 0 < e ∧ AnalyticAt ℂ u a ∧ u a = 0 ∧ deriv u a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, f z - f a = u z ^ e := by
  have hg : AnalyticAt ℂ (fun z => f z - f a) a := hf.sub analyticAt_const
  obtain ⟨e,g,hga,hg0,heq⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by simpa only [sub_eq_zero] using hn)
  have he : e ≠ 0 := by
    rintro rfl
    exact hg0 (by simpa using heq.self_of_nhds.symm)
  let v := fun z => g a ^ ((e : ℂ)⁻¹) * (g z / g a) ^ ((e : ℂ)⁻¹)
  have hv : AnalyticAt ℂ v a := by
    apply AnalyticAt.mul analyticAt_const
    apply AnalyticAt.cpow (hga.div analyticAt_const hg0) analyticAt_const
    simp [hg0]
  have vha (z : ℂ) : v z ^ e = g z := by
    simp only [v, mul_pow, Complex.cpow_nat_inv_pow _ he]
    field_simp
  have hv0 : v a ≠ 0 := by
    intro h
    exact hg0 (by simpa [h,zero_pow he] using (vha a).symm)
  let u := fun z => (z - a) * v z
  have hu : AnalyticAt ℂ u a := (analyticAt_id.sub analyticAt_const).mul hv
  have hd : HasDerivAt u (v a) a := by
    have hs : HasDerivAt (fun z : ℂ => z - a) 1 a := (hasDerivAt_id a).sub_const a
    have hp := hs.mul hv.differentiableAt.hasDerivAt
    rw [sub_self, zero_mul, add_zero, one_mul] at hp
    exact hp
  refine ⟨e,u,Nat.pos_of_ne_zero he,hu,by simp [u],hd.deriv ▸ hv0,?_⟩
  filter_upwards [heq] with z hz
  simpa [u, mul_pow, vha, smul_eq_mul] using hz

end SurfaceAnalyticPower


namespace SurfaceAnalyticCharts
open Set Filter
open scoped Manifold ContDiff Topology

/-- Shrink a regular analytic coordinate to an arbitrary prescribed neighborhood. -/
theorem coordinate {u : ℂ → ℂ} {a : ℂ} {V : Set ℂ} (hV : V ∈ 𝓝 a)
    (hu : AnalyticAt ℂ u a) (hd : deriv u a ≠ 0) :
    ∃ b : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      a ∈ b.source ∧ b.source ⊆ V ∧ EqOn u b b.source := by
  have invertible (w : ℂ) (ha : AnalyticAt ℂ u w) (h : deriv u w ≠ 0) :
      ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt u (L : ℂ →L[ℝ] ℂ) w := by
    let L := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h)
    exact ⟨L.restrictScalars ℝ, (ha.differentiableAt.hasDerivAt.hasFDerivAt_equiv h).restrictScalars ℝ⟩
  have hs : ContDiffAt ℝ ∞ u a := hu.contDiffAt.restrict_scalars ℝ
  obtain ⟨L,hL⟩ := invertible a hu hd
  let b := hs.toOpenPartialHomeomorph u hL (by simp)
  have hin : a ∈ b.source := hs.mem_toOpenPartialHomeomorph_source hL _
  have hnear : ∀ᶠ w in 𝓝 a, w ∈ V ∧ AnalyticAt ℂ u w ∧ deriv u w ≠ 0 :=
    (show ∀ᶠ w in 𝓝 a, w ∈ V from hV).and (hu.eventually_analyticAt.and (hu.deriv.continuousAt.eventually_ne hd))
  obtain ⟨T,hT,hopen,ha⟩ := eventually_nhds_iff.mp hnear
  let c := b.restrOpen T hopen
  have hsmooth {w} (hw : w ∈ c.source) : ContDiffAt ℝ ∞ u w :=
    (hT w hw.2).2.1.contDiffAt.restrict_scalars ℝ
  have hi : ContDiffOn ℝ ∞ c.symm c.target := by
    intro z hz
    have hw := c.map_target hz
    obtain ⟨Lw,hLw⟩ := invertible _ (hT _ hw.2).2.1 (hT _ hw.2).2.2
    exact (c.contDiffAt_symm hz hLw (hsmooth hw)).contDiffWithinAt
  let d : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { c with
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr (fun w hw => (hsmooth hw).contDiffWithinAt)
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hi }
  exact ⟨d, ⟨hin,ha⟩, fun w hw => (hT w hw.2).1, fun _ _ => rfl⟩

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

/-- Convert a nonconstant analytic expression in arbitrary centered surface coordinates
into the branched power form. At a specified regular point choose exponent one. -/
theorem centered_chart {f : M → N} {x : M} (hf : Continuous f)
    (s : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞) (t : PartialDiffeomorph J 𝓘(ℝ, ℂ) N ℂ ∞)
    (hs : x ∈ s.source) (ht : f x ∈ t.source) (hs0 : s x = 0) (ht0 : t (f x) = 0)
    (k : ℂ → ℂ) (hk : ∀ z, k z = t (f (s.invFun z))) (ha : AnalyticAt ℂ k 0)
    (hn : ¬ ∀ᶠ z in 𝓝 0, k z = k 0) (P : Prop) (hp : P → deriv k 0 ≠ 0) :
    ∃ (e : ℕ) (b : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞),
      (P → e = 1) ∧ 0 < e ∧ x ∈ b.source ∧ MapsTo f b.source t.source ∧ b x = 0 ∧
        ∀ y ∈ b.source, t (f y) = b y ^ e := by
  have hleft : s.invFun 0 = x := hs0 ▸ s.left_inv hs
  have hk0 : k 0 = 0 := by rw [hk, hleft, ht0]
  have hex : ∃ (e : ℕ) (u : ℂ → ℂ), (P → e = 1) ∧ 0 < e ∧ AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      deriv u 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, k z = u z ^ e := by
    by_cases h : P
    · exact ⟨1,k,fun _ => rfl,by decide,ha,hk0,hp h,.of_forall (by simp)⟩
    · obtain ⟨e,u,he,hu,hu0,hd,h⟩ := SurfaceAnalyticPower.normal_form ha hn
      exact ⟨e,u,by tauto,he,hu,hu0,hd,by simpa [hk0] using h⟩
  obtain ⟨e,u,hp',he,hu,hu0,hd,heq⟩ := hex
  have hs' : (0 : ℂ) ∈ s.target := hs0 ▸ s.map_source hs
  have hmap : ∀ᶠ z in 𝓝 0, f (s.invFun z) ∈ t.source := by
    have hc := s.toOpenPartialHomeomorph.symm.continuousAt hs'
    apply (hf.continuousAt.comp hc).preimage_mem_nhds
    apply t.open_source.mem_nhds
    change f (s.invFun 0) ∈ t.source
    rwa [hleft]
  obtain ⟨c,hc,hsub,huc⟩ := coordinate (heq.and hmap) hu hd
  have hcx : s x ∈ c.source := hs0.symm ▸ hc
  refine ⟨e,s.trans c,hp',he,⟨hs,hcx⟩,?_,?_,?_⟩
  · intro y hy
    have hm : f (s.invFun (s y)) ∈ t.source := (hsub hy.2).2
    rwa [show s.invFun (s y) = y from s.left_inv hy.1] at hm
  · change c (s x) = 0
    rw [hs0, ← huc hc, hu0]
  · intro y hy
    change t (f y) = c (s y) ^ e
    have h : k (s y) = u (s y) ^ e := (hsub hy.2).1
    rw [hk, show s.invFun (s y) = y from s.left_inv hy.1] at h
    exact h.trans (congrArg (· ^ e) (show u (s y) = c (s y) from huc hy.2))

end SurfaceAnalyticCharts


namespace SurfaceDegreeOne
open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Distinct preimages have disjoint neighborhoods whose open images would overlap on a regular value. -/
theorem injective_of_dense_regular [T2Space X] (hf : IsOpenMap f) {U : Set Y} (hU : Dense U)
    (regular : ∀ y ∈ U, ∀ x x', f x = y → f x' = y → x = x') : Function.Injective f := by
  intro a b hab
  by_contra hne
  obtain ⟨A,B,hA,hB,ha,hb,hab'⟩ := t2_separation hne
  have hmeet : (f '' A ∩ f '' B).Nonempty := ⟨f a, ⟨a,ha,rfl⟩, ⟨b,hb,hab.symm⟩⟩
  obtain ⟨y, ⟨⟨x,hx,he⟩,⟨x',hx',he'⟩⟩,hy⟩ := dense_iff_inter_open.mp hU _ ((hf _ hA).inter (hf _ hB)) hmeet
  exact Set.disjoint_left.mp hab' hx (regular y hy x x' he he' ▸ hx')

/-- Over the regular values, transport along paths preserves a singleton fiber. -/
theorem simple_fibers {U : Set Y} [PathConnectedSpace U] (cov : IsCoveringMapOn f U)
    {a : X} (ha : f a ∈ U) (single : ∀ x, f x = f a → x = a) :
    ∀ y ∈ U, ∃! x, f x = y := by
  intro y hy
  let g := U.restrictPreimage f
  have c : IsCoveringMap g := cov.isCoveringMap_restrictPreimage
  let t : U := ⟨f a,ha⟩
  let z : U := ⟨y,hy⟩
  let e : (g ⁻¹' ({t} : Set U)) := ⟨⟨a,ha⟩,rfl⟩
  let γ : Path.Homotopic.Quotient t z := .mk (PathConnectedSpace.somePath t z)
  let out := c.monodromy γ e
  have hsingle (w : g ⁻¹' ({t} : Set U)) : w = e := by
    apply Subtype.ext; apply Subtype.ext
    exact single _ (congrArg Subtype.val (show g w.val = t from w.property))
  refine ⟨out.val.val, congrArg Subtype.val (show g out.val = z from out.property), ?_⟩
  intro x hx
  let w : g ⁻¹' ({z} : Set U) := ⟨⟨x,show f x ∈ U from hx.symm ▸ hy⟩,Subtype.ext hx⟩
  obtain ⟨v,hv⟩ := (c.monodromy_bijective γ).surjective w
  rw [hsingle v] at hv
  exact congrArg (fun q : g ⁻¹' ({z} : Set U) => q.val.val) hv.symm

/-- For a compact domain an open branched map is bijective if one regular value has one sheet. -/
theorem bijective [CompactSpace X] [T2Space X] [T2Space Y] {U : Set Y} [PathConnectedSpace U]
    (hU : Dense U) (hf : Continuous f) (hop : IsOpenMap f)
    (regular : IsLocalHomeomorphOn f (f ⁻¹' U)) {a : X} (ha : f a ∈ U)
    (single : ∀ x, f x = f a → x = a) : Function.Bijective f := by
  have fibers := simple_fibers (IsCoveringMapOn.of_isLocalHomeomorphOn hf regular) ha single
  refine ⟨injective_of_dense_regular hop hU (fun y hy x x' hx hx' => (fibers y hy).unique hx hx'), ?_⟩
  intro y
  have hsub : U ⊆ range f := fun z hz => (fibers z hz).exists
  exact closure_minimal hsub hf.isClosedMap.isClosed_range (hU y)

end SurfaceDegreeOne


namespace SurfaceExplicitBranch

open Set
open scoped ContDiff Manifold

private theorem complexPow_index_eq_one {e : ℕ} (he : 0 < e) {U : Set ℂ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hinj : InjOn (fun z : ℂ ↦ z ^ e) U) : e = 1 := by
  by_contra! hne
  have hgt : 1 < e := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / e)
  have hζ : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp e he.ne'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let z : ℂ := ((r / 2 : ℝ) : ℂ)
  have hz : z ≠ 0 := by simpa [z] using (half_pos hr).ne'
  have hnorm : ‖z‖ = r / 2 := by simp [z, hr.le]
  have hzU : z ∈ U := hball <| by
    simpa [Metric.mem_ball, dist_zero_right, hnorm] using half_lt_self hr
  have hzζU : z * ζ ∈ U := hball <| by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hζ.norm'_eq_one he.ne', hnorm]
      using half_lt_self hr
  have hpow : (z * ζ) ^ e = z ^ e := by rw [mul_pow, hζ.pow_eq_one, mul_one]
  have heq : z * ζ = z := hinj hzζU hzU hpow
  exact hζ.ne_one hgt (mul_left_cancel₀ hz (heq.trans (mul_one z).symm))

private theorem complexPow_isOpenMap {e : ℕ} (he : 0 < e) :
    IsOpenMap (fun z : ℂ ↦ z ^ e) := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ e) univ := analyticOnNhd_id.pow e
  refine ha.is_constant_or_isOpenMap.resolve_left ?_
  rintro ⟨w, hw⟩
  have h := (hw 0).trans (hw 1).symm
  simp [zero_pow he.ne'] at h

private theorem complexPow_hasFDerivAt_real_equiv {e : ℕ} (he : 0 < e) {z : ℂ}
    (hz : z ≠ 0 ∨ e = 1) :
    ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt (fun w : ℂ ↦ w ^ e) (L : ℂ →L[ℝ] ℂ) z := by
  have hd : (e : ℂ) * z ^ (e - 1) ≠ 0 := by
    rcases hz with hz | rfl
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr he.ne') (pow_ne_zero _ hz)
    · simp
  let L := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd)
  exact ⟨L.restrictScalars ℝ, ((hasDerivAt_pow e z).hasFDerivAt_equiv hd).restrictScalars ℝ⟩

private theorem complexPow_isLocalDiffeomorphAt {e : ℕ} (he : 0 < e) {z : ℂ}
    (hz : z ≠ 0 ∨ e = 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ ↦ w ^ e) z := by
  have hsmooth : ContDiff ℝ ∞ (fun w : ℂ ↦ w ^ e) := contDiff_id.pow e
  obtain ⟨L, hL⟩ := complexPow_hasFDerivAt_real_equiv he hz
  let a := hsmooth.contDiffAt.toOpenPartialHomeomorph _ hL (by simp)
  have hz' : z ∈ a.source := hsmooth.contDiffAt.mem_toOpenPartialHomeomorph_source hL _
  let s : Set ℂ := {w | w ≠ 0 ∨ e = 1}
  have hs : IsOpen s := by
    by_cases h : e = 1
    · simp [s, h]
    · have hs_eq : s = ({0} : Set ℂ)ᶜ := by ext w; simp [s, h]
      rw [hs_eq]
      exact isClosed_singleton.isOpen_compl
  let b := a.restrOpen s hs
  have hdiff : ContDiffOn ℝ ∞ b.symm b.target := by
    intro w hw
    obtain ⟨Lw, hLw⟩ := complexPow_hasFDerivAt_real_equiv he (b.map_target hw).2
    exact (b.contDiffAt_symm hw hLw hsmooth.contDiffAt).contDiffWithinAt
  let d : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { b with
      contMDiffOn_toFun := hsmooth.contMDiff.contMDiffOn
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hdiff }
  exact ⟨d, ⟨hz', hz⟩, fun _ _ ↦ rfl⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N] {f : M → N}
  {a : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞} {b : PartialDiffeomorph J 𝓘(ℝ, ℂ) N ℂ ∞}
  {e : ℕ}

private theorem chart_contMDiffOn_and_isOpen_image (he : 0 < e)
    (hmap : MapsTo f a.source b.source) (hform : ∀ y ∈ a.source, b (f y) = a y ^ e) :
    ContMDiffOn I J ∞ f a.source ∧ ∀ s ⊆ a.source, IsOpen s → IsOpen (f '' s) := by
  have hp : ContDiff ℝ ∞ (fun z : ℂ ↦ z ^ e) := contDiff_id.pow e
  have hp' : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y ↦ a y ^ e) a.source :=
    hp.contMDiff.comp_contMDiffOn a.contMDiffOn
  have hmap' : MapsTo (fun y ↦ a y ^ e) a.source b.target := by
    intro y hy
    change a y ^ e ∈ b.target
    rw [← hform y hy]
    exact b.map_source (hmap hy)
  constructor
  · apply (b.contMDiffOn_invFun.comp hp' hmap').congr
    intro y hy
    change f y = b.invFun (a y ^ e)
    rw [← hform y hy]
    exact (b.left_inv (hmap hy)).symm
  · intro s hsub hs
    have hs' : f '' s ⊆ b.source := fun _ ⟨y, hy, h⟩ ↦ h ▸ hmap (hsub hy)
    let a' := a.toOpenPartialHomeomorph
    let b' := b.toOpenPartialHomeomorph
    have heq : EqOn (fun y ↦ b' (f y)) (fun y ↦ a' y ^ e) s :=
      fun y hy ↦ hform y (hsub hy)
    apply (b'.isOpen_image_iff_of_subset_source hs').mp
    rw [image_image, heq.image_eq]
    have h := complexPow_isOpenMap he _ (a'.isOpen_image_of_subset_source hs hsub)
    rwa [image_image] at h

private theorem chart_isLocalDiffeomorphAt (he : 0 < e)
    (hmap : MapsTo f a.source b.source) (hform : ∀ y ∈ a.source, b (f y) = a y ^ e)
    {y : M} (hy : y ∈ a.source) (hreg : a y ≠ 0 ∨ e = 1) : IsLocalDiffeomorphAt I J ∞ f y := by
  obtain ⟨p, hp, hpow⟩ := complexPow_isLocalDiffeomorphAt he hreg
  have heq (t : M) (ht : t ∈ a.source) (hpt : a t ∈ p.source) :
      b (f t) = p (a t) := (hform t ht).trans (hpow hpt)
  refine ⟨(a.trans p).trans b.symm, ⟨⟨hy, hp⟩, ?_⟩, ?_⟩
  · change p (a y) ∈ b.target
    rw [← heq y hy hp]
    exact b.map_source (hmap hy)
  · intro t ht
    change f t = b.invFun (p (a t))
    rw [← heq t ht.1.1 ht.1.2]
    exact (b.left_inv (hmap ht.1.1)).symm

private theorem chart_index_eq_one (he : 0 < e)
    (hmap : MapsTo f a.source b.source) (hform : ∀ y ∈ a.source, b (f y) = a y ^ e)
    (h0 : 0 ∈ a.target) (hf : Function.Injective f) : e = 1 := by
  apply complexPow_index_eq_one he a.open_target h0
  intro z hz w hw hzw
  have hz' : a.invFun z ∈ a.source := a.map_target hz
  have hw' : a.invFun w ∈ a.source := a.map_target hw
  have heq : b (f (a.invFun z)) = b (f (a.invFun w)) := by
    rw [hform _ hz', hform _ hw']
    calc
      a (a.invFun z) ^ e = z ^ e := congrArg (· ^ e) (a.right_inv hz)
      _ = w ^ e := hzw
      _ = a (a.invFun w) ^ e := congrArg (· ^ e) (a.right_inv hw).symm
  have h := hf (b.injOn (hmap hz') (hmap hw') heq)
  exact (a.right_inv hz).symm.trans ((congrArg a.toFun h).trans (a.right_inv hw))

/-- A compact branched map with a singleton fiber of index one is a diffeomorphism if finite
complements in its target are dense and path-connected. -/
theorem explicit_branch_diffeomorphic [CompactSpace M] [T2Space M] [T2Space N]
    (f : M → N) (index : M → ℕ)
    (charts : ∀ x,
      ∃ a : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞,
      ∃ b : PartialDiffeomorph J 𝓘(ℝ, ℂ) N ℂ ∞,
        0 < index x ∧ x ∈ a.source ∧ MapsTo f a.source b.source ∧
        a x = 0 ∧ b (f x) = 0 ∧ ∀ y ∈ a.source, b (f y) = a y ^ index x)
    (dense_compl : ∀ B : Set N, B.Finite → Dense Bᶜ)
    (path_compl : ∀ B : Set N, B.Finite → PathConnectedSpace (↥(Bᶜ : Set N)))
    (p : M) (hp : index p = 1) (single : ∀ x, f x = f p → x = p) :
    Nonempty (M ≃ₘ⟮I, J⟯ N) := by
  classical
  choose a b he hx hmap hzero _ hform using charts
  have charts_smooth_open (x : M) := chart_contMDiffOn_and_isOpen_image (he x) (hmap x) (hform x)
  have hf : ContMDiff I J ∞ f := by
    intro x
    exact (charts_smooth_open x).1.contMDiffAt ((a x).open_source.mem_nhds (hx x))
  have hop : IsOpenMap f := by
    intro s hs
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hxs, rfl⟩
    have h := (charts_smooth_open x).2 (s ∩ (a x).source) inter_subset_right
      (hs.inter (a x).open_source)
    exact Filter.mem_of_superset (h.mem_nhds (mem_image_of_mem f ⟨hxs, hx x⟩))
      (image_mono inter_subset_left)
  let C : Set M := {x | ¬ IsLocalDiffeomorphAt I J ∞ f x}
  have hC : C.Finite := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ (a p).source)
      (fun q ↦ (a q).open_source) (fun q _ ↦ mem_iUnion.2 ⟨q, hx q⟩)
    refine t.finite_toSet.subset ?_
    intro x hbad
    obtain ⟨q, hq, hxs⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    by_contra! hxt
    have hne : a q x ≠ 0 := by
      rw [← hzero q]
      exact fun h ↦ hxt ((a q).injOn hxs (hx q) h ▸ hq)
    exact hbad (chart_isLocalDiffeomorphAt (he q) (hmap q) (hform q) hxs (.inl hne))
  let B : Set N := f '' C
  have hB : B.Finite := hC.image f
  have hregular : IsLocalDiffeomorphOn I J ∞ f (f ⁻¹' Bᶜ) := by
    rintro ⟨x, hx'⟩
    by_contra! hbad
    exact hx' (mem_image_of_mem f hbad)
  have hmarked : f p ∈ Bᶜ := by
    rintro ⟨x, hx', heq⟩
    have hxp := single x heq
    subst x
    exact hx' (chart_isLocalDiffeomorphAt (he p) (hmap p) (hform p) (hx p) (.inr hp))
  let := path_compl B hB
  have hbij : Function.Bijective f := SurfaceDegreeOne.bijective (dense_compl B hB)
    hf.continuous hop hregular.isLocalHomeomorphOn hmarked single
  have hloc : IsLocalDiffeomorph I J ∞ f := by
    intro x
    have h0 : 0 ∈ (a x).target := hzero x ▸ (a x).map_source (hx x)
    have h1 := chart_index_eq_one (he x) (hmap x) (hform x) h0 hbij.injective
    exact chart_isLocalDiffeomorphAt (he x) (hmap x) (hform x) (hx x) (.inr h1)
  exact ⟨hloc.diffeomorphOfBijective hbij⟩

end SurfaceExplicitBranch


open Metric Set

namespace SurfacePunctures


variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)]

private theorem stereoInverseEmbedding (p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Topology.IsOpenEmbedding ((stereographic' 2 p).symm : (EuclideanSpace ℝ (Fin 2)) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  (stereographic' 2 p).symm.isOpenEmbedding (stereographic'_target p)

/-- The complement of a finite set is dense in the unit two-sphere. -/
theorem dense_compl {B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hB : B.Finite) : Dense Bᶜ := by
  intro x
  let e := stereographic' 2 (-x)
  have hx : x ∈ e.source := by
    simpa [e] using ne_neg_of_mem_unit_sphere ℝ x
  have he := stereoInverseEmbedding (-x)
  have hD : Dense (e.symm ⁻¹' B)ᶜ :=
    (hB.countable.preimage he.injective).dense_compl ℝ
  have hsub : e.symm '' (e.symm ⁻¹' B)ᶜ ⊆ Bᶜ := by
    rw [← preimage_compl]
    exact image_preimage_subset _ _
  simpa only [e.left_inv hx] using
    closure_mono hsub (mem_closure_image he.continuous.continuousAt (hD (e x)))

/-- Removing finitely many points from the unit two-sphere leaves a path-connected space. -/
theorem pathConnectedSpace_compl {B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hB : B.Finite) :
    PathConnectedSpace ↥(Bᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := nonempty_coe_sort.mpr (NormedSpace.sphere_nonempty.mpr zero_le_one)
  refine isPathConnected_iff.mpr ⟨(dense_compl hB).nonempty, ?_⟩
  intro x hx y hy
  obtain ⟨p, hp⟩ := (dense_compl (finite_singleton y |>.insert x)).nonempty
  have hp' : p ≠ x ∧ p ≠ y := by simpa using hp
  let e := stereographic' 2 p
  have hxs : x ∈ e.source := by simpa [e] using hp'.1.symm
  have hys : y ∈ e.source := by simpa [e] using hp'.2.symm
  have he := stereoInverseEmbedding p
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, ← Nat.cast_one]
    exact Nat.cast_lt.mpr (by decide)
  have hPath : IsPathConnected (e.symm ⁻¹' B)ᶜ :=
    (hB.countable.preimage he.injective).isPathConnected_compl_of_one_lt_rank hrank
  have hxp : e x ∈ (e.symm ⁻¹' B)ᶜ := by simpa [e.left_inv hxs] using hx
  have hyp : e y ∈ (e.symm ⁻¹' B)ᶜ := by simpa [e.left_inv hys] using hy
  have hsub : e.symm '' (e.symm ⁻¹' B)ᶜ ⊆ Bᶜ := by
    rw [← preimage_compl]
    exact image_preimage_subset _ _
  have hc : Continuous (e.symm : (EuclideanSpace ℝ (Fin 2)) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := he.continuous
  simpa only [e.left_inv hxs, e.left_inv hys] using
    ((hPath.joinedIn _ hxp _ hyp).map hc).mono hsub

end SurfacePunctures


namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H1_R1

open Metric Set Filter
open scoped Manifold ContDiff ContinuousMap Topology


/-- Compactness from the top homology class of the sphere (Hatcher, Proposition 3.29). -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M],
    M ≃ₕ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CompactSpace M

/-- A simply connected compact smooth surface admits compatible centered complex charts.
Orientability and isothermal coordinates give these charts. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [SimplyConnectedSpace M] [CompactSpace M],
    ∃ A : M → PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) M ℂ ∞,
      (∀ x, x ∈ (A x).source ∧ A x x = 0) ∧
      ∀ x y w, w ∈ (A x).source → w ∈ (A y).source →
        AnalyticAt ℂ (fun z => A y ((A x).invFun z)) (A x w)

/-- On a compact simply connected Riemann surface, Riemann–Roch produces a meromorphic
function with a single simple pole. In a centered coordinate of the target sphere at that
value its derivative is nonzero. The local expressions of a nonconstant holomorphic map
on a connected surface are nonconstant germs. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [SimplyConnectedSpace M] [CompactSpace M]
    (A : M → PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) M ℂ ∞),
    (∀ x, x ∈ (A x).source ∧ A x x = 0) →
    (∀ x y w, w ∈ (A x).source → w ∈ (A y).source →
      AnalyticAt ℂ (fun z => A y ((A x).invFun z)) (A x w)) →
    ∃ (f : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (p : M), Continuous f ∧ (∀ x, f x = f p → x = p) ∧
      ∀ x, ∃ t : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ ∞,
        f x ∈ t.source ∧ t (f x) = 0 ∧
        let k := fun z => t (f ((A x).invFun z))
        AnalyticAt ℂ k 0 ∧ (¬ ∀ᶠ z in 𝓝 0, k z = k 0) ∧ (x = p → deriv k 0 ≠ 0)

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4.H1 := by
  intro compact atlas meromorphic M _ _ _ _ _ h
  let := compact M h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨A,hA,transitions⟩ := atlas M
  obtain ⟨f,p,hf,single,coordinate⟩ := meromorphic M A hA transitions
  have charts (x : M) : ∃ (e : ℕ) (s : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) M ℂ ∞)
      (t : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ ∞),
      (x = p → e = 1) ∧ 0 < e ∧ x ∈ s.source ∧ MapsTo f s.source t.source ∧
      s x = 0 ∧ t (f x) = 0 ∧ ∀ y ∈ s.source, t (f y) = s y ^ e := by
    obtain ⟨t,ht,ht0,ha,hn,hp⟩ := coordinate x
    obtain ⟨e,s,hp',he,hs,hm,hs0,hform⟩ := SurfaceAnalyticCharts.centered_chart hf (A x) t
      (hA x).1 ht (hA x).2 ht0 _ (fun _ => rfl) ha hn (x = p) hp
    exact ⟨e,s,t,hp',he,hs,hm,hs0,ht0,hform⟩
  choose e s t hmark he hs hm hs0 ht0 hform using charts
  apply SurfaceExplicitBranch.explicit_branch_diffeomorphic f e _
    (fun _ => SurfacePunctures.dense_compl) (fun _ => SurfacePunctures.pathConnectedSpace_compl)
    p (hmark p rfl) single
  exact fun x => ⟨s x,t x,he x,hs x,hm x,hs0 x,ht0 x,hform x⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H1_R1
