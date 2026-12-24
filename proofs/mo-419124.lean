import OMAStatements.S_mo_419124

open MeasureTheory Filter Topology
open scoped Manifold ContDiff Real BoundedContinuousFunction Classical

namespace MO419124Disproof

/-! ### Section 1. The flat 2-torus `T²` and its cotangent bundle `T*T²` -/

abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev E4 : Type := EuclideanSpace ℝ (Fin (2 * 2))

noncomputable def mkE2 (a b : ℝ) : E2 :=
  WithLp.toLp 2 ![a, b]

@[simp] lemma mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := rfl
@[simp] lemma mkE2_one (a b : ℝ) : mkE2 a b 1 = b := rfl

lemma ext_E2 {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

lemma inner_E2 (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma norm_sq_E2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E2]; ring

lemma abs_coord_le_norm (u : E2) (i : Fin 2) : |u i| ≤ ‖u‖ := by
  simpa using PiLp.norm_apply_le u i

lemma norm_mkE2_le (a b : ℝ) : ‖mkE2 a b‖ ≤ |a| + |b| := by
  have h0 : 0 ≤ |a| + |b| := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) h0, norm_sq_E2]
  simp only [mkE2_zero, mkE2_one]
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]

noncomputable def coordCLM (i : Fin 2) : E2 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp] lemma coordCLM_apply (i : Fin 2) (u : E2) : coordCLM i u = u i := rfl

lemma contDiff_mkE2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {f g : F → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => mkE2 (f x) (g x)) := by
  rw [show (fun x => mkE2 (f x) (g x)) =
      fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then f x else g x) by
    ext x i; fin_cases i <;> rfl]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> simpa

lemma hasDerivAt_mkE2 {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => mkE2 (f s) (g s)) (mkE2 a b) t := by
  have hpi : HasDerivAt (fun s (i : Fin 2) => if i = 0 then f s else g s)
      (fun i : Fin 2 => if i = 0 then a else b) t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> simpa
  have hcomp := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hpi)
  have heq1 : (fun s => mkE2 (f s) (g s)) =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘
        fun s (i : Fin 2) => if i = 0 then f s else g s) := by
    ext s i; fin_cases i <;> rfl
  have heq2 : mkE2 a b = (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
      (fun i : Fin 2 => if i = 0 then a else b) := by
    ext i; fin_cases i <;> rfl
  rwa [heq1, heq2]

noncomputable def equiv4Lin : (E2 × E2) ≃ₗ[ℝ] E4 where
  toFun x := WithLp.toLp 2 ![x.1 0, x.1 1, x.2 0, x.2 1]
  invFun z := (mkE2 (z 0) (z 1), mkE2 (z 2) (z 3))
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
  left_inv x := by
    refine Prod.ext (ext_E2 rfl rfl) (ext_E2 rfl rfl)
  right_inv z := by
    ext i; fin_cases i <;> rfl

noncomputable def equiv4 : (E2 × E2) ≃L[ℝ] E4 :=
  equiv4Lin.toContinuousLinearEquiv

def lat2 : AddSubgroup E2 where
  carrier := {u | ∀ i : Fin 2, ∃ k : ℤ, u i = (k : ℝ) * (2 * Real.pi)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {u v} hu hv i := by
    rcases hu i with ⟨k, hk⟩; rcases hv i with ⟨l, hl⟩
    exact ⟨k + l, by push_cast; simp [hk, hl, add_mul]⟩
  neg_mem' {u} hu i := by
    rcases hu i with ⟨k, hk⟩
    exact ⟨-k, by push_cast; simp [hk]⟩

lemma lat2_eq_zero_of_abs_lt {u : E2} (hu : u ∈ lat2) (hb : ∀ i : Fin 2, |u i| < 2 * Real.pi) :
    u = 0 := by
  ext i
  rcases hu i with ⟨k, hk⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk1 : |(k : ℝ)| < 1 := by
    have h := hb i
    rw [hk, abs_mul, abs_of_pos hpi] at h
    nlinarith
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
  simp [hk, hk0]

lemma isClosed_lat2' : IsClosed (lat2 : Set E2) := by
  refine isSeqClosed_iff_isClosed.1 fun s u hs hsu => ?_
  rcases Metric.tendsto_atTop.1 hsu Real.pi Real.pi_pos with ⟨N, hN⟩
  have hconst : ∀ n ≥ N, s n = s N := fun n hn => by
    have hsub : s n - s N ∈ lat2 := lat2.sub_mem (hs n) (hs N)
    have hlt : ∀ i : Fin 2, |(s n - s N) i| < 2 * Real.pi := fun i => by
      have hd : ‖s n - s N‖ < 2 * Real.pi := by
        calc ‖s n - s N‖ = dist (s n) (s N) := (dist_eq_norm _ _).symm
          _ ≤ dist (s n) u + dist (s N) u := dist_triangle_right _ _ _
          _ < Real.pi + Real.pi := add_lt_add (hN n hn) (hN N le_rfl)
          _ = 2 * Real.pi := by ring
      exact (abs_coord_le_norm _ i).trans_lt hd
    exact sub_eq_zero.1 (lat2_eq_zero_of_abs_lt hsub hlt)
  have heq : u = s N := tendsto_nhds_unique hsu
    (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => (hconst n hn).symm⟩))
  exact heq ▸ hs N

abbrev T2 : Type := E2 ⧸ lat2

noncomputable def πT : E2 →+ T2 := QuotientAddGroup.mk' lat2

lemma πT_eq_iff {u v : E2} : πT u = πT v ↔ u - v ∈ lat2 := by
  rw [πT, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  constructor <;> intro h
  · have := lat2.neg_mem h; rwa [neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg] at this
  · have := lat2.neg_mem h; rwa [neg_sub, sub_eq_add_neg, add_comm] at this

lemma πT_surjective : Function.Surjective πT := QuotientAddGroup.mk'_surjective lat2

lemma πT_isOpenMap : IsOpenMap πT := QuotientAddGroup.isOpenMap_coe

lemma πT_continuous : Continuous πT := continuous_quot_mk

instance : T2Space T2 := by
  refine IsTopologicalAddGroup.t2Space_iff_zero_closed.2 ?_
  rw [← isOpen_compl_iff]
  have hpre : πT ⁻¹' ({(0 : T2)}ᶜ) = (lat2 : Set E2)ᶜ := by
    ext u; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [← map_zero πT, πT_eq_iff, sub_zero]; rfl
  have hsurj : πT '' (πT ⁻¹' ({(0 : T2)}ᶜ)) = ({(0 : T2)}ᶜ) :=
    Set.image_preimage_eq _ πT_surjective
  rw [← hsurj, hpre]
  exact πT_isOpenMap _ isClosed_lat2'.isOpen_compl

instance : CompactSpace T2 := by
  refine ⟨?_⟩
  let K : Set E2 := {u | ∀ i : Fin 2, u i ∈ Set.Icc 0 (2 * Real.pi)}
  have hK : IsCompact K := by
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
    have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    convert hbox.image e.symm.continuous
    ext u; constructor
    · intro hu; exact ⟨e u, fun i _ => hu i, e.symm_apply_apply u⟩
    · rintro ⟨p, hp, rfl⟩; intro i; exact hp i trivial
  have hsurj : πT '' K = Set.univ := by
    ext x; refine ⟨fun _ => trivial, fun _ => ?_⟩
    rcases πT_surjective x with ⟨u, rfl⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : Fin 2 → ℤ := fun i => ⌊u i / (2 * Real.pi)⌋
    let v : E2 := mkE2 (u 0 - k 0 * (2 * Real.pi)) (u 1 - k 1 * (2 * Real.pi))
    refine ⟨v, fun i => ?_, ?_⟩
    · have h1 : (k i : ℝ) * (2 * Real.pi) ≤ u i :=
        (le_div_iff₀ h2pi).1 (Int.floor_le _)
      have h2 : u i < ((k i : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).1 (Int.lt_floor_add_one _)
      fin_cases i
      · have h10 : (k 0 : ℝ) * (2 * Real.pi) ≤ u 0 := h1
        have h20 : u 0 < ((k 0 : ℝ) + 1) * (2 * Real.pi) := h2
        exact ⟨by show 0 ≤ u 0 - k 0 * (2 * Real.pi); linarith,
               by show u 0 - k 0 * (2 * Real.pi) ≤ 2 * Real.pi; linarith⟩
      · have h11 : (k 1 : ℝ) * (2 * Real.pi) ≤ u 1 := h1
        have h21 : u 1 < ((k 1 : ℝ) + 1) * (2 * Real.pi) := h2
        exact ⟨by show 0 ≤ u 1 - k 1 * (2 * Real.pi); linarith,
               by show u 1 - k 1 * (2 * Real.pi) ≤ 2 * Real.pi; linarith⟩
    · rw [πT_eq_iff]; intro i
      refine ⟨-k i, ?_⟩
      fin_cases i
      · change (u 0 - k 0 * (2 * Real.pi)) - u 0 = _; simp
      · change (u 1 - k 1 * (2 * Real.pi)) - u 1 = _; simp
  rw [← hsurj]
  exact hK.image πT_continuous

def cube2 (u₀ : E2) : Set E2 :=
  {u | ∀ i : Fin 2, |u i - u₀ i| < Real.pi / 2}

lemma isOpen_cube2 (u₀ : E2) : IsOpen (cube2 u₀) := by
  have : cube2 u₀ = ⋂ i : Fin 2, (fun u : E2 => |u i - u₀ i|) ⁻¹' Set.Iio (Real.pi / 2) := by
    ext u; simp [cube2]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (((coordCLM i).continuous.sub continuous_const).abs)

lemma self_mem_cube2 (u₀ : E2) : u₀ ∈ cube2 u₀ := fun _ => by simp [Real.pi_pos]

lemma injOn_πT_cube2 (u₀ : E2) : Set.InjOn πT (cube2 u₀) := fun u hu v hv huv => by
  refine sub_eq_zero.1 (lat2_eq_zero_of_abs_lt (πT_eq_iff.1 huv) fun i => ?_)
  have h1 := hu i; have h2 := hv i
  have : |(u - v) i| ≤ |u i - u₀ i| + |v i - u₀ i| := by
    change |u i - v i| ≤ _; rw [abs_sub_comm (v i)]; exact abs_sub_le (u i) (u₀ i) (v i)
  linarith [Real.pi_pos]

noncomputable def chartT2 (u₀ : E2) : OpenPartialHomeomorph T2 E2 where
  toFun x := if h : ∃ u ∈ cube2 u₀, πT u = x then Classical.choose h else u₀
  invFun := πT
  source := πT '' cube2 u₀
  target := cube2 u₀
  map_source' := by
    rintro _ ⟨u, hu, rfl⟩
    have hex : ∃ w ∈ cube2 u₀, πT w = πT u := ⟨u, hu, rfl⟩
    simp only [dif_pos hex]; exact (Classical.choose_spec hex).1
  map_target' u hu := ⟨u, hu, rfl⟩
  left_inv' := by
    rintro _ ⟨u, hu, rfl⟩
    have hex : ∃ w ∈ cube2 u₀, πT w = πT u := ⟨u, hu, rfl⟩
    simp only [dif_pos hex]; exact (Classical.choose_spec hex).2
  right_inv' u hu := by
    have hex : ∃ w ∈ cube2 u₀, πT w = πT u := ⟨u, hu, rfl⟩
    simp only [dif_pos hex]
    exact injOn_πT_cube2 u₀ (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2
  open_source := πT_isOpenMap _ (isOpen_cube2 u₀)
  open_target := isOpen_cube2 u₀
  continuousOn_toFun := by
    rw [continuousOn_open_iff (πT_isOpenMap _ (isOpen_cube2 u₀))]
    intro U hU
    have heq : πT '' cube2 u₀ ∩
        (fun x => if h : ∃ u ∈ cube2 u₀, πT u = x then Classical.choose h else u₀) ⁻¹' U =
        πT '' (cube2 u₀ ∩ U) := by
      ext x; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hxU⟩
        have hex : ∃ w ∈ cube2 u₀, πT w = πT u := ⟨u, hu, rfl⟩
        have hch : Classical.choose hex = u :=
          injOn_πT_cube2 u₀ (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2
        simp only [Set.mem_preimage, dif_pos hex, hch] at hxU
        exact ⟨u, ⟨hu, hxU⟩, rfl⟩
      · rintro ⟨u, ⟨hu, huU⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        have hex : ∃ w ∈ cube2 u₀, πT w = πT u := ⟨u, hu, rfl⟩
        have hch : Classical.choose hex = u :=
          injOn_πT_cube2 u₀ (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2
        simp only [Set.mem_preimage, dif_pos hex, hch]; exact huU
    rw [heq]; exact πT_isOpenMap _ ((isOpen_cube2 u₀).inter hU)
  continuousOn_invFun := πT_continuous.continuousOn

@[simp] lemma chartT2_apply_πT {u₀ u : E2} (hu : u ∈ cube2 u₀) : chartT2 u₀ (πT u) = u :=
  (chartT2 u₀).right_inv hu

lemma chartT2_trans_eventuallyEq (u₀ v₀ : E2) {u : E2}
    (hu : u ∈ cube2 u₀) (hv : πT u ∈ (chartT2 v₀).source) :
    (chartT2 v₀ ∘ (chartT2 u₀).symm) =ᶠ[nhds u] fun y => y + (chartT2 v₀ (πT u) - u) := by
  set w := chartT2 v₀ (πT u)
  have hw : w ∈ cube2 v₀ := (chartT2 v₀).map_source hv
  have hwu : w - u ∈ lat2 := πT_eq_iff.1 ((chartT2 v₀).left_inv hv)
  have hopen : IsOpen {y : E2 | y + (w - u) ∈ cube2 v₀} :=
    (isOpen_cube2 v₀).preimage (continuous_id.add continuous_const)
  have hmem : u ∈ {y : E2 | y + (w - u) ∈ cube2 v₀} := by simpa using hw
  filter_upwards [hopen.mem_nhds hmem] with y hy
  change chartT2 v₀ (πT y) = y + (w - u)
  have hπ : πT (y + (w - u)) = πT y := πT_eq_iff.2 (by simpa using hwu)
  rw [← hπ, chartT2_apply_πT hy]

noncomputable def repT2 (x : T2) : E2 := Classical.choose (πT_surjective x)

@[simp] lemma πT_repT2 (x : T2) : πT (repT2 x) = x := Classical.choose_spec (πT_surjective x)

noncomputable instance : ChartedSpace E2 T2 where
  atlas := Set.range chartT2
  chartAt x := chartT2 (repT2 x)
  mem_chart_source x := ⟨repT2 x, self_mem_cube2 _, πT_repT2 x⟩
  chart_mem_atlas x := ⟨repT2 x, rfl⟩

instance : HasGroupoid T2 (contDiffGroupoid ∞ (𝓡 2)) := by
  refine ⟨fun he he' => ?_⟩
  rcases he with ⟨u₀, rfl⟩; rcases he' with ⟨v₀, rfl⟩
  refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
  · intro u hu
    have heq := chartT2_trans_eventuallyEq u₀ v₀ hu.1.1 hu.1.2
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq heq).contDiffWithinAt
  · intro u hu
    have heq := chartT2_trans_eventuallyEq v₀ u₀ hu.1.1 hu.1.2
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq heq).contDiffWithinAt

instance : IsManifold (𝓡 2) ∞ T2 := ⟨⟩

lemma chartAt_T2_eq (x : T2) : chartAt E2 x = chartT2 (repT2 x) := rfl

lemma contMDiff_πT : ContMDiff 𝓘(ℝ, E2) (𝓡 2) ∞ πT := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨πT_continuous.continuousAt, ?_⟩
  have hsrc : πT u ∈ (chartT2 (repT2 (πT u))).source := mem_chart_source E2 (πT u)
  have heq := chartT2_trans_eventuallyEq u (repT2 (πT u)) (self_mem_cube2 u) hsrc
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq heq).contDiffWithinAt

lemma mfderiv_πT (u : E2) : mfderiv 𝓘(ℝ, E2) (𝓡 2) πT u = ContinuousLinearMap.id ℝ E2 := by
  have hsrc : πT u ∈ (chartT2 (repT2 (πT u))).source := mem_chart_source E2 (πT u)
  have heq : (extChartAt (𝓡 2) (πT u) ∘ πT) =ᶠ[nhds u]
      fun y => y + (chartT2 (repT2 (πT u)) (πT u) - u) :=
    chartT2_trans_eventuallyEq u (repT2 (πT u)) (self_mem_cube2 u) hsrc
  have hfd : HasFDerivAt (extChartAt (𝓡 2) (πT u) ∘ πT) (ContinuousLinearMap.id ℝ E2) u :=
    ((hasFDerivAt_id u).add_const _).congr_of_eventuallyEq heq
  have hmf : HasMFDerivAt 𝓘(ℝ, E2) (𝓡 2) πT u (ContinuousLinearMap.id ℝ E2) :=
    ⟨πT_continuous.continuousAt, hfd.hasFDerivWithinAt⟩
  exact hmf.mfderiv

lemma contMDiff_T2_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : T2 → F} :
    ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f ↔ ContDiff ℝ ∞ (f ∘ πT) := by
  constructor
  · intro hf; exact contMDiff_iff_contDiff.1 (hf.comp contMDiff_πT)
  · intro hf x
    rw [contMDiffAt_iff]
    have hcont : Continuous f := by
      rw [continuous_iff_continuousAt]; intro y
      have hsrc := (chartAt E2 y).open_source.mem_nhds (mem_chart_source E2 y)
      have heq : f =ᶠ[nhds y] (f ∘ πT) ∘ chartAt E2 y := by
        filter_upwards [hsrc] with z hz
        change f z = f (πT (chartAt E2 y z))
        congr 1; exact ((chartAt E2 y).left_inv hz).symm
      exact (hf.continuous.continuousAt.comp
        ((chartAt E2 y).continuousAt (mem_chart_source E2 y))).congr heq.symm
    exact ⟨hcont.continuousAt, hf.contDiffAt.contDiffWithinAt⟩

lemma mfderiv_T2_comp_πT {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : T2 → F}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f) (u : E2) :
    mfderiv (𝓡 2) 𝓘(ℝ, F) f (πT u) = fderiv ℝ (f ∘ πT) u := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, F) f (πT u) := (hf (πT u)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) πT u := (contMDiff_πT u).mdifferentiableAt (by simp)
  have hch := mfderiv_comp u h1 h2
  rw [mfderiv_πT, mfderiv_eq_fderiv] at hch
  ext v; exact (congrArg (fun L => L v) hch).symm

lemma dirDiff_T2 (f : T2 → ℝ) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (u v : E2) :
    OMA.S_mo_419124.dirDiff 2 f (πT u) v = fderiv ℝ (f ∘ πT) u v := by
  unfold OMA.S_mo_419124.dirDiff
  rw [mfderiv_T2_comp_πT hf u]; rfl

lemma curveVel_πT_comp {c : ℝ → E2} (hc : ContDiff ℝ ∞ c) (s : ℝ) :
    OMA.S_mo_419124.curveVel 2 (πT ∘ c) s = deriv c s := by
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (πT ∘ c) s 1 = deriv c s
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) πT (c s) :=
    (contMDiff_πT (c s)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) c s :=
    (hc.contMDiff s).mdifferentiableAt (by simp)
  have hch := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp s h1 h2)
  rw [mfderiv_πT, mfderiv_eq_fderiv] at hch
  exact hch

lemma tangentTriv_T2_snd (x : T2) {z : TangentBundle (𝓡 2) T2}
    (hz : z.proj ∈ (chartAt E2 x).source) :
    (trivializationAt E2 (TangentSpace (𝓡 2)) x z).2 = z.2 := by
  rw [TangentBundle.trivializationAt_apply]
  have hmem : chartAt E2 z.proj z.proj ∈ cube2 (repT2 z.proj) :=
    (chartAt E2 z.proj).map_source (mem_chart_source E2 z.proj)
  have hsrc : πT (chartAt E2 z.proj z.proj) ∈ (chartAt E2 x).source := by
    have hli : πT (chartAt E2 z.proj z.proj) = z.proj :=
      (chartAt E2 z.proj).left_inv (mem_chart_source E2 z.proj)
    rwa [hli]
  have heq := chartT2_trans_eventuallyEq (repT2 z.proj) (repT2 x) hmem hsrc
  have hfd : HasFDerivAt (chartAt E2 x ∘ (chartAt E2 z.proj).symm)
      (ContinuousLinearMap.id ℝ E2) (chartAt E2 z.proj z.proj) :=
    ((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq heq
  change fderivWithin ℝ (chartAt E2 x ∘ (chartAt E2 z.proj).symm)
    (Set.range (𝓡 2)) (chartAt E2 z.proj z.proj) z.2 = z.2
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hfd.fderiv]
  rfl

lemma contMDiff_mkTangent_T2 {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HM N]
    {φ : N → T2} {V : N → E2} :
    ContMDiff IM (𝓡 2).tangent ∞ (fun a => OMA.S_mo_419124.mkTangent 2 (φ a) (V a)) ↔
      ContMDiff IM (𝓡 2) ∞ φ ∧ ContMDiff IM 𝓘(ℝ, E2) ∞ V := by
  constructor
  · intro h
    refine ⟨fun a => ((Bundle.contMDiffAt_totalSpace.1 (h a)).1), fun a => ?_⟩
    have ha := Bundle.contMDiffAt_totalSpace.1 (h a)
    have hcont : ContinuousAt φ a := ha.1.continuousAt
    have hev : (fun b => (trivializationAt E2 (TangentSpace (𝓡 2)) (φ a)
        (OMA.S_mo_419124.mkTangent 2 (φ b) (V b))).2) =ᶠ[nhds a] V := by
      filter_upwards [hcont.preimage_mem_nhds
        ((chartAt E2 (φ a)).open_source.mem_nhds (mem_chart_source E2 (φ a)))] with b hb
      exact tangentTriv_T2_snd (φ a) hb
    exact ha.2.congr_of_eventuallyEq hev.symm
  · rintro ⟨hφ, hV⟩ a
    refine Bundle.contMDiffAt_totalSpace.2 ⟨hφ a, ?_⟩
    have hev : (fun b => (trivializationAt E2 (TangentSpace (𝓡 2)) (φ a)
        (OMA.S_mo_419124.mkTangent 2 (φ b) (V b))).2) =ᶠ[nhds a] V := by
      filter_upwards [(hφ a).continuousAt.preimage_mem_nhds
        ((chartAt E2 (φ a)).open_source.mem_nhds (mem_chart_source E2 (φ a)))] with b hb
      exact tangentTriv_T2_snd (φ a) hb
    exact (hV a).congr_of_eventuallyEq hev

lemma smooth_curveVel_T2 {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {g : EM → T2} (hg : ContMDiff 𝓘(ℝ, EM) (𝓡 2) ∞ g) (e : EM) :
    ContDiff ℝ ∞ (fun x : EM => (mfderiv 𝓘(ℝ, EM) (𝓡 2) g x e : E2)) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  let ch := chartAt E2 (g x₀)
  have hG : ContDiffAt ℝ ∞ (ch ∘ g) x₀ := by
    have hm := hg x₀; rw [contMDiffAt_iff] at hm
    exact (hm.2.contDiffAt (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hev : (fun x : EM => (mfderiv 𝓘(ℝ, EM) (𝓡 2) g x e : E2)) =ᶠ[nhds x₀]
      fun x => fderiv ℝ (ch ∘ g) x e := by
    filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
      (ch.open_source.mem_nhds (mem_chart_source E2 (g x₀))),
      ((hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with x hx hGx
    have hli0 : πT (chartAt E2 (g x) (g x)) = g x :=
      (chartAt E2 (g x)).left_inv (mem_chart_source E2 (g x))
    have htr := chartT2_trans_eventuallyEq (repT2 (g x)) (repT2 (g x₀))
      ((chartAt E2 (g x)).map_source (mem_chart_source E2 (g x))) (by rwa [hli0])
    have hc2 : ContinuousAt (fun y => chartAt E2 (g x) (g y)) x :=
      ContinuousAt.comp (g := chartAt E2 (g x))
        ((chartAt E2 (g x)).continuousAt (mem_chart_source E2 (g x))) hg.continuous.continuousAt
    have hloc : (ch ∘ g) =ᶠ[nhds x] fun y => chartAt E2 (g x) (g y) +
        (ch (g x) - chartAt E2 (g x) (g x)) := by
      filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
        ((chartAt E2 (g x)).open_source.mem_nhds (mem_chart_source E2 (g x))),
        hc2.eventually htr] with y hy1 hy2
      have hli1 : πT (chartAt E2 (g x) (g y)) = g y := (chartAt E2 (g x)).left_inv hy1
      change ch (πT (chartAt E2 (g x) (g y))) =
        chartAt E2 (g x) (g y) + (ch (πT (chartAt E2 (g x) (g x))) - chartAt E2 (g x) (g x)) at hy2
      rwa [hli1, hli0] at hy2
    let Lx : EM →L[ℝ] E2 := mfderiv 𝓘(ℝ, EM) (𝓡 2) g x
    have h0 : HasFDerivAt (chartAt E2 (g x) ∘ g) Lx x :=
      (((hg x).mdifferentiableAt (by simp)).hasMFDerivAt).2.hasFDerivAt (by simp)
    have h1 : HasFDerivAt (ch ∘ g) Lx x :=
      (HasFDerivAt.add_const (c := (ch (g x) - chartAt E2 (g x) (g x) : E2)) h0).congr_of_eventuallyEq hloc
    change Lx e = fderiv ℝ (ch ∘ g) x e
    rw [h1.unique (hGx.differentiableAt (by simp)).hasFDerivAt]
  exact ((ContinuousLinearMap.apply ℝ E2 e).contDiff.contDiffAt.comp x₀
    (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).congr_of_eventuallyEq hev

lemma lift_smooth_curve_T2 {c : ℝ → T2} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c) :
    ∃ u : ℝ → E2, ContDiff ℝ ∞ u ∧ (∀ s, πT (u s) = c s) ∧
      ∀ s, deriv u s = OMA.S_mo_419124.curveVel 2 c s := by
  let v : ℝ → E2 := fun s => OMA.S_mo_419124.curveVel 2 c s
  have hv : ContDiff ℝ ∞ v := smooth_curveVel_T2 hc 1
  let u₀ : E2 := repT2 (c 0)
  let u : ℝ → E2 := fun s => u₀ + ∫ τ in (0 : ℝ)..s, v τ
  have hu_deriv : ∀ s, HasDerivAt u (v s) s := fun s => by
    simpa [u] using (intervalIntegral.integral_hasDerivAt_right
      (hv.continuous.intervalIntegrable 0 s)
      (hv.continuous.stronglyMeasurableAtFilter volume (nhds s))
      hv.continuous.continuousAt).const_add u₀
  have hu_smooth : ContDiff ℝ ∞ u :=
    contDiff_infty_iff_deriv.2 ⟨fun s => (hu_deriv s).differentiableAt, by
      have hdeq : deriv u = v := funext fun s => (hu_deriv s).deriv
      rwa [hdeq]⟩
  have hset_closed : IsClosed {s : ℝ | πT (u s) = c s} :=
    isClosed_eq (πT_continuous.comp hu_smooth.continuous) hc.continuous
  have hset_open : IsOpen {s : ℝ | πT (u s) = c s} := by
    rw [Metric.isOpen_iff]; intro s₀ hs₀
    change πT (u s₀) = c s₀ at hs₀
    let ch := chartT2 (u s₀)
    have h1 : ∀ᶠ s in nhds s₀, u s ∈ cube2 (u s₀) :=
      hu_smooth.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_cube2 (u s₀)).mem_nhds (self_mem_cube2 _))
    have h2 : ∀ᶠ s in nhds s₀, c s ∈ ch.source :=
      hc.continuous.continuousAt.preimage_mem_nhds
        (ch.open_source.mem_nhds ⟨u s₀, self_mem_cube2 _, hs₀⟩)
    rcases Metric.eventually_nhds_iff.1 (h1.and h2) with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hsub : ∀ t, dist t s₀ < δ → HasDerivAt (fun τ => u τ - ch (c τ)) 0 t := fun t ht => by
      have ⟨htu, htc⟩ := hball ht
      have hcd : HasDerivAt (ch ∘ c) (v t) t := by
        have hch_eq : (ch ∘ c) =ᶠ[nhds t]
            fun τ => chartAt E2 (c t) (c τ) + (ch (c t) - chartAt E2 (c t) (c t)) := by
          have hev_t := hc.continuous.continuousAt.preimage_mem_nhds
            (((chartAt E2 (c t)).open_source.inter ch.open_source).mem_nhds
              ⟨mem_chart_source E2 (c t), htc⟩)
          have htr := chartT2_trans_eventuallyEq (repT2 (c t)) (u s₀)
            ((chartAt E2 (c t)).map_source (mem_chart_source E2 (c t)))
            (by
              have hli : πT (chartAt E2 (c t) (c t)) = c t :=
                (chartAt E2 (c t)).left_inv (mem_chart_source E2 (c t))
              rwa [hli])
          have hcomp := ((chartAt E2 (c t)).continuousAt
            (mem_chart_source E2 (c t))).comp hc.continuous.continuousAt
          filter_upwards [hev_t, hcomp.eventually htr] with τ hτ hτr
          change ch (c τ) = _
          have hli1 : πT (chartAt E2 (c t) (c τ)) = c τ := (chartAt E2 (c t)).left_inv hτ.1
          have hli0 : πT (chartAt E2 (c t) (c t)) = c t :=
            (chartAt E2 (c t)).left_inv (mem_chart_source E2 (c t))
          change ch (πT (chartAt E2 (c t) (c τ))) =
            chartAt E2 (c t) (c τ) + (ch (πT (chartAt E2 (c t) (c t))) - chartAt E2 (c t) (c t)) at hτr
          rwa [hli1, hli0] at hτr
        have hbase : HasDerivAt (fun τ => chartAt E2 (c t) (c τ)) (v t) t := by
          let Lt : ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t
          have h0 : HasFDerivAt (chartAt E2 (c t) ∘ c) Lt t :=
            (((hc t).mdifferentiableAt (by simp)).hasMFDerivAt).2.hasFDerivAt (by simp)
          exact HasFDerivAt.hasDerivAt (f := chartAt E2 (c t) ∘ c) (f' := Lt) h0
        exact (hbase.add_const _).congr_of_eventuallyEq hch_eq
      have hd := (hu_deriv t).sub hcd; rw [sub_self] at hd; exact hd
    have hconv : Convex ℝ (Metric.ball s₀ δ) := convex_ball s₀ δ
    have heq : u s - ch (c s) = u s₀ - ch (c s₀) :=
      hconv.is_const_of_fderivWithin_eq_zero
        (fun t ht => (hsub t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hd := hsub t ht
          rw [fderivWithin_eq_fderiv (IsOpen.uniqueDiffWithinAt Metric.isOpen_ball ht) hd.differentiableAt, hd.hasFDerivAt.fderiv]
          simp)
        hs (Metric.mem_ball_self hδ)
    have h0 : u s₀ - ch (c s₀) = 0 := by
      rw [← hs₀, chartT2_apply_πT (self_mem_cube2 _), sub_self]
    have hus : u s = ch (c s) := sub_eq_zero.1 (heq.trans h0)
    change πT (u s) = c s
    rw [hus]; exact ch.left_inv (hball hs).2
  have h0mem : (0 : ℝ) ∈ {s : ℝ | πT (u s) = c s} := by simp [u, u₀]
  have hall : {s : ℝ | πT (u s) = c s} = Set.univ :=
    IsClopen.eq_univ ⟨hset_closed, hset_open⟩ ⟨0, h0mem⟩
  exact ⟨u, hu_smooth, fun s => Set.eq_univ_iff_forall.1 hall s, fun s => (hu_deriv s).deriv⟩

/-! Cotangent bundle `Tstar2 = T2 × E2` as a smooth `2 * 2`-manifold. -/

abbrev Tstar2 : Type := T2 × E2

noncomputable def chartTstar (u₀ : E2) : OpenPartialHomeomorph Tstar2 E4 :=
  ((chartT2 u₀).prod (OpenPartialHomeomorph.refl E2)).transHomeomorph equiv4.toHomeomorph

lemma chartTstar_trans_eventuallyEq (u₀ v₀ : E2) {z : E4}
    (hz : z ∈ (chartTstar u₀).target) (hv : (chartTstar u₀).symm z ∈ (chartTstar v₀).source) :
    (chartTstar v₀ ∘ (chartTstar u₀).symm) =ᶠ[nhds z]
      fun y => y + equiv4 (chartT2 v₀ (πT (equiv4.symm z).1) - (equiv4.symm z).1, 0) := by
  have hu : (equiv4.symm z).1 ∈ cube2 u₀ := hz.1
  have hvs : πT (equiv4.symm z).1 ∈ (chartT2 v₀).source := hv.1
  have htr := chartT2_trans_eventuallyEq u₀ v₀ hu hvs
  have hcont : ContinuousAt (fun y : E4 => (equiv4.symm y).1) z :=
    continuous_fst.continuousAt.comp equiv4.symm.continuous.continuousAt
  filter_upwards [hcont.eventually htr] with y hy
  change equiv4 (chartT2 v₀ (πT (equiv4.symm y).1), (equiv4.symm y).2) = _
  change chartT2 v₀ (πT (equiv4.symm y).1) =
    (equiv4.symm y).1 + (chartT2 v₀ (πT (equiv4.symm z).1) - (equiv4.symm z).1) at hy
  rw [hy]
  have hpair2 : (equiv4.symm y).1 + (chartT2 v₀ (πT (equiv4.symm z).1) - (equiv4.symm z).1) = (equiv4.symm y + (chartT2 v₀ (πT (equiv4.symm z).1) - (equiv4.symm z).1, 0)).1 := rfl
  rw [show ((equiv4.symm y).1 + (chartT2 v₀ (πT (equiv4.symm z).1) - (equiv4.symm z).1), (equiv4.symm y).2) = equiv4.symm y + (chartT2 v₀ (πT (equiv4.symm z).1) - (equiv4.symm z).1, 0) by ext <;> simp, map_add, equiv4.apply_symm_apply]

noncomputable instance : ChartedSpace E4 Tstar2 where
  atlas := Set.range chartTstar
  chartAt p := chartTstar (repT2 p.1)
  mem_chart_source p := ⟨⟨repT2 p.1, self_mem_cube2 _, πT_repT2 p.1⟩, trivial⟩
  chart_mem_atlas p := ⟨repT2 p.1, rfl⟩

instance : HasGroupoid Tstar2 (contDiffGroupoid ∞ (𝓡 (2 * 2))) := by
  refine ⟨fun he he' => ?_⟩
  rcases he with ⟨u₀, rfl⟩; rcases he' with ⟨v₀, rfl⟩
  refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
  · intro z hz
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
      (chartTstar_trans_eventuallyEq u₀ v₀ hz.1.1 hz.1.2)).contDiffWithinAt
  · intro z hz
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
      (chartTstar_trans_eventuallyEq v₀ u₀ hz.1.1 hz.1.2)).contDiffWithinAt

instance : IsManifold (𝓡 (2 * 2)) ∞ Tstar2 := ⟨⟩

lemma tangentTriv_Tstar_snd (p : Tstar2) {z : TangentBundle (𝓡 (2 * 2)) Tstar2}
    (hz : z.proj ∈ (chartAt E4 p).source) :
    (trivializationAt E4 (TangentSpace (𝓡 (2 * 2))) p z).2 = z.2 := by
  rw [TangentBundle.trivializationAt_apply]
  have hmem : chartAt E4 z.proj z.proj ∈ (chartAt E4 z.proj).target :=
    (chartAt E4 z.proj).map_source (mem_chart_source E4 z.proj)
  have hsrc : (chartAt E4 z.proj).symm (chartAt E4 z.proj z.proj) ∈ (chartAt E4 p).source := by
    rwa [(chartAt E4 z.proj).left_inv (mem_chart_source E4 z.proj)]
  have heq := chartTstar_trans_eventuallyEq (repT2 z.proj.1) (repT2 p.1) hmem hsrc
  have hfd : HasFDerivAt (chartAt E4 p ∘ (chartAt E4 z.proj).symm)
      (ContinuousLinearMap.id ℝ E4) (chartAt E4 z.proj z.proj) :=
    ((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq heq
  change fderivWithin ℝ (chartAt E4 p ∘ (chartAt E4 z.proj).symm)
    (Set.range (𝓡 (2 * 2))) (chartAt E4 z.proj z.proj) z.2 = z.2
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hfd.fderiv]
  rfl

lemma contMDiff_mkTangent_Tstar {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HM N]
    {φ : N → Tstar2} {V : N → E4} :
    ContMDiff IM (𝓡 (2 * 2)).tangent ∞
        (fun a => OMA.S_mo_419124.mkTangent (2 * 2) (φ a) (V a)) ↔
      ContMDiff IM (𝓡 (2 * 2)) ∞ φ ∧ ContMDiff IM 𝓘(ℝ, E4) ∞ V := by
  constructor
  · intro h
    refine ⟨fun a => (Bundle.contMDiffAt_totalSpace.1 (h a)).1, fun a => ?_⟩
    have ha := Bundle.contMDiffAt_totalSpace.1 (h a)
    have hev : (fun b => (trivializationAt E4 (TangentSpace (𝓡 (2 * 2))) (φ a)
        (OMA.S_mo_419124.mkTangent (2 * 2) (φ b) (V b))).2) =ᶠ[nhds a] V := by
      filter_upwards [ha.1.continuousAt.preimage_mem_nhds
        ((chartAt E4 (φ a)).open_source.mem_nhds (mem_chart_source E4 (φ a)))] with b hb
      exact tangentTriv_Tstar_snd (φ a) hb
    exact ha.2.congr_of_eventuallyEq hev.symm
  · rintro ⟨hφ, hV⟩ a
    refine Bundle.contMDiffAt_totalSpace.2 ⟨hφ a, ?_⟩
    have hev : (fun b => (trivializationAt E4 (TangentSpace (𝓡 (2 * 2))) (φ a)
        (OMA.S_mo_419124.mkTangent (2 * 2) (φ b) (V b))).2) =ᶠ[nhds a] V := by
      filter_upwards [(hφ a).continuousAt.preimage_mem_nhds
        ((chartAt E4 (φ a)).open_source.mem_nhds (mem_chart_source E4 (φ a)))] with b hb
      exact tangentTriv_Tstar_snd (φ a) hb
    exact (hV a).congr_of_eventuallyEq hev

lemma contMDiff_proj_Tstar : ContMDiff (𝓡 (2 * 2)) (𝓡 2) ∞ (Prod.fst : Tstar2 → T2) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  have hcd : ContDiff ℝ ∞ (fun z : E4 => (equiv4.symm z).1) :=
    contDiff_fst.comp equiv4.symm.contDiff
  refine hcd.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hopen : IsOpen {z : E4 | (equiv4.symm z).1 ∈ cube2 (repT2 p.1)} :=
      (isOpen_cube2 _).preimage (continuous_fst.comp equiv4.symm.continuous)
    have hmem : chartAt E4 p p ∈ {z : E4 | (equiv4.symm z).1 ∈ cube2 (repT2 p.1)} :=
      ((chartAt E4 p).map_source (mem_chart_source E4 p)).1
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
    change chartT2 (repT2 p.1) (πT (equiv4.symm z).1) = (equiv4.symm z).1
    exact chartT2_apply_πT hz
  · have hmem : (equiv4.symm (chartAt E4 p p)).1 ∈ cube2 (repT2 p.1) :=
      ((chartAt E4 p).map_source (mem_chart_source E4 p)).1
    change chartT2 (repT2 p.1) (πT (equiv4.symm (chartAt E4 p p)).1) = _
    exact chartT2_apply_πT hmem

lemma contMDiff_snd_Tstar : ContMDiff (𝓡 (2 * 2)) 𝓘(ℝ, E2) ∞ (Prod.snd : Tstar2 → E2) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  exact (contDiff_snd.comp equiv4.symm.contDiff).contDiffAt.contDiffWithinAt.congr
    (fun _ _ => rfl) rfl

lemma contMDiff_mk_Tstar {f : T2 → E2} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ f) :
    ContMDiff (𝓡 2) (𝓡 (2 * 2)) ∞ (fun x : T2 => (x, f x)) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_id.prodMk hf.continuous).continuousAt, ?_⟩
  have hfc : ContDiff ℝ ∞ (f ∘ πT) := contMDiff_T2_iff.1 hf
  refine (equiv4.contDiff.comp (contDiff_id.prodMk hfc)).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_cube2 (repT2 x)).mem_nhds
      ((chartAt E2 x).map_source (mem_chart_source E2 x)))] with u hu
    change equiv4 (chartT2 (repT2 x) (πT u), f (πT u)) = equiv4 (u, f (πT u))
    rw [chartT2_apply_πT hu]
  · have hu : chartAt E2 x x ∈ cube2 (repT2 x) :=
      (chartAt E2 x).map_source (mem_chart_source E2 x)
    have hli : πT (chartAt E2 x x) = x := (chartAt E2 x).left_inv (mem_chart_source E2 x)
    change equiv4 (chartT2 (repT2 x) (πT (chartAt E2 x x)), f (πT (chartAt E2 x x))) =
      equiv4 (chartAt E2 x x, f (πT (chartAt E2 x x)))
    rw [chartT2_apply_πT hu]

lemma mfderiv_proj_Tstar (p : Tstar2) (w : E4) :
    mfderiv (𝓡 (2 * 2)) (𝓡 2) (Prod.fst : Tstar2 → T2) p w = (equiv4.symm w).1 := by
  let L : E4 →L[ℝ] E2 := (ContinuousLinearMap.fst ℝ E2 E2).comp equiv4.symm.toContinuousLinearMap
  have hopen : IsOpen {z : E4 | (equiv4.symm z).1 ∈ cube2 (repT2 p.1)} :=
    (isOpen_cube2 _).preimage (continuous_fst.comp equiv4.symm.continuous)
  have hmem : chartAt E4 p p ∈ {z : E4 | (equiv4.symm z).1 ∈ cube2 (repT2 p.1)} :=
    ((chartAt E4 p).map_source (mem_chart_source E4 p)).1
  have heq : (extChartAt (𝓡 2) p.1 ∘ (Prod.fst : Tstar2 → T2) ∘ (extChartAt (𝓡 (2 * 2)) p).symm)
      =ᶠ[nhds (extChartAt (𝓡 (2 * 2)) p p)] L := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact chartT2_apply_πT hz
  have hmf : HasMFDerivAt (𝓡 (2 * 2)) (𝓡 2) (Prod.fst : Tstar2 → T2) p L := by
    refine ⟨continuous_fst.continuousAt, (L.hasFDerivAt.congr_of_eventuallyEq ?_).hasFDerivWithinAt⟩
    exact heq
  rw [hmf.mfderiv]; rfl

/-! ### Section 2. Flat Riemannian metric, Levi-Civita connection, and cotangent bundle -/

noncomputable def flatInnerCLM : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (innerₛₗ ℝ) 1 fun u v => by
    change |inner ℝ u v| ≤ 1 * ‖u‖ * ‖v‖; simpa using abs_real_inner_le_norm u v

@[simp] lemma flatInnerCLM_apply (u v : E2) : flatInnerCLM u v = inner ℝ u v := rfl

noncomputable def flatMetric : OMA.S_mo_419124.RiemannianMetric 2 T2 where
  inner _ := flatInnerCLM
  smooth V W hV hW := by
    have hVc : ContDiff ℝ ∞ (fun u => (V (πT u) : E2)) :=
      contMDiff_T2_iff.1 (contMDiff_mkTangent_T2.1 hV).2
    have hWc : ContDiff ℝ ∞ (fun u => (W (πT u) : E2)) :=
      contMDiff_T2_iff.1 (contMDiff_mkTangent_T2.1 hW).2
    exact contMDiff_T2_iff.2 (hVc.inner ℝ hWc)
  symm _ v w := let ve : E2 := v; let we : E2 := w; real_inner_comm we ve
  pos _ v hv := by
    let ve : E2 := v
    have hve : ve ≠ 0 := hv
    exact lt_of_le_of_ne (real_inner_self_nonneg (x := ve)) fun h =>
      hve ((inner_self_eq_zero (𝕜 := ℝ) (x := ve)).1 h.symm)

lemma lift_smooth_surface_mixed_deriv {Γ : ℝ × ℝ → T2}
    (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Γ) (r s : ℝ) :
    HasDerivAt (fun ρ => OMA.S_mo_419124.curveVel 2 (fun τ => Γ (ρ, τ)) s)
      (deriv (fun τ => OMA.S_mo_419124.curveVel 2 (fun ρ => Γ (ρ, τ)) r) s) r := by
  let ch := chartAt E2 (Γ (r, s))
  let G : ℝ × ℝ → E2 := ch ∘ Γ
  have hopen : ∀ᶠ z in nhds (r, s), Γ z ∈ ch.source :=
    hΓ.continuous.continuousAt.preimage_mem_nhds
      (ch.open_source.mem_nhds (mem_chart_source E2 (Γ (r, s))))
  have hG : ContDiffAt ℝ ∞ G (r, s) := by
    have hm := hΓ (r, s)
    rw [contMDiffAt_iff] at hm
    exact (hm.2.contDiffAt (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hvel_s : ∀ᶠ z : ℝ × ℝ in nhds (r, s),
      OMA.S_mo_419124.curveVel 2 (fun τ => Γ (z.1, τ)) z.2 = fderiv ℝ G z (0, 1) := by
    filter_upwards [hopen, ((hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with z hz hGz
    have hli0 : πT (chartAt E2 (Γ z) (Γ z)) = Γ z :=
      (chartAt E2 (Γ z)).left_inv (mem_chart_source E2 (Γ z))
    have htr := chartT2_trans_eventuallyEq (repT2 (Γ z)) (repT2 (Γ (r, s)))
      ((chartAt E2 (Γ z)).map_source (mem_chart_source E2 (Γ z))) (by rwa [hli0])
    have hτ_ev : (fun τ => G (z.1, τ)) =ᶠ[nhds z.2]
        fun τ => chartAt E2 (Γ z) (Γ (z.1, τ)) +
          (ch (Γ z) - chartAt E2 (Γ z) (Γ z)) := by
      have hcτ : ContinuousAt (fun τ => Γ (z.1, τ)) z.2 :=
        hΓ.continuous.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
      have hcτ2 : ContinuousAt (fun τ => chartAt E2 (Γ z) (Γ (z.1, τ))) z.2 :=
        ContinuousAt.comp (g := chartAt E2 (Γ z))
          ((chartAt E2 (Γ z)).continuousAt (mem_chart_source E2 (Γ z))) hcτ
      filter_upwards [hcτ.preimage_mem_nhds
        ((chartAt E2 (Γ z)).open_source.mem_nhds (mem_chart_source E2 (Γ z))),
        hcτ2.eventually htr] with τ hτ1 hτ2
      have hli1 : πT (chartAt E2 (Γ z) (Γ (z.1, τ))) = Γ (z.1, τ) :=
        (chartAt E2 (Γ z)).left_inv hτ1
      change ch (πT (chartAt E2 (Γ z) (Γ (z.1, τ)))) =
        chartAt E2 (Γ z) (Γ (z.1, τ)) + (ch (πT (chartAt E2 (Γ z) (Γ z))) - chartAt E2 (Γ z) (Γ z))
        at hτ2
      rwa [hli1, hli0] at hτ2
    have hbase : HasDerivAt (fun τ => chartAt E2 (Γ z) (Γ (z.1, τ)))
        (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (z.1, τ)) z.2 : E2) z.2 := by
      have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun τ => Γ (z.1, τ)) :=
        hΓ.comp (contMDiff_const.prodMk_space contMDiff_id)
      let Lz : ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => Γ (z.1, τ)) z.2
      have h0 : HasFDerivAt (chartAt E2 (Γ z) ∘ fun τ => Γ (z.1, τ)) Lz z.2 :=
        (((hc z.2).mdifferentiableAt (by simp)).hasMFDerivAt).2.hasFDerivAt (by simp)
      exact HasFDerivAt.hasDerivAt (f' := Lz) h0
    have h1 : HasDerivAt (fun τ => G (z.1, τ))
        (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (z.1, τ)) z.2 : E2) z.2 :=
      (hbase.add_const _).congr_of_eventuallyEq hτ_ev
    have h2 : HasDerivAt (fun τ => G (z.1, τ)) (fderiv ℝ G z (0, 1)) z.2 :=
      (hGz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    exact h1.unique h2
  have hvel_r : ∀ᶠ z : ℝ × ℝ in nhds (r, s),
      OMA.S_mo_419124.curveVel 2 (fun ρ => Γ (ρ, z.2)) z.1 = fderiv ℝ G z (1, 0) := by
    filter_upwards [hopen, ((hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with z hz hGz
    have hli0 : πT (chartAt E2 (Γ z) (Γ z)) = Γ z :=
      (chartAt E2 (Γ z)).left_inv (mem_chart_source E2 (Γ z))
    have htr := chartT2_trans_eventuallyEq (repT2 (Γ z)) (repT2 (Γ (r, s)))
      ((chartAt E2 (Γ z)).map_source (mem_chart_source E2 (Γ z))) (by rwa [hli0])
    have hρ_ev : (fun ρ => G (ρ, z.2)) =ᶠ[nhds z.1]
        fun ρ => chartAt E2 (Γ z) (Γ (ρ, z.2)) +
          (ch (Γ z) - chartAt E2 (Γ z) (Γ z)) := by
      have hcρ : ContinuousAt (fun ρ => Γ (ρ, z.2)) z.1 :=
        hΓ.continuous.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
      have hcρ2 : ContinuousAt (fun ρ => chartAt E2 (Γ z) (Γ (ρ, z.2))) z.1 :=
        ContinuousAt.comp (g := chartAt E2 (Γ z))
          ((chartAt E2 (Γ z)).continuousAt (mem_chart_source E2 (Γ z))) hcρ
      filter_upwards [hcρ.preimage_mem_nhds
        ((chartAt E2 (Γ z)).open_source.mem_nhds (mem_chart_source E2 (Γ z))),
        hcρ2.eventually htr] with ρ hρ1 hρ2
      have hli1 : πT (chartAt E2 (Γ z) (Γ (ρ, z.2))) = Γ (ρ, z.2) :=
        (chartAt E2 (Γ z)).left_inv hρ1
      change ch (πT (chartAt E2 (Γ z) (Γ (ρ, z.2)))) =
        chartAt E2 (Γ z) (Γ (ρ, z.2)) + (ch (πT (chartAt E2 (Γ z) (Γ z))) - chartAt E2 (Γ z) (Γ z))
        at hρ2
      rwa [hli1, hli0] at hρ2
    have hbase : HasDerivAt (fun ρ => chartAt E2 (Γ z) (Γ (ρ, z.2)))
        (OMA.S_mo_419124.curveVel 2 (fun ρ => Γ (ρ, z.2)) z.1 : E2) z.1 := by
      have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun ρ => Γ (ρ, z.2)) :=
        hΓ.comp (contMDiff_id.prodMk_space contMDiff_const)
      let Lz : ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun ρ => Γ (ρ, z.2)) z.1
      have h0 : HasFDerivAt (chartAt E2 (Γ z) ∘ fun ρ => Γ (ρ, z.2)) Lz z.1 :=
        (((hc z.1).mdifferentiableAt (by simp)).hasMFDerivAt).2.hasFDerivAt (by simp)
      exact HasFDerivAt.hasDerivAt (f' := Lz) h0
    have h1 : HasDerivAt (fun ρ => G (ρ, z.2))
        (OMA.S_mo_419124.curveVel 2 (fun ρ => Γ (ρ, z.2)) z.1 : E2) z.1 :=
      (hbase.add_const _).congr_of_eventuallyEq hρ_ev
    have h2 : HasDerivAt (fun ρ => G (ρ, z.2)) (fderiv ℝ G z (1, 0)) z.1 :=
      (hGz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    exact h1.unique h2
  have hG2 : DifferentiableAt ℝ (fderiv ℝ G) (r, s) :=
    (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ G) (r, s) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ G) (r, s) (0, 1) (1, 0) :=
    ((hG.of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt
      (by simp)).eq (1, 0) (0, 1)
  have hd1 : HasDerivAt (fun ρ => fderiv ℝ G (ρ, s) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (r, s) (1, 0) (0, 1)) r := by
    have h := (hG2.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r s)))
    exact (ContinuousLinearMap.apply ℝ E2 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt r h
  have hd2 : HasDerivAt (fun τ => fderiv ℝ G (r, τ) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (r, s) (0, 1) (1, 0)) s := by
    have h := (hG2.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s r).prodMk (hasDerivAt_id s)))
    exact (ContinuousLinearMap.apply ℝ E2 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt s h
  have hev1 : (fun ρ => OMA.S_mo_419124.curveVel 2 (fun τ => Γ (ρ, τ)) s) =ᶠ[nhds r]
      fun ρ => fderiv ℝ G (ρ, s) (0, 1) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually hvel_s)
  have hev2 : (fun τ => OMA.S_mo_419124.curveVel 2 (fun ρ => Γ (ρ, τ)) r) =ᶠ[nhds s]
      fun τ => fderiv ℝ G (r, τ) (1, 0) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hvel_r)
  rw [(hd2.congr_of_eventuallyEq hev2).deriv, ← hsymm]
  exact hd1.congr_of_eventuallyEq hev1

lemma flat_isGeodesic_iff (c : ℝ → T2) :
    OMA.S_mo_419124.IsGeodesic 2 T2 flatMetric c ↔
      ∃ u₀ w : E2, ∀ s, c s = πT (u₀ + s • w) := by
  constructor
  · rintro ⟨hc, hvar⟩
    rcases lift_smooth_curve_T2 hc with ⟨u, hu, huc, hud⟩
    have hdd : ∀ s, deriv (deriv u) s = 0 := by
      intro s₀
      by_contra hne
      have hex : ∃ e : E2, 0 < inner ℝ (deriv (deriv u) s₀) e :=
        ⟨deriv (deriv u) s₀, real_inner_self_pos.2 hne⟩
      rcases hex with ⟨e, he⟩
      have hcont : Continuous (fun s => inner ℝ (deriv (deriv u) s) e) :=
        ((hu.iterate_deriv 2).continuous).inner continuous_const
      rcases Metric.continuousAt_iff.1 hcont.continuousAt
          (inner ℝ (deriv (deriv u) s₀) e / 2) (by linarith) with ⟨δ, hδ, hball⟩
      have hpos : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
          0 < inner ℝ (deriv (deriv u) s) e := fun s hs => by
        have hd : dist s s₀ < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
        have hb := hball hd
        rw [Real.dist_eq, abs_lt] at hb; linarith
      let b : ContDiffBump s₀ := ⟨δ / 2, δ, by positivity, by linarith⟩
      let φ : ℝ → ℝ := b
      have hφ : ContDiff ℝ ∞ φ := b.contDiff
      have hφ_supp : ∀ s, s ∉ Set.Ioo (s₀ - δ) (s₀ + δ) → φ s = 0 := fun s hs => by
        refine b.zero_of_le_dist ?_
        rw [Real.dist_eq]; by_contra hlt; push Not at hlt
        rw [abs_lt] at hlt; exact hs ⟨by linarith, by linarith⟩
      let Γ : ℝ × ℝ → T2 := fun z => πT (u z.2 + (z.1 * φ z.2) • e)
      have hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Γ :=
        contMDiff_πT.comp (((hu.comp contDiff_snd).add
          ((contDiff_fst.mul (hφ.comp contDiff_snd)).smul contDiff_const)).contMDiff)
      have hstat := hvar (s₀ - δ) (s₀ + δ) (by linarith) Γ hΓ
        (fun s => by simp [Γ, huc])
        (fun r s hs => by simp [Γ, hφ_supp s hs, huc])
      have hvel : ∀ r s, OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s =
          deriv u s + (r * deriv φ s) • e := fun r s => by
        have hcs : ContDiff ℝ ∞ (fun τ => u τ + (r * φ τ) • e) :=
          hu.add ((contDiff_const.mul hφ).smul contDiff_const)
        change OMA.S_mo_419124.curveVel 2 (πT ∘ fun τ => u τ + (r * φ τ) • e) s = _
        rw [curveVel_πT_comp hcs s]
        have hd : HasDerivAt (fun τ => u τ + (r * φ τ) • e)
            (deriv u s + (r * deriv φ s) • e) s :=
          (hu.differentiable (by simp) s).hasDerivAt.add
            (((hφ.differentiable (by simp) s).hasDerivAt.const_mul r).smul_const e)
        exact hd.deriv
      have henergy : ∀ r, (1 / 2 : ℝ) * ∫ s in (s₀ - δ)..(s₀ + δ),
          flatMetric.inner (Γ (r, s)) (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s)
            (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s) =
          (1 / 2 : ℝ) * (∫ s in (s₀ - δ)..(s₀ + δ), ‖deriv u s‖ ^ 2) +
          r * (∫ s in (s₀ - δ)..(s₀ + δ), deriv φ s * inner ℝ (deriv u s) e) +
          (1 / 2 : ℝ) * r ^ 2 * ‖e‖ ^ 2 * (∫ s in (s₀ - δ)..(s₀ + δ), (deriv φ s) ^ 2) := by
        intro r
        have hexp : ∀ s, flatMetric.inner (Γ (r, s))
            (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s)
            (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s) =
            ‖deriv u s‖ ^ 2 + (2 * r) * (deriv φ s * inner ℝ (deriv u s) e) +
            (r ^ 2 * ‖e‖ ^ 2) * (deriv φ s) ^ 2 := fun s => by
          rw [hvel]; change inner ℝ (deriv u s + (r * deriv φ s) • e) (deriv u s + (r * deriv φ s) • e) = _
          rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
            inner_smul_right, inner_smul_left, inner_smul_right, real_inner_comm e (deriv u s),
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          simp; ring
        simp_rw [hexp]
        have hi1 : IntervalIntegrable (fun s => ‖deriv u s‖ ^ 2) volume (s₀ - δ) (s₀ + δ) :=
          (((hu.iterate_deriv 1).continuous.norm).pow 2).intervalIntegrable _ _
        have hi2 : IntervalIntegrable
            (fun s => deriv φ s * inner ℝ (deriv u s) e) volume (s₀ - δ) (s₀ + δ) :=
          ((hφ.continuous_deriv (by simp)).mul
            (((hu.continuous_deriv (by simp))).inner continuous_const)).intervalIntegrable _ _
        have hi3 : IntervalIntegrable (fun s => (deriv φ s) ^ 2) volume (s₀ - δ) (s₀ + δ) :=
          ((hφ.continuous_deriv (by simp)).pow 2).intervalIntegrable _ _
        rw [intervalIntegral.integral_add (hi1.add (hi2.const_mul _)) (hi3.const_mul _),
          intervalIntegral.integral_add hi1 (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      have hdE : HasDerivAt (fun r => (1 / 2 : ℝ) * ∫ s in (s₀ - δ)..(s₀ + δ),
          flatMetric.inner (Γ (r, s)) (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s)
            (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s))
          (∫ s in (s₀ - δ)..(s₀ + δ), deriv φ s * inner ℝ (deriv u s) e) 0 := by
        simp_rw [henergy]
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const
          (∫ s in (s₀ - δ)..(s₀ + δ), deriv φ s * inner ℝ (deriv u s) e)).const_add
          ((1 / 2 : ℝ) * ∫ s in (s₀ - δ)..(s₀ + δ), ‖deriv u s‖ ^ 2)
        have h2 := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const (‖e‖ ^ 2)).mul_const
          (∫ s in (s₀ - δ)..(s₀ + δ), (deriv φ s) ^ 2)
        have hsum := h1.add h2; norm_num at hsum; exact hsum
      have hint0 : ∫ s in (s₀ - δ)..(s₀ + δ), deriv φ s * inner ℝ (deriv u s) e = 0 :=
        hdE.unique hstat
      have hibp : ∫ s in (s₀ - δ)..(s₀ + δ),
          (deriv φ s * inner ℝ (deriv u s) e +
            φ s * inner ℝ (deriv (deriv u) s) e) = 0 := by
        have hprod : ∀ s, HasDerivAt (fun τ => φ τ * inner ℝ (deriv u τ) e)
            (deriv φ s * inner ℝ (deriv u s) e +
              φ s * inner ℝ (deriv (deriv u) s) e) s := fun s =>
          by
            have hd2 : HasDerivAt (fun τ => inner ℝ (deriv u τ) e)
                (inner ℝ (deriv (deriv u) s) e) s := by
              simpa using (((hu.iterate_deriv 1).differentiable (by simp) s).hasDerivAt).inner ℝ
                (hasDerivAt_const s e)
            exact ((hφ.differentiable (by simp) s).hasDerivAt).mul hd2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hprod s)]
        · simp [hφ_supp (s₀ - δ) (by simp), hφ_supp (s₀ + δ) (by simp)]
        · exact (((hφ.continuous_deriv (by simp)).mul
            ((hu.continuous_deriv (by simp)).inner continuous_const)).add
            (hφ.continuous.mul hcont)).intervalIntegrable _ _
      have hiA : IntervalIntegrable
          (fun s => deriv φ s * inner ℝ (deriv u s) e) volume (s₀ - δ) (s₀ + δ) :=
        ((hφ.continuous_deriv (by simp)).mul
          ((hu.continuous_deriv (by simp)).inner continuous_const)).intervalIntegrable _ _
      have hiB : IntervalIntegrable
          (fun s => φ s * inner ℝ (deriv (deriv u) s) e) volume (s₀ - δ) (s₀ + δ) :=
        (hφ.continuous.mul hcont).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hiA hiB, hint0, zero_add] at hibp
      have hint_pos : 0 < ∫ s in (s₀ - δ)..(s₀ + δ),
          φ s * inner ℝ (deriv (deriv u) s) e := by
        refine intervalIntegral.integral_pos (by linarith) (hφ.continuous.mul hcont).continuousOn
          (fun s hs => by
            by_cases hsr : s = s₀ + δ
            · rw [hφ_supp s (by simp [hsr]), zero_mul]
            · exact mul_nonneg b.nonneg (le_of_lt (hpos s ⟨hs.1, lt_of_le_of_ne hs.2 hsr⟩))) ?_
        · have hbpos : 0 < φ s₀ := b.pos_of_mem_ball (Metric.mem_ball_self hδ)
          exact ⟨s₀, ⟨by linarith, by linarith⟩,
            mul_pos hbpos (hpos s₀ ⟨by linarith, by linarith⟩)⟩
      exact absurd hibp (ne_of_gt hint_pos)
    have hd_const : ∀ s, deriv u s = deriv u 0 := fun s =>
      is_const_of_deriv_eq_zero ((hu.iterate_deriv 1).differentiable (by simp)) hdd s 0
    refine ⟨u 0, deriv u 0, fun s => ?_⟩
    rw [← huc s]; congr 1
    have hlin : ∀ t, HasDerivAt (fun τ => u τ - (u 0 + τ • deriv u 0)) 0 t := fun t => by
      have h1 := (hu.differentiable (by simp) t).hasDerivAt
      have h2 := ((hasDerivAt_id t).smul_const (deriv u 0)).const_add (u 0)
      have h2' : HasDerivAt (fun τ => u 0 + τ • deriv u 0) (deriv u 0) t := by
        simpa using ((hasDerivAt_id t).smul_const (deriv u 0)).const_add (u 0)
      have hd := h1.sub h2'; rw [hd_const t, sub_self] at hd; exact hd
    have h0 := is_const_of_deriv_eq_zero (fun t => (hlin t).differentiableAt)
      (fun t => (hlin t).deriv) s 0
    simp at h0; exact sub_eq_zero.1 h0
  · rintro ⟨u₀, w, hceq⟩
    have hcfun : c = fun s => πT (u₀ + s • w) := funext hceq
    subst hcfun
    have hc_lin : ContDiff ℝ ∞ (fun s : ℝ => u₀ + s • w) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    refine ⟨contMDiff_πT.comp hc_lin.contMDiff, fun a b hab Γ hΓ hΓ0 hΓbd => ?_⟩
    let V : ℝ × ℝ → E2 := fun z => OMA.S_mo_419124.curveVel 2 (fun τ => Γ (z.1, τ)) z.2
    let δc : ℝ → E2 := fun s => OMA.S_mo_419124.curveVel 2 (fun ρ => Γ (ρ, s)) 0
    have hV_smooth : ContDiff ℝ ∞ V := by
      have heq : V = fun z => (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Γ z (0, 1) : E2) := funext fun z => by
        have hch := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp z.2
          ((hΓ z).mdifferentiableAt (by simp))
          ((((contMDiff_const (n := ∞)).prodMk_space contMDiff_id) z.2).mdifferentiableAt (by simp)))
        have hdf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun τ : ℝ => (z.1, τ)) z.2 1 = (0, 1) := by
          rw [mfderiv_eq_fderiv]
          exact ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)).deriv
        exact hch.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Γ z) hdf)
      rw [heq]; exact smooth_curveVel_T2 hΓ (0, 1)
    have hδc_smooth : ContDiff ℝ ∞ δc := by
      have heq : δc = (fun z => (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Γ z (1, 0) : E2)) ∘
          fun s : ℝ => ((0 : ℝ), s) := funext fun s => by
        have hch := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (0 : ℝ)
          ((hΓ (0, s)).mdifferentiableAt (by simp))
          ((((contMDiff_id (n := ∞)).prodMk_space contMDiff_const) 0).mdifferentiableAt (by simp)))
        have hdf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun ρ : ℝ => (ρ, s)) 0 1 = (1, 0) := by
          rw [mfderiv_eq_fderiv]
          exact
            ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)).deriv
        exact hch.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Γ (0, s)) hdf)
      rw [heq]; exact (smooth_curveVel_T2 hΓ (1, 0)).comp (contDiff_const.prodMk contDiff_id)
    have hV0 : ∀ s, V (0, s) = w := fun s => by
      have h0eq : (fun τ => Γ (0, τ)) = (πT ∘ fun τ : ℝ => u₀ + τ • w) := funext hΓ0
      change OMA.S_mo_419124.curveVel 2 (fun τ => Γ (0, τ)) s = w
      rw [h0eq]
      rw [curveVel_πT_comp hc_lin s]
      have hd : HasDerivAt (fun τ : ℝ => u₀ + τ • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add u₀
      exact hd.deriv

    let F : ℝ → ℝ → ℝ := fun r s => (1 / 2 : ℝ) * inner ℝ (V (r, s)) (V (r, s))
    let F' : ℝ → ℝ → ℝ := fun r s =>
      inner ℝ (V (r, s)) (deriv (fun ρ => V (ρ, s)) r)
    have hFd : ∀ r s, HasDerivAt (fun ρ => F ρ s) (F' r s) r := fun r s => by
      have hv : HasDerivAt (fun ρ => V (ρ, s)) (deriv (fun ρ => V (ρ, s)) r) r :=
        ((hV_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r).hasDerivAt
      have hi := (hv.inner ℝ hv).const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * (inner ℝ (V (r, s)) (deriv (fun ρ => V (ρ, s)) r) + inner ℝ (deriv (fun ρ => V (ρ, s)) r) (V (r, s))) = F' r s := by
        simp only [F', real_inner_comm (deriv (fun ρ => V (ρ, s)) r) (V (r, s))]; ring
      rwa [hval] at hi
    have hF'_cont : Continuous (fun z : ℝ × ℝ => F' z.1 z.2) := by
      have hd : Continuous (fun z : ℝ × ℝ => deriv (fun ρ => V (ρ, z.2)) z.1) := by
        have : (fun z : ℝ × ℝ => deriv (fun ρ => V (ρ, z.2)) z.1) =
            fun z => fderiv ℝ V z (1, 0) := by
          funext z
          have hdV : HasFDerivAt V (fderiv ℝ V z) z :=
            (hV_smooth.differentiable (by simp) z).hasFDerivAt
          exact (hdV.comp_hasDerivAt z.1
            ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
        rw [this]
        exact (ContinuousLinearMap.apply ℝ E2 (1, 0)).continuous.comp
          (hV_smooth.continuous_fderiv (by simp))
      exact hV_smooth.continuous.inner hd
    rcases (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
        hF'_cont.continuousOn with ⟨B, hB⟩
    have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := (0 : ℝ)) (a := a) (b := b) (bound := fun _ => B)
      (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun r =>
        (((continuous_const : Continuous fun _ : ℝ × ℝ => (1 / 2 : ℝ)).mul
          (hV_smooth.continuous.inner hV_smooth.continuous)).comp
            (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
      ((((continuous_const : Continuous fun _ : ℝ × ℝ => (1 / 2 : ℝ)).mul
        (hV_smooth.continuous.inner hV_smooth.continuous)).comp
          (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable a b)
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun s hs r hr => by
        have hr' : r ∈ Set.Icc (-1 : ℝ) 1 := by
          simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using hr
        exact hB (r, s) ⟨hr', Set.uIoc_subset_uIcc hs⟩)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => B) volume a b)
      (ae_of_all _ fun s _ r _ => hFd r s)
    have hF'0 : ∀ s, F' 0 s = inner ℝ w (deriv δc s) := fun s => by
      simp only [F', hV0 s]
      exact congrArg (inner ℝ w) (lift_smooth_surface_mixed_deriv hΓ 0 s).deriv
    have hint0 : ∫ s in a..b, F' 0 s = 0 := by
      simp_rw [hF'0]
      have hwd : ∀ s ∈ Set.uIcc a b,
          HasDerivAt (fun τ => inner ℝ w (δc τ)) (inner ℝ w (deriv δc s)) s := fun s _ => by
        simpa using (hasDerivAt_const s w).inner ℝ
          (hδc_smooth.differentiable (by simp) s).hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hwd
        (((continuous_const : Continuous fun _ : ℝ => w).inner
          (hδc_smooth.continuous_deriv (by simp))).intervalIntegrable a b)]
      have hδa : δc a = 0 := by
        have hconst : (fun ρ : ℝ => Γ (ρ, a)) = fun _ => πT (u₀ + a • w) :=
          funext fun ρ => hΓbd ρ a (by simp)
        change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun ρ => Γ (ρ, a)) 0 1 = 0
        rw [hconst, mfderiv_const]; rfl
      have hδb : δc b = 0 := by
        have hconst : (fun ρ : ℝ => Γ (ρ, b)) = fun _ => πT (u₀ + b • w) :=
          funext fun ρ => hΓbd ρ b (by simp)
        change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun ρ => Γ (ρ, b)) 0 1 = 0
        rw [hconst, mfderiv_const]; rfl
      simp [hδa, hδb]
    have hmain := hdiff.2
    rw [hint0] at hmain
    have hfeq : (fun r => (1 / 2 : ℝ) * ∫ s in a..b,
        flatMetric.inner (Γ (r, s)) (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s)
          (OMA.S_mo_419124.curveVel 2 (fun τ => Γ (r, τ)) s)) =
        fun x => ∫ t in a..b, F x t :=
      funext fun r => (intervalIntegral.integral_const_mul (1 / 2 : ℝ) _).symm
    exact hfeq ▸ hmain

noncomputable def gM2 : OMA.S_mo_419124.CompleteRiemannianMetric 2 T2 where
  toRiemannianMetric := flatMetric
  exp z := z.proj + πT z.2
  exp_smooth := by
    intro z
    have h1 : ContMDiffAt (𝓡 2).tangent (𝓡 2) ∞ (fun q : TangentBundle (𝓡 2) T2 => q.proj) z :=
      (Bundle.contMDiffAt_totalSpace.1
        (contMDiffAt_id : ContMDiffAt (𝓡 2).tangent (𝓡 2).tangent ∞ id z)).1
    have h2 : ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, E2) ∞ (fun q : TangentBundle (𝓡 2) T2 => q.2) z := by
      have ha := (Bundle.contMDiffAt_totalSpace.1
        (contMDiffAt_id : ContMDiffAt (𝓡 2).tangent (𝓡 2).tangent ∞ id z)).2
      have hev : (fun q : TangentBundle (𝓡 2) T2 =>
          (trivializationAt E2 (TangentSpace (𝓡 2)) z.proj q).2) =ᶠ[nhds z] fun q => q.2 := by
        filter_upwards [h1.continuousAt.preimage_mem_nhds
          ((chartAt E2 z.proj).open_source.mem_nhds (mem_chart_source E2 z.proj))] with q hq
        exact tangentTriv_T2_snd z.proj hq
      exact ha.congr_of_eventuallyEq hev.symm
    have hadd : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ (fun p : T2 × T2 => p.1 + p.2) := by
      intro p
      rw [contMDiffAt_iff]
      refine ⟨continuous_add.continuousAt, ?_⟩
      let p0 : E2 × E2 := (chartAt E2 p.1 p.1, chartAt E2 p.2 p.2)
      have hli1 : πT p0.1 = p.1 := (chartAt E2 p.1).left_inv (mem_chart_source E2 p.1)
      have hli2 : πT p0.2 = p.2 := (chartAt E2 p.2).left_inv (mem_chart_source E2 p.2)
      have hp0_eq : πT (p0.1 + p0.2) = p.1 + p.2 := by rw [map_add, hli1, hli2]
      have htr := chartT2_trans_eventuallyEq (p0.1 + p0.2) (repT2 (p.1 + p.2))
        (self_mem_cube2 _) (by rw [hp0_eq]; exact mem_chart_source E2 (p.1 + p.2))
      have hev : (fun q : E2 × E2 => chartAt E2 (p.1 + p.2) (πT q.1 + πT q.2)) =ᶠ[nhds p0]
          fun q => (q.1 + q.2) + (chartAt E2 (p.1 + p.2) (πT (p0.1 + p0.2)) - (p0.1 + p0.2)) := by
        filter_upwards [continuous_add.continuousAt.eventually htr] with q hq
        change chartAt E2 (p.1 + p.2) (πT (q.1 + q.2)) = _ at hq
        rwa [map_add] at hq
      exact (((contDiffAt_fst.add contDiffAt_snd).add contDiffAt_const).congr_of_eventuallyEq
        hev).contDiffWithinAt
    exact (hadd (z.proj, πT z.2)).comp z (h1.prodMk ((contMDiff_πT z.2).comp z h2))
  geodesic_unique p w := by
    let we : E2 := w
    let c : ℝ → T2 := fun s => πT (repT2 p + s • we)
    have hc_lin : ContDiff ℝ ∞ (fun s : ℝ => repT2 p + s • we) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hc_vel : OMA.S_mo_419124.curveVel 2 c 0 = w := by
      change OMA.S_mo_419124.curveVel 2 (πT ∘ fun s : ℝ => repT2 p + s • we) 0 = we
      rw [curveVel_πT_comp hc_lin 0]
      have hd : HasDerivAt (fun s : ℝ => repT2 p + s • we) we 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const we).const_add (repT2 p)
      exact hd.deriv
    refine ⟨c, ⟨(flat_isGeodesic_iff c).2 ⟨repT2 p, we, fun _ => rfl⟩, by simp [c], hc_vel⟩, ?_⟩
    rintro c' ⟨hc'g, hc'0, hc'v⟩
    rcases (flat_isGeodesic_iff c').1 hc'g with ⟨u₀, w', hc'eq⟩
    have hc'fun : c' = fun s => πT (u₀ + s • w') := funext hc'eq
    subst hc'fun
    have hlin' : ContDiff ℝ ∞ (fun s : ℝ => u₀ + s • w') :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hw' : w' = w := by
      rw [← hc'v]
      change w' = OMA.S_mo_419124.curveVel 2 (πT ∘ fun s : ℝ => u₀ + s • w') 0
      rw [curveVel_πT_comp hlin' 0]
      symm; simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w').const_add u₀).deriv
    have hwe : w' = we := hw'
    rw [hwe]
    ext s; simp only [c, map_add]
    have hp : πT u₀ = p := by simpa using hc'0
    simp [hp]
  exp_spec p w c hcg hc0 hcv := by
    rcases (flat_isGeodesic_iff c).1 hcg with ⟨u₀, w', hceq⟩
    have hcfun : c = fun s => πT (u₀ + s • w') := funext hceq
    subst hcfun
    have hlin' : ContDiff ℝ ∞ (fun s : ℝ => u₀ + s • w') :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hw' : w' = w := by
      rw [← hcv]
      change w' = OMA.S_mo_419124.curveVel 2 (πT ∘ fun s : ℝ => u₀ + s • w') 0
      rw [curveVel_πT_comp hlin' 0]
      symm; simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w').const_add u₀).deriv
    subst hw'
    have hp : πT u₀ = p := by simpa using hc0
    simp [OMA.S_mo_419124.mkTangent, map_add, hp]

@[simp] lemma gM2_exp (x : T2) (v : E2) :
    gM2.exp (OMA.S_mo_419124.mkTangent 2 x v) = x + πT v := rfl

noncomputable def conn2 : OMA.S_mo_419124.LeviCivitaAlong 2 T2 flatMetric where
  covDeriv _ ξ t := deriv ξ t
  covDeriv_smooth γ ξ hγ hξ := by
    have hξc : ContDiff ℝ ∞ ξ := contMDiff_iff_contDiff.1 (contMDiff_mkTangent_T2.1 hξ).2
    exact contMDiff_mkTangent_T2.2 ⟨hγ, (hξc.iterate_deriv 1).contMDiff⟩
  covDeriv_add _ ξ ζ _ hξ hζ t := by
    let ξe : ℝ → E2 := ξ; let ζe : ℝ → E2 := ζ
    have h1 : ContDiff ℝ ∞ ξe := contMDiff_iff_contDiff.1 (contMDiff_mkTangent_T2.1 hξ).2
    have h2 : ContDiff ℝ ∞ ζe := contMDiff_iff_contDiff.1 (contMDiff_mkTangent_T2.1 hζ).2
    change deriv (fun τ => ξe τ + ζe τ) t = deriv ξe t + deriv ζe t
    exact ((h1.differentiable (by simp) t).hasDerivAt.add
      (h2.differentiable (by simp) t).hasDerivAt).deriv
  covDeriv_smul _ f ξ _ hf hξ t := by
    let ξe : ℝ → E2 := ξ
    have h1 : ContDiff ℝ ∞ ξe := contMDiff_iff_contDiff.1 (contMDiff_mkTangent_T2.1 hξ).2
    have hd : HasDerivAt (fun τ => f τ • ξe τ)
        (f t • deriv ξe t + deriv f t • ξe t) t :=
      (hf.differentiable (by simp) t).hasDerivAt.smul (h1.differentiable (by simp) t).hasDerivAt
    rw [add_comm] at hd; exact hd.deriv
  metric_compat _ ξ ζ _ hξ hζ t := by
    let ξe : ℝ → E2 := ξ; let ζe : ℝ → E2 := ζ
    have h1 : ContDiff ℝ ∞ ξe := contMDiff_iff_contDiff.1 (contMDiff_mkTangent_T2.1 hξ).2
    have h2 : ContDiff ℝ ∞ ζe := contMDiff_iff_contDiff.1 (contMDiff_mkTangent_T2.1 hζ).2
    have hd : HasDerivAt (fun τ => inner ℝ (ξe τ) (ζe τ))
        (inner ℝ (ξe t) (deriv ζe t) + inner ℝ (deriv ξe t) (ζe t)) t :=
      (h1.differentiable (by simp) t).hasDerivAt.inner ℝ (h2.differentiable (by simp) t).hasDerivAt
    rw [add_comm] at hd; exact hd
  torsion_free Γ hΓ r t := (lift_smooth_surface_mixed_deriv hΓ r t).deriv
  dirDeriv x v V := mfderiv (𝓡 2) 𝓘(ℝ, E2) V x v
  covDeriv_comp γ V hγ hV t := by
    have hVm : ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ (fun y => (V y : E2)) := (contMDiff_mkTangent_T2.1 hV).2
    have hcomp := mfderiv_comp t ((hVm (γ t)).mdifferentiableAt (by simp))
      ((hγ t).mdifferentiableAt (by simp))
    have happ := congrArg (fun L => L (1 : ℝ)) hcomp
    simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at happ
    exact happ

noncomputable def cb2 : OMA.S_mo_419124.IsCotangentBundle 2 T2 Tstar2 where
  proj := Prod.fst
  proj_smooth := contMDiff_proj_Tstar
  proj_submersion p v := ⟨equiv4 (v, 0), (mfderiv_proj_Tstar p (equiv4 (v, 0))).trans (by simp)⟩
  pair p := flatInnerCLM p.2
  zeroSection x := (x, 0)
  proj_zeroSection _ := rfl
  pair_zeroSection _ v := let ve : E2 := v; inner_zero_left ve
  zeroSection_smooth := contMDiff_mk_Tstar contMDiff_const
  pair_smooth V hV := by
    have hVm : ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ V := (contMDiff_mkTangent_T2.1 hV).2
    have h1 : ContMDiff (𝓡 (2 * 2)) 𝓘(ℝ, E2) ∞ (fun p : Tstar2 => p.2) := contMDiff_snd_Tstar
    have h2 : ContMDiff (𝓡 (2 * 2)) 𝓘(ℝ, E2) ∞ (fun p : Tstar2 => V p.1) :=
      hVm.comp contMDiff_proj_Tstar
    exact isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E2) |>.contDiff.contMDiff.comp (h1.prodMk_space h2)
  diffSection f x := (x, (InnerProductSpace.toDual ℝ E2).symm (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x))
  proj_diffSection _ _ := rfl
  diffSection_smooth f hf := by
    refine contMDiff_mk_Tstar (contMDiff_T2_iff.2 ?_)
    have hfc : ContDiff ℝ ∞ (f ∘ πT) := contMDiff_T2_iff.1 hf
    have heq : (fun u : E2 =>
        (InnerProductSpace.toDual ℝ E2).symm (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f (πT u))) =
        (InnerProductSpace.toDual ℝ E2).symm ∘ fderiv ℝ (f ∘ πT) := funext fun u => by
      change (InnerProductSpace.toDual ℝ E2).symm (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f (πT u)) =
        (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (f ∘ πT) u)
      rw [mfderiv_T2_comp_πT hf u]
    change ContDiff ℝ ∞ (fun u : E2 =>
      (InnerProductSpace.toDual ℝ E2).symm (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f (πT u)))
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearEquiv.contDiff.comp
      (hfc.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  pair_diffSection f V _ x := by
    change inner ℝ ((InnerProductSpace.toDual ℝ E2).symm (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x)) (V x) =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x (V x)
    exact InnerProductSpace.toDual_symm_apply
  fiber_surj x α := ⟨(x, (InnerProductSpace.toDual ℝ E2).symm α), rfl,
    fun V => by
      change inner ℝ ((InnerProductSpace.toDual ℝ E2).symm α) (V x : E2) = α (V x)
      exact InnerProductSpace.toDual_symm_apply⟩
  fiber_inj p₁ p₂ hp hpair := by
    refine Prod.ext hp (ext_inner_right ℝ fun v => ?_)
    exact hpair (fun _ => v)

/-! ### Section 3. Sobolev path and tangent path lifting on `T²` -/

noncomputable def liftPeriodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E2 → F) (hg : ∀ u w, u - w ∈ lat2 → g u = g w) : T2 → F :=
  Quotient.lift g fun u w h => hg u w (πT_eq_iff.1 (Quotient.sound h))

@[simp] lemma liftPeriodic_πT {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E2 → F) (hg : ∀ u w, u - w ∈ lat2 → g u = g w) (u : E2) :
    liftPeriodic g hg (πT u) = g u := rfl

noncomputable def cosCoord (i : Fin 2) : T2 → ℝ :=
  liftPeriodic (fun u => Real.cos (u i)) fun u w h => by
    rcases h i with ⟨k, hk⟩
    have : u i = w i + k * (2 * Real.pi) := by change u i - w i = _ at hk; linarith
    rw [this]; exact Real.cos_add_int_mul_two_pi (w i) k

noncomputable def sinCoord (i : Fin 2) : T2 → ℝ :=
  liftPeriodic (fun u => Real.sin (u i)) fun u w h => by
    rcases h i with ⟨k, hk⟩
    have : u i = w i + k * (2 * Real.pi) := by change u i - w i = _ at hk; linarith
    rw [this]; exact Real.sin_add_int_mul_two_pi (w i) k

lemma contMDiff_cosCoord (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (cosCoord i) :=
  contMDiff_T2_iff.2 (Real.contDiff_cos.comp (coordCLM i).contDiff)

lemma contMDiff_sinCoord (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (sinCoord i) :=
  contMDiff_T2_iff.2 (Real.contDiff_sin.comp (coordCLM i).contDiff)

lemma dirDiff_cosCoord (i : Fin 2) (x : T2) (v : TangentSpace (𝓡 2) x) :
    OMA.S_mo_419124.dirDiff 2 (cosCoord i) x v = -sinCoord i x * (show E2 from v) i := by
  let ve : E2 := v
  rcases πT_surjective x with ⟨u, rfl⟩
  exact (dirDiff_T2 (cosCoord i) (contMDiff_cosCoord i) u ve).trans (by
    have hd := HasFDerivAt.cos ((coordCLM i).hasFDerivAt (x := u))
    change fderiv ℝ (fun y : E2 => Real.cos (coordCLM i y)) u ve = -Real.sin (u i) * ve i
    rw [hd.fderiv]; simp [coordCLM])

lemma dirDiff_sinCoord (i : Fin 2) (x : T2) (v : TangentSpace (𝓡 2) x) :
    OMA.S_mo_419124.dirDiff 2 (sinCoord i) x v = cosCoord i x * (show E2 from v) i := by
  let ve : E2 := v
  rcases πT_surjective x with ⟨u, rfl⟩
  exact (dirDiff_T2 (sinCoord i) (contMDiff_sinCoord i) u ve).trans (by
    have hd := HasFDerivAt.sin ((coordCLM i).hasFDerivAt (x := u))
    change fderiv ℝ (fun y : E2 => Real.sin (coordCLM i y)) u ve = Real.cos (u i) * ve i
    rw [hd.fderiv]; simp [coordCLM])

abbrev Path2 : Type := OMA.S_mo_419124.BasedPath 2 T2 flatMetric 0 0
abbrev TPath2 (γ : Path2) : Type := OMA.S_mo_419124.TangentPath 2 T2 flatMetric conn2 γ
noncomputable abbrev μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsFiniteMeasure μI := ⟨by simp [μI]⟩

lemma contOn_memLp {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) : MemLp f 2 μI := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hf with ⟨M, hM⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)

lemma memLp_mono {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {s : Set ℝ}
    (hf : MemLp f 2 μI) (hs : s ⊆ Set.Icc (0 : ℝ) 1) : MemLp f 2 (volume.restrict s) := by
  have h := hf.restrict s
  rwa [Measure.restrict_restrict_of_subset hs] at h

lemma memLp_inner {f g : ℝ → E2} (hf : MemLp f 2 μI) (hg : MemLp g 2 μI) :
    Integrable (fun t => inner ℝ (f t) (g t)) μI := by
  have hf2 : Integrable (fun t => ‖f t‖ ^ 2) μI := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  have hg2 : Integrable (fun t => ‖g t‖ ^ 2) μI := (memLp_two_iff_integrable_sq_norm hg.1).1 hg
  refine (hf2.add hg2).mono' (hf.1.inner hg.1) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm (f t) (g t)
  have h2 : ‖f t‖ * ‖g t‖ ≤ ‖f t‖ ^ 2 + ‖g t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖f t‖ - ‖g t‖), mul_nonneg (norm_nonneg (f t)) (norm_nonneg (g t))]
  exact h1.trans h2

lemma int_Ioc_eq_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) : ∫ t in Set.Ioc a b, f t = ∫ t in Set.Icc a b, f t :=
  setIntegral_congr_set Ioc_ae_eq_Icc

lemma int_Ioo_eq_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) : ∫ t in Set.Ioo a b, f t = ∫ t in Set.Ioc a b, f t :=
  setIntegral_congr_set Ioo_ae_eq_Ioc

lemma prim_contOn_Icc {f : ℝ → E2} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, f u) (Set.Icc 0 1) := by
  have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) f) :=
    (integrable_indicator_iff measurableSet_Icc).2 hf
  refine (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).continuousOn.congr
    fun t ht => ?_
  change (∫ u in (0 : ℝ)..t, f u) = ∫ u in (0 : ℝ)..t, Set.indicator (Set.Icc (0 : ℝ) 1) f u
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
    (Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hs.1.le, hs.2.trans ht.2⟩ f).symm

lemma sq_le_one_of_abs {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]

abbrev pvel (γ : Path2) (t : ℝ) : E2 := γ.vel t
abbrev tvec {γ : Path2} (ξ : TPath2 γ) (t : ℝ) : E2 := ξ.vec t
abbrev tcvel {γ : Path2} (ξ : TPath2 γ) (t : ℝ) : E2 := ξ.covVel t

lemma path_vel_memLp (γ : Path2) : MemLp (pvel γ) 2 μI := by
  have hcoord : ∀ i : Fin 2, AEStronglyMeasurable (fun t => pvel γ t i) μI := fun i => by
    have hc := γ.vel_measurable (cosCoord i) (contMDiff_cosCoord i)
    have hs := γ.vel_measurable (sinCoord i) (contMDiff_sinCoord i)
    have hcc : ContinuousOn (fun t => cosCoord i (γ.toFun t)) (Set.Icc 0 1) :=
      (contMDiff_cosCoord i).continuous.comp_continuousOn γ.continuousOn
    have hsc : ContinuousOn (fun t => sinCoord i (γ.toFun t)) (Set.Icc 0 1) :=
      (contMDiff_sinCoord i).continuous.comp_continuousOn γ.continuousOn
    have hcomb := (hcc.aestronglyMeasurable measurableSet_Icc).mul hs |>.sub
      ((hsc.aestronglyMeasurable measurableSet_Icc).mul hc)
    refine hcomb.congr (ae_of_all _ fun t => ?_)
    change cosCoord i (γ.toFun t) * OMA.S_mo_419124.dirDiff 2 (sinCoord i) (γ.toFun t) (γ.vel t) -
      sinCoord i (γ.toFun t) * OMA.S_mo_419124.dirDiff 2 (cosCoord i) (γ.toFun t) (γ.vel t) =
      pvel γ t i
    rcases πT_surjective (γ.toFun t) with ⟨u, hu⟩
    have hc_eq : cosCoord i (γ.toFun t) = Real.cos (u i) := by rw [← hu]; rfl
    have hs_eq : sinCoord i (γ.toFun t) = Real.sin (u i) := by rw [← hu]; rfl
    rw [dirDiff_cosCoord, dirDiff_sinCoord, hc_eq, hs_eq]
    have hcs := Real.cos_sq_add_sin_sq (u i)
    change Real.cos (u i) * (Real.cos (u i) * pvel γ t i) -
      Real.sin (u i) * (-Real.sin (u i) * pvel γ t i) = pvel γ t i
    linear_combination pvel γ t i * hcs
  have hmeas : AEStronglyMeasurable (pvel γ) μI :=
    (((hcoord 0).smul_const (mkE2 1 0)).add ((hcoord 1).smul_const (mkE2 0 1))).congr
      (ae_of_all _ fun t => ext_E2 (by change pvel γ t 0 * 1 + pvel γ t 1 * 0 = pvel γ t 0; ring)
        (by change pvel γ t 0 * 0 + pvel γ t 1 * 1 = pvel γ t 1; ring))
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  exact γ.vel_sq_integrable.congr_fun (fun t _ => real_inner_self_eq_norm_sq (pvel γ t))
    measurableSet_Icc

lemma path_vel_integrable (γ : Path2) : IntegrableOn (pvel γ) (Set.Icc 0 1) :=
  (path_vel_memLp γ).integrable one_le_two

lemma ftc_comp_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E2 → F} (hg : ContDiff ℝ 1 g) {z v : ℝ → E2} (hv : IntegrableOn v (Set.Icc 0 1))
    (hz : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      z b - z a = ∫ t in a..b, v t)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    g (z b) - g (z a) = ∫ t in a..b, fderiv ℝ g (z t) (v t) := by
  have hz_cont : ContinuousOn z (Set.Icc 0 1) := by
    have heq : Set.EqOn z (fun t => z 0 + ∫ τ in (0 : ℝ)..t, v τ) (Set.Icc 0 1) := fun t ht => by
      have h := hz 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
      simp [← h]
    exact (continuousOn_const.add
      (by
        have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) v) :=
          (integrable_indicator_iff measurableSet_Icc).2 hv
        exact (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).continuousOn.congr
          fun t ht => by
            dsimp only; rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
            exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
              (Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hs.1.le, hs.2.trans ht.2⟩ _).symm)).congr heq
  have hgv_int : IntervalIntegrable (fun t => fderiv ℝ g (z t) (v t)) volume a b := by
    have hdg_cont : ContinuousOn (fun t => fderiv ℝ g (z t)) (Set.Icc 0 1) :=
      (hg.continuous_fderiv (by simp)).comp_continuousOn hz_cont
    rcases isCompact_Icc.exists_bound_of_continuousOn hdg_cont with ⟨M, hM⟩
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_
    have hv_ioc : IntegrableOn v (Set.Ioc a b) :=
      hv.mono_set fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
    have hsub_ab : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 :=
      fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
    have hm : AEStronglyMeasurable (fun t => fderiv ℝ g (z t) (v t))
        (volume.restrict (Set.Ioc a b)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (((hdg_cont.mono hsub_ab).aestronglyMeasurable
          measurableSet_Ioc).prodMk hv_ioc.aestronglyMeasurable)
    refine (hv_ioc.norm.const_mul M).mono' hm
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    calc ‖fderiv ℝ g (z t) (v t)‖ ≤ ‖fderiv ℝ g (z t)‖ * ‖v t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖v t‖ := mul_le_mul_of_nonneg_right
          (hM t ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩) (norm_nonneg _)
  by_contra hne
  let err : ℝ := ‖(g (z b) - g (z a)) - ∫ t in a..b, fderiv ℝ g (z t) (v t)‖
  have herr : 0 < err := norm_pos_iff.2 (sub_ne_zero.2 hne)
  let I1 : ℝ := (∫ t in a..b, ‖v t‖) + 1
  have hI1 : 0 < I1 := by
    have : 0 ≤ ∫ t in a..b, ‖v t‖ :=
      intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
    linarith
  rcases isCompact_Icc.exists_bound_of_continuousOn hz_cont with ⟨R, hR⟩
  have hK : IsCompact (Metric.closedBall (0 : E2) (|R| + 1)) := isCompact_closedBall _ _
  have huc_dg := hK.uniformContinuousOn_of_continuous (hg.continuous_fderiv (by simp)).continuousOn
  rcases Metric.uniformContinuousOn_iff.1 huc_dg (err / (3 * I1)) (by positivity) with
    ⟨η, hη, hdg_close⟩
  have huc_z := isCompact_Icc.uniformContinuousOn_of_continuous hz_cont
  rcases Metric.uniformContinuousOn_iff.1 huc_z (min (η / 2) 1)
      (lt_min (half_pos hη) zero_lt_one) with ⟨δ, hδ, hz_close⟩
  rcases exists_nat_gt ((b - a) / δ) with ⟨N, hN⟩
  have hNpos : 0 < N := by
    by_contra h0; push Not at h0
    have : N = 0 := Nat.le_zero.1 h0
    subst this; simp at hN; linarith [div_nonneg (sub_nonneg.2 hab) hδ.le]
  let pts : ℕ → ℝ := fun k => a + (k : ℝ) / (N : ℝ) * (b - a)
  have hpts_mem : ∀ k ≤ N, pts k ∈ Set.Icc (0 : ℝ) 1 := fun k hk => by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one (by exact_mod_cast hNpos)).2 (by exact_mod_cast hk)
    refine ⟨?_, ?_⟩
    · linarith [ha.1, mul_nonneg hk0 (sub_nonneg.2 hab)]
    · have : (k : ℝ) / N * (b - a) ≤ b - a := mul_le_of_le_one_left (sub_nonneg.2 hab) hk1
      linarith [hb.2]
  have hpts_mono : ∀ k, pts k ≤ pts (k + 1) := fun k => by
    simp only [pts]; push_cast
    have : (k : ℝ) / N ≤ (k + 1 : ℝ) / N := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_right this (sub_nonneg.2 hab)]
  have htele_g : g (z b) - g (z a) = ∑ k ∈ Finset.range N, (g (z (pts (k + 1))) - g (z (pts k))) := by
    rw [Finset.sum_range_sub (fun k => g (z (pts k)))]
    have h0 : pts 0 = a := by simp [pts]
    have h1 : pts N = b := by
      simp [pts, div_self (by exact_mod_cast hNpos.ne' : (N : ℝ) ≠ 0)]
    rw [h0, h1]
  have htele_i : (∫ t in a..b, fderiv ℝ g (z t) (v t)) =
      ∑ k ∈ Finset.range N, ∫ t in pts k..pts (k + 1), fderiv ℝ g (z t) (v t) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N) fun k hk => by
      have hkN : k + 1 ≤ N := hk
      refine hgv_int.mono_set ?_
      rw [Set.uIcc_of_le (hpts_mono k), Set.uIcc_of_le hab]
      intro t ht
      have hlo : a ≤ pts k := by
        simp only [pts]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / N) (sub_nonneg.2 hab)]
      have hhi : pts (k + 1) ≤ b := by
        have h1 : ((k : ℝ) + 1) / N ≤ 1 :=
          (div_le_one (by exact_mod_cast hNpos)).2 (by exact_mod_cast hkN)
        have hm := mul_le_of_le_one_left (sub_nonneg.2 hab) h1
        simp only [pts]; push_cast; linarith
      exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩
    have h0 : pts 0 = a := by simp [pts]
    have h1 : pts N = b := by
      simp [pts, div_self (by exact_mod_cast hNpos.ne' : (N : ℝ) ≠ 0)]
    rw [h0, h1] at hsum; exact hsum.symm
  have hstep : ∀ k ∈ Finset.range N,
      ‖(g (z (pts (k + 1))) - g (z (pts k))) -
        ∫ t in pts k..pts (k + 1), fderiv ℝ g (z t) (v t)‖ ≤
      (2 * (err / (3 * I1))) * ∫ t in pts k..pts (k + 1), ‖v t‖ := by
    intro k hk
    have hkN : k + 1 ≤ N := Finset.mem_range.1 hk
    have hmk := hpts_mem k (by omega)
    have hmk1 := hpts_mem (k + 1) hkN
    have hlen : pts (k + 1) - pts k < δ := by
      have hlen_eq : pts (k + 1) - pts k = (b - a) / N := by
        simp only [pts]; push_cast; field_simp; ring
      rw [hlen_eq]
      exact (div_lt_iff₀ (by exact_mod_cast hNpos)).2
        (by rw [mul_comm]; exact (div_lt_iff₀ hδ).1 hN)
    have hzk_ball : z (pts k) ∈ Metric.closedBall (0 : E2) (|R| + 1) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith [hR _ hmk, le_abs_self R]
    have hclose_t : ∀ t ∈ Set.Icc (pts k) (pts (k + 1)),
        ‖fderiv ℝ g (z t) - fderiv ℝ g (z (pts k))‖ ≤ err / (3 * I1) := fun t ht => by
      have hmt : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hmk.1.trans ht.1, ht.2.trans hmk1.2⟩
      have hdt : dist t (pts k) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2]
      have hdz := hz_close t hmt (pts k) hmk hdt
      have hzt_ball : z t ∈ Metric.closedBall (0 : E2) (|R| + 1) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        linarith [hR _ hmt, le_abs_self R]
      rw [← dist_eq_norm]
      exact (hdg_close _ hzt_ball _ hzk_ball
        ((hdz.trans_le (min_le_left _ _)).trans (half_lt_self hη))).le
    let L0 := fderiv ℝ g (z (pts k))
    have hmvt : ‖g (z (pts (k + 1))) - g (z (pts k)) - L0 (z (pts (k + 1)) - z (pts k))‖ ≤
        (err / (3 * I1)) * ‖z (pts (k + 1)) - z (pts k)‖ := by
      have hsub_eq : (g (z (pts (k + 1))) - L0 (z (pts (k + 1)))) -
          (g (z (pts k)) - L0 (z (pts k))) =
          g (z (pts (k + 1))) - g (z (pts k)) - L0 (z (pts (k + 1)) - z (pts k)) := by
        rw [map_sub]; abel
      rw [← hsub_eq]
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun u => g u - L0 u)
        (s := Metric.closedBall (z (pts k)) (min (η / 2) 1))
        (fun u _ => (hg.differentiable (by simp) u).sub L0.differentiableAt)
        (fun u hu => ?_) (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity)) ?_
      · have hu_ball : u ∈ Metric.closedBall (0 : E2) (|R| + 1) := by
          simp only [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖u - z (pts k)‖ ≤ 1 := by
            rw [← dist_eq_norm]; exact hu.trans (min_le_right _ _)
          have h2 := norm_add_le (u - z (pts k)) (z (pts k))
          simp only [sub_add_cancel] at h2
          linarith [hR _ hmk, le_abs_self R]
        have hfdu : fderiv ℝ (fun w => g w - L0 w) u = fderiv ℝ g u - L0 :=
          ((hg.differentiable (by simp) u).hasFDerivAt.sub L0.hasFDerivAt).fderiv
        rw [hfdu, ← dist_eq_norm]
        have hlt : dist u (z (pts k)) < η :=
          (hu.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
        exact (hdg_close u hu_ball _ hzk_ball hlt).le
      · exact (hz_close _ hmk1 _ hmk
          (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hpts_mono k))]; exact hlen)).le
    have hL0_int : L0 (z (pts (k + 1)) - z (pts k)) =
        ∫ t in pts k..pts (k + 1), L0 (v t) := by
      rw [hz _ hmk _ hmk1 (hpts_mono k)]
      exact (L0.intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hpts_mono k)).2
          (hv.mono_set fun t ht => ⟨hmk.1.trans ht.1.le, ht.2.trans hmk1.2⟩))).symm
    have hv_step : IntervalIntegrable v volume (pts k) (pts (k + 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hpts_mono k)).2
        (hv.mono_set fun t ht => ⟨hmk.1.trans ht.1.le, ht.2.trans hmk1.2⟩)
    have hgv_step : IntervalIntegrable (fun t => fderiv ℝ g (z t) (v t)) volume
        (pts k) (pts (k + 1)) :=
      hgv_int.mono_set (by
        rw [Set.uIcc_of_le (hpts_mono k), Set.uIcc_of_le hab]
        have hlo : a ≤ pts k := by
          simp only [pts]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / N) (sub_nonneg.2 hab)]
        have hhi : pts (k + 1) ≤ b := by
          have h1 : ((k : ℝ) + 1) / N ≤ 1 :=
            (div_le_one (by exact_mod_cast hNpos)).2 (by exact_mod_cast hkN)
          have hm := mul_le_of_le_one_left (sub_nonneg.2 hab) h1
          simp only [pts]; push_cast; linarith
        exact fun t ht => ⟨hlo.trans ht.1, ht.2.trans hhi⟩)
    have hint_diff : ‖(∫ t in pts k..pts (k + 1), L0 (v t)) -
        ∫ t in pts k..pts (k + 1), fderiv ℝ g (z t) (v t)‖ ≤
        (err / (3 * I1)) * ∫ t in pts k..pts (k + 1), ‖v t‖ := by
      have hL0_step : IntervalIntegrable (fun t => L0 (v t)) volume (pts k) (pts (k + 1)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hpts_mono k)).2
          (L0.integrable_comp (hv.mono_set fun t ht => ⟨hmk.1.trans ht.1.le, ht.2.trans hmk1.2⟩))
      rw [← intervalIntegral.integral_sub hL0_step hgv_step]
      have hb1 := intervalIntegral.norm_integral_le_of_norm_le (hab := hpts_mono k)
        (g := fun t => (err / (3 * I1)) * ‖v t‖)
        (ae_of_all _ fun t ht => by
          calc ‖L0 (v t) - fderiv ℝ g (z t) (v t)‖
              = ‖(fderiv ℝ g (z t) - L0) (v t)‖ := by rw [← norm_neg]; congr 1; simp
            _ ≤ ‖fderiv ℝ g (z t) - L0‖ * ‖v t‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (err / (3 * I1)) * ‖v t‖ :=
              mul_le_mul_of_nonneg_right (hclose_t t ⟨ht.1.le, ht.2⟩) (norm_nonneg _))
        (hv_step.norm.const_mul _)
      rwa [intervalIntegral.integral_const_mul] at hb1
    have hnorm_dz : ‖z (pts (k + 1)) - z (pts k)‖ ≤ ∫ t in pts k..pts (k + 1), ‖v t‖ := by
      rw [hz _ hmk _ hmk1 (hpts_mono k)]
      exact intervalIntegral.norm_integral_le_integral_norm (hpts_mono k)
    calc ‖(g (z (pts (k + 1))) - g (z (pts k))) -
          ∫ t in pts k..pts (k + 1), fderiv ℝ g (z t) (v t)‖
        ≤ ‖g (z (pts (k + 1))) - g (z (pts k)) - L0 (z (pts (k + 1)) - z (pts k))‖ +
          ‖(∫ t in pts k..pts (k + 1), L0 (v t)) -
            ∫ t in pts k..pts (k + 1), fderiv ℝ g (z t) (v t)‖ := by
          rw [← hL0_int]
          simpa using norm_add_le
            (g (z (pts (k + 1))) - g (z (pts k)) - L0 (z (pts (k + 1)) - z (pts k)))
            (L0 (z (pts (k + 1)) - z (pts k)) - ∫ t in pts k..pts (k + 1), fderiv ℝ g (z t) (v t))
      _ ≤ ((err / (3 * I1)) * ∫ t in pts k..pts (k + 1), ‖v t‖) +
          ((err / (3 * I1)) * ∫ t in pts k..pts (k + 1), ‖v t‖) :=
          add_le_add (hmvt.trans (mul_le_mul_of_nonneg_left hnorm_dz (by positivity))) hint_diff
      _ = (2 * (err / (3 * I1))) * ∫ t in pts k..pts (k + 1), ‖v t‖ := by ring
  have htot : err ≤ (2 * (err / (3 * I1))) * ∫ t in a..b, ‖v t‖ := by
    have h1 : err ≤ ∑ k ∈ Finset.range N,
        ‖(g (z (pts (k + 1))) - g (z (pts k))) -
          ∫ t in pts k..pts (k + 1), fderiv ℝ g (z t) (v t)‖ := by
      change ‖(g (z b) - g (z a)) - ∫ t in a..b, fderiv ℝ g (z t) (v t)‖ ≤ _
      rw [htele_g, htele_i, ← Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    have h2 := h1.trans (Finset.sum_le_sum hstep)
    rw [← Finset.mul_sum] at h2
    have hsum_v : (∑ k ∈ Finset.range N, ∫ t in pts k..pts (k + 1), ‖v t‖) =
        ∫ t in a..b, ‖v t‖ := by
      have hs := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N) fun k hk => by
        have hkN : k + 1 ≤ N := hk
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hpts_mono k)).2
          ((hv.mono_set fun t ht =>
            ⟨(hpts_mem k (by omega)).1.trans ht.1.le, ht.2.trans (hpts_mem (k + 1) hkN).2⟩).norm)
      have h0 : pts 0 = a := by simp [pts]
      have h1' : pts N = b := by
        simp [pts, div_self (by exact_mod_cast hNpos.ne' : (N : ℝ) ≠ 0)]
      rwa [h0, h1'] at hs
    rwa [hsum_v] at h2
  have hlt_I1 : ∫ t in a..b, ‖v t‖ ≤ I1 := by simp [I1]
  have : err ≤ 2 * (err / (3 * I1)) * I1 :=
    htot.trans (mul_le_mul_of_nonneg_left hlt_I1 (by positivity))
  have hsimp : 2 * (err / (3 * I1)) * I1 = 2 / 3 * err := by field_simp
  linarith

noncomputable def liftPath (γ : Path2) (t : ℝ) : E2 :=
  ∫ τ in (0 : ℝ)..t, pvel γ τ

lemma liftPath_sub (γ : Path2) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    liftPath γ b - liftPath γ a = ∫ t in a..b, pvel γ t := by
  have h1 : IntervalIntegrable (pvel γ) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).2
      ((path_vel_integrable γ).mono_set fun t ht => ⟨ht.1.le, ht.2.trans ha.2⟩)
  have h2 : IntervalIntegrable (pvel γ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((path_vel_integrable γ).mono_set fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)
  simp only [liftPath, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]

lemma liftPath_continuousOn (γ : Path2) : ContinuousOn (liftPath γ) (Set.Icc 0 1) :=
  prim_contOn_Icc (path_vel_integrable γ)

lemma norm_liftPath_sub_le (γ : Path2) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ‖liftPath γ b - liftPath γ a‖ ≤
      Real.sqrt (b - a) * Real.sqrt (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2) := by
  rw [liftPath_sub γ ha hb hab]
  have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
  have h1 : ‖∫ t in a..b, pvel γ t‖ ≤ ∫ t in Set.Ioc a b, ‖pvel γ t‖ := by
    rw [intervalIntegral.integral_of_le hab]; exact norm_integral_le_integral_norm _
  have hcs : (∫ t in Set.Ioc a b, ‖pvel γ t‖) ≤
      Real.sqrt (b - a) * Real.sqrt (∫ t in Set.Ioc a b, ‖pvel γ t‖ ^ 2) := by
    have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Set.Ioc a b))
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => ‖pvel γ t‖) Real.HolderConjugate.two_two
      (memLp_const 1) (by simpa using (memLp_mono (path_vel_memLp γ) hsub).norm)
    have hL : (∫ t in Set.Ioc a b, ‖(1 : ℝ)‖ * ‖‖pvel γ t‖‖) = ∫ t in Set.Ioc a b, ‖pvel γ t‖ := by
      simp
    have hR1 : (∫ _ in Set.Ioc a b, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (b - a) := by
      rw [← Real.sqrt_eq_rpow]; simp [Real.volume_real_Ioc_of_le hab]
    have hR2 : (∫ t in Set.Ioc a b, ‖‖pvel γ t‖‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ t in Set.Ioc a b, ‖pvel γ t‖ ^ 2) := by
      rw [← Real.sqrt_eq_rpow]; congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      simp
    rwa [hL, hR1, hR2] at hmul
  have hmono : ∫ t in Set.Ioc a b, ‖pvel γ t‖ ^ 2 ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2 :=
    setIntegral_mono_set ((path_vel_memLp γ).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      |>.congr (ae_of_all _ fun t => by simp))
      (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
  exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono)
    (Real.sqrt_nonneg _)))

lemma πT_liftPath (γ : Path2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    πT (liftPath γ t) = γ.toFun t := by
  have hcs_eq : ∀ i : Fin 2, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.cos (liftPath γ s i) = cosCoord i (γ.toFun s) ∧
        Real.sin (liftPath γ s i) = sinCoord i (γ.toFun s) := by
    intro i
    let dc : ℝ → ℝ := fun s => Real.cos (liftPath γ s i) - cosCoord i (γ.toFun s)
    let ds : ℝ → ℝ := fun s => Real.sin (liftPath γ s i) - sinCoord i (γ.toFun s)
    let m : ℝ → ℝ := fun s => |dc s| + |ds s|
    have hm_cont : ContinuousOn m (Set.Icc 0 1) :=
      ((((Real.continuous_cos.comp ((coordCLM i).continuous)).comp_continuousOn
        (liftPath_continuousOn γ)).sub
          ((contMDiff_cosCoord i).continuous.comp_continuousOn γ.continuousOn)).abs).add
      ((((Real.continuous_sin.comp ((coordCLM i).continuous)).comp_continuousOn
        (liftPath_continuousOn γ)).sub
          ((contMDiff_sinCoord i).continuous.comp_continuousOn γ.continuousOn)).abs)
    have hstep : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
        m b ≤ m a + ∫ τ in Set.Ioc a b, m τ * ‖pvel γ τ‖ := fun a ha b hb hab => by
      have hc1 := ftc_comp_integral (Real.contDiff_cos.comp (coordCLM i).contDiff)
        (path_vel_integrable γ) (fun x hx y hy hxy => liftPath_sub γ hx hy hxy) ha hb hab
      have hs1 := ftc_comp_integral (Real.contDiff_sin.comp (coordCLM i).contDiff)
        (path_vel_integrable γ) (fun x hx y hy hxy => liftPath_sub γ hx hy hxy) ha hb hab
      have hc2 := γ.ftc (cosCoord i) (contMDiff_cosCoord i) a ha b hb hab
      have hs2 := γ.ftc (sinCoord i) (contMDiff_sinCoord i) a ha b hb hab
      have hdfc : ∀ u v : E2, fderiv ℝ (Real.cos ∘ coordCLM i) u v =
          -Real.sin (u i) * v i := fun u v => by
        change fderiv ℝ (fun y : E2 => Real.cos (coordCLM i y)) u v = -Real.sin (u i) * v i
        rw [(HasFDerivAt.cos ((coordCLM i).hasFDerivAt (x := u))).fderiv]; simp [coordCLM]
      have hdfs : ∀ u v : E2, fderiv ℝ (Real.sin ∘ coordCLM i) u v =
          Real.cos (u i) * v i := fun u v => by
        change fderiv ℝ (fun y : E2 => Real.sin (coordCLM i y)) u v = Real.cos (u i) * v i
        rw [(HasFDerivAt.sin ((coordCLM i).hasFDerivAt (x := u))).fderiv]; simp [coordCLM]
      have hc1' : Real.cos (liftPath γ b i) - Real.cos (liftPath γ a i) =
          ∫ τ in a..b, -Real.sin (liftPath γ τ i) * pvel γ τ i :=
        hc1.trans (intervalIntegral.integral_congr fun τ _ => hdfc _ _)
      have hs1' : Real.sin (liftPath γ b i) - Real.sin (liftPath γ a i) =
          ∫ τ in a..b, Real.cos (liftPath γ τ i) * pvel γ τ i :=
        hs1.trans (intervalIntegral.integral_congr fun τ _ => hdfs _ _)
      clear hc1 hs1; have hc1 := hc1'; have hs1 := hs1'
      simp_rw [dirDiff_cosCoord] at hc2
      simp_rw [dirDiff_sinCoord] at hs2
      have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun τ hτ =>
        ⟨ha.1.trans hτ.1.le, hτ.2.trans hb.2⟩
      have hvi : IntegrableOn (fun τ => pvel γ τ i) (Set.Ioc a b) :=
        IntegrableOn.mono_set ((coordCLM i).integrable_comp (path_vel_integrable γ)) hsub
      have hint_b : IntegrableOn (fun τ => m τ * ‖pvel γ τ‖) (Set.Ioc a b) := by
        rcases isCompact_Icc.exists_bound_of_continuousOn hm_cont with ⟨M, hM⟩
        refine (((path_vel_integrable γ).mono_set hsub).norm.const_mul M).mono'
          (((hm_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc).mul
            ((path_vel_integrable γ).mono_set hsub).norm.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right
              (by simpa [abs_of_nonneg (by positivity : 0 ≤ m τ)] using hM τ (hsub hτ))
              (norm_nonneg _))
      have hdc : |dc b - dc a| ≤ ∫ τ in Set.Ioc a b, |ds τ| * ‖pvel γ τ‖ := by
        have heq : dc b - dc a = ∫ τ in Set.Ioc a b, (-ds τ) * pvel γ τ i := by
          have h1 : dc b - dc a =
              (Real.cos (liftPath γ b i) - Real.cos (liftPath γ a i)) -
              (cosCoord i (γ.toFun b) - cosCoord i (γ.toFun a)) := by simp [dc]; ring
          rw [h1, hc1, hc2, intervalIntegral.integral_of_le hab,
            intervalIntegral.integral_of_le hab, ← integral_sub]
          · refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => by simp [ds]; ring
          · refine hvi.norm.mono'
              (((((Real.continuous_sin.comp (coordCLM i).continuous).comp_continuousOn
                (liftPath_continuousOn γ)).mono hsub).neg.aestronglyMeasurable
                  measurableSet_Ioc).mul hvi.aestronglyMeasurable)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
                simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
          · refine hvi.norm.mono'
              (((((contMDiff_sinCoord i).continuous.comp_continuousOn γ.continuousOn).mono
                hsub).neg.aestronglyMeasurable measurableSet_Ioc).mul hvi.aestronglyMeasurable)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
                rcases πT_surjective (γ.toFun τ) with ⟨u, hu⟩
                rw [← hu]
                simpa [sinCoord, abs_mul] using
                  mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
        rw [heq, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (hint_b.mono'
            ((((((Real.continuous_sin.comp (coordCLM i).continuous).comp_continuousOn
              (liftPath_continuousOn γ)).sub
              ((contMDiff_sinCoord i).continuous.comp_continuousOn γ.continuousOn)).mono
              hsub).neg.aestronglyMeasurable measurableSet_Ioc).mul hvi.aestronglyMeasurable |>.norm)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
              simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_neg]
              exact mul_le_mul (by simp [m, abs_nonneg]) (abs_coord_le_norm _ i)
                (abs_nonneg _) (by positivity)))
            (hint_b.mono'
              ((((((Real.continuous_sin.comp (coordCLM i).continuous).comp_continuousOn
                (liftPath_continuousOn γ)).sub
                ((contMDiff_sinCoord i).continuous.comp_continuousOn γ.continuousOn)).mono
                hsub).abs.aestronglyMeasurable measurableSet_Ioc).mul
                ((path_vel_integrable γ).mono_set hsub).norm.aestronglyMeasurable)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
                exact mul_le_mul_of_nonneg_right (by simp [m, abs_nonneg]) (norm_nonneg _)))
            measurableSet_Ioc fun τ _ => by
              simp only [Real.norm_eq_abs, abs_mul, abs_neg]
              exact mul_le_mul_of_nonneg_left (abs_coord_le_norm _ i) (abs_nonneg _))
      have hds : |ds b - ds a| ≤ ∫ τ in Set.Ioc a b, |dc τ| * ‖pvel γ τ‖ := by
        have heq : ds b - ds a = ∫ τ in Set.Ioc a b, dc τ * pvel γ τ i := by
          have h1 : ds b - ds a =
              (Real.sin (liftPath γ b i) - Real.sin (liftPath γ a i)) -
              (sinCoord i (γ.toFun b) - sinCoord i (γ.toFun a)) := by simp [ds]; ring
          rw [h1, hs1, hs2, intervalIntegral.integral_of_le hab,
            intervalIntegral.integral_of_le hab, ← integral_sub]
          · refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => by simp [dc]; ring
          · refine hvi.norm.mono'
              (((((Real.continuous_cos.comp (coordCLM i).continuous).comp_continuousOn
                (liftPath_continuousOn γ)).mono hsub).aestronglyMeasurable measurableSet_Ioc).mul
                hvi.aestronglyMeasurable)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
                simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
          · refine hvi.norm.mono'
              (((((contMDiff_cosCoord i).continuous.comp_continuousOn γ.continuousOn).mono
                hsub).aestronglyMeasurable measurableSet_Ioc).mul hvi.aestronglyMeasurable)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
                rcases πT_surjective (γ.toFun τ) with ⟨u, hu⟩
                rw [← hu]
                simpa [cosCoord, abs_mul] using
                  mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        rw [heq, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (hint_b.mono'
            (((((((Real.continuous_cos.comp (coordCLM i).continuous).comp_continuousOn
              (liftPath_continuousOn γ)).sub
              ((contMDiff_cosCoord i).continuous.comp_continuousOn γ.continuousOn)).mono
              hsub).aestronglyMeasurable measurableSet_Ioc).mul hvi.aestronglyMeasurable).norm)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
              simp only [Real.norm_eq_abs, abs_abs, abs_mul]
              exact mul_le_mul (by simp [m, abs_nonneg]) (abs_coord_le_norm _ i)
                (abs_nonneg _) (by positivity)))
            (hint_b.mono'
              ((((((Real.continuous_cos.comp (coordCLM i).continuous).comp_continuousOn
                (liftPath_continuousOn γ)).sub
                ((contMDiff_cosCoord i).continuous.comp_continuousOn γ.continuousOn)).mono
                hsub).abs.aestronglyMeasurable measurableSet_Ioc).mul
                ((path_vel_integrable γ).mono_set hsub).norm.aestronglyMeasurable)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
                exact mul_le_mul_of_nonneg_right (by simp [m, abs_nonneg]) (norm_nonneg _)))
            measurableSet_Ioc fun τ _ => by
              simp only [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_coord_le_norm _ i) (abs_nonneg _))
      have hsum : (∫ τ in Set.Ioc a b, |ds τ| * ‖pvel γ τ‖) +
          (∫ τ in Set.Ioc a b, |dc τ| * ‖pvel γ τ‖) =
          ∫ τ in Set.Ioc a b, m τ * ‖pvel γ τ‖ := by
        rw [← integral_add]
        · refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => by simp [m]; ring
        · exact hint_b.mono'
            ((((((Real.continuous_sin.comp (coordCLM i).continuous).comp_continuousOn
              (liftPath_continuousOn γ)).sub
              ((contMDiff_sinCoord i).continuous.comp_continuousOn γ.continuousOn)).mono
              hsub).abs.aestronglyMeasurable measurableSet_Ioc).mul
              ((path_vel_integrable γ).mono_set hsub).norm.aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right (by simp [m, abs_nonneg]) (norm_nonneg _))
        · exact hint_b.mono'
            ((((((Real.continuous_cos.comp (coordCLM i).continuous).comp_continuousOn
              (liftPath_continuousOn γ)).sub
              ((contMDiff_cosCoord i).continuous.comp_continuousOn γ.continuousOn)).mono
              hsub).abs.aestronglyMeasurable measurableSet_Ioc).mul
              ((path_vel_integrable γ).mono_set hsub).norm.aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right (by simp [m, abs_nonneg]) (norm_nonneg _))
      have htri1 : |dc b| ≤ |dc a| + |dc b - dc a| := by
        simpa using abs_add_le (dc a) (dc b - dc a)
      have htri2 : |ds b| ≤ |ds a| + |ds b - ds a| := by
        simpa using abs_add_le (ds a) (ds b - ds a)
      linarith
    let Q : ℝ := ∫ τ in Set.Icc (0 : ℝ) 1, ‖pvel γ τ‖ ^ 2
    have hQ : 0 ≤ Q := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    rcases exists_nat_gt (4 * Q + 1) with ⟨N, hN⟩
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have : N = 0 := Nat.le_zero.1 h0; subst this; simp at hN; linarith
    have hind : ∀ k ≤ N, ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / N), m s = 0 := by
      intro k
      induction k with
      | zero =>
        intro _ s hs
        have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
        subst hs0
        have h0 : γ.toFun 0 = πT 0 := by rw [γ.source, map_zero]
        have hc0 : cosCoord i 0 = 1 := by rw [← map_zero πT]; change Real.cos ((0 : E2) i) = 1; simp
        have hs0' : sinCoord i 0 = 0 := by rw [← map_zero πT]; change Real.sin ((0 : E2) i) = 0; simp
        simp [m, dc, ds, liftPath, γ.source, hc0, hs0']
      | succ k ih =>
        intro hkN s hs
        let a : ℝ := (k : ℝ) / N
        let b : ℝ := ((k + 1 : ℕ) : ℝ) / N
        have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
          (by positivity)
        have haI : a ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (by exact_mod_cast hNpos)).2 (by exact_mod_cast (by omega : k ≤ N))⟩
        have hbI : b ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (by exact_mod_cast hNpos)).2 (by exact_mod_cast hkN)⟩
        by_cases hsa : s ≤ a
        · exact ih (by omega) s ⟨hs.1, hsa⟩
        push Not at hsa
        have hma : m a = 0 := ih (by omega) a ⟨haI.1, le_rfl⟩
        rcases isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩
            (hm_cont.mono fun τ hτ => ⟨haI.1.trans hτ.1, hτ.2.trans hbI.2⟩) with ⟨s_max, hsm, hmax⟩
        have hM_le : m s_max ≤ (1 / 2 : ℝ) * m s_max := by
          have hst := hstep a haI s_max ⟨haI.1.trans hsm.1, hsm.2.trans hbI.2⟩ hsm.1
          rw [hma, zero_add] at hst
          have hsub : Set.Ioc a s_max ⊆ Set.Icc (0 : ℝ) 1 := fun τ hτ =>
            ⟨haI.1.trans hτ.1.le, hτ.2.trans (hsm.2.trans hbI.2)⟩
          have h1 : ∫ τ in Set.Ioc a s_max, m τ * ‖pvel γ τ‖ ≤
              m s_max * ∫ τ in Set.Ioc a s_max, ‖pvel γ τ‖ := by
            rw [← integral_const_mul]
            refine setIntegral_mono_on
              ((((path_vel_integrable γ).mono_set hsub).norm.const_mul (m s_max)).mono'
                (((hm_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc).mul
                  ((path_vel_integrable γ).mono_set hsub).norm.aestronglyMeasurable)
                (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
                  exact mul_le_mul_of_nonneg_right (hmax ⟨hτ.1.le, hτ.2.trans hsm.2⟩)
                    (norm_nonneg _)))
              (((path_vel_integrable γ).mono_set hsub).norm.const_mul (m s_max))
              measurableSet_Ioc fun τ hτ =>
                mul_le_mul_of_nonneg_right (hmax ⟨hτ.1.le, hτ.2.trans hsm.2⟩) (norm_nonneg _)
          have hcs : ∫ τ in Set.Ioc a s_max, ‖pvel γ τ‖ ≤
              Real.sqrt (s_max - a) * Real.sqrt Q := by
            have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Set.Ioc a s_max))
              (f := fun _ : ℝ => (1 : ℝ)) (g := fun τ => ‖pvel γ τ‖) Real.HolderConjugate.two_two
              (memLp_const 1) (by simpa using (memLp_mono (path_vel_memLp γ) hsub).norm)
            simp only [norm_one, one_mul, Real.norm_of_nonneg (norm_nonneg _)] at hmul
            have hR1 : (∫ _ in Set.Ioc a s_max, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
                Real.sqrt (s_max - a) := by
              rw [← Real.sqrt_eq_rpow]; simp [Real.volume_real_Ioc_of_le hsm.1]
            have hR2 : (∫ τ in Set.Ioc a s_max, ‖pvel γ τ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
                Real.sqrt (∫ τ in Set.Ioc a s_max, ‖pvel γ τ‖ ^ 2) := by
              rw [← Real.sqrt_eq_rpow]; congr 1
              exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => by simp
            rw [hR1, hR2] at hmul
            refine hmul.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
              (Real.sqrt_nonneg _))
            exact setIntegral_mono_set
              (((path_vel_memLp γ).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
                (ae_of_all _ fun _ => by simp))
              (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
          have hhalf : Real.sqrt (s_max - a) * Real.sqrt Q ≤ 1 / 2 := by
            rw [← Real.sqrt_mul (sub_nonneg.2 hsm.1)]
            have hlen : s_max - a ≤ 1 / (N : ℝ) := by
              have : b - a = 1 / (N : ℝ) := by simp [a, b]; push_cast; ring
              linarith [hsm.2]
            have hprod : (s_max - a) * Q ≤ 1 / 4 := by
              have h1' : (s_max - a) * Q ≤ Q / N := by
                simpa [div_eq_inv_mul, mul_comm] using mul_le_mul_of_nonneg_right hlen hQ
              have h2' : Q / N ≤ 1 / 4 := by
                rw [div_le_iff₀ (by exact_mod_cast hNpos)]; linarith
              exact h1'.trans h2'
            calc Real.sqrt ((s_max - a) * Q) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hprod
              _ = 1 / 2 := by norm_num
          exact hst.trans (h1.trans (by
            have hm0 : 0 ≤ m s_max := by positivity
            calc m s_max * ∫ τ in Set.Ioc a s_max, ‖pvel γ τ‖
                ≤ m s_max * (Real.sqrt (s_max - a) * Real.sqrt Q) :=
                  mul_le_mul_of_nonneg_left hcs hm0
              _ ≤ m s_max * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hm0
              _ = (1 / 2) * m s_max := mul_comm _ _))
        have hms : 0 ≤ m s := by positivity
        have : m s ≤ m s_max := hmax ⟨hsa.le, hs.2⟩
        linarith
    intro s hs
    have h0 : m s = 0 := hind N le_rfl s (by
      simpa [div_self (by exact_mod_cast hNpos.ne' : (N : ℝ) ≠ 0)] using hs)
    have hdc0 : dc s = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (dc s), abs_nonneg (ds s)])
    have hds0 : ds s = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (dc s), abs_nonneg (ds s)])
    exact ⟨sub_eq_zero.1 hdc0, sub_eq_zero.1 hds0⟩
  rcases πT_surjective (γ.toFun t) with ⟨u, hu⟩
  rw [← hu, πT_eq_iff]; intro i
  have ⟨hc, hs⟩ := hcs_eq i t ht
  rw [← hu] at hc hs
  change Real.cos (liftPath γ t i) = Real.cos (u i) at hc
  change Real.sin (liftPath γ t i) = Real.sin (u i) at hs
  have hexp : Complex.exp ((liftPath γ t i : ℂ) * Complex.I) =
      Complex.exp ((u i : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rcases Complex.exp_eq_exp_iff_exists_int.1 hexp with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hk' : ((liftPath γ t i - u i : ℝ) : ℂ) * Complex.I =
      ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
    calc ((liftPath γ t i - u i : ℝ) : ℂ) * Complex.I
        = (liftPath γ t i : ℂ) * Complex.I - (u i : ℂ) * Complex.I := by push_cast; ring
      _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := sub_eq_iff_eq_add'.2 hk
      _ = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hk'' := mul_right_cancel₀ Complex.I_ne_zero hk'
  exact_mod_cast hk''

lemma liftPath_zero (γ : Path2) : liftPath γ 0 = 0 := by simp [liftPath]

lemma liftPath_one_mem_lat2 (γ : Path2) : liftPath γ 1 ∈ lat2 := by
  have h := πT_liftPath γ ⟨zero_le_one, le_rfl⟩
  rw [γ.target, ← map_zero πT, πT_eq_iff, sub_zero] at h; exact h

lemma liftPath_eq_of_toFun_eq {γ₁ γ₂ : Path2}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁.toFun t = γ₂.toFun t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, liftPath γ₁ t = liftPath γ₂ t := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | liftPath γ₁ t = liftPath γ₂ t}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp [liftPath]⟩
  have hdiff_cont : ContinuousOn (fun t => liftPath γ₁ t - liftPath γ₂ t) (Set.Icc 0 1) :=
    (liftPath_continuousOn γ₁).sub (liftPath_continuousOn γ₂)
  have hlat : ∀ t ∈ Set.Icc (0 : ℝ) 1, liftPath γ₁ t - liftPath γ₂ t ∈ lat2 := fun t ht =>
    πT_eq_iff.1 (by rw [πT_liftPath γ₁ ht, πT_liftPath γ₂ ht, h t ht])
  have hpre : IsPreconnected ((fun t => liftPath γ₁ t - liftPath γ₂ t) '' Set.Icc 0 1) :=
    isPreconnected_Icc.image _ hdiff_cont
  intro t ht
  by_contra hne
  have hsub : liftPath γ₁ t - liftPath γ₂ t ≠ 0 := sub_ne_zero.2 hne
  let U : Set E2 := Metric.ball 0 (2 * Real.pi)
  let V : Set E2 := (Metric.closedBall (0 : E2) Real.pi)ᶜ
  rcases hpre U V Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
    (fun y hy => by
      rcases hy with ⟨s, hs, rfl⟩
      by_cases hsz : liftPath γ₁ s - liftPath γ₂ s = 0
      · exact Or.inl (by simp [U, hsz, Real.pi_pos])
      · refine Or.inr fun hcb => hsz (lat2_eq_zero_of_abs_lt (hlat s hs) fun i => ?_)
        simp only [Metric.mem_closedBall, dist_zero_right] at hcb
        exact (abs_coord_le_norm _ i).trans_lt (by linarith [Real.pi_pos]))
    ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [liftPath]⟩, by simp [U, Real.pi_pos]⟩
    ⟨liftPath γ₁ t - liftPath γ₂ t, ⟨t, ht, rfl⟩, fun hcb => hsub
      (lat2_eq_zero_of_abs_lt (hlat t ht) fun i => by
        simp only [Metric.mem_closedBall, dist_zero_right] at hcb
        exact (abs_coord_le_norm _ i).trans_lt (by linarith [Real.pi_pos]))⟩
    with ⟨y, ⟨s, hs, rfl⟩, hyU, hyV⟩
  have h0s : liftPath γ₁ s - liftPath γ₂ s = 0 :=
    lat2_eq_zero_of_abs_lt (hlat s hs) fun i =>
      (abs_coord_le_norm _ i).trans_lt (by simpa [U] using hyU)
  exact hyV (by simp [h0s, Real.pi_pos.le])

lemma ae_eq_zero_of_intervalIntegral_eq_zero {f : ℝ → E2} (hf : IntegrableOn f (Set.Icc 0 1))
    (hint : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      ∫ t in a..b, f t = 0) :
    f =ᵐ[μI] 0 := by
  have hcoord : ∀ i : Fin 2, (fun t => f t i) =ᵐ[μI] 0 := fun i => by
    have hfi : Integrable (fun t => f t i) μI := (coordCLM i).integrable_comp hf
    have hioc : ∀ a b : ℝ, ∫ t in Set.Ioc a b, f t i ∂μI = 0 := fun a b => by
      by_cases hab : a ≤ b
      · let a' := max 0 (min 1 a)
        let b' := max 0 (min 1 b)
        have ha' : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        have hb' : b' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        have hab' : a' ≤ b' := max_le_max_left 0 (min_le_min_left 1 hab)
        have hset : (Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioc a' b' := by
          rw [Filter.eventuallyEq_set]
          have h0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.2 (show volume ({(0 : ℝ)} : Set ℝ) = 0 by simp)
          have h1 : ∀ᵐ t : ℝ, t ≠ 1 := compl_mem_ae_iff.2 (show volume ({(1 : ℝ)} : Set ℝ) = 0 by simp)
          filter_upwards [h0, h1] with t ht0 ht1
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, a', b']
          constructor
          · rintro ⟨⟨hat, htb⟩, h0le, h1le⟩
            exact ⟨max_lt (lt_of_le_of_ne h0le (Ne.symm ht0)) ((min_le_right 1 a).trans_lt hat),
              le_max_of_le_right (le_min h1le htb)⟩
          · rintro ⟨hlo, hhi⟩
            have h0lt : 0 < t := (le_max_left 0 _).trans_lt hlo
            have hminlt : min 1 a < t := (le_max_right 0 _).trans_lt hlo
            have hminle : t ≤ min 1 b := (le_max_iff.1 hhi).resolve_left (not_le.2 h0lt)
            have ht1le : t ≤ 1 := hminle.trans (min_le_left 1 b)
            have htb : t ≤ b := hminle.trans (min_le_right 1 b)
            have hat : a < t := by
              rcases le_total 1 a with h1a | ha1
              · rw [min_eq_left h1a] at hminlt; linarith
              · rwa [min_eq_right ha1] at hminlt
            exact ⟨⟨hat, htb⟩, h0lt.le, ht1le⟩
        rw [Measure.restrict_restrict measurableSet_Ioc, setIntegral_congr_set hset,
          ← intervalIntegral.integral_of_le hab']
        have h0 := congrArg (coordCLM i) (hint a' ha' b' hb' hab')
        have hcm := (coordCLM i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab').2
            (hf.mono_set fun t ht => ⟨ha'.1.trans ht.1.le, ht.2.trans hb'.2⟩))
        exact hcm.trans (by simpa using h0)
      · rw [Set.Ioc_eq_empty (not_lt.2 (le_of_not_ge hab)), setIntegral_empty]
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hfi.integrableOn)
      fun S hS _ => ?_
    refine MeasurableSpace.induction_on_inter (C := fun s _ => ∫ t in s, f t i ∂μI = 0)
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ))
      (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ))
      (by simp)
      (fun t ht => by rcases ht with ⟨p, q, _, rfl⟩; exact hioc p q)
      (fun t htm ht0 => by
        have hadd := integral_add_compl htm hfi
        have huniv : ∫ x, f x i ∂μI = 0 := by
          have h12 := hioc (-1) 2
          have hsub12 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioc (-1) 2 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_right.2 hsub12] at h12
          simpa [μI] using h12
        linarith)
      (fun g hdisj hgm hg0 => by
        rw [integral_iUnion hgm hdisj hfi.integrableOn]; simp [hg0])
      S hS
  filter_upwards [hcoord 0, hcoord 1] with t h0 h1
  exact ext_E2 h0 h1

lemma path_vel_ae_eq_of_toFun_eq {γ₁ γ₂ : Path2}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁.toFun t = γ₂.toFun t) :
    (pvel γ₁) =ᵐ[μI] pvel γ₂ := by
  have hsub := ae_eq_zero_of_intervalIntegral_eq_zero
    ((path_vel_integrable γ₁).sub (path_vel_integrable γ₂)) fun a ha b hb hab => by
      have hi1 : IntervalIntegrable (pvel γ₁) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
          ((path_vel_integrable γ₁).mono_set fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)
      have hi2 : IntervalIntegrable (pvel γ₂) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
          ((path_vel_integrable γ₂).mono_set fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)
      change ∫ t in a..b, (pvel γ₁ t - pvel γ₂ t) = 0
      rw [intervalIntegral.integral_sub hi1 hi2, ← liftPath_sub γ₁ ha hb hab,
        ← liftPath_sub γ₂ ha hb hab, liftPath_eq_of_toFun_eq h b hb,
        liftPath_eq_of_toFun_eq h a ha, sub_self]
  filter_upwards [hsub] with t ht using sub_eq_zero.1 ht

noncomputable def mkBasedPath (z v : ℝ → E2) (hz0 : z 0 = 0) (hz1 : z 1 ∈ lat2)
    (hv : MemLp v 2 μI)
    (hftc : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      z b - z a = ∫ t in a..b, v t) : Path2 where
  toFun t := πT (z t)
  continuousOn := by
    have hvi : IntegrableOn v (Set.Icc 0 1) := hv.integrable one_le_two
    have hzc : ContinuousOn z (Set.Icc 0 1) :=
      (prim_contOn_Icc hvi).congr fun t ht => by
        simpa [hz0] using hftc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
    exact πT_continuous.comp_continuousOn hzc
  source := by simp [hz0]
  target := by rw [← map_zero πT, πT_eq_iff, sub_zero]; exact hz1
  vel := v
  vel_sq_integrable := by
    refine ((memLp_two_iff_integrable_sq_norm hv.1).1 hv).congr (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => (real_inner_self_eq_norm_sq (v t)).symm)
  vel_measurable f hf := by
    have hvi : IntegrableOn v (Set.Icc 0 1) := hv.integrable one_le_two
    have hzc : ContinuousOn z (Set.Icc 0 1) :=
      (prim_contOn_Icc hvi).congr fun t ht => by
        simpa [hz0] using hftc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
    have hfc : ContDiff ℝ ∞ (f ∘ πT) := contMDiff_T2_iff.1 hf
    have hdg : ContinuousOn (fun t => fderiv ℝ (f ∘ πT) (z t)) (Set.Icc 0 1) :=
      (hfc.continuous_fderiv (by simp)).comp_continuousOn hzc
    refine (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hdg.aestronglyMeasurable measurableSet_Icc).prodMk hv.1)).congr (ae_of_all _ fun t => ?_)
    exact (dirDiff_T2 f hf (z t) (v t)).symm
  ftc f hf a ha b hb hab := by
    have hfc : ContDiff ℝ 1 (f ∘ πT) := (contMDiff_T2_iff.1 hf).of_le (by simp)
    simpa [Function.comp, dirDiff_T2 f hf] using
      ftc_comp_integral hfc (hv.integrable one_le_two) hftc ha hb hab

lemma tpath_covVel_memLp {γ : Path2} (ξ : TPath2 γ) : MemLp (tcvel ξ) 2 μI := by
  have he : ∀ i : Fin 2, ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x : T2 => OMA.S_mo_419124.mkTangent 2 x (EuclideanSpace.single i 1)) := fun _ =>
    contMDiff_mkTangent_T2.2 ⟨contMDiff_id, contMDiff_const⟩
  have h0 : AEStronglyMeasurable (fun t => tcvel ξ t 0) μI :=
    (ξ.covVel_measurable _ (he 0)).congr (ae_of_all _ fun t => by
      change inner ℝ (tcvel ξ t) (EuclideanSpace.single 0 1) = tcvel ξ t 0
      rw [inner_E2]; simp)
  have h1 : AEStronglyMeasurable (fun t => tcvel ξ t 1) μI :=
    (ξ.covVel_measurable _ (he 1)).congr (ae_of_all _ fun t => by
      change inner ℝ (tcvel ξ t) (EuclideanSpace.single 1 1) = tcvel ξ t 1
      rw [inner_E2]; simp)
  have hm : AEStronglyMeasurable (tcvel ξ) μI :=
    ((h0.smul_const (mkE2 1 0)).add (h1.smul_const (mkE2 0 1))).congr
      (ae_of_all _ fun t => ext_E2 (by change tcvel ξ t 0 * 1 + tcvel ξ t 1 * 0 = tcvel ξ t 0; ring)
        (by change tcvel ξ t 0 * 0 + tcvel ξ t 1 * 1 = tcvel ξ t 1; ring))
  exact (memLp_two_iff_integrable_sq_norm hm).2
    (ξ.covVel_sq_integrable.congr_fun (fun t _ => real_inner_self_eq_norm_sq (tcvel ξ t))
      measurableSet_Icc)

lemma tpath_ftc {γ : Path2} (ξ : TPath2 γ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    tvec ξ b - tvec ξ a = ∫ t in a..b, tcvel ξ t := by
  have hvi : IntervalIntegrable (tcvel ξ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (IntegrableOn.mono_set ((tpath_covVel_memLp ξ).integrable one_le_two) fun t ht =>
        ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)
  ext i
  let ei : E2 := EuclideanSpace.single i 1
  have hw := ξ.weak_covDeriv (fun _ => ei)
    (contMDiff_mkTangent_T2.2 ⟨contMDiff_id, contMDiff_const⟩) a ha b hb hab
  have hdir : ∀ x v, conn2.dirDeriv x v (fun _ => ei) = 0 := fun x v => by
    change mfderiv (𝓡 2) 𝓘(ℝ, E2) (fun _ : T2 => ei) x v = 0; simp
  simp only [hdir, map_zero, add_zero] at hw
  have hin' : ∀ t (u : TangentSpace (𝓡 2) (γ.toFun t)), flatMetric.inner (γ.toFun t) u ei = (show E2 from u) i := fun _ u => by
    let ue : E2 := u
    change inner ℝ ue ei = ue i; fin_cases i <;> (rw [inner_E2]; simp [ei])
  simp only [hin'] at hw
  have hw' : tvec ξ b i - tvec ξ a i = ∫ t in a..b, tcvel ξ t i := hw
  exact hw'.trans ((coordCLM i).intervalIntegral_comp_comm hvi)

lemma tpath_vec_eq_integral {γ : Path2} (ξ : TPath2 γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tvec ξ t = ∫ τ in (0 : ℝ)..t, tcvel ξ τ := by
  have h := tpath_ftc ξ ⟨le_rfl, zero_le_one⟩ ht ht.1
  have h0 : tvec ξ 0 = 0 := ξ.vec_zero
  rwa [h0, sub_zero] at h

lemma tpath_vec_continuousOn {γ : Path2} (ξ : TPath2 γ) : ContinuousOn (tvec ξ) (Set.Icc 0 1) :=
  (prim_contOn_Icc ((tpath_covVel_memLp ξ).integrable one_le_two)).congr fun _ ht =>
    (tpath_vec_eq_integral ξ ht)

lemma h1Inner_self_eq {γ : Path2} (ξ : TPath2 γ) :
    OMA.S_mo_419124.h1Inner 2 T2 flatMetric conn2 γ ξ ξ =
      ∫ t in Set.Icc (0 : ℝ) 1, ‖tcvel ξ t‖ ^ 2 := by
  rw [OMA.S_mo_419124.h1Inner, intervalIntegral.integral_of_le zero_le_one]
  exact (setIntegral_congr_fun measurableSet_Ioc fun t _ =>
    real_inner_self_eq_norm_sq (tcvel ξ t)).trans (int_Ioc_eq_Icc _ _ _)

lemma tpath_norm_vec_le {γ : Path2} (ξ : TPath2 γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖tvec ξ t‖ ≤ Real.sqrt (OMA.S_mo_419124.h1Inner 2 T2 flatMetric conn2 γ ξ ξ) := by
  rw [h1Inner_self_eq, tpath_vec_eq_integral ξ ht, intervalIntegral.integral_of_le ht.1]
  have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := μI)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => ‖tcvel ξ s‖) Real.HolderConjugate.two_two
    (memLp_const 1) (by simpa using (tpath_covVel_memLp ξ).norm)
  have h1 : ∫ s in Set.Ioc 0 t, ‖tcvel ξ s‖ ≤ ∫ s in Set.Icc (0 : ℝ) 1, ‖tcvel ξ s‖ :=
    setIntegral_mono_set ((tpath_covVel_memLp ξ).integrable one_le_two).norm
      (ae_of_all _ fun _ => norm_nonneg _) hsub.eventuallyLE
  simp only [norm_one, one_mul, Real.norm_of_nonneg (norm_nonneg _)] at hmul
  have hR1 : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) = 1 := by simp [μI]
  have hR2 : (∫ s : ℝ, ‖tcvel ξ s‖ ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ s in Set.Icc (0 : ℝ) 1, ‖tcvel ξ s‖ ^ 2) := by
    rw [← Real.sqrt_eq_rpow]; congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by simp
  rw [hR1, hR2, one_mul] at hmul
  exact h1.trans hmul

noncomputable def mkTPath (γ : Path2) (w w' : ℝ → E2) (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hw' : MemLp w' 2 μI)
    (hftc : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      w b - w a = ∫ t in a..b, w' t) : TPath2 γ where
  vec := w
  vec_zero := hw0
  vec_one := hw1
  vec_continuous V hV := by
    have hwc : ContinuousOn w (Set.Icc 0 1) := by
      have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) w') :=
        (integrable_indicator_iff measurableSet_Icc).2 (hw'.integrable one_le_two)
      refine (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).continuousOn.congr fun t ht => ?_
      have h := hftc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
      rw [hw0, sub_zero] at h
      dsimp only; rw [h, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        (Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hs.1.le, hs.2.trans ht.2⟩ _).symm
    have hVm : ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ (fun x => (V x : E2)) := (contMDiff_mkTangent_T2.1 hV).2
    exact hwc.inner (hVm.continuous.comp_continuousOn γ.continuousOn)
  covVel := w'
  covVel_sq_integrable := by
    refine ((memLp_two_iff_integrable_sq_norm hw'.1).1 hw').congr (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => (real_inner_self_eq_norm_sq (w' t)).symm)
  covVel_measurable V hV := by
    have hVm : ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ (fun x => (V x : E2)) := (contMDiff_mkTangent_T2.1 hV).2
    exact hw'.1.inner ((hVm.continuous.comp_continuousOn γ.continuousOn).aestronglyMeasurable
      measurableSet_Icc)
  weak_covDeriv V hV a ha b hb hab := by
    have hVm : ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ (fun x => (V x : E2)) := (contMDiff_mkTangent_T2.1 hV).2
    have hVc : ContDiff ℝ ∞ ((fun x => (V x : E2)) ∘ πT) := contMDiff_T2_iff.1 hVm
    let G : E2 × E2 → ℝ := fun p => inner ℝ p.1 ((V ∘ πT) p.2)
    have hwc : ContinuousOn w (Set.Icc 0 1) := by
      have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) w') :=
        (integrable_indicator_iff measurableSet_Icc).2 (hw'.integrable one_le_two)
      refine (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).continuousOn.congr fun t ht => ?_
      have h := hftc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
      rw [hw0, sub_zero] at h
      dsimp only; rw [h, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        (Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hs.1.le, hs.2.trans ht.2⟩ _).symm
    have hVz_ftc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y →
        (V ∘ πT) (liftPath γ y) - (V ∘ πT) (liftPath γ x) =
          ∫ t in x..y, fderiv ℝ (V ∘ πT) (liftPath γ t) (pvel γ t) := fun x hx y hy hxy =>
      ftc_comp_integral (hVc.of_le (by simp)) (path_vel_integrable γ)
        (fun p hp q hq hpq => liftPath_sub γ hp hq hpq) hx hy hxy
    -- Product rule for two AC functions `w` and `t ↦ V (γ t)` via Fubini on `Ioc a b × Ioc a b`
    let f1 : ℝ → E2 := w
    let f1' : ℝ → E2 := w'
    let f2 : ℝ → E2 := fun t => (V ∘ πT) (liftPath γ t)
    let f2' : ℝ → E2 := fun t => fderiv ℝ (V ∘ πT) (liftPath γ t) (pvel γ t)
    have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
    have hf1'_i : IntegrableOn f1' (Set.Ioc a b) := IntegrableOn.mono_set (hw'.integrable one_le_two) hsub
    have hf2'_i : IntegrableOn f2' (Set.Ioc a b) := by
      have hd : ContinuousOn (fun t => fderiv ℝ (V ∘ πT) (liftPath γ t)) (Set.Icc 0 1) :=
        (hVc.continuous_fderiv (by simp)).comp_continuousOn (liftPath_continuousOn γ)
      rcases isCompact_Icc.exists_bound_of_continuousOn hd with ⟨M, hM⟩
      refine (((path_vel_integrable γ).mono_set hsub).norm.const_mul M).mono'
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (((hd.mono hsub).aestronglyMeasurable measurableSet_Ioc).prodMk
            ((path_vel_integrable γ).mono_set hsub).aestronglyMeasurable))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hM t (hsub ht)) (norm_nonneg _)))
    have hibp : inner ℝ (f1 b) (f2 b) - inner ℝ (f1 a) (f2 a) =
        ∫ t in a..b, (inner ℝ (f1' t) (f2 t) + inner ℝ (f1 t) (f2' t)) := by
      have hsplit : inner ℝ (f1 b) (f2 b) - inner ℝ (f1 a) (f2 a) =
          inner ℝ (f1 b - f1 a) (f2 a) + inner ℝ (f1 a) (f2 b - f2 a) +
            inner ℝ (f1 b - f1 a) (f2 b - f2 a) := by
        simp only [inner_sub_left, inner_sub_right]; ring
      have hcross : inner ℝ (f1 b - f1 a) (f2 b - f2 a) =
          (∫ t in Set.Ioc a b, inner ℝ (f1' t) (f2 t - f2 a)) +
            ∫ s in Set.Ioc a b, inner ℝ (f1 s - f1 a) (f2' s) := by
        let μab := volume.restrict (Set.Ioc a b)
        have hprod_i : Integrable (fun p : ℝ × ℝ => inner ℝ (f1' p.1) (f2' p.2))
            (μab.prod μab) := by
          refine ((hf1'_i.norm.mul_prod hf2'_i.norm)).mono'
            ((hf1'_i.1.comp_fst).inner (hf2'_i.1.comp_snd))
            (ae_of_all _ fun p => by
              simp only [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
        have htri_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          isClosed_le continuous_snd continuous_fst |>.measurableSet
        have htot : ∫ p, inner ℝ (f1' p.1) (f2' p.2) ∂(μab.prod μab) =
            inner ℝ (f1 b - f1 a) (f2 b - f2 a) := by
          rw [integral_prod _ hprod_i]
          have h1 : ∀ t, ∫ s in Set.Ioc a b, inner ℝ (f1' t) (f2' s) =
              inner ℝ (f1' t) (f2 b - f2 a) := fun t => by
            rw [hVz_ftc a ha b hb hab, intervalIntegral.integral_of_le hab]
            exact (flatInnerCLM (f1' t)).integral_comp_comm hf2'_i
          rw [setIntegral_congr_fun measurableSet_Ioc fun t _ => h1 t]
          have h2 : ∫ t in Set.Ioc a b, inner ℝ (f1' t) (f2 b - f2 a) =
              inner ℝ (f1 b - f1 a) (f2 b - f2 a) := by
            rw [setIntegral_congr_fun measurableSet_Ioc fun t _ => real_inner_comm (f2 b - f2 a) (f1' t),
              real_inner_comm (f2 b - f2 a), hftc a ha b hb hab, intervalIntegral.integral_of_le hab]
            exact (flatInnerCLM (f2 b - f2 a)).integral_comp_comm hf1'_i
          exact h2
        rw [← htot, ← integral_add_compl htri_meas hprod_i]
        congr 1
        · rw [← integral_indicator htri_meas, integral_prod _ (hprod_i.indicator htri_meas)]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          have hsec : ∫ s in Set.Ioc a b,
              Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
                (fun p => inner ℝ (f1' p.1) (f2' p.2)) (t, s) =
              ∫ s in Set.Ioc a t, inner ℝ (f1' t) (f2' s) := by
            have hi : ∫ s in Set.Ioc a t, inner ℝ (f1' t) (f2' s) =
                ∫ s in Set.Ioc a b, Set.indicator (Set.Ioc a t)
                  (fun s => inner ℝ (f1' t) (f2' s)) s := by
              rw [setIntegral_indicator measurableSet_Ioc,
                Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_right ht.2)]
            rw [hi]; refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
            by_cases hst : s ≤ t <;> simp [hst, hs.1]
          rw [hsec, hVz_ftc a ha t (hsub ht) ht.1.le, intervalIntegral.integral_of_le ht.1.le]
          exact (flatInnerCLM (f1' t)).integral_comp_comm
            (hf2'_i.mono_set (Set.Ioc_subset_Ioc_right ht.2))
        · rw [← integral_indicator htri_meas.compl,
            integral_prod_symm _ (hprod_i.indicator htri_meas.compl)]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          have hsec : ∫ t in Set.Ioc a b,
              Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}ᶜ
                (fun p => inner ℝ (f1' p.1) (f2' p.2)) (t, s) =
              ∫ t in Set.Ioc a s, inner ℝ (f1' t) (f2' s) := by
            have hi : ∫ t in Set.Ioc a s, inner ℝ (f1' t) (f2' s) =
                ∫ t in Set.Ioc a b, Set.indicator (Set.Ioc a s)
                  (fun t => inner ℝ (f1' t) (f2' s)) t := by
              rw [setIntegral_indicator measurableSet_Ioc,
                Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_right hs.2)]
            rw [hi]; refine integral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (by simp : volume ({s} : Set ℝ) = 0)), ae_restrict_mem measurableSet_Ioc] with t (htne : t ≠ s) ht
            by_cases hts : t < s
            · simp [not_le.2 hts, ht.1, hts.le]
            · have hst : s ≤ t := le_of_not_gt hts
              simp [hst, show ¬ t ≤ s from fun h => htne (le_antisymm h hst)]
          rw [hsec, setIntegral_congr_fun measurableSet_Ioc fun t _ => real_inner_comm (f2' s) (f1' t),
            hftc a ha s (hsub hs) hs.1.le, intervalIntegral.integral_of_le hs.1.le,
            real_inner_comm (f2' s)]
          exact (flatInnerCLM (f2' s)).integral_comp_comm
            (hf1'_i.mono_set (Set.Ioc_subset_Ioc_right hs.2))
      have hi_a1 : inner ℝ (f1 b - f1 a) (f2 a) =
          ∫ t in Set.Ioc a b, inner ℝ (f1' t) (f2 a) := by
        rw [setIntegral_congr_fun measurableSet_Ioc fun t _ => real_inner_comm (f2 a) (f1' t),
          real_inner_comm (f2 a), hftc a ha b hb hab, intervalIntegral.integral_of_le hab]
        exact ((flatInnerCLM (f2 a)).integral_comp_comm hf1'_i).symm
      have hi_a2 : inner ℝ (f1 a) (f2 b - f2 a) =
          ∫ t in Set.Ioc a b, inner ℝ (f1 a) (f2' t) := by
        rw [hVz_ftc a ha b hb hab, intervalIntegral.integral_of_le hab]
        exact ((flatInnerCLM (f1 a)).integral_comp_comm hf2'_i).symm
      have hf2c : ContinuousOn f2 (Set.Icc 0 1) :=
        hVc.continuous.comp_continuousOn (liftPath_continuousOn γ)
      have hint_12 : IntegrableOn (fun t => inner ℝ (f1' t) (f2 t)) (Set.Ioc a b) := by
        rcases isCompact_Icc.exists_bound_of_continuousOn hf2c with ⟨M, hM⟩
        refine (hf1'_i.norm.const_mul M).mono'
          (hf1'_i.1.inner ((hf2c.mono hsub).aestronglyMeasurable measurableSet_Ioc))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
            rw [Real.norm_eq_abs]
            calc |inner ℝ (f1' t) (f2 t)| ≤ ‖f1' t‖ * ‖f2 t‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖f1' t‖ * M := mul_le_mul_of_nonneg_left (hM t (hsub ht)) (norm_nonneg _)
              _ = M * ‖f1' t‖ := mul_comm _ _)
      have hint_21 : IntegrableOn (fun t => inner ℝ (f1 t) (f2' t)) (Set.Ioc a b) := by
        rcases isCompact_Icc.exists_bound_of_continuousOn hwc with ⟨M, hM⟩
        refine (hf2'_i.norm.const_mul M).mono'
          (((hwc.mono hsub).aestronglyMeasurable measurableSet_Ioc).inner hf2'_i.1)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hM t (hsub ht)) (norm_nonneg _)))
      have hint_1a : IntegrableOn (fun t => inner ℝ (f1' t) (f2 a)) (Set.Ioc a b) :=
        ((flatInnerCLM (f2 a)).integrable_comp hf1'_i).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => by change inner ℝ (f2 a) (f1' t) = inner ℝ (f1' t) (f2 a); exact real_inner_comm _ _)
      have hint_a2 : IntegrableOn (fun t => inner ℝ (f1 a) (f2' t)) (Set.Ioc a b) :=
        (flatInnerCLM (f1 a)).integrable_comp hf2'_i
      have hsum1 : (∫ t in Set.Ioc a b, inner ℝ (f1' t) (f2 a)) +
          (∫ t in Set.Ioc a b, inner ℝ (f1' t) (f2 t - f2 a)) =
          ∫ t in Set.Ioc a b, inner ℝ (f1' t) (f2 t) := by
        have hsub1 : IntegrableOn (fun t => inner ℝ (f1' t) (f2 t - f2 a)) (Set.Ioc a b) := by
          exact (hint_12.sub hint_1a).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => (inner_sub_right _ _ _).symm)
        rw [← integral_add hint_1a hsub1]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp [inner_sub_right]
      have hsum2 : (∫ t in Set.Ioc a b, inner ℝ (f1 a) (f2' t)) +
          (∫ t in Set.Ioc a b, inner ℝ (f1 t - f1 a) (f2' t)) =
          ∫ t in Set.Ioc a b, inner ℝ (f1 t) (f2' t) := by
        have hsub2 : IntegrableOn (fun t => inner ℝ (f1 t - f1 a) (f2' t)) (Set.Ioc a b) := by
          exact (hint_21.sub hint_a2).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => (inner_sub_left _ _ _).symm)
        rw [← integral_add hint_a2 hsub2]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp [inner_sub_left]
      rw [hsplit, hcross, hi_a1, hi_a2, intervalIntegral.integral_of_le hab,
        integral_add hint_12 hint_21, ← hsum1, ← hsum2]; ring
    have heq_f2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f2 t = (V (γ.toFun t) : E2) := fun t ht => by
      change (V (πT (liftPath γ t)) : E2) = _; rw [πT_liftPath γ ht]
    have heq_f2' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f2' t = (conn2.dirDeriv (γ.toFun t) (γ.vel t) V : E2) := fun t ht => by
      change fderiv ℝ ((fun x => (V x : E2)) ∘ πT) (liftPath γ t) (pvel γ t) =
        mfderiv (𝓡 2) 𝓘(ℝ, E2) (fun x => (V x : E2)) (γ.toFun t) (pvel γ t)
      rw [← πT_liftPath γ ht, mfderiv_T2_comp_πT hVm]; rfl
    change inner ℝ (f1 b) (V (γ.toFun b) : E2) - inner ℝ (f1 a) (V (γ.toFun a) : E2) =
      ∫ t in a..b, (inner ℝ (f1' t) (V (γ.toFun t) : E2) +
        inner ℝ (f1 t) (conn2.dirDeriv (γ.toFun t) (γ.vel t) V : E2))
    rw [← heq_f2 b hb, ← heq_f2 a ha, hibp, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [heq_f2 t (hsub ht), heq_f2' t (hsub ht)]

lemma convergesH1_of_lifts {ι : Type} {l : Filter ι} {γs : ι → Path2} {γ : Path2}
    (hunif : TendstoUniformlyOn (fun k t => liftPath (γs k) t) (liftPath γ) l (Set.Icc 0 1))
    (hvel : Tendsto (fun k => ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t - pvel γ t‖ ^ 2)
      l (nhds 0)) :
    OMA.S_mo_419124.ConvergesH1 2 T2 l γs γ := by
  intro f hf
  have hfc : ContDiff ℝ ∞ (f ∘ πT) := contMDiff_T2_iff.1 hf
  rcases isCompact_Icc.exists_bound_of_continuousOn (liftPath_continuousOn γ) with ⟨R, hR⟩
  let K : Set E2 := Metric.closedBall 0 (|R| + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hclose : ∀ᶠ k in l, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖liftPath (γs k) t - liftPath γ t‖ < 1 :=
    Metric.tendstoUniformlyOn_iff.1 hunif 1 zero_lt_one |> fun h => by
      filter_upwards [h] with k hk t ht
      simpa [dist_eq_norm, norm_sub_rev] using hk t ht
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases Metric.uniformContinuousOn_iff.1
        (hK.uniformContinuousOn_of_continuous hfc.continuous.continuousOn) ε hε with ⟨δ, hδ, huc⟩
    filter_upwards [hclose, Metric.tendstoUniformlyOn_iff.1 hunif δ hδ] with k hk1 hkδ t ht
    rw [← πT_liftPath (γs k) ht, ← πT_liftPath γ ht]
    have hm1 : liftPath γ t ∈ K := by
      simp only [K, Metric.mem_closedBall, dist_zero_right]; linarith [hR t ht, le_abs_self R]
    have hm2 : liftPath (γs k) t ∈ K := by
      simp only [K, Metric.mem_closedBall, dist_zero_right]
      have := norm_add_le (liftPath (γs k) t - liftPath γ t) (liftPath γ t)
      simp only [sub_add_cancel] at this
      linarith [hk1 t ht, hR t ht, le_abs_self R]
    exact huc _ hm1 _ hm2 (hkδ t ht)
  · rcases hK.exists_bound_of_continuousOn (hfc.continuous_fderiv (by simp)).continuousOn with
      ⟨M, hM⟩
    have huc_df := hK.uniformContinuousOn_of_continuous
      (hfc.continuous_fderiv (by simp)).continuousOn
    rw [Metric.tendsto_nhds]; intro ε hε
    let Q : ℝ := (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2) + 1
    have hQ : 0 < Q := by
      have : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      linarith
    have hM1 : 0 < (|M| + 1) ^ 2 := by positivity
    let η : ℝ := Real.sqrt (ε / (4 * Q))
    have hη : 0 < η := by positivity
    rcases Metric.uniformContinuousOn_iff.1 huc_df η hη with ⟨δ, hδ, hdf⟩
    filter_upwards [hclose, Metric.tendstoUniformlyOn_iff.1 hunif δ hδ,
      Metric.tendsto_nhds.1 hvel (ε / (4 * (|M| + 1) ^ 2)) (by positivity)] with k hk1 hkδ hkv
    have hnn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1,
        (OMA.S_mo_419124.dirDiff 2 f ((γs k).toFun t) (pvel (γs k) t) -
          OMA.S_mo_419124.dirDiff 2 f (γ.toFun t) (pvel γ t)) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (OMA.S_mo_419124.dirDiff 2 f ((γs k).toFun t) (pvel (γs k) t) -
          OMA.S_mo_419124.dirDiff 2 f (γ.toFun t) (pvel γ t)) ^ 2 ≤
        2 * (|M| + 1) ^ 2 * ‖pvel (γs k) t - pvel γ t‖ ^ 2 +
          2 * η ^ 2 * ‖pvel γ t‖ ^ 2 := fun t ht => by
      rw [← πT_liftPath (γs k) ht, ← πT_liftPath γ ht, dirDiff_T2 f hf, dirDiff_T2 f hf]
      let L1 := fderiv ℝ (f ∘ πT) (liftPath (γs k) t)
      let L0 := fderiv ℝ (f ∘ πT) (liftPath γ t)
      have hm0 : liftPath γ t ∈ K := by
        simp only [K, Metric.mem_closedBall, dist_zero_right]; linarith [hR t ht, le_abs_self R]
      have hm1 : liftPath (γs k) t ∈ K := by
        simp only [K, Metric.mem_closedBall, dist_zero_right]
        have := norm_add_le (liftPath (γs k) t - liftPath γ t) (liftPath γ t)
        simp only [sub_add_cancel] at this; linarith [hk1 t ht, hR t ht, le_abs_self R]
      have hL1 : ‖L1‖ ≤ |M| + 1 := by linarith [hM _ hm1, le_abs_self M]
      have hL10 : ‖L1 - L0‖ ≤ η :=
        dist_eq_norm L1 L0 ▸ (dist_comm L0 L1 ▸ (hdf _ hm0 _ hm1 (hkδ t ht)).le)
      have hsplit : L1 (pvel (γs k) t) - L0 (pvel γ t) =
          L1 (pvel (γs k) t - pvel γ t) + (L1 - L0) (pvel γ t) := by simp
      have ha1 : |L1 (pvel (γs k) t - pvel γ t)| ≤ (|M| + 1) * ‖pvel (γs k) t - pvel γ t‖ :=
        (L1.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _))
      have ha2 : |(L1 - L0) (pvel γ t)| ≤ η * ‖pvel γ t‖ :=
        ((L1 - L0).le_opNorm _).trans (mul_le_mul_of_nonneg_right hL10 (norm_nonneg _))
      rw [hsplit]
      have hsq : (L1 (pvel (γs k) t - pvel γ t) + (L1 - L0) (pvel γ t)) ^ 2 ≤
          2 * |L1 (pvel (γs k) t - pvel γ t)| ^ 2 + 2 * |(L1 - L0) (pvel γ t)| ^ 2 := by
        nlinarith [sq_abs (L1 (pvel (γs k) t - pvel γ t)), sq_abs ((L1 - L0) (pvel γ t)),
          sq_nonneg (L1 (pvel (γs k) t - pvel γ t) - (L1 - L0) (pvel γ t))]
      have h1' : |L1 (pvel (γs k) t - pvel γ t)| ^ 2 ≤
          (|M| + 1) ^ 2 * ‖pvel (γs k) t - pvel γ t‖ ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg _) ha1; linarith
      have h2' : |(L1 - L0) (pvel γ t)| ^ 2 ≤ η ^ 2 * ‖pvel γ t‖ ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg _) ha2; linarith
      linarith
    have hi_diff : IntegrableOn (fun t => ‖pvel (γs k) t - pvel γ t‖ ^ 2) (Set.Icc 0 1) :=
      (memLp_two_iff_integrable_sq_norm
        ((path_vel_memLp (γs k)).sub (path_vel_memLp γ)).1).1
        ((path_vel_memLp (γs k)).sub (path_vel_memLp γ))
    have hi_v : IntegrableOn (fun t => ‖pvel γ t‖ ^ 2) (Set.Icc 0 1) :=
      (memLp_two_iff_integrable_sq_norm (path_vel_memLp γ).1).1 (path_vel_memLp γ)
    have hi_rhs : IntegrableOn
        (fun t => 2 * (|M| + 1) ^ 2 * ‖pvel (γs k) t - pvel γ t‖ ^ 2 + 2 * η ^ 2 * ‖pvel γ t‖ ^ 2)
        (Set.Icc 0 1) := (hi_diff.const_mul _).add (hi_v.const_mul _)
    have hi_lhs : IntegrableOn (fun t =>
        (OMA.S_mo_419124.dirDiff 2 f ((γs k).toFun t) (pvel (γs k) t) -
          OMA.S_mo_419124.dirDiff 2 f (γ.toFun t) (pvel γ t)) ^ 2) (Set.Icc 0 1) :=
      hi_rhs.mono' ((((γs k).vel_measurable f hf).sub (γ.vel_measurable f hf)).pow 2)
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt t ht)
    have hint := setIntegral_mono_on hi_lhs hi_rhs measurableSet_Icc hpt
    rw [integral_add (hi_diff.const_mul _) (hi_v.const_mul _),
      integral_const_mul, integral_const_mul] at hint
    have hkv' : ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t - pvel γ t‖ ^ 2 <
        ε / (4 * (|M| + 1) ^ 2) := by
      have h0 : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t - pvel γ t‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      simpa [Real.dist_eq, abs_of_nonneg h0] using hkv
    have hη_sq : η ^ 2 = ε / (4 * Q) := Real.sq_sqrt (by positivity)
    have hvQ : ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2 < Q := by simp [Q]
    have ht1 : 2 * (|M| + 1) ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t - pvel γ t‖ ^ 2) <
        ε / 2 := by
      calc 2 * (|M| + 1) ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t - pvel γ t‖ ^ 2)
          < 2 * (|M| + 1) ^ 2 * (ε / (4 * (|M| + 1) ^ 2)) :=
            mul_lt_mul_of_pos_left hkv' (by positivity)
        _ = ε / 2 := by field_simp; ring
    have ht2 : 2 * η ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2) < ε / 2 := by
      rw [hη_sq]
      calc 2 * (ε / (4 * Q)) * (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2)
          < 2 * (ε / (4 * Q)) * Q := mul_lt_mul_of_pos_left hvQ (by positivity)
        _ = ε / 2 := by field_simp; ring
    linarith

lemma liftPath_sub_le_sqrt_vel (γ₁ γ₂ : Path2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖liftPath γ₁ t - liftPath γ₂ t‖ ≤
      Real.sqrt (∫ s in Set.Icc (0 : ℝ) 1, ‖pvel γ₁ s - pvel γ₂ s‖ ^ 2) := by
  have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have heq : liftPath γ₁ t - liftPath γ₂ t = ∫ s in Set.Ioc 0 t, (pvel γ₁ s - pvel γ₂ s) := by
    simp only [liftPath, intervalIntegral.integral_of_le ht.1]
    exact (integral_sub ((path_vel_integrable γ₁).mono_set hsub)
      ((path_vel_integrable γ₂).mono_set hsub)).symm
  rw [heq]
  have hdm : MemLp (fun s => pvel γ₁ s - pvel γ₂ s) 2 μI :=
    (path_vel_memLp γ₁).sub (path_vel_memLp γ₂)
  have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := μI)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => ‖pvel γ₁ s - pvel γ₂ s‖)
    Real.HolderConjugate.two_two (memLp_const 1) (by simpa using hdm.norm)
  simp only [norm_one, one_mul, Real.norm_of_nonneg (norm_nonneg _)] at hmul
  have hR1 : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) = 1 := by simp [μI]
  have hR2 : (∫ s : ℝ, ‖pvel γ₁ s - pvel γ₂ s‖ ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ s in Set.Icc (0 : ℝ) 1, ‖pvel γ₁ s - pvel γ₂ s‖ ^ 2) := by
    rw [← Real.sqrt_eq_rpow]; congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by simp
  rw [hR1, hR2, one_mul] at hmul
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_set (hdm.integrable one_le_two).norm
      (ae_of_all _ fun _ => norm_nonneg _) hsub.eventuallyLE).trans hmul)

lemma dirDiff_sub_sq_integrableOn (γ₁ γ₂ : Path2) (g : T2 → ℝ)
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g)
    (hgb : ∀ x (v : E2), |OMA.S_mo_419124.dirDiff 2 g x v| ≤ ‖v‖) :
    IntegrableOn (fun t => (OMA.S_mo_419124.dirDiff 2 g (γ₁.toFun t) (γ₁.vel t) -
      OMA.S_mo_419124.dirDiff 2 g (γ₂.toFun t) (γ₂.vel t)) ^ 2) (Set.Icc 0 1) := by
  have hsq1 : IntegrableOn (fun t => ‖pvel γ₁ t‖ ^ 2) (Set.Icc 0 1) :=
    (memLp_two_iff_integrable_sq_norm (path_vel_memLp γ₁).1).1 (path_vel_memLp γ₁)
  have hsq2 : IntegrableOn (fun t => ‖pvel γ₂ t‖ ^ 2) (Set.Icc 0 1) :=
    (memLp_two_iff_integrable_sq_norm (path_vel_memLp γ₂).1).1 (path_vel_memLp γ₂)
  refine ((hsq1.const_mul 2).add (hsq2.const_mul 2)).mono'
    (((γ₁.vel_measurable g hg).sub (γ₂.vel_measurable g hg)).pow 2)
    (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      let a := OMA.S_mo_419124.dirDiff 2 g (γ₁.toFun t) (γ₁.vel t)
      let b := OMA.S_mo_419124.dirDiff 2 g (γ₂.toFun t) (γ₂.vel t)
      have ha : a ^ 2 ≤ ‖pvel γ₁ t‖ ^ 2 :=
        (sq_abs a).symm.trans_le ((sq_le_sq₀ (abs_nonneg a) (norm_nonneg _)).2 (hgb _ (pvel γ₁ t)))
      have hb : b ^ 2 ≤ ‖pvel γ₂ t‖ ^ 2 :=
        (sq_abs b).symm.trans_le ((sq_le_sq₀ (abs_nonneg b) (norm_nonneg _)).2 (hgb _ (pvel γ₂ t)))
      change (a - b) ^ 2 ≤ 2 * ‖pvel γ₁ t‖ ^ 2 + 2 * ‖pvel γ₂ t‖ ^ 2
      nlinarith [sq_nonneg (a + b)])

lemma vel_sub_coord_sq_int (γ₁ γ₂ : Path2) (i : Fin 2) :
    IntegrableOn (fun t => (pvel γ₁ t i - pvel γ₂ t i) ^ 2) (Set.Icc 0 1) := by
  have hm := ContinuousLinearMap.comp_memLp' (coordCLM i) ((path_vel_memLp γ₁).sub (path_vel_memLp γ₂))
  exact ((memLp_two_iff_integrable_sq_norm hm.1).1 hm).congr
    (ae_of_all _ fun _ => by simp [Real.norm_eq_abs, sq_abs])

lemma unif_lifts_of_vel_tendsto {ι : Type} {l : Filter ι} {γs : ι → Path2} {γ : Path2}
    (hvel : Tendsto (fun k => ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t - pvel γ t‖ ^ 2) l (nhds 0)) :
    TendstoUniformlyOn (fun k t => liftPath (γs k) t) (liftPath γ) l (Set.Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 hvel (ε ^ 2) (sq_pos_of_pos hε)] with k hk t ht
  rw [dist_eq_norm, norm_sub_rev]
  have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) s - pvel γ s‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
  exact (liftPath_sub_le_sqrt_vel (γs k) γ ht).trans_lt
    ((Real.sqrt_lt_sqrt hnn hk).trans_eq (Real.sqrt_sq hε.le))

lemma lifts_of_convergesH1 {ι : Type} {l : Filter ι} {γs : ι → Path2} {γ : Path2}
    (h : OMA.S_mo_419124.ConvergesH1 2 T2 l γs γ) :
    Tendsto (fun k => ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t - pvel γ t‖ ^ 2) l (nhds 0) ∧
      TendstoUniformlyOn (fun k t => liftPath (γs k) t) (liftPath γ) l (Set.Icc 0 1) := by
  have hvel_coord : ∀ i : Fin 2,
      Tendsto (fun k => ∫ t in Set.Icc (0 : ℝ) 1, (pvel (γs k) t i - pvel γ t i) ^ 2)
        l (nhds 0) := fun i => by
    have ⟨hcu, hcv⟩ := h (cosCoord i) (contMDiff_cosCoord i)
    have ⟨hsu, hsv⟩ := h (sinCoord i) (contMDiff_sinCoord i)
    let Q : ℝ := (∫ t in Set.Icc (0 : ℝ) 1, (pvel γ t i) ^ 2) + 1
    have hQ : 0 < Q := by
      have : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, (pvel γ t i) ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
      linarith
    rw [Metric.tendsto_nhds]; intro ε hε
    let η : ℝ := Real.sqrt (ε / (16 * Q))
    have hη : 0 < η := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcu η hη,
      Metric.tendstoUniformlyOn_iff.1 hsu η hη,
      Metric.tendsto_nhds.1 hcv (ε / 16) (by positivity),
      Metric.tendsto_nhds.1 hsv (ε / 16) (by positivity)] with k hkcu hksu hkcv hksv
    have hnn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, (pvel (γs k) t i - pvel γ t i) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (pvel (γs k) t i - pvel γ t i) ^ 2 ≤
        4 * (OMA.S_mo_419124.dirDiff 2 (sinCoord i) ((γs k).toFun t) (pvel (γs k) t) -
          OMA.S_mo_419124.dirDiff 2 (sinCoord i) (γ.toFun t) (pvel γ t)) ^ 2 +
        4 * (OMA.S_mo_419124.dirDiff 2 (cosCoord i) ((γs k).toFun t) (pvel (γs k) t) -
          OMA.S_mo_419124.dirDiff 2 (cosCoord i) (γ.toFun t) (pvel γ t)) ^ 2 +
        8 * η ^ 2 * (pvel γ t i) ^ 2 := fun t ht => by
      let ck := cosCoord i ((γs k).toFun t); let sk := sinCoord i ((γs k).toFun t)
      let c0 := cosCoord i (γ.toFun t); let s0 := sinCoord i (γ.toFun t)
      let vk := pvel (γs k) t i; let v0 := pvel γ t i
      have hck2 : ck ^ 2 + sk ^ 2 = 1 := by
        rcases πT_surjective ((γs k).toFun t) with ⟨u, hu⟩
        simp [ck, sk, ← hu, cosCoord, sinCoord, Real.cos_sq_add_sin_sq]
      have hck1 : ck ^ 2 ≤ 1 := by nlinarith [sq_nonneg sk]
      have hsk1 : sk ^ 2 ≤ 1 := by nlinarith [sq_nonneg ck]
      have hdc : (c0 - ck) ^ 2 ≤ η ^ 2 := by
        have := (hkcu t ht).le; rw [Real.dist_eq] at this
        exact sq_le_sq.2 (by rwa [abs_of_pos hη])
      have hds : (s0 - sk) ^ 2 ≤ η ^ 2 := by
        have := (hksu t ht).le; rw [Real.dist_eq] at this
        exact sq_le_sq.2 (by rwa [abs_of_pos hη])
      let ds1 := ck * vk - c0 * v0
      let dc1 := -sk * vk - (-s0 * v0)
      have hid : vk - v0 = ck * ds1 - sk * dc1 + (ck * (c0 - ck) + sk * (s0 - sk)) * v0 := by
        calc vk - v0 = (ck ^ 2 + sk ^ 2) * (vk - v0) := by rw [hck2, one_mul]
          _ = ck * ds1 - sk * dc1 + (ck * (c0 - ck) + sk * (s0 - sk)) * v0 := by
            simp only [ds1, dc1]; ring
      simp only [dirDiff_sinCoord, dirDiff_cosCoord]
      change (vk - v0) ^ 2 ≤ 4 * ds1 ^ 2 + 4 * dc1 ^ 2 + 8 * η ^ 2 * v0 ^ 2
      have h1 : (vk - v0) ^ 2 ≤ 4 * (ck * ds1) ^ 2 + 4 * (sk * dc1) ^ 2 +
          4 * ((ck * (c0 - ck) + sk * (s0 - sk)) * v0) ^ 2 := by
        rw [hid]
        nlinarith [sq_nonneg (ck * ds1 + sk * dc1),
          sq_nonneg (ck * ds1 - sk * dc1 - (ck * (c0 - ck) + sk * (s0 - sk)) * v0)]
      have h2 : (ck * (c0 - ck) + sk * (s0 - sk)) ^ 2 ≤ (c0 - ck) ^ 2 + (s0 - sk) ^ 2 := by
        nlinarith [hck2, sq_nonneg (ck * (s0 - sk) - sk * (c0 - ck))]
      have h3 : ((ck * (c0 - ck) + sk * (s0 - sk)) * v0) ^ 2 ≤ 2 * η ^ 2 * v0 ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v0)
      nlinarith [mul_le_mul_of_nonneg_right hck1 (sq_nonneg ds1),
        mul_le_mul_of_nonneg_right hsk1 (sq_nonneg dc1)]
    have htrig_int := dirDiff_sub_sq_integrableOn (γs k) γ
    have hi_s := htrig_int (sinCoord i) (contMDiff_sinCoord i) fun x v => by
      have hdd : OMA.S_mo_419124.dirDiff 2 (sinCoord i) x v = cosCoord i x * v i :=
        dirDiff_sinCoord i x v
      rw [hdd, abs_mul]
      have hc : |cosCoord i x| ≤ 1 := by
        rcases πT_surjective x with ⟨u, rfl⟩; exact Real.abs_cos_le_one (u i)
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (abs_coord_le_norm v i)
    have hi_c := htrig_int (cosCoord i) (contMDiff_cosCoord i) fun x v => by
      have hdd : OMA.S_mo_419124.dirDiff 2 (cosCoord i) x v = -sinCoord i x * v i :=
        dirDiff_cosCoord i x v
      rw [hdd, abs_mul, abs_neg]
      have hs : |sinCoord i x| ≤ 1 := by
        rcases πT_surjective x with ⟨u, rfl⟩; exact Real.abs_sin_le_one (u i)
      exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_coord_le_norm v i)
    have hi_v : IntegrableOn (fun t => (pvel γ t i) ^ 2) (Set.Icc 0 1) := by
      have hm := ContinuousLinearMap.comp_memLp' (coordCLM i) (path_vel_memLp γ)
      exact ((memLp_two_iff_integrable_sq_norm hm.1).1 hm).congr (ae_of_all _ fun t => by simp [Real.norm_eq_abs, sq_abs])
    have hi_lhs := vel_sub_coord_sq_int (γs k) γ i
    have hint0 := setIntegral_mono_on hi_lhs
      (((hi_s.const_mul 4).add (hi_c.const_mul 4)).add (hi_v.const_mul (8 * η ^ 2)))
      measurableSet_Icc hpt
    have hadd1 := integral_add ((hi_s.const_mul 4).add (hi_c.const_mul 4)) (hi_v.const_mul (8 * η ^ 2))
    have hadd2 := integral_add (hi_s.const_mul 4) (hi_c.const_mul 4)
    have hm1 := integral_const_mul (μ := μI) (4 : ℝ) (fun t =>
      (OMA.S_mo_419124.dirDiff 2 (sinCoord i) ((γs k).toFun t) ((γs k).vel t) -
        OMA.S_mo_419124.dirDiff 2 (sinCoord i) (γ.toFun t) (γ.vel t)) ^ 2)
    have hm2 := integral_const_mul (μ := μI) (4 : ℝ) (fun t =>
      (OMA.S_mo_419124.dirDiff 2 (cosCoord i) ((γs k).toFun t) ((γs k).vel t) -
        OMA.S_mo_419124.dirDiff 2 (cosCoord i) (γ.toFun t) (γ.vel t)) ^ 2)
    have hm3 := integral_const_mul (μ := μI) (8 * η ^ 2) (fun t => (pvel γ t i) ^ 2)
    have hint : (∫ t in Set.Icc (0 : ℝ) 1, (pvel (γs k) t i - pvel γ t i) ^ 2) ≤
        4 * (∫ t in Set.Icc (0 : ℝ) 1,
          (OMA.S_mo_419124.dirDiff 2 (sinCoord i) ((γs k).toFun t) ((γs k).vel t) -
            OMA.S_mo_419124.dirDiff 2 (sinCoord i) (γ.toFun t) (γ.vel t)) ^ 2) +
        4 * (∫ t in Set.Icc (0 : ℝ) 1,
          (OMA.S_mo_419124.dirDiff 2 (cosCoord i) ((γs k).toFun t) ((γs k).vel t) -
            OMA.S_mo_419124.dirDiff 2 (cosCoord i) (γ.toFun t) (γ.vel t)) ^ 2) +
        (8 * η ^ 2) * ∫ t in Set.Icc (0 : ℝ) 1, (pvel γ t i) ^ 2 :=
      hint0.trans_eq ((hadd1.trans (congrArg₂ (· + ·) hadd2 hm3)).trans
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) hm1 hm2) rfl))
    have hs' : ∫ t in Set.Icc (0 : ℝ) 1,
        (OMA.S_mo_419124.dirDiff 2 (sinCoord i) ((γs k).toFun t) (pvel (γs k) t) -
          OMA.S_mo_419124.dirDiff 2 (sinCoord i) (γ.toFun t) (pvel γ t)) ^ 2 < ε / 16 := by
      simpa [Real.dist_eq, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ =>
        sq_nonneg _)] using hksv
    have hc' : ∫ t in Set.Icc (0 : ℝ) 1,
        (OMA.S_mo_419124.dirDiff 2 (cosCoord i) ((γs k).toFun t) (pvel (γs k) t) -
          OMA.S_mo_419124.dirDiff 2 (cosCoord i) (γ.toFun t) (pvel γ t)) ^ 2 < ε / 16 := by
      simpa [Real.dist_eq, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ =>
        sq_nonneg _)] using hkcv
    have hη2 : η ^ 2 = ε / (16 * Q) := Real.sq_sqrt (div_pos hε (mul_pos (by norm_num) hQ)).le
    have hvQ : ∫ t in Set.Icc (0 : ℝ) 1, (pvel γ t i) ^ 2 < Q := by simp [Q]
    have h3 : 8 * η ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, (pvel γ t i) ^ 2) < ε / 2 := by
      rw [hη2]
      have hQne : Q ≠ 0 := ne_of_gt hQ
      have h8pos : 0 < 8 * (ε / (16 * Q)) := mul_pos (by norm_num) (div_pos hε (mul_pos (by norm_num) hQ))
      have heqQ : 8 * (ε / (16 * Q)) * Q = ε / 2 := by
        rw [div_eq_mul_inv, mul_inv]
        calc 8 * (ε * (16⁻¹ * Q⁻¹)) * Q = (ε / 2) * (Q⁻¹ * Q) := by ring
          _ = ε / 2 := by rw [inv_mul_cancel₀ hQne, mul_one]
      exact heqQ ▸ mul_lt_mul_of_pos_left hvQ h8pos
    linarith
  have hvel : Tendsto (fun k => ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t - pvel γ t‖ ^ 2)
      l (nhds 0) := by
    have hsum := (hvel_coord 0).add (hvel_coord 1)
    rw [add_zero] at hsum
    refine hsum.congr fun k => ?_
    rw [← integral_add (vel_sub_coord_sq_int (γs k) γ 0) (vel_sub_coord_sq_int (γs k) γ 1)]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ => (norm_sq_E2 (pvel (γs k) t - pvel γ t)).symm
  exact ⟨hvel, unif_lifts_of_vel_tendsto hvel⟩

/-! ### Section 4. The Morse-admissible Lagrangian on `T²` -/

noncomputable def potE (u : E2) : ℝ :=
  (2 * Real.pi ^ 2 + Real.sin (u 1)) * (1 - Real.cos (u 0))

noncomputable def gradV (u : E2) : E2 :=
  mkE2 ((2 * Real.pi ^ 2 + Real.sin (u 1)) * Real.sin (u 0))
    ((1 - Real.cos (u 0)) * Real.cos (u 1))

noncomputable def hessV (u z : E2) : ℝ :=
  (2 * Real.pi ^ 2 + Real.sin (u 1)) * Real.cos (u 0) * z 0 ^ 2 +
    2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1 -
    (1 - Real.cos (u 0)) * Real.sin (u 1) * z 1 ^ 2

lemma contDiff_potE : ContDiff ℝ ∞ potE :=
  ((contDiff_const.add (Real.contDiff_sin.comp (coordCLM 1).contDiff)).mul
    (contDiff_const.sub (Real.contDiff_cos.comp (coordCLM 0).contDiff)))

lemma contDiff_gradV : ContDiff ℝ ∞ gradV :=
  contDiff_mkE2
    ((contDiff_const.add (Real.contDiff_sin.comp (coordCLM 1).contDiff)).mul
      (Real.contDiff_sin.comp (coordCLM 0).contDiff))
    ((contDiff_const.sub (Real.contDiff_cos.comp (coordCLM 0).contDiff)).mul
      (Real.contDiff_cos.comp (coordCLM 1).contDiff))

lemma hasDerivAt_potE_line (u z : E2) (r : ℝ) :
    HasDerivAt (fun ρ => potE (u + ρ • z)) (inner ℝ (gradV (u + r • z)) z) r := by
  have h0 : HasDerivAt (fun ρ => (u + ρ • z) 0) (z 0) r := by
    simpa using ((hasDerivAt_id r).mul_const (z 0)).const_add (u 0)
  have h1 : HasDerivAt (fun ρ => (u + ρ • z) 1) (z 1) r := by
    simpa using ((hasDerivAt_id r).mul_const (z 1)).const_add (u 1)
  have hd := (((h1.sin).const_add (2 * Real.pi ^ 2)).mul ((h0.cos).const_sub 1))
  refine hd.congr_deriv ?_
  rw [inner_E2]; simp only [gradV, mkE2_zero, mkE2_one]; ring

lemma hasDerivAt_gradV_line (u z : E2) (r : ℝ) :
    HasDerivAt (fun ρ => inner ℝ (gradV (u + ρ • z)) z) (hessV (u + r • z) z) r := by
  have h0 : HasDerivAt (fun ρ => (u + ρ • z) 0) (z 0) r := by
    simpa using ((hasDerivAt_id r).mul_const (z 0)).const_add (u 0)
  have h1 : HasDerivAt (fun ρ => (u + ρ • z) 1) (z 1) r := by
    simpa using ((hasDerivAt_id r).mul_const (z 1)).const_add (u 1)
  have hd1 := (((h1.sin).const_add (2 * Real.pi ^ 2)).mul h0.sin).mul_const (z 0)
  have hd2 := (((h0.cos).const_sub 1).mul h1.cos).mul_const (z 1)
  have hfeq : (fun ρ : ℝ => inner ℝ (gradV (u + ρ • z)) z) =
      fun ρ => ((2 * Real.pi ^ 2 + Real.sin ((u + ρ • z) 1)) * Real.sin ((u + ρ • z) 0)) * z 0 +
        ((1 - Real.cos ((u + ρ • z) 0)) * Real.cos ((u + ρ • z) 1)) * z 1 :=
    funext fun ρ => by rw [inner_E2]; simp only [gradV, mkE2_zero, mkE2_one]
  rw [hfeq]; exact (hd1.add hd2).congr_deriv (by simp only [hessV]; ring)

lemma pi_sq_lt_ten : Real.pi ^ 2 < 10 := by
  have h := Real.pi_lt_d2; nlinarith [Real.pi_pos]

lemma potE_bounds (u : E2) : 0 ≤ potE u ∧ potE u ≤ 4 * Real.pi ^ 2 + 2 := by
  have hc : 0 ≤ 1 - Real.cos (u 0) ∧ 1 - Real.cos (u 0) ≤ 2 :=
    ⟨by linarith [Real.cos_le_one (u 0)], by linarith [Real.neg_one_le_cos (u 0)]⟩
  have hs : -1 ≤ Real.sin (u 1) ∧ Real.sin (u 1) ≤ 1 :=
    ⟨Real.neg_one_le_sin (u 1), Real.sin_le_one (u 1)⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  exact ⟨mul_nonneg (by nlinarith) hc.1, by simp only [potE]; nlinarith⟩

lemma norm_gradV_le (u : E2) : ‖gradV u‖ ≤ 23 := by
  refine (norm_mkE2_le _ _).trans ?_
  have h1 : |(2 * Real.pi ^ 2 + Real.sin (u 1)) * Real.sin (u 0)| ≤ 21 := by
    rw [abs_mul]
    have ha : |2 * Real.pi ^ 2 + Real.sin (u 1)| ≤ 21 := by
      rw [abs_le]; constructor <;>
        nlinarith [pi_sq_lt_ten, Real.pi_gt_three, Real.neg_one_le_sin (u 1), Real.sin_le_one (u 1)]
    exact (mul_le_mul ha (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 : |(1 - Real.cos (u 0)) * Real.cos (u 1)| ≤ 2 := by
    rw [abs_mul]
    have ha : |1 - Real.cos (u 0)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (u 0), Real.cos_le_one (u 0)]
    exact (mul_le_mul ha (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  linarith

lemma norm_gradV_sub_le (u v : E2) : ‖gradV u - gradV v‖ ≤ 25 * ‖u - v‖ := by
  have hd0 : |gradV u 0 - gradV v 0| ≤ 22 * ‖u - v‖ := by
    have hsplit : gradV u 0 - gradV v 0 =
        (2 * Real.pi ^ 2 + Real.sin (u 1)) * (Real.sin (u 0) - Real.sin (v 0)) +
          Real.sin (v 0) * (Real.sin (u 1) - Real.sin (v 1)) := by simp [gradV]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |2 * Real.pi ^ 2 + Real.sin (u 1)| ≤ 21 := by
      rw [abs_le]; constructor <;>
        nlinarith [pi_sq_lt_ten, Real.pi_gt_three, Real.neg_one_le_sin (u 1), Real.sin_le_one (u 1)]
    have hs0 := (Real.abs_sin_sub_sin_le (u 0) (v 0)).trans (abs_coord_le_norm (u - v) 0)
    have hs1 := (Real.abs_sin_sub_sin_le (u 1) (v 1)).trans (abs_coord_le_norm (u - v) 1)
    have hp1 : |2 * Real.pi ^ 2 + Real.sin (u 1)| * |Real.sin (u 0) - Real.sin (v 0)| ≤
        21 * ‖u - v‖ := mul_le_mul h1 hs0 (abs_nonneg _) (by norm_num)
    have hp2 : |Real.sin (v 0)| * |Real.sin (u 1) - Real.sin (v 1)| ≤ 1 * ‖u - v‖ :=
      mul_le_mul (Real.abs_sin_le_one _) hs1 (abs_nonneg _) zero_le_one
    linarith
  have hd1 : |gradV u 1 - gradV v 1| ≤ 3 * ‖u - v‖ := by
    have hsplit : gradV u 1 - gradV v 1 =
        Real.cos (u 1) * (Real.cos (v 0) - Real.cos (u 0)) +
          (1 - Real.cos (v 0)) * (Real.cos (u 1) - Real.cos (v 1)) := by simp [gradV]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hc0 : |Real.cos (v 0) - Real.cos (u 0)| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]; exact (Real.abs_cos_sub_cos_le _ _).trans (abs_coord_le_norm (u - v) 0)
    have hc1 := (Real.abs_cos_sub_cos_le (u 1) (v 1)).trans (abs_coord_le_norm (u - v) 1)
    have h1c : |1 - Real.cos (v 0)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (v 0), Real.cos_le_one (v 0)]
    have hp1 := mul_le_mul (Real.abs_cos_le_one (u 1)) hc0 (abs_nonneg _) zero_le_one
    have hp2 := mul_le_mul h1c hc1 (abs_nonneg _) (by norm_num)
    linarith
  have heq : gradV u - gradV v = mkE2 (gradV u 0 - gradV v 0) (gradV u 1 - gradV v 1) :=
    ext_E2 rfl rfl
  rw [heq]; linarith [norm_mkE2_le (gradV u 0 - gradV v 0) (gradV u 1 - gradV v 1)]

lemma abs_hessV_le (u z : E2) : |hessV u z| ≤ 25 * ‖z‖ ^ 2 := by
  simp only [hessV]
  have h1 : |(2 * Real.pi ^ 2 + Real.sin (u 1)) * Real.cos (u 0) * z 0 ^ 2| ≤ 21 * z 0 ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (z 0))]
    have ha : |2 * Real.pi ^ 2 + Real.sin (u 1)| ≤ 21 := by
      rw [abs_le]; constructor <;>
        nlinarith [pi_sq_lt_ten, Real.pi_gt_three, Real.neg_one_le_sin (u 1), Real.sin_le_one (u 1)]
    have hb := mul_le_mul ha (Real.abs_cos_le_one (u 0)) (abs_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h2 : |2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1| ≤ z 0 ^ 2 + z 1 ^ 2 := by
    have ha : |2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1| ≤ 2 * (|z 0| * |z 1|) := by
      rw [show 2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1 =
          2 * (Real.cos (u 1) * Real.sin (u 0)) * (z 0 * z 1) by ring,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcs : |Real.cos (u 1)| * |Real.sin (u 0)| ≤ 1 :=
        (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans
          (by norm_num)
      nlinarith [mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]
    nlinarith [sq_abs (z 0), sq_abs (z 1), sq_nonneg (|z 0| - |z 1|)]
  have h3 : |(1 - Real.cos (u 0)) * Real.sin (u 1) * z 1 ^ 2| ≤ 2 * z 1 ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (z 1))]
    have ha : |1 - Real.cos (u 0)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (u 0), Real.cos_le_one (u 0)]
    have hb := mul_le_mul ha (Real.abs_sin_le_one (u 1)) (abs_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have htri : |((2 * Real.pi ^ 2 + Real.sin (u 1)) * Real.cos (u 0) * z 0 ^ 2 +
      2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1) -
      (1 - Real.cos (u 0)) * Real.sin (u 1) * z 1 ^ 2| ≤
      |(2 * Real.pi ^ 2 + Real.sin (u 1)) * Real.cos (u 0) * z 0 ^ 2| +
      |2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1| +
      |(1 - Real.cos (u 0)) * Real.sin (u 1) * z 1 ^ 2| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [norm_sq_E2]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

lemma hessV_le (u z : E2) : hessV u z ≤ (2 * Real.pi ^ 2 + 2) * ‖z‖ ^ 2 := by
  simp only [hessV, norm_sq_E2]
  have h1 : (2 * Real.pi ^ 2 + Real.sin (u 1)) * Real.cos (u 0) ≤ 2 * Real.pi ^ 2 + 1 := by
    have ha : 0 ≤ 2 * Real.pi ^ 2 + Real.sin (u 1) := by
      nlinarith [Real.pi_gt_three, Real.neg_one_le_sin (u 1)]
    calc (2 * Real.pi ^ 2 + Real.sin (u 1)) * Real.cos (u 0)
        ≤ (2 * Real.pi ^ 2 + Real.sin (u 1)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) ha
      _ ≤ 2 * Real.pi ^ 2 + 1 := by linarith [Real.sin_le_one (u 1)]
  have h2 : 2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1 ≤ z 0 ^ 2 + z 1 ^ 2 := by
    have hcs : |Real.cos (u 1) * Real.sin (u 0)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hab : 2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1 ≤ 2 * (|z 0| * |z 1|) := by
      have := le_abs_self (2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1)
      rw [show 2 * Real.cos (u 1) * Real.sin (u 0) * z 0 * z 1 =
          2 * (Real.cos (u 1) * Real.sin (u 0)) * (z 0 * z 1) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      have hm := mul_le_mul_of_nonneg_right hcs (abs_nonneg (z 0 * z 1))
      rw [one_mul] at hm
      have h' : 2 * (Real.cos (u 1) * Real.sin (u 0)) * (z 0 * z 1) ≤ 2 * |z 0 * z 1| := by linarith
      rw [abs_mul] at h'; linarith
    nlinarith [sq_abs (z 0), sq_abs (z 1), sq_nonneg (|z 0| - |z 1|)]
  have h3 : -(1 - Real.cos (u 0)) * Real.sin (u 1) ≤ 2 := by
    have : |(1 - Real.cos (u 0)) * Real.sin (u 1)| ≤ 2 := by
      rw [abs_mul]
      have ha : |1 - Real.cos (u 0)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (u 0), Real.cos_le_one (u 0)]
      exact (mul_le_mul ha (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [(abs_le.1 this).1]
  have h1z := mul_le_mul_of_nonneg_right h1 (sq_nonneg (z 0))
  have h3z := mul_le_mul_of_nonneg_right h3 (sq_nonneg (z 1))
  have hpz : z 1 ^ 2 ≤ 2 * Real.pi ^ 2 * z 1 ^ 2 := by
    have h1le : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    simpa using mul_le_mul_of_nonneg_right h1le (sq_nonneg (z 1))
  linarith

noncomputable def potT : T2 → ℝ :=
  liftPeriodic potE fun u w h => by
    rcases h 0 with ⟨k0, hk0⟩; rcases h 1 with ⟨k1, hk1⟩
    have h0 : u 0 = w 0 + k0 * (2 * Real.pi) := by change u 0 - w 0 = _ at hk0; linarith
    have h1 : u 1 = w 1 + k1 * (2 * Real.pi) := by change u 1 - w 1 = _ at hk1; linarith
    simp only [potE, h0, h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma contMDiff_potT : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potT := contMDiff_T2_iff.2 contDiff_potE

noncomputable def L2 : ℝ → TangentBundle (𝓡 2) T2 → ℝ := fun _ z =>
  let ve : E2 := z.2
  (1 / 2 : ℝ) * inner ℝ ve ve - potT z.proj

lemma contMDiff_L2 :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, ℝ) ∞ (Function.uncurry L2) := by
  intro p
  have htb : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2).tangent) (𝓡 2).tangent ∞ Prod.snd p :=
    contMDiffAt_snd
  have hid : ContMDiffAt (𝓡 2).tangent (𝓡 2).tangent ∞ id p.2 := contMDiffAt_id
  have h1 : ContMDiffAt (𝓡 2).tangent (𝓡 2) ∞ (fun z : TangentBundle (𝓡 2) T2 => z.proj) p.2 :=
    (Bundle.contMDiffAt_totalSpace.1 hid).1
  have h2 : ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, E2) ∞
      (fun z : TangentBundle (𝓡 2) T2 => (z.2 : E2)) p.2 := by
    have ha := (Bundle.contMDiffAt_totalSpace.1 hid).2
    have hev : (fun q : TangentBundle (𝓡 2) T2 =>
        (trivializationAt E2 (TangentSpace (𝓡 2)) p.2.proj q).2) =ᶠ[nhds p.2]
        fun q => (q.2 : E2) := by
      filter_upwards [h1.continuousAt.preimage_mem_nhds
        ((chartAt E2 p.2.proj).open_source.mem_nhds (mem_chart_source E2 p.2.proj))] with q hq
      exact tangentTriv_T2_snd p.2.proj hq
    exact ha.congr_of_eventuallyEq hev.symm
  have h2' := h2.comp p htb
  have h1' := (contMDiff_potT p.2.proj).comp p (h1.comp p htb)
  have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle (𝓡 2) T2 => inner ℝ (show E2 from q.2.2) (show E2 from q.2.2)) p :=
    ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E2)).contDiff.contDiffAt.contMDiffAt).comp p
      (h2'.prodMk_space h2')
  exact ((contMDiffAt_const (c := (1 / 2 : ℝ))).mul hin).sub h1'

lemma action_eq (γ : Path2) :
    OMA.S_mo_419124.lagrangianAction 2 T2 flatMetric L2 γ =
      ∫ t in Set.Icc (0 : ℝ) 1, ((1 / 2 : ℝ) * ‖pvel γ t‖ ^ 2 - potE (liftPath γ t)) := by
  rw [OMA.S_mo_419124.lagrangianAction, intervalIntegral.integral_of_le zero_le_one,
    (int_Ioc_eq_Icc _ _ _)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  change (1 / 2 : ℝ) * inner ℝ (pvel γ t) (pvel γ t) - potT (γ.toFun t) = _
  rw [real_inner_self_eq_norm_sq, ← πT_liftPath γ ht]; rfl

noncomputable def firstVarVal (γ : Path2) (ξ : TPath2 γ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1,
    (inner ℝ (pvel γ t) (tcvel ξ t) - inner ℝ (gradV (liftPath γ t)) (tvec ξ t))

noncomputable def secondVarVal (γ : Path2) (ξ : TPath2 γ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, (‖tcvel ξ t‖ ^ 2 - hessV (liftPath γ t) (tvec ξ t))

lemma perturb_ftc (γ : Path2) (ξ : TPath2 γ) (r : ℝ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    (liftPath γ b + r • tvec ξ b) - (liftPath γ a + r • tvec ξ a) =
      ∫ t in a..b, (pvel γ t + r • tcvel ξ t) := by
  have h1 : IntervalIntegrable (pvel γ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((path_vel_integrable γ).mono_set fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)
  have h2 : IntervalIntegrable (tcvel ξ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (IntegrableOn.mono_set ((tpath_covVel_memLp ξ).integrable one_le_two) fun t ht =>
        ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)
  have h2r : IntervalIntegrable (fun t => r • tcvel ξ t) volume a b := h2.smul r
  rw [intervalIntegral.integral_add h1 h2r, intervalIntegral.integral_smul,
    ← liftPath_sub γ ha hb hab, ← tpath_ftc ξ ha hb hab, smul_sub]
  abel

noncomputable def mkPerturbPath (γ : Path2) (ξ : TPath2 γ) (r : ℝ) : Path2 :=
  mkBasedPath (fun t => liftPath γ t + r • tvec ξ t) (fun t => pvel γ t + r • tcvel ξ t)
    (by have h0 : tvec ξ 0 = 0 := ξ.vec_zero; simp [liftPath_zero, h0])
    (by have h1 : tvec ξ 1 = 0 := ξ.vec_one; simpa [h1] using liftPath_one_mem_lat2 γ)
    ((path_vel_memLp γ).add ((tpath_covVel_memLp ξ).const_smul r))
    (fun _ ha _ hb hab => perturb_ftc γ ξ r ha hb hab)

lemma mkPerturbPath_toFun (γ : Path2) (ξ : TPath2 γ) (r : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mkPerturbPath γ ξ r).toFun t = OMA.S_mo_419124.perturbCurve 2 T2 gM2 conn2 γ ξ r t := by
  change πT (liftPath γ t) + πT (r • tvec ξ t) = γ.toFun t + πT (r • tvec ξ t)
  rw [πT_liftPath γ ht]

lemma perturbPath_exists (γ : Path2) (ξ : TPath2 γ) :
    ∃ γr : ℝ → Path2, ∀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (γr r).toFun t = OMA.S_mo_419124.perturbCurve 2 T2 gM2 conn2 γ ξ r t :=
  ⟨mkPerturbPath γ ξ, fun r _ ht => mkPerturbPath_toFun γ ξ r ht⟩

lemma action_perturb_formula (γ : Path2) (ξ : TPath2 γ) (γr : ℝ → Path2)
    (hγr : ∀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (γr r).toFun t = OMA.S_mo_419124.perturbCurve 2 T2 gM2 conn2 γ ξ r t) (r : ℝ) :
    OMA.S_mo_419124.lagrangianAction 2 T2 flatMetric L2 (γr r) =
      (1 / 2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2) +
      r * (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (pvel γ t) (tcvel ξ t)) +
      (1 / 2 : ℝ) * r ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖tcvel ξ t‖ ^ 2) -
      ∫ t in Set.Icc (0 : ℝ) 1, potE (liftPath γ t + r • tvec ξ t) := by
  let p0 : Path2 := mkPerturbPath γ ξ r
  have hto : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γr r).toFun t = p0.toFun t := fun t ht =>
    (hγr r t ht).trans (mkPerturbPath_toFun γ ξ r ht).symm
  have hlift : ∀ t ∈ Set.Icc (0 : ℝ) 1, liftPath (γr r) t = liftPath γ t + r • tvec ξ t :=
    fun t ht => (liftPath_eq_of_toFun_eq hto t ht).trans (by
      have hf := (perturb_ftc γ ξ r ⟨le_rfl, zero_le_one⟩ ht ht.1).symm
      have h0 : tvec ξ 0 = 0 := ξ.vec_zero
      rw [liftPath_zero γ, h0, smul_zero, add_zero, sub_zero] at hf
      exact hf)
  have hvel := path_vel_ae_eq_of_toFun_eq hto
  rw [action_eq]
  have hcongr : ∫ t in Set.Icc (0 : ℝ) 1,
      ((1 / 2 : ℝ) * ‖pvel (γr r) t‖ ^ 2 - potE (liftPath (γr r) t)) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        (((1 / 2 : ℝ) * ‖pvel γ t‖ ^ 2 + r * inner ℝ (pvel γ t) (tcvel ξ t) +
          (1 / 2 : ℝ) * r ^ 2 * ‖tcvel ξ t‖ ^ 2) - potE (liftPath γ t + r • tvec ξ t)) := by
    refine integral_congr_ae ?_
    filter_upwards [hvel, ae_restrict_mem measurableSet_Icc] with t hvt ht
    rw [hvt, hlift t ht]; change (1 / 2 : ℝ) * ‖pvel γ t + r • tcvel ξ t‖ ^ 2 - _ = _
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  rw [hcongr]
  have hi1 : IntegrableOn (fun t => ‖pvel γ t‖ ^ 2) (Set.Icc 0 1) :=
    (memLp_two_iff_integrable_sq_norm (path_vel_memLp γ).1).1 (path_vel_memLp γ)
  have hi2 : IntegrableOn (fun t => inner ℝ (pvel γ t) (tcvel ξ t)) (Set.Icc 0 1) :=
    (path_vel_memLp γ) |> fun h_lp => memLp_inner h_lp (tpath_covVel_memLp ξ)
  have hi3 : IntegrableOn (fun t => ‖tcvel ξ t‖ ^ 2) (Set.Icc 0 1) :=
    (memLp_two_iff_integrable_sq_norm (tpath_covVel_memLp ξ).1).1 (tpath_covVel_memLp ξ)
  have hi4 : IntegrableOn (fun t => potE (liftPath γ t + r • tvec ξ t)) (Set.Icc 0 1) :=
    (contDiff_potE.continuous.comp_continuousOn
      ((liftPath_continuousOn γ).add ((tpath_vec_continuousOn ξ).const_smul r))).integrableOn_Icc
  have h12 : IntegrableOn (fun t => (1 / 2 : ℝ) * ‖pvel γ t‖ ^ 2 + r * inner ℝ (pvel γ t) (tcvel ξ t))
      (Set.Icc 0 1) := (hi1.const_mul (1 / 2)).add (hi2.const_mul r)
  have h123 : IntegrableOn (fun t => ((1 / 2 : ℝ) * ‖pvel γ t‖ ^ 2 + r * inner ℝ (pvel γ t) (tcvel ξ t)) +
      (1 / 2 : ℝ) * r ^ 2 * ‖tcvel ξ t‖ ^ 2) (Set.Icc 0 1) := h12.add (hi3.const_mul ((1 / 2) * r ^ 2))
  rw [integral_sub h123 hi4, integral_add h12 (hi3.const_mul ((1 / 2) * r ^ 2)),
    integral_add (hi1.const_mul (1 / 2)) (hi2.const_mul r),
    integral_const_mul, integral_const_mul, integral_const_mul]

lemma potE_int_hasDerivAt {u z : ℝ → E2}
    (hu : ContinuousOn u (Set.Icc 0 1)) (hz : ContinuousOn z (Set.Icc 0 1)) (r : ℝ) :
    HasDerivAt (fun ρ => ∫ t in Set.Icc (0 : ℝ) 1, potE (u t + ρ • z t))
      (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (gradV (u t + r • z t)) (z t)) r := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hz with ⟨M, hM⟩
  have hlin : ∀ ρ : ℝ, ContinuousOn (fun t => u t + ρ • z t) (Set.Icc 0 1) :=
    fun ρ => hu.add (hz.const_smul ρ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ : ℝ => 23 * max M 0) Filter.univ_mem
    (Eventually.of_forall fun ρ =>
      (contDiff_potE.continuous.comp_continuousOn (hlin ρ)).aestronglyMeasurable measurableSet_Icc)
    ((contDiff_potE.continuous.comp_continuousOn (hlin r)).integrableOn_Icc)
    (((contDiff_gradV.continuous.comp_continuousOn (hlin r)).inner hz).aestronglyMeasurable
      measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ρ _ => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_gradV_le _) ((hM t ht).trans (le_max_left _ _))
          (norm_nonneg _) (by norm_num)))
    (integrable_const (23 * max M 0))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ρ _ =>
      hasDerivAt_potE_line (u t) (z t) ρ)).2

lemma hessV_continuousOn {u z : ℝ → E2}
    (hu : ContinuousOn u (Set.Icc 0 1)) (hz : ContinuousOn z (Set.Icc 0 1)) :
    ContinuousOn (fun t => hessV (u t) (z t)) (Set.Icc 0 1) := by
  unfold hessV
  have h0 := (coordCLM 0).continuous.comp_continuousOn hu
  have h1 := (coordCLM 1).continuous.comp_continuousOn hu
  have hx0 := (coordCLM 0).continuous.comp_continuousOn hz
  have hx1 := (coordCLM 1).continuous.comp_continuousOn hz
  exact ((((continuousOn_const.add (Real.continuous_sin.comp_continuousOn h1)).mul
    (Real.continuous_cos.comp_continuousOn h0)).mul (hx0.pow 2)).add
    ((((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn h1)).mul
      (Real.continuous_sin.comp_continuousOn h0)).mul hx0).mul hx1)).sub
    (((continuousOn_const.sub (Real.continuous_cos.comp_continuousOn h0)).mul
      (Real.continuous_sin.comp_continuousOn h1)).mul (hx1.pow 2))

lemma gradV_int_hasDerivAt {u z : ℝ → E2}
    (hu : ContinuousOn u (Set.Icc 0 1)) (hz : ContinuousOn z (Set.Icc 0 1)) :
    HasDerivAt (fun ρ : ℝ => ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (gradV (u t + ρ • z t)) (z t))
      (∫ t in Set.Icc (0 : ℝ) 1, hessV (u t) (z t)) (0 : ℝ) := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hz with ⟨M, hM⟩
  have hlin : ∀ ρ : ℝ, ContinuousOn (fun t => u t + ρ • z t) (Set.Icc 0 1) :=
    fun ρ => hu.add (hz.const_smul ρ)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ : ℝ => 25 * (max M 0) ^ 2) Filter.univ_mem
    (Eventually.of_forall fun ρ =>
      (((contDiff_gradV.continuous.comp_continuousOn (hlin ρ)).inner hz).aestronglyMeasurable
        measurableSet_Icc))
    (((contDiff_gradV.continuous.comp_continuousOn (hlin 0)).inner hz).integrableOn_Icc)
    ((hessV_continuousOn (hlin 0) hz).aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ρ _ => by
      rw [Real.norm_eq_abs]
      refine (abs_hessV_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact (sq_le_sq₀ (norm_nonneg _) (le_max_right M 0)).2 ((hM t ht).trans (le_max_left _ _)))
    (integrable_const (25 * (max M 0) ^ 2) : Integrable _ μI)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ρ _ =>
      hasDerivAt_gradV_line (u t) (z t) ρ)).2
  simpa using h

lemma action_perturb_hasDerivAt (γ : Path2) (ξ : TPath2 γ) (γr : ℝ → Path2)
    (hγr : ∀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (γr r).toFun t = OMA.S_mo_419124.perturbCurve 2 T2 gM2 conn2 γ ξ r t) (r : ℝ) :
    HasDerivAt (fun ρ => OMA.S_mo_419124.lagrangianAction 2 T2 flatMetric L2 (γr ρ))
      ((∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (pvel γ t) (tcvel ξ t)) +
        r * (∫ t in Set.Icc (0 : ℝ) 1, ‖tcvel ξ t‖ ^ 2) -
        ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (gradV (liftPath γ t + r • tvec ξ t)) (tvec ξ t))
      r := by
  simp_rw [action_perturb_formula γ ξ γr hγr]
  have hdV := potE_int_hasDerivAt (liftPath_continuousOn γ) (tpath_vec_continuousOn ξ) r
  have h1 := (((hasDerivAt_id r).mul_const
    (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (pvel γ t) (tcvel ξ t))).const_add
    ((1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel γ t‖ ^ 2)).add
    (((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).mul_const
      (∫ t in Set.Icc (0 : ℝ) 1, ‖tcvel ξ t‖ ^ 2))
  refine (h1.sub hdV).congr_deriv ?_; push_cast; ring

lemma hasFirstVar_L2 (γ : Path2) (ξ : TPath2 γ) :
    OMA.S_mo_419124.HasFirstVar 2 T2 gM2 conn2 L2 γ ξ (firstVarVal γ ξ) := by
  intro γr hγr
  have h := action_perturb_hasDerivAt γ ξ γr hγr 0
  have hi1 : IntegrableOn (fun t => inner ℝ (pvel γ t) (tcvel ξ t)) (Set.Icc 0 1) :=
    (path_vel_memLp γ) |> fun h_lp => memLp_inner h_lp (tpath_covVel_memLp ξ)
  have hi2 : IntegrableOn (fun t => inner ℝ (gradV (liftPath γ t)) (tvec ξ t))
      (Set.Icc 0 1) :=
    ((contDiff_gradV.continuous.comp_continuousOn (liftPath_continuousOn γ)).inner
      (tpath_vec_continuousOn ξ)).integrableOn_Icc
  refine h.congr_deriv ?_
  unfold firstVarVal; rw [integral_sub hi1 hi2]; simp

lemma hasFirstVar_unique {γ : Path2} {ξ : TPath2 γ} {val : ℝ}
    (h : OMA.S_mo_419124.HasFirstVar 2 T2 gM2 conn2 L2 γ ξ val) :
    val = firstVarVal γ ξ := by
  rcases perturbPath_exists γ ξ with ⟨γr, hγr⟩
  exact (h γr hγr).unique (hasFirstVar_L2 γ ξ γr hγr)

lemma hasSecondVar_L2 (γ : Path2) (ξ : TPath2 γ) :
    OMA.S_mo_419124.HasSecondVar 2 T2 gM2 conn2 L2 γ ξ (secondVarVal γ ξ) := by
  intro γr hγr
  refine ⟨fun r => (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (pvel γ t) (tcvel ξ t)) +
      r * (∫ t in Set.Icc (0 : ℝ) 1, ‖tcvel ξ t‖ ^ 2) -
      ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (gradV (liftPath γ t + r • tvec ξ t)) (tvec ξ t),
    action_perturb_hasDerivAt γ ξ γr hγr, ?_⟩
  have hd2 := gradV_int_hasDerivAt (liftPath_continuousOn γ) (tpath_vec_continuousOn ξ)
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const
    (∫ t in Set.Icc (0 : ℝ) 1, ‖tcvel ξ t‖ ^ 2)).const_add
    (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (pvel γ t) (tcvel ξ t))
  have hi1 : IntegrableOn (fun t => ‖tcvel ξ t‖ ^ 2) (Set.Icc 0 1) :=
    (memLp_two_iff_integrable_sq_norm (tpath_covVel_memLp ξ).1).1 (tpath_covVel_memLp ξ)
  have hi2 : IntegrableOn (fun t => hessV (liftPath γ t) (tvec ξ t)) (Set.Icc 0 1) :=
    (hessV_continuousOn (liftPath_continuousOn γ) (tpath_vec_continuousOn ξ)).integrableOn_Icc
  refine (h1.sub hd2).congr_deriv ?_
  unfold secondVarVal; rw [integral_sub hi1 hi2]; simp

lemma hasSecondVar_unique {γ : Path2} {ξ : TPath2 γ} {val : ℝ}
    (h : OMA.S_mo_419124.HasSecondVar 2 T2 gM2 conn2 L2 γ ξ val) :
    val = secondVarVal γ ξ := by
  rcases perturbPath_exists γ ξ with ⟨γr, hγr⟩
  rcases h γr hγr with ⟨a1, ha1, hd1⟩
  rcases hasSecondVar_L2 γ ξ γr hγr with ⟨a2, ha2, hd2⟩
  have heq : a1 = a2 := funext fun r => (ha1 r).unique (ha2 r)
  rw [heq] at hd1; exact hd1.unique hd2

lemma actionDifferentiable_L2 :
    OMA.S_mo_419124.ActionDifferentiable 2 T2 gM2 conn2 0 0 L2 :=
  ⟨fun γ ξ => ⟨perturbPath_exists γ ξ, firstVarVal γ ξ, hasFirstVar_L2 γ ξ⟩,
    fun γ ξ => ⟨secondVarVal γ ξ, hasSecondVar_L2 γ ξ⟩⟩

/-! Green's operator `greenDeriv` on `[0, 1]`. -/

noncomputable def greenDeriv (h : ℝ → E2) (t : ℝ) : E2 :=
  -(∫ u in (0 : ℝ)..t, h u) + ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..s, h u

lemma greenDeriv_continuousOn {h : ℝ → E2} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (greenDeriv h) (Set.Icc 0 1) := by
  have hp : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, h u) (Set.Icc 0 1) := prim_contOn_Icc hh.integrableOn_Icc
  exact hp.neg.add continuousOn_const

lemma greenDeriv_integral_zero {h : ℝ → E2} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, greenDeriv h t = 0 := by
  have hp : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, h u) (Set.Icc 0 1) := prim_contOn_Icc hh.integrableOn_Icc
  have hpi : IntervalIntegrable (fun t => ∫ u in (0 : ℝ)..t, h u) volume 0 1 :=
    hp.intervalIntegrable_of_Icc zero_le_one
  have hpin : IntervalIntegrable (fun t => -∫ u in (0 : ℝ)..t, h u) volume 0 1 := hpi.neg
  unfold greenDeriv
  rw [intervalIntegral.integral_add hpin intervalIntegrable_const,
    intervalIntegral.integral_neg, intervalIntegral.integral_const]
  simp

lemma greenDeriv_ibp {h w w' : ℝ → E2} (hh : ContinuousOn h (Set.Icc 0 1))
    (hw' : MemLp w' 2 μI) (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hftc : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = ∫ u in (0 : ℝ)..t, w' u) :
    ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (greenDeriv h t) (w' t) =
      ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (h t) (w t) := by
  let P : ℝ → E2 := fun t => ∫ u in (0 : ℝ)..t, h u
  let C : E2 := ∫ s in (0 : ℝ)..1, P s
  have hPc : ContinuousOn P (Set.Icc 0 1) := by
    exact prim_contOn_Icc hh.integrableOn_Icc
  have hw'_i : IntegrableOn w' (Set.Icc 0 1) := hw'.integrable one_le_two
  have hh_i : IntegrableOn h (Set.Icc 0 1) := hh.integrableOn_Icc
  have hC0 : ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ C (w' t) = 0 :=
    ((flatInnerCLM C).integral_comp_comm hw'_i).trans (by
      rw [← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one,
        ← hftc 1 ⟨zero_le_one, le_rfl⟩, hw1, map_zero])
  have h1 : ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (greenDeriv h t) (w' t) =
      -(∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (P t) (w' t)) := by
    have hiP : IntegrableOn (fun t => inner ℝ (P t) (w' t)) (Set.Icc 0 1) :=
      ((contOn_memLp hPc)) |> fun h_lp => memLp_inner h_lp hw'
    have hiC : IntegrableOn (fun t => inner ℝ C (w' t)) (Set.Icc 0 1) :=
      (flatInnerCLM C).integrable_comp hw'_i
    have hsplit : (fun t => inner ℝ (greenDeriv h t) (w' t)) =
        fun t => -inner ℝ (P t) (w' t) + inner ℝ C (w' t) := by
      ext t; simp [greenDeriv, P, C, inner_add_left]
    have hiPn : IntegrableOn (fun t => -inner ℝ (P t) (w' t)) (Set.Icc 0 1) := hiP.neg
    rw [hsplit, integral_add hiPn hiC, integral_neg, hC0, add_zero]
  rw [h1]
  have hprod : Integrable (fun p : ℝ × ℝ => inner ℝ (h p.2) (w' p.1)) (μI.prod μI) :=
    (hw'_i.norm.mul_prod hh_i.norm).mono'
      ((hh_i.1.comp_snd).inner (hw'_i.1.comp_fst))
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ _)
  have htri : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have htot : ∫ p, inner ℝ (h p.2) (w' p.1) ∂(μI.prod μI) = 0 := by
    rw [integral_prod_symm _ hprod]
    have hs : ∀ u, ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (h u) (w' t) = 0 := fun u =>
      ((flatInnerCLM (h u)).integral_comp_comm hw'_i).trans (by
        rw [← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one,
          ← hftc 1 ⟨zero_le_one, le_rfl⟩, hw1, map_zero])
    simp [hs]
  have hadd := integral_add_compl htri hprod
  rw [htot] at hadd
  have hA : ∫ p in {p : ℝ × ℝ | p.2 ≤ p.1}, inner ℝ (h p.2) (w' p.1) ∂(μI.prod μI) =
      ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (P t) (w' t) := by
    rw [← integral_indicator htri, integral_prod _ (hprod.indicator htri)]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hsec : ∫ u in Set.Icc (0 : ℝ) 1,
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => inner ℝ (h p.2) (w' p.1)) (t, u) =
        ∫ u in Set.Ioc 0 t, inner ℝ (h u) (w' t) := by
      have hsubt : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
      rw [int_Ioc_eq_Icc _ _ _, ← Set.inter_eq_right.2 hsubt, ← setIntegral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      by_cases hut : u ≤ t <;> simp [hut, hu.1]
    have hsc : ∫ x in Set.Ioc (0 : ℝ) t, inner ℝ (h x) (w' t) =
        ∫ x in Set.Ioc (0 : ℝ) t, inner ℝ (w' t) (h x) :=
      setIntegral_congr_fun measurableSet_Ioc fun x _ => real_inner_comm (w' t) (h x)
    rw [hsec, hsc, real_inner_comm (w' t) (P t)]; dsimp only [P]
    rw [intervalIntegral.integral_of_le ht.1]
    have hhi_t : IntegrableOn h (Set.Ioc 0 t) :=
      hh_i.mono_set fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩
    exact (flatInnerCLM (w' t)).integral_comp_comm hhi_t
  have hB : ∫ p in {p : ℝ × ℝ | p.2 ≤ p.1}ᶜ, inner ℝ (h p.2) (w' p.1) ∂(μI.prod μI) =
      ∫ u in Set.Icc (0 : ℝ) 1, inner ℝ (h u) (w u) := by
    rw [← integral_indicator htri.compl, integral_prod_symm _ (hprod.indicator htri.compl)]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    have hsec : ∫ t in Set.Icc (0 : ℝ) 1,
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}ᶜ (fun p => inner ℝ (h p.2) (w' p.1)) (t, u) =
        ∫ t in Set.Ioc 0 u, inner ℝ (h u) (w' t) := by
      have hsubu : Set.Ioc (0 : ℝ) u ⊆ Set.Icc 0 1 := fun t ht => ⟨ht.1.le, ht.2.trans hu.2⟩
      rw [← Set.inter_eq_right.2 hsubu, ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [ae_iff.2 (show volume {t : ℝ | ¬ t ≠ (0 : ℝ)} = 0 by simp),
        ae_iff.2 (show volume {t : ℝ | ¬ t ≠ u} = 0 by simp)] with t ht0 htu ht
      by_cases htl : t < u
      · have h0t : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        simp [not_le.2 htl, h0t, htl.le]
      · have hut : u ≤ t := le_of_not_gt htl
        have hntu : ¬ t ≤ u := fun h => htu (le_antisymm h hut)
        simp [hut, hntu]
    rw [hsec, hftc u hu, intervalIntegral.integral_of_le hu.1]
    have hwi_u : IntegrableOn w' (Set.Ioc 0 u) :=
      hw'_i.mono_set fun t ht => ⟨ht.1.le, ht.2.trans hu.2⟩
    exact (flatInnerCLM (h u)).integral_comp_comm hwi_u
  rw [hA, hB] at hadd; have := hw0; linarith

lemma greenDeriv_primitive {h : ℝ → E2} (hh : ContinuousOn h (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ τ in (0 : ℝ)..t, greenDeriv h τ =
      ∫ r in Set.Icc (0 : ℝ) 1, (min t r - t * r) • h r := by
  let P : ℝ → E2 := fun τ => ∫ r in (0 : ℝ)..τ, h r
  have hh_i : IntegrableOn h (Set.Icc 0 1) := hh.integrableOn_Icc
  have hPc : ContinuousOn P (Set.Icc 0 1) := by
    exact prim_contOn_Icc hh_i
  have hfub : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ∫ τ in (0 : ℝ)..a, P τ = ∫ r in Set.Icc (0 : ℝ) 1, max 0 (a - r) • h r := fun a ha => by
    let μa := volume.restrict (Set.Icc (0 : ℝ) a)
    haveI : IsFiniteMeasure μa := ⟨by simp [μa]⟩
    have hprod : Integrable (fun p : ℝ × ℝ =>
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => h p.2) p) (μa.prod μI) :=
      ((integrable_const (1 : ℝ)).mul_prod hh_i.norm).mono'
        ((hh_i.1.comp_snd).indicator (isClosed_le continuous_snd continuous_fst).measurableSet)
        (ae_of_all _ fun p => by
          by_cases hp : p.2 ≤ p.1 <;> simp [hp])
    have hL := integral_prod _ hprod
    have hR := integral_prod_symm _ hprod
    have hLeq : ∫ τ in Set.Icc (0 : ℝ) a,
        (∫ r in Set.Icc (0 : ℝ) 1,
          Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => h p.2) (τ, r)) =
        ∫ τ in (0 : ℝ)..a, P τ := by
      rw [intervalIntegral.integral_of_le ha.1, (int_Ioc_eq_Icc _ _ _)]
      refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
      have hsubτ : Set.Icc (0 : ℝ) τ ⊆ Set.Icc 0 1 := fun r hr => ⟨hr.1, hr.2.trans (hτ.2.trans ha.2)⟩
      dsimp only [P]; rw [intervalIntegral.integral_of_le hτ.1, (int_Ioc_eq_Icc _ _ _),
        ← Set.inter_eq_right.2 hsubτ, ← setIntegral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      by_cases hrτ : r ≤ τ <;> simp [hrτ, hr.1]
    have hReq : ∫ r in Set.Icc (0 : ℝ) 1,
        (∫ τ in Set.Icc (0 : ℝ) a,
          Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => h p.2) (τ, r)) =
        ∫ r in Set.Icc (0 : ℝ) 1, max 0 (a - r) • h r := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      by_cases hra : r ≤ a
      · have hsec : ∫ τ in Set.Icc (0 : ℝ) a,
            Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => h p.2) (τ, r) =
            ∫ _ in Set.Icc r a, h r := by
          have hsubr : Set.Icc r a ⊆ Set.Icc 0 a := fun τ hτ => ⟨hr.1.trans hτ.1, hτ.2⟩
          rw [← Set.inter_eq_right.2 hsubr, ← setIntegral_indicator measurableSet_Icc]
          refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
          by_cases hrτ : r ≤ τ <;> simp [hrτ, hτ.2]
        rw [hsec, setIntegral_const, Real.volume_real_Icc_of_le hra, max_eq_right (sub_nonneg.2 hra)]
      · push Not at hra
        have hsec : ∀ τ ∈ Set.Icc (0 : ℝ) a,
            Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => h p.2) (τ, r) = 0 := fun τ hτ =>
          Set.indicator_of_notMem (s := {p : ℝ × ℝ | p.2 ≤ p.1}) (not_le.2 (hτ.2.trans_lt hra)) _
        rw [setIntegral_congr_fun measurableSet_Icc hsec, integral_zero,
          max_eq_left (sub_nonpos.2 hra.le), zero_smul]
    rw [← hLeq, ← hL, hR, hReq]
  unfold greenDeriv
  have hpi : IntervalIntegrable P volume 0 t :=
    (hPc.mono fun s hs => ⟨hs.1, hs.2.trans ht.2⟩).intervalIntegrable_of_Icc ht.1
  have hpin : IntervalIntegrable (fun τ => -P τ) volume 0 t := hpi.neg
  rw [intervalIntegral.integral_add hpin intervalIntegrable_const,
    intervalIntegral.integral_neg, intervalIntegral.integral_const, sub_zero,
    hfub t ht, hfub 1 ⟨zero_le_one, le_rfl⟩]
  have hi1 : IntegrableOn (fun r => max (0 : ℝ) (t - r) • h r) (Set.Icc 0 1) :=
    ((continuousOn_const.sup (continuousOn_const.sub continuousOn_id)).smul hh).integrableOn_Icc
  have hi2 : IntegrableOn (fun r => max (0 : ℝ) (1 - r) • h r) (Set.Icc 0 1) :=
    ((continuousOn_const.sup (continuousOn_const.sub continuousOn_id)).smul hh).integrableOn_Icc
  have hi1n : IntegrableOn (fun r => -(max (0 : ℝ) (t - r) • h r)) (Set.Icc 0 1) := hi1.neg
  have hi2t : IntegrableOn (fun r => t • (max (0 : ℝ) (1 - r) • h r)) (Set.Icc 0 1) := hi2.smul t
  rw [← integral_smul, ← integral_neg, ← integral_add hi1n hi2t]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  rw [← neg_smul, smul_smul, ← add_smul]; congr 1
  rw [max_eq_right (sub_nonneg.2 hr.2)]
  by_cases hrt : r ≤ t
  · rw [max_eq_right (sub_nonneg.2 hrt), min_eq_right hrt]; ring
  · push Not at hrt; rw [max_eq_left (sub_nonpos.2 hrt.le), min_eq_left hrt.le]; ring

lemma greenDeriv_l2_le {h : ℝ → E2} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ∫ t in Set.Icc (0 : ℝ) 1, ‖greenDeriv h t‖ ^ 2 ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖h t‖ ^ 2 := by
  let P : ℝ → E2 := fun t => ∫ u in (0 : ℝ)..t, h u
  let C : E2 := ∫ s in (0 : ℝ)..1, P s
  have hPc : ContinuousOn P (Set.Icc 0 1) := by
    exact prim_contOn_Icc hh.integrableOn_Icc
  have hproj : ∫ t in Set.Icc (0 : ℝ) 1, ‖greenDeriv h t‖ ^ 2 ≤
      ∫ t in Set.Icc (0 : ℝ) 1, ‖P t‖ ^ 2 := by
    have hgc : ContinuousOn (greenDeriv h) (Set.Icc 0 1) := greenDeriv_continuousOn hh
    have hid : ∀ t, ‖P t‖ ^ 2 = ‖greenDeriv h t‖ ^ 2 + ‖C‖ ^ 2 -
        2 * inner ℝ (greenDeriv h t) C := fun t => by
      have : P t = C - greenDeriv h t := by simp [greenDeriv, P, C]
      rw [this, norm_sub_sq_real, real_inner_comm C]; ring
    have hint0 : ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (greenDeriv h t) C = 0 := by
      have hgc' : ∫ x in Set.Icc (0 : ℝ) 1, inner ℝ (greenDeriv h x) C =
          ∫ x in Set.Icc (0 : ℝ) 1, inner ℝ C (greenDeriv h x) :=
        setIntegral_congr_fun measurableSet_Icc fun x _ => real_inner_comm C (greenDeriv h x)
      rw [hgc']
      exact ((flatInnerCLM C).integral_comp_comm hgc.integrableOn_Icc).trans (by
        rw [← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one,
          greenDeriv_integral_zero hh, map_zero])
    have heq : ∫ t in Set.Icc (0 : ℝ) 1, ‖P t‖ ^ 2 =
        (∫ t in Set.Icc (0 : ℝ) 1, ‖greenDeriv h t‖ ^ 2) + ‖C‖ ^ 2 := by
      simp_rw [hid]
      have h1 : IntegrableOn (fun t => ‖greenDeriv h t‖ ^ 2) (Set.Icc 0 1) :=
        (hgc.norm.pow 2).integrableOn_Icc
      have h2 : IntegrableOn (fun _ : ℝ => ‖C‖ ^ 2) (Set.Icc 0 1) := integrableOn_const (by simp)
      have h3 : IntegrableOn (fun t => inner ℝ (greenDeriv h t) C) (Set.Icc 0 1) :=
        (hgc.inner continuousOn_const).integrableOn_Icc
      have h12 : IntegrableOn (fun t => ‖greenDeriv h t‖ ^ 2 + ‖C‖ ^ 2) (Set.Icc 0 1) := h1.add h2
      rw [integral_sub h12 (h3.const_mul 2), integral_add h1 h2, integral_const_mul, hint0]
      simp
    linarith [sq_nonneg ‖C‖]
  refine hproj.trans ?_
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖P t‖ ^ 2 ≤ ∫ u in Set.Icc (0 : ℝ) 1, ‖h u‖ ^ 2 := by
    intro t ht
    have hm : MemLp h 2 μI := (contOn_memLp hh)
    have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩
    have h1 : ‖P t‖ ≤ ∫ u in Set.Icc (0 : ℝ) 1, ‖h u‖ := by
      dsimp only [P]; rw [intervalIntegral.integral_of_le ht.1]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hh.integrableOn_Icc.norm (ae_of_all _ fun _ => norm_nonneg _)
          hsub.eventuallyLE)
    have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := μI)
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun u => ‖h u‖) Real.HolderConjugate.two_two
      (memLp_const (1 : ℝ)) (by simpa using hm.norm)
    simp only [norm_one, one_mul, Real.norm_of_nonneg (norm_nonneg _)] at hmul
    have hR1 : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) = 1 := by simp [μI]
    have hR2 : (∫ u : ℝ, ‖h u‖ ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ u in Set.Icc (0 : ℝ) 1, ‖h u‖ ^ 2) := by
      rw [← Real.sqrt_eq_rpow]; congr 1
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by simp
    rw [hR1, hR2, one_mul] at hmul
    have hle := h1.trans hmul
    calc ‖P t‖ ^ 2 ≤ (Real.sqrt (∫ u in Set.Icc (0 : ℝ) 1, ‖h u‖ ^ 2)) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hle
      _ = ∫ u in Set.Icc (0 : ℝ) 1, ‖h u‖ ^ 2 :=
          Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
  have hc_int : IntegrableOn (fun _ : ℝ => ∫ u in Set.Icc (0 : ℝ) 1, ‖h u‖ ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.integrableOn_Icc
  have hint := setIntegral_mono_on (hPc.norm.pow 2).integrableOn_Icc hc_int measurableSet_Icc hpt
  rwa [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul] at hint

/-! Palais-Smale condition for `L2`. -/

lemma satisfiesPalaisSmale_L2 :
    OMA.S_mo_419124.SatisfiesPalaisSmale 2 T2 gM2 conn2 0 0 L2 := by
  intro γs B ε hB hε hgrad
  let Cvel : ℝ := 2 * (|B| + 4 * Real.pi ^ 2 + 2)
  have hCvel_nn : 0 ≤ Cvel := by positivity
  have hvel_bd : ∀ k, ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs k) t‖ ^ 2 ≤ Cvel := fun k => by
    have ha : OMA.S_mo_419124.lagrangianAction 2 T2 flatMetric L2 (γs k) ≤ B := (abs_le.1 (hB k)).2
    rw [action_eq (γs k)] at ha
    have hi1 : IntegrableOn (fun t => (1 / 2 : ℝ) * ‖pvel (γs k) t‖ ^ 2) (Set.Icc 0 1) :=
      ((memLp_two_iff_integrable_sq_norm (path_vel_memLp (γs k)).1).1
        (path_vel_memLp (γs k))).const_mul _
    have hi2 : IntegrableOn (fun t => potE (liftPath (γs k) t)) (Set.Icc 0 1) :=
      (contDiff_potE.continuous.comp_continuousOn (liftPath_continuousOn (γs k))).integrableOn_Icc
    rw [integral_sub hi1 hi2, integral_const_mul] at ha
    have hV : ∫ t in Set.Icc (0 : ℝ) 1, potE (liftPath (γs k) t) ≤ 4 * Real.pi ^ 2 + 2 := by
      have := setIntegral_mono_on hi2 (integrableOn_const (by simp)) measurableSet_Icc
        fun t _ => (potE_bounds _).2
      simpa using this
    linarith [le_abs_self B]
  -- Extract subsequence with constant winding vector `endk k = liftPath (γs k) 1 ∈ lat2`
  let endk : ℕ → E2 := fun k => liftPath (γs k) 1
  have hend_bd : ∀ k, ‖endk k‖ ≤ Real.sqrt Cvel := fun k => by
    have h := norm_liftPath_sub_le (γs k) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    rw [liftPath_zero (γs k), sub_zero, sub_zero, Real.sqrt_one, one_mul] at h
    exact h.trans (Real.sqrt_le_sqrt (hvel_bd k))
  have hend_fin : (Set.range endk).Finite := by
    have hsub : Set.range endk ⊆ (lat2 : Set E2) ∩ Metric.closedBall 0 (Real.sqrt Cvel) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨liftPath_one_mem_lat2 (γs k), by simpa using hend_bd k⟩
    refine Set.Finite.subset ?_ hsub
    refine ((isCompact_closedBall (0 : E2) (Real.sqrt Cvel)).inter_left
      isClosed_lat2').finite ?_
    refine ⟨discreteTopology_iff_isOpen_singleton.2 ?_⟩
    rintro ⟨u, hu, _⟩
    refine ⟨Metric.ball u (2 * Real.pi), Metric.isOpen_ball, Set.ext fun ⟨v, hv, _⟩ => ?_⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff, Subtype.ext_iff]
    refine ⟨fun h => sub_eq_zero.1 (lat2_eq_zero_of_abs_lt (lat2.sub_mem hv hu) fun i =>
      (abs_coord_le_norm (v - u) i).trans_lt h), fun h => by rw [h]; simp [Real.pi_pos]⟩
  haveI : Finite (Set.range endk) := hend_fin.to_subtype
  rcases Finite.exists_infinite_fiber (f := fun k : ℕ =>
      (⟨endk k, ⟨k, rfl⟩⟩ : Set.range endk)) with ⟨⟨m, hm⟩, hinf⟩
  have hinf' : {k : ℕ | endk k = m}.Infinite := by
    simpa [Set.preimage, Subtype.ext_iff] using Set.infinite_coe_iff.1 hinf
  let ψ1 : ℕ → ℕ := Nat.nth (fun k => endk k = m)
  have hψ1_mono : StrictMono ψ1 := Nat.nth_strictMono hinf'
  have hψ1_end : ∀ k, liftPath (γs (ψ1 k)) 1 = m := fun k => Nat.nth_mem_of_infinite hinf' k
  have hm_lat : m ∈ lat2 := hψ1_end 0 ▸ liftPath_one_mem_lat2 (γs (ψ1 0))
  -- Apply Arzelà-Ascoli to `k ↦ liftPath (γs (ψ1 k))` on `Icc 0 1`
  let I01 := Set.Icc (0 : ℝ) 1
  let zs : ℕ → I01 →ᵇ E2 := fun k => BoundedContinuousFunction.mkOfCompact
    ⟨fun t : I01 => liftPath (γs (ψ1 k)) t.1,
      (liftPath_continuousOn (γs (ψ1 k))).comp_continuous continuous_subtype_val fun t => t.2⟩
  have hzs_ball : ∀ (f : I01 →ᵇ E2) (t : I01), f ∈ Set.range zs →
      f t ∈ Metric.closedBall (0 : E2) (Real.sqrt Cvel) := by
    rintro _ t ⟨k, rfl⟩
    simp only [zs, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      Metric.mem_closedBall, dist_zero_right]
    have h := norm_liftPath_sub_le (γs (ψ1 k)) ⟨le_rfl, zero_le_one⟩ t.2 t.2.1
    rw [liftPath_zero (γs (ψ1 k)), sub_zero, sub_zero] at h
    have h1 : Real.sqrt t.1 ≤ 1 := by simpa using Real.sqrt_le_sqrt t.2.2
    exact h.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) h1).trans
      (Real.sqrt_le_sqrt (hvel_bd (ψ1 k))))
  have hzs_equi : Equicontinuous ((↑) : Set.range zs → I01 → E2) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    let δ : ℝ := (η / (Real.sqrt Cvel + 1)) ^ 2
    refine ⟨δ, by positivity, fun s hts ⟨_, k, rfl⟩ => ?_⟩
    simp only [zs, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, dist_eq_norm]
    have hbound : ‖liftPath (γs (ψ1 k)) t.1 - liftPath (γs (ψ1 k)) s.1‖ ≤
        Real.sqrt |t.1 - s.1| * Real.sqrt Cvel := by
      rcases le_total s.1 t.1 with hst | hts'
      · rw [abs_of_nonneg (sub_nonneg.2 hst)]
        exact (norm_liftPath_sub_le (γs (ψ1 k)) s.2 t.2 hst).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvel_bd (ψ1 k))) (Real.sqrt_nonneg _))
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.2 hts'), neg_sub]
        exact (norm_liftPath_sub_le (γs (ψ1 k)) t.2 s.2 hts').trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvel_bd (ψ1 k))) (Real.sqrt_nonneg _))
    have hdt : |t.1 - s.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hts
    have hsq : Real.sqrt |t.1 - s.1| < η / (Real.sqrt Cvel + 1) :=
      (Real.sqrt_lt_sqrt (abs_nonneg _) hdt).trans_eq (Real.sqrt_sq (by positivity))
    calc ‖liftPath (γs (ψ1 k)) t.1 - liftPath (γs (ψ1 k)) s.1‖
        ≤ Real.sqrt |t.1 - s.1| * (Real.sqrt Cvel + 1) :=
          hbound.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
      _ < η / (Real.sqrt Cvel + 1) * (Real.sqrt Cvel + 1) :=
          mul_lt_mul_of_pos_right hsq (by positivity)
      _ = η := div_mul_cancel₀ _ (by positivity)
  have hcomp := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : E2) (Real.sqrt Cvel)) (isCompact_closedBall _ _)
    (Set.range zs) hzs_ball hzs_equi
  rcases hcomp.isSeqCompact (fun k => subset_closure ⟨k, rfl⟩) with ⟨zlim, _, ψ2, hψ2_mono, hψ2⟩
  let φ : ℕ → ℕ := ψ1 ∘ ψ2
  have hφ_mono : StrictMono φ := hψ1_mono.comp hψ2_mono
  let z : ℝ → E2 := fun t => zlim ⟨max 0 (min 1 t), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩
  have hz_on : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), z t = zlim ⟨t, ht⟩ := fun t ht => by
    simp [z, min_eq_right ht.2, max_eq_right ht.1]
  have hz_cont : ContinuousOn z (Set.Icc 0 1) :=
    (zlim.continuous.comp (continuous_const.max (continuous_const.min continuous_id) |>.subtype_mk
      fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)).continuousOn
  have hz_unif : TendstoUniformlyOn (fun k t => liftPath (γs (φ k)) t) z atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendsto_nhds.1 hψ2 η hη] with k hk t ht
    rw [hz_on t ht, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)).trans_lt hk
  -- Construct limit velocity `v t = m + greenDeriv (gradV ∘ z) t`
  let wk : ℕ → ℝ → E2 := fun k => greenDeriv (fun t => gradV (liftPath (γs (φ k)) t))
  let w : ℝ → E2 := greenDeriv (fun t => gradV (z t))
  let v : ℝ → E2 := fun t => m + w t
  let zstar : ℝ → E2 := fun t => ∫ τ in (0 : ℝ)..t, v τ
  have hwc : ContinuousOn w (Set.Icc 0 1) :=
    greenDeriv_continuousOn (contDiff_gradV.continuous.comp_continuousOn hz_cont)
  have hvc : ContinuousOn v (Set.Icc 0 1) := continuousOn_const.add hwc
  have hzstar_one : zstar 1 = m := by
    simp only [zstar, v]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hwc.intervalIntegrable_of_Icc zero_le_one), show ∫ x in (0 : ℝ)..1, w x = 0 from greenDeriv_integral_zero
      (contDiff_gradV.continuous.comp_continuousOn hz_cont), intervalIntegral.integral_const]
    simp
  let γ : Path2 := mkBasedPath zstar v (by simp [zstar]) (hzstar_one ▸ hm_lat)
    ((contOn_memLp hvc)) (fun a ha b hb hab => by
      have h1 : IntervalIntegrable v volume 0 a :=
        (hvc.mono fun t ht => ⟨ht.1, ht.2.trans ha.2⟩).intervalIntegrable_of_Icc ha.1
      have h2 : IntervalIntegrable v volume a b :=
        (hvc.mono fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).intervalIntegrable_of_Icc hab
      simp [zstar, ← intervalIntegral.integral_add_adjacent_intervals h1 h2])
  -- Show `‖pvel (γs (φ k)) - (m + wk k)‖_{L²} ≤ ε (φ k)`
  have hdiff_wk : ∀ k,
      ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs (φ k)) t - (m + wk k t)‖ ^ 2 ≤ |ε (φ k)| ^ 2 := by
    intro k
    let dk : ℝ → E2 := fun t => pvel (γs (φ k)) t - (m + wk k t)
    let Dk : ℝ → E2 := fun t => ∫ τ in (0 : ℝ)..t, dk τ
    have hwkc : ContinuousOn (wk k) (Set.Icc 0 1) := greenDeriv_continuousOn
      (contDiff_gradV.continuous.comp_continuousOn (liftPath_continuousOn (γs (φ k))))
    have hdk_lp : MemLp dk 2 μI :=
      (path_vel_memLp (γs (φ k))).sub ((contOn_memLp (continuousOn_const.add hwkc)))
    have hDk1 : Dk 1 = 0 := by
      simp only [Dk, dk]
      have h1 : IntervalIntegrable (pvel (γs (φ k))) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
          ((path_vel_integrable (γs (φ k))).mono_set Set.Ioc_subset_Icc_self)
      have h2 : IntervalIntegrable (fun t => m + wk k t) volume 0 1 :=
        (continuousOn_const.add hwkc).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_add intervalIntegrable_const
          (hwkc.intervalIntegrable_of_Icc zero_le_one),
        show ∫ x in (0 : ℝ)..1, wk k x = 0 from greenDeriv_integral_zero
          (contDiff_gradV.continuous.comp_continuousOn (liftPath_continuousOn (γs (φ k)))),
        intervalIntegral.integral_const]
      have hlf : ∫ τ in (0 : ℝ)..1, pvel (γs (φ k)) τ = m := hψ1_end (ψ2 k)
      simp [hlf]
    let ξk : TPath2 (γs (φ k)) := mkTPath (γs (φ k)) Dk dk (by simp [Dk]) hDk1 hdk_lp
      (fun a ha b hb hab => by
        have hdi := hdk_lp.integrable one_le_two
        have h1 : IntervalIntegrable dk volume 0 a :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).2
            (IntegrableOn.mono_set hdi fun t ht => ⟨ht.1.le, ht.2.trans ha.2⟩)
        have h2 : IntervalIntegrable dk volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
            (IntegrableOn.mono_set hdi fun t ht => ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)
        simp [Dk, ← intervalIntegral.integral_add_adjacent_intervals h1 h2])
    have hfv : firstVarVal (γs (φ k)) ξk = ∫ t in Set.Icc (0 : ℝ) 1, ‖dk t‖ ^ 2 := by
      unfold firstVarVal
      have hibp := greenDeriv_ibp
        (contDiff_gradV.continuous.comp_continuousOn (liftPath_continuousOn (γs (φ k))))
        hdk_lp (by simp [Dk]) hDk1 (fun _ _ => rfl)
      change ∫ t in Set.Icc (0 : ℝ) 1,
        (inner ℝ (pvel (γs (φ k)) t) (dk t) -
          inner ℝ (gradV (liftPath (γs (φ k)) t)) (Dk t)) = _
      have hi1 := (path_vel_memLp (γs (φ k))) |> fun h_lp => memLp_inner h_lp hdk_lp
      have hi2 : IntegrableOn (fun t => inner ℝ (gradV (liftPath (γs (φ k)) t)) (Dk t)) (Set.Icc 0 1) :=
        ((contDiff_gradV.continuous.comp_continuousOn
          (liftPath_continuousOn (γs (φ k)))).inner (tpath_vec_continuousOn ξk)).integrableOn_Icc
      have hiw := ((contOn_memLp hwkc)) |> fun h_lp => memLp_inner h_lp hdk_lp
      have him : IntegrableOn (fun t => inner ℝ m (dk t)) (Set.Icc 0 1) :=
        (flatInnerCLM m).integrable_comp (hdk_lp.integrable one_le_two)
      have hm0 : ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ m (dk t) = 0 :=
        ((flatInnerCLM m).integral_comp_comm (hdk_lp.integrable one_le_two)).trans (by
          rw [← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one]
          change inner ℝ m (Dk 1) = 0; simp [hDk1])
      have hibp' : ∫ a in Set.Icc (0 : ℝ) 1, inner ℝ (gradV (liftPath (γs (φ k)) a)) (Dk a) =
          ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (wk k t) (dk t) := hibp.symm
      have hmw : IntegrableOn (fun t => inner ℝ m (dk t) + inner ℝ (wk k t) (dk t)) (Set.Icc 0 1) :=
        him.add hiw
      rw [integral_sub hi1 hi2, hibp', show (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (wk k t) (dk t)) =
        (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ m (dk t)) +
          ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (wk k t) (dk t) by rw [hm0, zero_add],
        ← integral_add him hiw, ← integral_sub hi1 hmw]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [← inner_add_left, ← inner_sub_left]; exact real_inner_self_eq_norm_sq (dk t)
    have hbd := hgrad (φ k) ξk (firstVarVal (γs (φ k)) ξk) (hasFirstVar_L2 _ _)
    have hh1 : OMA.S_mo_419124.h1Inner 2 T2 gM2.toRiemannianMetric conn2 (γs (φ k)) ξk ξk =
        ∫ t in Set.Icc (0 : ℝ) 1, ‖tcvel ξk t‖ ^ 2 := h1Inner_self_eq ξk
    rw [hfv, hh1] at hbd
    change |∫ t in Set.Icc (0 : ℝ) 1, ‖dk t‖ ^ 2| ≤
      ε (φ k) * Real.sqrt (∫ t in Set.Icc (0 : ℝ) 1, ‖dk t‖ ^ 2) at hbd
    set S := Real.sqrt (∫ t in Set.Icc (0 : ℝ) 1, ‖dk t‖ ^ 2)
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hS2 : S ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, ‖dk t‖ ^ 2 :=
      Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
    rw [← hS2, abs_of_nonneg (sq_nonneg S)] at hbd
    have hbd' : S ^ 2 ≤ |ε (φ k)| * S :=
      hbd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hS0)
    by_cases hSz : S = 0
    · rw [← hS2, hSz, zero_pow two_ne_zero]; exact sq_nonneg _
    · have hSp : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
      have hSle : S ≤ |ε (φ k)| := le_of_mul_le_mul_right (by simpa [sq] using hbd') hSp
      rw [← hS2]; exact (sq_le_sq₀ hS0 (abs_nonneg _)).2 hSle
  -- Show `‖wk k - w‖_{L²} → 0`
  have hwk_conv : Tendsto (fun k => ∫ t in Set.Icc (0 : ℝ) 1, ‖wk k t - w t‖ ^ 2)
      atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    let δ : ℝ := Real.sqrt η / 26
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hz_unif δ (by positivity)] with k hk
    have hnn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖wk k t - w t‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hlin : ∀ t ∈ Set.Icc (0 : ℝ) 1, wk k t - w t =
        greenDeriv (fun s => gradV (liftPath (γs (φ k)) s) - gradV (z s)) t := fun t ht => by
      have hc1 : ContinuousOn (fun s => gradV (liftPath (γs (φ k)) s)) (Set.Icc 0 1) :=
        contDiff_gradV.continuous.comp_continuousOn (liftPath_continuousOn (γs (φ k)))
      have hc2 : ContinuousOn (fun s => gradV (z s)) (Set.Icc 0 1) :=
        contDiff_gradV.continuous.comp_continuousOn hz_cont
      have hp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ∫ u in (0 : ℝ)..s, (gradV (liftPath (γs (φ k)) u) - gradV (z u)) =
          (∫ u in (0 : ℝ)..s, gradV (liftPath (γs (φ k)) u)) -
            ∫ u in (0 : ℝ)..s, gradV (z u) := fun s hs =>
        intervalIntegral.integral_sub
          ((hc1.mono fun u hu => ⟨hu.1, hu.2.trans hs.2⟩).intervalIntegrable_of_Icc hs.1)
          ((hc2.mono fun u hu => ⟨hu.1, hu.2.trans hs.2⟩).intervalIntegrable_of_Icc hs.1)
      have hpc : ∀ (g : ℝ → E2), ContinuousOn g (Set.Icc 0 1) →
          IntervalIntegrable (fun s => ∫ u in (0 : ℝ)..s, g u) volume 0 1 := fun g hg => by
        have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) g) :=
          (integrable_indicator_iff measurableSet_Icc).2 hg.integrableOn_Icc
        exact ((intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).continuousOn.congr
          fun s hs => by
            rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
            exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
              (Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hu.1.le, hu.2.trans hs.2⟩ _).symm).intervalIntegrable_of_Icc
          zero_le_one
      simp only [wk, w, greenDeriv, hp t ht]
      have h1 : ∫ s in (0 : ℝ)..1,
          ∫ u in (0 : ℝ)..s, (gradV (liftPath (γs (φ k)) u) - gradV (z u)) =
          (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..s, gradV (liftPath (γs (φ k)) u)) -
            ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..s, gradV (z u) := by
        rw [intervalIntegral.integral_congr fun s hs =>
          hp s (by rwa [Set.uIcc_of_le zero_le_one] at hs),
          intervalIntegral.integral_sub (hpc _ hc1) (hpc _ hc2)]
      rw [h1]; abel
    have hc_sub : ContinuousOn (fun s => gradV (liftPath (γs (φ k)) s) - gradV (z s))
        (Set.Icc 0 1) :=
      (contDiff_gradV.continuous.comp_continuousOn (liftPath_continuousOn (γs (φ k)))).sub
        (contDiff_gradV.continuous.comp_continuousOn hz_cont)
    have hle1 : ∫ t in Set.Icc (0 : ℝ) 1, ‖wk k t - w t‖ ^ 2 ≤
        ∫ t in Set.Icc (0 : ℝ) 1, ‖gradV (liftPath (γs (φ k)) t) - gradV (z t)‖ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hlin t ht]]
      exact greenDeriv_l2_le hc_sub
    have hle2 : ∫ t in Set.Icc (0 : ℝ) 1,
        ‖gradV (liftPath (γs (φ k)) t) - gradV (z t)‖ ^ 2 ≤ (25 * δ) ^ 2 := by
      have hcd_int : IntegrableOn (fun _ : ℝ => (25 * δ) ^ 2) (Set.Icc 0 1) :=
        continuousOn_const.integrableOn_Icc
      have := setIntegral_mono_on (hc_sub.norm.pow 2).integrableOn_Icc
        hcd_int measurableSet_Icc fun t ht => by
          have hd : ‖liftPath (γs (φ k)) t - z t‖ ≤ δ := by
            rw [← dist_eq_norm, dist_comm]; exact (hk t ht).le
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
            ((norm_gradV_sub_le _ _).trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
      simpa using this
    have hlt : (25 * δ) ^ 2 < η := by
      simp only [δ]
      have : (25 * (Real.sqrt η / 26)) ^ 2 = (625 / 676) * (Real.sqrt η) ^ 2 := by ring
      rw [this, Real.sq_sqrt hη.le]; linarith
    exact (hle1.trans hle2).trans_lt hlt
  have hvel_conv : Tendsto (fun k => ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs (φ k)) t - pvel γ t‖ ^ 2)
      atTop (nhds 0) := by
    have hε2 : Tendsto (fun k => 2 * |ε (φ k)| ^ 2 +
        2 * ∫ t in Set.Icc (0 : ℝ) 1, ‖wk k t - w t‖ ^ 2) atTop (nhds 0) := by
      have h1 := (((hε.comp hφ_mono.tendsto_atTop).abs.pow 2).const_mul 2)
      have h2 := hwk_conv.const_mul 2
      simpa using h1.add h2
    refine squeeze_zero (fun _ => setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
      (fun k => ?_) hε2
    have hwkc : ContinuousOn (wk k) (Set.Icc 0 1) := greenDeriv_continuousOn
      (contDiff_gradV.continuous.comp_continuousOn (liftPath_continuousOn (γs (φ k))))
    have hi1 : IntegrableOn (fun t => ‖pvel (γs (φ k)) t - (m + wk k t)‖ ^ 2) (Set.Icc 0 1) := by
      have hm := (path_vel_memLp (γs (φ k))).sub
        (contOn_memLp ((continuousOn_const : ContinuousOn (fun _ : ℝ => m) (Set.Icc 0 1)).add hwkc))
      exact (memLp_two_iff_integrable_sq_norm hm.1).1 hm
    have hi2 : IntegrableOn (fun t => ‖wk k t - w t‖ ^ 2) (Set.Icc 0 1) :=
      ((hwkc.sub hwc).norm.pow 2).integrableOn_Icc
    have hil : IntegrableOn (fun t => ‖pvel (γs (φ k)) t - pvel γ t‖ ^ 2) (Set.Icc 0 1) := by
      have hm := (path_vel_memLp (γs (φ k))).sub (path_vel_memLp γ)
      exact (memLp_two_iff_integrable_sq_norm hm.1).1 hm
    have hint := setIntegral_mono_on hil ((hi1.const_mul 2).add (hi2.const_mul 2))
      measurableSet_Icc fun t _ => by
        have hsp : pvel (γs (φ k)) t - pvel γ t =
            (pvel (γs (φ k)) t - (m + wk k t)) + (wk k t - w t) := by
          change pvel (γs (φ k)) t - (m + w t) = _; abel
        rw [hsp]
        set a := ‖pvel (γs (φ k)) t - (m + wk k t)‖
        set b := ‖wk k t - w t‖
        have htr : ‖(pvel (γs (φ k)) t - (m + wk k t)) + (wk k t - w t)‖ ≤ a + b :=
          norm_add_le _ _
        have hab := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 htr
        change _ ≤ 2 * a ^ 2 + 2 * b ^ 2
        nlinarith [sq_nonneg (a - b)]
    have h2a := integral_add (hi1.const_mul 2) (hi2.const_mul 2)
    have h21 := integral_const_mul (μ := μI) (2 : ℝ) (fun t => ‖pvel (γs (φ k)) t - (m + wk k t)‖ ^ 2)
    have h22 := integral_const_mul (μ := μI) (2 : ℝ) (fun t => ‖wk k t - w t‖ ^ 2)
    have hint : (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs (φ k)) t - pvel γ t‖ ^ 2) ≤
        2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (γs (φ k)) t - (m + wk k t)‖ ^ 2) +
        2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖wk k t - w t‖ ^ 2) :=
      hint.trans_eq (h2a.trans (congrArg₂ (· + ·) h21 h22))
    linarith [hdiff_wk k]
  have hlunif : TendstoUniformlyOn (fun k t => liftPath (γs (φ k)) t) (liftPath γ)
      atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendsto_nhds.1 hvel_conv (η ^ 2) (by positivity)] with k hk t ht
    rw [dist_eq_norm, norm_sub_rev]
    have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    have heq : liftPath (γs (φ k)) t - liftPath γ t =
        ∫ s in Set.Ioc 0 t, (pvel (γs (φ k)) s - pvel γ s) := by
      simp only [liftPath, intervalIntegral.integral_of_le ht.1]
      exact (integral_sub ((path_vel_integrable (γs (φ k))).mono_set hsub)
        ((path_vel_integrable γ).mono_set hsub)).symm
    rw [heq]
    have hdm := (path_vel_memLp (γs (φ k))).sub (path_vel_memLp γ)
    have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := μI)
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => ‖pvel (γs (φ k)) s - pvel γ s‖)
      Real.HolderConjugate.two_two (memLp_const 1) (by simpa using hdm.norm)
    simp only [norm_one, one_mul, Real.norm_of_nonneg (norm_nonneg _)] at hmul
    have hR1 : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) = 1 := by simp [μI]
    have hR2 : (∫ s : ℝ, ‖pvel (γs (φ k)) s - pvel γ s‖ ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ s in Set.Icc (0 : ℝ) 1, ‖pvel (γs (φ k)) s - pvel γ s‖ ^ 2) := by
      rw [← Real.sqrt_eq_rpow]; congr 1
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by simp
    rw [hR1, hR2, one_mul] at hmul
    have hk' : ∫ s in Set.Icc (0 : ℝ) 1, ‖pvel (γs (φ k)) s - pvel γ s‖ ^ 2 < η ^ 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ =>
        sq_nonneg _)] using hk
    exact ((norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_set (hdm.integrable one_le_two).norm
        (ae_of_all _ fun _ => norm_nonneg _) hsub.eventuallyLE).trans hmul)).trans_lt
      ((Real.sqrt_lt_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
        hk').trans_eq (Real.sqrt_sq hη.le))
  exact ⟨φ, γ, hφ_mono, convergesH1_of_lifts hlunif hvel_conv⟩

/-! Second-mode Wirtinger inequality and finite Morse indices. -/

lemma scalar_ibp_trig {g f : ℝ → ℝ} (hg : MemLp g 2 μI)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = ∫ u in (0 : ℝ)..t, g u) (hf1 : f 1 = 0) (n : ℤ) :
    ∫ t in (0 : ℝ)..1, g t * Real.cos (Real.pi * n * t) =
      (Real.pi * n) * ∫ t in (0 : ℝ)..1, f t * Real.sin (Real.pi * n * t) := by
  have hgi : IntegrableOn g (Set.Icc 0 1) := hg.integrable one_le_two
  let c : ℝ → ℝ := fun u => Real.pi * n * Real.sin (Real.pi * n * u)
  have hprod : Integrable (fun p : ℝ × ℝ => g p.1 * c p.2) (μI.prod μI) :=
    (hgi.norm.mul_prod ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.norm)).mono'
      (hgi.1.comp_fst.mul ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousOn.aestronglyMeasurable
        measurableSet_Icc).comp_snd)
      (ae_of_all _ fun q => by change ‖g q.1 * c q.2‖ ≤ ‖g q.1‖ * ‖c q.2‖; simp [abs_mul])
  have htri : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    (isClosed_le continuous_fst continuous_snd).measurableSet
  have hL := integral_prod _ (hprod.indicator htri)
  have hR := integral_prod_symm _ (hprod.indicator htri)
  have hLeq : ∫ t in Set.Icc (0 : ℝ) 1,
      (∫ u in Set.Icc (0 : ℝ) 1, Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
        (fun p => g p.1 * c p.2) (t, u)) =
      ∫ t in Set.Icc (0 : ℝ) 1, g t * (Real.cos (Real.pi * n * t) - Real.cos (Real.pi * n)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hsec : ∫ u in Set.Icc (0 : ℝ) 1,
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p => g p.1 * c p.2) (t, u) =
        g t * ∫ u in t..1, c u := by
      have hsubt : Set.Icc t 1 ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨ht.1.trans hu.1, hu.2⟩
      rw [intervalIntegral.integral_of_le ht.2, (int_Ioc_eq_Icc _ _ _),
        ← integral_const_mul, ← Set.inter_eq_right.2 hsubt, ← setIntegral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      by_cases htu : t ≤ u <;> simp [htu, hu.2]
    have hcos : ∫ u in t..1, c u = Real.cos (Real.pi * n * t) - Real.cos (Real.pi * n) := by
      have hd : ∀ u, HasDerivAt (fun s => -Real.cos (Real.pi * n * s)) (c u) u := fun u => by
        have h1 : HasDerivAt (fun s => Real.pi * n * s) (Real.pi * n) u := by
          simpa using (hasDerivAt_id u).const_mul (Real.pi * (n : ℝ))
        exact h1.cos.neg.congr_deriv (by simp only [c]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).intervalIntegrable t 1)]
      simp; ring
    rw [hsec, hcos]
  have hReq : ∫ u in Set.Icc (0 : ℝ) 1,
      (∫ t in Set.Icc (0 : ℝ) 1, Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
        (fun p => g p.1 * c p.2) (t, u)) =
      (Real.pi * n) * ∫ u in Set.Icc (0 : ℝ) 1, f u * Real.sin (Real.pi * n * u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    have hsec : ∫ t in Set.Icc (0 : ℝ) 1,
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p => g p.1 * c p.2) (t, u) =
        (∫ t in Set.Icc (0 : ℝ) u, g t) * c u := by
      have hsubu : Set.Icc (0 : ℝ) u ⊆ Set.Icc 0 1 := fun t ht => ⟨ht.1, ht.2.trans hu.2⟩
      rw [← integral_mul_const, ← Set.inter_eq_right.2 hsubu, ← setIntegral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      by_cases htu : t ≤ u <;> simp [htu, ht.1]
    rw [hsec, ← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le hu.1, ← hf u hu]
    simp [c]; ring
  have hconst0 : ∫ t in Set.Icc (0 : ℝ) 1, g t * Real.cos (Real.pi * n) = 0 := by
    rw [integral_mul_const, ← int_Ioc_eq_Icc _ _ _,
      ← intervalIntegral.integral_of_le zero_le_one, ← hf 1 ⟨zero_le_one, le_rfl⟩, hf1, zero_mul]
  have hgc_i : IntegrableOn (fun t => g t * Real.cos (Real.pi * n * t)) (Set.Icc 0 1) :=
    hgi.norm.mono'
      (hgi.1.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn.aestronglyMeasurable measurableSet_Icc))
      (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => by
        simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  rw [intervalIntegral.integral_of_le zero_le_one, (int_Ioc_eq_Icc _ _ _),
    intervalIntegral.integral_of_le zero_le_one, (int_Ioc_eq_Icc _ _ _), ← hReq, ← hR, hL,
    hLeq]
  simp_rw [mul_sub]
  rw [integral_sub hgc_i (hgi.mul_const _), hconst0, sub_zero]

lemma wirtinger_second {g f : ℝ → ℝ} (hg : MemLp g 2 μI)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = ∫ u in (0 : ℝ)..t, g u) (hf1 : f 1 = 0)
    (horth : ∫ t in (0 : ℝ)..1, f t * Real.sin (Real.pi * t) = 0) :
    4 * Real.pi ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2 := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hfc : ContinuousOn f (Set.Icc 0 1) := by
    have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) g) :=
      (integrable_indicator_iff measurableSet_Icc).2 (hg.integrable one_le_two)
    refine (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).continuousOn.congr
      fun t ht => ?_
    dsimp only; rw [hf t ht, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
      (Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hu.1.le, hu.2.trans ht.2⟩ _).symm
  have hf0 : f 0 = 0 := by simp [hf 0 ⟨le_rfl, zero_le_one⟩]
  let F : ℝ → ℂ := fun t => if 0 ≤ t then (f t : ℂ) else -(f (-t) : ℂ)
  let G : ℝ → ℂ := fun t => if 0 ≤ t then (g t : ℂ) else (g (-t) : ℂ)
  have hFc : ContinuousOn F (Set.Icc (-1) 1) := by
    have hcl1 : closure {a : ℝ | 0 ≤ a} = Set.Ici 0 := isClosed_Ici.closure_eq
    have hcl2 : closure {a : ℝ | ¬ 0 ≤ a} = Set.Iic 0 := by
      rw [show {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 by ext x; simp, closure_Iio]
    refine ContinuousOn.if (fun t ht => ?_)
      (Complex.continuous_ofReal.comp_continuousOn
        (hfc.mono fun t ht => ⟨by have h := ht.2; rwa [hcl1] at h, ht.1.2⟩))
      ((Complex.continuous_ofReal.comp_continuousOn
        (hfc.comp continuous_neg.continuousOn fun t ht => by
          have h : t ≤ 0 := by have h' := ht.2; rwa [hcl2] at h'
          exact ⟨by linarith, by linarith [ht.1.1]⟩)).neg)
    have h1 : 0 ≤ t := by have h := frontier_subset_closure ht.2; rwa [hcl1] at h
    have h2 : t ≤ 0 := by
      have h := ht.2.2; rw [show interior {x : ℝ | 0 ≤ x} = Set.Ioi 0 from interior_Ici] at h
      exact not_lt.1 h
    have ht0 : t = 0 := le_antisymm h2 h1
    subst ht0; simp [hf0]
  have hFL2 : MemLp F 2 (volume.restrict (Set.Ioc (-1) 1)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hFc with ⟨M, hM⟩
    exact MemLp.of_bound ((hFc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      M (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hM t (Set.Ioc_subset_Icc_self ht))
  have hGL2 : MemLp G 2 (volume.restrict (Set.Ioc (-1) 1)) := by
    have hpos : MemLp G 2 (volume.restrict (Set.Ioc 0 1)) :=
      (memLp_mono (ContinuousLinearMap.comp_memLp' Complex.ofRealCLM hg) Set.Ioc_subset_Icc_self).ae_eq
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by simp [G, ht.1.le])
    have hneg : MemLp G 2 (volume.restrict (Set.Ioc (-1) 0)) := by
      have hgc : MemLp (fun t : ℝ => (g t : ℂ)) 2 μI :=
        ContinuousLinearMap.comp_memLp' Complex.ofRealCLM hg
      have hmp : MeasurePreserving Neg.neg (volume.restrict (Set.Icc (-1 : ℝ) 0)) μI := by
        refine ⟨measurable_neg, Measure.ext fun s hs => ?_⟩
        rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (hs.preimage measurable_neg),
          Measure.restrict_apply hs]
        have hpre : Neg.neg ⁻¹' s ∩ Set.Icc (-1 : ℝ) 0 = Neg.neg ⁻¹' (s ∩ Set.Icc 0 1) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
        have hvn := congrArg (fun ν : Measure ℝ => ν (s ∩ Set.Icc 0 1))
          (Measure.map_neg_eq_self (volume : Measure ℝ))
        rw [Measure.map_apply measurable_neg (hs.inter measurableSet_Icc)] at hvn
        exact hpre ▸ hvn
      have h1 : MemLp (fun t : ℝ => (g (-t) : ℂ)) 2 (volume.restrict (Set.Ioc (-1) 0)) :=
        (hgc.comp_measurePreserving (μ := volume.restrict (Set.Icc (-1 : ℝ) 0)) hmp).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      exact h1.ae_eq (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        by_cases h0 : t = 0
        · subst h0; simp [G]
        · have hlt0 : ¬ 0 ≤ t := not_le.2 (lt_of_le_of_ne ht.2 h0)
          simp [G, hlt0])
    have hpos_i := (memLp_two_iff_integrable_sq_norm hpos.1).1 hpos
    have hneg_i := (memLp_two_iff_integrable_sq_norm hneg.1).1 hneg
    have hunion : Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1) 0 ∪ Set.Ioc 0 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hGm : AEStronglyMeasurable G (volume.restrict (Set.Ioc (-1) 1)) := by
      have hm1 : AEStronglyMeasurable (Set.indicator (Set.Ioc (-1 : ℝ) 0) G) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 hneg.1
      have hm2 : AEStronglyMeasurable (Set.indicator (Set.Ioc (0 : ℝ) 1) G) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 hpos.1
      refine (hm1.add hm2).restrict.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
      dsimp only [Pi.add_apply]
      by_cases h0 : 0 < t
      · rw [Set.indicator_of_notMem (s := Set.Ioc (-1 : ℝ) 0) (fun h => not_lt.2 h.2 h0),
          Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) 1) ⟨h0, ht.2⟩, zero_add]
      · rw [Set.indicator_of_mem (s := Set.Ioc (-1 : ℝ) 0) ⟨ht.1, le_of_not_gt h0⟩,
          Set.indicator_of_notMem (s := Set.Ioc (0 : ℝ) 1) (fun h => h0 h.1), add_zero]
    refine (memLp_two_iff_integrable_sq_norm hGm).2 ?_
    rw [hunion]; exact IntegrableOn.union hneg_i hpos_i
  have hsumF := hasSum_sq_fourierCoeffOn hlt hFL2
  have hsumG := hasSum_sq_fourierCoeffOn hlt hGL2
  have hfnorm : ∀ (n : ℤ) (x : ℝ), ‖fourier (-n) (x : AddCircle ((1 : ℝ) - (-1)))‖ = 1 :=
    fun n x => by
      rw [fourier_coe_apply, show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑((1 : ℝ) - (-1)) =
        ↑(-(Real.pi * n * x)) * Complex.I by push_cast; norm_num; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hfour : ∀ (n : ℤ) (x : ℝ),
      fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) =
        Complex.cos (Real.pi * n * x) - Complex.sin (Real.pi * n * x) * Complex.I := fun n x => by
    rw [fourier_coe_apply, show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑((1 : ℝ) - (-1)) =
      ↑(-(Real.pi * n * x)) * Complex.I by push_cast; norm_num; ring, Complex.exp_mul_I]
    push_cast; simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
  have hcoeffF : ∀ n : ℤ, fourierCoeffOn hlt F n =
      -((∫ t in (0 : ℝ)..1, f t * Real.sin (Real.pi * n * t) : ℝ) : ℂ) * Complex.I := fun n => by
    rw [fourierCoeffOn_eq_integral]
    have h12 : ((1 : ℝ) / ((1 : ℝ) - (-1))) = (1 / 2 : ℝ) := by norm_num
    rw [h12]
    have hFf : ContinuousOn (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • F x)
        (Set.Icc (-1) 1) :=
      (((fourier (-n)).continuous.comp
        (AddCircle.continuous_mk' ((1 : ℝ) - (-1)))).continuousOn).smul hFc
    have hFf1 : IntervalIntegrable (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • F x)
        volume (-1) 0 :=
      (hFf.mono fun _ hx => ⟨hx.1, by linarith [hx.2]⟩).intervalIntegrable_of_Icc (by norm_num)
    have hFf2 : IntervalIntegrable (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • F x)
        volume 0 1 :=
      (hFf.mono fun _ hx => ⟨by linarith [hx.1], hx.2⟩).intervalIntegrable_of_Icc zero_le_one
    have hsp := intervalIntegral.integral_add_adjacent_intervals hFf1 hFf2
    rw [← hsp]
    have hneg_eq : (∫ x in (-1 : ℝ)..0,
        fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • F x) =
        ∫ t in (0 : ℝ)..1,
          -(fourier (-n) ((-t : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (f t : ℂ)) := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun x => fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • F x) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hsub
      rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have : ¬ 0 ≤ -t := by linarith [ht.1]
      simp [F, this]
    have hpos_eq : (∫ x in (0 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • F x) =
        ∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle ((1 : ℝ) - (-1))) • (f t : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht; simp [F, ht.1]
    have hiF1 : IntervalIntegrable
        (fun t : ℝ => -(fourier (-n) ((-t : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (f t : ℂ))) volume 0 1 :=
      ((((((fourier (-n)).continuous.comp (AddCircle.continuous_mk' ((1 : ℝ) - (-1)))).comp
        continuous_neg).continuousOn).smul
        (Complex.continuous_ofReal.comp_continuousOn hfc)).intervalIntegrable_of_Icc zero_le_one).neg
    have hiF2 : IntervalIntegrable
        (fun t : ℝ => fourier (-n) (t : AddCircle ((1 : ℝ) - (-1))) • (f t : ℂ)) volume 0 1 :=
      (((((fourier (-n)).continuous.comp (AddCircle.continuous_mk' ((1 : ℝ) - (-1)))).continuousOn).smul
        (Complex.continuous_ofReal.comp_continuousOn hfc)).intervalIntegrable_of_Icc zero_le_one)
    rw [hneg_eq, hpos_eq, ← intervalIntegral.integral_add hiF1 hiF2]
    have hcomb : (∫ t in (0 : ℝ)..1,
        (-(fourier (-n) ((-t : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (f t : ℂ)) +
          fourier (-n) (t : AddCircle ((1 : ℝ) - (-1))) • (f t : ℂ))) =
        (-(2 : ℂ) * Complex.I) * ∫ t in (0 : ℝ)..1, ((f t * Real.sin (Real.pi * n * t) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [smul_eq_mul, hfour]
      rw [show (↑Real.pi : ℂ) * ↑n * ↑(-t) = -(↑Real.pi * ↑n * ↑t) by push_cast; ring,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_sin]
      push_cast; ring
    rw [hcomb, intervalIntegral.integral_ofReal, Complex.real_smul]
    push_cast; ring
  have hcoeffG : ∀ n : ℤ, fourierCoeffOn hlt G n =
      ((∫ t in (0 : ℝ)..1, g t * Real.cos (Real.pi * n * t) : ℝ) : ℂ) := fun n => by
    rw [fourierCoeffOn_eq_integral]
    rw [show ((1 : ℝ) / ((1 : ℝ) - (-1))) = (1 / 2 : ℝ) by norm_num]
    have hfc_cont : Continuous (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - (-1)))) :=
      (fourier (-n)).continuous.comp (AddCircle.continuous_mk' ((1 : ℝ) - (-1)))
    have hgi_full : IntegrableOn
        (fun x : ℝ => fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • G x) (Set.Ioc (-1) 1) := by
      have hg1 := hGL2.integrable one_le_two
      refine hg1.norm.mono' (hfc_cont.aestronglyMeasurable.smul hg1.1)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ => by
          rw [norm_smul, hfnorm, one_mul])
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (a := (-1 : ℝ)) (b := 0) (c := 1)
      (f := fun x => fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • G x)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
        (hgi_full.mono_set fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
        (hgi_full.mono_set fun x hx => ⟨by linarith [hx.1], hx.2⟩))
    rw [← hsp]
    have hgi : IntegrableOn g (Set.Icc 0 1) := hg.integrable one_le_two
    have hneg_eq : (∫ x in (-1 : ℝ)..0,
        fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • G x) =
        ∫ t in (0 : ℝ)..1, fourier (-n) ((-t : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (g t : ℂ) := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun x => fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • G x) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hsub
      rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have : ¬ 0 ≤ -t := by linarith [ht.1]
      simp [G, this]
    have hpos_eq : (∫ x in (0 : ℝ)..1,
        fourier (-n) (x : AddCircle ((1 : ℝ) - (-1))) • G x) =
        ∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle ((1 : ℝ) - (-1))) • (g t : ℂ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [G, ht.1.le]
    have hiA : IntervalIntegrable
        (fun t => fourier (-n) ((-t : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (g t : ℂ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        ((hgi.mono_set Set.Ioc_subset_Icc_self).norm.mono'
          (((((fourier (-n)).continuous.comp (AddCircle.continuous_mk' ((1 : ℝ) - (-1)))).comp
            continuous_neg).aestronglyMeasurable).smul
            (Complex.ofRealCLM.integrable_comp (hgi.mono_set Set.Ioc_subset_Icc_self)).1)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => by
            rw [norm_smul, hfnorm, one_mul, Complex.norm_real]))
    have hiB : IntervalIntegrable
        (fun t => fourier (-n) (t : AddCircle ((1 : ℝ) - (-1))) • (g t : ℂ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        ((hgi.mono_set Set.Ioc_subset_Icc_self).norm.mono'
          ((((fourier (-n)).continuous.comp (AddCircle.continuous_mk' ((1 : ℝ) - (-1)))).aestronglyMeasurable).smul
            (Complex.ofRealCLM.integrable_comp (hgi.mono_set Set.Ioc_subset_Icc_self)).1)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => by
            rw [norm_smul, hfnorm, one_mul, Complex.norm_real]))
    rw [hneg_eq, hpos_eq, ← intervalIntegral.integral_add hiA hiB]
    have hcomb : (∫ t in (0 : ℝ)..1,
        (fourier (-n) ((-t : ℝ) : AddCircle ((1 : ℝ) - (-1))) • (g t : ℂ) +
          fourier (-n) (t : AddCircle ((1 : ℝ) - (-1))) • (g t : ℂ))) =
        (2 : ℂ) * ∫ t in (0 : ℝ)..1, ((g t * Real.cos (Real.pi * n * t) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [smul_eq_mul, hfour]
      rw [show (↑Real.pi : ℂ) * ↑n * ↑(-t) = -(↑Real.pi * ↑n * ↑t) by push_cast; ring,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_cos]
      push_cast; ring
    rw [hcomb, intervalIntegral.integral_ofReal, Complex.real_smul]
    push_cast; ring
  have hterm : ∀ n : ℤ,
      4 * Real.pi ^ 2 * ‖fourierCoeffOn hlt F n‖ ^ 2 ≤ ‖fourierCoeffOn hlt G n‖ ^ 2 := fun n => by
    rw [hcoeffF n, hcoeffG n, scalar_ibp_trig hg hf hf1 n]
    simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, mul_pow, sq_abs]
    by_cases hn0 : n = 0
    · subst hn0; simp
    by_cases hn1 : n = 1
    · subst hn1; simp [horth]
    by_cases hnm1 : n = -1
    · subst hnm1
      have hz0 : ∫ t in (0 : ℝ)..1, f t * Real.sin (Real.pi * ((-1 : ℤ) : ℝ) * t) = 0 := by
        have heq : (fun t => f t * Real.sin (Real.pi * ((-1 : ℤ) : ℝ) * t)) =
            fun t => -(f t * Real.sin (Real.pi * t)) := by
          ext t; push_cast
          rw [show Real.pi * (-1) * t = -(Real.pi * t) by ring, Real.sin_neg]; ring
        rw [heq, intervalIntegral.integral_neg, horth, neg_zero]
      rw [hz0]; simp
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have habs : (2 : ℤ) ≤ |n| := by
        rcases le_or_gt 0 n with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      have hr : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast habs
      have hsq := (sq_le_sq₀ (by norm_num) (abs_nonneg (n : ℝ))).2 hr
      rw [sq_abs] at hsq; linarith
    have h4 : 4 * Real.pi ^ 2 ≤ Real.pi ^ 2 * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg Real.pi]
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have hintF : ((1 : ℝ) - (-1))⁻¹ • ∫ x in (-1 : ℝ)..1, ‖F x‖ ^ 2 =
      ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by
    have hFn1 : IntervalIntegrable (fun x : ℝ => ‖F x‖ ^ 2) volume (-1) 0 :=
      ((hFc.norm.pow 2).mono fun _ hx => ⟨hx.1, by linarith [hx.2]⟩).intervalIntegrable_of_Icc
        (by norm_num)
    have hFn2 : IntervalIntegrable (fun x : ℝ => ‖F x‖ ^ 2) volume 0 1 :=
      ((hFc.norm.pow 2).mono fun _ hx => ⟨by linarith [hx.1], hx.2⟩).intervalIntegrable_of_Icc
        zero_le_one
    have hsp := intervalIntegral.integral_add_adjacent_intervals hFn1 hFn2
    rw [← hsp]
    have h1 : ∫ x in (-1 : ℝ)..0, ‖F x‖ ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by
      have hsub := intervalIntegral.integral_comp_neg (f := fun x => ‖F x‖ ^ 2) (a := 0) (b := 1)
      simp only [neg_zero] at hsub
      rw [← hsub, intervalIntegral.integral_of_le zero_le_one, ← int_Ioc_eq_Icc _ _ _]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have : ¬ 0 ≤ -t := by linarith [ht.1]
      simp [F, this]
    have h2 : ∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← int_Ioc_eq_Icc _ _ _]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [F, ht.1.le]
    rw [h1, h2, smul_eq_mul]; norm_num; ring
  have hintG : ((1 : ℝ) - (-1))⁻¹ • ∫ x in (-1 : ℝ)..1, ‖G x‖ ^ 2 =
      ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2 := by
    have hG2 : IntegrableOn (fun x => ‖G x‖ ^ 2) (Set.Ioc (-1) 1) :=
      (memLp_two_iff_integrable_sq_norm hGL2.1).1 hGL2
    have hsp := intervalIntegral.integral_add_adjacent_intervals (a := (-1 : ℝ)) (b := 0) (c := 1)
      (f := fun x => ‖G x‖ ^ 2)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
        (hG2.mono_set fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
        (hG2.mono_set fun x hx => ⟨by linarith [hx.1], hx.2⟩))
    rw [← hsp]
    have h1 : ∫ x in (-1 : ℝ)..0, ‖G x‖ ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2 := by
      have hsub := intervalIntegral.integral_comp_neg (f := fun x => ‖G x‖ ^ 2) (a := 0) (b := 1)
      simp only [neg_zero] at hsub
      rw [← hsub, intervalIntegral.integral_of_le zero_le_one, ← int_Ioc_eq_Icc _ _ _]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have : ¬ 0 ≤ -t := by linarith [ht.1]
      simp [G, this]
    have h2 : ∫ x in (0 : ℝ)..1, ‖G x‖ ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← int_Ioc_eq_Icc _ _ _]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [G, ht.1.le]
    rw [h1, h2, smul_eq_mul]; norm_num; ring
  rw [hintF] at hsumF; rw [hintG] at hsumG
  exact hasSum_le hterm (hsumF.mul_left (4 * Real.pi ^ 2)) hsumG

lemma hasFiniteMorseIndices_L2 :
    OMA.S_mo_419124.HasFiniteMorseIndices 2 T2 gM2 conn2 0 0 L2 := by
  intro q _
  refine ⟨2, fun m ξ hlin hneg => ?_⟩
  by_contra hm; push Not at hm
  let Φ : (Fin m → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun c j =>
        ∑ i : Fin m, c i * ∫ t in (0 : ℝ)..1, tvec (ξ i) t j * Real.sin (Real.pi * t)
      map_add' := fun c d => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hker : ∃ c : Fin m → ℝ, c ≠ 0 ∧ Φ c = 0 := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective Φ :=
      (injective_iff_map_eq_zero Φ).2 fun c hc => by_contra fun hne => hall c hne hc
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rcases hker with ⟨c, hcne, hc0⟩
  let w : ℝ → E2 := fun t => ∑ i, c i • tvec (ξ i) t
  let w' : ℝ → E2 := fun t => ∑ i, c i • tcvel (ξ i) t
  have hw'_lp : MemLp w' 2 μI :=
    memLp_finset_sum Finset.univ fun i _ => (tpath_covVel_memLp (ξ i)).const_smul (c i)
  let ζ : TPath2 q := mkTPath q w w'
    (by have h0 : ∀ i, tvec (ξ i) 0 = 0 := fun i => (ξ i).vec_zero; simp [w, h0])
    (by have h1 : ∀ i, tvec (ξ i) 1 = 0 := fun i => (ξ i).vec_one; simp [w, h1]) hw'_lp
    (fun a ha b hb hab => by
      have hi : ∀ i : Fin m, IntervalIntegrable (fun t => c i • tcvel (ξ i) t) volume a b :=
        fun i => ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
          (IntegrableOn.mono_set ((tpath_covVel_memLp (ξ i)).integrable one_le_two) fun t ht =>
            ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩)).smul (c i)
      change (∑ i, c i • tvec (ξ i) b) - (∑ i, c i • tvec (ξ i) a) =
        ∫ t in a..b, ∑ i, c i • tcvel (ξ i) t
      rw [intervalIntegral.integral_finset_sum fun i _ => hi i, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_sub, tpath_ftc (ξ i) ha hb hab, intervalIntegral.integral_smul])
  have hlt0 : secondVarVal q ζ < 0 :=
    hneg c hcne ζ (fun _ => rfl) (fun _ => rfl) (secondVarVal q ζ) (hasSecondVar_L2 q ζ)
  have hwirt : ∀ j : Fin 2,
      4 * Real.pi ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, (tvec ζ t j) ^ 2) ≤
        ∫ t in Set.Icc (0 : ℝ) 1, (tcvel ζ t j) ^ 2 := fun j => by
    refine wirtinger_second (ContinuousLinearMap.comp_memLp' (coordCLM j) hw'_lp)
      (fun t ht => by
        have h := tpath_vec_eq_integral ζ ht
        have hcomm := (coordCLM j).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
            (IntegrableOn.mono_set (hw'_lp.integrable one_le_two) fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩))
        exact (congrArg (coordCLM j) h).trans hcomm.symm)
      (by have h1 : tvec ζ 1 = 0 := ζ.vec_one; simp [h1]) ?_
    have h0 := congrFun hc0 j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    have heq : (fun t => tvec ζ t j * Real.sin (Real.pi * t)) =
        fun t => ∑ i : Fin m, c i * (tvec (ξ i) t j * Real.sin (Real.pi * t)) := by
      ext t; change (∑ i, c i • tvec (ξ i) t) j * _ = _
      simp [Finset.sum_mul, mul_assoc]
    have hfi : ∀ i : Fin m, IntervalIntegrable
        (fun t => c i * (tvec (ξ i) t j * Real.sin (Real.pi * t))) volume 0 1 := fun i =>
      ((((coordCLM j).continuous.comp_continuousOn (tpath_vec_continuousOn (ξ i))).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).const_mul
        (c i)).intervalIntegrable_of_Icc zero_le_one
    rw [heq, intervalIntegral.integral_finset_sum fun i _ => hfi i]
    simpa [intervalIntegral.integral_const_mul] using h0
  have hwirt_tot : 4 * Real.pi ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖tvec ζ t‖ ^ 2) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, ‖tcvel ζ t‖ ^ 2 := by
    have hv0 : IntegrableOn (fun t => (tvec ζ t 0) ^ 2) (Set.Icc 0 1) :=
      (((coordCLM 0).continuous.comp_continuousOn (tpath_vec_continuousOn ζ)).pow 2).integrableOn_Icc
    have hv1 : IntegrableOn (fun t => (tvec ζ t 1) ^ 2) (Set.Icc 0 1) :=
      (((coordCLM 1).continuous.comp_continuousOn (tpath_vec_continuousOn ζ)).pow 2).integrableOn_Icc
    have hd0 : IntegrableOn (fun t => (tcvel ζ t 0) ^ 2) (Set.Icc 0 1) :=
      ((memLp_two_iff_integrable_sq_norm (ContinuousLinearMap.comp_memLp' (coordCLM 0) hw'_lp).1).1
        (ContinuousLinearMap.comp_memLp' (coordCLM 0) hw'_lp)).congr
        (ae_of_all _ fun t => by change ‖w' t 0‖ ^ 2 = (tcvel ζ t 0) ^ 2; rw [Real.norm_eq_abs, sq_abs]; rfl)
    have hd1 : IntegrableOn (fun t => (tcvel ζ t 1) ^ 2) (Set.Icc 0 1) :=
      ((memLp_two_iff_integrable_sq_norm (ContinuousLinearMap.comp_memLp' (coordCLM 1) hw'_lp).1).1
        (ContinuousLinearMap.comp_memLp' (coordCLM 1) hw'_lp)).congr
        (ae_of_all _ fun t => by change ‖w' t 1‖ ^ 2 = (tcvel ζ t 1) ^ 2; rw [Real.norm_eq_abs, sq_abs]; rfl)
    simp_rw [norm_sq_E2]
    rw [integral_add hv0 hv1, integral_add hd0 hd1]
    linarith [hwirt 0, hwirt 1]
  have hhess : ∫ t in Set.Icc (0 : ℝ) 1, hessV (liftPath q t) (tvec ζ t) ≤
      (2 * Real.pi ^ 2 + 2) * ∫ t in Set.Icc (0 : ℝ) 1, ‖tvec ζ t‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_
      (((tpath_vec_continuousOn ζ).norm.pow 2).integrableOn_Icc.const_mul _)
      measurableSet_Icc fun t _ => hessV_le _ _
    have hc : ContinuousOn (fun t => hessV (liftPath q t) (tvec ζ t)) (Set.Icc 0 1) := by
      unfold hessV
      have h0 := (coordCLM 0).continuous.comp_continuousOn (liftPath_continuousOn q)
      have h1 := (coordCLM 1).continuous.comp_continuousOn (liftPath_continuousOn q)
      have hx0 := (coordCLM 0).continuous.comp_continuousOn (tpath_vec_continuousOn ζ)
      have hx1 := (coordCLM 1).continuous.comp_continuousOn (tpath_vec_continuousOn ζ)
      exact ((((continuousOn_const.add (Real.continuous_sin.comp_continuousOn h1)).mul
        (Real.continuous_cos.comp_continuousOn h0)).mul (hx0.pow 2)).add
        ((((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn h1)).mul
          (Real.continuous_sin.comp_continuousOn h0)).mul hx0).mul hx1)).sub
        (((continuousOn_const.sub (Real.continuous_cos.comp_continuousOn h0)).mul
          (Real.continuous_sin.comp_continuousOn h1)).mul (hx1.pow 2))
    exact hc.integrableOn_Icc
  have hge0 : 0 ≤ secondVarVal q ζ := by
    unfold secondVarVal
    have hi1 : IntegrableOn (fun t => ‖tcvel ζ t‖ ^ 2) (Set.Icc 0 1) :=
      (memLp_two_iff_integrable_sq_norm hw'_lp.1).1 hw'_lp
    have hi2 : IntegrableOn (fun t => hessV (liftPath q t) (tvec ζ t)) (Set.Icc 0 1) := by
      have hc : ContinuousOn (fun t => hessV (liftPath q t) (tvec ζ t)) (Set.Icc 0 1) := by
        unfold hessV
        have h0 := (coordCLM 0).continuous.comp_continuousOn (liftPath_continuousOn q)
        have h1 := (coordCLM 1).continuous.comp_continuousOn (liftPath_continuousOn q)
        have hx0 := (coordCLM 0).continuous.comp_continuousOn (tpath_vec_continuousOn ζ)
        have hx1 := (coordCLM 1).continuous.comp_continuousOn (tpath_vec_continuousOn ζ)
        exact ((((continuousOn_const.add (Real.continuous_sin.comp_continuousOn h1)).mul
          (Real.continuous_cos.comp_continuousOn h0)).mul (hx0.pow 2)).add
          ((((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn h1)).mul
            (Real.continuous_sin.comp_continuousOn h0)).mul hx0).mul hx1)).sub
          (((continuousOn_const.sub (Real.continuous_cos.comp_continuousOn h0)).mul
            (Real.continuous_sin.comp_continuousOn h1)).mul (hx1.pow 2))
      exact hc.integrableOn_Icc
    rw [integral_sub hi1 hi2]
    have hnn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖tvec ζ t‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hcoef : 2 * Real.pi ^ 2 + 2 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    linarith [mul_le_mul_of_nonneg_right hcoef hnn]
  linarith

lemma isMorseLagrangian_L2 :
    OMA.S_mo_419124.IsMorseLagrangian 2 T2 gM2 conn2 0 0 L2 := by
  refine ⟨contMDiff_L2, ⟨1 / 2, by norm_num, 4 * Real.pi ^ 2 + 2, fun t x v => ?_⟩,
    actionDifferentiable_L2, satisfiesPalaisSmale_L2, hasFiniteMorseIndices_L2⟩
  rcases πT_surjective x with ⟨u, rfl⟩
  let ve : E2 := v
  change (1 / 2 : ℝ) * inner ℝ ve ve - (4 * Real.pi ^ 2 + 2) ≤
    (1 / 2 : ℝ) * inner ℝ ve ve - potE u
  linarith [(potE_bounds u).2]

noncomputable def qZero : Path2 :=
  mkBasedPath (fun _ => 0) (fun _ => 0) rfl (lat2.zero_mem) (memLp_const 0)
    (fun _ _ _ _ _ => by simp)

lemma liftPath_qZero (t : ℝ) : liftPath qZero t = 0 := by
  change ∫ _ in (0 : ℝ)..t, (0 : E2) = 0; simp

lemma isCriticalPath_qZero :
    OMA.S_mo_419124.IsCriticalPath 2 T2 gM2 conn2 L2 qZero := by
  intro ξ
  have h0 : firstVarVal qZero ξ = 0 := by
    unfold firstVarVal
    have hgv0 : gradV 0 = 0 := ext_E2 (by simp [gradV]) (by simp [gradV])
    have hpv : ∀ t, pvel qZero t = 0 := fun _ => rfl
    simp [hpv, liftPath_qZero, hgv0]
  exact h0 ▸ hasFirstVar_L2 qZero ξ

/-! ### Section 5. Negative gradient flow on `D₀` and the unstable tangent vector at `qZero` -/

abbrev L2E : Type := Lp E2 2 μI

lemma lp_int (g : L2E) : IntegrableOn (g : ℝ → E2) (Set.Icc 0 1) :=
  (Lp.memLp g).integrable one_le_two

lemma lp_mean_add (g₁ g₂ : L2E) :
    ∫ t, ((g₁ + g₂ : L2E) : ℝ → E2) t ∂μI =
      (∫ t, (g₁ : ℝ → E2) t ∂μI) + ∫ t, (g₂ : ℝ → E2) t ∂μI :=
  (integral_congr_ae (Lp.coeFn_add g₁ g₂)).trans (integral_add (lp_int g₁) (lp_int g₂))

noncomputable def meanCLM : L2E →L[ℝ] E2 where
  toFun g := ∫ t, (g : ℝ → E2) t ∂μI
  map_add' := lp_mean_add
  map_smul' r g := (integral_congr_ae (Lp.coeFn_smul r g)).trans (integral_smul r (g : ℝ → E2))
  cont := by
    refine AddMonoidHomClass.continuous_of_bound
      (AddMonoidHom.mk' (fun g : L2E => ∫ t, (g : ℝ → E2) t ∂μI) lp_mean_add) 1 fun g => ?_
    rw [one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := μI)
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => ‖(g : ℝ → E2) t‖)
      Real.HolderConjugate.two_two (memLp_const 1) (by simpa using (Lp.memLp g).norm)
    simp only [norm_one, one_mul, Real.norm_of_nonneg (norm_nonneg _)] at hmul
    have hR1 : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) = 1 := by simp [μI]
    have hR2 : (∫ t : ℝ, ‖(g : ℝ → E2) t‖ ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) = ‖g‖ := by
      rw [← Real.sqrt_eq_rpow, show (∫ t : ℝ, ‖(g : ℝ → E2) t‖ ^ (2 : ℝ) ∂μI) = ‖g‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun t => by simp [Real.rpow_two, real_inner_self_eq_norm_sq]),
        Real.sqrt_sq (norm_nonneg g)]
    rwa [hR1, hR2, one_mul] at hmul

lemma l2_norm_sq (g : L2E) : ‖g‖ ^ 2 = ∫ t, ‖(g : ℝ → E2) t‖ ^ 2 ∂μI := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun t => real_inner_self_eq_norm_sq _)

lemma l2_inner_eq (g₁ g₂ : L2E) :
    inner ℝ g₁ g₂ = ∫ t, inner ℝ ((g₁ : ℝ → E2) t) ((g₂ : ℝ → E2) t) ∂μI :=
  L2.inner_def g₁ g₂

noncomputable def D0Sub : Submodule ℝ L2E := LinearMap.ker meanCLM.toLinearMap

instance : IsClosed (D0Sub : Set L2E) := meanCLM.isClosed_ker

instance : CompleteSpace D0Sub := IsClosed.completeSpace_coe

abbrev D0 : Type := D0Sub

lemma d0_inner_eq (g₁ g₂ : D0) :
    inner ℝ g₁ g₂ = ∫ t, inner ℝ ((g₁.1 : ℝ → E2) t) ((g₂.1 : ℝ → E2) t) ∂μI :=
  L2.inner_def g₁.1 g₂.1

lemma d0_inner_smul_left (r : ℝ) (g₁ g₂ : D0) : inner ℝ (r • g₁) g₂ = r * inner ℝ g₁ g₂ :=
  real_inner_smul_left g₁ g₂ r

lemma d0_inner_smul_right (r : ℝ) (g₁ g₂ : D0) : inner ℝ g₁ (r • g₂) = r * inner ℝ g₁ g₂ :=
  real_inner_smul_right g₁ g₂ r

lemma d0_norm_sq (g : D0) : ‖g‖ ^ 2 = ∫ t, ‖(g.1 : ℝ → E2) t‖ ^ 2 ∂μI := l2_norm_sq g.1

lemma d0_mean_zero (g : D0) : ∫ t, (g.1 : ℝ → E2) t ∂μI = 0 := g.2

noncomputable def toD0 (f : ℝ → E2) (hf : MemLp f 2 μI) (hm : ∫ t, f t ∂μI = 0) : D0 :=
  ⟨hf.toLp f, by
    change ∫ t, (hf.toLp f : ℝ → E2) t ∂μI = 0
    rw [integral_congr_ae (hf.coeFn_toLp)]; exact hm⟩

noncomputable def primJ (g : D0) (t : ℝ) : E2 :=
  ∫ u in (0 : ℝ)..t, (g.1 : ℝ → E2) u

lemma primJ_sub (g : D0) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    primJ g b - primJ g a = ∫ u in a..b, (g.1 : ℝ → E2) u := by
  have hgi : IntegrableOn (g.1 : ℝ → E2) (Set.Icc 0 1) := lp_int g.1
  have h1 : IntervalIntegrable (g.1 : ℝ → E2) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).2
      (hgi.mono_set fun u hu => ⟨hu.1.le, hu.2.trans ha.2⟩)
  have h2 : IntervalIntegrable (g.1 : ℝ → E2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hgi.mono_set fun u hu => ⟨ha.1.trans hu.1.le, hu.2.trans hb.2⟩)
  simp [primJ, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

@[simp] lemma primJ_zero (g : D0) : primJ g 0 = 0 := by simp [primJ]

@[simp] lemma primJ_one (g : D0) : primJ g 1 = 0 := by
  rw [primJ, intervalIntegral.integral_of_le zero_le_one, (int_Ioc_eq_Icc _ _ _)]
  exact d0_mean_zero g

lemma primJ_continuousOn (g : D0) : ContinuousOn (primJ g) (Set.Icc 0 1) := by
  have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (g.1 : ℝ → E2)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (lp_int g.1)
  refine (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).continuousOn.congr fun t ht => ?_
  dsimp only
  rw [primJ, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
    (Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hu.1.le, hu.2.trans ht.2⟩ _).symm

lemma norm_primJ_le (g : D0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖primJ g t‖ ≤ ‖g‖ := by
  rw [primJ, intervalIntegral.integral_of_le ht.1]
  have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩
  have h1 : ‖∫ u in Set.Ioc 0 t, (g.1 : ℝ → E2) u‖ ≤ ∫ u, ‖(g.1 : ℝ → E2) u‖ ∂μI :=
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set (lp_int g.1).norm (ae_of_all _ fun _ => norm_nonneg _)
        hsub.eventuallyLE)
  have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := μI)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun u => ‖(g.1 : ℝ → E2) u‖)
    Real.HolderConjugate.two_two (memLp_const 1) (by simpa using (Lp.memLp g.1).norm)
  simp only [norm_one, one_mul, Real.norm_of_nonneg (norm_nonneg _)] at hmul
  have hR1 : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) = 1 := by simp [μI]
  have hR2 : (∫ u : ℝ, ‖(g.1 : ℝ → E2) u‖ ^ (2 : ℝ) ∂μI) ^ (1 / (2 : ℝ)) = ‖g‖ := by
    rw [← Real.sqrt_eq_rpow, show (∫ u : ℝ, ‖(g.1 : ℝ → E2) u‖ ^ (2 : ℝ) ∂μI) = ‖g‖ ^ 2 by
      rw [d0_norm_sq]; exact integral_congr_ae (ae_of_all _ fun u => by simp),
      Real.sqrt_sq (norm_nonneg g)]
  rw [hR1, hR2, one_mul] at hmul
  exact h1.trans hmul

noncomputable def primJCLM (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : D0 →L[ℝ] E2 :=
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fun g : D0 => primJ g t) fun g₁ g₂ => by
      have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩
      simp only [primJ, intervalIntegral.integral_of_le ht.1]
      have hae : ((g₁ + g₂).1 : ℝ → E2) =ᵐ[volume.restrict (Set.Ioc 0 t)]
          fun u => (g₁.1 : ℝ → E2) u + (g₂.1 : ℝ → E2) u :=
        ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add g₁.1 g₂.1)
      rw [integral_congr_ae hae, integral_add ((lp_int g₁.1).mono_set hsub)
        ((lp_int g₂.1).mono_set hsub)])
    1 (fun g => by simpa using norm_primJ_le g ht) |> fun hc =>
  { toFun := fun g => primJ g t
    map_add' := fun g₁ g₂ => by
      have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩
      simp only [primJ, intervalIntegral.integral_of_le ht.1]
      exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_add g₁.1 g₂.1))).trans
        (integral_add ((lp_int g₁.1).mono_set hsub) ((lp_int g₂.1).mono_set hsub))
    map_smul' := fun r g => by
      have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩
      simp only [primJ, intervalIntegral.integral_of_le ht.1, RingHom.id_apply]
      exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_smul r g.1))).trans (integral_smul r _)
    cont := hc }

lemma primJ_toD0 {f : ℝ → E2} (hf : MemLp f 2 μI) (hm : ∫ t, f t ∂μI = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    primJ (toD0 f hf hm) t = ∫ u in (0 : ℝ)..t, f u := by
  have hsub : Set.Ioc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩
  rw [primJ, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hf.coeFn_toLp)

lemma d0_eq_of_primJ_eq {g₁ g₂ : D0} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, primJ g₁ t = primJ g₂ t) :
    g₁ = g₂ := by
  suffices hd : g₁ - g₂ = 0 from sub_eq_zero.1 hd
  have hae := ae_eq_zero_of_intervalIntegral_eq_zero (lp_int (g₁ - g₂).1)
    fun a ha b hb hab => by
      rw [← primJ_sub (g₁ - g₂) ha hb hab]
      change primJCLM b hb (g₁ - g₂) - primJCLM a ha (g₁ - g₂) = 0
      simp only [map_sub]
      change (primJ g₁ b - primJ g₂ b) - (primJ g₁ a - primJ g₂ a) = 0
      simp [h a ha, h b hb]
  apply Subtype.ext; apply Lp.ext_iff.2
  exact hae.trans (Lp.coeFn_zero E2 2 μI).symm

noncomputable def greenToD0 (h : ℝ → E2) (hh : ContinuousOn h (Set.Icc 0 1)) : D0 :=
  toD0 (greenDeriv h) ((contOn_memLp (greenDeriv_continuousOn hh))) (by
    rw [← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one]
    exact greenDeriv_integral_zero hh)

lemma greenToD0_sub {h₁ h₂ : ℝ → E2} (hh₁ : ContinuousOn h₁ (Set.Icc 0 1))
    (hh₂ : ContinuousOn h₂ (Set.Icc 0 1)) :
    greenToD0 h₁ hh₁ - greenToD0 h₂ hh₂ = greenToD0 (fun t => h₁ t - h₂ t) (hh₁.sub hh₂) := by
  have hp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ u in (0 : ℝ)..s, (h₁ u - h₂ u) = (∫ u in (0 : ℝ)..s, h₁ u) - ∫ u in (0 : ℝ)..s, h₂ u :=
    fun s hs => intervalIntegral.integral_sub
      ((hh₁.mono fun u hu => ⟨hu.1, hu.2.trans hs.2⟩).intervalIntegrable_of_Icc hs.1)
      ((hh₂.mono fun u hu => ⟨hu.1, hu.2.trans hs.2⟩).intervalIntegrable_of_Icc hs.1)
  have hpi : ∀ (f : ℝ → E2), ContinuousOn f (Set.Icc 0 1) →
      IntervalIntegrable (fun s => ∫ u in (0 : ℝ)..s, f u) volume 0 1 := fun f hf => by
    have hi : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) f) :=
      (integrable_indicator_iff measurableSet_Icc).2 hf.integrableOn_Icc
    exact ((intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0).continuousOn.congr fun s hs => by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
        (Set.indicator_of_mem (s := Set.Icc (0 : ℝ) 1) ⟨hu.1.le, hu.2.trans hs.2⟩ _).symm).intervalIntegrable_of_Icc
      zero_le_one
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      greenDeriv h₁ t - greenDeriv h₂ t = greenDeriv (fun u => h₁ u - h₂ u) t := fun t ht => by
    simp only [greenDeriv, hp t ht]
    rw [intervalIntegral.integral_congr fun s hs =>
      hp s (by rwa [Set.uIcc_of_le zero_le_one] at hs),
      intervalIntegral.integral_sub (hpi h₁ hh₁) (hpi h₂ hh₂)]
    abel
  apply Subtype.ext; apply Lp.ext_iff.2
  have h1 := ((contOn_memLp (greenDeriv_continuousOn hh₁))).coeFn_toLp
  have h2 := ((contOn_memLp (greenDeriv_continuousOn hh₂))).coeFn_toLp
  have h3 := (contOn_memLp (greenDeriv_continuousOn
    (show ContinuousOn (fun s => h₁ s - h₂ s) (Set.Icc 0 1) from hh₁.sub hh₂))).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (greenToD0 h₁ hh₁).1 (greenToD0 h₂ hh₂).1, h1, h2, h3,
    ae_restrict_mem measurableSet_Icc] with t hs ha hb hc ht
  exact (hs.trans (congrArg₂ (· - ·) ha hb)).trans ((hpt t ht).trans hc.symm)

lemma greenToD0_norm_le {h : ℝ → E2} (hh : ContinuousOn h (Set.Icc 0 1)) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h t‖ ≤ M) :
    ‖greenToD0 h hh‖ ≤ M := by
  rw [← sq_le_sq₀ (norm_nonneg _) hM, d0_norm_sq]
  have hae := (contOn_memLp (greenDeriv_continuousOn hh)).coeFn_toLp
  have heq : ∫ t, ‖((greenToD0 h hh).1 : ℝ → E2) t‖ ^ 2 ∂μI =
      ∫ t in Set.Icc (0 : ℝ) 1, ‖greenDeriv h t‖ ^ 2 :=
    integral_congr_ae (hae.mono fun _ ht => congrArg (fun v : E2 => ‖v‖ ^ 2) ht)
  rw [heq]
  refine (greenDeriv_l2_le hh).trans ?_
  have hci : IntegrableOn (fun _ : ℝ => M ^ 2) (Set.Icc 0 1) := continuousOn_const.integrableOn_Icc
  have hle := setIntegral_mono_on (hh.norm.pow 2).integrableOn_Icc hci
    measurableSet_Icc fun t ht => (sq_le_sq₀ (norm_nonneg _) hM).2 (hbd t ht)
  simpa using hle

lemma inner_greenToD0 {h : ℝ → E2} (hh : ContinuousOn h (Set.Icc 0 1)) (g : D0) :
    inner ℝ (greenToD0 h hh) g = ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (h t) (primJ g t) := by
  rw [d0_inner_eq]
  have hae := ((contOn_memLp (greenDeriv_continuousOn hh))).coeFn_toLp
  have heq : ∫ t, inner ℝ (((greenToD0 h hh).1 : ℝ → E2) t) ((g.1 : ℝ → E2) t) ∂μI =
      ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (greenDeriv h t) ((g.1 : ℝ → E2) t) :=
    integral_congr_ae (hae.mono fun t ht => congrArg (fun v : E2 => inner ℝ v ((g.1 : ℝ → E2) t)) ht)
  rw [heq]
  exact greenDeriv_ibp hh (Lp.memLp g.1) (primJ_zero g) (primJ_one g) (fun _ _ => rfl)

noncomputable def vfF (g : D0) : D0 :=
  -g + greenToD0 (fun t => gradV (primJ g t))
    (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g))

lemma vfF_lipschitz : LipschitzWith 26 vfF := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_
  simp only [NNReal.coe_ofNat, dist_eq_norm, vfF]
  have hsp : (-g₁ + greenToD0 (fun t => gradV (primJ g₁ t))
      (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g₁))) -
      (-g₂ + greenToD0 (fun t => gradV (primJ g₂ t))
      (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g₂))) =
      -(g₁ - g₂) + (greenToD0 (fun t => gradV (primJ g₁ t))
        (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g₁)) -
        greenToD0 (fun t => gradV (primJ g₂ t))
        (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g₂))) := by abel
  rw [hsp, greenToD0_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have hg := greenToD0_norm_le ((contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g₁)).sub
      (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g₂)))
    (M := 25 * ‖g₁ - g₂‖) (by positivity) fun t ht => by
      refine (norm_gradV_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have : primJ g₁ t - primJ g₂ t = primJ (g₁ - g₂) t := (map_sub (primJCLM t ht) g₁ g₂).symm
      rw [this]; exact norm_primJ_le (g₁ - g₂) ht
  have hg' : ‖greenToD0 (fun t => gradV (primJ g₁ t) - gradV (primJ g₂ t))
      ((contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g₁)).sub
        (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g₂)))‖ ≤
      25 * ‖g₁ - g₂‖ := hg
  linarith

noncomputable def linMapE (u : E2) : E2 := mkE2 (2 * Real.pi ^ 2 * u 0) 0

lemma contDiff_linMapE : ContDiff ℝ ∞ linMapE :=
  contDiff_mkE2 (contDiff_const.mul (coordCLM 0).contDiff) contDiff_const

noncomputable def linA : D0 →L[ℝ] D0 :=
  let fn : D0 → D0 := fun g =>
    -g + greenToD0 (fun t => linMapE (primJ g t))
      (contDiff_linMapE.continuous.comp_continuousOn (primJ_continuousOn g))
  have hadd : ∀ g₁ g₂, fn (g₁ + g₂) = fn g₁ + fn g₂ := fun g₁ g₂ => by
    apply ext_inner_right ℝ; intro w
    simp only [fn, inner_add_left, inner_neg_left, inner_greenToD0]
    have hi : ∀ g : D0, IntegrableOn (fun t => inner ℝ (linMapE (primJ g t)) (primJ w t))
        (Set.Icc 0 1) := fun g =>
      ((contDiff_linMapE.continuous.comp_continuousOn (primJ_continuousOn g)).inner
        (primJ_continuousOn w)).integrableOn_Icc
    have heq : ∫ t in Set.Icc (0 : ℝ) 1,
        inner ℝ (linMapE (primJ (g₁ + g₂) t)) (primJ w t) =
        (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (linMapE (primJ g₁ t)) (primJ w t)) +
          ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (linMapE (primJ g₂ t)) (primJ w t) := by
      rw [← integral_add (hi g₁) (hi g₂)]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      have : primJ (g₁ + g₂) t = primJ g₁ t + primJ g₂ t := map_add (primJCLM t ht) g₁ g₂
      rw [this, inner_E2, inner_E2, inner_E2]
      simp only [linMapE, mkE2_zero, mkE2_one, PiLp.add_apply]; ring
    rw [heq]; ring
  have hsmul : ∀ (r : ℝ) g, fn (r • g) = r • fn g := fun r g => by
    apply ext_inner_right ℝ; intro w
    simp only [fn, inner_add_left, inner_neg_left, d0_inner_smul_left, inner_greenToD0]
    have heq : ∫ t in Set.Icc (0 : ℝ) 1,
        inner ℝ (linMapE (primJ (r • g) t)) (primJ w t) =
        r * ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (linMapE (primJ g t)) (primJ w t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      have : primJ (r • g) t = r • primJ g t := map_smul (primJCLM t ht) r g
      rw [this, inner_E2, inner_E2]
      simp only [linMapE, mkE2_zero, mkE2_one, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]; ring
  have hcont : Continuous fn :=
    AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' fn hadd) 21 fun g => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have hb := greenToD0_norm_le
        (contDiff_linMapE.continuous.comp_continuousOn (primJ_continuousOn g))
        (M := 20 * ‖g‖) (by positivity) fun t ht => by
          refine (norm_mkE2_le _ _).trans ?_
          rw [abs_zero, add_zero, abs_mul, abs_of_pos (by positivity)]
          have h1 : 2 * Real.pi ^ 2 ≤ 20 := by linarith [pi_sq_lt_ten]
          have h2 : |primJ g t 0| ≤ ‖g‖ := (abs_coord_le_norm _ 0).trans (norm_primJ_le g ht)
          exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      have hb' : ‖greenToD0 (fun t => linMapE (primJ g t))
          (contDiff_linMapE.continuous.comp_continuousOn (primJ_continuousOn g))‖ ≤
          20 * ‖g‖ := hb
      linarith
  { toFun := fn, map_add' := hadd, map_smul' := hsmul, cont := hcont }

lemma linA_inner (g₁ g₂ : D0) :
    inner ℝ (linA g₁) g₂ = -inner ℝ g₁ g₂ +
      2 * Real.pi ^ 2 * ∫ t in Set.Icc (0 : ℝ) 1, primJ g₁ t 0 * primJ g₂ t 0 := by
  change inner ℝ (-g₁ + greenToD0 _ _) g₂ = _
  rw [inner_add_left, inner_neg_left, inner_greenToD0, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => by
    simp [linMapE, inner_E2]; ring

lemma linA_symm (g₁ g₂ : D0) : inner ℝ (linA g₁) g₂ = inner ℝ g₁ (linA g₂) := by
  rw [real_inner_comm (linA g₂) g₁, linA_inner, linA_inner, real_inner_comm g₁ g₂]
  congr 2; exact setIntegral_congr_fun measurableSet_Icc fun t _ => mul_comm _ _

noncomputable def remR (g : D0) : D0 := vfF g - linA g

noncomputable def remE (u : E2) : E2 := gradV u - linMapE u

lemma remR_zero : remR 0 = 0 := by
  have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, primJ 0 t = 0 := fun t ht => map_zero (primJCLM t ht)
  simp only [remR, vfF, map_zero, sub_zero, neg_zero, zero_add]
  have h1 := greenToD0_norm_le
    (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn 0))
    (M := 0) le_rfl fun t ht => by
      have hgv0 : gradV 0 = 0 := ext_E2 (by simp [gradV]) (by simp [gradV])
      simp [h0 t ht, hgv0]
  exact norm_le_zero_iff.1 h1

lemma norm_remE_sub_le (u v : E2) :
    ‖remE u - remE v‖ ≤ 25 * max ‖u‖ ‖v‖ * ‖u - v‖ := by
  let M := max ‖u‖ ‖v‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg u)
  have hball : u ∈ Metric.closedBall 0 M ∧ v ∈ Metric.closedBall 0 M :=
    ⟨by simp [M], by simp [M]⟩
  have h0 : |remE u 0 - remE v 0| ≤ 22 * M * ‖u - v‖ := by
    let f0 : E2 → ℝ := fun w =>
      2 * Real.pi ^ 2 * (Real.sin (w 0) - w 0) + Real.sin (w 1) * Real.sin (w 0)
    have hf0_eq : ∀ w, remE w 0 = f0 w := fun w => by simp [remE, gradV, linMapE, f0]; ring
    rw [hf0_eq, hf0_eq]
    have hdf : ∀ w, HasFDerivAt f0
        ((2 * Real.pi ^ 2 * (Real.cos (w 0) - 1) + Real.sin (w 1) * Real.cos (w 0)) • coordCLM 0 +
          (Real.cos (w 1) * Real.sin (w 0)) • coordCLM 1) w := fun w => by
      have hc0 := (coordCLM 0).hasFDerivAt (x := w)
      have hc1 := (coordCLM 1).hasFDerivAt (x := w)
      have h1 := (((Real.hasDerivAt_sin (w 0)).comp_hasFDerivAt w hc0).sub hc0).const_mul
        (2 * Real.pi ^ 2)
      have h2 := ((Real.hasDerivAt_sin (w 1)).comp_hasFDerivAt w hc1).mul
        ((Real.hasDerivAt_sin (w 0)).comp_hasFDerivAt w hc0)
      refine (h1.add h2).congr_fderiv ?_
      ext z; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, Function.comp_apply, coordCLM_apply, smul_eq_mul]; ring
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := f0) (s := Metric.closedBall 0 M) (C := 22 * M)
      (fun w _ => (hdf w).hasFDerivWithinAt)
      (fun w hw => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
        have hwM : ‖w‖ ≤ M := by simpa using hw
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, coordCLM_apply,
          smul_eq_mul, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have ha : |2 * Real.pi ^ 2 * (Real.cos (w 0) - 1) + Real.sin (w 1) * Real.cos (w 0)| ≤
            21 * M := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (2 * Real.pi ^ 2), abs_mul (Real.sin (w 1)),
            abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2)]
          have hc1 : |Real.cos (w 0) - 1| ≤ M := by
            have hcc := Real.abs_cos_sub_cos_le (w 0) 0
            rw [Real.cos_zero, sub_zero] at hcc
            exact hcc.trans ((abs_coord_le_norm w 0).trans hwM)
          have hs1 : |Real.sin (w 1)| ≤ M :=
            (Real.abs_sin_le_abs).trans ((abs_coord_le_norm w 1).trans hwM)
          have h2p : 2 * Real.pi ^ 2 ≤ 20 := by linarith [pi_sq_lt_ten]
          have hp1 := mul_le_mul h2p hc1 (abs_nonneg _) (by norm_num)
          have hp2 := mul_le_mul hs1 (Real.abs_cos_le_one (w 0)) (abs_nonneg _) hM
          linarith
        have hb : |Real.cos (w 1) * Real.sin (w 0)| ≤ M := by
          rw [abs_mul]
          have hs0 : |Real.sin (w 0)| ≤ M :=
            Real.abs_sin_le_abs.trans ((abs_coord_le_norm w 0).trans hwM)
          exact (mul_le_mul (Real.abs_cos_le_one _) hs0 (abs_nonneg _) zero_le_one).trans
            (by linarith)
        have hz0 := abs_coord_le_norm z 0
        have hz1 := abs_coord_le_norm z 1
        have hq1 := mul_le_mul ha hz0 (abs_nonneg _) (by positivity)
        have hq2 := mul_le_mul hb hz1 (abs_nonneg _) hM
        linarith)
      (convex_closedBall 0 M) hball.2 hball.1
  have h1 : |remE u 1 - remE v 1| ≤ 2 * M * ‖u - v‖ := by
    let f1 : E2 → ℝ := fun w => (1 - Real.cos (w 0)) * Real.cos (w 1)
    have hf1_eq : ∀ w, remE w 1 = f1 w := fun w => by simp [remE, gradV, linMapE, f1]
    rw [hf1_eq, hf1_eq]
    have hdf : ∀ w, HasFDerivAt f1
        ((Real.sin (w 0) * Real.cos (w 1)) • coordCLM 0 +
          (-(1 - Real.cos (w 0)) * Real.sin (w 1)) • coordCLM 1) w := fun w => by
      have hc0 := (coordCLM 0).hasFDerivAt (x := w)
      have hc1 := (coordCLM 1).hasFDerivAt (x := w)
      have hd := (((Real.hasDerivAt_cos (w 0)).comp_hasFDerivAt w hc0).const_sub 1).mul
        ((Real.hasDerivAt_cos (w 1)).comp_hasFDerivAt w hc1)
      refine hd.congr_fderiv ?_
      ext z; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, Function.comp_apply, coordCLM_apply, smul_eq_mul]; ring
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := f1) (s := Metric.closedBall 0 M) (C := 2 * M)
      (fun w _ => (hdf w).hasFDerivWithinAt)
      (fun w hw => ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 2 * M by positivity) fun z => by
        have hwM : ‖w‖ ≤ M := by simpa using hw
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, coordCLM_apply,
          smul_eq_mul, Real.norm_eq_abs]
        have ha : |Real.sin (w 0) * Real.cos (w 1) * z 0| ≤ M * ‖z‖ := by
          rw [abs_mul, abs_mul]
          have h1 : |Real.sin (w 0)| * |Real.cos (w 1)| ≤ M :=
            (mul_le_mul (Real.abs_sin_le_abs.trans ((abs_coord_le_norm w 0).trans hwM))
              (Real.abs_cos_le_one _) (abs_nonneg _) hM).trans_eq (mul_one M)
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg (z 0))).trans
            (mul_le_mul_of_nonneg_left (abs_coord_le_norm z 0) hM)
        have hb : |-(1 - Real.cos (w 0)) * Real.sin (w 1) * z 1| ≤ M * ‖z‖ := by
          rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul]
          have hc1 : |1 - Real.cos (w 0)| ≤ M := by
            have hcc := Real.abs_cos_sub_cos_le (w 0) 0
            rw [Real.cos_zero, sub_zero, abs_sub_comm] at hcc
            exact hcc.trans ((abs_coord_le_norm w 0).trans hwM)
          have h1 : |1 - Real.cos (w 0)| * |Real.sin (w 1)| ≤ M :=
            (mul_le_mul hc1 (Real.abs_sin_le_one _) (abs_nonneg _) hM).trans_eq (mul_one M)
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg (z 1))).trans
            (mul_le_mul_of_nonneg_left (abs_coord_le_norm z 1) hM)
        refine (abs_add_le _ _).trans ?_
        linarith)
      (convex_closedBall 0 M) hball.2 hball.1
  have heq : remE u - remE v = mkE2 (remE u 0 - remE v 0) (remE u 1 - remE v 1) := ext_E2 rfl rfl
  rw [heq]
  have hmk := norm_mkE2_le (remE u 0 - remE v 0) (remE u 1 - remE v 1)
  have : 24 * M * ‖u - v‖ ≤ 25 * M * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
  linarith

lemma norm_remR_sub_le (g₁ g₂ : D0) :
    ‖remR g₁ - remR g₂‖ ≤ 25 * max ‖g₁‖ ‖g₂‖ * ‖g₁ - g₂‖ := by
  have hrem : ∀ g : D0, remR g = greenToD0 (fun t => remE (primJ g t))
      ((contDiff_gradV.sub contDiff_linMapE).continuous.comp_continuousOn (primJ_continuousOn g)) :=
    fun g => by
      change (-g + greenToD0 _ _) - (-g + greenToD0 _ _) = _
      rw [show (-g + greenToD0 (fun t => gradV (primJ g t))
          (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g))) -
          (-g + greenToD0 (fun t => linMapE (primJ g t))
          (contDiff_linMapE.continuous.comp_continuousOn (primJ_continuousOn g))) =
          greenToD0 (fun t => gradV (primJ g t))
            (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g)) -
          greenToD0 (fun t => linMapE (primJ g t))
            (contDiff_linMapE.continuous.comp_continuousOn (primJ_continuousOn g)) by abel,
        greenToD0_sub]; rfl
  have hsubg := greenToD0_sub (h₁ := fun t => remE (primJ g₁ t)) (h₂ := fun t => remE (primJ g₂ t))
    ((contDiff_gradV.sub contDiff_linMapE).continuous.comp_continuousOn (primJ_continuousOn g₁))
    ((contDiff_gradV.sub contDiff_linMapE).continuous.comp_continuousOn (primJ_continuousOn g₂))
  rw [hrem g₁, hrem g₂, hsubg]
  refine greenToD0_norm_le _ (by positivity) fun t ht => ?_
  refine (norm_remE_sub_le _ _).trans ?_
  have hm : max ‖primJ g₁ t‖ ‖primJ g₂ t‖ ≤ max ‖g₁‖ ‖g₂‖ :=
    max_le_max (norm_primJ_le g₁ ht) (norm_primJ_le g₂ ht)
  have hd : ‖primJ g₁ t - primJ g₂ t‖ ≤ ‖g₁ - g₂‖ := by
    rw [show primJ g₁ t - primJ g₂ t = primJ (g₁ - g₂) t from (map_sub (primJCLM t ht) g₁ g₂).symm]
    exact norm_primJ_le (g₁ - g₂) ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hd (norm_nonneg _) (by positivity)

lemma norm_remR_le (g : D0) : ‖remR g‖ ≤ 25 * ‖g‖ ^ 2 := by
  have h := norm_remR_sub_le g 0
  simpa [remR_zero, sq, mul_assoc] using h

/-! The unstable eigenmode `gStar` and spectral estimates for `linA`. -/

noncomputable def gStarFun (t : ℝ) : E2 := mkE2 (Real.pi * Real.cos (Real.pi * t)) 0

lemma gStarFun_cont : Continuous gStarFun :=
  (contDiff_mkE2 (n := ∞) (contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))) contDiff_const).continuous

lemma gStarFun_integral (t : ℝ) :
    ∫ u in (0 : ℝ)..t, gStarFun u = mkE2 (Real.sin (Real.pi * t)) 0 := by
  have hd : ∀ u, HasDerivAt (fun s => mkE2 (Real.sin (Real.pi * s)) 0) (gStarFun u) u := fun u => by
    refine hasDerivAt_mkE2 ?_ (hasDerivAt_const u 0)
    have h : HasDerivAt (fun s => Real.pi * s) Real.pi u := by
      simpa using (hasDerivAt_id u).const_mul Real.pi
    exact h.sin.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (gStarFun_cont.intervalIntegrable 0 t)]
  exact ext_E2 (by simp) (by simp)

noncomputable def gStar : D0 :=
  toD0 gStarFun (contOn_memLp gStarFun_cont.continuousOn) (by
    rw [← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one,
      gStarFun_integral 1]; exact ext_E2 (by simp) (by simp))

lemma primJ_gStar {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    primJ gStar t = mkE2 (Real.sin (Real.pi * t)) 0 :=
  (primJ_toD0 _ _ ht).trans (gStarFun_integral t)

lemma norm_gStar_sq : ‖gStar‖ ^ 2 = Real.pi ^ 2 / 2 := by
  rw [d0_norm_sq]
  have hae := (contOn_memLp gStarFun_cont.continuousOn).coeFn_toLp
  rw [integral_congr_ae (hae.mono fun t ht => by
      exact (congrArg (fun v : E2 => ‖v‖ ^ 2) ht).trans (norm_sq_E2 (gStarFun t))),
    ← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ t, HasDerivAt
      (fun s => Real.pi ^ 2 * (s / 2 + Real.sin (2 * Real.pi * s) / (4 * Real.pi)))
      ((Real.pi * Real.cos (Real.pi * t)) ^ 2 + 0 ^ 2) t := fun t => by
    have h1 := ((hasDerivAt_id t).div_const 2).add
      ((((hasDerivAt_id t).const_mul (2 * Real.pi)).sin).div_const (4 * Real.pi))
    refine (h1.const_mul (Real.pi ^ 2)).congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcos : Real.cos (2 * Real.pi * t) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
    dsimp only [id_eq]
    rw [mul_one, hcos]; field_simp; ring
  dsimp only [gStarFun]; simp only [mkE2_zero, mkE2_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).pow 2).add continuous_const).intervalIntegrable 0 1)]
  simp; ring

lemma norm_gStar_bounds : 2 < ‖gStar‖ ∧ ‖gStar‖ < 3 := by
  have hsq := norm_gStar_sq
  have hpi1 : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : Real.pi ^ 2 < 10 := pi_sq_lt_ten
  have hnn : 0 ≤ ‖gStar‖ := norm_nonneg _
  constructor <;> nlinarith

lemma linA_gStar : linA gStar = gStar := by
  apply ext_inner_right ℝ; intro w
  rw [linA_inner]
  have h1 : inner ℝ gStar w =
      Real.pi ^ 2 * ∫ t in Set.Icc (0 : ℝ) 1, Real.sin (Real.pi * t) * primJ w t 0 := by
    rw [d0_inner_eq]
    have hae := (contOn_memLp gStarFun_cont.continuousOn).coeFn_toLp
    have heq : ∫ t, inner ℝ ((gStar.1 : ℝ → E2) t) ((w.1 : ℝ → E2) t) ∂μI =
        Real.pi * ∫ t in (0 : ℝ)..1, (w.1 : ℝ → E2) t 0 * Real.cos (Real.pi * (1 : ℤ) * t) := by
      rw [intervalIntegral.integral_of_le zero_le_one, (int_Ioc_eq_Icc _ _ _),
        ← integral_const_mul]
      refine integral_congr_ae (hae.mono fun t ht => ?_)
      exact (congrArg (fun v : E2 => inner ℝ v ((w.1 : ℝ → E2) t)) ht).trans
        (by rw [inner_E2]; simp [gStarFun]; ring)
    have hibpw := scalar_ibp_trig (f := fun t => primJ w t 0)
      (ContinuousLinearMap.comp_memLp' (coordCLM 0) (Lp.memLp w.1))
      (fun t ht => ((coordCLM 0).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
          ((lp_int w.1).mono_set fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩))).symm)
      (by rw [primJ_one w]; simp) 1
    rw [heq, show (∫ t in (0 : ℝ)..1, (w.1 : ℝ → E2) t 0 * Real.cos (Real.pi * (1 : ℤ) * t)) = _
      from hibpw,
      intervalIntegral.integral_of_le zero_le_one, (int_Ioc_eq_Icc _ _ _)]
    push_cast; rw [← mul_assoc]
    simp only [mul_one, ← sq]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun t _ =>
      mul_comm (primJ w t 0) (Real.sin (Real.pi * t))
  have h2 : ∫ t in Set.Icc (0 : ℝ) 1, primJ gStar t 0 * primJ w t 0 =
      ∫ t in Set.Icc (0 : ℝ) 1, Real.sin (Real.pi * t) * primJ w t 0 :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => by simp [primJ_gStar ht]
  rw [h1, h2]; ring

noncomputable def e1 : D0 := ‖gStar‖⁻¹ • gStar

lemma norm_e1 : ‖e1‖ = 1 := by
  have hne : ‖gStar‖ ≠ 0 := by linarith [norm_gStar_bounds.1]
  change ‖‖gStar‖⁻¹ • gStar.1‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  exact inv_mul_cancel₀ hne

lemma linA_e1 : linA e1 = e1 := by simp [e1, map_smul, linA_gStar]

lemma linA_perp_le {h : D0} (horth : inner ℝ h e1 = 0) :
    inner ℝ (linA h) h ≤ -(1 / 2 : ℝ) * ‖h‖ ^ 2 := by
  have hgs : inner ℝ h gStar = 0 := by
    have hne : ‖gStar‖⁻¹ ≠ 0 := inv_ne_zero (by linarith [norm_gStar_bounds.1])
    have h0 : ‖gStar‖⁻¹ * inner ℝ h gStar = 0 := by
      rw [← inner_smul_right]; exact horth
    exact (mul_eq_zero.1 h0).resolve_left hne
  have hsin : ∫ t in (0 : ℝ)..1, primJ h t 0 * Real.sin (Real.pi * t) = 0 := by
    have hibp := scalar_ibp_trig (f := fun t => primJ h t 0)
      (ContinuousLinearMap.comp_memLp' (coordCLM 0) (Lp.memLp h.1))
      (fun t ht => ((coordCLM 0).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
          ((lp_int h.1).mono_set fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩))).symm)
      (by rw [primJ_one h]; simp) 1
    simp only [Int.cast_one, mul_one] at hibp
    have hcos : Real.pi * ∫ t in (0 : ℝ)..1, (h.1 : ℝ → E2) t 0 * Real.cos (Real.pi * t) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, (int_Ioc_eq_Icc _ _ _),
        ← integral_const_mul]
      conv_rhs => rw [← hgs, d0_inner_eq]
      have hae := (contOn_memLp gStarFun_cont.continuousOn).coeFn_toLp
      exact (integral_congr_ae (hae.mono fun t ht =>
        (congrArg (fun v : E2 => inner ℝ ((h.1 : ℝ → E2) t) v) ht).trans
          (by rw [inner_E2]; simp only [gStarFun, mkE2_zero, mkE2_one]; ring))).symm
    have hibp' : (∫ t in (0 : ℝ)..1, (h.1 : ℝ → E2) t 0 * Real.cos (Real.pi * t)) = _ := hibp
    rw [hibp'] at hcos
    have hp2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    exact (mul_eq_zero.1 (show Real.pi ^ 2 * _ = 0 by linarith)).resolve_left hp2
  have hw := wirtinger_second (f := fun t => primJ h t 0)
    (ContinuousLinearMap.comp_memLp' (coordCLM 0) (Lp.memLp h.1))
    (fun t ht => ((coordCLM 0).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        ((lp_int h.1).mono_set fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩))).symm)
    (by rw [primJ_one h]; simp) hsin
  have hle : ∫ t in Set.Icc (0 : ℝ) 1, (h.1 : ℝ → E2) t 0 ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [d0_norm_sq]
    have h0m := ContinuousLinearMap.comp_memLp' (coordCLM 0) (Lp.memLp h.1)
    have h0i : Integrable (fun t => (h.1 : ℝ → E2) t 0 ^ 2) μI :=
      ((memLp_two_iff_integrable_sq_norm h0m.1).1 h0m).congr
        (ae_of_all _ fun t => by change ‖(h.1 : ℝ → E2) t 0‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs])
    exact integral_mono h0i
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp h.1).1).1 (Lp.memLp h.1))
      fun t => by rw [norm_sq_E2]; linarith [sq_nonneg ((h.1 : ℝ → E2) t 1)]
  rw [linA_inner, real_inner_self_eq_norm_sq]
  have heq : (fun t => primJ h t 0 * primJ h t 0) = fun t => (primJ h t 0) ^ 2 := by
    ext t; ring
  have hw' : 4 * Real.pi ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, (primJ h t 0) ^ 2) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, (h.1 : ℝ → E2) t 0 ^ 2 := hw
  rw [heq]; linarith

lemma norm_vfF_ge {g : D0} (hg : ‖g‖ ≤ 1 / 400) : (1 / 4 : ℝ) * ‖g‖ ≤ ‖vfF g‖ := by
  let α : ℝ := inner ℝ g e1
  let h : D0 := g - α • e1
  have horth : inner ℝ h e1 = 0 := by
    have he1 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, norm_e1, one_pow]
    change inner ℝ (g - α • e1) e1 = 0
    rw [inner_sub_left, d0_inner_smul_left, he1, mul_one, sub_self]
  have hAh_orth : inner ℝ (linA h) e1 = 0 := by
    rw [linA_symm, linA_e1, horth]
  have hAh_ge : (1 / 2 : ℝ) * ‖h‖ ≤ ‖linA h‖ := by
    by_cases hh0 : ‖h‖ = 0
    · simp [hh0]
    have hhp : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)
    have h1 : (1 / 2 : ℝ) * ‖h‖ ^ 2 ≤ -inner ℝ (linA h) h := by
      linarith [linA_perp_le horth]
    have h2 : -inner ℝ (linA h) h ≤ ‖linA h‖ * ‖h‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    exact le_of_mul_le_mul_right (by nlinarith) hhp
  have hpyth_g : ‖g‖ ^ 2 = α ^ 2 + ‖h‖ ^ 2 := by
    have : g = α • e1 + h := by simp [h]
    conv_lhs => rw [this]
    have hih : inner ℝ (α • e1) h = 0 := by
      rw [d0_inner_smul_left, real_inner_comm h e1, horth, mul_zero]
    rw [norm_add_sq_real, hih, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hpyth_A : ‖linA g‖ ^ 2 = α ^ 2 + ‖linA h‖ ^ 2 := by
    have : linA g = α • e1 + linA h := by
      have hg' : g = α • e1 + h := by simp [h]
      conv_lhs => rw [hg']
      rw [map_add, map_smul, linA_e1]
    have hih : inner ℝ (α • e1) (linA h) = 0 := by
      rw [d0_inner_smul_left, real_inner_comm (linA h) e1, hAh_orth, mul_zero]
    rw [this, norm_add_sq_real, hih, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hAg : (1 / 2 : ℝ) * ‖g‖ ≤ ‖linA g‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hpyth_g, hpyth_A]
    have := mul_self_le_mul_self (by positivity) hAh_ge
    nlinarith [sq_nonneg α]
  have hR : ‖remR g‖ ≤ (1 / 16 : ℝ) * ‖g‖ :=
    (norm_remR_le g).trans (by nlinarith [norm_nonneg g])
  have htri : ‖linA g‖ ≤ ‖vfF g‖ + ‖remR g‖ := by
    have : linA g = vfF g - remR g := by simp [remR]
    rw [this]; exact norm_sub_le _ _
  linarith [norm_nonneg g]

/-! Damped semigroup `exp(u • linB)` and local unstable manifold near `qZero`. -/

noncomputable def projPerp : D0 →L[ℝ] D0 :=
  ContinuousLinearMap.id ℝ D0 - (innerSL ℝ e1).smulRight e1

lemma projPerp_orth (g : D0) : inner ℝ (projPerp g) e1 = 0 := by
  have he1 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, norm_e1, one_pow]
  change inner ℝ (g - (inner ℝ e1 g) • e1) e1 = 0
  rw [inner_sub_left, d0_inner_smul_left, he1, mul_one, real_inner_comm g e1, sub_self]

lemma norm_projPerp_le (g : D0) : ‖projPerp g‖ ≤ ‖g‖ := by
  have horth := projPerp_orth g
  have hsp : g = (inner ℝ g e1) • e1 + projPerp g := by
    change g = (inner ℝ g e1) • e1 + (g - (inner ℝ e1 g) • e1)
    rw [real_inner_comm g e1]; abel
  have hsq : ‖g‖ ^ 2 = (inner ℝ g e1) ^ 2 + ‖projPerp g‖ ^ 2 := by
    conv_lhs => rw [hsp]
    have hih : inner ℝ ((inner ℝ g e1) • e1) (projPerp g) = 0 := by
      rw [d0_inner_smul_left, real_inner_comm (projPerp g) e1, horth, mul_zero]
    rw [norm_add_sq_real, hih, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg (inner ℝ g e1)])

noncomputable def linB : D0 →L[ℝ] D0 :=
  linA - (2 : ℝ) • (innerSL ℝ e1).smulRight e1

lemma linB_dissipative (v : D0) : inner ℝ (linB v) v ≤ -(1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  let α := inner ℝ v e1
  let h := projPerp v
  have hv : v = α • e1 + h := by
    change v = α • e1 + (v - (inner ℝ e1 v) • e1)
    rw [real_inner_comm v e1]; abel
  have horth : inner ℝ h e1 = 0 := projPerp_orth v
  have hBv : linB v = (-α) • e1 + linA h := by
    have he1 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, norm_e1, one_pow]
    have heh : inner ℝ e1 h = 0 := by rw [real_inner_comm h e1, horth]
    change linA v - (2 : ℝ) • (inner ℝ e1 v) • e1 = _
    conv_lhs => rw [hv]
    rw [map_add, map_smul, linA_e1, inner_add_right, d0_inner_smul_right, he1, mul_one,
      heh, add_zero, smul_smul]
    have h12 : α • e1 - (2 * α) • e1 = (-α) • e1 := by rw [← sub_smul]; congr 1; ring
    calc α • e1 + linA h - (2 * α) • e1 = (α • e1 - (2 * α) • e1) + linA h := by abel
      _ = (-α) • e1 + linA h := by rw [h12]
  have hAh_orth : inner ℝ (linA h) e1 = 0 := by rw [linA_symm, linA_e1, horth]
  have h1 : inner ℝ (linB v) v = -α ^ 2 + inner ℝ (linA h) h := by
    calc inner ℝ (linB v) v = inner ℝ ((-α) • e1 + linA h) (α • e1 + h) := by
            rw [hBv]; exact congrArg (inner ℝ _) hv
      _ = -α ^ 2 + inner ℝ (linA h) h := by
            have he1 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, norm_e1, one_pow]
            have heh : inner ℝ e1 h = 0 := by rw [real_inner_comm h e1, horth]
            rw [inner_add_left, inner_add_right, inner_add_right, d0_inner_smul_left,
              d0_inner_smul_left, d0_inner_smul_right, d0_inner_smul_right,
              he1, hAh_orth, heh]
            ring
  have h2 : ‖v‖ ^ 2 = α ^ 2 + ‖h‖ ^ 2 := by
    conv_lhs => rw [hv]
    have hih : inner ℝ (α • e1) h = 0 := by
      rw [d0_inner_smul_left, real_inner_comm h e1, horth, mul_zero]
    rw [norm_add_sq_real, hih, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs]; ring
  rw [h1, h2]; linarith [linA_perp_le horth, sq_nonneg α]

noncomputable def expCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (u : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp (u • B)

lemma expCLM_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) : expCLM B 0 = 1 := by
  simp [expCLM]

lemma expCLM_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (u v : ℝ) :
    expCLM B (u + v) = expCLM B u * expCLM B v := by
  simp only [expCLM, add_smul]
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left u).smul_right v)

lemma expCLM_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (s : ℝ) :
    HasDerivAt (expCLM B) (B * expCLM B s) s :=
  hasDerivAt_exp_smul_const' B s

lemma expCLM_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) : Continuous (expCLM B) :=
  continuous_iff_continuousAt.2 fun s => (expCLM_hasDerivAt B s).continuousAt

lemma expCLM_sub_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (v : E) (s S : ℝ) :
    HasDerivAt (fun σ => expCLM B (σ - S) v) (B (expCLM B (s - S) v)) s := by
  have hsub : HasDerivAt (fun σ : ℝ => σ - S) 1 s := by
    simpa using (hasDerivAt_id s).sub_const S
  have h := ((expCLM_hasDerivAt B (s - S)).scomp s hsub).congr_deriv
    (one_smul ℝ (B * expCLM B (s - S)))
  exact ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt s h).congr_deriv rfl

lemma expCLM_apply_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) {u : ℝ → E} {u' : E} {s : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun σ => expCLM B σ (u σ)) (B (expCLM B s (u s)) + expCLM B s u') s := by
  have hbil : IsBoundedBilinearMap ℝ (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    isBoundedBilinearMap_apply
  exact ((hbil.hasFDerivAt (expCLM B s, u s)).comp_hasDerivAt s
    ((expCLM_hasDerivAt B s).prodMk hu)).congr_deriv (add_comm _ _)

lemma norm_expCLM_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E)
    (hdiss : ∀ w : E, inner ℝ (B w) w ≤ -(1 / 2 : ℝ) * ‖w‖ ^ 2)
    {u : ℝ} (hu : 0 ≤ u) (v : E) :
    ‖expCLM B u v‖ ≤ Real.exp (-u / 2) * ‖v‖ := by
  let w : ℝ → E := fun s => expCLM B s v
  have hwd : ∀ s, HasDerivAt w (B (w s)) s := fun s =>
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt s
      (expCLM_hasDerivAt B s)).congr_deriv rfl
  let φ : ℝ → ℝ := fun s => Real.exp s * ‖w s‖ ^ 2
  have hφd : ∀ s, HasDerivAt φ (Real.exp s * (‖w s‖ ^ 2 + 2 * inner ℝ (B (w s)) (w s))) s :=
    fun s => by
      have hn : HasDerivAt (fun τ => ‖w τ‖ ^ 2) (2 * inner ℝ (B (w s)) (w s)) s := by
        have h := (hwd s).inner ℝ (hwd s)
        refine (h.congr_of_eventuallyEq
          (Eventually.of_forall fun τ => (real_inner_self_eq_norm_sq (w τ)).symm)).congr_deriv ?_
        rw [real_inner_comm (B (w s)) (w s)]; ring
      exact ((Real.hasDerivAt_exp s).mul hn).congr_deriv (by ring)
  have hle : φ u ≤ φ 0 :=
    antitone_of_deriv_nonpos (fun s => (hφd s).differentiableAt)
      (fun s => by
        rw [(hφd s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le (by linarith [hdiss (w s)])) hu
  simp only [φ, w, Real.exp_zero, one_mul, expCLM_zero, ContinuousLinearMap.one_apply] at hle
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← Real.exp_nat_mul]
  have he : ((2 : ℕ) : ℝ) * (-u / 2) = -u := by push_cast; ring
  rw [he, Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos u)).2 hle

lemma norm_exp_linB_le {u : ℝ} (hu : 0 ≤ u) (v : D0) :
    ‖expCLM linB u v‖ ≤ Real.exp (-u / 2) * ‖v‖ :=
  norm_expCLM_gen linB linB_dissipative hu v

lemma expCLM_orth_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (e : E)
    (he : ∀ w : E, inner ℝ (B w) e = -inner ℝ w e) (u : ℝ) {v : E} (hv : inner ℝ v e = 0) :
    inner ℝ (expCLM B u v) e = 0 := by
  let ψ : ℝ → ℝ := fun s => Real.exp s * inner ℝ (expCLM B s v) e
  have hψd : ∀ s, HasDerivAt ψ 0 s := fun s => by
    have hw : HasDerivAt (fun τ => expCLM B τ v) (B (expCLM B s v)) s :=
      ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt s
        (expCLM_hasDerivAt B s)).congr_deriv rfl
    refine ((Real.hasDerivAt_exp s).mul (hw.inner ℝ (hasDerivAt_const s e))).congr_deriv ?_
    rw [he]; simp
  have h0 : ψ u = ψ 0 := is_const_of_deriv_eq_zero (fun s => (hψd s).differentiableAt)
    (fun s => (hψd s).deriv) u 0
  simp only [ψ, expCLM_zero, ContinuousLinearMap.one_apply, hv, mul_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Real.exp_ne_zero u)

lemma exp_linB_orth (u : ℝ) {v : D0} (hv : inner ℝ v e1 = 0) :
    inner ℝ (expCLM linB u v) e1 = 0 :=
  expCLM_orth_gen linB e1 (fun w => by
    have he1 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, norm_e1, one_pow]
    change inner ℝ (linA w - (2 : ℝ) • (inner ℝ e1 w) • e1) e1 = -inner ℝ w e1
    rw [inner_sub_left, smul_smul, d0_inner_smul_left, he1, mul_one, linA_symm w e1, linA_e1,
      real_inner_comm w e1]
    ring) u hv

lemma iic_exp_integral (c : ℝ) (hc : 0 < c) (s : ℝ) :
    IntegrableOn (fun τ => Real.exp (c * τ)) (Set.Iic s) ∧
      ∫ τ in Set.Iic s, Real.exp (c * τ) = Real.exp (c * s) / c := by
  have hd : ∀ τ, HasDerivAt (fun u => Real.exp (c * u) / c) (Real.exp (c * τ)) τ := fun τ => by
    have h1 : HasDerivAt (fun u => c * u) c τ := by simpa using (hasDerivAt_id τ).const_mul c
    exact (h1.exp.div_const c).congr_deriv (by field_simp)
  have hlim : Tendsto (fun u => Real.exp (c * u) / c) atBot (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hc tendsto_id)).div_const c
  have hiic : IntegrableOn (fun τ => Real.exp (c * τ)) (Set.Iic s) :=
    integrableOn_Iic_of_intervalIntegral_norm_bounded (Real.exp (c * s) / c) s
      (fun _ => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Ioc)
      tendsto_id (eventually_atBot.2 ⟨s, fun a ha => by
        dsimp only [id_eq]
        have hi : ∫ τ in a..s, ‖Real.exp (c * τ)‖ =
            Real.exp (c * s) / c - Real.exp (c * a) / c :=
          (intervalIntegral.integral_congr fun _ _ =>
            Real.norm_of_nonneg (Real.exp_pos _).le).trans
            (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
              ((Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).intervalIntegrable a s))
        rw [hi]; linarith [div_pos (Real.exp_pos (c * a)) hc]⟩)
  exact ⟨hiic, by simpa using integral_Iic_of_hasDerivAt_of_tendsto' (fun τ _ => hd τ) hiic hlim⟩

abbrev Iic0BC : Type := (Set.Iic (0 : ℝ)) →ᵇ D0

noncomputable def clampIic0 (x : ℝ) : Set.Iic (0 : ℝ) := ⟨min x 0, min_le_right x 0⟩

lemma continuous_clampIic0 : Continuous clampIic0 :=
  (continuous_id.min continuous_const).subtype_mk fun x => min_le_right x 0

noncomputable def ubRho (y : Iic0BC) (τ : ℝ) : D0 :=
  remR (Real.exp (min τ 0) • y (clampIic0 τ))

lemma ubRho_of_nonpos (y : Iic0BC) {τ : ℝ} (hτ : τ ≤ 0) :
    ubRho y τ = remR (Real.exp τ • y ⟨τ, hτ⟩) := by
  simp only [ubRho, clampIic0, min_eq_left hτ]

lemma ubRho_continuous (y : Iic0BC) : Continuous (ubRho y) :=
  (vfF_lipschitz.continuous.sub linA.continuous).comp
    ((Real.continuous_exp.comp (continuous_id.min continuous_const)).smul
      (y.continuous.comp continuous_clampIic0))

lemma ubRho_norm (y : Iic0BC) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖ubRho y τ‖ ≤ 25 * ‖y‖ ^ 2 * Real.exp (2 * τ) := by
  rw [ubRho_of_nonpos y hτ]
  refine (norm_remR_le _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le, mul_pow, ← Real.exp_nat_mul]
  have hy : ‖y ⟨τ, hτ⟩‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (y.norm_coe_le_norm _)
  have he : ((2 : ℕ) : ℝ) * τ = 2 * τ := by push_cast; ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hy (Real.exp_pos (2 * τ)).le
  linarith

lemma ubRho_diff (y₁ y₂ : Iic0BC) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖ubRho y₁ τ - ubRho y₂ τ‖ ≤ 25 * max ‖y₁‖ ‖y₂‖ * ‖y₁ - y₂‖ * Real.exp (2 * τ) := by
  rw [ubRho_of_nonpos y₁ hτ, ubRho_of_nonpos y₂ hτ]
  refine (norm_remR_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le, ← smul_sub]
  have hm : max (Real.exp τ * ‖y₁ ⟨τ, hτ⟩‖) (Real.exp τ * ‖y₂ ⟨τ, hτ⟩‖) ≤
      Real.exp τ * max ‖y₁‖ ‖y₂‖ :=
    max_le (mul_le_mul_of_nonneg_left ((y₁.norm_coe_le_norm _).trans (le_max_left _ _))
        (Real.exp_pos τ).le)
      (mul_le_mul_of_nonneg_left ((y₂.norm_coe_le_norm _).trans (le_max_right _ _))
        (Real.exp_pos τ).le)
  have hd : ‖(y₁ - y₂) ⟨τ, hτ⟩‖ ≤ ‖y₁ - y₂‖ := (y₁ - y₂).norm_coe_le_norm _
  have he : Real.exp τ * Real.exp τ = Real.exp (2 * τ) := by rw [← Real.exp_add]; ring_nf
  calc 25 * max (Real.exp τ * ‖y₁ ⟨τ, hτ⟩‖) (Real.exp τ * ‖y₂ ⟨τ, hτ⟩‖) *
        (Real.exp τ * ‖y₁ ⟨τ, hτ⟩ - y₂ ⟨τ, hτ⟩‖)
      ≤ 25 * (Real.exp τ * max ‖y₁‖ ‖y₂‖) * (Real.exp τ * ‖y₁ - y₂‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num))
          (mul_le_mul_of_nonneg_left hd (Real.exp_pos τ).le) (by positivity) (by positivity)
    _ = 25 * max ‖y₁‖ ‖y₂‖ * ‖y₁ - y₂‖ * (Real.exp τ * Real.exp τ) := by ring
    _ = 25 * max ‖y₁‖ ‖y₂‖ * ‖y₁ - y₂‖ * Real.exp (2 * τ) := by rw [he]

lemma ubDuhamel_bound {φ : ℝ → D0} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ τ ≤ 0, ‖φ τ‖ ≤ C * Real.exp (2 * τ)) {s : ℝ} (hs : s ≤ 0) :
    IntegrableOn (fun τ => expCLM linB (s - τ) (projPerp (φ τ))) (Set.Iic s) ∧
      Real.exp (-s) * ‖∫ τ in Set.Iic s, expCLM linB (s - τ) (projPerp (φ τ))‖ ≤
        (2 / 5 : ℝ) * C := by
  have hexp := iic_exp_integral (5 / 2) (by norm_num) s
  have hpt : ∀ τ ∈ Set.Iic s, ‖expCLM linB (s - τ) (projPerp (φ τ))‖ ≤
      (C * Real.exp (-s / 2)) * Real.exp (5 / 2 * τ) := fun τ hτ => by
    have hτ' : τ ≤ s := hτ
    calc ‖expCLM linB (s - τ) (projPerp (φ τ))‖
        ≤ Real.exp (-(s - τ) / 2) * (C * Real.exp (2 * τ)) :=
          (norm_exp_linB_le (sub_nonneg.2 hτ') _).trans
            (mul_le_mul_of_nonneg_left ((norm_projPerp_le _).trans (hbd τ (hτ'.trans hs)))
              (Real.exp_pos _).le)
      _ = C * (Real.exp (-(s - τ) / 2) * Real.exp (2 * τ)) := by ring
      _ = C * (Real.exp (-s / 2) * Real.exp (5 / 2 * τ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = (C * Real.exp (-s / 2)) * Real.exp (5 / 2 * τ) := by ring
  have hcont : Continuous (fun τ => expCLM linB (s - τ) (projPerp (φ τ))) :=
    Continuous.clm_apply ((expCLM_continuous linB).comp (continuous_const.sub continuous_id))
      (projPerp.continuous.comp hφ)
  have hint : IntegrableOn (fun τ => expCLM linB (s - τ) (projPerp (φ τ))) (Set.Iic s) :=
    (hexp.1.const_mul _).mono' hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic hpt)
  refine ⟨hint, ?_⟩
  have hw : ‖∫ τ in Set.Iic s, expCLM linB (s - τ) (projPerp (φ τ))‖ ≤
      (C * Real.exp (-s / 2)) * (Real.exp (5 / 2 * s) / (5 / 2)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hint.norm (hexp.1.const_mul _) measurableSet_Iic hpt).trans_eq ?_
    rw [integral_const_mul, hexp.2]
  have hmul := mul_le_mul_of_nonneg_left hw (Real.exp_pos (-s)).le
  have he : Real.exp (-s) * (Real.exp (-s / 2) * Real.exp (5 / 2 * s)) = Real.exp s := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsimp : Real.exp (-s) * ((C * Real.exp (-s / 2)) * (Real.exp (5 / 2 * s) / (5 / 2))) =
      (2 / 5 : ℝ) * C * Real.exp s := by
    calc Real.exp (-s) * ((C * Real.exp (-s / 2)) * (Real.exp (5 / 2 * s) / (5 / 2)))
        = (2 / 5 : ℝ) * C * (Real.exp (-s) * (Real.exp (-s / 2) * Real.exp (5 / 2 * s))) := by ring
      _ = (2 / 5 : ℝ) * C * Real.exp s := by rw [he]
  rw [hsimp] at hmul
  exact hmul.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 hs))

noncomputable def ubWPerp (y : Iic0BC) (s : ℝ) : D0 :=
  ∫ τ in Set.Iic s, expCLM linB (s - τ) (projPerp (ubRho y τ))

lemma ubWPerp_int (y : Iic0BC) {s : ℝ} (hs : s ≤ 0) :
    IntegrableOn (fun τ => expCLM linB (s - τ) (projPerp (ubRho y τ))) (Set.Iic s) :=
  (ubDuhamel_bound (ubRho_continuous y) (by positivity) (fun _ hτ => ubRho_norm y hτ) hs).1

lemma ubWPerp_deriv (y : Iic0BC) {s : ℝ} (hs : s ≤ 0) :
    HasDerivWithinAt (ubWPerp y) (linB (ubWPerp y s) + projPerp (ubRho y s)) (Set.Iic 0) s := by
  let S : ℝ := s - 1
  have hSs : S < s := by linarith
  have hS0 : S ≤ 0 := by linarith
  let vS : D0 := ubWPerp y S
  let qfn : ℝ → D0 := fun τ => expCLM linB (-τ) (projPerp (ubRho y τ))
  have hq_cont : Continuous qfn :=
    Continuous.clm_apply ((expCLM_continuous linB).comp continuous_neg)
      (projPerp.continuous.comp (ubRho_continuous y))
  have hsplit : ∀ σ ∈ Set.Icc S 0,
      ubWPerp y σ = expCLM linB (σ - S) vS + expCLM linB σ (∫ τ in S..σ, qfn τ) := by
    intro σ hσ
    have hunion : Set.Iic σ = Set.Iic S ∪ Set.Ioc S σ := (Set.Iic_union_Ioc_eq_Iic hσ.1).symm
    have hdisj : Disjoint (Set.Iic S) (Set.Ioc S σ) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h1 h2.1
    change ∫ τ in Set.Iic σ, _ = _
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      ((ubWPerp_int y hσ.2).mono_set (Set.Iic_subset_Iic.2 hσ.1))
      ((ubWPerp_int y hσ.2).mono_set Set.Ioc_subset_Iic_self)]
    congr 1
    · simp only [vS, ubWPerp]
      rw [← (expCLM linB (σ - S)).integral_comp_comm (ubWPerp_int y hS0)]
      refine setIntegral_congr_fun measurableSet_Iic fun τ _ => ?_
      have h1 : σ - τ = (σ - S) + (S - τ) := by ring
      rw [h1, expCLM_add]; rfl
    · rw [intervalIntegral.integral_of_le hσ.1,
        ← (expCLM linB σ).integral_comp_comm hq_cont.integrableOn_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
      have h1 : σ - τ = σ + (-τ) := by ring
      rw [h1, expCLM_add]; rfl
  have hd1 : HasDerivAt (fun σ => expCLM linB (σ - S) vS) (linB (expCLM linB (s - S) vS)) s :=
    expCLM_sub_hasDerivAt linB vS s S
  have hd2a : HasDerivAt (fun σ => ∫ τ in S..σ, qfn τ) (qfn s) s :=
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable S s)
      (hq_cont.stronglyMeasurableAtFilter volume (nhds s)) hq_cont.continuousAt
  have hd2 : HasDerivAt (fun σ => expCLM linB σ (∫ τ in S..σ, qfn τ))
      (linB (expCLM linB s (∫ τ in S..s, qfn τ)) + expCLM linB s (qfn s)) s :=
    expCLM_apply_hasDerivAt linB hd2a
  have hcancel : expCLM linB s (qfn s) = projPerp (ubRho y s) := by
    change (expCLM linB s * expCLM linB (-s)) (projPerp (ubRho y s)) = _
    rw [← expCLM_add, add_neg_cancel, expCLM_zero, ContinuousLinearMap.one_apply]
  have hev : ubWPerp y =ᶠ[nhdsWithin s (Set.Iic 0)] fun σ =>
      expCLM linB (σ - S) vS + expCLM linB σ (∫ τ in S..σ, qfn τ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hSs)] with σ hσ0 hσS
    exact hsplit σ ⟨hσS.le, hσ0⟩
  refine (((hd1.add hd2).hasDerivWithinAt (s := Set.Iic 0)).congr_of_eventuallyEq hev
    (hsplit s ⟨hSs.le, hs⟩)).congr_deriv ?_
  rw [hcancel, hsplit s ⟨hSs.le, hs⟩, map_add]; abel

noncomputable def ubAPlus (r : ℝ) (y : Iic0BC) (s : ℝ) : ℝ :=
  r * ‖gStar‖ - ∫ τ in s..0, Real.exp (-τ) * inner ℝ (ubRho y τ) e1

lemma ubAPlus_hasDerivAt (r : ℝ) (y : Iic0BC) (s : ℝ) :
    HasDerivAt (ubAPlus r y) (Real.exp (-s) * inner ℝ (ubRho y s) e1) s := by
  let f0 : ℝ → ℝ := fun τ => Real.exp (-τ) * inner ℝ (ubRho y τ) e1
  have hf0 : Continuous f0 :=
    (Real.continuous_exp.comp continuous_neg).mul ((ubRho_continuous y).inner continuous_const)
  have h1 : HasDerivAt (fun σ => r * ‖gStar‖ + ∫ τ in (0 : ℝ)..σ, f0 τ) (f0 s) s := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hf0.intervalIntegrable 0 s)
      (hf0.stronglyMeasurableAtFilter volume (nhds s)) hf0.continuousAt).const_add (r * ‖gStar‖)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
  simp only [ubAPlus, f0, sub_eq_add_neg]
  rw [intervalIntegral.integral_symm 0 σ, neg_neg]

lemma ubScalar_bound {φ : ℝ → D0} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ τ ≤ 0, ‖φ τ‖ ≤ C * Real.exp (2 * τ)) {s : ℝ} (hs : s ≤ 0) :
    |∫ τ in s..0, Real.exp (-τ) * inner ℝ (φ τ) e1| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hs (g := fun τ => C * Real.exp τ)
    (ae_of_all _ fun τ hτ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hi : |inner ℝ (φ τ) e1| ≤ C * Real.exp (2 * τ) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_e1, mul_one]; exact hbd τ hτ.2
      calc Real.exp (-τ) * |inner ℝ (φ τ) e1|
          ≤ Real.exp (-τ) * (C * Real.exp (2 * τ)) :=
            mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
        _ = C * (Real.exp (-τ) * Real.exp (2 * τ)) := by ring
        _ = C * Real.exp τ := by rw [← Real.exp_add]; congr 2; ring)
    ((Real.continuous_exp.intervalIntegrable s 0).const_mul C)).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
  exact mul_le_of_le_one_right hC (by linarith [Real.exp_pos s])

lemma backward_unstable_exists {r : ℝ} (hr : |r| ≤ 1 / 500) :
    ∃ gb : ℝ → D0, ContinuousOn gb (Set.Iic 0) ∧
      (∀ s ≤ 0, ‖gb s‖ ≤ 10 * |r| * Real.exp s) ∧
      ‖gb 0 - r • gStar‖ ≤ 3500 * r ^ 2 ∧
      ∀ s ≤ 0, HasDerivWithinAt gb (vfF (gb s)) (Set.Iic 0) s := by
  let Tfun : Iic0BC → ℝ → D0 := fun y s =>
    (ubAPlus r y s) • e1 + Real.exp (-s) • ubWPerp y s
  have hT_bd : ∀ (y : Iic0BC) {s : ℝ} (hs : s ≤ 0),
      ‖Tfun y s - r • gStar‖ ≤ 35 * ‖y‖ ^ 2 := fun y {s} hs => by
    have hgs : r • gStar = (r * ‖gStar‖) • e1 := by
      have hne : ‖gStar‖ ≠ 0 := by linarith [norm_gStar_bounds.1]
      simp only [e1, smul_smul]; congr 1; field_simp
    have hsp : Tfun y s - r • gStar =
        (-(∫ τ in s..0, Real.exp (-τ) * inner ℝ (ubRho y τ) e1)) • e1 +
          Real.exp (-s) • ubWPerp y s := by
      simp only [Tfun, ubAPlus, hgs, sub_smul, neg_smul]; abel
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs, abs_neg,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := ubScalar_bound (ubRho_continuous y) (by positivity)
      (fun _ hτ => ubRho_norm y hτ) hs
    have h2 : Real.exp (-s) * ‖ubWPerp y s‖ ≤ (2 / 5 : ℝ) * (25 * ‖y‖ ^ 2) :=
      (ubDuhamel_bound (ubRho_continuous y) (by positivity)
        (fun _ hτ => ubRho_norm y hτ) hs).2
    linarith
  let T : Iic0BC → Iic0BC := fun y => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : Set.Iic (0 : ℝ) => Tfun y s.1)
    (by
      have ha_c : ContinuousOn (ubAPlus r y) (Set.Iic 0) :=
        fun s _ => (ubAPlus_hasDerivAt r y s).continuousAt.continuousWithinAt
      have hw_c : ContinuousOn (ubWPerp y) (Set.Iic 0) :=
        fun s hs => (ubWPerp_deriv y hs).continuousWithinAt
      exact ((ha_c.smul continuousOn_const).add
        ((Real.continuous_exp.comp continuous_neg).continuousOn.smul hw_c)).comp_continuous
        continuous_subtype_val fun s => s.2)
    (‖r • gStar‖ + 35 * ‖y‖ ^ 2)
    (fun s => by
      have htr := norm_add_le (Tfun y s.1 - r • gStar) (r • gStar)
      rw [sub_add_cancel] at htr; linarith [hT_bd y s.2])
  let Br : Set Iic0BC := Metric.closedBall 0 (10 * |r|)
  have hmaps : Set.MapsTo T Br Br := fun y hy => by
    have hy' : ‖y‖ ≤ 10 * |r| := by simpa [Br] using hy
    simp only [Br, Metric.mem_closedBall, dist_zero_right]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    have h1 := hT_bd y s.2
    have h2 : ‖r • gStar‖ ≤ 3 * |r| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left norm_gStar_bounds.2.le (abs_nonneg r)).trans_eq
        (mul_comm _ _)
    have h3 : 35 * ‖y‖ ^ 2 ≤ 3500 * r ^ 2 := by
      have := (sq_le_sq₀ (norm_nonneg y) (by positivity)).2 hy'
      rw [mul_pow, sq_abs] at this; linarith
    have h4 : 3500 * r ^ 2 ≤ 7 * |r| := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    have htr := norm_add_le (Tfun y s.1 - r • gStar) (r • gStar)
    rw [sub_add_cancel] at htr
    change ‖Tfun y s.1‖ ≤ 10 * |r|; linarith
  have hcontr : ∀ y₁ ∈ Br, ∀ y₂ ∈ Br, dist (T y₁) (T y₂) ≤ (7 / 10 : NNReal) * dist y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂
    have hM : max ‖y₁‖ ‖y₂‖ ≤ 10 * |r| :=
      max_le (by simpa [Br] using hy₁) (by simpa [Br] using hy₂)
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    have hs : s.1 ≤ 0 := s.2
    change ‖Tfun y₁ s.1 - Tfun y₂ s.1‖ ≤ (7 / 10 : ℝ) * ‖y₁ - y₂‖
    have hi : ∀ y : Iic0BC, IntervalIntegrable
        (fun τ => Real.exp (-τ) * inner ℝ (ubRho y τ) e1) volume s.1 0 := fun y =>
      ((Real.continuous_exp.comp continuous_neg).mul
        ((ubRho_continuous y).inner continuous_const)).intervalIntegrable s.1 0
    have hsp : Tfun y₁ s.1 - Tfun y₂ s.1 =
        (-(∫ τ in s.1..0, Real.exp (-τ) * inner ℝ ((ubRho y₁ - ubRho y₂) τ) e1)) • e1 +
          Real.exp (-s.1) •
            (∫ τ in Set.Iic s.1, expCLM linB (s.1 - τ) (projPerp ((ubRho y₁ - ubRho y₂) τ))) := by
      have h1 : ubAPlus r y₁ s.1 - ubAPlus r y₂ s.1 =
          -(∫ τ in s.1..0, Real.exp (-τ) * inner ℝ ((ubRho y₁ - ubRho y₂) τ) e1) := by
        have hs0 : ubAPlus r y₁ s.1 - ubAPlus r y₂ s.1 =
            -((∫ τ in s.1..0, Real.exp (-τ) * inner ℝ (ubRho y₁ τ) e1) -
              ∫ τ in s.1..0, Real.exp (-τ) * inner ℝ (ubRho y₂ τ) e1) := by
          simp only [ubAPlus]; ring
        rw [hs0, ← intervalIntegral.integral_sub (hi y₁) (hi y₂)]
        congr 1
        exact intervalIntegral.integral_congr fun τ _ => by
          simp only [Pi.sub_apply, inner_sub_left, mul_sub]
      have h2 : ubWPerp y₁ s.1 - ubWPerp y₂ s.1 =
          ∫ τ in Set.Iic s.1, expCLM linB (s.1 - τ) (projPerp ((ubRho y₁ - ubRho y₂) τ)) := by
        simpa only [ubWPerp, Pi.sub_apply, map_sub] using
          (integral_sub (ubWPerp_int y₁ hs) (ubWPerp_int y₂ hs)).symm
      simp only [Tfun]; rw [← h1, ← h2, sub_smul, smul_sub]; abel
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs, abs_neg,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    let K := 25 * max ‖y₁‖ ‖y₂‖ * ‖y₁ - y₂‖
    have hc_sub : Continuous (ubRho y₁ - ubRho y₂) :=
      (ubRho_continuous y₁).sub (ubRho_continuous y₂)
    have h1 := ubScalar_bound hc_sub (by positivity)
      (fun _ hτ => ubRho_diff y₁ y₂ hτ) hs
    have h2 := (ubDuhamel_bound hc_sub (by positivity)
      (fun _ hτ => ubRho_diff y₁ y₂ hτ) hs).2
    have hK_le : (7 / 5 : ℝ) * K ≤ (7 / 10 : ℝ) * ‖y₁ - y₂‖ := by
      have : max ‖y₁‖ ‖y₂‖ ≤ 1 / 50 := by linarith
      simp only [K]; nlinarith [norm_nonneg (y₁ - y₂)]
    linarith
  have hcw : ContractingWith (7 / 10 : NNReal) (hmaps.restrict T Br Br) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => hcontr a.1 a.2 b.1 b.2⟩
  have : CompleteSpace Br := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty Br := ⟨⟨0, by simp [Br, abs_nonneg]⟩⟩
  let ysub : Br := ContractingWith.fixedPoint (hmaps.restrict T Br Br) hcw
  let y : Iic0BC := ysub.1
  have hy_eq : T y = y := congrArg Subtype.val hcw.fixedPoint_isFixedPt
  have hy_mem : y ∈ Br := ysub.2
  have hy_norm : ‖y‖ ≤ 10 * |r| := by
    simpa only [Br, Metric.mem_closedBall, dist_zero_right] using hy_mem
  have hy_pt : ∀ (s : ℝ) (hs : s ≤ 0), y ⟨s, hs⟩ = Tfun y s := fun s hs => by
    conv_lhs => rw [← hy_eq]
    rfl
  let gb : ℝ → D0 := fun s => Real.exp s • (ubAPlus r y s • e1) + ubWPerp y s
  have hgb_eq : ∀ (s : ℝ) (hs : s ≤ 0), gb s = Real.exp s • y ⟨s, hs⟩ := fun s hs => by
    rw [hy_pt s hs]
    simp only [gb, Tfun, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  refine ⟨gb, ?_, ?_, ?_, ?_⟩
  · exact (Real.continuous_exp.smul
      (y.continuous.comp continuous_clampIic0)).continuousOn.congr fun σ hσ => by
        have hσ' : σ ≤ 0 := hσ
        rw [hgb_eq σ hσ']
        change Real.exp σ • y ⟨σ, hσ'⟩ = Real.exp σ • y ⟨min σ 0, min_le_right σ 0⟩
        simp only [min_eq_left hσ']
  · intro s hs
    rw [hgb_eq s hs, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((y.norm_coe_le_norm _).trans hy_norm) (Real.exp_pos s).le
  · have h0 : gb 0 = Tfun y 0 := by
      rw [hgb_eq 0 le_rfl, Real.exp_zero, one_smul, hy_pt 0 le_rfl]
    rw [h0]
    refine (hT_bd y le_rfl).trans ?_
    have := (sq_le_sq₀ (norm_nonneg y) (by positivity)).2 hy_norm
    rw [mul_pow, sq_abs] at this; linarith
  · intro s hs
    have h1 := (((Real.hasDerivAt_exp s).mul
      (ubAPlus_hasDerivAt r y s)).smul_const e1).hasDerivWithinAt (s := Set.Iic 0)
    have hsum := h1.add (ubWPerp_deriv y hs)
    have hw_orth : inner ℝ (ubWPerp y s) e1 = 0 := by
      rw [ubWPerp, ← real_inner_comm _ e1]
      have hcomm := ((innerSL ℝ e1).integral_comp_comm (ubWPerp_int y hs)).symm
      refine hcomm.trans ?_
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ _ => by
        change inner ℝ e1 (expCLM linB (s - τ) (projPerp (ubRho y τ))) = 0
        rw [real_inner_comm _ e1]; exact exp_linB_orth _ (projPerp_orth _)
    have hBw : linB (ubWPerp y s) = linA (ubWPerp y s) := by
      change linA (ubWPerp y s) - (2 : ℝ) • (inner ℝ e1 (ubWPerp y s)) • e1 = _
      rw [real_inner_comm _ e1, hw_orth, zero_smul, smul_zero, sub_zero]
    have hvf : vfF (gb s) =
        (Real.exp s * ubAPlus r y s +
          Real.exp s * (Real.exp (-s) * inner ℝ (ubRho y s) e1)) • e1 +
          (linB (ubWPerp y s) + projPerp (ubRho y s)) := by
      have hρs : ubRho y s = remR (gb s) := by rw [ubRho_of_nonpos y hs, hgb_eq s hs]
      have hvf_sp : vfF (gb s) = linA (gb s) + remR (gb s) := by simp only [remR, add_sub_cancel]
      have hAgb : linA (gb s) = (Real.exp s * ubAPlus r y s) • e1 + linA (ubWPerp y s) := by
        simp only [gb, map_add, map_smul, linA_e1, smul_smul]
      have hrem_sp : remR (gb s) = (inner ℝ (ubRho y s) e1) • e1 + projPerp (ubRho y s) := by
        rw [← hρs]
        change ubRho y s = (inner ℝ (ubRho y s) e1) • e1 +
          (ubRho y s - (inner ℝ e1 (ubRho y s)) • e1)
        rw [real_inner_comm (ubRho y s) e1]; abel
      have hexp1 : Real.exp s * (Real.exp (-s) * inner ℝ (ubRho y s) e1) =
          inner ℝ (ubRho y s) e1 := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hvf_sp, hAgb, hrem_sp, hBw, hexp1, add_smul]; abel
    exact (hsum.congr (fun σ _ => by simp only [gb, smul_smul, Pi.add_apply, Pi.mul_apply])
      (by simp only [gb, smul_smul, Pi.add_apply, Pi.mul_apply])).congr_deriv hvf.symm

lemma forward_ode_step (x₀ : D0) :
    ∃ u : ℝ → D0, ContinuousOn u (Set.Icc 0 (1 / 52)) ∧ u 0 = x₀ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (1 / 52), HasDerivWithinAt u (vfF (u s)) (Set.Icc 0 (1 / 52)) s := by
  let Iτ := Set.Icc (0 : ℝ) (1 / 52)
  let Y := Iτ →ᵇ D0
  let P : Y → Y := fun y => BoundedContinuousFunction.mkOfCompact
    ⟨fun s : Iτ => x₀ + ∫ τ in (0 : ℝ)..s.1,
        vfF (y ⟨max 0 (min (1 / 52) τ), le_max_left _ _,
          max_le (by norm_num) (min_le_left _ _)⟩),
      by
        have hc : Continuous (fun τ : ℝ =>
            vfF (y ⟨max 0 (min (1 / 52) τ), le_max_left _ _,
              max_le (by norm_num) (min_le_left _ _)⟩)) :=
          vfF_lipschitz.continuous.comp (y.continuous.comp
            ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk
              fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩))
        exact continuous_const.add
          ((intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0).comp
            continuous_subtype_val)⟩
  have hcw : ContractingWith (1 / 2 : NNReal) P := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    let f1 : ℝ → D0 := fun τ => vfF (y₁ ⟨max 0 (min (1 / 52) τ), le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩)
    let f2 : ℝ → D0 := fun τ => vfF (y₂ ⟨max 0 (min (1 / 52) τ), le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩)
    have hc1 : Continuous f1 := vfF_lipschitz.continuous.comp (y₁.continuous.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
    have hc2 : Continuous f2 := vfF_lipschitz.continuous.comp (y₂.continuous.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
    change ‖(x₀ + ∫ τ in (0 : ℝ)..s.1, f1 τ) - (x₀ + ∫ τ in (0 : ℝ)..s.1, f2 τ)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (hc1.intervalIntegrable 0 s.1) (hc2.intervalIntegrable 0 s.1)]
    refine (intervalIntegral.norm_integral_le_of_norm_le s.2.1
      (g := fun _ => 26 * ‖y₁ - y₂‖)
      (ae_of_all _ fun τ _ => by
        refine (vfF_lipschitz.norm_sub_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_left ((y₁ - y₂).norm_coe_le_norm _) (by norm_num))
      (intervalIntegrable_const : IntervalIntegrable _ volume 0 s.1)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hs2 : s.1 ≤ 1 / 52 := s.2.2
    have hc : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    nlinarith [norm_nonneg (y₁ - y₂)]
  let y : Y := hcw.fixedPoint P
  have hfp : P y = y := hcw.fixedPoint_isFixedPt
  let f : ℝ → D0 := fun τ => vfF (y ⟨max 0 (min (1 / 52) τ), le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩)
  have hfc : Continuous f := vfF_lipschitz.continuous.comp (y.continuous.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
  let u : ℝ → D0 := fun s => x₀ + ∫ τ in (0 : ℝ)..s, f τ
  have hu_eq : ∀ s (hs : s ∈ Iτ), u s = y ⟨s, hs⟩ := fun s hs => by
    have hy : (P y) ⟨s, hs⟩ = y ⟨s, hs⟩ := congrArg (fun q : Y => q ⟨s, hs⟩) hfp
    rw [← hy]
    change x₀ + ∫ τ in (0 : ℝ)..s, f τ = x₀ + ∫ τ in (0 : ℝ)..s,
      vfF (y ⟨max 0 (min (1 / 52) τ), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
    rfl
  refine ⟨u, (continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hfc.intervalIntegrable a b) 0)).continuousOn,
    by simp [u], fun s hs => ?_⟩
  have hd : HasDerivAt u (f s) s := by
    simpa [u] using (intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 s)
      (hfc.stronglyMeasurableAtFilter volume (nhds s)) hfc.continuousAt).const_add x₀
  have hfs : f s = vfF (u s) := by
    simp only [f, hu_eq s hs, min_eq_right hs.2, max_eq_right hs.1]
  exact hfs ▸ hd.hasDerivWithinAt

lemma forward_ode_exists (x₀ : D0) :
    ∃ gf : ℝ → D0, gf 0 = x₀ ∧ ∀ s ≥ 0, HasDerivWithinAt gf (vfF (gf s)) (Set.Ici 0) s := by
  let step : D0 → ℝ → D0 := fun x => Classical.choose (forward_ode_step x)
  have hstep : ∀ x, ContinuousOn (step x) (Set.Icc 0 (1 / 52)) ∧ step x 0 = x ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (1 / 52),
        HasDerivWithinAt (step x) (vfF (step x s)) (Set.Icc 0 (1 / 52)) s :=
    fun x => Classical.choose_spec (forward_ode_step x)
  let seq : ℕ → ℝ → D0 := fun k =>
    Nat.rec (step x₀) (fun _ prev => step (prev (1 / 52))) k
  let τ : ℝ := 1 / 52
  have hτ : 0 < τ := by norm_num
  have hseq_match : ∀ k, seq (k + 1) 0 = seq k τ := fun k => (hstep _).2.1
  have hseq_deriv : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) τ,
      HasDerivWithinAt (seq k) (vfF (seq k s)) (Set.Icc 0 τ) s := fun k => by
    cases k <;> exact (hstep _).2.2
  let gf : ℝ → D0 := fun s =>
    let k := ⌊s / τ⌋₊
    seq k (s - k * τ)
  have hgf_on : ∀ (k : ℕ), ∀ s ∈ Set.Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ),
      gf s = seq k (s - k * τ) := by
    intro k s hs
    by_cases hlt : s < ((k + 1 : ℕ) : ℝ) * τ
    · have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg k) hτ.le) hs.1
      have hk : ⌊s / τ⌋₊ = k := (Nat.floor_eq_iff (div_nonneg hs0 hτ.le)).2
        ⟨(le_div_iff₀ hτ).2 hs.1, (div_lt_iff₀ hτ).2 (by push_cast at hlt; exact hlt)⟩
      simp [gf, hk]
    · have heq : s = ((k + 1 : ℕ) : ℝ) * τ := le_antisymm hs.2 (le_of_not_gt hlt)
      subst heq
      have hk : ⌊((k + 1 : ℕ) : ℝ) * τ / τ⌋₊ = k + 1 := by
        rw [mul_div_cancel_right₀ _ hτ.ne']; exact Nat.floor_natCast (k + 1)
      have hsub : ((k + 1 : ℕ) : ℝ) * τ - (k : ℝ) * τ = τ := by push_cast; ring
      simp only [gf, hk]; rw [sub_self, hseq_match k, hsub]
  refine ⟨gf, by simp only [gf, zero_div, Nat.floor_zero, Nat.cast_zero, zero_mul, sub_zero]; exact (hstep x₀).2.1, fun s hs => ?_⟩
  let k := ⌊s / τ⌋₊
  have hks : (k : ℝ) * τ ≤ s ∧ s < ((k + 1 : ℕ) : ℝ) * τ :=
    ⟨(le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg hs hτ.le)),
      (div_lt_iff₀ hτ).1 (by push_cast; exact Nat.lt_floor_add_one (s / τ))⟩
  have hsk_mem : s - (k : ℝ) * τ ∈ Set.Icc 0 τ :=
    ⟨sub_nonneg.2 hks.1, by have h2 := hks.2; push_cast at h2; linarith⟩
  have hright : HasDerivWithinAt gf (vfF (gf s)) (Set.Ici s) s := by
    let Sr := Set.Icc s (((k + 1 : ℕ) : ℝ) * τ)
    have hsub : HasDerivWithinAt (fun σ : ℝ => σ - (k : ℝ) * τ) 1 Sr s := by
      simpa using ((hasDerivAt_id s).sub_const ((k : ℝ) * τ)).hasDerivWithinAt (s := Sr)
    have hmp : Set.MapsTo (fun σ : ℝ => σ - (k : ℝ) * τ) Sr (Set.Icc 0 τ) := fun σ hσ =>
      ⟨by linarith [hks.1, hσ.1], by have h2 := hσ.2; push_cast at h2; linarith⟩
    have hd := HasDerivWithinAt.scomp s (hseq_deriv k (s - (k : ℝ) * τ) hsk_mem) hsub hmp
    simp only [one_smul] at hd
    have hd' := hd.congr (fun σ hσ => hgf_on k σ ⟨hks.1.trans hσ.1, hσ.2⟩)
      (hgf_on k s ⟨hks.1, hks.2.le⟩)
    rw [← hgf_on k s ⟨hks.1, hks.2.le⟩] at hd'
    exact hd'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hks.2)
  by_cases hs0 : s = 0
  · subst hs0; exact hright
  have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hleft : HasDerivWithinAt gf (vfF (gf s)) (Set.Iic s) s := by
    by_cases hgt : (k : ℝ) * τ < s
    · let Sl := Set.Icc ((k : ℝ) * τ) s
      have hsub : HasDerivWithinAt (fun σ : ℝ => σ - (k : ℝ) * τ) 1 Sl s := by
        simpa using ((hasDerivAt_id s).sub_const ((k : ℝ) * τ)).hasDerivWithinAt (s := Sl)
      have hmp : Set.MapsTo (fun σ : ℝ => σ - (k : ℝ) * τ) Sl (Set.Icc 0 τ) := fun σ hσ =>
        ⟨sub_nonneg.2 hσ.1, by have h2 := hks.2; push_cast at h2; linarith [hσ.2]⟩
      have hd := HasDerivWithinAt.scomp s (hseq_deriv k (s - (k : ℝ) * τ) hsk_mem) hsub hmp
      simp only [one_smul] at hd
      have hd' := hd.congr (fun σ hσ => hgf_on k σ ⟨hσ.1, hσ.2.trans hks.2.le⟩)
        (hgf_on k s ⟨hks.1, hks.2.le⟩)
      rw [← hgf_on k s ⟨hks.1, hks.2.le⟩] at hd'
      exact hd'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hgt)
    · have heq : s = (k : ℝ) * τ := le_antisymm (le_of_not_gt hgt) hks.1
      have hkpos : 0 < k := by
        by_contra hk0; push Not at hk0
        have hkZ : k = 0 := Nat.le_zero.1 hk0
        rw [hkZ] at heq; simp at heq; linarith
      rcases Nat.exists_eq_succ_of_ne_zero hkpos.ne' with ⟨m, hkm⟩
      have heqm : s = ((m + 1 : ℕ) : ℝ) * τ := by rw [heq, hkm]
      have hms : (m : ℝ) * τ < s := by rw [heqm]; push_cast; linarith
      have hsm_mem : s - (m : ℝ) * τ ∈ Set.Icc 0 τ :=
        ⟨by linarith, by rw [heqm]; push_cast; linarith⟩
      let Sl := Set.Icc ((m : ℝ) * τ) s
      have hsub : HasDerivWithinAt (fun σ : ℝ => σ - (m : ℝ) * τ) 1 Sl s := by
        simpa using ((hasDerivAt_id s).sub_const ((m : ℝ) * τ)).hasDerivWithinAt (s := Sl)
      have hmp : Set.MapsTo (fun σ : ℝ => σ - (m : ℝ) * τ) Sl (Set.Icc 0 τ) := fun σ hσ =>
        ⟨sub_nonneg.2 hσ.1, by have h2 := hσ.2; rw [heqm] at h2; push_cast at h2; linarith⟩
      have hd := HasDerivWithinAt.scomp s (hseq_deriv m (s - (m : ℝ) * τ) hsm_mem) hsub hmp
      simp only [one_smul] at hd
      have hd' := hd.congr (fun σ hσ => hgf_on m σ ⟨hσ.1, heqm ▸ hσ.2⟩)
        (hgf_on m s ⟨hms.le, heqm.le⟩)
      rw [← hgf_on m s ⟨hms.le, heqm.le⟩] at hd'
      exact hd'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hms)
  have hfull : HasDerivAt gf (vfF (gf s)) s := by
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := s)]
    exact hleft.union hright
  exact hfull.hasDerivWithinAt

lemma full_unstable_curve {r : ℝ} (hr : |r| ≤ 1 / 500) :
    ∃ g : ℝ → D0, (∀ s, HasDerivAt g (vfF (g s)) s) ∧
      Tendsto g atBot (nhds 0) ∧ ‖g 0 - r • gStar‖ ≤ 3500 * r ^ 2 ∧
      (r = 0 → ∀ s, g s = 0) := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨fun _ => 0, fun s => ?_, tendsto_const_nhds, by simp, fun _ _ => rfl⟩
    have hvf0 : vfF 0 = 0 := by simpa [remR, remR_zero] using remR_zero
    simpa [hvf0] using hasDerivAt_const s (0 : D0)
  rcases backward_unstable_exists hr with ⟨gb, _, hgb_bd, hgb0, hgb_d⟩
  rcases forward_ode_exists (gb 0) with ⟨gf, hgf0, hgf_d⟩
  let g : ℝ → D0 := fun s => if s ≤ 0 then gb s else gf s
  refine ⟨g, fun s => ?_, ?_, by simpa [g] using hgb0, fun h => False.elim (hr0 h)⟩
  · rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have hg_s : g s = gb s := if_pos hlt.le
      rw [hg_s]
      exact ((hgb_d s hlt.le).congr (fun σ (hσ : σ ≤ 0) => if_pos hσ) hg_s).hasDerivAt
        (Iic_mem_nhds hlt)
    · have hg0' : g 0 = gb 0 := if_pos le_rfl
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ)), hg0']
      have hl : HasDerivWithinAt g (vfF (gb 0)) (Set.Iic 0) 0 :=
        (hgb_d 0 le_rfl).congr (fun σ (hσ : σ ≤ 0) => if_pos hσ) hg0'
      have hr' : HasDerivWithinAt g (vfF (gb 0)) (Set.Ici 0) 0 := by
        have h0d : HasDerivWithinAt gf (vfF (gb 0)) (Set.Ici 0) 0 := hgf0 ▸ hgf_d 0 le_rfl
        refine h0d.congr (fun σ (hσ : 0 ≤ σ) => ?_) (hg0'.trans hgf0.symm)
        by_cases hle : σ ≤ 0
        · have hσ0 : σ = 0 := le_antisymm hle hσ; subst hσ0; exact hg0'.trans hgf0.symm
        · exact if_neg hle
      exact hl.union hr'
    · have hg_s : g s = gf s := if_neg (not_le.2 hgt)
      rw [hg_s]
      exact (((hgf_d s hgt.le).mono Set.Ioi_subset_Ici_self).congr
        (fun σ (hσ : 0 < σ) => if_neg (not_le.2 hσ)) hg_s).hasDerivAt (Ioi_mem_nhds hgt)
  · refine squeeze_zero_norm' (eventually_atBot.2 ⟨0, fun s hs => by
      simpa [g, hs] using hgb_bd s hs⟩) ?_
    simpa using Real.tendsto_exp_atBot.const_mul (10 * |r|)

/-! Bridge between `D0` ODE solutions and `unstableManifold`. -/

noncomputable def pathOfD0 (g : D0) : Path2 :=
  mkBasedPath (primJ g) (g.1 : ℝ → E2) (primJ_zero g) (by simp [primJ_one, lat2.zero_mem])
    (Lp.memLp g.1) (fun a ha b hb hab => primJ_sub g ha hb hab)

noncomputable def tpathOfD0 (γ : Path2) (g : D0) : TPath2 γ :=
  mkTPath γ (primJ g) (g.1 : ℝ → E2) (primJ_zero g) (primJ_one g) (Lp.memLp g.1)
    (fun a ha b hb hab => primJ_sub g ha hb hab)

lemma firstVar_pathOfD0 (g : D0) (ξ : TPath2 (pathOfD0 g)) :
    firstVarVal (pathOfD0 g) ξ =
      -OMA.S_mo_419124.h1Inner 2 T2 flatMetric conn2 (pathOfD0 g)
        (tpathOfD0 (pathOfD0 g) (vfF g)) ξ := by
  have hlift : ∀ t ∈ Set.Icc (0 : ℝ) 1, liftPath (pathOfD0 g) t = primJ g t := fun _ _ => rfl
  unfold firstVarVal
  have hi1 := (Lp.memLp g.1) |> fun h_lp => memLp_inner h_lp (tpath_covVel_memLp ξ)
  have hi2 : IntegrableOn (fun t => inner ℝ (gradV (primJ g t)) (tvec ξ t)) (Set.Icc 0 1) :=
    ((contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g)).inner
      (tpath_vec_continuousOn ξ)).integrableOn_Icc
  change ∫ t in Set.Icc (0 : ℝ) 1, (inner ℝ ((g.1 : ℝ → E2) t) (tcvel ξ t) -
    inner ℝ (gradV (primJ g t)) (tvec ξ t)) = _
  rw [integral_sub hi1 hi2]
  have hgd : ∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (gradV (primJ g t)) (tvec ξ t) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        inner ℝ (greenDeriv (fun τ => gradV (primJ g τ)) t) (tcvel ξ t) :=
    (greenDeriv_ibp (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g))
      (tpath_covVel_memLp ξ) ξ.vec_zero ξ.vec_one (fun t ht => tpath_vec_eq_integral ξ ht)).symm
  rw [hgd, OMA.S_mo_419124.h1Inner, intervalIntegral.integral_of_le zero_le_one,
    (int_Ioc_eq_Icc _ _ _)]
  let wD := greenToD0 (fun t => gradV (primJ g t))
    (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g))
  have hae1 := Lp.coeFn_add (-g).1 wD.1
  have hae2 := Lp.coeFn_neg g.1
  have hae3 := (contOn_memLp (greenDeriv_continuousOn
    (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g)))).coeFn_toLp
  have hcongr : ∫ t in Set.Icc (0 : ℝ) 1,
      flatMetric.inner ((pathOfD0 g).toFun t) (tcvel (tpathOfD0 (pathOfD0 g) (vfF g)) t)
        (tcvel ξ t) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        (-inner ℝ ((g.1 : ℝ → E2) t) (tcvel ξ t) +
          inner ℝ (greenDeriv (fun s => gradV (primJ g s)) t) (tcvel ξ t)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2, hae3] with t h1 h2 h3
    have h1' : (((-g + wD).1 : ℝ → E2) t) =
        (((-g).1 : ℝ → E2) t) + ((wD.1 : ℝ → E2) t) := h1
    have h2' : (((-g).1 : ℝ → E2) t) = -((g.1 : ℝ → E2) t) := h2
    have h3' : ((wD.1 : ℝ → E2) t) = greenDeriv (fun s => gradV (primJ g s)) t := h3
    change inner ℝ (((-g + wD).1 : ℝ → E2) t) (tcvel ξ t) = _
    rw [h1', h2', h3', inner_add_left, inner_neg_left]
  have hi1' : IntegrableOn (fun t => -inner ℝ ((g.1 : ℝ → E2) t) (tcvel ξ t)) (Set.Icc 0 1) :=
    hi1.neg
  have hi3 : IntegrableOn
      (fun t => inner ℝ (greenDeriv (fun s => gradV (primJ g s)) t) (tcvel ξ t)) (Set.Icc 0 1) :=
    memLp_inner (contOn_memLp (greenDeriv_continuousOn
      (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn g)))) (tpath_covVel_memLp ξ)
  rw [hcongr, integral_add hi1' hi3, integral_neg]; ring

lemma pathOfD0_mem_unstable {g : ℝ → D0} (hgd : ∀ s, HasDerivAt g (vfF (g s)) s)
    (hlim : Tendsto g atBot (nhds 0)) :
    pathOfD0 (g 0) ∈ OMA.S_mo_419124.unstableManifold 2 T2 gM2 conn2 L2 qZero := by
  let η : ℝ → Path2 := fun s => pathOfD0 (g s)
  have hconv : ∀ (l : Filter ℝ) (g₀ : D0), Tendsto g l (nhds g₀) →
      OMA.S_mo_419124.ConvergesH1 2 T2 l η (pathOfD0 g₀) := fun l g₀ hgl => by
    have hvel : Tendsto (fun s => ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (η s) t - pvel (pathOfD0 g₀) t‖ ^ 2)
        l (nhds 0) := by
      have hn : Tendsto (fun s => ‖g s - g₀‖ ^ 2) l (nhds 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 hgl)).pow 2
      refine hn.congr fun s => ?_
      rw [d0_norm_sq]
      exact integral_congr_ae ((Lp.coeFn_sub (g s).1 g₀.1).mono fun _ ht =>
        congrArg (fun v : E2 => ‖v‖ ^ 2) ht)
    have hunif : TendstoUniformlyOn (fun s t => liftPath (η s) t) (liftPath (pathOfD0 g₀))
        l (Set.Icc 0 1) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 hgl ε hε] with s hs t ht
      rw [dist_eq_norm, norm_sub_rev]
      change ‖primJ (g s) t - primJ g₀ t‖ < ε
      rw [show primJ (g s) t - primJ g₀ t = primJ (g s - g₀) t from (map_sub (primJCLM t ht) (g s) g₀).symm]
      exact (norm_primJ_le _ ht).trans_lt (by simpa [dist_eq_norm] using hs)
    exact convergesH1_of_lifts hunif hvel
  refine ⟨η, ⟨fun s => hconv (nhds s) (g s) (hgd s).continuousAt,
    fun s => tpathOfD0 (η s) (vfF (g s)), fun s t ht f hf => ?_, fun s ξ => ?_⟩,
    fun _ _ => rfl, ?_⟩
  · have hfc : ContDiff ℝ ∞ (f ∘ πT) := contMDiff_T2_iff.1 hf
    have hjt : HasDerivAt (fun σ => primJ (g σ) t) (primJ (vfF (g s)) t) s :=
      (primJCLM t ht).hasFDerivAt.comp_hasDerivAt s (hgd s)
    have hcomp := (hfc.differentiable (by simp) (primJ (g s) t)).hasFDerivAt.comp_hasDerivAt s hjt
    exact hcomp.congr_deriv (dirDiff_T2 f hf (primJ (g s) t) (primJ (vfF (g s)) t)).symm
  · have hfv := hasFirstVar_L2 (η s) ξ
    rw [firstVar_pathOfD0 (g s) ξ] at hfv; exact hfv
  · have h0 := hconv atBot 0 hlim
    have hveq : (pvel (pathOfD0 0)) =ᵐ[μI] pvel qZero := by
      exact Lp.coeFn_zero E2 2 μI
    intro f hf
    rcases h0 f hf with ⟨hu, hv⟩
    refine ⟨hu.congr_right fun t ht => by
      simp [pathOfD0, qZero, mkBasedPath, show primJ 0 t = 0 from map_zero (primJCLM t ht)],
      hv.congr fun s => setIntegral_congr_ae measurableSet_Icc
        (((ae_restrict_iff' measurableSet_Icc).1 hveq).mono fun t hti ht => by
          have h0t : (((0 : L2E) : ℝ → E2) t) = 0 := hti ht
          have h1 : OMA.S_mo_419124.dirDiff 2 f ((pathOfD0 0).toFun t) ((pathOfD0 0).vel t) = 0 :=
            (dirDiff_T2 f hf (primJ 0 t) (((0 : L2E) : ℝ → E2) t)).trans
              (by rw [h0t]; exact map_zero _)
          have h2 : OMA.S_mo_419124.dirDiff 2 f (qZero.toFun t) (qZero.vel t) = 0 :=
            (dirDiff_T2 f hf 0 0).trans (map_zero _)
          rw [h1, h2])⟩

lemma qZero_mem_unstable :
    qZero ∈ OMA.S_mo_419124.unstableManifold 2 T2 gM2 conn2 L2 qZero := by
  rcases full_unstable_curve (r := 0) (by norm_num) with ⟨g, hgd, hlim, _, hg0⟩
  rcases pathOfD0_mem_unstable hgd hlim with ⟨η, hfl, hη0, hbot⟩
  refine ⟨η, hfl, fun t ht => ?_, hbot⟩
  rw [hη0 t ht, hg0 rfl 0]
  simp [pathOfD0, qZero, mkBasedPath, show primJ 0 t = 0 from map_zero (primJCLM t ht)]

noncomputable def xiScaled (ε : ℝ) : TPath2 qZero :=
  mkTPath qZero (fun t => ε • mkE2 (Real.sin (Real.pi * t)) 0) (fun t => ε • gStarFun t)
    (ext_E2 (by simp) (by simp)) (ext_E2 (by simp) (by simp)) ((contOn_memLp gStarFun_cont.continuousOn).const_smul ε)
    (fun a _ b _ _ => by
      rw [intervalIntegral.integral_smul, ← smul_sub, ← gStarFun_integral b, ← gStarFun_integral a]
      have h1 : IntervalIntegrable gStarFun volume 0 a := gStarFun_cont.intervalIntegrable 0 a
      have h2 : IntervalIntegrable gStarFun volume a b := gStarFun_cont.intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left])

lemma xiScaled_inTangentUnstable {ε : ℝ} (hε : 0 < ε) :
    OMA.S_mo_419124.InTangentUnstable 2 T2 gM2 conn2 L2 qZero qZero (xiScaled ε) := by
  let δ : ℝ := 1 / (500 * ε)
  have hδ : 0 < δ := by positivity
  have hcurve : ∀ r : ℝ, ∃ g : ℝ → D0,
      (|r| < δ → (∀ s, HasDerivAt g (vfF (g s)) s) ∧ Tendsto g atBot (nhds 0) ∧
        ‖g 0 - (r * ε) • gStar‖ ≤ 3500 * (r * ε) ^ 2) := fun r => by
    by_cases hr : |r| < δ
    · have hre : |r * ε| ≤ 1 / 500 := by
        rw [abs_mul, abs_of_pos hε]
        have := mul_lt_mul_of_pos_right hr hε
        simp only [δ] at this
        have hsimp : 1 / (500 * ε) * ε = 1 / 500 := by field_simp
        linarith
      rcases full_unstable_curve hre with ⟨g, hgd, hlim, h0, _⟩
      exact ⟨g, fun _ => ⟨hgd, hlim, h0⟩⟩
    · exact ⟨fun _ => 0, fun h => False.elim (hr h)⟩
  let gc : ℝ → D0 := fun r => Classical.choose (hcurve r) 0
  let σ : ℝ → Path2 := fun r => if r = 0 then qZero else pathOfD0 (gc r)
  have hσ_bd : ∀ r, r ≠ 0 → |r| < δ →
      ‖gc r - (r * ε) • gStar‖ ≤ 3500 * ε ^ 2 * r ^ 2 := fun r _ hr => by
    have h := (Classical.choose_spec (hcurve r) hr).2.2
    linarith [show 3500 * (r * ε) ^ 2 = 3500 * ε ^ 2 * r ^ 2 by ring]
  refine ⟨δ, σ, hδ, if_pos rfl, fun r hr => ?_, fun t ht f hf => ?_, fun f hf => ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0; dsimp only [σ]; rw [if_pos rfl]; exact qZero_mem_unstable
    · simp only [σ, if_neg hr0]
      have ⟨hgd, hlim, _⟩ := Classical.choose_spec (hcurve r) hr
      exact pathOfD0_mem_unstable hgd hlim
  · have hfc : ContDiff ℝ ∞ (f ∘ πT) := contMDiff_T2_iff.1 hf
    have hzt : HasDerivAt (fun r : ℝ =>
        if r = 0 then (0 : E2) else primJ (gc r) t)
        (tvec (xiScaled ε) t) 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
        (lt_min hδ (show 0 < c / (3500 * ε ^ 2 + 1) by positivity))] with r hr
      have hr' : |r| < min δ (c / (3500 * ε ^ 2 + 1)) := by simpa using hr
      by_cases hr0 : r = 0
      · simp [hr0]
      simp only [zero_add, if_neg hr0, Real.norm_eq_abs]
      have hvec : r • tvec (xiScaled ε) t = primJ ((r * ε) • gStar) t := by
        rw [show primJ ((r * ε) • gStar) t = (r * ε) • primJ gStar t from
          map_smul (primJCLM t ht) (r * ε) gStar, primJ_gStar ht]
        change r • (ε • mkE2 (Real.sin (Real.pi * t)) 0) = _; rw [smul_smul]
      simp only [↓reduceIte, sub_zero]
      have h2 : 3500 * ε ^ 2 * r ^ 2 ≤ c * |r| := by
        have hrr := (lt_of_lt_of_le hr' (min_le_right _ _)).le
        have hm := mul_le_mul_of_nonneg_right hrr (show 0 ≤ 3500 * ε ^ 2 + 1 by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at hm
        have hc1 : 3500 * ε ^ 2 * |r| ≤ c := by nlinarith [abs_nonneg r]
        have hsq' : 3500 * ε ^ 2 * r ^ 2 = (3500 * ε ^ 2 * |r|) * |r| := by
          have hra : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
          rw [hra]; ring
        rw [hsq']
        exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg r)
      have hsubp : primJ (gc r) t - r • tvec (xiScaled ε) t =
          primJ (gc r - (r * ε) • gStar) t := by
        rw [hvec]; exact (map_sub (primJCLM t ht) (gc r) ((r * ε) • gStar)).symm
      rw [hsubp]
      exact ((norm_primJ_le _ ht).trans
        (hσ_bd r hr0 (lt_of_lt_of_le hr' (min_le_left _ _)))).trans h2
    have hdf0 : HasFDerivAt (f ∘ πT) (fderiv ℝ (f ∘ πT) 0) (if (0 : ℝ) = 0 then (0 : E2) else primJ (gc 0) t) :=
      by rw [if_pos rfl]; exact (hfc.differentiable (by simp) 0).hasFDerivAt
    have hcomp := hdf0.comp_hasDerivAt 0 hzt
    have heq : (fun r => f ((σ r).toFun t)) =
        (f ∘ πT) ∘ fun r => if r = 0 then (0 : E2) else primJ (gc r) t := by
      ext r; by_cases hr0 : r = 0 <;> simp [σ, hr0, qZero, pathOfD0, mkBasedPath]
    rw [heq]
    exact hcomp.congr_deriv (dirDiff_T2 f hf 0 (tvec (xiScaled ε) t)).symm
  · have hfc : ContDiff ℝ ∞ (f ∘ πT) := contMDiff_T2_iff.1 hf
    let K : Set E2 := Metric.closedBall 0 1
    have hdf2 : ContDiff ℝ ∞ (fderiv ℝ (f ∘ πT)) := hfc.fderiv_right (by simp)
    rcases (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn
        (hdf2.continuous_fderiv (by simp)).continuousOn with ⟨M2, hM2⟩
    let L0 := fderiv ℝ (f ∘ πT) 0
    have hL_lip : ∀ u ∈ K, ‖fderiv ℝ (f ∘ πT) u - L0‖ ≤ |M2| * ‖u‖ := fun u hu => by
      simpa using Convex.norm_image_sub_le_of_norm_fderiv_le (s := K)
        (fun w _ => hdf2.differentiable (by simp) w)
        (fun w hw => (hM2 w hw).trans (le_abs_self M2))
        (convex_closedBall 0 1) (Metric.mem_closedBall_self zero_le_one) hu
    have hder_xi : ∀ t : ℝ,
        deriv (fun τ => OMA.S_mo_419124.dirDiff 2 f (qZero.toFun τ) (tvec (xiScaled ε) τ)) t =
          L0 (ε • gStarFun t) := fun t => by
      have heq : (fun τ => OMA.S_mo_419124.dirDiff 2 f (qZero.toFun τ) (tvec (xiScaled ε) τ)) =
          fun τ => L0 (ε • mkE2 (Real.sin (Real.pi * τ)) 0) := by
        exact funext fun τ => dirDiff_T2 f hf 0 (ε • mkE2 (Real.sin (Real.pi * τ)) 0)
      rw [heq]
      have hd : HasDerivAt (fun τ => mkE2 (Real.sin (Real.pi * τ)) 0) (gStarFun t) t := by
        refine hasDerivAt_mkE2 ((by simpa using (hasDerivAt_id t).const_mul Real.pi : HasDerivAt (fun τ => Real.pi * τ) Real.pi t).sin.congr_deriv (by ring)) (hasDerivAt_const t 0)
      exact (L0.hasFDerivAt.comp_hasDerivAt t (hd.const_smul ε)).deriv
    have hC : ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
        r⁻¹ ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1,
          (OMA.S_mo_419124.dirDiff 2 f ((σ r).toFun t) ((σ r).vel t) -
            OMA.S_mo_419124.dirDiff 2 f (qZero.toFun t) (qZero.vel t) -
            r * deriv (fun τ =>
              OMA.S_mo_419124.dirDiff 2 f (qZero.toFun τ) ((xiScaled ε).vec τ)) t) ^ 2) ≤
        C * r ^ 2 := by
      let A1 : ℝ := 3500 * ε ^ 2
      let A2 : ℝ := 10 * ε
      refine ⟨2 * ‖L0‖ ^ 2 * A1 ^ 2 + 2 * |M2| ^ 2 * A2 ^ 4, by positivity, ?_⟩
      have hδ1 : 0 < min δ (1 / (A2 + 1)) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ1)] with r hrne hr
      have hr0 : r ≠ 0 := hrne
      have hrδ : |r| < δ := (by simpa using hr : |r| < _).trans_le (min_le_left _ _)
      have hr2 : |r| < 1 / (A2 + 1) := (by simpa using hr : |r| < _).trans_le (min_le_right _ _)
      let gr : D0 := gc r
      have hgr_diff : ‖gr - (r * ε) • gStar‖ ≤ A1 * r ^ 2 := hσ_bd r hr0 hrδ
      have hgr_norm : ‖gr‖ ≤ A2 * |r| := by
        have htr := norm_add_le (gr - (r * ε) • gStar) ((r * ε) • gStar)
        simp only [sub_add_cancel] at htr
        have hgs : ‖(r * ε) • gStar‖ ≤ 3 * ε * |r| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
          have hgs3 : ‖gStar‖ < 3 := norm_gStar_bounds.2
          have hmr := mul_le_mul_of_nonneg_right hgs3.le (mul_nonneg (abs_nonneg r) hε.le)
          linarith
        have hrε : |r| * ε ≤ 1 / 500 := by
          have := mul_lt_mul_of_pos_right hrδ hε
          have hs : δ * ε = 1 / 500 := by simp only [δ]; field_simp
          linarith
        have h1 : A1 * r ^ 2 ≤ 7 * ε * |r| := by
          have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
          calc A1 * r ^ 2 = 3500 * (|r| * ε) * (ε * |r|) := by rw [hr2]; dsimp only [A1]; ring
            _ ≤ 3500 * (1 / 500) * (ε * |r|) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrε (by norm_num))
                (by positivity)
            _ = 7 * ε * |r| := by ring
        linarith [show A2 * |r| = 10 * ε * |r| by simp [A2]]
      have hgr1 : ‖gr‖ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hr2.le (show 0 ≤ A2 + 1 by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith [abs_nonneg r]
      simp only [σ, if_neg hr0]
      have hae_gs : (((r * ε) • gStar).1 : ℝ → E2) =ᵐ[μI] fun t => r • (ε • gStarFun t) := by
        filter_upwards [Lp.coeFn_smul (r * ε) gStar.1,
          (contOn_memLp gStarFun_cont.continuousOn).coeFn_toLp] with t h1 h2
        exact (h1.trans (congrArg ((r * ε) • ·) h2)).trans (mul_smul r ε _)
      let dg : D0 := gr - (r * ε) • gStar
      have hae_bd : ∀ᵐ t ∂μI,
          (OMA.S_mo_419124.dirDiff 2 f ((pathOfD0 gr).toFun t) (pvel (pathOfD0 gr) t) -
            OMA.S_mo_419124.dirDiff 2 f (qZero.toFun t) (pvel qZero t) -
            r * deriv (fun τ =>
              OMA.S_mo_419124.dirDiff 2 f (qZero.toFun τ) (tvec (xiScaled ε) τ)) t) ^ 2 ≤
          2 * ‖L0‖ ^ 2 * ‖(dg.1 : ℝ → E2) t‖ ^ 2 +
            2 * (|M2| ^ 2 * (A2 * |r|) ^ 2) * ‖(gr.1 : ℝ → E2) t‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub gr.1 ((r * ε) • gStar).1, hae_gs,
          ae_restrict_mem measurableSet_Icc] with t hsub hgs ht
        rw [hder_xi t]
        have hq0 : OMA.S_mo_419124.dirDiff 2 f (qZero.toFun t) (pvel qZero t) = 0 :=
          (dirDiff_T2 f hf 0 0).trans (map_zero _)
        rw [hq0, sub_zero]
        change (OMA.S_mo_419124.dirDiff 2 f (πT (primJ gr t)) ((gr.1 : ℝ → E2) t) -
          r * L0 (ε • gStarFun t)) ^ 2 ≤ _
        rw [dirDiff_T2 f hf]
        let Lt := fderiv ℝ (f ∘ πT) (primJ gr t)
        have hsp : Lt ((gr.1 : ℝ → E2) t) - r * L0 (ε • gStarFun t) =
            L0 ((dg.1 : ℝ → E2) t) + (Lt - L0) ((gr.1 : ℝ → E2) t) := by
          have hdgt : (dg.1 : ℝ → E2) t = (gr.1 : ℝ → E2) t - r • (ε • gStarFun t) := by
            change ((gr - (r * ε) • gStar).1 : ℝ → E2) t = _
            exact hsub.trans (congrArg ((gr.1 : ℝ → E2) t - ·) hgs)
          have hL0 : L0 ((dg.1 : ℝ → E2) t) = L0 ((gr.1 : ℝ → E2) t) - r * L0 (ε • gStarFun t) := by
            rw [hdgt, map_sub, map_smul, smul_eq_mul]
          rw [hL0, sub_apply]; ring
        rw [hsp]
        have hb1 : |L0 ((dg.1 : ℝ → E2) t)| ≤ ‖L0‖ * ‖(dg.1 : ℝ → E2) t‖ := L0.le_opNorm _
        have hb2 : |(Lt - L0) ((gr.1 : ℝ → E2) t)| ≤
            (|M2| * (A2 * |r|)) * ‖(gr.1 : ℝ → E2) t‖ := by
          refine ((Lt - L0).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          have hmem : primJ gr t ∈ K := by
            simpa [K] using (norm_primJ_le gr ht).trans hgr1
          exact (hL_lip _ hmem).trans
            (mul_le_mul_of_nonneg_left ((norm_primJ_le gr ht).trans hgr_norm) (abs_nonneg M2))
        have hs1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hb1
        have hs2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hb2
        rw [sq_abs, mul_pow] at hs1; rw [sq_abs, mul_pow, mul_pow] at hs2
        nlinarith [sq_nonneg (L0 ((dg.1 : ℝ → E2) t) - (Lt - L0) ((gr.1 : ℝ → E2) t))]
      have hi1 : Integrable (fun t => ‖(dg.1 : ℝ → E2) t‖ ^ 2) μI :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp dg.1).1).1 (Lp.memLp dg.1)
      have hi2 : Integrable (fun t => ‖(gr.1 : ℝ → E2) t‖ ^ 2) μI :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp gr.1).1).1 (Lp.memLp gr.1)
      have hir : Integrable (fun t => 2 * ‖L0‖ ^ 2 * ‖(dg.1 : ℝ → E2) t‖ ^ 2 +
          2 * (|M2| ^ 2 * (A2 * |r|) ^ 2) * ‖(gr.1 : ℝ → E2) t‖ ^ 2) μI :=
        (hi1.const_mul _).add (hi2.const_mul _)
      have hil : Integrable (fun t =>
          (OMA.S_mo_419124.dirDiff 2 f ((pathOfD0 gr).toFun t) (pvel (pathOfD0 gr) t) -
            OMA.S_mo_419124.dirDiff 2 f (qZero.toFun t) (pvel qZero t) -
            r * deriv (fun τ =>
              OMA.S_mo_419124.dirDiff 2 f (qZero.toFun τ) (tvec (xiScaled ε) τ)) t) ^ 2) μI :=
        hir.mono' (((((pathOfD0 gr).vel_measurable f hf).sub (qZero.vel_measurable f hf)).sub
          (by simp_rw [hder_xi]; exact ((continuous_const : Continuous fun _ : ℝ => r).mul
            (L0.continuous.comp ((continuous_const : Continuous fun _ : ℝ => ε).smul
              gStarFun_cont))).aestronglyMeasurable)).pow 2)
          (hae_bd.mono fun t ht => by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      have hint : ∫ t in Set.Icc (0 : ℝ) 1,
          (OMA.S_mo_419124.dirDiff 2 f ((pathOfD0 gr).toFun t) (pvel (pathOfD0 gr) t) -
            OMA.S_mo_419124.dirDiff 2 f (qZero.toFun t) (pvel qZero t) -
            r * deriv (fun τ =>
              OMA.S_mo_419124.dirDiff 2 f (qZero.toFun τ) (tvec (xiScaled ε) τ)) t) ^ 2 ≤
          (2 * ‖L0‖ ^ 2 * A1 ^ 2 + 2 * |M2| ^ 2 * A2 ^ 4) * r ^ 4 := by
        refine (integral_mono_ae hil hir hae_bd).trans ?_
        rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
          integral_const_mul, ← d0_norm_sq dg, ← d0_norm_sq gr]
        have hd2 : ‖dg‖ ^ 2 ≤ A1 ^ 2 * r ^ 4 := by
          have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hgr_diff; linarith
        have hg2 : ‖gr‖ ^ 2 ≤ A2 ^ 2 * r ^ 2 := by
          have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hgr_norm
          rw [mul_pow, sq_abs] at this; exact this
        have h1' := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 2 * ‖L0‖ ^ 2 by positivity)
        have h2' := mul_le_mul_of_nonneg_left hg2
          (show 0 ≤ 2 * (|M2| ^ 2 * (A2 * |r|) ^ 2) by positivity)
        have h2'' : 2 * (|M2| ^ 2 * (A2 * |r|) ^ 2) * (A2 ^ 2 * r ^ 2) =
            2 * |M2| ^ 2 * A2 ^ 4 * r ^ 4 := by
          have har : (A2 * |r|) ^ 2 = A2 ^ 2 * r ^ 2 := by rw [mul_pow, sq_abs]
          rw [har]; ring
        linarith
      have hif : (if r = 0 then qZero else pathOfD0 (gc r)) = pathOfD0 (gc r) := if_neg hr0
      exact (mul_le_mul_of_nonneg_left
        ((setIntegral_congr_fun measurableSet_Icc fun t _ => by rw [hif]).le.trans
          hint)
        (sq_nonneg r⁻¹)).trans_eq (by field_simp)
    rcases hC with ⟨C, _, hCev⟩
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun r _ =>
      mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)) hCev ?_
    have hcont : Tendsto (fun r : ℝ => C * r ^ 2) (nhds 0) (nhds 0) := by
      have hc0 : Continuous (fun r : ℝ => C * r ^ 2) := continuous_const.mul (continuous_pow 2)
      simpa using hc0.tendsto 0
    exact hcont.mono_left nhdsWithin_le_nhds

/-! ### Section 6. Every smooth complete metric family on `T*T²` fails -/

lemma mfderiv_mul_left (c s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => c * τ) s (1 : ℝ) = c := by
  have hd : HasDerivAt (fun τ : ℝ => c * τ) c s :=
    ((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c)
  have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => c * τ) s =
      fderiv ℝ (fun τ : ℝ => c * τ) s := mfderiv_eq_fderiv
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h0.trans hd.hasFDerivAt.fderiv)).trans (one_mul c)

lemma sq_integral_Icc01_le {q : ℝ → ℝ} (hq : Continuous q) {B : ℝ} (hB : 0 ≤ B)
    (hq0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q t) (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ≤ B) :
    ∫ t in Set.Icc (0 : ℝ) 1, q t ^ 2 ≤ B ^ 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine (intervalIntegral.integral_mono_on zero_le_one ((hq.pow 2).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)
    fun t ht => (sq_le_sq₀ (hq0 t ht) hB).2 (hbd t ht)).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

lemma exists_bound_fderiv2_on_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K) {f : E → F}
    (hf : ∀ z ∈ K, ContDiffAt ℝ 2 f z) : ∃ B : ℝ, ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B := by
  have hc : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ f) z‖) K := fun z hz => by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := (hf z hz).fderiv_right (m := (1 : ℕ∞)) (by norm_num)
    exact (h1.fderiv_right (m := (0 : ℕ∞)) (by norm_num)).continuousAt.norm.continuousWithinAt
  rcases hK.exists_bound_of_continuousOn hc with ⟨B, hB⟩
  exact ⟨B, fun z hz => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB z hz)⟩

lemma contDiffAt_snd_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}
    (hf : ContDiffAt ℝ 3 f z) (v w : E) :
    ContDiffAt ℝ 1 (fun x => fderiv ℝ (fderiv ℝ f) x v w) z := by
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ f) z := hf.fderiv_right (m := (2 : ℕ∞)) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) z :=
    h2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have ha1 : ContDiffAt ℝ 1 (fun x => fderiv ℝ (fderiv ℝ f) x v) z :=
    h1.clm_apply (contDiffAt_const (c := v))
  exact ha1.clm_apply (contDiffAt_const (c := w))

lemma c1_extend_Icc01 {φ φ' : ℝ → E2} (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc 0 1)) :
    ∃ ψ : ℝ → E2, ContDiff ℝ 1 ψ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t = φ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv ψ t = φ' t) := by
  let ψ' : ℝ → E2 := fun t => φ' (max 0 (min 1 t))
  have hψ'_cont : Continuous ψ' :=
    hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ'_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ' t = φ' t := fun t ht => by
    simp only [ψ', min_eq_right ht.2, max_eq_right ht.1]
  let ψ : ℝ → E2 := fun t => ∫ τ in (0 : ℝ)..t, ψ' τ
  have hψ_d : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hψ'_cont.intervalIntegrable 0 t)
      (hψ'_cont.stronglyMeasurableAtFilter volume (nhds t)) hψ'_cont.continuousAt
  have hψ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t = φ t := fun t ht => by
    have hcongr : ∫ τ in (0 : ℝ)..t, ψ' τ = ∫ τ in (0 : ℝ)..t, φ' τ :=
      intervalIntegral.integral_congr fun τ hτ => by
        rw [Set.uIcc_of_le ht.1] at hτ
        exact hψ'_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩
    have hftc : ∫ τ in (0 : ℝ)..t, φ' τ = φ t - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => by rw [Set.uIcc_of_le ht.1] at hτ; exact hd τ ⟨hτ.1, hτ.2.trans ht.2⟩)
        ((hc.mono fun τ hτ => ⟨hτ.1, hτ.2.trans ht.2⟩).intervalIntegrable_of_Icc ht.1)
    change ∫ τ in (0 : ℝ)..t, ψ' τ = φ t
    rw [hcongr, hftc, h0, sub_zero]
  have hψ_cd : ContDiff ℝ 1 ψ :=
    contDiff_one_iff_fderiv.2 ⟨fun t => (hψ_d t).differentiableAt, by
      have heq : fderiv ℝ ψ = fun t => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ψ' t) :=
        funext fun t => (hψ_d t).hasFDerivAt.fderiv
      rw [heq]
      exact ContinuousLinearMap.smulRightL ℝ ℝ E2 1 |>.continuous.comp hψ'_cont⟩
  refine ⟨ψ, hψ_cd, hψ_eq, fun t ht => (hψ_d t).deriv.trans (hψ'_eq t ht)⟩

lemma d0_norm_le_of_ae_bound {w : D0} {q : ℝ → E2} (hq : Continuous q) {B : ℝ} (hB : 0 ≤ B)
    (hae : (w.1 : ℝ → E2) =ᵐ[μI] q) (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖q t‖ ≤ B) :
    ‖w‖ ≤ B := by
  rw [← sq_le_sq₀ (norm_nonneg w) hB, d0_norm_sq,
    integral_congr_ae (hae.mono fun _ ht => congrArg (fun v : E2 => ‖v‖ ^ 2) ht)]
  exact sq_integral_Icc01_le hq.norm hB (fun _ _ => norm_nonneg _) hbd

lemma l2_sub_smul_norm_le (u v : L2E) {q d sf : ℝ → E2} {ε B : ℝ} (hB : 0 ≤ B)
    (hd : Continuous d) (hsf : Continuous sf)
    (hu : (u : ℝ → E2) =ᵐ[μI] q) (hqd : q =ᵐ[μI] d) (hv : (v : ℝ → E2) =ᵐ[μI] sf)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖d t - ε • sf t‖ ≤ B) :
    ‖u - ε • v‖ ≤ B := by
  rw [← sq_le_sq₀ (norm_nonneg _) hB, l2_norm_sq]
  have h1 : ∀ᵐ t ∂μI, ((u - ε • v : L2E) : ℝ → E2) t =
      (u : ℝ → E2) t - ((ε • v : L2E) : ℝ → E2) t := Lp.coeFn_sub u (ε • v)
  have h2 : ∀ᵐ t ∂μI, ((ε • v : L2E) : ℝ → E2) t = ε • (v : ℝ → E2) t := Lp.coeFn_smul ε v
  have hfg : ∀ᵐ t ∂μI, ‖((u - ε • v : L2E) : ℝ → E2) t‖ ^ 2 = ‖d t - ε • sf t‖ ^ 2 := by
    filter_upwards [h1, h2, hu, hqd, hv] with t ht1 ht2 htu htd htv
    rw [ht1, ht2, htu, htd, htv]
  rw [integral_congr_ae hfg]
  exact sq_integral_Icc01_le (hd.sub (hsf.const_smul ε)).norm hB (fun _ _ => norm_nonneg _) hbd

lemma d0_sub_smul_norm_le (g0 s : D0) {q d sf : ℝ → E2} {ε B : ℝ} (hB : 0 ≤ B)
    (hd : Continuous d) (hsf : Continuous sf)
    (hg0 : (g0.1 : ℝ → E2) =ᵐ[μI] q) (hqd : q =ᵐ[μI] d) (hs : (s.1 : ℝ → E2) =ᵐ[μI] sf)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖d t - ε • sf t‖ ≤ B) :
    ‖g0 - ε • s‖ ≤ B := by
  change ‖((g0 - ε • s : D0) : L2E)‖ ≤ B
  rw [Submodule.coe_sub, Submodule.coe_smul_of_tower]
  exact l2_sub_smul_norm_le g0.1 s.1 hB hd hsf hg0 hqd hs hbd

lemma isGeodesic_rescale {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (gm : OMA.S_mo_419124.RiemannianMetric n N) {c : ℝ → N}
    (hc : OMA.S_mo_419124.IsGeodesic n N gm c) {u : ℝ} (hu : 0 < u) :
    OMA.S_mo_419124.IsGeodesic n N gm (fun s => c (u * s)) := by
  refine ⟨hc.1.comp (contMDiff_const.mul contMDiff_id), fun a b hab Γ hΓ hΓ0 hΓbd => ?_⟩
  let Γ' : ℝ × ℝ → N := fun z => Γ (z.1, u⁻¹ * z.2)
  have hΓ' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Γ' :=
    hΓ.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff
  have hstat := hc.2 (u * a) (u * b) (mul_lt_mul_of_pos_left hab hu) Γ' hΓ'
    (fun s => by simp [Γ', hΓ0, mul_inv_cancel_left₀ hu.ne'])
    (fun r s hs => by
      have hnot : u⁻¹ * s ∉ Set.Ioo a b := fun hm =>
        hs ⟨by have := mul_lt_mul_of_pos_left hm.1 hu
               rwa [mul_inv_cancel_left₀ hu.ne'] at this,
            by have := mul_lt_mul_of_pos_left hm.2 hu
               rwa [mul_inv_cancel_left₀ hu.ne'] at this⟩
      simp [Γ', hΓbd r _ hnot, mul_inv_cancel_left₀ hu.ne'])
  have hvel : ∀ r τ, OMA.S_mo_419124.curveVel n (fun σ => Γ' (r, σ)) τ =
      u⁻¹ • OMA.S_mo_419124.curveVel n (fun σ => Γ (r, σ)) (u⁻¹ * τ) := fun r τ => by
    let f1 : ℝ → N := fun σ => Γ (r, σ)
    let f2 : ℝ → ℝ := fun σ => u⁻¹ * σ
    have hf1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) f1 (f2 τ) :=
      ((hΓ.comp (contDiff_const.prodMk contDiff_id).contMDiff) (f2 τ)).mdifferentiableAt (by simp)
    have hf2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 τ :=
      (((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ f2).contMDiff) τ).mdifferentiableAt (by simp)
    let L1 := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) f1 (f2 τ)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f1 ∘ f2) τ (1 : ℝ) =
        L1 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 τ (1 : ℝ)) := by
      rw [mfderiv_comp τ hf1 hf2]; rfl
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 τ (1 : ℝ) = u⁻¹ := mfderiv_mul_left u⁻¹ τ
    let ui : ℝ := u⁻¹
    have hsm : L1 ui = ui • L1 (1 : ℝ) := by
      have hu1 : (ui : TangentSpace 𝓘(ℝ, ℝ) (f2 τ)) =
          ui • (1 : TangentSpace 𝓘(ℝ, ℝ) (f2 τ)) := (mul_one ui).symm
      exact (congrArg L1 hu1).trans (L1.map_smul ui (1 : ℝ))
    exact hcomp.trans ((congrArg L1 hd).trans hsm)
  have hint_eq : ∀ r, (1 / 2 : ℝ) * (∫ τ in (u * a)..(u * b),
      gm.inner (Γ' (r, τ)) (OMA.S_mo_419124.curveVel n (fun σ => Γ' (r, σ)) τ)
        (OMA.S_mo_419124.curveVel n (fun σ => Γ' (r, σ)) τ)) =
      u⁻¹ * ((1 / 2 : ℝ) * ∫ s in a..b,
        gm.inner (Γ (r, s)) (OMA.S_mo_419124.curveVel n (fun σ => Γ (r, σ)) s)
          (OMA.S_mo_419124.curveVel n (fun σ => Γ (r, σ)) s)) := fun r => by
    let q : ℝ → ℝ := fun s => gm.inner (Γ (r, s))
      (OMA.S_mo_419124.curveVel n (fun σ => Γ (r, σ)) s)
      (OMA.S_mo_419124.curveVel n (fun σ => Γ (r, σ)) s)
    have hcongr : ∀ τ, gm.inner (Γ' (r, τ))
        (OMA.S_mo_419124.curveVel n (fun σ => Γ' (r, σ)) τ)
        (OMA.S_mo_419124.curveVel n (fun σ => Γ' (r, σ)) τ) = u⁻¹ ^ 2 * q (u⁻¹ * τ) := fun τ => by
      let ve : TangentSpace (𝓡 n) (Γ (r, u⁻¹ * τ)) :=
        OMA.S_mo_419124.curveVel n (fun σ => Γ (r, σ)) (u⁻¹ * τ)
      let G := gm.inner (Γ (r, u⁻¹ * τ))
      have h1 : G (u⁻¹ • ve) (u⁻¹ • ve) = u⁻¹ * G (u⁻¹ • ve) ve := (G (u⁻¹ • ve)).map_smul u⁻¹ ve
      have h2 : G (u⁻¹ • ve) ve = u⁻¹ * G ve ve :=
        congrArg (fun L => L ve) (G.map_smul u⁻¹ ve)
      rw [hvel]; change G (u⁻¹ • ve) (u⁻¹ • ve) = u⁻¹ ^ 2 * G ve ve
      rw [h1, h2]; ring
    simp_rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_left (f := q) (inv_ne_zero hu.ne')
      (a := u * a) (b := u * b)
    simp only [inv_mul_cancel_left₀ hu.ne', inv_inv, smul_eq_mul] at hsub
    rw [hsub]; have hune : u ≠ 0 := hu.ne'; field_simp; ring
  simp_rw [hint_eq] at hstat
  simpa [mul_inv_cancel_left₀ hu.ne'] using hstat.const_mul u

lemma exp_smul_eq_geodesic (gm : OMA.S_mo_419124.CompleteRiemannianMetric (2 * 2) Tstar2)
    (p : Tstar2) (w : E4) {c : ℝ → Tstar2}
    (hc : OMA.S_mo_419124.IsGeodesic (2 * 2) Tstar2 gm.toRiemannianMetric c)
    (hc0 : c 0 = p) (hcv : OMA.S_mo_419124.curveVel (2 * 2) c 0 = w) {u : ℝ} (hu : 0 ≤ u) :
    gm.exp (OMA.S_mo_419124.mkTangent (2 * 2) p (u • w)) = c u := by
  by_cases hu0 : u = 0
  · subst hu0
    have hpos := fun (v : ℝ) (hv : 0 < v) =>
      gm.exp_spec p (v • w) (fun s => c (v * s)) (isGeodesic_rescale gm.toRiemannianMetric hc hv)
        (by simpa using hc0) (by
          let f2 : ℝ → ℝ := fun s => v * s
          let L1 := mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) c (f2 0)
          have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) (c ∘ f2) 0 (1 : ℝ) =
              L1 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 0 (1 : ℝ)) := by
            have hf2d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 0 :=
              (((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ f2).contMDiff) 0).mdifferentiableAt (by simp)
            rw [mfderiv_comp (0 : ℝ) ((hc.1 (f2 0)).mdifferentiableAt (by simp)) hf2d]; rfl
          have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 0 (1 : ℝ) = v := mfderiv_mul_left v 0
          have hsm : L1 v = v • L1 (1 : ℝ) := by
            have hv1 : (v : TangentSpace 𝓘(ℝ, ℝ) (f2 0)) =
                v • (1 : TangentSpace 𝓘(ℝ, ℝ) (f2 0)) := (mul_one v).symm
            exact (congrArg L1 hv1).trans (L1.map_smul v (1 : ℝ))
          have hc0v : L1 (1 : ℝ) = w := by
            change OMA.S_mo_419124.curveVel (2 * 2) c (v * 0) = w
            rw [mul_zero]; exact hcv
          exact hcomp.trans ((congrArg L1 hd).trans (hsm.trans
            (congrArg (fun z : E4 => v • z) hc0v))))
    have hl1 : Tendsto (fun v : ℝ => gm.exp (OMA.S_mo_419124.mkTangent (2 * 2) p (v • w)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (gm.exp (OMA.S_mo_419124.mkTangent (2 * 2) p ((0 : ℝ) • w)))) := by
      have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) ∞
          (fun v : ℝ => gm.exp (OMA.S_mo_419124.mkTangent (2 * 2) p (v • w))) :=
        gm.exp_smooth.comp (contMDiff_mkTangent_Tstar.2
          ⟨contMDiff_const, (contDiff_id.smul contDiff_const).contMDiff⟩)
      exact hsm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hl2 : Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds (c 0)) :=
      hc.1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun v : ℝ => gm.exp (OMA.S_mo_419124.mkTangent (2 * 2) p (v • w)))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)] c := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      simpa using hpos v hv
    exact tendsto_nhds_unique (hl1.congr' hev) hl2
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    simpa using gm.exp_spec p (u • w) (fun s => c (u * s))
      (isGeodesic_rescale gm.toRiemannianMetric hc hup) (by simpa using hc0) (by
          let f2 : ℝ → ℝ := fun s => u * s
          let L1 := mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) c (f2 0)
          have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) (c ∘ f2) 0 (1 : ℝ) =
              L1 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 0 (1 : ℝ)) := by
            have hf2d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 0 :=
              (((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ f2).contMDiff) 0).mdifferentiableAt (by simp)
            rw [mfderiv_comp (0 : ℝ) ((hc.1 (f2 0)).mdifferentiableAt (by simp)) hf2d]; rfl
          have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f2 0 (1 : ℝ) = u := mfderiv_mul_left u 0
          have hsm : L1 u = u • L1 (1 : ℝ) := by
            have hv1 : (u : TangentSpace 𝓘(ℝ, ℝ) (f2 0)) =
                u • (1 : TangentSpace 𝓘(ℝ, ℝ) (f2 0)) := (mul_one u).symm
            exact (congrArg L1 hv1).trans (L1.map_smul u (1 : ℝ))
          have hc0v : L1 (1 : ℝ) = w := by
            change OMA.S_mo_419124.curveVel (2 * 2) c (u * 0) = w
            rw [mul_zero]; exact hcv
          exact hcomp.trans ((congrArg L1 hd).trans (hsm.trans
            (congrArg (fun z : E4 => u • z) hc0v))))

lemma t2_chart0_hasDerivAt {f : ℝ → T2} (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f) (hf0 : f 0 = 0) :
    HasDerivAt (chartT2 0 ∘ f) (OMA.S_mo_419124.curveVel 2 f 0) 0 := by
  have hmd : HasFDerivAt (chartAt E2 (f 0) ∘ f) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0) 0 :=
    (((hf 0).mdifferentiableAt (by simp)).hasMFDerivAt).2.hasFDerivAt (by simp)
  have h0s : (0 : T2) ∈ (chartT2 0).source := ⟨0, self_mem_cube2 0, map_zero πT⟩
  have hmem := mem_chart_source E2 (f 0)
  have hlinv : (chartAt E2 (f 0)).symm (chartAt E2 (f 0) (f 0)) = f 0 :=
    (chartAt E2 (f 0)).left_inv hmem
  have hπ : πT (chartAt E2 (f 0) (f 0)) = f 0 := hlinv
  have htr := chartT2_trans_eventuallyEq (repT2 (f 0)) 0
    ((chartAt E2 (f 0)).map_source hmem) (by rw [hπ, hf0]; exact h0s)
  have hcomp : ContinuousAt (chartAt E2 (f 0) ∘ f) 0 :=
    ((chartAt E2 (f 0)).continuousAt hmem).comp hf.continuous.continuousAt
  let c0 : E2 := chartT2 0 (f 0) - chartAt E2 (f 0) (f 0)
  have hev : (chartT2 0 ∘ f) =ᶠ[nhds 0] fun u => (chartAt E2 (f 0) ∘ f) u + c0 := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt E2 (f 0)).open_source.mem_nhds hmem), hcomp.eventually htr] with u hu1 hu2
    have hlu : chartT2 0 ((chartAt E2 (f 0)).symm (chartAt E2 (f 0) (f u))) =
        chartT2 0 (f u) := congrArg (chartT2 0) ((chartAt E2 (f 0)).left_inv hu1)
    have hu2' : chartT2 0 ((chartAt E2 (f 0)).symm (chartAt E2 (f 0) (f u))) =
        chartAt E2 (f 0) (f u) +
          (chartT2 0 ((chartAt E2 (f 0)).symm (chartAt E2 (f 0) (f 0))) -
            chartAt E2 (f 0) (f 0)) := hu2
    rw [hlu, hlinv] at hu2'
    exact hu2'
  let v0 : E2 := OMA.S_mo_419124.curveVel 2 f 0
  have hd : HasDerivAt (chartAt E2 (f 0) ∘ f) v0 0 :=
    hmd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
  exact (hd.add_const c0).congr_of_eventuallyEq hev

lemma t2_chart0_contDiffAt {Φ : ℝ × ℝ → T2} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ)
    {z : ℝ × ℝ} (hz : Φ z ∈ (chartT2 0).source) :
    ContDiffAt ℝ ∞ (chartT2 0 ∘ Φ) z := by
  have hmem := mem_chart_source E2 (Φ z)
  have hlinv : (chartAt E2 (Φ z)).symm (chartAt E2 (Φ z) (Φ z)) = Φ z :=
    (chartAt E2 (Φ z)).left_inv hmem
  have hπ : πT (chartAt E2 (Φ z) (Φ z)) = Φ z := hlinv
  have htr := chartT2_trans_eventuallyEq (repT2 (Φ z)) 0
    ((chartAt E2 (Φ z)).map_source hmem) (by rwa [hπ])
  have hm := hΦ z
  rw [contMDiffAt_iff] at hm
  have hbase : ContDiffAt ℝ ∞ (chartAt E2 (Φ z) ∘ Φ) z := hm.2.contDiffAt (by simp)
  let c0 : E2 := chartT2 0 (Φ z) - chartAt E2 (Φ z) (Φ z)
  have hev : (chartT2 0 ∘ Φ) =ᶠ[nhds z] fun w => (chartAt E2 (Φ z) ∘ Φ) w + c0 := by
    filter_upwards [hΦ.continuous.continuousAt.preimage_mem_nhds
      ((chartAt E2 (Φ z)).open_source.mem_nhds hmem),
      hbase.continuousAt.eventually htr] with w hw1 hw2
    have hlw : chartT2 0 ((chartAt E2 (Φ z)).symm (chartAt E2 (Φ z) (Φ w))) =
        chartT2 0 (Φ w) := congrArg (chartT2 0) ((chartAt E2 (Φ z)).left_inv hw1)
    have hw2' : chartT2 0 ((chartAt E2 (Φ z)).symm (chartAt E2 (Φ z) (Φ w))) =
        chartAt E2 (Φ z) (Φ w) +
          (chartT2 0 ((chartAt E2 (Φ z)).symm (chartAt E2 (Φ z) (Φ z))) -
            chartAt E2 (Φ z) (Φ z)) := hw2
    rw [hlw, hlinv] at hw2'
    exact hw2'
  have hconst : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => c0) z := contDiff_const.contDiffAt
  exact (hbase.add hconst).congr_of_eventuallyEq hev

lemma metric_family_taylor (g : OMA.S_mo_419124.SmoothCompleteMetricFamily (2 * 2) Tstar2) :
    let p₀ : Tstar2 := (0, 0)
    let w₀ : E4 := equiv4 (mkE2 1 0, 0)
    let Φ : ℝ × ℝ → T2 := fun z =>
      cb2.proj ((g.metric z.1).exp (OMA.S_mo_419124.mkTangent (2 * 2) p₀ (z.2 • w₀)))
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ ∧
      ∃ (u₁ M₂ C₀ : ℝ), 0 < u₁ ∧ u₁ ≤ 1 ∧ 0 ≤ M₂ ∧ 0 ≤ C₀ ∧
        ∀ ε, 0 < ε → ε ≤ u₁ →
          ∃ φ : ℝ → E2, ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ φ 1 = 0 ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, πT (φ t) = Φ (t, ε * Real.sin (Real.pi * t))) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t 1| ≤ M₂ * Real.pi ^ 2 * ε ^ 2 * t ^ 2) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t - ε • gStarFun t‖ ≤ C₀ * ε ^ 2) := by
  intro p₀ w₀ Φ
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ := by
    have hsec : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 (2 * 2)).tangent ∞
        (fun z : ℝ × ℝ => OMA.S_mo_419124.mkTangent (2 * 2) p₀ (z.2 • w₀)) :=
      contMDiff_mkTangent_Tstar.2 ⟨contMDiff_const, (contDiff_snd.smul contDiff_const).contMDiff⟩
    have hpair : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 (2 * 2)).tangent) ∞
        (fun z : ℝ × ℝ => (z.1, OMA.S_mo_419124.mkTangent (2 * 2) p₀ (z.2 • w₀))) :=
      contDiff_fst.contMDiff.prodMk hsec
    exact cb2.proj_smooth.comp (g.exp_family_smooth.comp hpair)
  refine ⟨hΦ, ?_⟩
  have hΦ0 : ∀ t, Φ (t, 0) = 0 := fun t => by
    rcases (g.metric t).geodesic_unique p₀ w₀ with ⟨c, ⟨hcg, hc0, hcv⟩, _⟩
    have := exp_smul_eq_geodesic (g.metric t) p₀ w₀ hcg hc0 hcv le_rfl
    dsimp only [Φ]; rw [this, hc0]; rfl
  have hΦ_slice : ∀ t, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun u => Φ (t, u)) := fun t =>
    hΦ.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hΦ_du : ∀ t, OMA.S_mo_419124.curveVel 2 (fun u => Φ (t, u)) 0 = mkE2 1 0 := fun t => by
    rcases (g.metric t).geodesic_unique p₀ w₀ with ⟨c, ⟨hcg, hc0, hcv⟩, _⟩
    have h1 := (t2_chart0_hasDerivAt (hΦ_slice t) (hΦ0 t)).hasDerivWithinAt (s := Set.Ici 0)
    have hpc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (cb2.proj ∘ c) := cb2.proj_smooth.comp hcg.1
    have hpc0 : (cb2.proj ∘ c) 0 = 0 := by dsimp only [Function.comp_apply]; rw [hc0]; rfl
    have hvel_pc : OMA.S_mo_419124.curveVel 2 (cb2.proj ∘ c) 0 = mkE2 1 0 := by
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Prod.fst ∘ c) 0 1 = mkE2 1 0
      rw [mfderiv_comp 0 ((contMDiff_proj_Tstar (c 0)).mdifferentiableAt (by simp))
        ((hcg.1 0).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
      have hcv' : mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * 2)) c 0 1 = w₀ := hcv
      rw [hcv', mfderiv_proj_Tstar]; exact ext_E2 (by simp [w₀, equiv4]) (by simp [w₀, equiv4])
    have h2 : HasDerivWithinAt (chartT2 0 ∘ (cb2.proj ∘ c)) (mkE2 1 0) (Set.Ici 0) 0 := by
      rw [← hvel_pc]
      exact (t2_chart0_hasDerivAt hpc hpc0).hasDerivWithinAt (s := Set.Ici 0)
    have hcongr : HasDerivWithinAt (chartT2 0 ∘ fun u => Φ (t, u)) (mkE2 1 0) (Set.Ici 0) 0 :=
      h2.congr
        (fun u hu => by
          dsimp only [Function.comp_apply, Φ]
          rw [exp_smul_eq_geodesic (g.metric t) p₀ w₀ hcg hc0 hcv hu])
        (by
          dsimp only [Function.comp_apply, Φ]
          rw [exp_smul_eq_geodesic (g.metric t) p₀ w₀ hcg hc0 hcv le_rfl])
    let v1 : E2 := OMA.S_mo_419124.curveVel 2 (fun u => Φ (t, u)) 0
    have h1' : HasDerivWithinAt (chartT2 0 ∘ fun u => Φ (t, u)) v1 (Set.Ici 0) 0 := h1
    have heq := UniqueDiffWithinAt.eq (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.2 le_rfl))
      h1'.hasFDerivWithinAt hcongr.hasFDerivWithinAt
    have h1app := congrArg (fun L : ℝ →L[ℝ] E2 => L 1) heq
    have h1e : v1 = mkE2 1 0 := by
      simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_apply_eq_self, one_smul] using h1app
    exact h1e
  let U : Set (ℝ × ℝ) := Φ ⁻¹' (chartT2 0).source
  have hU_open : IsOpen U := (chartT2 0).open_source.preimage hΦ.continuous
  have h0_mem : (0 : T2) ∈ (chartT2 0).source := ⟨0, self_mem_cube2 0, map_zero πT⟩
  have hsubU : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ U := by
    rintro ⟨t, u⟩ ⟨_, hu⟩
    have hu0 : u = 0 := hu
    subst hu0; simp only [U, Set.mem_preimage, hΦ0 t]; exact h0_mem
  rcases generalized_tube_lemma isCompact_Icc isCompact_singleton hU_open hsubU with
    ⟨V1, V2, hV1o, hV2o, hI1, h02, hVV⟩
  rcases Metric.isOpen_iff.1 hV2o 0 (h02 rfl) with ⟨δ, hδ, hδV⟩
  let u₁ : ℝ := min 1 (δ / 2)
  have hu₁_pos : 0 < u₁ := lt_min zero_lt_one (half_pos hδ)
  have hrect : ∀ z ∈ V1 ×ˢ Metric.ball (0 : ℝ) δ, z ∈ U := fun z hz => hVV ⟨hz.1, hδV hz.2⟩
  let Ψ : ℝ × ℝ → E2 := chartT2 0 ∘ Φ
  have hΨ_smooth : ∀ z ∈ V1 ×ˢ Metric.ball (0 : ℝ) δ, ContDiffAt ℝ ∞ Ψ z :=
    fun z hz => t2_chart0_contDiffAt hΦ (hrect z hz)
  have hΨ0 : ∀ t, Ψ (t, 0) = 0 := fun t => by
    change chartT2 0 (Φ (t, 0)) = 0
    rw [hΦ0 t, ← map_zero πT, chartT2_apply_πT (self_mem_cube2 0)]
  have hΨ_du : ∀ t ∈ V1, fderiv ℝ Ψ (t, 0) (0, 1) = mkE2 1 0 := fun t ht => by
    have hz : (t, (0 : ℝ)) ∈ V1 ×ˢ Metric.ball 0 δ := ⟨ht, Metric.mem_ball_self hδ⟩
    have hd1 : HasDerivAt (fun u => Ψ (t, u)) (fderiv ℝ Ψ (t, 0) (0, 1)) 0 :=
      (((hΨ_smooth _ hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id 0))).congr_deriv rfl
    have hd2 : HasDerivAt (fun u => Ψ (t, u)) (mkE2 1 0) 0 := by
      rw [← hΦ_du t]; exact t2_chart0_hasDerivAt (hΦ_slice t) (hΦ0 t)
    exact hd1.unique hd2
  have hΨ_dt : ∀ t ∈ V1, fderiv ℝ Ψ (t, 0) (1, 0) = 0 := fun t ht => by
    have hz : (t, (0 : ℝ)) ∈ V1 ×ˢ Metric.ball 0 δ := ⟨ht, Metric.mem_ball_self hδ⟩
    have hd1 : HasDerivAt (fun τ => Ψ (τ, 0)) (fderiv ℝ Ψ (t, 0) (1, 0)) t :=
      (((hΨ_smooth _ hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))).congr_deriv rfl
    simp_rw [hΨ0] at hd1
    exact hd1.unique (hasDerivAt_const t 0)
  have hΨ_d2 : ∀ t ∈ V1, fderiv ℝ (fderiv ℝ Ψ) (t, 0) (0, 1) (1, 0) = 0 := fun t ht => by
    have hz : (t, (0 : ℝ)) ∈ V1 ×ˢ Metric.ball 0 δ := ⟨ht, Metric.mem_ball_self hδ⟩
    have hcd2 : ContDiffAt ℝ 2 Ψ (t, 0) :=
      (hΨ_smooth _ hz).of_le (WithTop.coe_le_coe.2 le_top)
    have hsymm : fderiv ℝ (fderiv ℝ Ψ) (t, 0) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ Ψ) (t, 0) (1, 0) (0, 1) :=
      (hcd2.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)
    rw [hsymm]
    have hd2 : DifferentiableAt ℝ (fderiv ℝ Ψ) (t, 0) :=
      (hcd2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by simp)
    have hpair_d : HasDerivAt (fun τ : ℝ => (τ, (0 : ℝ))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
    have hd : HasDerivAt (fun τ => fderiv ℝ Ψ (τ, 0) (0, 1))
        (fderiv ℝ (fderiv ℝ Ψ) (t, 0) (1, 0) (0, 1)) t :=
      ((ContinuousLinearMap.apply ℝ E2 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t
        (hd2.hasFDerivAt.comp_hasDerivAt t hpair_d)).congr_deriv rfl
    have hev : (fun τ => fderiv ℝ Ψ (τ, 0) (0, 1)) =ᶠ[nhds t] fun _ => mkE2 1 0 := by
      filter_upwards [hV1o.mem_nhds ht] with τ hτ using hΨ_du τ hτ
    exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t (mkE2 1 0))
  let Krect : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc (-u₁) u₁
  have hKsub : ∀ z ∈ Krect, z ∈ V1 ×ˢ Metric.ball (0 : ℝ) δ := fun z hz =>
    ⟨hI1 hz.1, by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hu1d : u₁ ≤ δ / 2 := min_le_right _ _
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  rcases exists_bound_fderiv2_on_compact (isCompact_Icc.prod isCompact_Icc)
    (fun z hz => (hΨ_smooth z (hKsub z hz)).of_le (WithTop.coe_le_coe.2 le_top)) with ⟨B2, hB2⟩
  let g2 : ℝ × ℝ → E2 := fun z => fderiv ℝ (fderiv ℝ Ψ) z (0, 1) (1, 0)
  have hg2_c1 : ∀ z ∈ Krect, ContDiffAt ℝ 1 g2 z := fun z hz =>
    contDiffAt_snd_eval ((hΨ_smooth z (hKsub z hz)).of_le (WithTop.coe_le_coe.2 le_top)) (0, 1)
      (1, 0)
  have hg2_fcont : ContinuousOn (fun z => ‖fderiv ℝ g2 z‖) Krect := fun z hz =>
    ((hg2_c1 z hz).fderiv_right (m := (0 : ℕ∞))
      (by norm_num)).continuousAt.norm.continuousWithinAt
  rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg2_fcont with ⟨B3, hB3'⟩
  have hB3 : ∀ z ∈ Krect, ‖fderiv ℝ g2 z‖ ≤ B3 := fun z hz =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB3' z hz)
  let M2 : ℝ := |B2| + 1
  let M3 : ℝ := |B3| + 1
  have hdu_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (-u₁) u₁,
      ‖fderiv ℝ Ψ (t, u) (0, 1) - mkE2 1 0‖ ≤ M2 * |u| := fun t ht u hu => by
    let g1 : ℝ → E2 := fun v => fderiv ℝ Ψ (t, v) (0, 1)
    have hgd : ∀ v ∈ Set.Icc (-u₁) u₁,
        HasDerivAt g1 (fderiv ℝ (fderiv ℝ Ψ) (t, v) (0, 1) (0, 1)) v := fun v hv => by
      have hc2 : ContDiffAt ℝ 2 Ψ (t, v) :=
        (hΨ_smooth (t, v) (hKsub (t, v) ⟨ht, hv⟩)).of_le (WithTop.coe_le_coe.2 le_top)
      have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) (t, v) :=
        (hc2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by simp)
      exact ((ContinuousLinearMap.apply ℝ E2 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt v
        (hd.hasFDerivAt.comp_hasDerivAt v
          ((hasDerivAt_const v t).prodMk (hasDerivAt_id v)))).congr_deriv rfl
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g1) (s := Set.Icc (-u₁) u₁) (C := M2)
      (fun v hv => (hgd v hv).hasDerivWithinAt)
      (fun v hv => by
        have hb : ‖fderiv ℝ (fderiv ℝ Ψ) (t, v)‖ ≤ M2 := by
          linarith [hB2 (t, v) ⟨ht, hv⟩, le_abs_self B2]
        have hn01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
        calc ‖fderiv ℝ (fderiv ℝ Ψ) (t, v) (0, 1) (0, 1)‖
            ≤ ‖fderiv ℝ (fderiv ℝ Ψ) (t, v) (0, 1)‖ * 1 := by
              simpa using (fderiv ℝ (fderiv ℝ Ψ) (t, v) (0, 1)).le_opNorm (0, 1)
          _ ≤ ‖fderiv ℝ (fderiv ℝ Ψ) (t, v)‖ := by
              simpa using (fderiv ℝ (fderiv ℝ Ψ) (t, v)).le_opNorm (0, 1)
          _ ≤ M2 := hb)
      (convex_Icc _ _) ⟨by linarith [hu₁_pos], hu₁_pos.le⟩ hu
    simpa only [g1, hΨ_du t (hI1 ht), sub_zero, Real.norm_eq_abs] using hmvt
  have hΨ1_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (-u₁) u₁,
      |Ψ (t, u) 1| ≤ M2 * u ^ 2 := fun t ht u hu => by
    let g0 : ℝ → ℝ := fun v => Ψ (t, v) 1
    have hgd : ∀ v ∈ Set.Icc (-u₁) u₁, HasDerivAt g0 (fderiv ℝ Ψ (t, v) (0, 1) 1) v := fun v hv => by
      have hd := ((hΨ_smooth (t, v) (hKsub (t, v) ⟨ht, hv⟩)).differentiableAt (by simp))
      exact ((coordCLM 1).hasFDerivAt.comp_hasDerivAt v
        (hd.hasFDerivAt.comp_hasDerivAt v
          ((hasDerivAt_const v t).prodMk (hasDerivAt_id v)))).congr_deriv rfl
    have hseg : ∀ v ∈ Set.uIcc 0 u, v ∈ Set.Icc (-u₁) u₁ := fun v hv => by
      rcases Set.mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hu.1, hu₁_pos], by linarith [hu.2, hu₁_pos]⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g0) (s := Set.uIcc 0 u) (C := M2 * |u|)
      (fun v hv => (hgd v (hseg v hv)).hasDerivWithinAt)
      (fun v hv => by
        have hvabs : |v| ≤ |u| := by
          rcases Set.mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
        have h1 : |fderiv ℝ Ψ (t, v) (0, 1) 1| =
            |(fderiv ℝ Ψ (t, v) (0, 1) - mkE2 1 0) 1| := by simp
        rw [Real.norm_eq_abs, h1]
        exact ((abs_coord_le_norm _ 1).trans (hdu_bd t ht v (hseg v hv))).trans
          (mul_le_mul_of_nonneg_left hvabs (by positivity)))
      (convex_uIcc 0 u) Set.left_mem_uIcc Set.right_mem_uIcc
    have hg00 : g0 0 = 0 := by simp [g0, hΨ0 t]
    simp only [hg00, sub_zero, Real.norm_eq_abs] at hmvt
    simpa [g0, mul_assoc, ← sq, sq_abs] using hmvt
  have hdt_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (-u₁) u₁,
      ‖fderiv ℝ Ψ (t, u) (1, 0)‖ ≤ M3 * u ^ 2 := fun t ht u hu => by
    have hseg : ∀ v ∈ Set.uIcc 0 u, v ∈ Set.Icc (-u₁) u₁ := fun v hv => by
      rcases Set.mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hu.1, hu₁_pos], by linarith [hu.2, hu₁_pos]⟩
    have hd2_bd : ∀ v ∈ Set.Icc (-u₁) u₁,
        ‖fderiv ℝ (fderiv ℝ Ψ) (t, v) (0, 1) (1, 0)‖ ≤ M3 * |v| := fun v hv => by
      let q2 : ℝ → E2 := fun w => g2 (t, w)
      have hqd : ∀ w ∈ Set.Icc (-u₁) u₁, HasDerivAt q2 (fderiv ℝ g2 (t, w) (0, 1)) w :=
        fun w hw =>
          (((hg2_c1 (t, w) ⟨ht, hw⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w
            ((hasDerivAt_const w t).prodMk (hasDerivAt_id w))).congr_deriv rfl
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := q2) (s := Set.Icc (-u₁) u₁) (C := M3)
        (fun w hw => (hqd w hw).hasDerivWithinAt)
        (fun w hw => by
          have hb : ‖fderiv ℝ g2 (t, w)‖ ≤ M3 := by
            linarith [hB3 (t, w) ⟨ht, hw⟩, le_abs_self B3]
          calc ‖fderiv ℝ g2 (t, w) (0, 1)‖
              ≤ ‖fderiv ℝ g2 (t, w)‖ := by
                simpa using (fderiv ℝ g2 (t, w)).le_opNorm ((0 : ℝ), (1 : ℝ))
            _ ≤ M3 := hb)
        (convex_Icc _ _) ⟨by linarith [hu₁_pos], hu₁_pos.le⟩ hv
      simpa only [q2, g2, hΨ_d2 t (hI1 ht), sub_zero, Real.norm_eq_abs] using hm
    let q1 : ℝ → E2 := fun v => fderiv ℝ Ψ (t, v) (1, 0)
    have hq1d : ∀ v ∈ Set.Icc (-u₁) u₁,
        HasDerivAt q1 (fderiv ℝ (fderiv ℝ Ψ) (t, v) (0, 1) (1, 0)) v := fun v hv => by
      have hc2 : ContDiffAt ℝ 2 Ψ (t, v) :=
        (hΨ_smooth (t, v) (hKsub (t, v) ⟨ht, hv⟩)).of_le (WithTop.coe_le_coe.2 le_top)
      have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) (t, v) :=
        (hc2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by simp)
      exact ((ContinuousLinearMap.apply ℝ E2 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt v
        (hd.hasFDerivAt.comp_hasDerivAt v
          ((hasDerivAt_const v t).prodMk (hasDerivAt_id v)))).congr_deriv rfl
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := q1) (s := Set.uIcc 0 u) (C := M3 * |u|)
      (fun v hv => (hq1d v (hseg v hv)).hasDerivWithinAt)
      (fun v hv => by
        have hvabs : |v| ≤ |u| := by
          rcases Set.mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
        exact (hd2_bd v (hseg v hv)).trans (mul_le_mul_of_nonneg_left hvabs (by positivity)))
      (convex_uIcc 0 u) Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [q1, hΨ_dt t (hI1 ht), mul_assoc, ← sq, sq_abs] using hm
  refine ⟨u₁, M2, M3 + Real.pi * M2, hu₁_pos, min_le_left _ _, by positivity, by positivity,
    fun ε hε hεu => ?_⟩
  -- Build `φ` smooth on a neighborhood of `[0, 1]` using `Ψ (t, ε * sin (π * t))`
  let φ : ℝ → E2 := fun t => Ψ (t, ε * Real.sin (Real.pi * t))
  have hmem_u : ∀ t : ℝ, ε * Real.sin (Real.pi * t) ∈ Set.Icc (-u₁) u₁ := fun t => by
    have : |ε * Real.sin (Real.pi * t)| ≤ u₁ := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)).trans hεu
    exact abs_le.1 this
  let φ' : ℝ → E2 := fun t =>
    fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (1, 0) +
      (ε * Real.pi * Real.cos (Real.pi * t)) •
        fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (0, 1)
  have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht => by
    have hsin_d : HasDerivAt (fun τ => ε * Real.sin (Real.pi * τ))
        (ε * Real.pi * Real.cos (Real.pi * t)) t :=
      ((((hasDerivAt_id t).const_mul Real.pi).sin).const_mul ε).congr_deriv
        (by simp only [id_eq]; ring)
    have hsc : HasDerivAt (fun τ => (τ, ε * Real.sin (Real.pi * τ)))
        (1, ε * Real.pi * Real.cos (Real.pi * t)) t :=
      (hasDerivAt_id t).prodMk hsin_d
    let L := fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t))
    have hd := ((hΨ_smooth _ (hKsub _ ⟨ht, hmem_u t⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hsc
    refine hd.congr_deriv ?_
    have hsp : ((1 : ℝ), ε * Real.pi * Real.cos (Real.pi * t)) =
        ((1 : ℝ), (0 : ℝ)) + (ε * Real.pi * Real.cos (Real.pi * t)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    change L (1, ε * Real.pi * Real.cos (Real.pi * t)) =
      L (1, 0) + (ε * Real.pi * Real.cos (Real.pi * t)) • L (0, 1)
    rw [hsp, map_add, map_smul]
  have hφ'_cont : ContinuousOn φ' (Set.Icc 0 1) := by
    have hγc : Continuous (fun t : ℝ => (t, ε * Real.sin (Real.pi * t))) :=
      continuous_id.prodMk (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))
    have hfΨ : ContinuousOn (fderiv ℝ Ψ) Krect := fun z hz => by
      have hc1 : ContDiffAt ℝ 1 Ψ z :=
        (hΨ_smooth z (hKsub z hz)).of_le (WithTop.coe_le_coe.2 le_top)
      exact (hc1.fderiv_right (m := (0 : ℕ∞)) (by norm_num)).continuousAt.continuousWithinAt
    have hcomp : ContinuousOn (fun t : ℝ => fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)))
        (Set.Icc 0 1) := hfΨ.comp hγc.continuousOn fun t ht => ⟨ht, hmem_u t⟩
    have h1 : ContinuousOn (fun t => fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (1, 0))
        (Set.Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ E2 ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hcomp
    have h2 : ContinuousOn (fun t => fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (0, 1))
        (Set.Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ E2 ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hcomp
    have hcoef : Continuous (fun t : ℝ => ε * Real.pi * Real.cos (Real.pi * t)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact h1.add (hcoef.continuousOn.smul h2)
  have hφ0 : φ 0 = 0 := by simp [φ, hΨ0]
  have hφ1 : φ 1 = 0 := by simp [φ, hΨ0]
  rcases c1_extend_Icc01 hφ0 hφ1 hφ_d hφ'_cont with ⟨φc, hφc_cd, hφc_eq, hφc_der⟩
  refine ⟨φc, hφc_cd,
    (hφc_eq 0 ⟨le_rfl, zero_le_one⟩).trans hφ0,
    (hφc_eq 1 ⟨zero_le_one, le_rfl⟩).trans hφ1,
    fun t ht => by
      rw [hφc_eq t ht]; exact (chartT2 0).left_inv (hrect _ (hKsub _ ⟨ht, hmem_u t⟩)),
    fun t ht => by
      rw [hφc_eq t ht]
      refine (hΨ1_bd t ht _ (hmem_u t)).trans ?_
      have hsin : (Real.sin (Real.pi * t)) ^ 2 ≤ (Real.pi * t) ^ 2 :=
        sq_le_sq.2 Real.abs_sin_le_abs
      calc M2 * (ε * Real.sin (Real.pi * t)) ^ 2
          = M2 * ε ^ 2 * (Real.sin (Real.pi * t)) ^ 2 := by ring
        _ ≤ M2 * ε ^ 2 * (Real.pi * t) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = M2 * Real.pi ^ 2 * ε ^ 2 * t ^ 2 := by ring,
    fun t ht => by
      rw [hφc_der t ht]
      have hsp : (fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (1, 0) +
          (ε * Real.pi * Real.cos (Real.pi * t)) •
            fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (0, 1)) - ε • gStarFun t =
          fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (1, 0) +
            (ε * Real.pi * Real.cos (Real.pi * t)) •
              (fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (0, 1) - mkE2 1 0) := by
        have : ε • gStarFun t = (ε * Real.pi * Real.cos (Real.pi * t)) • mkE2 1 0 :=
          ext_E2 (by simp [gStarFun]; ring) (by simp [gStarFun])
        rw [this, smul_sub]; abel
      rw [hsp]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (1, 0)‖ ≤ M3 * ε ^ 2 :=
        (hdt_bd t ht _ (hmem_u t)).trans (by
          rw [mul_pow, ← mul_assoc]
          exact mul_le_of_le_one_right (mul_nonneg (show 0 ≤ M3 by positivity) (sq_nonneg ε))
            (sq_le_one_of_abs (Real.abs_sin_le_one _)))
      have h2 : ‖(ε * Real.pi * Real.cos (Real.pi * t)) •
          (fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (0, 1) - mkE2 1 0)‖ ≤
          Real.pi * M2 * ε ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        have ha : |ε * Real.pi * Real.cos (Real.pi * t)| ≤ ε * Real.pi := by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        have hb : ‖fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (0, 1) - mkE2 1 0‖ ≤ M2 * ε :=
          (hdu_bd t ht _ (hmem_u t)).trans (by
            rw [abs_mul, abs_of_pos hε]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)) (by positivity))
        calc |ε * Real.pi * Real.cos (Real.pi * t)| *
              ‖fderiv ℝ Ψ (t, ε * Real.sin (Real.pi * t)) (0, 1) - mkE2 1 0‖
            ≤ (ε * Real.pi) * (M2 * ε) := mul_le_mul ha hb (norm_nonneg _) (by positivity)
          _ = Real.pi * M2 * ε ^ 2 := by ring
      linarith [show (M3 + Real.pi * M2) * ε ^ 2 = M3 * ε ^ 2 + Real.pi * M2 * ε ^ 2 by ring]⟩

/-! Lifting any flow line in `Wᵘ(qZero)` to `g : ℝ → D0` solving `g' = vfF ∘ g`. -/

lemma lift_unstable_flow {γ' : Path2}
    (hγ' : γ' ∈ OMA.S_mo_419124.unstableManifold 2 T2 gM2 conn2 L2 qZero) :
    ∃ g : ℝ → D0, (∀ s, HasDerivAt g (vfF (g s)) s) ∧
      Tendsto g atBot (nhds 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, primJ (g 0) t = liftPath γ' t) ∧
      (g 0).1 =ᵐ[μI] pvel γ' := by
  rcases hγ' with ⟨η, ⟨hη_cont, dEta, hdEta_pt, hdEta_var⟩, hη0, hη_bot⟩
  have hzero_end : ∀ s, liftPath (η s) 1 = 0 := by
    have hcont1 : Continuous (fun s => liftPath (η s) 1) := by
      rw [continuous_iff_continuousAt]; intro s
      exact (lifts_of_convergesH1 (hη_cont s)).2.tendsto_at
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    have hbot1 : Tendsto (fun s => liftPath (η s) 1) atBot (nhds 0) := by
      simpa [liftPath_qZero] using
        (lifts_of_convergesH1 hη_bot).2.tendsto_at
          (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    rcases eventually_atBot.1 (Metric.tendsto_nhds.1 hbot1 Real.pi Real.pi_pos) with ⟨S, hS⟩
    have hS0 : liftPath (η S) 1 = 0 :=
      lat2_eq_zero_of_abs_lt (liftPath_one_mem_lat2 (η S)) fun i =>
        (abs_coord_le_norm _ i).trans_lt (by
          have h := hS S le_rfl; rw [dist_zero_right] at h; linarith [Real.pi_pos])
    have hclopen : IsClopen {s : ℝ | liftPath (η s) 1 = 0} :=
      ⟨isClosed_eq hcont1 continuous_const, Metric.isOpen_iff.2 fun s hs => by
        rcases Metric.continuousAt_iff.1 hcont1.continuousAt Real.pi Real.pi_pos with ⟨δ, hδ, hb⟩
        refine ⟨δ, hδ, fun σ hσ => lat2_eq_zero_of_abs_lt (liftPath_one_mem_lat2 (η σ)) fun i =>
          (abs_coord_le_norm _ i).trans_lt ?_⟩
        have := hb hσ; rw [hs, dist_zero_right] at this; linarith [Real.pi_pos]⟩
    exact Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨S, hS0⟩)
  let g : ℝ → D0 := fun s => toD0 (pvel (η s)) (path_vel_memLp (η s)) (by
    rw [← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one]
    exact hzero_end s)
  have hprim : ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, primJ (g s) t = liftPath (η s) t := fun s t ht =>
    primJ_toD0 _ _ ht
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro s
    have hv := (lifts_of_convergesH1 (hη_cont s)).1
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hv (ε ^ 2) (by positivity)] with σ hσ
    rw [dist_eq_norm]
    have hsq : ‖g σ - g s‖ ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (η σ) t - pvel (η s) t‖ ^ 2 := by
      rw [d0_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (g σ).1 (g s).1, (path_vel_memLp (η σ)).coeFn_toLp,
        (path_vel_memLp (η s)).coeFn_toLp] with t h1 h2 h3
      have h1' : (((g σ - g s).1 : ℝ → E2) t) =
          (((g σ).1 : ℝ → E2) t) - (((g s).1 : ℝ → E2) t) := h1
      have h2' : (((g σ).1 : ℝ → E2) t) = pvel (η σ) t := h2
      have h3' : (((g s).1 : ℝ → E2) t) = pvel (η s) t := h3
      exact congrArg (fun v : E2 => ‖v‖ ^ 2) (by rw [h1', h2', h3'])
    have hlt : ‖g σ - g s‖ ^ 2 < ε ^ 2 := by
      rw [hsq]; simpa [Real.dist_eq, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)] using hσ
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  have hg_bot : Tendsto g atBot (nhds 0) := by
    have hv := (lifts_of_convergesH1 hη_bot).1
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hv (ε ^ 2) (by positivity)] with s hs
    rw [dist_zero_right]
    have hsq : ‖g s‖ ^ 2 = ∫ t in Set.Icc (0 : ℝ) 1, ‖pvel (η s) t - pvel qZero t‖ ^ 2 := by
      rw [d0_norm_sq]
      exact integral_congr_ae ((path_vel_memLp (η s)).coeFn_toLp.mono fun t ht => by
        have ht' : (((g s).1 : ℝ → E2) t) = pvel (η s) t := ht
        have hq0 : pvel qZero t = 0 := rfl
        exact congrArg (fun v : E2 => ‖v‖ ^ 2) (by rw [ht', hq0, sub_zero]))
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by
      rw [hsq]; simpa [Real.dist_eq, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)] using hs)
  have hdEta_eq : ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, tvec (dEta s) t = primJ (vfF (g s)) t := by
    intro s t ht
    let dD : D0 := toD0 (tcvel (dEta s)) (tpath_covVel_memLp (dEta s)) (by
      rw [← int_Ioc_eq_Icc _ _ _, ← intervalIntegral.integral_of_le zero_le_one,
        ← tpath_vec_eq_integral (dEta s) ⟨zero_le_one, le_rfl⟩]
      exact (dEta s).vec_one)
    have heqD : dD = vfF (g s) := by
      apply ext_inner_right ℝ; intro w
      let ξ : TPath2 (η s) := tpathOfD0 (η s) w
      have h1 := hasFirstVar_unique (hdEta_var s ξ)
      have hfv : firstVarVal (η s) ξ = -inner ℝ (vfF (g s)) w := by
        unfold firstVarVal
        have hi1 := (path_vel_memLp (η s)) |> fun h_lp => memLp_inner h_lp (Lp.memLp w.1)
        have hi2 : IntegrableOn
            (fun τ => inner ℝ (gradV (liftPath (η s) τ)) (primJ w τ)) (Set.Icc 0 1) :=
          (ContinuousOn.inner (𝕜 := ℝ)
            (contDiff_gradV.continuous.comp_continuousOn (liftPath_continuousOn (η s)))
            (primJ_continuousOn w)).integrableOn_Icc
        change ∫ τ in Set.Icc (0 : ℝ) 1, (inner ℝ (pvel (η s) τ) ((w.1 : ℝ → E2) τ) -
          inner ℝ (gradV (liftPath (η s) τ)) (primJ w τ)) = _
        rw [integral_sub hi1 hi2]
        have heq1 : ∫ τ in Set.Icc (0 : ℝ) 1, inner ℝ (pvel (η s) τ) ((w.1 : ℝ → E2) τ) =
            inner ℝ (g s) w := by
          rw [d0_inner_eq]
          exact integral_congr_ae ((path_vel_memLp (η s)).coeFn_toLp.mono fun τ hτ => by
            have hτ' : (((g s).1 : ℝ → E2) τ) = pvel (η s) τ := hτ
            exact congrArg (fun v : E2 => inner ℝ v ((w.1 : ℝ → E2) τ)) hτ'.symm)
        have heq2 : ∫ τ in Set.Icc (0 : ℝ) 1,
            inner ℝ (gradV (liftPath (η s) τ)) (primJ w τ) =
            ∫ τ in Set.Icc (0 : ℝ) 1, inner ℝ (gradV (primJ (g s) τ)) (primJ w τ) :=
          setIntegral_congr_fun measurableSet_Icc fun τ hτ => by rw [hprim s τ hτ]
        rw [heq1, heq2, vfF, inner_add_left, inner_neg_left, inner_greenToD0]; ring
      have hh1 : OMA.S_mo_419124.h1Inner 2 T2 gM2.toRiemannianMetric conn2 (η s) (dEta s) ξ =
          inner ℝ dD w := by
        change ∫ τ in (0 : ℝ)..1, inner ℝ (tcvel (dEta s) τ) ((w.1 : ℝ → E2) τ) = _
        rw [intervalIntegral.integral_of_le zero_le_one, (int_Ioc_eq_Icc _ _ _), d0_inner_eq]
        exact integral_congr_ae ((tpath_covVel_memLp (dEta s)).coeFn_toLp.mono fun τ hτ => by
          have hτ' : ((dD.1 : ℝ → E2) τ) = tcvel (dEta s) τ := hτ
          exact congrArg (fun v : E2 => inner ℝ v ((w.1 : ℝ → E2) τ)) hτ'.symm)
      rw [hfv, hh1] at h1; linarith
    rw [← heqD, primJ_toD0 _ _ ht, tpath_vec_eq_integral (dEta s) ht]
  have hpt_deriv : ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun σ => primJ (g σ) t) (primJ (vfF (g s)) t) s := fun s t ht => by
    have hcoord : ∀ i : Fin 2,
        HasDerivAt (fun σ => primJ (g σ) t i) (primJ (vfF (g s)) t i) s := fun i => by
      let θ : ℝ → ℝ := fun σ => primJ (g σ) t i
      have hθ_cont : ContinuousAt θ s :=
        ((coordCLM i).continuous.comp (primJCLM t ht).continuous).continuousAt.comp
          hg_cont.continuousAt
      have hc := hdEta_pt s t ht (cosCoord i) (contMDiff_cosCoord i)
      have hs' := hdEta_pt s t ht (sinCoord i) (contMDiff_sinCoord i)
      have hcd : OMA.S_mo_419124.dirDiff 2 (cosCoord i) ((η s).toFun t) ((dEta s).vec t) =
          -Real.sin (primJ (g s) t i) * primJ (vfF (g s)) t i := by
        have hx : (η s).toFun t = πT (primJ (g s) t) :=
          (πT_liftPath (η s) ht).symm.trans (congrArg πT (hprim s t ht).symm)
        have hd0 : OMA.S_mo_419124.dirDiff 2 (cosCoord i) (πT (primJ (g s) t)) (tvec (dEta s) t) =
            -Real.sin (primJ (g s) t i) * primJ (vfF (g s)) t i :=
          (dirDiff_cosCoord i (primJ (g s) t) (tvec (dEta s) t)).trans
            (congrArg (-Real.sin (primJ (g s) t i) * ·)
              (congrArg (fun v : E2 => v i) (hdEta_eq s t ht)))
        exact (show OMA.S_mo_419124.dirDiff 2 (cosCoord i) ((η s).toFun t) ((dEta s).vec t) =
          OMA.S_mo_419124.dirDiff 2 (cosCoord i) (πT (primJ (g s) t)) (tvec (dEta s) t) by
            rw [← hx]).trans hd0
      have hsd : OMA.S_mo_419124.dirDiff 2 (sinCoord i) ((η s).toFun t) ((dEta s).vec t) =
          Real.cos (primJ (g s) t i) * primJ (vfF (g s)) t i := by
        have hx : (η s).toFun t = πT (primJ (g s) t) :=
          (πT_liftPath (η s) ht).symm.trans (congrArg πT (hprim s t ht).symm)
        have hd0 : OMA.S_mo_419124.dirDiff 2 (sinCoord i) (πT (primJ (g s) t)) (tvec (dEta s) t) =
            Real.cos (primJ (g s) t i) * primJ (vfF (g s)) t i :=
          (dirDiff_sinCoord i (primJ (g s) t) (tvec (dEta s) t)).trans
            (congrArg (Real.cos (primJ (g s) t i) * ·)
              (congrArg (fun v : E2 => v i) (hdEta_eq s t ht)))
        exact (show OMA.S_mo_419124.dirDiff 2 (sinCoord i) ((η s).toFun t) ((dEta s).vec t) =
          OMA.S_mo_419124.dirDiff 2 (sinCoord i) (πT (primJ (g s) t)) (tvec (dEta s) t) by
            rw [← hx]).trans hd0
      rw [hcd] at hc; rw [hsd] at hs'
      have hc' : HasDerivAt (fun σ => Real.cos (θ σ))
          (-Real.sin (θ s) * primJ (vfF (g s)) t i) s := by
        simpa [θ, cosCoord, sinCoord, ← πT_liftPath (η _) ht, ← hprim _ t ht] using hc
      have hs'' : HasDerivAt (fun σ => Real.sin (θ σ))
          (Real.cos (θ s) * primJ (vfF (g s)) t i) s := by
        simpa [θ, cosCoord, sinCoord, ← πT_liftPath (η _) ht, ← hprim _ t ht] using hs'
      -- Recover `HasDerivAt θ` via `arcsin (sin (θ σ - θ s)) = θ σ - θ s` near `s`
      have hsin_sub : HasDerivAt (fun σ => Real.sin (θ σ - θ s)) (primJ (vfF (g s)) t i) s := by
        have heq : (fun σ => Real.sin (θ σ - θ s)) =
            fun σ => Real.sin (θ σ) * Real.cos (θ s) - Real.cos (θ σ) * Real.sin (θ s) := by
          ext σ; exact Real.sin_sub _ _
        rw [heq]
        have hd := (hs''.mul_const (Real.cos (θ s))).sub (hc'.mul_const (Real.sin (θ s)))
        refine hd.congr_deriv ?_
        have hcs := Real.cos_sq_add_sin_sq (θ s)
        calc Real.cos (θ s) * primJ (vfF (g s)) t i * Real.cos (θ s) -
              (-Real.sin (θ s) * primJ (vfF (g s)) t i) * Real.sin (θ s)
            = primJ (vfF (g s)) t i * (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by ring
          _ = primJ (vfF (g s)) t i := by rw [hcs, mul_one]
      have harc : HasDerivAt (fun σ => Real.arcsin (Real.sin (θ σ - θ s)))
          (primJ (vfF (g s)) t i) s := by
        have ha0 := Real.hasDerivAt_arcsin (show Real.sin (θ s - θ s) ≠ -1 by simp)
          (show Real.sin (θ s - θ s) ≠ 1 by simp)
        have hcomp := ha0.comp s hsin_sub
        refine hcomp.congr_deriv ?_
        rw [sub_self, Real.sin_zero]; simp
      have hev : (fun σ => θ σ - θ s) =ᶠ[nhds s]
          fun σ => Real.arcsin (Real.sin (θ σ - θ s)) := by
        rcases Metric.continuousAt_iff.1 hθ_cont (Real.pi / 2) (half_pos Real.pi_pos) with
          ⟨δ, hδ, hb⟩
        filter_upwards [Metric.ball_mem_nhds s hδ] with σ hσ
        have hlt := hb hσ; rw [Real.dist_eq, abs_lt] at hlt
        exact (Real.arcsin_sin (by linarith) (by linarith)).symm
      exact ((harc.congr_of_eventuallyEq hev).add_const (θ s)).congr_of_eventuallyEq
        (Eventually.of_forall fun σ => (sub_add_cancel (θ σ) (θ s)).symm)
    exact ((hasDerivAt_mkE2 (hcoord 0) (hcoord 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun σ =>
        ext_E2 (u := primJ (g σ) t) rfl rfl)).congr_deriv
      (ext_E2 (v := primJ (vfF (g s)) t) rfl rfl)
  have hF_cont : Continuous (fun s => vfF (g s)) := vfF_lipschitz.continuous.comp hg_cont
  have hg_ftc : ∀ s, g s = g 0 + ∫ σ in (0 : ℝ)..s, vfF (g σ) := fun s => by
    refine d0_eq_of_primJ_eq fun t ht => ?_
    have h1 : primJ (g s) t - primJ (g 0) t = ∫ σ in (0 : ℝ)..s, primJ (vfF (g σ)) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hpt_deriv σ t ht)
        (((primJCLM t ht).continuous.comp hF_cont).intervalIntegrable 0 s)).symm
    have h2 : primJ (g 0 + ∫ σ in (0 : ℝ)..s, vfF (g σ)) t =
        primJ (g 0) t + ∫ σ in (0 : ℝ)..s, primJ (vfF (g σ)) t := by
      change primJCLM t ht (g 0 + ∫ σ in (0 : ℝ)..s, vfF (g σ)) = _
      rw [map_add, ← (primJCLM t ht).intervalIntegral_comp_comm (hF_cont.intervalIntegrable 0 s)]
      rfl
    rw [h2, ← h1]; abel
  refine ⟨g, fun s => ?_, hg_bot,
    fun t ht => (hprim 0 t ht).trans (liftPath_eq_of_toFun_eq hη0 t ht),
    (path_vel_memLp (η 0)).coeFn_toLp.trans (path_vel_ae_eq_of_toFun_eq hη0)⟩
  have hd : HasDerivAt (fun σ => g 0 + ∫ τ in (0 : ℝ)..σ, vfF (g τ)) (vfF (g s)) s := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 s)
      (hF_cont.stronglyMeasurableAtFilter volume (nhds s)) hF_cont.continuousAt).const_add (g 0)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall hg_ftc)

/-! Lower bound on the second coordinate `(primJ (g 0) t) 1` of any flow line near `ε • gStar`. -/

lemma cos_quad_bounds {x : ℝ} (hx : |x| ≤ 1) :
    1 / 2 ≤ Real.cos x ∧ x ^ 2 / 4 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hup : ∀ y ≥ 0, 1 - y ^ 2 / 2 ≤ Real.cos y := fun y hy => by
    let f : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hfd : ∀ u, HasDerivAt f (u - Real.sin u) u := fun u => by
      exact ((Real.hasDerivAt_cos u).sub
        (((hasDerivAt_pow 2 u).div_const 2).const_sub 1)).congr_deriv (by norm_num; ring)
    have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hfd u).continuousAt.continuousWithinAt)
      (fun u _ => (hfd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : 0 < u := by simpa using hu
        rw [(hfd u).deriv]; linarith [Real.sin_le hu'.le])
    have := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
    simp [f] at this; linarith
  have hc1 : 1 - x ^ 2 / 2 ≤ Real.cos x := by
    have := hup |x| (abs_nonneg x); rwa [Real.cos_abs, sq_abs] at this
  have hhalf : 1 / 2 ≤ Real.cos x := by
    have : x ^ 2 ≤ 1 := sq_le_one_of_abs hx; linarith
  have hlo : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ^ 2 / 4 ≤ 1 - Real.cos y := fun y hy => by
    let p : ℝ → ℝ := fun u => Real.sin u - u / 2
    have hpd : ∀ u, HasDerivAt p (Real.cos u - 1 / 2) u := fun u => by
      exact ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).div_const 2)).congr_deriv (by ring)
    have hpmono : MonotoneOn p (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u _ => (hpd u).continuousAt.continuousWithinAt)
      (fun u _ => (hpd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hpd u).deriv]
        have hu1 : u ^ 2 ≤ 1 := by
          have h := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hu
          nlinarith [h.1, h.2]
        have := hup u (by have h := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hu; linarith [h.1])
        linarith)
    let q : ℝ → ℝ := fun u => 1 - Real.cos u - u ^ 2 / 4
    have hqd : ∀ u, HasDerivAt q (p u) u := fun u => by
      exact (((Real.hasDerivAt_cos u).const_sub 1).sub
        ((hasDerivAt_pow 2 u).div_const 4)).congr_deriv (by simp only [p]; norm_num; ring)
    have hqmono : MonotoneOn q (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u _ => (hqd u).continuousAt.continuousWithinAt)
      (fun u _ => (hqd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hqd u).deriv]
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
        have := hpmono ⟨le_rfl, zero_le_one⟩ hu' hu'.1
        simpa [p] using this)
    have := hqmono ⟨le_rfl, zero_le_one⟩ hy hy.1
    simp [q] at this; linarith
  have hc2 : x ^ 2 / 4 ≤ 1 - Real.cos x := by
    have := hlo |x| ⟨abs_nonneg x, hx⟩; rwa [Real.cos_abs, sq_abs] at this
  exact ⟨hhalf, hc2, by linarith⟩

lemma d0_unstable_cone {g : ℝ → D0} (hgd : ∀ s, HasDerivAt g (vfF (g s)) s)
    (hbot : Tendsto g atBot (nhds 0)) (hg_small : ∀ s ≤ 0, ‖g s‖ ≤ 1 / 400) :
    ∀ s ≤ 0, ‖g s‖ ^ 2 ≤ 2 * (inner ℝ (g s) e1) ^ 2 := by
  let α : ℝ → ℝ := fun s => inner ℝ (g s) e1
  let h : ℝ → D0 := fun s => projPerp (g s)
  have hgs_sp : ∀ s, g s = α s • e1 + h s := fun s => by
    change g s = α s • e1 + (g s - (inner ℝ e1 (g s)) • e1)
    rw [real_inner_comm (g s) e1]; abel
  have hαd : ∀ s, HasDerivAt α (α s + inner ℝ (remR (g s)) e1) s := fun s => by
    refine ((hgd s).inner ℝ (hasDerivAt_const s e1)).congr_deriv ?_
    have hsp : vfF (g s) = linA (g s) + remR (g s) := by simp only [remR, add_sub_cancel]
    simp only [inner_zero_right, zero_add, hsp, inner_add_left, linA_symm (g s) e1, linA_e1]; rfl
  have hhd : ∀ s, HasDerivAt h (linA (h s) + projPerp (remR (g s))) s := fun s => by
    refine (projPerp.hasFDerivAt.comp_hasDerivAt s (hgd s)).congr_deriv ?_
    have hsp : vfF (g s) = linA (g s) + remR (g s) := by simp only [remR, add_sub_cancel]
    have hAh_orth : inner ℝ (linA (h s)) e1 = 0 := by
      rw [linA_symm, linA_e1]; exact projPerp_orth (g s)
    have hpA : projPerp (linA (g s)) = linA (h s) := by
      have he1 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, norm_e1, one_pow]
      conv_lhs => rw [hgs_sp s]
      rw [map_add, map_smul, map_add, map_smul, linA_e1]
      have hpe1 : projPerp e1 = 0 := by
        change e1 - (inner ℝ e1 e1) • e1 = 0; rw [he1, one_smul, sub_self]
      have hpAh : projPerp (linA (h s)) = linA (h s) := by
        change linA (h s) - (inner ℝ e1 (linA (h s))) • e1 = linA (h s)
        rw [real_inner_comm _ e1, hAh_orth, zero_smul, sub_zero]
      rw [hpe1, hpAh, smul_zero, zero_add]
    rw [hsp, map_add, hpA]
  have hpyth : ∀ s, ‖g s‖ ^ 2 = α s ^ 2 + ‖h s‖ ^ 2 := fun s => by
    conv_lhs => rw [hgs_sp s]
    have hih : inner ℝ (α s • e1) (h s) = 0 := by
      rw [d0_inner_smul_left, real_inner_comm (h s) e1, projPerp_orth, mul_zero]
    rw [norm_add_sq_real, hih, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs]; ring
  let Q : ℝ → ℝ := fun s => ‖h s‖ ^ 2 - α s ^ 2
  have hQd : ∀ s, HasDerivAt Q
      (2 * inner ℝ (linA (h s)) (h s) + 2 * inner ℝ (projPerp (remR (g s))) (h s) -
        2 * α s * (α s + inner ℝ (remR (g s)) e1)) s := fun s => by
    have h1 : HasDerivAt (fun σ => ‖h σ‖ ^ 2)
        (2 * inner ℝ (linA (h s) + projPerp (remR (g s))) (h s)) s :=
      (((hhd s).inner ℝ (hhd s)).congr_of_eventuallyEq
        (Eventually.of_forall fun σ => (real_inner_self_eq_norm_sq (h σ)).symm)).congr_deriv
        (by rw [real_inner_comm _ (h s)]; ring)
    have h2 : HasDerivAt (fun σ => α σ ^ 2) (2 * α s * (α s + inner ℝ (remR (g s)) e1)) s :=
      ((hαd s).pow 2).congr_deriv (by push_cast; ring)
    exact (h1.sub h2).congr_deriv (by rw [inner_add_left]; ring)
  have hQ_anti : AntitoneOn Q (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
    (fun s _ => (hQd s).continuousAt.continuousWithinAt)
    (fun s _ => (hQd s).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs0 : s ≤ 0 := interior_subset (s := Set.Iic 0) hs
      rw [(hQd s).deriv]
      have h1 := linA_perp_le (projPerp_orth (g s))
      have hR : ‖remR (g s)‖ ≤ (1 / 16 : ℝ) * ‖g s‖ :=
        (norm_remR_le (g s)).trans (by nlinarith [hg_small s hs0, norm_nonneg (g s)])
      have h2 : inner ℝ (projPerp (remR (g s))) (h s) ≤ (1 / 16 : ℝ) * ‖g s‖ ^ 2 := by
        have hh_le : ‖h s‖ ≤ ‖g s‖ := norm_projPerp_le (g s)
        calc inner ℝ (projPerp (remR (g s))) (h s)
            ≤ ‖projPerp (remR (g s))‖ * ‖h s‖ := real_inner_le_norm _ _
          _ ≤ ((1 / 16 : ℝ) * ‖g s‖) * ‖g s‖ :=
              mul_le_mul ((norm_projPerp_le _).trans hR) hh_le (norm_nonneg _) (by positivity)
          _ = (1 / 16 : ℝ) * ‖g s‖ ^ 2 := by ring
      have h3 : -2 * α s * inner ℝ (remR (g s)) e1 ≤ (1 / 8 : ℝ) * ‖g s‖ ^ 2 := by
        have ha_le : |α s| ≤ ‖g s‖ := by
          refine (abs_real_inner_le_norm (g s) e1).trans ?_
          rw [norm_e1, mul_one]
        have hr_le : |inner ℝ (remR (g s)) e1| ≤ (1 / 16 : ℝ) * ‖g s‖ := by
          refine (abs_real_inner_le_norm (remR (g s)) e1).trans ?_
          rw [norm_e1, mul_one]; exact hR
        have hmul := mul_le_mul ha_le hr_le (abs_nonneg _) (norm_nonneg (g s))
        rw [← abs_mul] at hmul
        have := le_abs_self (-(α s * inner ℝ (remR (g s)) e1))
        rw [abs_neg] at this; nlinarith
      nlinarith [hpyth s, sq_nonneg (α s)])
  have hQ_bot : Tendsto Q atBot (nhds 0) := by
    have hh0 : Tendsto h atBot (nhds 0) := by
      have hc := (projPerp.continuous.tendsto 0).comp hbot
      rwa [map_zero] at hc
    have h1 : Tendsto (fun s => ‖h s‖ ^ 2) atBot (nhds 0) := by
      have hp := hh0.norm.pow 2; rw [norm_zero, zero_pow (by norm_num)] at hp; exact hp
    have ha0 : Tendsto α atBot (nhds 0) := by
      have hc : Tendsto (fun s => inner ℝ e1 (g s)) atBot (nhds (inner ℝ e1 0)) :=
        ((innerSL ℝ e1).continuous.tendsto 0).comp hbot
      rw [inner_zero_right] at hc
      exact hc.congr fun s => real_inner_comm (g s) e1
    have h2 : Tendsto (fun s => α s ^ 2) atBot (nhds 0) := by
      have hp := ha0.pow 2; rw [zero_pow (by norm_num)] at hp; exact hp
    have hsub := h1.sub h2; rwa [sub_self] at hsub
  have hcone : ∀ s ≤ 0, ‖g s‖ ^ 2 ≤ 2 * α s ^ 2 := fun s hs => by
    have hQle : Q s ≤ 0 := ge_of_tendsto hQ_bot
      (eventually_atBot.2 ⟨s, fun σ hσ => hQ_anti (hσ.trans hs) hs hσ⟩)
    simp only [Q] at hQle; linarith [hpyth s]
  exact hcone

lemma d0_unstable_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 50000) {g : ℝ → D0}
    (hgd : ∀ s, HasDerivAt g (vfF (g s)) s) (hbot : Tendsto g atBot (nhds 0))
    (hg0_norm : ‖g 0‖ ≤ 4 * ε) :
    ∀ s ≤ 0, ‖g s‖ ≤ 1 / 400 := by
  let E : ℝ → ℝ := fun s =>
    (1 / 2 : ℝ) * ‖g s‖ ^ 2 - ∫ t in Set.Icc (0 : ℝ) 1, potE (primJ (g s) t)
  have hpot_le : ∀ u : E2, potE u ≤ 11 * ‖u‖ ^ 2 := fun u => by
    have hc : 1 - Real.cos (u 0) ≤ u 0 ^ 2 / 2 := by
      by_cases h1 : |u 0| ≤ 1
      · exact (cos_quad_bounds h1).2.2
      · push Not at h1
        have h2 : 1 < u 0 ^ 2 := by nlinarith [sq_abs (u 0)]
        have : 1 - Real.cos (u 0) ≤ 2 := by linarith [Real.neg_one_le_cos (u 0)]
        by_cases h4 : 4 ≤ u 0 ^ 2
        · linarith
        · -- `1 - cos y ≤ y^2 / 2` holds for all `y`
          have hall : ∀ y ≥ 0, 1 - y ^ 2 / 2 ≤ Real.cos y := fun y hy => by
            let f : ℝ → ℝ := fun w => Real.cos w - (1 - w ^ 2 / 2)
            have hfd : ∀ w, HasDerivAt f (w - Real.sin w) w := fun w =>
              ((Real.hasDerivAt_cos w).sub
                (((hasDerivAt_pow 2 w).div_const 2).const_sub 1)).congr_deriv (by norm_num; ring)
            have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun w _ => (hfd w).continuousAt.continuousWithinAt)
              (fun w _ => (hfd w).differentiableAt.differentiableWithinAt)
              (fun w hw => by
                have hw' : 0 ≤ w := interior_subset (s := Set.Ici 0) hw
                rw [(hfd w).deriv]; linarith [Real.sin_le hw'])
              (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
            simp [f] at hm; linarith
          have := hall |u 0| (abs_nonneg _); rw [Real.cos_abs, sq_abs] at this; linarith
    have ha : 0 ≤ 2 * Real.pi ^ 2 + Real.sin (u 1) ∧ 2 * Real.pi ^ 2 + Real.sin (u 1) ≤ 21 :=
      ⟨by nlinarith [Real.pi_gt_three, Real.neg_one_le_sin (u 1)],
       by nlinarith [pi_sq_lt_ten, Real.sin_le_one (u 1)]⟩
    have h0 : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by have h1s := sq_nonneg (u 1); linarith [norm_sq_E2 u]
    calc potE u ≤ 21 * (u 0 ^ 2 / 2) :=
          mul_le_mul ha.2 hc (by linarith [Real.cos_le_one (u 0)]) (by norm_num)
      _ ≤ 11 * ‖u‖ ^ 2 := by nlinarith
  have hEd : ∀ s, HasDerivAt E (-‖vfF (g s)‖ ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun σ => (1 / 2 : ℝ) * ‖g σ‖ ^ 2) (inner ℝ (g s) (vfF (g s))) s := by
      have hi := (((hgd s).inner ℝ (hgd s)).congr_of_eventuallyEq
        (Eventually.of_forall fun σ => (real_inner_self_eq_norm_sq (g σ)).symm)).const_mul
        (1 / 2 : ℝ)
      exact hi.congr_deriv (by rw [real_inner_comm (vfF (g s)) (g s)]; ring)
    have hg_c : Continuous g := continuous_iff_continuousAt.2 fun τ => (hgd τ).continuousAt
    rcases (isCompact_Icc (a := s - 1) (b := s + 1)).exists_bound_of_continuousOn
        (vfF_lipschitz.continuous.comp hg_c).continuousOn with ⟨Bf, hBf⟩
    have h2 : HasDerivAt (fun σ => ∫ t in Set.Icc (0 : ℝ) 1, potE (primJ (g σ) t))
        (∫ t in Set.Icc (0 : ℝ) 1, inner ℝ (gradV (primJ (g s) t)) (primJ (vfF (g s)) t))
        s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μI)
        (s := Metric.closedBall s 1) (x₀ := s)
        (F := fun σ t => potE (primJ (g σ) t))
        (F' := fun σ t => inner ℝ (gradV (primJ (g σ) t)) (primJ (vfF (g σ)) t))
        (bound := fun _ => 23 * (|Bf| + 1))
        (Metric.closedBall_mem_nhds s zero_lt_one)
        (Eventually.of_forall fun σ =>
          (contDiff_potE.continuous.comp_continuousOn (primJ_continuousOn (g σ))).aestronglyMeasurable
            measurableSet_Icc)
        ((contDiff_potE.continuous.comp_continuousOn (primJ_continuousOn (g s))).integrableOn_Icc)
        (((contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn (g s))).inner
          (primJ_continuousOn (vfF (g s)))).aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht σ hσ => by
          have hσI : σ ∈ Set.Icc (s - 1) (s + 1) := by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hσ
            exact ⟨by linarith, by linarith⟩
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_gradV_le _)
            ((norm_primJ_le _ ht).trans
              (by have hbσ : ‖vfF (g σ)‖ ≤ Bf := hBf σ hσI; linarith [le_abs_self Bf]))
            (norm_nonneg _) (by norm_num)))
        (continuousOn_const.integrableOn_Icc :
          IntegrableOn (fun _ : ℝ => 23 * (|Bf| + 1)) (Set.Icc 0 1) volume)
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht σ _ => by
          let pt : E2 := primJ (g σ) t
          have hjt : HasDerivAt (fun τ => primJ (g τ) t) (primJ (vfF (g σ)) t) σ :=
            (primJCLM t ht).hasFDerivAt.comp_hasDerivAt σ (hgd σ)
          have hsin1 : HasFDerivAt (fun x : E2 => Real.sin (x 1))
              (Real.cos (pt 1) • coordCLM 1) pt := by
            have hs0 := (Real.hasDerivAt_sin (pt 1)).comp_hasFDerivAt pt (coordCLM 1).hasFDerivAt
            exact hs0
          have hcos0 : HasFDerivAt (fun x : E2 => Real.cos (x 0))
              ((-Real.sin (pt 0)) • coordCLM 0) pt := by
            have hc0 := (Real.hasDerivAt_cos (pt 0)).comp_hasFDerivAt pt (coordCLM 0).hasFDerivAt
            exact hc0
          have hfa : HasFDerivAt (fun x : E2 => 2 * Real.pi ^ 2 + Real.sin (x 1))
              (Real.cos (pt 1) • coordCLM 1) pt := hsin1.const_add (2 * Real.pi ^ 2)
          have hfb : HasFDerivAt (fun x : E2 => 1 - Real.cos (x 0))
              (Real.sin (pt 0) • coordCLM 0) pt :=
            (hcos0.const_sub 1).congr_fderiv (by ext z; simp [smul_eq_mul])
          have hpot_fd : HasFDerivAt potE (innerSL ℝ (gradV pt)) pt :=
            (hfa.mul hfb).congr_fderiv (by
              ext z
              simp only [gradV, innerSL_apply_apply, inner_E2, mkE2_zero, mkE2_one,
                ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
                coordCLM_apply, smul_eq_mul]
              ring)
          exact (hpot_fd.comp_hasDerivAt σ hjt).congr_deriv rfl)).2
    refine (h1.sub h2).congr_deriv ?_
    have hig : ∫ t in Set.Icc (0 : ℝ) 1,
        inner ℝ (gradV (primJ (g s) t)) (primJ (vfF (g s)) t) =
        inner ℝ (greenToD0 (fun t => gradV (primJ (g s) t))
          (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn (g s))))
          (vfF (g s)) :=
      (inner_greenToD0 (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn (g s)))
        (vfF (g s))).symm
    rw [hig]
    have : inner ℝ (g s) (vfF (g s)) -
        inner ℝ (greenToD0 (fun t => gradV (primJ (g s) t))
          (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn (g s))))
          (vfF (g s)) =
        -inner ℝ (vfF (g s)) (vfF (g s)) := by
      simp only [vfF, inner_add_left, inner_neg_left]; ring
    rw [this, real_inner_self_eq_norm_sq]
  have hE_anti : Antitone E := antitone_of_deriv_nonpos (fun s => (hEd s).differentiableAt)
    fun s => by rw [(hEd s).deriv]; linarith [sq_nonneg ‖vfF (g s)‖]
  have hE_bot : Tendsto E atBot (nhds 0) := by
    have hE_abs : ∀ s, |E s| ≤ 12 * ‖g s‖ ^ 2 := fun s => by
      have hv : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, potE (primJ (g s) t) ∧
          ∫ t in Set.Icc (0 : ℝ) 1, potE (primJ (g s) t) ≤ 11 * ‖g s‖ ^ 2 :=
        ⟨setIntegral_nonneg measurableSet_Icc fun t _ => (potE_bounds _).1,
         (setIntegral_mono_on
           ((contDiff_potE.continuous.comp_continuousOn
             (primJ_continuousOn (g s))).integrableOn_Icc)
           (integrableOn_const (by simp)) measurableSet_Icc fun t ht =>
             (hpot_le _).trans (mul_le_mul_of_nonneg_left
               ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_primJ_le (g s) ht))
               (by norm_num))).trans (by simp)⟩
      rw [abs_le]; simp only [E]; constructor <;> nlinarith [sq_nonneg ‖g s‖]
    refine squeeze_zero_norm hE_abs ?_
    simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 hbot).pow 2).const_mul 12
  have hE_nonpos : ∀ s, E s ≤ 0 := fun s =>
    ge_of_tendsto hE_bot (eventually_atBot.2 ⟨s, fun σ hσ => hE_anti hσ⟩)
  have hE0_ge : -200 * ε ^ 2 ≤ E 0 := by
    have hv : ∫ t in Set.Icc (0 : ℝ) 1, potE (primJ (g 0) t) ≤ 11 * ‖g 0‖ ^ 2 :=
      (setIntegral_mono_on
        ((contDiff_potE.continuous.comp_continuousOn (primJ_continuousOn (g 0))).integrableOn_Icc)
        (integrableOn_const (by simp)) measurableSet_Icc fun t ht =>
          (hpot_le _).trans (mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_primJ_le (g 0) ht))
            (by norm_num))).trans (by simp)
    have h4 : ‖g 0‖ ^ 2 ≤ 16 * ε ^ 2 := by
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hg0_norm; linarith
    simp only [E]; nlinarith [sq_nonneg ‖g 0‖]
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun s => (hgd s).continuousAt
  have hg_small : ∀ s ≤ 0, ‖g s‖ ≤ 1 / 400 := by
    intro s hs
    by_contra hgt; push Not at hgt
    let r₀ : ℝ := 1 / 400
    rcases eventually_atBot.1 (Metric.tendsto_nhds.1 hbot (r₀ / 2) (by positivity)) with ⟨S, hS⟩
    have hSs : S < s := by
      by_contra hle; push Not at hle
      have := hS s hle; rw [dist_zero_right] at this; linarith
    let A1 : Set ℝ := {σ ∈ Set.Icc S s | r₀ ≤ ‖g σ‖}
    have hA1_ne : A1.Nonempty := ⟨s, ⟨hSs.le, le_rfl⟩, hgt.le⟩
    have hA1_bdd : BddBelow A1 := ⟨S, fun _ h => h.1.1⟩
    let s₁ : ℝ := sInf A1
    have hs₁_mem : s₁ ∈ A1 :=
      IsClosed.csInf_mem (isClosed_Icc.inter (isClosed_le continuous_const hg_cont.norm))
        hA1_ne hA1_bdd
    have hr₀_pos : 0 < r₀ := by norm_num [r₀]
    have hSs₁ : S < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun heq => by
      have h1 := hS S le_rfl; rw [dist_zero_right, heq] at h1
      have h2 : r₀ ≤ ‖g s₁‖ := hs₁_mem.2
      have hhalf : r₀ / 2 < r₀ := half_lt_self hr₀_pos
      exact not_lt.2 h2 (h1.trans hhalf)
    have hs₁_eq : ‖g s₁‖ = r₀ := le_antisymm (by
      by_contra hlt; push Not at hlt
      rcases Metric.continuousAt_iff.1 hg_cont.norm.continuousAt (‖g s₁‖ - r₀) (by linarith)
        with ⟨δ, hδ, hb⟩
      let σ := max S (s₁ - δ / 2)
      have hσlt : σ < s₁ := max_lt hSs₁ (by linarith)
      have hσd : dist σ s₁ < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : s₁ - δ / 2 ≤ σ := le_max_right _ _; linarith
      have hσb := hb hσd; rw [Real.dist_eq, abs_lt] at hσb
      have hσA : σ ∈ A1 := ⟨⟨le_max_left _ _, hσlt.le.trans hs₁_mem.1.2⟩, by linarith⟩
      linarith [csInf_le hA1_bdd hσA]) hs₁_mem.2
    let A0 : Set ℝ := {σ ∈ Set.Icc S s₁ | ‖g σ‖ ≤ r₀ / 2}
    have hA0_ne : A0.Nonempty := ⟨S, ⟨le_rfl, hSs₁.le⟩, by
      have := hS S le_rfl; rw [dist_zero_right] at this; exact this.le⟩
    have hA0_bdd : BddAbove A0 := ⟨s₁, fun _ h => h.1.2⟩
    let s₀ : ℝ := sSup A0
    have hs₀_mem : s₀ ∈ A0 :=
      IsClosed.csSup_mem (isClosed_Icc.inter (isClosed_le hg_cont.norm continuous_const))
        hA0_ne hA0_bdd
    have hs₀s₁ : s₀ < s₁ := lt_of_le_of_ne hs₀_mem.1.2 fun heq => by
      have := hs₀_mem.2; rw [heq, hs₁_eq] at this; norm_num [r₀] at this
    have hrange : ∀ σ ∈ Set.Icc s₀ s₁, r₀ / 2 ≤ ‖g σ‖ ∧ ‖g σ‖ ≤ r₀ := fun σ hσ => by
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have : σ ∈ A0 := ⟨⟨hs₀_mem.1.1.trans hσ.1, hσ.2⟩, hlt.le⟩
        have hle := le_csSup hA0_bdd this
        have heq : σ = s₀ := le_antisymm hle hσ.1
        have hlt0 : ‖g s₀‖ < r₀ / 2 := heq ▸ hlt
        rcases Metric.continuousAt_iff.1 hg_cont.norm.continuousAt (r₀ / 2 - ‖g s₀‖)
          (by linarith) with ⟨δ, hδ, hb⟩
        let τ := min s₁ (s₀ + δ / 2)
        have hστ : s₀ < τ := lt_min hs₀s₁ (by linarith)
        have hτd : dist τ s₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : τ ≤ s₀ + δ / 2 := min_le_right _ _; linarith
        have hτb := hb hτd; rw [Real.dist_eq, abs_lt] at hτb
        have hτA : τ ∈ A0 := ⟨⟨hs₀_mem.1.1.trans hστ.le, min_le_left _ _⟩, by linarith⟩
        have hτle : τ ≤ s₀ := le_csSup hA0_bdd hτA
        linarith
      · by_cases h1 : σ = s₁
        · rw [h1, hs₁_eq]
        · have hlt : σ < s₁ := lt_of_le_of_ne hσ.2 h1
          by_contra hge; push Not at hge
          have : σ ∈ A1 := ⟨⟨hs₀_mem.1.1.trans hσ.1, hlt.le.trans hs₁_mem.1.2⟩, hge.le⟩
          linarith [csInf_le hA1_bdd this]
    have hF_cont : Continuous (fun σ => vfF (g σ)) := vfF_lipschitz.continuous.comp hg_cont
    have hdist : r₀ / 2 ≤ ∫ σ in s₀..s₁, ‖vfF (g σ)‖ := by
      have hftc : g s₁ - g s₀ = ∫ σ in s₀..s₁, vfF (g σ) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hgd σ)
          (hF_cont.intervalIntegrable s₀ s₁)).symm
      have hs0_le : ‖g s₀‖ ≤ r₀ / 2 := hs₀_mem.2
      have hr_sub : r₀ / 2 ≤ ‖g s₁‖ - ‖g s₀‖ := by
        calc r₀ / 2 = r₀ - r₀ / 2 := by ring
          _ = ‖g s₁‖ - r₀ / 2 := by rw [hs₁_eq]
          _ ≤ ‖g s₁‖ - ‖g s₀‖ := sub_le_sub_left hs0_le _
      calc r₀ / 2 ≤ ‖g s₁‖ - ‖g s₀‖ := hr_sub
        _ ≤ ‖g s₁ - g s₀‖ := norm_sub_norm_le _ _
        _ ≤ ∫ σ in s₀..s₁, ‖vfF (g σ)‖ := by
          rw [hftc]; exact intervalIntegral.norm_integral_le_integral_norm hs₀s₁.le
    have hsq_int : (r₀ / 8) * (r₀ / 2) ≤ ∫ σ in s₀..s₁, ‖vfF (g σ)‖ ^ 2 := by
      calc (r₀ / 8) * (r₀ / 2) ≤ (r₀ / 8) * ∫ σ in s₀..s₁, ‖vfF (g σ)‖ :=
            mul_le_mul_of_nonneg_left hdist (by norm_num [r₀])
        _ = ∫ σ in s₀..s₁, (r₀ / 8) * ‖vfF (g σ)‖ :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ σ in s₀..s₁, ‖vfF (g σ)‖ ^ 2 :=
            intervalIntegral.integral_mono_on hs₀s₁.le
              (hF_cont.norm.intervalIntegrable s₀ s₁ |>.const_mul _)
              ((hF_cont.norm.pow 2).intervalIntegrable s₀ s₁) fun σ hσ => by
                have hge : r₀ / 8 ≤ ‖vfF (g σ)‖ := by
                  have := norm_vfF_ge (hrange σ hσ).2
                  linarith [(hrange σ hσ).1]
                nlinarith [norm_nonneg (vfF (g σ))]
    have hE_int : ∫ σ in s₀..s₁, ‖vfF (g σ)‖ ^ 2 = E s₀ - E s₁ := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hEd σ)
        ((hF_cont.norm.pow 2).neg.intervalIntegrable s₀ s₁)
      rw [intervalIntegral.integral_neg] at this; linarith
    have hs₁0 : s₁ ≤ 0 := hs₁_mem.1.2.trans hs
    have hE_le : E s₀ - E s₁ ≤ 200 * ε ^ 2 := by
      linarith [hE_nonpos s₀, hE_anti hs₁0, hE0_ge]
    have htot : (r₀ / 8) * (r₀ / 2) ≤ 200 * ε ^ 2 := hsq_int.trans (hE_int.trans_le hE_le)
    simp only [r₀] at htot
    nlinarith [hε, hε1]
  -- Step 2: Cone inequality and exponential decay for `s ≤ 0`
  exact hg_small

lemma unstable_second_coord_lower {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε)
    (hε_small : ε ≤ min (1 / 50000) (1 / (10 * (2000 + C₀))))
    {g : ℝ → D0} (hgd : ∀ s, HasDerivAt g (vfF (g s)) s) (hbot : Tendsto g atBot (nhds 0))
    (hg0 : ‖g 0 - ε • gStar‖ ≤ C₀ * ε ^ 2) :
    ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4), (1 / 19200 : ℝ) * ε ^ 2 * t ≤ primJ (g 0) t 1 := by
  have hε1 : ε ≤ 1 / 50000 := le_trans hε_small (min_le_left _ _)
  have hε2 : (2000 + C₀) * ε ≤ 1 / 10 := by
    have h := le_trans hε_small (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2000 + C₀ by positivity)
    have hsimp : (2000 + C₀) * (1 / (10 * (2000 + C₀))) = 1 / 10 := by field_simp
    linarith
  have hC₀ε : C₀ * ε ≤ 1 := by linarith
  have hg0_norm : ‖g 0‖ ≤ 4 * ε := by
    have htr := norm_add_le (g 0 - ε • gStar) (ε • gStar)
    simp only [sub_add_cancel, norm_smul, Real.norm_of_nonneg hε.le] at htr
    nlinarith [norm_gStar_bounds.2]
  -- Step 1: Energy decrease forces `‖g s‖ ≤ 1 / 400` for all `s ≤ 0`
  have hg_small : ∀ s ≤ 0, ‖g s‖ ≤ 1 / 400 :=
    d0_unstable_small hε hε1 hgd hbot hg0_norm
  let α : ℝ → ℝ := fun s => inner ℝ (g s) e1
  let h : ℝ → D0 := fun s => projPerp (g s)
  have hcone : ∀ s ≤ 0, ‖g s‖ ^ 2 ≤ 2 * α s ^ 2 := d0_unstable_cone hgd hbot hg_small
  have hαd : ∀ s, HasDerivAt α (α s + inner ℝ (remR (g s)) e1) s := fun s => by
    refine ((hgd s).inner ℝ (hasDerivAt_const s e1)).congr_deriv ?_
    have hsp : vfF (g s) = linA (g s) + remR (g s) := by simp only [remR, add_sub_cancel]
    simp only [inner_zero_right, zero_add, hsp, inner_add_left, linA_symm (g s) e1, linA_e1]; rfl
  -- Exponential decay `‖g s‖ ^ 2 ≤ 32 * ε ^ 2 * exp (3 * s / 2)` for `s ≤ 0`
  have hdec_mono : MonotoneOn (fun s => Real.exp (-(3 / 2) * s) * α s ^ 2) (Set.Iic 0) := by
    have hd : ∀ s, HasDerivAt (fun σ => Real.exp (-(3 / 2) * σ) * α σ ^ 2)
        (Real.exp (-(3 / 2) * s) * ((1 / 2 : ℝ) * α s ^ 2 +
          2 * α s * inner ℝ (remR (g s)) e1)) s := fun s => by
      have h1 := ((hasDerivAt_id s).const_mul (-(3 / 2 : ℝ))).exp
      have h2 := (hαd s).pow 2
      exact (h1.mul h2).congr_deriv (by simp only [id_eq, Pi.pow_apply]; push_cast; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs0 : s ≤ 0 := interior_subset (s := Set.Iic 0) hs
    rw [(hd s).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have ha_norm : |α s| ≤ ‖g s‖ :=
      (abs_real_inner_le_norm (g s) e1).trans_eq (by rw [norm_e1, mul_one])
    have ha_le : |α s| ≤ 1 / 400 := ha_norm.trans (hg_small s hs0)
    have hR : |inner ℝ (remR (g s)) e1| ≤ 50 * α s ^ 2 := by
      have h1 : |inner ℝ (remR (g s)) e1| ≤ ‖remR (g s)‖ :=
        (abs_real_inner_le_norm (remR (g s)) e1).trans_eq (by rw [norm_e1, mul_one])
      linarith [norm_remR_le (g s), hcone s hs0]
    have hprod : |α s * inner ℝ (remR (g s)) e1| ≤ (1 / 8 : ℝ) * α s ^ 2 := by
      rw [abs_mul]
      calc |α s| * |inner ℝ (remR (g s)) e1|
          ≤ (1 / 400 : ℝ) * (50 * α s ^ 2) :=
            mul_le_mul ha_le hR (abs_nonneg _) (by norm_num)
        _ = (1 / 8 : ℝ) * α s ^ 2 := by ring
    linarith [(abs_le.1 hprod).1, sq_nonneg (α s)]
  have hrem_dec : ∀ s ≤ 0, ‖remR (g s)‖ ≤ 800 * ε ^ 2 * Real.exp (3 / 2 * s) := fun s hs => by
    have hm := hdec_mono hs (le_rfl : (0 : ℝ) ≤ 0) hs
    simp only [mul_zero, Real.exp_zero, one_mul] at hm
    have ha2 : α s ^ 2 ≤ 16 * ε ^ 2 * Real.exp (3 / 2 * s) := by
      have h1 : α s ^ 2 ≤ Real.exp (3 / 2 * s) * α 0 ^ 2 := by
        have := mul_le_mul_of_nonneg_left hm (Real.exp_pos (3 / 2 * s)).le
        rwa [← mul_assoc, ← Real.exp_add, show 3 / 2 * s + -(3 / 2) * s = 0 by ring,
          Real.exp_zero, one_mul] at this
      have ha0 : α 0 ^ 2 ≤ 16 * ε ^ 2 := by
        have ha0_le : |α 0| ≤ ‖g 0‖ :=
          (abs_real_inner_le_norm (g 0) e1).trans_eq (by rw [norm_e1, mul_one])
        have : α 0 ^ 2 ≤ ‖g 0‖ ^ 2 := by
          rw [← sq_abs (α 0)]; exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 ha0_le
        have h4 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hg0_norm
        linarith
      calc α s ^ 2 ≤ Real.exp (3 / 2 * s) * (16 * ε ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left ha0 (Real.exp_pos _).le)
        _ = 16 * ε ^ 2 * Real.exp (3 / 2 * s) := by ring
    calc ‖remR (g s)‖ ≤ 25 * ‖g s‖ ^ 2 := norm_remR_le (g s)
      _ ≤ 50 * α s ^ 2 := by linarith [hcone s hs]
      _ ≤ 800 * ε ^ 2 * Real.exp (3 / 2 * s) := by linarith
  -- Step 3: First-order approximation `g s = ε e^s gStar + O(ε^2)` on `[-1, 0]`
  have hα_approx : ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      |α s - ε * Real.exp s * ‖gStar‖| ≤ (800 + C₀) * ε ^ 2 := fun s hs => by
    let p : ℝ → ℝ := fun σ => Real.exp (-σ) * α σ
    have hpd : ∀ σ, HasDerivAt p (Real.exp (-σ) * inner ℝ (remR (g σ)) e1) σ := fun σ => by
      exact (((Real.hasDerivAt_exp (-σ)).comp σ (hasDerivAt_id σ).neg).mul (hαd σ)).congr_deriv
        (by simp only [Function.comp_apply]; ring)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := p) (s := Set.Icc s 0) (C := 800 * ε ^ 2)
      (fun σ _ => (hpd σ).hasDerivWithinAt)
      (fun σ hσ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hr1 : |inner ℝ (remR (g σ)) e1| ≤ 800 * ε ^ 2 * Real.exp (3 / 2 * σ) :=
          ((abs_real_inner_le_norm (remR (g σ)) e1).trans_eq (by rw [norm_e1, mul_one])).trans
            (hrem_dec σ hσ.2)
        calc Real.exp (-σ) * |inner ℝ (remR (g σ)) e1|
            ≤ Real.exp (-σ) * (800 * ε ^ 2 * Real.exp (3 / 2 * σ)) :=
              mul_le_mul_of_nonneg_left hr1 (Real.exp_pos _).le
          _ = 800 * ε ^ 2 * Real.exp (σ / 2) := by
              calc Real.exp (-σ) * (800 * ε ^ 2 * Real.exp (3 / 2 * σ))
                  = 800 * ε ^ 2 * (Real.exp (-σ) * Real.exp (3 / 2 * σ)) := by ring
                _ = 800 * ε ^ 2 * Real.exp (σ / 2) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ 800 * ε ^ 2 := mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.2 (by linarith [hσ.2])))
      (convex_Icc s 0) ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩
    simp only [p, neg_zero, Real.exp_zero, one_mul, sub_zero, Real.norm_eq_abs,
      abs_of_nonpos hs.2] at hmvt
    have h1 : |α s - Real.exp s * α 0| ≤ 800 * ε ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hmvt (Real.exp_pos s).le
      have heq : Real.exp s * |α 0 - Real.exp (-s) * α s| = |α s - Real.exp s * α 0| := by
        have h1e : Real.exp s * (Real.exp (-s) * α s - α 0) = α s - Real.exp s * α 0 := by
          rw [mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        have hpos_e : |Real.exp s| = Real.exp s := abs_of_pos (Real.exp_pos s)
        calc Real.exp s * |α 0 - Real.exp (-s) * α s|
            = |Real.exp s| * |Real.exp (-s) * α s - α 0| := by rw [hpos_e, abs_sub_comm]
          _ = |Real.exp s * (Real.exp (-s) * α s - α 0)| := (abs_mul _ _).symm
          _ = |α s - Real.exp s * α 0| := by rw [h1e]
      rw [zero_sub, abs_neg, abs_of_nonpos hs.2] at hm
      rw [heq] at hm
      have hlen : -s ≤ 1 := by linarith [hs.1]
      have hes : Real.exp s ≤ 1 := Real.exp_le_one_iff.2 hs.2
      have hns0 : 0 ≤ -s := by linarith [hs.2]
      have : Real.exp s * (800 * ε ^ 2 * -s) ≤ 800 * ε ^ 2 := by
        calc Real.exp s * (800 * ε ^ 2 * -s) ≤ 1 * (800 * ε ^ 2 * 1) :=
              mul_le_mul hes (mul_le_mul_of_nonneg_left hlen (by positivity))
                (mul_nonneg (by positivity) hns0) zero_le_one
          _ = 800 * ε ^ 2 := by ring
      exact hm.trans this
    have h2 : |α 0 - ε * ‖gStar‖| ≤ C₀ * ε ^ 2 := by
      have hid : α 0 - ε * ‖gStar‖ = inner ℝ (g 0 - ε • gStar) e1 := by
        have hne : ‖gStar‖ ≠ 0 := by linarith [norm_gStar_bounds.1]
        have hge : inner ℝ gStar e1 = ‖gStar‖ := by
          simp only [e1]; rw [d0_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
        change inner ℝ (g 0) e1 - ε * ‖gStar‖ = _
        rw [inner_sub_left, d0_inner_smul_left, hge]
      rw [hid]
      exact ((abs_real_inner_le_norm (g 0 - ε • gStar) e1).trans_eq
        (by rw [norm_e1, mul_one])).trans hg0
    have htri : |α s - ε * Real.exp s * ‖gStar‖| ≤
        |α s - Real.exp s * α 0| + Real.exp s * |α 0 - ε * ‖gStar‖| := by
      have : α s - ε * Real.exp s * ‖gStar‖ =
          (α s - Real.exp s * α 0) + Real.exp s * (α 0 - ε * ‖gStar‖) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (Real.exp_pos s)])
    have h3 : Real.exp s * |α 0 - ε * ‖gStar‖| ≤ C₀ * ε ^ 2 :=
      (mul_le_mul (Real.exp_le_one_iff.2 hs.2) h2 (abs_nonneg _) zero_le_one).trans (by linarith)
    linarith
  have hhd : ∀ s, HasDerivAt h (linA (h s) + projPerp (remR (g s))) s := fun s => by
    refine (projPerp.hasFDerivAt.comp_hasDerivAt s (hgd s)).congr_deriv ?_
    have hsp : vfF (g s) = linA (g s) + remR (g s) := by simp only [remR, add_sub_cancel]
    have hgs_sp : g s = α s • e1 + h s := by
      change g s = α s • e1 + (g s - (inner ℝ e1 (g s)) • e1)
      rw [real_inner_comm (g s) e1]; abel
    have hAh_orth : inner ℝ (linA (h s)) e1 = 0 := by
      rw [linA_symm, linA_e1]; exact projPerp_orth (g s)
    have he1 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, norm_e1, one_pow]
    have hpe1 : projPerp e1 = 0 := by
      change e1 - (inner ℝ e1 e1) • e1 = 0; rw [he1, one_smul, sub_self]
    have hpAh : projPerp (linA (h s)) = linA (h s) := by
      change linA (h s) - (inner ℝ e1 (linA (h s))) • e1 = linA (h s)
      rw [real_inner_comm _ e1, hAh_orth, zero_smul, sub_zero]
    have hpA : projPerp (linA (g s)) = linA (h s) := by
      calc projPerp (linA (g s))
          = projPerp (linA (α s • e1 + h s)) := congrArg (fun v => projPerp (linA v)) hgs_sp
        _ = linA (h s) := by
            rw [map_add, map_smul, linA_e1, map_add, map_smul, hpe1, hpAh, smul_zero, zero_add]
    rw [hsp, map_add, hpA]
  have hh_approx : ∀ s ≤ 0, ‖h s‖ ≤ 1200 * ε ^ 2 := fun s hs => by
    let K4 : ℝ := 2 * (800 * ε ^ 2) ^ 2
    let q : ℝ → ℝ := fun σ => Real.exp (σ / 2) * ‖h σ‖ ^ 2 - K4 * Real.exp σ
    have hqd : ∀ σ, HasDerivAt q
        (Real.exp (σ / 2) * ((1 / 2 : ℝ) * ‖h σ‖ ^ 2 + 2 * inner ℝ (linA (h σ)) (h σ) +
          2 * inner ℝ (projPerp (remR (g σ))) (h σ)) - K4 * Real.exp σ) σ := fun σ => by
      have h1 := ((hasDerivAt_id σ).div_const 2).exp
      have h2 : HasDerivAt (fun τ => ‖h τ‖ ^ 2)
          (2 * inner ℝ (linA (h σ) + projPerp (remR (g σ))) (h σ)) σ :=
        (((hhd σ).inner ℝ (hhd σ)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ => (real_inner_self_eq_norm_sq (h τ)).symm)).congr_deriv
          (by rw [real_inner_comm _ (h σ)]; ring)
      exact ((h1.mul h2).sub ((Real.hasDerivAt_exp σ).const_mul K4)).congr_deriv
        (by simp only [id_eq]; rw [inner_add_left]; ring)
    have hq_anti : AntitoneOn q (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun σ _ => (hqd σ).continuousAt.continuousWithinAt)
      (fun σ _ => (hqd σ).differentiableAt.differentiableWithinAt)
      (fun σ hσ => by
        have hσ0 : σ ≤ 0 := interior_subset (s := Set.Iic 0) hσ
        rw [(hqd σ).deriv]
        have hA := linA_perp_le (projPerp_orth (g σ))
        have hcs : 2 * inner ℝ (projPerp (remR (g σ))) (h σ) ≤
            (1 / 2 : ℝ) * ‖h σ‖ ^ 2 + 2 * ‖remR (g σ)‖ ^ 2 := by
          have h1 : inner ℝ (projPerp (remR (g σ))) (h σ) ≤ ‖remR (g σ)‖ * ‖h σ‖ :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_projPerp_le _) (norm_nonneg _))
          nlinarith [sq_nonneg (‖h σ‖ - 2 * ‖remR (g σ)‖)]
        have hmid : (1 / 2 : ℝ) * ‖h σ‖ ^ 2 + 2 * inner ℝ (linA (h σ)) (h σ) +
            2 * inner ℝ (projPerp (remR (g σ))) (h σ) ≤ 2 * ‖remR (g σ)‖ ^ 2 := by linarith
        have hR2 : Real.exp (σ / 2) * (2 * ‖remR (g σ)‖ ^ 2) ≤ K4 * Real.exp σ := by
          have hr := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hrem_dec σ hσ0)
          calc Real.exp (σ / 2) * (2 * ‖remR (g σ)‖ ^ 2)
              ≤ Real.exp (σ / 2) * (2 * (800 * ε ^ 2 * Real.exp (3 / 2 * σ)) ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ = K4 * Real.exp (7 / 2 * σ) := by
                have hexp2 : Real.exp (3 / 2 * σ) ^ 2 = Real.exp (3 * σ) := by
                  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
                have hexp3 : Real.exp (σ / 2) * Real.exp (3 * σ) = Real.exp (7 / 2 * σ) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc Real.exp (σ / 2) * (2 * (800 * ε ^ 2 * Real.exp (3 / 2 * σ)) ^ 2)
                    = K4 * (Real.exp (σ / 2) * Real.exp (3 / 2 * σ) ^ 2) := by
                        simp only [K4]; ring
                  _ = K4 * Real.exp (7 / 2 * σ) := by rw [hexp2, hexp3]
            _ ≤ K4 * Real.exp σ := mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 (by linarith)) (by positivity)
        linarith [mul_le_mul_of_nonneg_left hmid (Real.exp_pos (σ / 2)).le])
    have hq_bot : Tendsto q atBot (nhds 0) := by
      have he1 : Tendsto (fun σ : ℝ => Real.exp (σ / 2)) atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num))
      have hh0 : Tendsto (fun σ => ‖h σ‖ ^ 2) atBot (nhds 0) := by
        have hc := (projPerp.continuous.tendsto 0).comp hbot
        rw [map_zero] at hc
        have hp := hc.norm.pow 2; rwa [norm_zero, zero_pow (by norm_num)] at hp
      have ht1 : Tendsto (fun σ => Real.exp (σ / 2) * ‖h σ‖ ^ 2) atBot (nhds 0) := by
        have hm := he1.mul hh0; rwa [mul_zero] at hm
      have ht2 : Tendsto (fun σ => K4 * Real.exp σ) atBot (nhds 0) := by
        have hm := Real.tendsto_exp_atBot.const_mul K4; rwa [mul_zero] at hm
      have hsub := ht1.sub ht2; rwa [sub_self] at hsub
    have hqle : q s ≤ 0 := ge_of_tendsto hq_bot
      (eventually_atBot.2 ⟨s, fun σ hσ => hq_anti (hσ.trans hs) hs hσ⟩)
    have hsq : ‖h s‖ ^ 2 ≤ K4 := by
      have h1 : Real.exp (s / 2) * ‖h s‖ ^ 2 ≤ K4 * Real.exp s := sub_nonpos.1 hqle
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-s / 2)).le
      rw [← mul_assoc, ← Real.exp_add, show -s / 2 + s / 2 = 0 by ring, Real.exp_zero, one_mul,
        show Real.exp (-s / 2) * (K4 * Real.exp s) = K4 * (Real.exp (-s / 2) * Real.exp s) by ring,
        ← Real.exp_add, show -s / 2 + s = s / 2 by ring] at hm
      exact hm.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith)))
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    exact hsq.trans (by simp only [K4]; nlinarith [sq_nonneg (ε ^ 2)])
  have h0_lower : ∀ s ∈ Set.Icc (-1 : ℝ) 0, ∀ r ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      (1 / 10 : ℝ) * ε ≤ primJ (g s) r 0 := fun s hs r hr => by
    have hdiff : ‖g s - (ε * Real.exp s) • gStar‖ ≤ (2000 + C₀) * ε ^ 2 := by
      have hsp : g s - (ε * Real.exp s) • gStar =
          (α s - ε * Real.exp s * ‖gStar‖) • e1 + h s := by
        have hgs : g s = α s • e1 + h s := by
          change g s = α s • e1 + (g s - (inner ℝ e1 (g s)) • e1)
          rw [real_inner_comm (g s) e1]; abel
        have hge : gStar = ‖gStar‖ • e1 := by
          have hne : ‖gStar‖ ≠ 0 := by linarith [norm_gStar_bounds.1]
          simp only [e1, smul_smul, mul_inv_cancel₀ hne, one_smul]
        conv_lhs => rw [hgs, hge]
        simp [smul_smul, sub_smul]; abel
      rw [hsp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs]
      linarith [hα_approx s hs, hh_approx s hs.2]
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hpt : |primJ (g s) r 0 - ε * Real.exp s * Real.sin (Real.pi * r)| ≤
        (2000 + C₀) * ε ^ 2 := by
      have hid : primJ (g s) r 0 - ε * Real.exp s * Real.sin (Real.pi * r) =
          primJ (g s - (ε * Real.exp s) • gStar) r 0 := by
        have := congrArg (coordCLM 0) (map_sub (primJCLM r hrI) (g s) ((ε * Real.exp s) • gStar))
        have h2 := congrArg (coordCLM 0) (map_smul (primJCLM r hrI) (ε * Real.exp s) gStar)
        change primJ (g s - (ε * Real.exp s) • gStar) r 0 =
          primJ (g s) r 0 - primJ ((ε * Real.exp s) • gStar) r 0 at this
        change primJ ((ε * Real.exp s) • gStar) r 0 =
          ε * Real.exp s * primJ gStar r 0 at h2
        rw [this, h2, primJ_gStar hrI]; simp
      rw [hid]
      exact ((abs_coord_le_norm _ 0).trans (norm_primJ_le _ hrI)).trans hdiff
    have hexp_lo : (1 / 3 : ℝ) ≤ Real.exp s := by
      have h1 : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.2 hs.1
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) h2
      exact h3.trans h1
    have hsin_lo : (3 / 5 : ℝ) ≤ Real.sin (Real.pi * r) := by
      have hsq2 : (3 / 5 : ℝ) ≤ Real.sqrt 2 / 2 := by
        rw [le_div_iff₀ (by norm_num), ← sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg 2)]
        norm_num
      have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * r) := by
        by_cases hhalf : r ≤ 1 / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos, hr.1])
        · push Not at hhalf
          rw [← Real.sin_pi_sub (Real.pi * r)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos, hr.2])
      rw [Real.sin_pi_div_four] at hsin_ge
      exact hsq2.trans hsin_ge
    have hprod : (1 / 5 : ℝ) * ε ≤ ε * Real.exp s * Real.sin (Real.pi * r) := by
      have : (1 / 5 : ℝ) ≤ Real.exp s * Real.sin (Real.pi * r) :=
        calc (1 / 5 : ℝ) = (1 / 3) * (3 / 5) := by norm_num
          _ ≤ Real.exp s * Real.sin (Real.pi * r) :=
            mul_le_mul hexp_lo hsin_lo (by norm_num) (by positivity)
      calc (1 / 5 : ℝ) * ε = ε * (1 / 5) := mul_comm _ _
        _ ≤ ε * (Real.exp s * Real.sin (Real.pi * r)) := mul_le_mul_of_nonneg_left this hε.le
        _ = ε * Real.exp s * Real.sin (Real.pi * r) := (mul_assoc _ _ _).symm
    have herr : (2000 + C₀) * ε ^ 2 ≤ (1 / 10 : ℝ) * ε := by
      calc (2000 + C₀) * ε ^ 2 = ((2000 + C₀) * ε) * ε := by ring
        _ ≤ (1 / 10) * ε := mul_le_mul_of_nonneg_right hε2 hε.le
    linarith [(abs_le.1 hpt).1]
  -- Step 4: Integrate `d/ds (exp s * primJ (g s) t 1) ≥ 0` on `(-∞, 0]` and lower-bound on `[-1, 0]`
  intro t ht
  have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
  let z1 : ℝ → ℝ := fun s => Real.exp s * primJ (g s) t 1
  let rhs : ℝ → ℝ := fun s => Real.exp s * ∫ r in Set.Icc (0 : ℝ) 1,
    (min t r - t * r) * ((1 - Real.cos (primJ (g s) r 0)) * Real.cos (primJ (g s) r 1))
  have hz1d : ∀ s, HasDerivAt z1 (rhs s) s := fun s => by
    have hj : HasDerivAt (fun σ => primJ (g σ) t 1) (primJ (vfF (g s)) t 1) s :=
      ((coordCLM 1).comp (primJCLM t htI)).hasFDerivAt.comp_hasDerivAt s (hgd s)
    have hvf1 : primJ (vfF (g s)) t 1 = -primJ (g s) t 1 +
        ∫ r in Set.Icc (0 : ℝ) 1, (min t r - t * r) *
          ((1 - Real.cos (primJ (g s) r 0)) * Real.cos (primJ (g s) r 1)) := by
      have h1 := congrArg (coordCLM 1) (map_add (primJCLM t htI) (-g s)
        (greenToD0 (fun r => gradV (primJ (g s) r))
          (contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn (g s)))))
      have h2 := congrArg (coordCLM 1) (map_neg (primJCLM t htI) (g s))
      have hc : ContinuousOn (fun r => gradV (primJ (g s) r)) (Set.Icc 0 1) :=
        contDiff_gradV.continuous.comp_continuousOn (primJ_continuousOn (g s))
      have h3 : primJ (greenToD0 (fun r => gradV (primJ (g s) r)) hc) t 1 =
          ∫ r in Set.Icc (0 : ℝ) 1, (min t r - t * r) * (gradV (primJ (g s) r) 1) := by
        have hp : primJ (greenToD0 (fun r => gradV (primJ (g s) r)) hc) t =
            ∫ r in Set.Icc (0 : ℝ) 1, (min t r - t * r) • gradV (primJ (g s) r) :=
          (primJ_toD0 (contOn_memLp (greenDeriv_continuousOn hc)) _ htI).trans
            (greenDeriv_primitive hc htI)
        have hgi : IntegrableOn
            (fun r => (min t r - t * r) • gradV (primJ (g s) r)) (Set.Icc 0 1) volume :=
          (((continuousOn_const.inf continuousOn_id).sub
            (continuousOn_const.mul continuousOn_id)).smul hc).integrableOn_Icc
        have hcomm := (coordCLM 1).integral_comp_comm hgi
        simpa using (congrArg (coordCLM 1) hp).trans hcomm.symm
      change primJ (vfF (g s)) t 1 = primJ (-g s) t 1 + primJ (greenToD0 _ hc) t 1 at h1
      change primJ (-g s) t 1 = -primJ (g s) t 1 at h2
      rw [h1, h2, h3]; rfl
    exact ((Real.hasDerivAt_exp s).mul hj).congr_deriv (by rw [hvf1]; simp only [rhs]; ring)
  have hG_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ min t r - t * r := fun r hr => by
    by_cases htr : t ≤ r
    · rw [min_eq_left htr]
      have : t * (1 - r) ≥ 0 := mul_nonneg htI.1 (sub_nonneg.2 hr.2); linarith
    · push Not at htr; rw [min_eq_right htr.le]
      have : r * (1 - t) ≥ 0 := mul_nonneg hr.1 (sub_nonneg.2 htI.2); linarith
  have hrhs_nn : ∀ s ≤ 0, 0 ≤ rhs s := fun s hs =>
    mul_nonneg (Real.exp_pos s).le (setIntegral_nonneg measurableSet_Icc fun r hr =>
      mul_nonneg (hG_nn r hr) (mul_nonneg (by linarith [Real.cos_le_one (primJ (g s) r 0)])
        (by linarith [(cos_quad_bounds (((abs_coord_le_norm _ 1).trans
          (norm_primJ_le (g s) hr)).trans ((hg_small s hs).trans (by norm_num)))).1])))
  have hz1_mono : MonotoneOn z1 (Set.Iic 0) := monotoneOn_of_deriv_nonneg (convex_Iic 0)
    (fun s _ => (hz1d s).continuousAt.continuousWithinAt)
    (fun s _ => (hz1d s).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hz1d s).deriv]; exact hrhs_nn s (interior_subset (s := Set.Iic 0) hs))
  have hz1_m1_nn : 0 ≤ z1 (-1) := by
    have hlim : Tendsto z1 atBot (nhds 0) := by
      let L : D0 →L[ℝ] ℝ := (coordCLM 1).comp (primJCLM t htI)
      have hp : Tendsto (fun s => primJ (g s) t 1) atBot (nhds 0) := by
        have hc : Tendsto (L ∘ g) atBot (nhds (L 0)) := (L.continuous.tendsto 0).comp hbot
        rwa [map_zero] at hc
      have hm := Real.tendsto_exp_atBot.mul hp; rwa [mul_zero] at hm
    exact le_of_tendsto hlim (eventually_atBot.2 ⟨-1, fun s hs =>
      hz1_mono (hs.trans (by norm_num)) (by norm_num) hs⟩)
  have hrhs_lo : ∀ s ∈ Set.Icc (-1 : ℝ) 0, (1 / 19200 : ℝ) * ε ^ 2 * t ≤ rhs s := fun s hs => by
    let ig : ℝ → ℝ := fun r => (min t r - t * r) *
      ((1 - Real.cos (primJ (g s) r 0)) * Real.cos (primJ (g s) r 1))
    have hig_i : IntegrableOn ig (Set.Icc 0 1) := by
      have hc0 := (coordCLM 0).continuous.comp_continuousOn (primJ_continuousOn (g s))
      have hc1 := (coordCLM 1).continuous.comp_continuousOn (primJ_continuousOn (g s))
      exact (((continuousOn_const.inf continuousOn_id).sub
        (continuousOn_const.mul continuousOn_id)).mul
        ((continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hc0)).mul
          (Real.continuous_cos.comp_continuousOn hc1))).integrableOn_Icc
    have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Icc 0 1 := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h1 : ∫ r in Set.Icc (1 / 4 : ℝ) (3 / 4), ig r ≤ ∫ r in Set.Icc (0 : ℝ) 1, ig r :=
      setIntegral_mono_set hig_i
        (ae_restrict_of_forall_mem measurableSet_Icc fun r hr =>
          mul_nonneg (hG_nn r hr) (mul_nonneg (by linarith [Real.cos_le_one (primJ (g s) r 0)])
            (by linarith [(cos_quad_bounds (((abs_coord_le_norm _ 1).trans
              (norm_primJ_le (g s) hr)).trans ((hg_small s hs.2).trans (by norm_num)))).1])))
        hsub.eventuallyLE
    have h2 : (1 / 6400 : ℝ) * ε ^ 2 * t ≤ ∫ r in Set.Icc (1 / 4 : ℝ) (3 / 4), ig r := by
      have hpt : ∀ r ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), (1 / 3200 : ℝ) * ε ^ 2 * t ≤ ig r :=
        fun r hr => by
          have hrI := hsub hr
          have hG : (1 / 4 : ℝ) * t ≤ min t r - t * r := by
            rw [min_eq_left (by linarith [ht.2, hr.1])]
            nlinarith [ht.1, hr.2]
          have hx0_abs : |primJ (g s) r 0| ≤ 1 :=
            ((abs_coord_le_norm _ 0).trans (norm_primJ_le (g s) hrI)).trans
              ((hg_small s hs.2).trans (by norm_num))
          have hx1_abs : |primJ (g s) r 1| ≤ 1 :=
            ((abs_coord_le_norm _ 1).trans (norm_primJ_le (g s) hrI)).trans
              ((hg_small s hs.2).trans (by norm_num))
          have hc0 : (1 / 400 : ℝ) * ε ^ 2 ≤ 1 - Real.cos (primJ (g s) r 0) := by
            have := (cos_quad_bounds hx0_abs).2.1
            have hlo := h0_lower s hs r hr
            have hsq := (sq_le_sq₀ (by positivity) (by linarith)).2 hlo
            linarith
          have hc1 : (1 / 2 : ℝ) ≤ Real.cos (primJ (g s) r 1) := (cos_quad_bounds hx1_abs).1
          have hcc : (1 / 800 : ℝ) * ε ^ 2 ≤
              (1 - Real.cos (primJ (g s) r 0)) * Real.cos (primJ (g s) r 1) := by
            calc (1 / 800 : ℝ) * ε ^ 2 = ((1 / 400) * ε ^ 2) * (1 / 2) := by ring
              _ ≤ _ := mul_le_mul hc0 hc1 (by norm_num)
                (by linarith [Real.cos_le_one (primJ (g s) r 0)])
          calc (1 / 3200 : ℝ) * ε ^ 2 * t = ((1 / 4) * t) * ((1 / 800) * ε ^ 2) := by ring
            _ ≤ ig r := mul_le_mul hG hcc (by positivity) (hG_nn r hrI)
      have hint := setIntegral_mono_on (integrableOn_const (by simp)) (hig_i.mono_set hsub)
        measurableSet_Icc hpt
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hint
      linarith
    have hexp_lo : (1 / 3 : ℝ) ≤ Real.exp s := by
      have h1' : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.2 hs.1
      have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      exact h3.trans h1'
    calc (1 / 19200 : ℝ) * ε ^ 2 * t = (1 / 3) * ((1 / 6400) * ε ^ 2 * t) := by ring
      _ ≤ rhs s := by
          have htp : 0 < t := ht.1
          exact mul_le_mul hexp_lo (h2.trans h1) (by positivity) (Real.exp_pos s).le
  let aux : ℝ → ℝ := fun s => z1 s - ((1 / 19200 : ℝ) * ε ^ 2 * t) * s
  have haux_mono : MonotoneOn aux (Set.Icc (-1) 0) := monotoneOn_of_deriv_nonneg
    (convex_Icc (-1) 0)
    (fun s _ => ((hz1d s).sub ((hasDerivAt_id s).const_mul _)).continuousAt.continuousWithinAt)
    (fun s _ => ((hz1d s).sub ((hasDerivAt_id s).const_mul _)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hd : HasDerivAt aux (rhs s - (1 / 19200 : ℝ) * ε ^ 2 * t) s :=
        ((hz1d s).sub ((hasDerivAt_id s).const_mul
          ((1 / 19200 : ℝ) * ε ^ 2 * t))).congr_deriv (by simp only [id_eq, mul_one])
      rw [hd.deriv]
      linarith [hrhs_lo s (interior_subset (s := Set.Icc (-1) 0) hs)])
  have hcmp := haux_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  simp only [aux, z1, Real.exp_zero, one_mul, mul_zero, sub_zero, mul_neg_one] at hcmp
  linarith

/-! ### Section 7. Proof of `OMA.disproof` -/

lemma admissible_lift_qZero {ε : ℝ} (hε : 0 < ε) :
    OMA.S_mo_419124.IsAdmissibleLift 2 T2 gM2 conn2 Tstar2 cb2 L2 qZero
      (fun _ : ℝ × ℝ => ((0 : T2), (0 : E2)))
      (fun z : ℝ × ℝ => (ε * Real.sin (Real.pi * z.2)) • equiv4 (mkE2 1 0, 0)) := by
  let p₀ : Tstar2 := (0, 0)
  let w₀ : E4 := equiv4 (mkE2 1 0, 0)
  refine ⟨contMDiff_const, contMDiff_mkTangent_Tstar.2 ⟨contMDiff_const,
      ((contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_snd))).smul contDiff_const).contMDiff⟩,
    ⟨fun _ => p₀, fun _ _ => Metric.tendstoUniformlyOn_iff.2 fun δ hδ =>
      Eventually.of_forall fun _ _ _ => by rw [dist_self]; exact hδ⟩,
    ⟨fun t => OMA.S_mo_419124.mkTangent (2 * 2) p₀ ((ε * Real.sin (Real.pi * t)) • w₀),
      fun _ _ => Metric.tendstoUniformlyOn_iff.2 fun δ hδ =>
        Eventually.of_forall fun _ _ _ => by
          dsimp only [OMA.S_mo_419124.mkTangent]; rw [dist_self]; exact hδ⟩,
    show (ε * Real.sin (Real.pi * 0)) • w₀ = (0 : E4) by simp,
    show (ε * Real.sin (Real.pi * 1)) • w₀ = (0 : E4) by simp,
    qZero, xiScaled ε, fun _ => rfl, qZero_mem_unstable, fun t _ f hf => ?_,
    xiScaled_inTangentUnstable hε⟩
  have hv_eq : tvec (xiScaled ε) t = (ε * Real.sin (Real.pi * t)) • mkE2 1 0 :=
    ext_E2 (by simp [xiScaled, mkTPath, tvec, mul_one]) (by simp [xiScaled, mkTPath, tvec])
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f 0 (tvec (xiScaled ε) t) =
    mfderiv (𝓡 (2 * 2)) 𝓘(ℝ, ℝ) (f ∘ Prod.fst) p₀ ((ε * Real.sin (Real.pi * t)) • w₀)
  have hcomp : mfderiv (𝓡 (2 * 2)) 𝓘(ℝ, ℝ) (f ∘ Prod.fst) p₀
        ((ε * Real.sin (Real.pi * t)) • w₀) =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f 0
        (mfderiv (𝓡 (2 * 2)) (𝓡 2) Prod.fst p₀ ((ε * Real.sin (Real.pi * t)) • w₀)) := by
    rw [mfderiv_comp p₀ ((hf 0).mdifferentiableAt (by simp))
      ((contMDiff_proj_Tstar p₀).mdifferentiableAt (by simp))]; rfl
  have hpr : mfderiv (𝓡 (2 * 2)) (𝓡 2) Prod.fst p₀ ((ε * Real.sin (Real.pi * t)) • w₀) =
      (ε * Real.sin (Real.pi * t)) • mkE2 1 0 := by
    have hm := (mfderiv (𝓡 (2 * 2)) (𝓡 2) Prod.fst p₀).map_smul (ε * Real.sin (Real.pi * t)) w₀
    have hw : mfderiv (𝓡 (2 * 2)) (𝓡 2) Prod.fst p₀ w₀ = mkE2 1 0 :=
      (mfderiv_proj_Tstar p₀ w₀).trans (ext_E2 (by simp [w₀, equiv4]) (by simp [w₀, equiv4]))
    exact hm.trans (congrArg _ hw)
  rw [hv_eq, hcomp, hpr]

lemma no_smooth_complete_metric_family
    (g : OMA.S_mo_419124.SmoothCompleteMetricFamily (2 * 2) Tstar2)
    (hg : ∀ (u : ℝ × ℝ → Tstar2) (Y : ∀ z : ℝ × ℝ, TangentSpace (𝓡 (2 * 2)) (u z)),
      OMA.S_mo_419124.IsAdmissibleLift 2 T2 gM2 conn2 Tstar2 cb2 L2 qZero u Y →
      ∃ γ' : Path2, (∀ t ∈ Set.Icc (0 : ℝ) 1, γ'.toFun t =
        cb2.proj ((g.metric t).exp (OMA.S_mo_419124.mkTangent (2 * 2) (u (0, t)) (Y (0, t))))) ∧
        γ' ∈ OMA.S_mo_419124.unstableManifold 2 T2 gM2 conn2 L2 qZero) :
    False := by
  let p₀ : Tstar2 := (0, 0)
  let w₀ : E4 := equiv4 (mkE2 1 0, 0)
  rcases (metric_family_taylor g).2 with ⟨u₁, M₂, C₀, hu₁, _, hM₂, hC₀, htay⟩
  let ε : ℝ := min u₁ (min (1 / 50000) (1 / (10 * (2000 + C₀))))
  have hε : 0 < ε := lt_min hu₁ (lt_min (by norm_num) (by positivity))
  let u : ℝ × ℝ → Tstar2 := fun _ => p₀
  let Y : ∀ z : ℝ × ℝ, TangentSpace (𝓡 (2 * 2)) (u z) :=
    fun z => (ε * Real.sin (Real.pi * z.2)) • w₀
  have hadm := admissible_lift_qZero hε
  rcases hg u Y hadm with ⟨γ', hγ'_eq, hγ'_mem⟩
  rcases htay ε hε (min_le_left _ _) with ⟨φ, hφ_cd, hφ0, hφ1, hφ_π, hφ1_bd, hφ_der⟩
  rcases lift_unstable_flow hγ'_mem with ⟨gf, hgf_d, hgf_bot, hgf_prim, hgf_vel⟩
  let γφ : Path2 := mkBasedPath φ (deriv φ) hφ0 (hφ1 ▸ lat2.zero_mem)
    ((contOn_memLp ((hφ_cd.continuous_deriv (by simp)).continuousOn)))
    (fun a _ b _ _ => (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => (hφ_cd.differentiable (by simp) τ).hasDerivAt)
      ((hφ_cd.continuous_deriv (by simp)).intervalIntegrable a b)).symm)
  have hto_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ'.toFun t = γφ.toFun t := fun t ht =>
    (hγ'_eq t ht).trans (hφ_π t ht).symm
  have hlift_φ : ∀ t ∈ Set.Icc (0 : ℝ) 1, primJ (gf 0) t = φ t := fun t ht => by
    rw [hgf_prim t ht, liftPath_eq_of_toFun_eq hto_eq t ht]
    change ∫ τ in (0 : ℝ)..t, deriv φ τ = φ t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => (hφ_cd.differentiable (by simp) τ).hasDerivAt)
      ((hφ_cd.continuous_deriv (by simp)).intervalIntegrable 0 t), hφ0, sub_zero]
  have hgf0_bd : ‖gf 0 - ε • gStar‖ ≤ C₀ * ε ^ 2 :=
    d0_sub_smul_norm_le (gf 0) gStar (mul_nonneg hC₀ (sq_nonneg ε))
      (hφ_cd.continuous_deriv (by simp)) gStarFun_cont hgf_vel
      (path_vel_ae_eq_of_toFun_eq hto_eq) (contOn_memLp gStarFun_cont.continuousOn).coeFn_toLp
      hφ_der
  have hlo := unstable_second_coord_lower hC₀ hε (min_le_right _ _) hgf_d hgf_bot hgf0_bd
  let t₀ : ℝ := min (1 / 8) (1 / (400000 * (M₂ + 1)))
  have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have h1 := hlo t₀ ht₀
  rw [hlift_φ t₀ ⟨ht₀.1.le, by linarith [ht₀.2]⟩] at h1
  have h2 := (le_abs_self _).trans (hφ1_bd t₀ ⟨ht₀.1.le, by linarith [ht₀.2]⟩)
  have hcmp : (1 / 19200 : ℝ) * ε ^ 2 * t₀ ≤ M₂ * Real.pi ^ 2 * ε ^ 2 * t₀ ^ 2 := h1.trans h2
  have hpos : 0 < ε ^ 2 * t₀ := mul_pos (sq_pos_of_pos hε) ht₀.1
  have hdiv : (1 / 19200 : ℝ) ≤ M₂ * Real.pi ^ 2 * t₀ :=
    le_of_mul_le_mul_right (by linarith [show M₂ * Real.pi ^ 2 * t₀ * (ε ^ 2 * t₀) =
      M₂ * Real.pi ^ 2 * ε ^ 2 * t₀ ^ 2 by ring,
      show (1 / 19200 : ℝ) * (ε ^ 2 * t₀) = (1 / 19200 : ℝ) * ε ^ 2 * t₀ by ring]) hpos
  have ht₀_le : t₀ ≤ 1 / (400000 * (M₂ + 1)) := min_le_right _ _
  have hup : M₂ * Real.pi ^ 2 * t₀ ≤ 10 * (M₂ + 1) * (1 / (400000 * (M₂ + 1))) := by
    have hmp : M₂ * Real.pi ^ 2 ≤ 10 * (M₂ + 1) := by nlinarith [pi_sq_lt_ten]
    exact mul_le_mul hmp ht₀_le ht₀.1.le (by positivity)
  have hsimp : 10 * (M₂ + 1) * (1 / (400000 * (M₂ + 1))) = 1 / 40000 := by field_simp; ring
  linarith

end MO419124Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419124.main) := by
  intro hmain
  rcases hmain 2 MO419124Disproof.T2 MO419124Disproof.gM2 MO419124Disproof.conn2
      MO419124Disproof.Tstar2 MO419124Disproof.cb2 0 0 MO419124Disproof.L2
      MO419124Disproof.isMorseLagrangian_L2 MO419124Disproof.qZero
      MO419124Disproof.isCriticalPath_qZero with ⟨g, hg⟩
  exact MO419124Disproof.no_smooth_complete_metric_family g hg
