import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1
import Mathlib

/-! Plant rigid Morse equilibria near a direction-determining array and retain the old sample. -/


namespace OMA.MaxwellWeakProbe.Aux
open scoped RealInnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹)^2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]

lemma coulomb_undo (v : E) : coulomb (undo v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
  have hn : ‖undo v‖ = (Real.sqrt ‖v‖)⁻¹ := by
    rw [undo, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (norm_nonneg v)]
  rw [coulomb, hn, undo, smul_smul]
  simp [hs.ne']

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma undo_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 undo v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  have hp := norm_pos_iff.mpr h
  exact (((hn.sqrt hp.ne').pow 3).inv (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')).smul contDiffAt_id


end OMA.MaxwellWeakProbe.Aux

namespace OMA.MaxwellWeakProbe.Scale
open OMA.MaxwellWeakProbe.Aux
lemma coulomb_positive_smul (r : ℝ) (hr : 0 < r) (x : E) :
    coulomb (r • x) = (r ^ 2)⁻¹ • coulomb x := by
  simp only [coulomb, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_inv_rev, smul_smul]
  congr 1
  field_simp
end OMA.MaxwellWeakProbe.Scale

namespace OMA.MaxwellWeakProbe.Homogeneity
open OMA.MaxwellWeakProbe.Aux
/-- Differential of the Coulomb kernel respects its degree-minus-two homogeneity. -/
lemma coulomb_derivative_homogeneous (r : ℝ) (hr : 0 < r) (z v : E) (hz : z ≠ 0) :
    fderiv ℝ coulomb (r • z) (r • v) = (r ^ 2)⁻¹ • fderiv ℝ coulomb z v := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrz : r • z ≠ 0 := smul_ne_zero hr0 hz
  have h1 := (((coulomb_smooth hrz).differentiableAt one_ne_zero).hasFDerivAt).comp z
    ((hasFDerivAt_id z).const_smul r)
  have h2 := (((coulomb_smooth hz).differentiableAt one_ne_zero).hasFDerivAt).const_smul ((r ^ 2)⁻¹)
  have hf : (fun y : E => coulomb (r • y)) = fun y => (r ^ 2)⁻¹ • coulomb y :=
    funext (OMA.MaxwellWeakProbe.Scale.coulomb_positive_smul r hr)
  change HasFDerivAt (fun y : E => coulomb (r • y)) _ z at h1
  rw [hf] at h1
  have he := h1.unique h2
  have hv := congrArg (fun L : E →L[ℝ] E => L v) he
  simpa using hv


end OMA.MaxwellWeakProbe.Homogeneity

/-! The Coulomb probe kernel is locally invertible away from its pole and
its force and derivative have exact scaling under a weak probe. -/

namespace OMA.MaxwellWeakProbe
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellWeakProbe.Homogeneity

/-- The derivative of the explicit inverse is a left inverse of the kernel derivative. -/
theorem kernel_derivative_left_inverse {v : E} (hv : v ≠ 0) :
    (fderiv ℝ undo (coulomb v)).comp (fderiv ℝ coulomb v) = 1 := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hd := ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt.comp v
    ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have he : undo ∘ coulomb = id := funext undo_coulomb
  rw [he] at hd
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : E →L[ℝ] E => L x) (hd.unique (hasFDerivAt_id v))

/-- The same derivative is a two-sided inverse. -/
theorem kernel_derivative_right_inverse {v : E} (hv : v ≠ 0) :
    (fderiv ℝ coulomb v).comp (fderiv ℝ undo (coulomb v)) = 1 := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hc : HasFDerivAt coulomb (fderiv ℝ coulomb v) (undo (coulomb v)) := by
    simpa only [undo_coulomb] using ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have hd := hc.comp (coulomb v) ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt
  have he : coulomb ∘ undo = id := funext coulomb_undo
  rw [he] at hd
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : E →L[ℝ] E => L x) (hd.unique (hasFDerivAt_id (coulomb v)))

/-- A probe of strength δ² at b, viewed at b+δv, has unscaled force K(v). -/
theorem probe_force (δ : ℝ) (hδ : 0 < δ) (b v : E) :
    (δ^2) • coulomb ((b + δ • v) - b) = coulomb v := by
  rw [add_sub_cancel_left, OMA.MaxwellWeakProbe.Scale.coulomb_positive_smul δ hδ, smul_smul]
  simp [pow_ne_zero 2 hδ.ne']

/-- The spatial derivative of that force is δ⁻¹ times DK(v). -/
theorem probe_derivative (δ : ℝ) (hδ : 0 < δ) (b v : E) (hv : v ≠ 0) :
    fderiv ℝ (fun x : E => (δ^2) • coulomb (x-b)) (b + δ • v) =
      δ⁻¹ • fderiv ℝ coulomb v := by
  have hd : δ • v ≠ 0 := smul_ne_zero hδ.ne' hv
  have hc : HasFDerivAt coulomb (fderiv ℝ coulomb (δ • v)) ((b + δ • v)-b) := by
    simpa using ((coulomb_smooth hd).differentiableAt one_ne_zero).hasFDerivAt
  have hf := (hc.comp (b + δ • v) ((hasFDerivAt_id (b + δ • v)).sub_const b)).const_smul (δ^2)
  change HasFDerivAt (fun x : E => (δ^2) • coulomb (x-b)) _ _ at hf
  rw [hf.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, sub_zero]
  have hh := coulomb_derivative_homogeneous δ hδ v w hv
  rw [map_smul] at hh
  have he := congrArg (fun z : E => δ • z) hh
  simp only [smul_smul] at he
  have hcoeff : δ * (δ^2)⁻¹ = δ⁻¹ := by field_simp
  rw [hcoeff] at he
  simpa [pow_two] using he

end OMA.MaxwellWeakProbe

/-! The rank certificate for adding exact equilibrium probes. -/

namespace OMA.MaxwellProbeRank

open Filter
open scoped Topology

variable {J V E : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def probeMap (L : J → V →L[ℝ] E) (q : V) :
    (V × (J → ℝ)) →L[ℝ] (J → E) :=
  ContinuousLinearMap.pi fun j =>
    (L j).comp (ContinuousLinearMap.fst ℝ V (J → ℝ)) -
      ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℝ V (J → ℝ))).smulRight (L j q)

@[simp] theorem probeMap_apply (L : J → V →L[ℝ] E) (q : V)
    (z : V × (J → ℝ)) (j : J) :
    probeMap L q z j = L j z.1 - z.2 j • L j q := rfl

theorem probeMap_zero_iff (L : J → V →L[ℝ] E) (q : V)
    (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (z : V × (J → ℝ)) :
    probeMap L q z = 0 ↔ ∃ t : ℝ, z = t • (q, (fun _ : J => (1 : ℝ))) := by
  constructor
  · intro hz
    have hj (j : J) : L j z.1 = z.2 j • L j q := by
      have h := congrFun hz j
      exact sub_eq_zero.mp (by simpa only [probeMap_apply, Pi.zero_apply] using h)
    obtain ⟨t, ht⟩ := hrank z.1 (fun j => ⟨z.2 j, hj j⟩)
    refine ⟨t, Prod.ext ht ?_⟩
    funext j
    have he : z.2 j = t := by
      apply smul_left_injective ℝ (hne j)
      change z.2 j • L j q = t • L j q
      rw [← hj j, ht, map_smul]
    change z.2 j = t * 1
    simpa only [mul_one] using he
  · rintro ⟨t, rfl⟩
    ext j
    simp [map_smul]

theorem probeMap_ker_eq_span (L : J → V →L[ℝ] E) (q : V)
    (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q) :
    (probeMap L q).ker = Submodule.span ℝ {(q, (fun _ : J => (1 : ℝ)))} := by
  ext z
  change probeMap L q z = 0 ↔ _
  rw [Submodule.mem_span_singleton]
  exact (probeMap_zero_iff L q hne hrank z).trans
    ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩

/-- A slice avoiding the distinguished kernel direction remains injective
after applying any sufficiently close linear map. -/
theorem eventually_injective_probeSlice [Fintype J] {X P : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (L : J → V →L[ℝ] E) (q : V) (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (S : X →L[ℝ] (V × (J → ℝ))) (hS : Function.Injective S)
    (hslice : ∀ x : X, ∀ t : ℝ, S x = t • (q, (fun _ : J => (1 : ℝ))) → t = 0)
    {l : Filter P} {M : P → (V × (J → ℝ)) →L[ℝ] (J → E)}
    (hM : Tendsto M l (𝓝 (probeMap L q))) :
    ∀ᶠ p in l, Function.Injective ((M p).comp S) := by
  have hlim : Function.Injective ((probeMap L q).comp S) := by
    intro x y hxy
    have hzero : probeMap L q (S (x - y)) = 0 := by
      simpa only [ContinuousLinearMap.comp_apply, map_sub, sub_eq_zero] using hxy
    obtain ⟨t, ht⟩ := (probeMap_zero_iff L q hne hrank _).mp hzero
    have ht0 := hslice _ _ ht
    have hSzero : S (x - y) = S 0 := by simpa [ht0] using ht
    exact sub_eq_zero.mp (hS hSzero)
  have hc : Continuous (fun A : (V × (J → ℝ)) →L[ℝ] (J → E) => A.comp S) := by
    exact ((ContinuousLinearMap.compL ℝ X (V × (J → ℝ)) (J → E)).flip S).continuous
  have ht : Tendsto (fun p => (M p).comp S) l (𝓝 ((probeMap L q).comp S)) :=
    (hc.continuousAt.tendsto (x := probeMap L q)).comp hM
  exact ht (ContinuousLinearMap.isOpen_injective.mem_nhds hlim)

end OMA.MaxwellProbeRank

/-! Simultaneous implicit branches for probe equations with a block-diagonal
linearization. -/

open Filter
open scoped Topology

namespace OMA.MaxwellProbeImplicit

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace U] [CompleteSpace V] in
private theorem spatial_derivative {G : U × V → V} {p : U × V}
    (h : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun u => G (p.1, u)) p.2 =
      (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ U V) := by
  rcases p with ⟨t, u⟩
  exact (h.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) t u)).fderiv

/-- An implicit branch keeps the field zero and the spatial derivative invertible. -/
theorem implicit_branch (G : U × V → V) (t₀ : U) (u₀ : V)
    (hs : ContDiffAt ℝ 1 G (t₀, u₀)) (hz : G (t₀, u₀) = 0)
    (hinv : (fderiv ℝ (fun u => G (t₀, u)) u₀).IsInvertible) :
    ∃ u : U → V, u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ∀ᶠ t in 𝓝 t₀, G (t, u t) = 0 ∧
        (fderiv ℝ (fun v => G (t, v)) (u t)).IsInvertible := by
  let p : U × V := (t₀, u₀)
  change ContDiffAt ℝ 1 G p at hs
  change (fderiv ℝ (fun u => G (p.1, u)) p.2).IsInvertible at hinv
  rw [spatial_derivative (hs.differentiableAt one_ne_zero)] at hinv
  let u := hs.implicitFunction one_ne_zero hinv
  have hu : ContDiffAt ℝ 1 u t₀ := hs.contDiffAt_implicitFunction one_ne_zero hinv
  have hu₀ : u t₀ = u₀ := hs.implicitFunction_apply_self one_ne_zero hinv
  refine ⟨u, hu₀, hu, ?_⟩
  have hcont : ContinuousAt (fun z : U × V =>
      (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ U V)) p := by
    have hdf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : V →L[ℝ] V | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinvNear := hcont.tendsto (hopen.mem_nhds hinv)
  have hdiff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ G z :=
    (hs.eventually (by norm_num)).mono fun z h => h.differentiableAt one_ne_zero
  have ht : Tendsto (fun t => (t, u t)) (𝓝 t₀) (𝓝 p) :=
    tendsto_id.prodMk_nhds (hu.continuousAt.tendsto.trans (by rw [hu₀]))
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, ht hinvNear, ht hdiff]
    with t hEq hInv hDiff
  exact ⟨hEq.trans hz, spatial_derivative hDiff ▸ hInv⟩

/-- If each equation's spatial derivative acts only on its corresponding
probe variable, invertibility of the individual blocks suffices. -/
theorem simultaneous_probes {ι : Type*} [Fintype ι]
    (G : U × (ι → V) → (ι → V)) (t₀ : U) (u₀ : ι → V)
    (A : ι → V ≃L[ℝ] V)
    (hs : ContDiffAt ℝ 1 G (t₀, u₀)) (hz : ∀ i, G (t₀, u₀) i = 0)
    (hblocks : ∀ i, HasFDerivAt (fun u => G (t₀, u) i)
      ((A i : V →L[ℝ] V).comp (ContinuousLinearMap.proj i)) u₀) :
    ∃ u : U → (ι → V), u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ∀ᶠ t in 𝓝 t₀, (∀ i, G (t, u t) i = 0) ∧
        (fderiv ℝ (fun v => G (t, v)) (u t)).IsInvertible := by
  let L := ContinuousLinearEquiv.piCongrRight A
  have hL : HasFDerivAt (fun u => G (t₀, u)) (L : (ι → V) →L[ℝ] (ι → V)) u₀ := by
    apply hasFDerivAt_pi''
    intro i
    exact hblocks i
  have hInv : (fderiv ℝ (fun u => G (t₀, u)) u₀).IsInvertible := ⟨L, hL.fderiv.symm⟩
  obtain ⟨u, hu₀, hu, heq⟩ := implicit_branch G t₀ u₀ hs (funext hz) hInv
  refine ⟨u, hu₀, hu, heq.mono ?_⟩
  intro t ht
  exact ⟨fun i => congrFun ht.1 i, ht.2⟩

/-- Finitely many simple zeros continue under the same parameter. Their
continuations stay distinct and avoid any finite set of continuously moving
sites that they originally avoided. -/
theorem persistent_sample {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : U × V → V) (t₀ : U) (x₀ : ι → V) (a : U → κ → V)
    (hinit : Function.Injective x₀) (hsite : ∀ j, ContinuousAt (fun t => a t j) t₀)
    (haway : ∀ i j, x₀ i ≠ a t₀ j)
    (hs : ∀ i, ContDiffAt ℝ 1 G (t₀, x₀ i)) (hz : ∀ i, G (t₀, x₀ i) = 0)
    (hinv : ∀ i, (fderiv ℝ (fun v => G (t₀, v)) (x₀ i)).IsInvertible) :
    ∃ x : ι → U → V, (∀ i, x i t₀ = x₀ i ∧ ContDiffAt ℝ 1 (x i) t₀) ∧
      ∀ᶠ t in 𝓝 t₀, Function.Injective (fun i => x i t) ∧
        (∀ i j, x i t ≠ a t j) ∧
        ∀ i, G (t, x i t) = 0 ∧ (fderiv ℝ (fun v => G (t, v)) (x i t)).IsInvertible := by
  choose x hbase hsmooth heq using fun i => implicit_branch G t₀ (x₀ i) (hs i) (hz i) (hinv i)
  have hcont (i : ι) : Tendsto (x i) (𝓝 t₀) (𝓝 (x₀ i)) := by
    rw [← hbase i]
    exact (hsmooth i).continuousAt
  have hInjective : ∀ᶠ t in 𝓝 t₀, Function.Injective (fun i => x i t) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    · have hne : (x₀ i, x₀ j) ∈ (Set.diagonal V)ᶜ :=
        fun he => hij (hinit he)
      filter_upwards [(hcont i).prodMk_nhds (hcont j)
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with t ht
      exact fun eq => False.elim (ht eq)
  have hAway : ∀ᶠ t in 𝓝 t₀, ∀ i j, x i t ≠ a t j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hn : (x₀ i, a t₀ j) ∈ (Set.diagonal V)ᶜ := haway i j
    exact (hcont i).prodMk_nhds (hsite j).tendsto
      (isClosed_diagonal.isOpen_compl.mem_nhds hn)
  refine ⟨x, fun i => ⟨hbase i, hsmooth i⟩, ?_⟩
  exact hInjective.and (hAway.and (eventually_all.mpr heq))

end OMA.MaxwellProbeImplicit

/-! Rigidity of the perturbed strength equations with one normalization.
The strength vector includes the probe weights in units of their common scale. -/
namespace OMA.MaxwellProbeRigidity
open Filter OMA.MaxwellProbeRank
open scoped Topology

theorem eventually_rigid {V E J P : Type*} [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : J → V →L[ℝ] E) (q : V) (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (normCoord : (V × (J → ℝ)) →L[ℝ] ℝ)
    (hnorm : normCoord (q, (fun _ : J => (1 : ℝ))) = 1)
    {l : Filter P} (M : P → (V × (J → ℝ)) →L[ℝ] (J → E))
    (hM : Tendsto M l (𝓝 (probeMap L q)))
    (hzero : ∀ᶠ p in l, M p (q, (fun _ : J => (1 : ℝ))) = 0) :
    ∀ᶠ p in l, ∀ z, M p z = 0 ↔ ∃ t : ℝ, z = t • (q, (fun _ : J => (1 : ℝ))) := by
  let s := (q, (fun _ : J => (1 : ℝ)))
  have hs : normCoord s = 1 := hnorm
  have hslice (x : normCoord.ker) (t : ℝ) (he : normCoord.ker.subtypeL x = t • s) : t = 0 := by
    have h := congrArg normCoord he
    have hx : normCoord (x : V × (J → ℝ)) = 0 := x.property
    change normCoord (x : V × (J → ℝ)) = normCoord (t • s) at h
    rw [hx, map_smul, hs, smul_eq_mul, mul_one] at h
    exact h.symm
  have hi := eventually_injective_probeSlice L q hne hrank normCoord.ker.subtypeL
    Subtype.val_injective hslice hM
  filter_upwards [hi, hzero] with p hp hz
  intro z
  constructor
  · intro h
    let y : normCoord.ker := ⟨z - normCoord z • s, by
      change normCoord (z - normCoord z • s) = 0
      rw [map_sub, map_smul, hs, smul_eq_mul, mul_one, sub_self]⟩
    have hy : (M p).comp normCoord.ker.subtypeL y = (M p).comp normCoord.ker.subtypeL 0 := by
      change M p (z - normCoord z • s) = M p 0
      change M p s = 0 at hz
      rw [map_sub, map_smul, hz, smul_zero, h, map_zero, sub_zero]
    have he := congrArg (fun u : normCoord.ker => (u : V × (J → ℝ))) (hp hy)
    exact ⟨normCoord z, sub_eq_zero.mp he⟩
  · rintro ⟨t, rfl⟩
    rw [map_smul, hz, smul_zero]

/-- Eliminating the diagonal force with the measured equilibrium equation
leaves only differences of probe-strength multipliers. -/
theorem eliminate_self {J E : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : J) (C : J → E) (w : J → ℝ) (f g : E) (h : f + ∑ k, C k = 0) :
    g + ∑ k, w k • C k = g - w j • f + ∑ k, (w k - w j) • C k := by
  have hf : ∑ k, C k = -f := by rw [← add_right_inj f]; simpa [add_comm] using h
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hf, smul_neg]
  abel

/-- Off-diagonal entries alone measure the error in one force row. -/
theorem row_error {J E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (j : J) (C : J → E) (w : J → ℝ)
    (W : ℝ) (hw : ∀ i, ‖w i‖ ≤ W) :
    ‖∑ k, (w k - w j) • C k‖ ≤ (2 * W) * ∑ k ∈ Finset.univ.erase j, ‖C k‖ := by
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset J))
    (fun k => (w k - w j) • C k) (Finset.mem_univ j)
  simp only [sub_self, zero_smul, add_zero] at he
  rw [← he, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith [norm_sub_le (w k) (w j), hw k, hw j]

/-- The gap on the normalization slice supplies a finite perturbation
certificate and also controls the distance from an approximate null vector. -/
theorem residual_gap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A R : X →L[ℝ] Y)
    (coord : X →L[ℝ] ℝ) (s : X) (hn : coord s = 1) (hr : R s = 0)
    (σ ε : ℝ) (hgap : ∀ y, coord y = 0 → σ * ‖y‖ ≤ ‖A y‖)
    (herr : ‖A - R‖ ≤ ε) (z : X) :
    (σ - ε) * ‖z - coord z • s‖ ≤ ‖R z‖ := by
  let y := z - coord z • s
  have hy : coord y = 0 := by simp [y, hn]
  have hRy : R y = R z := by simp [y, hr]
  have he := (A - R).le_opNorm y
  have hε := mul_le_mul_of_nonneg_right herr (norm_nonneg y)
  have htriangle : ‖A y‖ ≤ ‖(A - R) y‖ + ‖R y‖ := by
    simpa using norm_add_le (A y - R y) (R y)
  change (σ - ε) * ‖y‖ ≤ ‖R z‖
  rw [← hRy, sub_mul]
  linarith [hgap y hy]

/-- Uniform off-diagonal interaction sums bound the operator-norm change of
the physical force map, after using the actual balance at each anchor. -/
theorem interaction_bound {J V E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : J → V →L[ℝ] E) (q : V) (C : J → J → E)
    (R : (V × (J → ℝ)) →L[ℝ] (J → E))
    (hR : ∀ z j, R z j = L j z.1 + ∑ k, z.2 k • C j k)
    (hzero : ∀ j, L j q + ∑ k, C j k = 0)
    (ε : ℝ) (hε : 0 ≤ ε) (hs : ∀ j, ∑ k ∈ Finset.univ.erase j, ‖C j k‖ ≤ ε) :
    ‖probeMap L q - R‖ ≤ 2 * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change ‖probeMap L q z j - R z j‖ ≤ _
  rw [probeMap_apply, hR, eliminate_self j (C j) z.2 (L j q) (L j z.1) (hzero j),
    sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  calc
    _ ≤ (2 * ‖z‖) * ∑ k ∈ Finset.univ.erase j, ‖C j k‖ :=
      row_error j (C j) z.2 ‖z‖ fun i => (norm_le_pi_norm z.2 i).trans (norm_snd_le z)
    _ ≤ (2 * ‖z‖) * ε := mul_le_mul_of_nonneg_left (hs j) (by positivity)
    _ = _ := by ring

/-- A one-dimensional nullspace yields a positive quantitative gap on
every normalized complementary slice, including when the slice is trivial. -/
theorem slice_gap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (coord : X →L[ℝ] ℝ) (s : X) (hn : coord s = 1)
    (hk : ∀ x, A x = 0 → ∃ t : ℝ, x = t • s) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ y, coord y = 0 → σ * ‖y‖ ≤ ‖A y‖ := by
  let B := A.comp coord.ker.subtypeL
  have hi : Function.Injective B := by
    intro u v huv
    let x := u - v
    have hx : A (x : X) = 0 := by
      change B (u - v) = 0
      rw [map_sub, huv, sub_self]
    obtain ⟨t, ht⟩ := hk _ hx
    have hcoord : coord (x : X) = 0 := x.property
    rw [ht, map_smul, hn, smul_eq_mul, mul_one] at hcoord
    apply sub_eq_zero.mp
    apply Subtype.ext
    change (x : X) = (0 : X)
    simpa only [hcoord, zero_smul] using ht
  obtain ⟨K, hK, hb⟩ := B.toLinearMap.injective_iff_antilipschitz.mp hi
  have hp : 0 < (K : ℝ) := hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hp, ?_⟩
  intro y hy
  let x : coord.ker := ⟨y, hy⟩
  have hx := ZeroHomClass.bound_of_antilipschitz B hb x
  change ‖y‖ ≤ (K : ℝ) * ‖A y‖ at hx
  rwa [inv_mul_le_iff₀ hp]

/-- All exact planted arrays with sufficiently weak off-diagonal forces
inherit the measured strength line. The threshold only depends on the old
measurements, the original strengths, and the normalization. -/
theorem rigid_of_small_interactions {J V E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : J → V →L[ℝ] E) (q : V) (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (coord : (V × (J → ℝ)) →L[ℝ] ℝ)
    (hn : coord (q, (fun _ : J => (1 : ℝ))) = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ (C : J → J → E) (R : (V × (J → ℝ)) →L[ℝ] (J → E)),
      (∀ z j, R z j = L j z.1 + ∑ k, z.2 k • C j k) →
      (∀ j, L j q + ∑ k, C j k = 0) →
      (∀ j, ∑ k ∈ Finset.univ.erase j, ‖C j k‖ ≤ η) →
      ∀ z, R z = 0 ↔ ∃ t : ℝ, z = t • (q, (fun _ : J => (1 : ℝ))) := by
  let s := (q, (fun _ : J => (1 : ℝ)))
  obtain ⟨σ, hσ, hgap⟩ := slice_gap (probeMap L q) coord s hn
    (fun x => (probeMap_zero_iff L q hne hrank x).mp)
  refine ⟨σ / 4, by positivity, ?_⟩
  intro C R hR hz hs z
  have hr : R s = 0 := by
    funext j
    simpa [s, hR] using hz j
  have he := interaction_bound L q C R hR hz (σ / 4) (by positivity) hs
  constructor
  · intro h
    have hg := residual_gap (probeMap L q) R coord s hn hr σ _ hgap he z
    rw [h, norm_zero] at hg
    have hdist : ‖z - coord z • s‖ ≤ 0 := by
      by_contra! hp
      exact (not_lt_of_ge hg) (mul_pos (by linarith) hp)
    exact ⟨coord z, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _)))⟩
  · rintro ⟨t, rfl⟩
    change R (t • s) = 0
    rw [map_smul, hr, smul_zero]

/-- Moving weak poles have vanishing off-diagonal row sums. Anchors can
be arbitrarily placed, provided they are distinct at the limiting parameter. -/
theorem weak_interactions {J E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : J → E) (hb : Function.Injective b)
    (c : ℝ → J → E) (hc : ∀ k, Tendsto (fun δ => c δ k) (𝓝 0) (𝓝 (b k)))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ j, ∑ k ∈ Finset.univ.erase j,
      ‖δ ^ 2 • ((‖b j - c δ k‖ ^ 3)⁻¹ • (b j - c δ k))‖ ≤ η := by
  apply eventually_all.mpr
  intro j
  have hj (k : J) (hk : k ∈ Finset.univ.erase j) :
      Tendsto (fun δ : ℝ => ‖δ ^ 2 • ((‖b j - c δ k‖ ^ 3)⁻¹ • (b j - c δ k))‖)
        (𝓝 0) (𝓝 0) := by
    have hdiff := (tendsto_const_nhds (x := b j)).sub (hc k)
    have hne : b j - b k ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hb h).symm)
    have hK := ((hdiff.norm.pow 3).inv₀ (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne))).smul hdiff
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using ((hid.pow 2).smul hK).norm
  have ht : Tendsto (fun δ : ℝ => ∑ k ∈ Finset.univ.erase j,
      ‖δ ^ 2 • ((‖b j - c δ k‖ ^ 3)⁻¹ • (b j - c δ k))‖) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ.erase j) hj
  exact (ht.eventually_lt_const hη).mono fun _ h => h.le

/-- Exact anchor force measurements of physical weak probes determine all
strength multipliers up to common scale for every sufficiently small positive
parameter. The old field evaluations are represented by the linear maps L. -/
theorem planted_strengths {J V E : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : J → V →L[ℝ] E) (q : V) (hne : ∀ j, L j q ≠ 0)
    (hrank : ∀ v : V, (∀ j, ∃ t : ℝ, L j v = t • L j q) → ∃ t : ℝ, v = t • q)
    (coord : (V × (J → ℝ)) →L[ℝ] ℝ) (hn : coord (q, (fun _ : J => (1 : ℝ))) = 1)
    (b : J → E) (hb : Function.Injective b) (c : ℝ → J → E)
    (hc : ∀ k, Tendsto (fun δ => c δ k) (𝓝 0) (𝓝 (b k))) :
    let C := fun (δ : ℝ) j k => δ ^ 2 • ((‖b j - c δ k‖ ^ 3)⁻¹ • (b j - c δ k))
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, L j q + ∑ k, C δ j k = 0) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (z : V × (J → ℝ)),
      (∀ j, L j z.1 + ∑ k, z.2 k • C δ j k = 0) ↔
        ∃ t : ℝ, z = t • (q, (fun _ : J => (1 : ℝ))) := by
  intro C hz
  obtain ⟨η, hη, hcert⟩ := rigid_of_small_interactions L q hne hrank coord hn
  have hs := (weak_interactions b hb c hc η hη).filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [hs, hz] with δ hδ hzero
  let R : (V × (J → ℝ)) →L[ℝ] (J → E) := ContinuousLinearMap.pi fun j =>
    (L j).comp (ContinuousLinearMap.fst ℝ V (J → ℝ)) +
    ∑ k : J, ((ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.snd ℝ V (J → ℝ))).smulRight (C δ j k)
  have hR (z : V × (J → ℝ)) (j : J) : R z j = L j z.1 + ∑ k, z.2 k • C δ j k := by
    simp [R]
  intro z
  rw [← hcert (C δ) R hR hzero hδ z]
  exact ⟨fun h => funext fun j => (hR z j).trans (h j), fun h j =>
    (hR z j).symm.trans (congrFun h j)⟩

end OMA.MaxwellProbeRigidity

/-! Distinctness and pole avoidance for simultaneous moving probe sites. -/
namespace OMA.MaxwellProbeSites
open Filter
open scoped Topology

theorem distinct_probes {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin n → E) (b : Fin m → E) (v : ℝ → Fin m → E)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ j i, b j ≠ a i)
    (hc : ∀ j, ContinuousAt (fun δ => v δ j) 0) (hv : ∀ j, v 0 j ≠ 0) :
    let sites := fun δ : ℝ => Fin.addCases a (fun j => b j + δ • v δ j)
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Function.Injective (sites δ) ∧ ∀ j k, b j ≠ sites δ k := by
  intro sites
  have ht (k : Fin (n + m)) : ContinuousAt (fun δ => sites δ k) 0 := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [sites] using (continuousAt_const : ContinuousAt (fun _ : ℝ => a i) 0)
    · simp only [sites, Fin.addCases_right]
      fun_prop (disch := exact hc j)
  have hi : Function.Injective (sites 0) := by
    intro k l h
    revert h
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun t => ?_) (fun u => ?_) l
    · simp [sites, ha.eq_iff]
    · simp [sites, Ne.symm (hab u i)]
    · simp [sites, hab j t]
    · simp [sites, hb.eq_iff]
  have hi' : ∀ᶠ δ in 𝓝 (0 : ℝ), Function.Injective (sites δ) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ _ => h)
    · have hd : (sites 0 i, sites 0 j) ∈ (Set.diagonal E)ᶜ := hi.ne h
      filter_upwards [(ht i).tendsto.prodMk_nhds (ht j).tendsto
        (isClosed_diagonal.isOpen_compl.mem_nhds hd)] with δ hneq
      exact fun eq => False.elim (hneq eq)
  refine (hi'.filter_mono nhdsWithin_le_nhds).and ?_
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  refine Fin.addCases (fun i => ?_) (fun l => ?_) k
  · exact Eventually.of_forall fun δ => by simpa [sites] using hab j i
  · by_cases hj : j = l
    · subst l
      have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
      filter_upwards [hpos, ((hc j).eventually_ne (hv j)).filter_mono nhdsWithin_le_nhds]
        with δ hδ hne
      simpa [sites] using smul_ne_zero hδ.ne' hne
    · have hne : sites 0 (Fin.natAdd n l) ≠ b j := by simpa [sites] using hb.ne (Ne.symm hj)
      exact (((ht _).eventually_ne hne).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm

end OMA.MaxwellProbeSites

/-! Conversion from normalized probe multipliers to physical strengths. -/
namespace OMA.MaxwellProbeWeights
open OMA.MaxwellWeakProbe.Aux

/-- One old site's nonzero strength supplies a normalization for the rank
criterion, even when no probe is needed. -/
noncomputable def normalize {n m : ℕ} (q : Fin n → ℝ) (i : Fin n) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
  (q i)⁻¹ • ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)))

theorem normalize_apply {n m : ℕ} (q : Fin n → ℝ) (i : Fin n) (hi : q i ≠ 0) :
    normalize (m := m) q i (q, fun _ => 1) = 1 := by
  change (q i)⁻¹ * q i = 1
  exact inv_mul_cancel₀ hi

/-- Force evaluation at one physical anchor is linear in the old strengths. -/
noncomputable def measure {n : ℕ} (a : Fin n → E) (b : E) : (Fin n → ℝ) →L[ℝ] E :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (coulomb (b - a i))

@[simp] theorem measure_apply {n : ℕ} (a : Fin n → E) (b : E) (q : Fin n → ℝ) :
    measure a b q = ∑ i, q i • coulomb (b - a i) := by simp [measure]

/-- Testing the enlarged array with arbitrary physical strengths is equivalent
to testing old strengths and relative probe multipliers. The resulting strength
line has a representative with every new charge exactly one. -/
theorem normalize_physical_kernel {n m : ℕ} {J : Type*} (a : Fin n → E) (c : Fin m → E)
    (b : J → E) (q : Fin n → ℝ) (τ : ℝ) (hτ : τ ≠ 0)
    (hker : ∀ (z : (Fin n → ℝ) × (Fin m → ℝ)),
      (∀ j, measure a (b j) z.1 + ∑ k, z.2 k • (τ • coulomb (b j - c k)) = 0) ↔
        ∃ t : ℝ, z = t • (q, (fun _ : Fin m => (1 : ℝ)))) (u : Fin (n + m) → ℝ) :
    (∀ j, ∑ k, u k • coulomb (b j - Fin.addCases a c k) = 0) ↔
      ∃ s : ℝ, u = s • Fin.addCases (fun i => (q i) / τ) (fun _ => (1 : ℝ)) := by
  let z : (Fin n → ℝ) × (Fin m → ℝ) :=
    (fun i => u (Fin.castAdd m i), fun k => u (Fin.natAdd n k) / τ)
  have hsum (j : J) : (∑ k, u k • coulomb (b j - Fin.addCases a c k)) =
      measure a (b j) z.1 + ∑ k, z.2 k • (τ • coulomb (b j - c k)) := by
    rw [Fin.sum_univ_add, measure_apply]
    simp [z, smul_smul, hτ]
  constructor
  · intro hu
    obtain ⟨t, ht⟩ := (hker z).mp fun j => (hsum j).symm.trans (hu j)
    refine ⟨t * τ, funext fun k => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · have h := congrArg (fun w : (Fin n → ℝ) × (Fin m → ℝ) => w.1 i) ht
      simp only [Pi.smul_apply, Fin.addCases_left, smul_eq_mul]
      change u (Fin.castAdd m i) = t * q i at h
      rw [h]
      field_simp
    · have h := congrArg (fun w : (Fin n → ℝ) × (Fin m → ℝ) => w.2 j) ht
      change u (Fin.natAdd n j) / τ = t * 1 at h
      simpa using (div_eq_iff hτ).mp h
  · rintro ⟨s, hs⟩
    have hz : z = (s / τ) • (q, (fun _ : Fin m => (1 : ℝ))) := by
      apply Prod.ext <;> funext k <;> (simp [z, hs]; try ring)
    have hz' := (hker z).mpr ⟨s / τ, hz⟩
    exact fun j => (hsum j).trans (hz' j)

end OMA.MaxwellProbeWeights

/-! Simultaneous local planting of fixed anchor equilibria by weak charges. -/

namespace OMA.MaxwellPlantProbes
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellWeakProbe OMA.MaxwellProbeImplicit Filter
open scoped Topology BigOperators

noncomputable def equations {m : ℕ} (b f : Fin m → E)
    (z : ℝ × (Fin m → E)) (j : Fin m) : E :=
  coulomb (z.2 j) - f j - (z.1^2) • ∑ i ∈ Finset.univ.erase j,
    coulomb (b j - b i - z.1 • z.2 i)

lemma undo_ne_zero {w : E} (hw : w ≠ 0) : undo w ≠ 0 := by
  intro h
  have he := coulomb_undo w
  apply hw
  simpa [h, coulomb] using he.symm

/-- The kernel derivative at a nonzero argument is a continuous linear equivalence. -/
noncomputable def kernelEquiv (v : E) (hv : v ≠ 0) : E ≃L[ℝ] E := by
  let L := fderiv ℝ coulomb v
  let M := fderiv ℝ undo (coulomb v)
  have hl : Function.LeftInverse M L := by
    intro x
    have h := congrArg (fun T : E →L[ℝ] E => T x) (kernel_derivative_left_inverse hv)
    simpa [L, M] using h
  have hr : Function.RightInverse M L := by
    intro x
    have h := congrArg (fun T : E →L[ℝ] E => T x) (kernel_derivative_right_inverse hv)
    simpa [L, M] using h
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hl.injective) (LinearMap.range_eq_top.mpr hr.surjective)

/-- The concrete, jointly regularized force equations admit simultaneous C¹
branches of displacements at every finite set of distinct anchors carrying
nonzero background force. -/
theorem plant_regularized {m : ℕ} (b f : Fin m → E)
    (hb : Function.Injective b) (hf : ∀ j, f j ≠ 0) :
    ∃ v : ℝ → (Fin m → E), (∀ j, v 0 j = undo (f j)) ∧
      ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), (∀ j, equations b f (δ, v δ) j = 0) ∧
        (fderiv ℝ (fun w => equations b f (δ, w)) (v δ)).IsInvertible := by
  classical
  let v0 : Fin m → E := fun j => undo (f j)
  have hv0 (j : Fin m) : v0 j ≠ 0 := undo_ne_zero (hf j)
  let G := equations b f
  have hs : ContDiffAt ℝ 1 G (0, v0) := by
    apply contDiffAt_pi.mpr
    intro j
    unfold G equations
    have hv : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) => z.2 j) (0, v0) := by fun_prop
    have hc : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) => coulomb (z.2 j)) (0, v0) := by
      simpa only [Function.comp_def] using (coulomb_smooth (hv0 j)).comp (0, v0) hv
    have hsum : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) =>
        ∑ i ∈ Finset.univ.erase j, coulomb (b j - b i - z.1 • z.2 i)) (0,v0) := by
      apply ContDiffAt.sum
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hn : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hb h.symm))
      have hi' : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) => b j - b i - z.1 • z.2 i) (0,v0) := by fun_prop
      have hc' : ContDiffAt ℝ 1 coulomb ((fun z : ℝ × (Fin m → E) => b j - b i - z.1 • z.2 i) (0,v0)) := by
        simpa using (coulomb_smooth hn)
      simpa only [Function.comp_def] using hc'.comp (0,v0) hi'
    exact (hc.sub contDiffAt_const).sub ((by fun_prop : ContDiffAt ℝ 1 (fun z : ℝ × (Fin m → E) => z.1^2) (0,v0)).smul hsum)
  have hz (j : Fin m) : G (0, v0) j = 0 := by
    simp [G, equations, v0, coulomb_undo]
  let A : Fin m → E ≃L[ℝ] E := fun j => kernelEquiv (v0 j) (hv0 j)
  have hblocks (j : Fin m) : HasFDerivAt (fun w => G (0, w) j)
      ((A j : E →L[ℝ] E).comp (ContinuousLinearMap.proj j)) v0 := by
    have hh := (((coulomb_smooth (hv0 j)).differentiableAt one_ne_zero).hasFDerivAt.comp v0
      (ContinuousLinearMap.proj j : (Fin m → E) →L[ℝ] E).hasFDerivAt).sub_const (f j)
    simpa [G, equations, A, kernelEquiv, ContinuousLinearEquiv.coe_ofBijective] using hh
  obtain ⟨v, hv, hcont, heq⟩ := simultaneous_probes G 0 v0 A hs hz hblocks
  exact ⟨v, fun j => congrFun hv j, hcont, heq⟩

/-- The force at each anchor after adding all probes of strength δ². -/
noncomputable def physicalForce {m : ℕ} (b f : Fin m → E)
    (δ : ℝ) (v : Fin m → E) (j : Fin m) : E :=
  f j + ∑ i, (δ^2) • coulomb (b j - (b i + δ • v i))

lemma coulomb_neg (x : E) : coulomb (-x) = -coulomb x := by
  simp [coulomb]

/-- On positive δ the regularized equations are exactly the negative of
physical force, including the self probe. -/
theorem physical_eq_neg_equations {m : ℕ} (b f : Fin m → E)
    (δ : ℝ) (hδ : 0 < δ) (v : Fin m → E) (j : Fin m) :
    physicalForce b f δ v j = -equations b f (δ,v) j := by
  classical
  have hself : (δ^2) • coulomb (b j - (b j + δ • v j)) = -coulomb (v j) := by
    have hp := probe_force δ hδ (0 : E) (v j)
    simp only [zero_add, sub_zero] at hp
    have he : b j - (b j + δ • v j) = -(δ • v j) := by abel
    rw [he, coulomb_neg, smul_neg, hp]
  unfold physicalForce equations
  rw [← Finset.add_sum_erase Finset.univ (fun i => (δ^2) • coulomb (b j - (b i + δ • v i))) (Finset.mem_univ j)]
  rw [hself, ← Finset.smul_sum]
  have heq : (∑ i ∈ Finset.univ.erase j, coulomb (b j - (b i + δ • v i))) =
      ∑ i ∈ Finset.univ.erase j, coulomb (b j - b i - δ • v i) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    abel
  rw [heq]
  abel

/-- All fixed anchors have zero physical force for every sufficiently small
positive δ along the simultaneous branch. -/
theorem plant_physical {m : ℕ} (b f : Fin m → E)
    (hb : Function.Injective b) (hf : ∀ j, f j ≠ 0) :
    ∃ v : ℝ → (Fin m → E), (∀ j, v 0 j = undo (f j)) ∧
      ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → ∀ j, physicalForce b f δ (v δ) j = 0 := by
  obtain ⟨v,hv,hcont,heq⟩ := plant_regularized b f hb hf
  refine ⟨v,hv,hcont,?_⟩
  filter_upwards [heq] with δ hδ hp j
  rw [physical_eq_neg_equations b f δ hp]
  simp [hδ.1 j]

end OMA.MaxwellPlantProbes

/-! The probe's own derivative dominates at an exact anchor. -/

namespace OMA.MaxwellProbeMorse

open OMA.MaxwellWeakProbe.Aux OMA.MaxwellWeakProbe Filter Set
open scoped Topology BigOperators

private theorem invertible_of_injective (A : E →L[ℝ] E) (hA : Function.Injective A) :
    A.IsInvertible := by
  have hs := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hA
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hA)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

/-- The scaled derivative of a single moving probe plus a bounded limiting
background derivative converges to the derivative of the Coulomb kernel. -/
theorem scaled_probe_with_background (b : E) (v : ℝ → E) (G : ℝ → E → E)
    (hv : v 0 ≠ 0) (hc : ContinuousAt v 0)
    (hG : ∀ᶠ δ in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (G δ) b)
    (A : E →L[ℝ] E)
    (hA : Tendsto (fun δ => fderiv ℝ (G δ) b) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    let F := fun δ x => δ ^ 2 • coulomb (x - (b + δ • v δ)) + G δ x
    Tendsto (fun δ => δ • fderiv ℝ (F δ) b) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ coulomb (-v 0))) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (fderiv ℝ (F δ) b).IsInvertible := by
  let l := 𝓝[>] (0 : ℝ)
  let F := fun δ x => δ ^ 2 • coulomb (x - (b + δ • v δ)) + G δ x
  have hvnear : ∀ᶠ δ in l, v δ ≠ 0 :=
    hc.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
      (isOpen_compl_singleton.mem_nhds hv)
  have hpos : ∀ᶠ δ in l, 0 < δ := self_mem_nhdsWithin
  have hvneg : Tendsto (fun δ => -v δ) l (𝓝 (-v 0)) :=
    hc.neg.tendsto.mono_left nhdsWithin_le_nhds
  have hDK : Tendsto (fun δ => fderiv ℝ coulomb (-v δ)) l
      (𝓝 (fderiv ℝ coulomb (-v 0))) :=
    ((coulomb_smooth (neg_ne_zero.mpr hv)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.tendsto.comp hvneg
  have hδ : Tendsto (fun δ : ℝ => δ) l (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun δ => δ • fderiv ℝ (F δ) b) l
      (𝓝 (fderiv ℝ coulomb (-v 0))) := by
    have ht : Tendsto (fun δ => fderiv ℝ coulomb (-v δ) +
        δ • fderiv ℝ (G δ) b) l (𝓝 (fderiv ℝ coulomb (-v 0) + (0 : ℝ) • A)) :=
      hDK.add (hδ.smul hA)
    rw [show (0 : ℝ) • A = 0 from zero_smul ℝ A, add_zero] at ht
    apply ht.congr'
    filter_upwards [hvnear, hpos, hG] with δ hvδ hδ₀ hg
    let c := b + δ • v δ
    have hcoord : c + δ • (-v δ) = b := by simp [c, smul_neg]
    have hprobe := probe_derivative δ hδ₀ c (-v δ) (neg_ne_zero.mpr hvδ)
    rw [hcoord] at hprobe
    have hdif : DifferentiableAt ℝ (fun x : E => δ ^ 2 • coulomb (x-c)) b := by
      have haway : b - c ≠ 0 := by
        dsimp [c]
        rw [show b - (b + δ • v δ) = -(δ • v δ) by abel]
        exact neg_ne_zero.mpr (smul_ne_zero hδ₀.ne' hvδ)
      exact (((coulomb_smooth haway).differentiableAt one_ne_zero).comp b
        ((differentiableAt_id (𝕜 := ℝ)).sub_const c)).const_smul (δ ^ 2)
    change _ = δ • fderiv ℝ (fun x : E => δ ^ 2 • coulomb (x-c) + G δ x) b
    rw [fderiv_fun_add hdif hg, hprobe, smul_add, smul_smul,
      mul_inv_cancel₀ hδ₀.ne', one_smul]
  have hi : Function.Injective (fderiv ℝ coulomb (-v 0)) := by
    intro x y h
    have h' := congrArg (fun w => fderiv ℝ undo (coulomb (-v 0)) w) h
    change ((fderiv ℝ undo (coulomb (-v 0))).comp (fderiv ℝ coulomb (-v 0))) x =
      ((fderiv ℝ undo (coulomb (-v 0))).comp (fderiv ℝ coulomb (-v 0))) y at h'
    rw [kernel_derivative_left_inverse (neg_ne_zero.mpr hv)] at h'
    exact h'
  refine ⟨hlim, ?_⟩
  filter_upwards [hlim (ContinuousLinearMap.isOpen_injective.mem_nhds hi)] with δ hδ₀
  exact invertible_of_injective _ (fun x y h => hδ₀ (congrArg (fun z : E => δ • z) h))


private theorem charge_hasFDerivAt (q : ℝ) (a b : E) (h : b ≠ a) :
    HasFDerivAt (fun x : E => q • coulomb (x - a))
      (q • fderiv ℝ coulomb (b - a)) b := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) b).sub_const a
  have hd := ((coulomb_smooth (sub_ne_zero.mpr h)).differentiableAt one_ne_zero).hasFDerivAt
  have hh := (hd.comp b hsub).const_smul q
  change HasFDerivAt (fun x : E => q • coulomb (x-a)) _ b at hh
  simpa only [ContinuousLinearMap.comp_id] using hh

/-- Simultaneous weak probes have the same single-probe limit at every
distinct anchor. The hypotheses concern the sites and the displacement
branch; the derivative statement does not require the force equations. -/
theorem weak_probe_derivative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (a : ι → E) (b : κ → E) (v : ℝ → κ → E)
    (hb : Function.Injective b) (ha : ∀ j i, b j ≠ a i)
    (hv : ∀ j, v 0 j ≠ 0) (hc : ∀ j, ContinuousAt (fun δ => v δ j) 0) :
    let F := fun (δ : ℝ) (x : E) => (∑ i, q i • coulomb (x - a i)) +
      ∑ k, δ ^ 2 • coulomb (x - (b k + δ • v δ k))
    ∀ j,
      Tendsto (fun δ => δ • fderiv ℝ (F δ) (b j)) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ coulomb (-v 0 j))) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), (fderiv ℝ (F δ) (b j)).IsInvertible := by
  classical
  intro F j
  let l := 𝓝[>] (0 : ℝ)
  let c := fun (δ : ℝ) k => b k + δ • v δ k
  let G := fun δ (x : E) => (∑ i, q i • coulomb (x - a i)) +
    ∑ k ∈ Finset.univ.erase j, δ ^ 2 • coulomb (x - c δ k)
  let A := ∑ i, q i • fderiv ℝ coulomb (b j - a i)
  have hm (k : κ) : Tendsto (fun δ => b j - c δ k) l (𝓝 (b j - b k)) := by
    have hδ : Tendsto (fun δ : ℝ => δ) l (𝓝 0) := nhdsWithin_le_nhds
    have hcv := (hc k).tendsto.mono_left (show l ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    simpa only [c, zero_smul, add_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.add (hδ.smul hcv)))
  have hsite : ∀ᶠ δ in l, ∀ k ∈ Finset.univ.erase j, b j ≠ c δ k := by
    apply eventually_all.mpr
    intro k
    by_cases hk : k ∈ Finset.univ.erase j
    · have hb' : b j - b k ≠ 0 :=
        sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hb he).symm)
      filter_upwards [hm k (isOpen_compl_singleton.mem_nhds hb')] with δ hδ _
      exact sub_ne_zero.mp hδ
    · exact Eventually.of_forall fun _ h => (hk h).elim
  have hG : ∀ᶠ δ in l, HasFDerivAt (G δ)
      (A + ∑ k ∈ Finset.univ.erase j, δ ^ 2 • fderiv ℝ coulomb (b j - c δ k)) (b j) := by
    filter_upwards [hsite] with δ hδ
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      charge_hasFDerivAt (q i) (a i) (b j) (ha j i)).fun_add
      (HasFDerivAt.fun_sum fun k hk => charge_hasFDerivAt (δ ^ 2) (c δ k) (b j) (hδ k hk))
  have hD : Tendsto (fun δ => fderiv ℝ (G δ) (b j)) l (𝓝 A) := by
    have ht (k : κ) (hk : k ∈ Finset.univ.erase j) :
        Tendsto (fun δ => δ ^ 2 • fderiv ℝ coulomb (b j - c δ k)) l (𝓝 (0 : E →L[ℝ] E)) := by
      have hne : b j - b k ≠ 0 :=
        sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hb he).symm)
      have hK := ((coulomb_smooth hne).fderiv_right (m := 0)
        (by norm_num)).continuousAt.tendsto.comp (hm k)
      have hδ : Tendsto (fun δ : ℝ => δ) l (𝓝 0) := nhdsWithin_le_nhds
      simpa only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul] using (hδ.pow 2).smul hK
    have hsum := tendsto_finsetSum (Finset.univ.erase j) ht
    have hlim := (tendsto_const_nhds (x := A)).add hsum
    simp only [Finset.sum_const_zero, add_zero] at hlim
    apply hlim.congr'
    filter_upwards [hG] with δ hδ
    exact hδ.fderiv.symm
  have hmain := scaled_probe_with_background (b j) (fun δ => v δ j) G
    (hv j) (hc j) (hG.mono fun _ h => h.differentiableAt) A hD
  have he : (fun δ x => δ ^ 2 • coulomb (x - (b j + δ • v δ j)) + G δ x) = F := by
    funext δ x
    have hadd := Finset.sum_erase_add
      (s := (Finset.univ : Finset κ)) (f := fun k => δ ^ 2 • coulomb (x - c δ k))
      (Finset.mem_univ j)
    change δ ^ 2 • coulomb (x - c δ j) + _ = (∑ i, q i • coulomb (x - a i)) +
      ∑ k, δ ^ 2 • coulomb (x - c δ k)
    rw [← hadd]
    dsimp only [G]
    abel
  rw [← he]
  exact hmain

end OMA.MaxwellProbeMorse

/-! Persistence of an original Morse sample after adding weak moving probes. -/

namespace OMA.MaxwellPlantSample

open OMA.MaxwellWeakProbe.Aux OMA.MaxwellProbeImplicit
open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology BigOperators Gradient RealInnerProductSpace

private abbrev Dual := E →L[ℝ] ℝ

private lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

private lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w
private lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

private noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

private lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
private lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

private noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

private lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

private lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

private lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

private lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

/-- The catalog equilibrium equation is the pole-free outward force equation. -/
theorem mem_equilibria_iff_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ (∑ j, q j • coulomb (x - a j)) = 0 :=
  mem_eq q a x

private lemma force_scale {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => r * q j) a x = r • force q a x := by
  simp only [force, Finset.smul_sum, mul_smul]

private lemma equilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    equilibria (fun j => r * q j) a = equilibria q a := by
  ext x
  rw [mem_eq, mem_eq, force_scale]
  simp [hr]

private lemma hessian_scale_iff {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ)
    (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential (fun j => r * q j) a) x ↔
      HasNondegenerateHessianAt (potential q a) x := by
  rw [hessian_iff_inj _ _ hx, hessian_iff_inj _ _ hx]
  have hfun : force (fun j => r * q j) a = r • force q a :=
    funext (force_scale r q a)
  rw [hfun, (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

/-- Multiplying all charge strengths by the same nonzero scalar preserves
the catalog Morse equilibrium set. -/
theorem nondegenerate_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (q : Fin n → ℝ) (a : Fin n → E) :
    nondegenerateEquilibria (fun j => r * q j) a = nondegenerateEquilibria q a := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [equilibria_scale r hr]
  exact and_congr_right fun hx => hessian_scale_iff r hr q a ((mem_eq q a x).mp hx).1

/-- A zero of the outward Coulomb field with invertible derivative,
away from all charge sites, is a catalog Morse equilibrium. -/
theorem mem_nondegenerate_of_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (haway : ∀ j, x ≠ a j)
    (hz : (∑ j, q j • coulomb (x - a j)) = 0)
    (hinv : (fderiv ℝ (fun y => ∑ j, q j • coulomb (y - a j)) x).IsInvertible) :
    x ∈ nondegenerateEquilibria q a := by
  refine ⟨(mem_eq q a x).mpr ⟨haway, hz⟩, (hessian_iff_inj q a haway).mpr ?_⟩
  obtain ⟨L, hL⟩ := hinv
  change Function.Injective (fderiv ℝ (fun y => ∑ j, q j • coulomb (y - a j)) x)
  rw [← hL]
  exact L.injective

/-- A finite sample avoiding the original sites and fixed probe anchors
continues to distinct physical Morse equilibria under weak probes. -/
theorem persistent_physical_sample {ι : Type*} [Fintype ι] {n m : ℕ}
    (q : Fin n → ℝ) (a : Fin n → E) (b : Fin m → E) (v : ℝ → Fin m → E)
    (hv : ContDiffAt ℝ 1 v 0) (x₀ : ι → E) (hi : Function.Injective x₀)
    (hx : ∀ i, x₀ i ∈ nondegenerateEquilibria q a)
    (hb : ∀ i j, x₀ i ≠ b j) :
    let Q := fun δ : ℝ => Fin.addCases q (fun _ : Fin m => δ ^ 2)
    let A := fun δ : ℝ => Fin.addCases a (fun j : Fin m => b j + δ • v δ j)
    ∃ x : ι → ℝ → E, (∀ i, x i 0 = x₀ i ∧ ContDiffAt ℝ 1 (x i) 0) ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), Function.Injective (fun i => x i δ) ∧
        (∀ i j, x i δ ≠ b j) ∧
        ∀ i, x i δ ∈ nondegenerateEquilibria (Q δ) (A δ) := by
  classical
  intro Q A
  let G : ℝ × E → E := fun z => ∑ j, Q z.1 j • coulomb (z.2 - A z.1 j)
  have hQ (j : Fin (n + m)) : ContDiffAt ℝ 1 (fun δ => Q δ j) 0 := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [Q] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => q i) 0)
    · intro i
      simpa [Q] using (contDiffAt_id.pow 2 :
        ContDiffAt ℝ 1 (fun δ : ℝ => δ ^ 2) 0)
  have hA (j : Fin (n + m)) : ContDiffAt ℝ 1 (fun δ => A δ j) 0 := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [A] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => a i) 0)
    · intro i
      have hvi : ContDiffAt ℝ 1 (fun δ => v δ i) 0 := (contDiffAt_pi.mp hv) i
      simpa [A] using (contDiffAt_const (c := b i)).add (contDiffAt_id.smul hvi)
  have hbase (i : ι) := (mem_eq q a (x₀ i)).mp (hx i).1
  have haway (i : ι) (j : Fin (n + m)) : x₀ i ≠ A 0 j := by
    refine Fin.addCases ?_ ?_ j
    · intro k
      simpa [A] using (hbase i).1 k
    · intro k
      simpa [A] using hb i k
  have hG (i : ι) : ContDiffAt ℝ 1 G (0, x₀ i) := by
    unfold G
    apply ContDiffAt.sum
    intro j _
    have haComp : ContDiffAt ℝ 1 (fun z : ℝ × E => A z.1 j) (0, x₀ i) :=
      ContDiffAt.comp (g := fun δ : ℝ => A δ j) (f := Prod.fst)
        (0, x₀ i) (hA j) contDiffAt_fst
    have hqComp : ContDiffAt ℝ 1 (fun z : ℝ × E => Q z.1 j) (0, x₀ i) :=
      ContDiffAt.comp (g := fun δ : ℝ => Q δ j) (f := Prod.fst)
        (0, x₀ i) (hQ j) contDiffAt_fst
    have hsub : ContDiffAt ℝ 1 (fun z : ℝ × E => z.2 - A z.1 j) (0, x₀ i) :=
      contDiffAt_snd.sub haComp
    have hk : ContDiffAt ℝ 1 (fun z : ℝ × E => coulomb (z.2 - A z.1 j)) (0, x₀ i) :=
      ContDiffAt.comp (g := coulomb) (f := fun z : ℝ × E => z.2 - A z.1 j)
        (0, x₀ i) (coulomb_smooth (sub_ne_zero.mpr (haway i j))) hsub
    exact hqComp.smul hk
  have hphysical (δ : ℝ) : (fun y => G (δ, y)) =
      force (Q δ) (A δ) := rfl
  have hzero : (fun y => G (0, y)) = force q a := by
    funext y
    change (∑ j, Q 0 j • coulomb (y - A 0 j)) = force q a y
    rw [Fin.sum_univ_add]
    simp [Q, A, force]
  have hinv (i : ι) : (fderiv ℝ (fun y => G (0, y)) (x₀ i)).IsInvertible := by
    rw [hzero]
    let L := fderiv ℝ (force q a) (x₀ i)
    have hj : Function.Injective L :=
      (hessian_iff_inj q a (hbase i).1).mp (hx i).2
    have hsurj := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hj
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hj)
      (LinearMap.range_eq_top.mpr hsurj), rfl⟩
  have hz (i : ι) : G (0, x₀ i) = 0 :=
    (congrFun hzero (x₀ i)).trans (hbase i).2
  obtain ⟨x, hinit, hnear⟩ := persistent_sample G 0 x₀ A hi
    (fun j => (hA j).continuousAt) haway hG hz hinv
  have hanchors : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j, x i δ ≠ b j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have ht : Tendsto (x i) (𝓝 (0 : ℝ)) (𝓝 (x₀ i)) := by
      rw [← (hinit i).1]
      exact (hinit i).2.continuousAt
    exact ht (isOpen_compl_singleton.mem_nhds (hb i j))
  refine ⟨x, hinit, (hnear.and hanchors).mono ?_⟩
  rintro δ ⟨⟨hinj, hsafe, hfield⟩, hfixed⟩
  refine ⟨hinj, hfixed, fun i => mem_nondegenerate_of_force (Q δ) (A δ) (x i δ)
    (hsafe i) ?_ ?_⟩
  · exact (congrFun (hphysical δ).symm (x i δ)).trans (hfield i).1
  · rw [← show (fun y => G (δ, y)) =
        (fun y => ∑ j, Q δ j • coulomb (y - A δ j)) from hphysical δ]
    exact (hfield i).2

/-- Distinct planted anchors add their full cardinality to a continued
finite sample that initially avoids them. -/
theorem persistent_sample_with_anchors {n m : ℕ}
    (q : Fin n → ℝ) (a : Fin n → E) (b : Fin m → E) (v : ℝ → Fin m → E)
    (hv : ContDiffAt ℝ 1 v 0) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a)
    (hbi : Function.Injective b) (hb : ∀ x ∈ T, ∀ j, x ≠ b j) :
    let Q := fun δ : ℝ => Fin.addCases q (fun _ : Fin m => δ ^ 2)
    let A := fun δ : ℝ => Fin.addCases a (fun j : Fin m => b j + δ • v δ j)
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, b j ∈ nondegenerateEquilibria (Q δ) (A δ)) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ S : Finset E, T.card + m = S.card ∧
      (∀ y ∈ S, y ∈ nondegenerateEquilibria (Q δ) (A δ)) ∧ ∀ j, b j ∈ S := by
  classical
  intro Q A hplanted
  obtain ⟨x, _, hnear⟩ := persistent_physical_sample q a b v hv
    (fun i : T => (i : E)) Subtype.val_injective
    (fun i => hT i i.property) (fun i => hb i i.property)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hplanted] with δ hx hp
  rcases hx with ⟨hi, hd, hm⟩
  let f : T ⊕ Fin m → E := Sum.elim (fun i => x i δ) b
  have hf : Function.Injective f := by
    rintro (i | j) (i' | j') hh
    · exact congrArg Sum.inl (hi hh)
    · exact (hd i j' hh).elim
    · exact (hd i' j hh.symm).elim
    · exact congrArg Sum.inr (hbi hh)
  let e : T ⊕ Fin m ↪ E := ⟨f, hf⟩
  refine ⟨Finset.univ.map e, ?_, ?_, ?_⟩
  · simp
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    rcases i with i | j
    · exact hm i
    · exact hp j
  · intro j
    exact Finset.mem_map.mpr ⟨Sum.inr j, Finset.mem_univ _, rfl⟩

end OMA.MaxwellPlantSample

/-! Simultaneous planted anchors are physical Morse zeros off all sites. -/

namespace OMA.MaxwellPlantedAnchors
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellPlantProbes Filter
open scoped Topology BigOperators

/-- Positive weak probes can be placed near any distinct regular anchor set
with nonzero background field. All anchors become nondegenerate zeros, and
the old and new sites remain distinct. -/
theorem planted_anchors {n m : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (b : Fin m → E)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ j i, b j ≠ a i)
    (hf : ∀ j, (∑ i, q i • coulomb (b j - a i)) ≠ 0) :
    ∃ v : ℝ → Fin m → E,
      (∀ j, v 0 j = undo (∑ i, q i • coulomb (b j - a i))) ∧
      ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        let sites := Fin.addCases a (fun j => b j + δ • v δ j)
        let F := fun x : E => (∑ i, q i • coulomb (x-a i)) +
          ∑ k, δ^2 • coulomb (x - (b k + δ • v δ k))
        Function.Injective sites ∧ (∀ j k, b j ≠ sites k) ∧
        ∀ j, F (b j) = 0 ∧ (fderiv ℝ F (b j)).IsInvertible := by
  let f (j : Fin m) := ∑ i, q i • coulomb (b j - a i)
  obtain ⟨v,hv,hcont,hforce⟩ := plant_physical b f hb hf
  have hc (j : Fin m) : ContinuousAt (fun δ => v δ j) 0 :=
    (continuous_apply j).continuousAt.comp hcont.continuousAt
  have hn (j : Fin m) : v 0 j ≠ 0 := by rw [hv j]; exact undo_ne_zero (hf j)
  have hsites := OMA.MaxwellProbeSites.distinct_probes a b v ha hb hab hc hn
  have hmorse : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j,
      (fderiv ℝ (fun x : E => (∑ i, q i • coulomb (x-a i)) +
        ∑ k, δ^2 • coulomb (x - (b k + δ • v δ k))) (b j)).IsInvertible := by
    apply Filter.eventually_all.mpr
    intro j
    exact (OMA.MaxwellProbeMorse.weak_probe_derivative q a b v hb hab hn hc j).2
  refine ⟨v,hv,hcont,?_⟩
  filter_upwards [hsites, hmorse, hforce.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with δ hs hm he hp
  refine ⟨hs.1, hs.2, ?_⟩
  intro j
  exact ⟨he hp j, hm j⟩

end OMA.MaxwellPlantedAnchors

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1_H2

open Arxiv.«2607.27197» Filter
open OMA.MaxwellWeakProbe.Aux OMA.MaxwellProbeWeights OMA.MaxwellPlantSample
open scoped Topology

theorem main : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.H2
  dsimp only
  intro n hn q a ha hq T hT hmeas
  let m := n / 2
  let b (j : Fin m) : E := EuclideanSpace.single 0 ((j.val : ℝ) + 1)
  have hb : Function.Injective b := by
    intro i j h
    have h0 := congrArg (fun x : E => x 0) h
    simp [b] at h0
    exact Fin.ext (by exact_mod_cast h0)
  obtain ⟨hab, hTb, hf, hdir⟩ := hmeas
  let L (j : Fin m) := measure a (b j)
  have hne (j : Fin m) : L j q ≠ 0 := by simpa only [L, b, m, measure_apply, coulomb] using hf j
  have hspan (w : Fin n → ℝ) (hw : ∀ j, ∃ t : ℝ, L j w = t • L j q) :
      ∃ t : ℝ, w = t • q := hdir w (by simpa only [L, b, m, measure_apply, coulomb] using hw)
  obtain ⟨v, _, hv, hp⟩ := OMA.MaxwellPlantedAnchors.planted_anchors q a b ha hb hab
    (fun j => by simpa only [L, measure_apply] using hne j)
  let c (δ : ℝ) (j : Fin m) := b j + δ • v δ j
  let A (δ : ℝ) (k : Fin (n+m)) : E := Fin.addCases a (c δ) k
  let Q (δ : ℝ) (k : Fin (n+m)) : ℝ := Fin.addCases q (fun _ : Fin m => δ ^ 2) k
  have hsum (δ : ℝ) (x : E) : (∑ k, Q δ k • coulomb (x - A δ k)) =
      (∑ i, q i • coulomb (x - a i)) + ∑ j, δ ^ 2 • coulomb (x - c δ j) := by
    rw [Fin.sum_univ_add]
    simp [A, Q]
  have hanch : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, b j ∈ nondegenerateEquilibria (Q δ) (A δ) := by
    filter_upwards [hp] with δ hx j
    apply mem_nondegenerate_of_force (Q δ) (A δ) (b j) (hx.2.1 j)
    · rw [hsum]; exact (hx.2.2 j).1
    · simp_rw [hsum]
      exact (hx.2.2 j).2
  have sample := persistent_sample_with_anchors q a b v hv T hT hb hTb hanch
  have hc (j : Fin m) : Tendsto (fun δ => c δ j) (𝓝 0) (𝓝 (b j)) := by
    have hcv := ((continuous_apply j).continuousAt.comp hv.continuousAt).tendsto
    have hi : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0) := tendsto_id
    simpa [c] using (tendsto_const_nhds (x := b j)).add (hi.smul hcv)
  let i : Fin n := ⟨0, hn⟩
  have rank := OMA.MaxwellProbeRigidity.planted_strengths L q hne hspan
    (normalize (m := m) q i) (normalize_apply q i (hq i)) b hb c hc
    (hp.mono fun δ hx j => by simpa only [L, measure_apply, coulomb, c] using (hx.2.2 j).1)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hx, hreg, hS, hker, hd⟩ := (hp.and (hanch.and (sample.and (rank.and hpos)))).exists
  obtain ⟨S, hcard, hsamp, _⟩ := hS
  let τ := δ ^ 2
  have ht : τ ≠ 0 := pow_ne_zero _ hd.ne'
  let p (k : Fin (n+m)) : ℝ := Fin.addCases (fun i => q i / τ) (fun _ : Fin m => (1 : ℝ)) k
  have hnrm : (fun k => τ⁻¹ * Q δ k) = p := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [p, Q, div_eq_inv_mul]
    · simp [p, Q, τ, hd.ne']
  have hscale : nondegenerateEquilibria p (A δ) = nondegenerateEquilibria (Q δ) (A δ) := by
    rw [← hnrm]
    exact nondegenerate_scale _ (inv_ne_zero ht) _ _
  refine ⟨p, A δ, S, hx.1, ?_, ?_, ?_, ?_, ?_, hcard.le⟩
  · intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · change p (Fin.castAdd m i) ≠ 0
      simpa only [p, Fin.addCases_left] using div_ne_zero (hq i) ht
    · simp [p]
  · intro j; simp [p]
  · intro j; rw [hscale]; exact hreg j
  · intro u
    have hh := normalize_physical_kernel a (c δ) b q τ ht hker u
    refine Iff.trans ?_ hh
    constructor
    · intro h j
      exact ((mem_equilibria_iff_force u (A δ) (b j)).mp (h j)).2
    · intro h j
      exact (mem_equilibria_iff_force u (A δ) (b j)).mpr ⟨hx.2.1 j, h j⟩
  · intro x h; rw [hscale]; exact hsamp x h

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1.H2 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1_H2.main
