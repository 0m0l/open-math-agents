import OMAStatements.S_mo_484057
import Mathlib

/-!
# Disproof of MathOverflow 484057

We construct a smooth connected complex projective threefold `X = Σ₂ × E × ℂP¹ ⊆ ℂP²⁹`
(Segre-embedded from the smooth genus-2 bielliptic curve `Σ₂ : v² = u⁶ - 1 ⊆ ℂP⁴`, the smooth
elliptic curve `E : y₁² y₂ = y₀³ - y₂³ ⊆ ℂP²`, and `ℂP¹`), a singular holomorphic foliation
by curves `folX` on `X` with closed codimension-2 singular locus `{r_+, r_-} × E × {[0 : 1]}`,
and for every `m : ℕ` a smooth compact leaf `C_m ⊆ X` (graph of `[2^m] ∘ π : Σ₂ → E` in the
slice `X × {[1 : 2^m]}`, disjoint from the singular locus) of genus `g = 2 > 1` and projective
degree `6 + 6 * 4 ^ m`, which is unbounded as `m → ∞`.
-/

namespace MO484057Proof

open OMA.S_mo_484057

/-! ### Section 1. Projective charts, topology, local holomorphic roots, and 1D graphs -/

lemma affineLift_self {N : ℕ} (i : Fin (N + 1)) (x : Fin N → ℂ) :
    affineLift i x i = 1 :=
  @Fin.insertNth_apply_same _ (fun _ => ℂ) i 1 x

lemma affineLift_succAbove {N : ℕ} (i : Fin (N + 1)) (x : Fin N → ℂ) (j : Fin N) :
    affineLift i x (i.succAbove j) = x j :=
  @Fin.insertNth_apply_succAbove _ (fun _ => ℂ) i 1 x j

lemma affineLift_ne_zero {N : ℕ} (i : Fin (N + 1)) (x : Fin N → ℂ) :
    affineLift i x ≠ 0 := by
  intro h
  have := congr_fun h i
  simp [affineLift_self] at this

noncomputable def mkLift {N : ℕ} (i : Fin (N + 1)) (x : Fin N → ℂ) : ProjSpace N :=
  Projectivization.mk ℂ (affineLift i x) (affineLift_ne_zero i x)

lemma projMk_eq_of_smul {N : ℕ} {v w : Fin (N + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (h : v = c • w) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw :=
  (Projectivization.mk_eq_mk_iff ℂ v w hv hw).mpr ⟨Units.mk0 c hc, by rw [Units.smul_def, Units.val_mk0]; exact h.symm⟩

lemma rep_eq_unit_smul {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    ∃ c : ℂˣ, (Projectivization.mk ℂ v hv).rep = (c : ℂ) • v := by
  have h := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  exact ⟨c, hc.symm⟩

lemma mk_rep_ne_zero_iff {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) (i : Fin (N + 1)) :
    (Projectivization.mk ℂ v hv).rep i ≠ 0 ↔ v i ≠ 0 := by
  obtain ⟨c, hc⟩ := rep_eq_unit_smul hv
  simp [hc, c.ne_zero]

lemma affineCoords_mk {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) (i : Fin (N + 1))
    (_ : v i ≠ 0) :
    affineCoords i (Projectivization.mk ℂ v hv) = fun j => v (i.succAbove j) / v i := by
  obtain ⟨c, hc⟩ := rep_eq_unit_smul hv
  ext j
  simp only [affineCoords, hc, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ c.ne_zero

lemma rep_eq_smul_affineLift {N : ℕ} {p : ProjSpace N} {i : Fin (N + 1)} (hi : p.rep i ≠ 0) :
    p.rep = p.rep i • affineLift i (affineCoords i p) := by
  ext k
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
  · simp [affineLift_self]
  · simp [affineLift_succAbove, affineCoords, mul_div_cancel₀ _ hi]

lemma mkLift_affineCoords {N : ℕ} {p : ProjSpace N} {i : Fin (N + 1)} (hi : p.rep i ≠ 0) :
    mkLift i (affineCoords i p) = p := by
  have heq : affineLift i (affineCoords i p) = (p.rep i)⁻¹ • p.rep := by
    ext k; have hk := congr_fun (rep_eq_smul_affineLift hi) k
    simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢; rw [hk, inv_mul_cancel_left₀ hi]
  exact (projMk_eq_of_smul _ p.rep_nonzero (inv_ne_zero hi) heq).trans (Projectivization.mk_rep p)

lemma affineCoords_mkLift {N : ℕ} (i : Fin (N + 1)) (x : Fin N → ℂ) :
    affineCoords i (mkLift i x) = x := by
  ext j
  rw [mkLift, affineCoords_mk _ i (by simp [affineLift_self])]
  simp [affineLift_self, affineLift_succAbove]

lemma mkLift_rep_ne_zero_iff {N : ℕ} (i j : Fin (N + 1)) (x : Fin N → ℂ) :
    (mkLift i x).rep j ≠ 0 ↔ affineLift i x j ≠ 0 :=
  mk_rep_ne_zero_iff _ j

lemma affineLift_eq_smul_chartTransition {N : ℕ} {i j : Fin (N + 1)} {x : Fin N → ℂ}
    (h : affineLift i x j ≠ 0) :
    affineLift i x = affineLift i x j • affineLift j (chartTransition i j x) := by
  ext k
  obtain rfl | ⟨r, rfl⟩ := Fin.eq_self_or_eq_succAbove j k
  · simp [affineLift_self]
  · simp [affineLift_succAbove, chartTransition, mul_div_cancel₀ _ h]

lemma mkLift_chartTransition {N : ℕ} {i j : Fin (N + 1)} {x : Fin N → ℂ}
    (h : affineLift i x j ≠ 0) :
    mkLift j (chartTransition i j x) = mkLift i x :=
  (projMk_eq_of_smul _ _ h (affineLift_eq_smul_chartTransition h)).symm

lemma chartTransition_affineCoords {N : ℕ} {p : ProjSpace N} {i j : Fin (N + 1)}
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    chartTransition i j (affineCoords i p) = affineCoords j p := by
  have h : affineLift i (affineCoords i p) j ≠ 0 := by
    have := congr_fun (rep_eq_smul_affineLift hi) j
    intro h0; simp [h0] at this; exact hj this
  rw [← affineCoords_mkLift j (chartTransition i j (affineCoords i p)),
    mkLift_chartTransition h, mkLift_affineCoords hi]

lemma affineLift_affineCoords_ne_zero {N : ℕ} {p : ProjSpace N} {i j : Fin (N + 1)}
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    affineLift i (affineCoords i p) j ≠ 0 := by
  have := congr_fun (rep_eq_smul_affineLift hi) j
  intro h0; simp [h0] at this; exact hj this

lemma chartTransition_lift_ne_zero {N : ℕ} {i j : Fin (N + 1)} {x : Fin N → ℂ}
    (h : affineLift i x j ≠ 0) :
    affineLift j (chartTransition i j x) i ≠ 0 := by
  have := congr_fun (affineLift_eq_smul_chartTransition h) i
  rw [affineLift_self] at this
  intro h0; simp [h0] at this

lemma chartTransition_symm {N : ℕ} {i j : Fin (N + 1)} {x : Fin N → ℂ}
    (h : affineLift i x j ≠ 0) :
    chartTransition j i (chartTransition i j x) = x := by
  have hji := chartTransition_lift_ne_zero h
  rw [← affineCoords_mkLift i (chartTransition j i _),
    mkLift_chartTransition hji, mkLift_chartTransition h, affineCoords_mkLift]

lemma continuous_mk' (N : ℕ) :
    Continuous (Projectivization.mk' ℂ : {v : Fin (N + 1) → ℂ // v ≠ 0} → ProjSpace N) :=
  continuous_coinduced_rng

lemma continuous_projMk {N : ℕ} {α : Type*} [TopologicalSpace α]
    (f : α → Fin (N + 1) → ℂ) (hf : Continuous f) (hne : ∀ a, f a ≠ 0) :
    Continuous (fun a => Projectivization.mk ℂ (f a) (hne a)) := by
  have : (fun a => Projectivization.mk ℂ (f a) (hne a)) =
      fun a => Projectivization.mk' ℂ ⟨f a, hne a⟩ := rfl
  rw [this]
  exact (continuous_mk' N).comp (hf.subtype_mk hne)

lemma projMk_mem_closure_of_tendsto {N : ℕ} {S : Set (ProjSpace N)}
    {seq : ℕ → Fin (N + 1) → ℂ} {v : Fin (N + 1) → ℂ}
    (hseq : ∀ n, seq n ≠ 0) (hv : v ≠ 0)
    (hmem : ∀ n, Projectivization.mk ℂ (seq n) (hseq n) ∈ S)
    (ht : Filter.Tendsto seq Filter.atTop (nhds v)) :
    Projectivization.mk ℂ v hv ∈ closure S := by
  have hsub : Filter.Tendsto (fun n => (⟨seq n, hseq n⟩ : {w : Fin (N + 1) → ℂ // w ≠ 0}))
      Filter.atTop (nhds ⟨v, hv⟩) := tendsto_subtype_rng.mpr ht
  have hpt : Filter.Tendsto (fun n => Projectivization.mk ℂ (seq n) (hseq n))
      Filter.atTop (nhds (Projectivization.mk ℂ v hv)) :=
    ((continuous_mk' N).tendsto ⟨v, hv⟩).comp hsub
  exact mem_closure_of_tendsto hpt (Filter.Eventually.of_forall hmem)

lemma isClosed_proj_iff {N : ℕ} (S : Set (ProjSpace N)) :
    IsClosed S ↔ IsClosed {v : {w : Fin (N + 1) → ℂ // w ≠ 0} | Projectivization.mk' ℂ v ∈ S} :=
  isClosed_coinduced

lemma compactSpace_proj (N : ℕ) : CompactSpace (ProjSpace N) := by
  constructor
  let Sph : Set (Fin (N + 1) → ℂ) := Metric.sphere 0 1
  have hcomp : IsCompact Sph := isCompact_sphere (0 : Fin (N + 1) → ℂ) 1
  have hne : ∀ v : Sph, (v : Fin (N + 1) → ℂ) ≠ 0 := by
    rintro ⟨v, hv⟩ h0; change v = 0 at h0; simp [Sph, h0] at hv
  let φ : Sph → ProjSpace N := fun v => Projectivization.mk ℂ v.1 (hne v)
  have hcont : Continuous φ := continuous_projMk (fun v : Sph => v.1) continuous_subtype_val hne
  have hsurj : Set.range φ = Set.univ := by
    ext p; simp only [Set.mem_range, Set.mem_univ, iff_true]
    have hr : ‖p.rep‖ ≠ 0 := norm_ne_zero_iff.mpr p.rep_nonzero
    let u : Fin (N + 1) → ℂ := ((‖p.rep‖ : ℂ))⁻¹ • p.rep
    have hu : u ∈ Sph := by
      simp [Sph, u, norm_smul, inv_mul_cancel₀ hr]
    refine ⟨⟨u, hu⟩, ?_⟩
    change Projectivization.mk ℂ u _ = p
    rw [← Projectivization.mk_rep p]
    exact projMk_eq_of_smul _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr)) rfl
  rw [← hsurj]
  exact isCompact_range hcont

lemma isConnected_proj1 : IsConnected (Set.univ : Set (ProjSpace 1)) := by
  let U : Set (Fin 2 → ℂ) := {v | v ≠ 0}
  let φ : ℂ → ProjSpace 1 := fun z => mkLift 0 (fun _ => z)
  have hcont : Continuous φ :=
    continuous_projMk _ (continuous_pi fun k => by
      fin_cases k <;> simp only [affineLift, Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · exact continuous_const
      · exact continuous_id') (fun _ => affineLift_ne_zero 0 _)
  have hconn : IsConnected (Set.range φ) := isConnected_range hcont
  refine ⟨⟨φ 0, trivial⟩, hconn.isPreconnected.subset_closure (Set.subset_univ _) ?_⟩
  intro p _
  by_cases h0 : p.rep 0 ≠ 0
  · refine subset_closure ⟨p.rep 1 / p.rep 0, ?_⟩
    have hfn : (fun _ : Fin 1 => p.rep 1 / p.rep 0) = affineCoords 0 p := by
      ext j; fin_cases j; rfl
    simpa [φ, hfn] using mkLift_affineCoords (p := p) (i := 0) h0
  · push Not at h0
    have h1 : p.rep 1 ≠ 0 := by
      intro h1; apply p.rep_nonzero; ext k; fin_cases k <;> assumption
    have hp : p = Projectivization.mk ℂ ![0, 1] (by simp) := by
      rw [← Projectivization.mk_rep p]
      exact projMk_eq_of_smul _ _ h1 (by ext k; fin_cases k <;> simp [h0])
    rw [hp]
    let seq : ℕ → Fin 2 → ℂ := fun n => ![((n : ℂ) + 1)⁻¹, 1]
    have hseq_ne : ∀ n, seq n ≠ 0 := fun n h => by have := congr_fun h 1; simp [seq] at this
    refine projMk_mem_closure_of_tendsto hseq_ne (by simp) (fun n => ?_) ?_
    · have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      refine ⟨(n : ℂ) + 1, projMk_eq_of_smul _ _ hn ?_⟩
      ext k; fin_cases k <;> simp [affineLift, seq, mul_inv_cancel₀ hn]
    · rw [tendsto_pi_nhds]; intro k; fin_cases k
      · simp only [seq, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        have h1' : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
            tendsto_natCast_atTop_atTop)
        have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp h1'); simpa [Function.comp_def] using hc
      · simp [seq]

lemma differentiable_affineLift_coord {N : ℕ} (i : Fin (N + 1)) (k : Fin (N + 1)) :
    Differentiable ℂ (fun x : Fin N → ℂ => affineLift i x k) := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
  · simp [affineLift_self]
  · simpa [affineLift_succAbove] using (differentiable_apply j : Differentiable ℂ fun x : Fin N → ℂ => x j)

lemma differentiable_affineLift {N : ℕ} (i : Fin (N + 1)) :
    Differentiable ℂ (affineLift i) :=
  differentiable_pi.mpr (differentiable_affineLift_coord i)

lemma differentiableAt_chartTransition {N : ℕ} {i j : Fin (N + 1)} {x : Fin N → ℂ}
    (h : affineLift i x j ≠ 0) :
    DifferentiableAt ℂ (chartTransition i j) x :=
  differentiableAt_pi.mpr fun k => by
    change DifferentiableAt ℂ (fun y => affineLift i y (j.succAbove k) * (affineLift i y j)⁻¹) x
    exact (differentiable_affineLift_coord i (j.succAbove k)).differentiableAt.mul
      ((differentiable_affineLift_coord i j).differentiableAt.inv h)

lemma isOpen_lift_ne_zero {N : ℕ} (i j : Fin (N + 1)) :
    IsOpen {x : Fin N → ℂ | affineLift i x j ≠ 0} :=
  isOpen_ne.preimage (differentiable_affineLift_coord i j).continuous

lemma fderiv_chartTransition_comp {N : ℕ} {i j : Fin (N + 1)} {x : Fin N → ℂ}
    (h : affineLift i x j ≠ 0) :
    (fderiv ℂ (chartTransition j i) (chartTransition i j x)).comp
      (fderiv ℂ (chartTransition i j) x) = ContinuousLinearMap.id ℂ (Fin N → ℂ) := by
  have hinv : ∀ {y : Fin N → ℂ}, affineLift i y j ≠ 0 →
      chartTransition j i (chartTransition i j y) = y := fun {y} hy => by
    have h1 : (mkLift i y).rep i ≠ 0 := by rw [mkLift, mk_rep_ne_zero_iff]; simp [affineLift_self]
    have h2 : (mkLift i y).rep j ≠ 0 := by rw [mkLift, mk_rep_ne_zero_iff]; exact hy
    have hc1 := chartTransition_affineCoords h1 h2
    have hc2 := chartTransition_affineCoords h2 h1
    rw [affineCoords_mkLift] at hc1 hc2
    rwa [← hc1] at hc2
  have hji : affineLift j (chartTransition i j x) i ≠ 0 := by
    rcases Fin.eq_self_or_eq_succAbove j i with he | ⟨r, he⟩
    · rw [← he, affineLift_self]; exact one_ne_zero
    · rw [he, affineLift_succAbove]; simp [chartTransition, ← he, affineLift_self, inv_ne_zero h]
  have hev : (chartTransition j i ∘ chartTransition i j) =ᶠ[nhds x] fun y => y := by
    filter_upwards [(isOpen_lift_ne_zero i j).mem_nhds h] with y hy
    exact hinv hy
  rw [← fderiv_comp x (differentiableAt_chartTransition hji) (differentiableAt_chartTransition h),
    hev.fderiv_eq, fderiv_fun_id]

lemma submersion_transfer {N m : ℕ} {M : Set (ProjSpace N)} {p : ProjSpace N}
    {i₀ i : Fin (N + 1)} (hi₀ : p.rep i₀ ≠ 0) (hi : p.rep i ≠ 0)
    {U₀ : Set (Fin N → ℂ)} {g₀ : (Fin N → ℂ) → (Fin (N - m) → ℂ)}
    (hU₀ : IsOpen U₀) (hp₀ : affineCoords i₀ p ∈ U₀) (hg₀ : DifferentiableOn ℂ g₀ U₀)
    (hzero : ∀ y ∈ U₀, (∃ q ∈ M, q.rep i₀ ≠ 0 ∧ affineCoords i₀ q = y) ↔ g₀ y = 0)
    (hsurj : Function.Surjective (fderiv ℂ g₀ (affineCoords i₀ p))) :
    ∃ (U : Set (Fin N → ℂ)) (g : (Fin N → ℂ) → (Fin (N - m) → ℂ)),
      IsOpen U ∧ affineCoords i p ∈ U ∧ DifferentiableOn ℂ g U ∧
      (∀ x ∈ U, (∃ q ∈ M, q.rep i ≠ 0 ∧ affineCoords i q = x) ↔ g x = 0) ∧
      Function.Surjective (fderiv ℂ g (affineCoords i p)) := by
  let V : Set (Fin N → ℂ) := {x | affineLift i x i₀ ≠ 0}
  have hV : IsOpen V := isOpen_lift_ne_zero i i₀
  have hcont : ContinuousOn (chartTransition i i₀) V :=
    fun x hx => (differentiableAt_chartTransition hx).continuousAt.continuousWithinAt
  let U : Set (Fin N → ℂ) := V ∩ chartTransition i i₀ ⁻¹' U₀
  have hU : IsOpen U := hcont.isOpen_inter_preimage hV hU₀
  have hpi : affineCoords i p ∈ U :=
    ⟨affineLift_affineCoords_ne_zero hi hi₀,
      by simpa [chartTransition_affineCoords hi hi₀] using hp₀⟩
  have hdiff : DifferentiableOn ℂ (g₀ ∘ chartTransition i i₀) U :=
    hg₀.comp (fun x hx => (differentiableAt_chartTransition hx.1).differentiableWithinAt)
      (fun x hx => hx.2)
  refine ⟨U, g₀ ∘ chartTransition i i₀, hU, hpi, hdiff, ?_, ?_⟩
  · intro x hx
    rw [Function.comp_apply, ← hzero _ hx.2]
    constructor
    · rintro ⟨q, hqM, hqi, rfl⟩
      have hqi₀ : q.rep i₀ ≠ 0 := by
        have := congr_fun (rep_eq_smul_affineLift hqi) i₀
        rw [this]; exact mul_ne_zero hqi hx.1
      exact ⟨q, hqM, hqi₀, (chartTransition_affineCoords hqi hqi₀).symm⟩
    · rintro ⟨q, hqM, hqi₀, hqeq⟩
      refine ⟨q, hqM, ?_, ?_⟩
      · have hqmk : q = mkLift i x := by
          rw [← mkLift_affineCoords hqi₀, hqeq, mkLift_chartTransition hx.1]
        rw [hqmk, mkLift_rep_ne_zero_iff, affineLift_self]; exact one_ne_zero
      · have hqmk : q = mkLift i x := by
          rw [← mkLift_affineCoords hqi₀, hqeq, mkLift_chartTransition hx.1]
        rw [hqmk, affineCoords_mkLift]
  · have htr := chartTransition_affineCoords hi hi₀
    have hgd : DifferentiableAt ℂ g₀ (chartTransition i i₀ (affineCoords i p)) :=
      hg₀.differentiableAt (hU₀.mem_nhds (by simpa [htr] using hp₀))
    rw [fderiv_comp _ hgd (differentiableAt_chartTransition hpi.1)]
    have htsurj : Function.Surjective
        (fderiv ℂ (chartTransition i i₀) (affineCoords i p)) := by
      intro w
      have hinv := fderiv_chartTransition_comp (chartTransition_lift_ne_zero hpi.1)
      rw [chartTransition_symm hpi.1] at hinv
      exact ⟨fderiv ℂ (chartTransition i₀ i) (chartTransition i i₀ (affineCoords i p)) w,
        congr_arg (fun L => L w) hinv⟩
    rw [htr] at hgd ⊢
    exact hsurj.comp htsurj

lemma hom_eval_eq_zero_iff {N : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ} {k : ℕ}
    (hf : f.IsHomogeneous k) {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    MvPolynomial.eval (Projectivization.mk ℂ v hv).rep f = 0 ↔ MvPolynomial.eval v f = 0 := by
  obtain ⟨c, hc⟩ := rep_eq_unit_smul hv
  have hsm : MvPolynomial.eval ((c : ℂ) • v) f = (c : ℂ) ^ k * MvPolynomial.eval v f := by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg : ∑ j : Fin (N + 1), d j = k := by
      have h1 := hf (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
      simpa using h1
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    ring
  rw [hc, hsm, mul_eq_zero]
  simp [pow_ne_zero k c.ne_zero]

lemma isTangentVec_zero {N : ℕ} (X : Set (ProjSpace N)) (i : Fin (N + 1)) (p : ProjSpace N) :
    IsTangentVec X i p 0 := by
  intro U h _ _ _ _; simp

lemma isTangentVec_smul {N : ℕ} {X : Set (ProjSpace N)} {i : Fin (N + 1)} {p : ProjSpace N}
    {v : Fin N → ℂ} (hv : IsTangentVec X i p v) (c : ℂ) :
    IsTangentVec X i p (c • v) := by
  intro U h hU hp hd hz
  rw [map_smul, hv U h hU hp hd hz, smul_zero]

lemma isTangentVec_add {N : ℕ} {X : Set (ProjSpace N)} {i : Fin (N + 1)} {p : ProjSpace N}
    {v w : Fin N → ℂ} (hv : IsTangentVec X i p v) (hw : IsTangentVec X i p w) :
    IsTangentVec X i p (v + w) := by
  intro U h hU hp hd hz
  rw [map_add, hv U h hU hp hd hz, hw U h hU hp hd hz, add_zero]

lemma isTangentVec_of_curve {N : ℕ} {X : Set (ProjSpace N)} {i : Fin (N + 1)} {p : ProjSpace N}
    {γ : ℂ → Fin N → ℂ} {z₀ : ℂ} {v : Fin N → ℂ}
    (h0 : γ z₀ = affineCoords i p) (hd : HasDerivAt γ v z₀)
    (hmem : ∀ᶠ z in nhds z₀, mkLift i (γ z) ∈ X) :
    IsTangentVec X i p v := by
  intro U h hU hp hdiff hz
  have hhd : DifferentiableAt ℂ h (γ z₀) := hdiff.differentiableAt (hU.mem_nhds (h0 ▸ hp))
  have hcomp : HasDerivAt (h ∘ γ) (fderiv ℂ h (affineCoords i p) v) z₀ := by
    simpa [h0] using hhd.hasFDerivAt.comp_hasDerivAt z₀ hd
  have hev : (h ∘ γ) =ᶠ[nhds z₀] fun _ => 0 := by
    have hγU : ∀ᶠ z in nhds z₀, γ z ∈ U := hd.continuousAt.eventually (hU.mem_nhds (h0 ▸ hp))
    filter_upwards [hmem, hγU] with z hzX hzU
    have hrep : (mkLift i (γ z)).rep i ≠ 0 := by
      rw [mkLift_rep_ne_zero_iff, affineLift_self]; exact one_ne_zero
    simpa [Function.comp_apply, affineCoords_mkLift] using
      hz (mkLift i (γ z)) hzX hrep (by simpa [affineCoords_mkLift] using hzU)
  exact hcomp.unique (hev.hasDerivAt_iff.mpr (hasDerivAt_const z₀ 0))

lemma isTangentVec_chartTransition {N : ℕ} {X : Set (ProjSpace N)} {p : ProjSpace N}
    {i j : Fin (N + 1)} (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) {v : Fin N → ℂ}
    (hv : IsTangentVec X i p v) :
    IsTangentVec X j p (fderiv ℂ (chartTransition i j) (affineCoords i p) v) := by
  intro U h hU hp hd hz
  let V : Set (Fin N → ℂ) := {x | affineLift i x j ≠ 0}
  have hV : IsOpen V := isOpen_lift_ne_zero i j
  have hc : ContinuousOn (chartTransition i j) V :=
    fun x hx => (differentiableAt_chartTransition hx).continuousAt.continuousWithinAt
  let W : Set (Fin N → ℂ) := V ∩ chartTransition i j ⁻¹' U
  have hW : IsOpen W := hc.isOpen_inter_preimage hV hU
  have hpi : affineCoords i p ∈ W :=
    ⟨affineLift_affineCoords_ne_zero hi hj,
      by simpa [chartTransition_affineCoords hi hj] using hp⟩
  have hhd : DifferentiableOn ℂ (h ∘ chartTransition i j) W :=
    hd.comp (fun x hx => (differentiableAt_chartTransition hx.1).differentiableWithinAt)
      (fun x hx => hx.2)
  have h0 := hv W (h ∘ chartTransition i j) hW hpi hhd (fun q hqX hqi hqW => by
    have hqj : q.rep j ≠ 0 := by
      rw [congr_fun (rep_eq_smul_affineLift hqi) j]; exact mul_ne_zero hqi hqW.1
    simpa [Function.comp_apply, chartTransition_affineCoords hqi hqj] using
      hz q hqX hqj (by simpa [chartTransition_affineCoords hqi hqj] using hqW.2))
  have hda : DifferentiableAt ℂ h (chartTransition i j (affineCoords i p)) :=
    hd.differentiableAt (hU.mem_nhds (by simpa [chartTransition_affineCoords hi hj] using hp))
  rw [fderiv_comp _ hda (differentiableAt_chartTransition hpi.1),
    chartTransition_affineCoords hi hj] at h0
  exact h0

lemma isTangentVec_chartTransition_iff {N : ℕ} {X : Set (ProjSpace N)} {p : ProjSpace N}
    {i j : Fin (N + 1)} (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) (v : Fin N → ℂ) :
    IsTangentVec X j p (fderiv ℂ (chartTransition i j) (affineCoords i p) v) ↔
      IsTangentVec X i p v := by
  refine ⟨fun h => ?_, isTangentVec_chartTransition hi hj⟩
  have h2 := isTangentVec_chartTransition hj hi h
  have hinv := fderiv_chartTransition_comp (affineLift_affineCoords_ne_zero hi hj)
  rw [chartTransition_affineCoords hi hj] at hinv
  have := congr_arg (fun L => L v) hinv
  change IsTangentVec X i p ((fderiv ℂ (chartTransition j i) (affineCoords j p) ∘L fderiv ℂ (chartTransition i j) (affineCoords i p)) v) at h2
  rwa [hinv, ContinuousLinearMap.id_apply] at h2

/-- A 1-dimensional holomorphic coordinate-graph chart for a curve `C ⊆ ℂP^(M+1)` at `(p, i)`. -/
structure LocalCurveGraph (M : ℕ) (C : Set (ProjSpace (M + 1)))
    (i : Fin (M + 2)) (p : ProjSpace (M + 1)) where
  k : Fin (M + 1)
  W : Set ℂ
  U : Set (Fin (M + 1) → ℂ)
  γ : ℂ → Fin (M + 1) → ℂ
  v₀ : Fin (M + 1) → ℂ
  isOpen_W : IsOpen W
  isOpen_U : IsOpen U
  mem_U : affineCoords i p ∈ U
  maps_W : ∀ x ∈ U, x k ∈ W
  hasDeriv : HasDerivAt γ v₀ (affineCoords i p k)
  diff_γ : DifferentiableOn ℂ γ W
  coord_k : ∀ z ∈ W, γ z k = z
  in_C : ∀ z ∈ W, mkLift i (γ z) ∈ C
  on_C : ∀ q ∈ C, q.rep i ≠ 0 → affineCoords i q ∈ U → γ (affineCoords i q k) = affineCoords i q

lemma LocalCurveGraph.gamma_base {M : ℕ} {C : Set (ProjSpace (M + 1))} {i : Fin (M + 2)}
    {p : ProjSpace (M + 1)} (G : LocalCurveGraph M C i p) (hp : p ∈ C) (hi : p.rep i ≠ 0) :
    G.γ (affineCoords i p G.k) = affineCoords i p :=
  G.on_C p hp hi G.mem_U

lemma LocalCurveGraph.v0_k {M : ℕ} {C : Set (ProjSpace (M + 1))} {i : Fin (M + 2)}
    {p : ProjSpace (M + 1)} (G : LocalCurveGraph M C i p) :
    G.v₀ G.k = 1 := by
  have hk : HasDerivAt (fun z => G.γ z G.k) (G.v₀ G.k) (affineCoords i p G.k) :=
    (hasDerivAt_pi.mp G.hasDeriv) G.k
  have hev : (fun z => G.γ z G.k) =ᶠ[nhds (affineCoords i p G.k)] id := by
    filter_upwards [G.isOpen_W.mem_nhds (G.maps_W _ G.mem_U)] with z hz
    exact G.coord_k z hz
  exact hk.unique (hev.hasDerivAt_iff.mpr (hasDerivAt_id _))

lemma LocalCurveGraph.submersion {M : ℕ} {C : Set (ProjSpace (M + 1))} {i : Fin (M + 2)}
    {p : ProjSpace (M + 1)} (G : LocalCurveGraph M C i p) :
    ∃ (U : Set (Fin (M + 1) → ℂ)) (g : (Fin (M + 1) → ℂ) → (Fin (M + 1 - 1) → ℂ)),
      IsOpen U ∧ affineCoords i p ∈ U ∧ DifferentiableOn ℂ g U ∧
      (∀ x ∈ U, (∃ q ∈ C, q.rep i ≠ 0 ∧ affineCoords i q = x) ↔ g x = 0) ∧
      Function.Surjective (fderiv ℂ g (affineCoords i p)) := by
  let g : (Fin (M + 1) → ℂ) → (Fin M → ℂ) :=
    fun x r => x (G.k.succAbove r) - G.γ (x G.k) (G.k.succAbove r)
  have hg : DifferentiableOn ℂ g G.U := by
    intro x hx
    refine differentiableWithinAt_pi.mpr fun r => ?_
    have hγd : DifferentiableAt ℂ (fun z => G.γ z (G.k.succAbove r)) (x G.k) :=
      ((differentiableAt_pi.mp (G.diff_γ.differentiableAt
        (G.isOpen_W.mem_nhds (G.maps_W x hx)))) (G.k.succAbove r))
    exact ((differentiable_apply (G.k.succAbove r)).differentiableAt.sub
      (hγd.comp x (ContinuousLinearMap.proj (R := ℂ) G.k).differentiableAt)).differentiableWithinAt
  refine ⟨G.U, g, G.isOpen_U, G.mem_U, hg, ?_, ?_⟩
  · intro x hx
    constructor
    · rintro ⟨q, hqC, hqi, rfl⟩
      ext r; simp [g, G.on_C q hqC hqi hx]
    · intro h0
      refine ⟨mkLift i (G.γ (x G.k)), G.in_C _ (G.maps_W x hx), ?_, ?_⟩
      · rw [mkLift_rep_ne_zero_iff, affineLift_self]; exact one_ne_zero
      · rw [affineCoords_mkLift]; ext j
        obtain rfl | ⟨r, rfl⟩ := Fin.eq_self_or_eq_succAbove G.k j
        · exact G.coord_k _ (G.maps_W x hx)
        · have := congr_fun h0 r; simp only [g, Pi.zero_apply, sub_eq_zero] at this
          exact this.symm
  · intro w
    let v : Fin (M + 1) → ℂ := Fin.insertNth G.k 0 w
    refine ⟨v, ?_⟩
    let Lproj : Fin (M + 1) → ((Fin (M + 1) → ℂ) →L[ℂ] ℂ) :=
      fun s => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (M + 1) => ℂ) s
    have hfd : HasFDerivAt g
        (ContinuousLinearMap.pi fun r : Fin M =>
          Lproj (G.k.succAbove r) - (G.v₀ (G.k.succAbove r)) • Lproj G.k)
        (affineCoords i p) := by
      refine hasFDerivAt_pi.mpr fun r => ?_
      have hr : HasDerivAt (fun z => G.γ z (G.k.succAbove r))
          (G.v₀ (G.k.succAbove r)) (affineCoords i p G.k) :=
        (hasDerivAt_pi.mp G.hasDeriv) (G.k.succAbove r)
      have hcomp : HasFDerivAt (fun x : Fin (M + 1) → ℂ => G.γ (x G.k) (G.k.succAbove r))
          ((G.v₀ (G.k.succAbove r)) • Lproj G.k)
          (affineCoords i p) := by
        have hc : HasFDerivAt ((fun z => G.γ z (G.k.succAbove r)) ∘ Lproj G.k) _ (affineCoords i p) :=
          HasFDerivAt.comp (affineCoords i p) hr.hasFDerivAt (Lproj G.k).hasFDerivAt
        exact hc.congr_fderiv (by ext y; simp [Lproj, mul_comm])
      exact (Lproj (G.k.succAbove r)).hasFDerivAt.sub hcomp
    rw [hfd.fderiv]
    ext r
    simp only [ContinuousLinearMap.pi_apply, sub_apply, smul_apply, Lproj, ContinuousLinearMap.proj_apply, smul_eq_mul, v]
    rw [G.k.insertNth_apply_same, G.k.insertNth_apply_succAbove]; ring

lemma LocalCurveGraph.tangent_iff {M : ℕ} {C : Set (ProjSpace (M + 1))} {i : Fin (M + 2)}
    {p : ProjSpace (M + 1)} (G : LocalCurveGraph M C i p) (hp : p ∈ C) (hi : p.rep i ≠ 0)
    (v : Fin (M + 1) → ℂ) :
    IsTangentVec C i p v ↔ ∃ c : ℂ, v = c • G.v₀ := by
  constructor
  · intro hv
    refine ⟨v G.k, ?_⟩
    ext j
    let h : (Fin (M + 1) → ℂ) → ℂ := fun x => x j - G.γ (x G.k) j
    have hd : DifferentiableOn ℂ h G.U := fun x hx => by
      have hγd : DifferentiableAt ℂ (fun z => G.γ z j) (x G.k) :=
        (differentiableAt_pi.mp (G.diff_γ.differentiableAt
          (G.isOpen_W.mem_nhds (G.maps_W x hx)))) j
      exact ((differentiable_apply j).differentiableAt.sub
        (hγd.comp x (ContinuousLinearMap.proj (R := ℂ) G.k).differentiableAt)).differentiableWithinAt
    have h0 := hv G.U h G.isOpen_U G.mem_U hd (fun q hqC hqi hqU => by
      simp [h, G.on_C q hqC hqi hqU])
    have hj : HasDerivAt (fun z => G.γ z j) (G.v₀ j) (affineCoords i p G.k) :=
      (hasDerivAt_pi.mp G.hasDeriv) j
    let Lproj : Fin (M + 1) → ((Fin (M + 1) → ℂ) →L[ℂ] ℂ) :=
      fun s => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (M + 1) => ℂ) s
    have hcompj : HasFDerivAt (fun x : Fin (M + 1) → ℂ => G.γ (x G.k) j)
        ((G.v₀ j) • Lproj G.k) (affineCoords i p) := by
      have hc : HasFDerivAt ((fun z => G.γ z j) ∘ Lproj G.k) _ (affineCoords i p) :=
        HasFDerivAt.comp (affineCoords i p) hj.hasFDerivAt (Lproj G.k).hasFDerivAt
      exact hc.congr_fderiv (by ext y; simp [Lproj, mul_comm])
    have hfd : HasFDerivAt h (Lproj j - (G.v₀ j) • Lproj G.k) (affineCoords i p) :=
      (Lproj j).hasFDerivAt.sub hcompj
    rw [hfd.fderiv] at h0
    simp only [Lproj, sub_apply, ContinuousLinearMap.proj_apply,
      smul_apply, smul_eq_mul, sub_eq_zero] at h0
    simp [h0, mul_comm]
  · rintro ⟨c, rfl⟩
    refine isTangentVec_smul ?_ c
    refine isTangentVec_of_curve (G.gamma_base hp hi) G.hasDeriv ?_
    filter_upwards [G.isOpen_W.mem_nhds (G.maps_W _ G.mem_U)] with z hz
    exact G.in_C z hz

/-- Local holomorphic branch of `w^(1/n)` near `c^n` taking value `c` at `c^n` (`c ≠ 0`). -/
noncomputable def nthRootFun (n : ℕ) (c w : ℂ) : ℂ :=
  c * Complex.exp (Complex.log (w / c ^ n) / (n : ℂ))

lemma div_mem_slitPlane_of_ball {a w : ℂ} (ha : a ≠ 0) (hw : w ∈ Metric.ball a ‖a‖) :
    w / a ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have h1 : ‖w / a - 1‖ < 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have : w / a - 1 = (w - a) / a := by field_simp
    rw [this, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ha)).mpr hw
  have h2 : |(w / a - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
  simp only [Complex.sub_re, Complex.one_re, abs_lt] at h2
  linarith

lemma nthRootFun_spec {n : ℕ} (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) :
    ∃ (B V : Set ℂ),
      IsOpen B ∧ IsOpen V ∧ c ^ n ∈ B ∧ c ∈ V ∧
      DifferentiableOn ℂ (nthRootFun n c) B ∧
      nthRootFun n c (c ^ n) = c ∧
      (∀ w ∈ B, (nthRootFun n c w) ^ n = w ∧ nthRootFun n c w ∈ V) ∧
      (∀ z ∈ V, z ^ n ∈ B → nthRootFun n c (z ^ n) = z) ∧
      HasDerivAt (nthRootFun n c) (c / ((n : ℂ) * c ^ n)) (c ^ n) := by
  have hcn : c ^ n ≠ 0 := pow_ne_zero n hc
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let B₀ : Set ℂ := Metric.ball (c ^ n) ‖c ^ n‖
  have hB₀ : IsOpen B₀ := Metric.isOpen_ball
  have hcB₀ : c ^ n ∈ B₀ := Metric.mem_ball_self (norm_pos_iff.mpr hcn)
  have hpow : ∀ w ∈ B₀, (nthRootFun n c w) ^ n = w := by
    intro w hw
    have hs := div_mem_slitPlane_of_ball hcn hw
    have hw0 : w / c ^ n ≠ 0 := Complex.slitPlane_ne_zero hs
    simp only [nthRootFun, mul_pow, ← Complex.exp_nat_mul]
    rw [mul_div_cancel₀ _ hnc, Complex.exp_log hw0, mul_div_cancel₀ _ hcn]
  have hval : nthRootFun n c (c ^ n) = c := by
    simp [nthRootFun, div_self hcn, Complex.log_one]
  have hderiv : ∀ w ∈ B₀,
      HasDerivAt (nthRootFun n c) (nthRootFun n c w / ((n : ℂ) * w)) w := by
    intro w hw
    have hs := div_mem_slitPlane_of_ball hcn hw
    have h1 : HasDerivAt (fun x => x / c ^ n) (1 / c ^ n) w :=
      (hasDerivAt_id w).div_const (c ^ n)
    have h2 : HasDerivAt (fun x => Complex.log (x / c ^ n)) ((1 / c ^ n) / (w / c ^ n)) w :=
      h1.clog hs
    have h3 : HasDerivAt (fun x => Complex.log (x / c ^ n) / (n : ℂ))
        (((1 / c ^ n) / (w / c ^ n)) / (n : ℂ)) w := h2.div_const (n : ℂ)
    have h4 : HasDerivAt (nthRootFun n c)
        (c * (Complex.exp (Complex.log (w / c ^ n) / (n : ℂ)) *
          (((1 / c ^ n) / (w / c ^ n)) / (n : ℂ)))) w := (h3.cexp).const_mul c
    convert h4 using 1
    have hwne : w ≠ 0 := fun h0 => Complex.slitPlane_ne_zero hs (by simp [h0])
    simp only [nthRootFun]; field_simp [hcn, hwne, hnc]
  have hsd : HasStrictDerivAt (fun z : ℂ => z ^ n) ((n : ℂ) * c ^ (n - 1)) c :=
    hasStrictDerivAt_pow n c
  have hdne : (n : ℂ) * c ^ (n - 1) ≠ 0 := mul_ne_zero hnc (pow_ne_zero _ hc)
  let e := (hsd.hasStrictFDerivAt_equiv hdne).toOpenPartialHomeomorph (fun z : ℂ => z ^ n)
  have hcV : c ∈ e.source := (hsd.hasStrictFDerivAt_equiv hdne).mem_toOpenPartialHomeomorph_source
  have hdiff₀ : DifferentiableOn ℂ (nthRootFun n c) B₀ :=
    fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt
  let B : Set ℂ := B₀ ∩ nthRootFun n c ⁻¹' e.source
  have hB : IsOpen B := hdiff₀.continuousOn.isOpen_inter_preimage hB₀ e.open_source
  have hcB : c ^ n ∈ B := ⟨hcB₀, by change nthRootFun n c (c ^ n) ∈ e.source; rwa [hval]⟩
  refine ⟨B, e.source, hB, e.open_source, hcB, hcV, hdiff₀.mono Set.inter_subset_left, hval,
    fun w hw => ⟨hpow w hw.1, hw.2⟩, ?_, ?_⟩
  · intro z hz hzb
    exact e.injOn hzb.2 hz (hpow (z ^ n) hzb.1)
  · simpa [hval] using hderiv (c ^ n) hcB₀

/-- Local holomorphic inverse of `z ↦ z + z^3` near `0`. -/
lemma cubic_local_inv :
    ∃ (B V : Set ℂ) (ψ : ℂ → ℂ),
      IsOpen B ∧ IsOpen V ∧ (0 : ℂ) ∈ B ∧ (0 : ℂ) ∈ V ∧
      DifferentiableOn ℂ ψ B ∧ ψ 0 = 0 ∧
      (∀ w ∈ B, ψ w + (ψ w) ^ 3 = w ∧ ψ w ∈ V) ∧
      (∀ z ∈ V, z + z ^ 3 ∈ B → ψ (z + z ^ 3) = z) ∧
      (∀ w ∈ B, HasDerivAt ψ (1 / (1 + 3 * (ψ w) ^ 2)) w) := by
  let f : ℂ → ℂ := fun z => z + z ^ 3
  have hf : ∀ z : ℂ, HasStrictDerivAt f (1 + 3 * z ^ 2) z := fun z => by
    exact ((hasStrictDerivAt_id z).add (hasStrictDerivAt_pow 3 z)).congr_deriv (by norm_num)
  have hf0 : HasStrictDerivAt f 1 0 := by simpa using hf 0
  let e := (hf0.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph f
  let V₀ : Set ℂ := e.source ∩ {z : ℂ | 1 + 3 * z ^ 2 ≠ 0}
  have hV₀ : IsOpen V₀ :=
    e.open_source.inter (isOpen_ne.preimage (by fun_prop))
  have h0V₀ : (0 : ℂ) ∈ V₀ :=
    ⟨(hf0.hasStrictFDerivAt_equiv one_ne_zero).mem_toOpenPartialHomeomorph_source, by norm_num⟩
  let B : Set ℂ := e.target ∩ e.symm ⁻¹' V₀
  have hB : IsOpen B := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV₀
  have h0t : (0 : ℂ) ∈ e.target := by
    have : f 0 ∈ e.target := e.map_source h0V₀.1
    simpa [f] using this
  have hsymm0 : e.symm 0 = 0 := by
    have h0 := e.left_inv h0V₀.1
    have hf00 : f 0 = 0 := by simp [f]
    have he0 : e 0 = 0 := hf00
    rwa [he0] at h0
  have h0B : (0 : ℂ) ∈ B := ⟨h0t, by change e.symm 0 ∈ V₀; rwa [hsymm0]⟩
  have hder : ∀ w ∈ B, HasDerivAt e.symm (1 / (1 + 3 * (e.symm w) ^ 2)) w := by
    intro w hw
    have hsw : e.symm w ∈ e.source := hw.2.1
    have hdne : 1 + 3 * (e.symm w) ^ 2 ≠ 0 := hw.2.2
    have hfw : f (e.symm w) = w := e.right_inv hw.1
    have hcont : ContinuousAt e.symm w := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw.1)
    have hli : ∀ᶠ y in nhds w, f (e.symm y) = y := by
      filter_upwards [e.open_target.mem_nhds hw.1] with y hy
      exact e.right_inv hy
    simpa [one_div] using
      HasDerivAt.of_local_left_inverse hcont ((hf (e.symm w)).hasDerivAt) hdne hli
  refine ⟨B, V₀, e.symm, hB, hV₀, h0B, h0V₀,
    fun w hw => (hder w hw).differentiableAt.differentiableWithinAt,
    hsymm0, fun w hw => ⟨e.right_inv hw.1, hw.2⟩, ?_, hder⟩
  · intro z hz _
    exact e.left_inv hz.1

/-- Path-connectedness of `ℂ \ F` for any finite set `F ⊆ ℂ`, and connectedness of the smooth
affine double cover `{(u, v) ∈ ℂ² | v^2 = u^n - 1}` for `n ≥ 1`. -/
lemma joinedIn_compl_finite {F : Set ℂ} (hF : F.Finite) {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F) :
    JoinedIn Fᶜ a b := by
  by_cases hab : a = b
  · subst hab; exact JoinedIn.refl ha
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let mid : ℝ → ℂ := fun r => (a + b) / 2 + (r : ℂ) * (Complex.I * (b - a))
  have hseg_uniq : ∀ p ∈ ({a, b} : Set ℂ), ∀ w ∈ F,
      Set.Subsingleton {r : ℝ | ∃ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * p + (t : ℂ) * mid r = w} := by
    intro p hp w hw r₁ ⟨⟨t₁, ht₁⟩, he₁⟩ r₂ ⟨⟨t₂, ht₂⟩, he₂⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have ht1ne : t₁ ≠ 0 := by
      rintro rfl; simp at he₁; rcases hp with rfl | rfl <;> exact (by subst he₁; contradiction)
    have ht2ne : t₂ ≠ 0 := by
      rintro rfl; simp at he₂; rcases hp with rfl | rfl <;> exact (by subst he₂; contradiction)
    rcases hp with rfl | rfl
    · have hq₁ : ((t₁ / 2 : ℝ) : ℂ) + ((t₁ * r₁ : ℝ) : ℂ) * Complex.I = (w - p) / (b - p) := by
        apply mul_right_cancel₀ hba
        rw [div_mul_cancel₀ _ hba]
        simp only [mid, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] at he₁ ⊢
        linear_combination he₁
      have hq₂ : ((t₂ / 2 : ℝ) : ℂ) + ((t₂ * r₂ : ℝ) : ℂ) * Complex.I = (w - p) / (b - p) := by
        apply mul_right_cancel₀ hba
        rw [div_mul_cancel₀ _ hba]
        simp only [mid, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] at he₂ ⊢
        linear_combination he₂
      have heq := hq₁.trans hq₂.symm
      have hre : t₁ / 2 = t₂ / 2 := by simpa using congr_arg Complex.re heq
      have him : t₁ * r₁ = t₂ * r₂ := by simpa using congr_arg Complex.im heq
      have ht : t₁ = t₂ := by linarith
      rw [ht] at him; exact mul_left_cancel₀ ht2ne him
    · have hq₁ : ((t₁ / 2 : ℝ) : ℂ) - ((t₁ * r₁ : ℝ) : ℂ) * Complex.I = (p - w) / (p - a) := by
        apply mul_right_cancel₀ hba
        rw [div_mul_cancel₀ _ hba]
        simp only [mid, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] at he₁ ⊢
        linear_combination -he₁
      have hq₂ : ((t₂ / 2 : ℝ) : ℂ) - ((t₂ * r₂ : ℝ) : ℂ) * Complex.I = (p - w) / (p - a) := by
        apply mul_right_cancel₀ hba
        rw [div_mul_cancel₀ _ hba]
        simp only [mid, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] at he₂ ⊢
        linear_combination -he₂
      have heq := hq₁.trans hq₂.symm
      have hre : t₁ / 2 = t₂ / 2 := by simpa using congr_arg Complex.re heq
      have him : t₁ * r₁ = t₂ * r₂ := by have := congr_arg Complex.im heq; simp at this; linarith
      have ht : t₁ = t₂ := by linarith
      rw [ht] at him; exact mul_left_cancel₀ ht2ne him
  let bad : Set ℝ :=
    (⋃ w ∈ F, {r : ℝ | ∃ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * mid r = w}) ∪
    (⋃ w ∈ F, {r : ℝ | ∃ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * b + (t : ℂ) * mid r = w})
  have hbad : bad.Finite :=
    (hF.biUnion fun w hw => (hseg_uniq a (by simp) w hw).finite).union
      (hF.biUnion fun w hw => (hseg_uniq b (by simp) w hw).finite)
  obtain ⟨r, hr⟩ := hbad.exists_notMem
  have hseg1 : ∀ t : unitInterval, (1 - (t : ℂ)) * a + (t : ℂ) * mid r ∈ Fᶜ := by
    intro t hmem; apply hr; left
    exact Set.mem_biUnion hmem ⟨t, rfl⟩
  have hseg2 : ∀ t : unitInterval, (1 - (t : ℂ)) * mid r + (t : ℂ) * b ∈ Fᶜ := by
    intro t hmem; apply hr; right
    refine Set.mem_biUnion hmem ⟨⟨1 - t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩, ?_⟩
    push_cast; ring
  have hj1 : JoinedIn Fᶜ a (mid r) :=
    ⟨{ toFun := fun t => (1 - (t : ℂ)) * a + (t : ℂ) * mid r
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp }, hseg1⟩
  have hj2 : JoinedIn Fᶜ (mid r) b :=
    ⟨{ toFun := fun t => (1 - (t : ℂ)) * mid r + (t : ℂ) * b
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp }, hseg2⟩
  exact hj1.trans hj2

lemma isConnected_doubleCover {n : ℕ} (hn : 0 < n) :
    IsConnected {p : ℂ × ℂ | p.2 ^ 2 = p.1 ^ n - 1} := by
  let A : Set (ℂ × ℂ) := {p | p.2 ^ 2 = p.1 ^ n - 1}
  refine ⟨⟨(1, 0), by simp [one_pow]⟩, ?_⟩
  let F : Set ℂ := {u | u ^ n - 1 = 0}
  have hF : F.Finite := by
    have hne : (Polynomial.X ^ n - 1 : Polynomial ℂ) ≠ 0 := by
      intro h
      have := congr_arg (Polynomial.eval 2) h
      simp at this
      have h2 : (1 : ℕ) < 2 ^ n := Nat.one_lt_pow hn.ne' (by norm_num)
      have h2c : (2 : ℂ) ^ n ≠ 1 := by exact_mod_cast h2.ne'
      exact h2c (sub_eq_zero.mp this)
    refine ((Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset : Set ℂ).toFinite.subset ?_
    intro u hu
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    exact hu
  have h2F : (2 : ℂ) ∉ F := by
    simp only [F, Set.mem_ofPred_eq, sub_eq_zero]
    have h2 : (1 : ℕ) < 2 ^ n := Nat.one_lt_pow hn.ne' (by norm_num)
    exact_mod_cast h2.ne'
  let s2 : ℝ := Real.sqrt ((2 : ℝ) ^ n - 1)
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hjoin_real : ∀ sgn : ℂ, sgn = 1 ∨ sgn = -1 →
      JoinedIn A (1, 0) (2, sgn * (s2 : ℂ)) := by
    intro sgn hsgn
    let γ : unitInterval → ℂ × ℂ := fun t =>
      ((1 + (t : ℝ) : ℂ), sgn * (Real.sqrt ((1 + (t : ℝ)) ^ n - 1) : ℂ))
    have hmem : ∀ t : unitInterval, γ t ∈ A := by
      intro t
      have ht : (1 : ℝ) ≤ (1 + (t : ℝ)) ^ n := one_le_pow₀ (by linarith [t.2.1])
      have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      simp only [A, γ, Set.mem_ofPred_eq, mul_pow, hs2, one_mul]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast; ring
    refine ⟨{ toFun := γ
              continuous_toFun := by
                refine Continuous.prodMk (by fun_prop) (continuous_const.mul
                  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))))
              source' := by simp [γ, one_pow]
              target' := by norm_num [γ, s2] }, hmem⟩
  have hlift : ∀ u₀ v₀, (u₀, v₀) ∈ A → u₀ ∉ F →
      ∃ v₁, (2, v₁) ∈ A ∧ JoinedIn A (u₀, v₀) (2, v₁) := by
    intro u₀ v₀ hA₀ hu₀
    obtain ⟨γ, hγ⟩ := joinedIn_compl_finite hF hu₀ h2F
    let S : Set unitInterval := {t | ∃ v, (γ t, v) ∈ A ∧ JoinedIn A (u₀, v₀) (γ t, v)}
    have h0S : (0 : unitInterval) ∈ S := ⟨v₀, by simpa [γ.source] using hA₀, by simpa [γ.source] using JoinedIn.refl hA₀⟩
    have hloc : ∀ t₀ : unitInterval, ∀ w₀ : ℂ, w₀ ^ 2 = (γ t₀) ^ n - 1 →
        ∃ O : Set unitInterval, IsOpen O ∧ t₀ ∈ O ∧
          ∀ t ∈ O, (γ t, nthRootFun 2 w₀ ((γ t) ^ n - 1)) ∈ A ∧
            JoinedIn A (γ t₀, w₀) (γ t, nthRootFun 2 w₀ ((γ t) ^ n - 1)) := by
      intro t₀ w₀ hw₀
      have hwne : w₀ ≠ 0 := by
        intro h0; apply hγ t₀; simp [F, ← hw₀, h0]
      let B : Set ℂ := Metric.ball (w₀ ^ 2) ‖w₀ ^ 2‖
      have hcontg : Continuous (fun t : unitInterval => (γ t) ^ n - 1) := by fun_prop
      let O : Set unitInterval := (fun t => (γ t) ^ n - 1) ⁻¹' B
      have hO : IsOpen O := Metric.isOpen_ball.preimage hcontg
      have ht₀O : t₀ ∈ O := by
        change (γ t₀) ^ n - 1 ∈ Metric.ball (w₀ ^ 2) ‖w₀ ^ 2‖
        rw [← hw₀]; exact Metric.mem_ball_self (norm_pos_iff.mpr (pow_ne_zero 2 hwne))
      have hfn : ∀ t ∈ O, (nthRootFun 2 w₀ ((γ t) ^ n - 1)) ^ 2 = (γ t) ^ n - 1 := by
        intro t ht
        have hs := div_mem_slitPlane_of_ball (pow_ne_zero 2 hwne) ht
        have hexp : (Complex.exp (Complex.log (((γ t) ^ n - 1) / w₀ ^ 2) / (2 : ℂ))) ^ 2 =
            ((γ t) ^ n - 1) / w₀ ^ 2 := by
          rw [← Complex.exp_nat_mul]; simp only [Nat.cast_ofNat]
          rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
          exact Complex.exp_log (Complex.slitPlane_ne_zero hs)
        dsimp only [nthRootFun]; simp only [Nat.cast_ofNat]; rw [mul_pow, hexp, mul_div_cancel₀ _ (pow_ne_zero 2 hwne)]
      have hcontf : ContinuousOn (fun t : unitInterval => nthRootFun 2 w₀ ((γ t) ^ n - 1)) O := by
        intro t ht
        have hs := div_mem_slitPlane_of_ball (pow_ne_zero 2 hwne) ht
        have hclog : ContinuousAt (fun x : ℂ => Complex.log (x / w₀ ^ 2)) ((γ t) ^ n - 1) :=
          ContinuousAt.comp (g := Complex.log) (f := fun x : ℂ => x / w₀ ^ 2)
            (Complex.hasDerivAt_log hs).continuousAt (continuousAt_id.div_const _)
        have hc1 : ContinuousAt (fun x : ℂ => nthRootFun 2 w₀ x) ((γ t) ^ n - 1) :=
          continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp (hclog.div_const _))
        exact (ContinuousAt.comp (g := nthRootFun 2 w₀) (f := fun s : unitInterval => (γ s) ^ n - 1) hc1 hcontg.continuousAt).continuousWithinAt
      have hval0 : nthRootFun 2 w₀ ((γ t₀) ^ n - 1) = w₀ := by
        simp [nthRootFun, ← hw₀, div_self (pow_ne_zero 2 hwne), Complex.log_one]
      -- Shrink O to an open interval around t₀ (convex, so segments stay in O)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO t₀ ht₀O
      refine ⟨Metric.ball t₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun t ht => ?_⟩
      refine ⟨hfn t (hball ht), ?_⟩
      let seg : unitInterval → unitInterval := fun s =>
        ⟨(1 - s.1) * t₀.1 + s.1 * t.1, by
          constructor
          · nlinarith [s.2.1, s.2.2, t₀.2.1, t.2.1]
          · nlinarith [s.2.1, s.2.2, t₀.2.2, t.2.2]⟩
      have hsegO : ∀ s : unitInterval, seg s ∈ O := by
        intro s; apply hball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
        have : (1 - s.1) * t₀.1 + s.1 * t.1 - t₀.1 = s.1 * (t.1 - t₀.1) := by ring
        rw [this, abs_mul, abs_of_nonneg s.2.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) s.2.2) ht
      have hsegc : Continuous seg := Continuous.subtype_mk (by fun_prop) _
      refine ⟨{ toFun := fun s => (γ (seg s), nthRootFun 2 w₀ ((γ (seg s)) ^ n - 1))
                continuous_toFun := (γ.continuous.comp hsegc).prodMk
                  (hcontf.comp_continuous hsegc hsegO)
                source' := by
                  have : seg 0 = t₀ := Subtype.ext (by simp [seg])
                  simp [this, hval0]
                target' := by
                  have : seg 1 = t := Subtype.ext (by simp [seg])
                  simp [this] }, fun s => hfn (seg s) (hsegO s)⟩
    have hopen : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t₀ ⟨v, hvA, hvj⟩
      obtain ⟨O, hO, ht₀, hstep⟩ := hloc t₀ v hvA
      filter_upwards [hO.mem_nhds ht₀] with t ht
      exact ⟨_, (hstep t ht).1, hvj.trans (hstep t ht).2⟩
    have hclosed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t₀ ht₀
      obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, w₀ ^ 2 = (γ t₀) ^ n - 1 :=
        ⟨((γ t₀) ^ n - 1) ^ (1 / 2 : ℂ), by
          rw [← Complex.cpow_nat_mul]; norm_num⟩
      obtain ⟨O₁, hO₁, ht₁, hstep₁⟩ := hloc t₀ w₀ hw₀
      obtain ⟨O₂, hO₂, ht₂, hstep₂⟩ := hloc t₀ (-w₀) (by simpa using hw₀)
      filter_upwards [(hO₁.inter hO₂).mem_nhds ⟨ht₁, ht₂⟩] with t ⟨h1, h2⟩ ⟨v, hvA, hvj⟩
      apply ht₀
      have hw₁ := hstep₁ t h1
      have hw₂ := hstep₂ t h2
      have hneg : nthRootFun 2 (-w₀) ((γ t) ^ n - 1) = -nthRootFun 2 w₀ ((γ t) ^ n - 1) := by
        simp [nthRootFun]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hvA.trans hw₁.1.symm) with rfl | rfl
      · exact ⟨w₀, hw₀, hvj.trans hw₁.2.symm⟩
      · exact ⟨-w₀, by show (-w₀) ^ 2 = _; rw [neg_sq]; exact hw₀, hvj.trans (hneg ▸ hw₂.2).symm⟩
    have h1S : (1 : unitInterval) ∈ S := by
      have hclop : IsClopen S := ⟨hclosed, hopen⟩
      rw [hclop.eq_univ ⟨0, h0S⟩]; trivial
    obtain ⟨v₁, hv₁, hj₁⟩ := h1S
    exact ⟨v₁, by simpa [γ.target] using hv₁, by simpa [γ.target] using hj₁⟩
  have hjoin_all : ∀ p ∈ A, JoinedIn A (1, 0) p := by
    rintro ⟨u, v⟩ hp
    by_cases hu : u ∉ F
    · obtain ⟨v₁, hv₁A, hj⟩ := hlift u v hp hu
      have hv1sq : v₁ ^ 2 = ((s2 : ℂ)) ^ 2 := by
        rw [hv₁A, ← Complex.ofReal_pow, Real.sq_sqrt h2pos]; push_cast; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv1sq with rfl | rfl
      · have hjr : JoinedIn A (1, 0) (2, (s2 : ℂ)) := by simpa using hjoin_real 1 (Or.inl rfl)
        exact hjr.trans hj.symm
      · have hjr : JoinedIn A (1, 0) (2, -(s2 : ℂ)) := by simpa using hjoin_real (-1) (Or.inr rfl)
        exact hjr.trans hj.symm
    · push Not at hu
      have hun : u ^ n = 1 := sub_eq_zero.mp hu
      have hv0 : v = 0 := eq_zero_of_pow_eq_zero (by change v ^ 2 = u ^ n - 1 at hp; rwa [hu] at hp)
      subst hv0
      obtain ⟨hj_mid⟩ : Nonempty (JoinedIn A (1, 0) ((2 : ℂ) * u, (s2 : ℂ))) := by
        have h2uA : ((2 : ℂ) * u, (s2 : ℂ)) ∈ A := by
          change (s2 : ℂ) ^ 2 = ((2 : ℂ) * u) ^ n - 1
          rw [mul_pow, hun, mul_one, ← Complex.ofReal_pow, Real.sq_sqrt h2pos]; push_cast; ring
        have h2uF : (2 : ℂ) * u ∉ F := by
          simp only [F, Set.mem_ofPred_eq, mul_pow, hun, mul_one]; exact h2F
        obtain ⟨v₁, hv₁A, hj⟩ := hlift _ _ h2uA h2uF
        have hv1sq : v₁ ^ 2 = ((s2 : ℂ)) ^ 2 := by
          rw [hv₁A, ← Complex.ofReal_pow, Real.sq_sqrt h2pos]; push_cast; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv1sq with rfl | rfl
        · have hjr : JoinedIn A (1, 0) (2, (s2 : ℂ)) := by simpa using hjoin_real 1 (Or.inl rfl)
          exact ⟨hjr.trans hj.symm⟩
        · have hjr : JoinedIn A (1, 0) (2, -(s2 : ℂ)) := by simpa using hjoin_real (-1) (Or.inr rfl)
          exact ⟨hjr.trans hj.symm⟩
      let γ : unitInterval → ℂ × ℂ := fun t =>
        (((1 + (1 - (t : ℝ)) : ℝ) : ℂ) * u, (Real.sqrt ((1 + (1 - (t : ℝ))) ^ n - 1) : ℂ))
      have hj_end : JoinedIn A ((2 : ℂ) * u, (s2 : ℂ)) (u, 0) :=
        ⟨{ toFun := γ
           continuous_toFun := Continuous.prodMk (by fun_prop)
             (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop)))
           source' := by norm_num [γ, s2]
           target' := by simp [γ, one_pow] }, fun t => by
          have ht : (1 : ℝ) ≤ (1 + (1 - (t : ℝ))) ^ n := one_le_pow₀ (by linarith [t.2.2])
          change ((Real.sqrt ((1 + (1 - (t : ℝ))) ^ n - 1) : ℂ)) ^ 2 = (((1 + (1 - (t : ℝ)) : ℝ) : ℂ) * u) ^ n - 1
          rw [mul_pow, hun, mul_one, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
          push_cast; ring⟩
      exact hj_mid.trans hj_end
  have hpc : IsPathConnected A := ⟨(1, 0), by simp [A, one_pow], fun {p} hp => hjoin_all p hp⟩
  exact hpc.isConnected.isPreconnected

/-! ### Section 2. The genus-2 bielliptic curve `Σ₂`, elliptic curve `E`, and duplication `[2]_E` -/

def IsSigmaVec (x : Fin 5 → ℂ) : Prop :=
  x 0 * x 2 - x 1 ^ 2 = 0 ∧
  x 1 * x 3 - x 2 ^ 2 = 0 ∧
  x 0 * x 3 - x 1 * x 2 = 0 ∧
  x 4 ^ 2 - x 0 ^ 2 + x 3 ^ 2 = 0

def IsEllVec (y : Fin 3 → ℂ) : Prop :=
  y 1 ^ 2 * y 2 - y 0 ^ 3 + y 2 ^ 3 = 0

lemma isSigmaVec_smul {x : Fin 5 → ℂ} (hx : IsSigmaVec x) (c : ℂ) : IsSigmaVec (c • x) := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
  · linear_combination c ^ 2 * h1
  · linear_combination c ^ 2 * h2
  · linear_combination c ^ 2 * h3
  · linear_combination c ^ 2 * h4

lemma isEllVec_smul {y : Fin 3 → ℂ} (hy : IsEllVec y) (c : ℂ) : IsEllVec (c • y) := by
  simp only [IsEllVec, Pi.smul_apply, smul_eq_mul] at hy ⊢
  linear_combination c ^ 3 * hy

lemma isSigmaVec_chart3 {x : Fin 5 → ℂ} (h3 : x 3 = 1) :
    IsSigmaVec x ↔ x 0 = x 2 ^ 3 ∧ x 1 = x 2 ^ 2 ∧ x 4 ^ 2 = x 2 ^ 6 - 1 := by
  constructor
  · rintro ⟨_, h2, h3', h4⟩
    have hx1 : x 1 = x 2 ^ 2 := by rw [h3] at h2; linear_combination h2
    have hx0 : x 0 = x 2 ^ 3 := by rw [h3, hx1] at h3'; linear_combination h3'
    refine ⟨hx0, hx1, ?_⟩
    rw [hx0, h3] at h4; linear_combination h4
  · rintro ⟨hx0, hx1, hx4⟩
    refine ⟨by rw [hx0, hx1]; ring, by rw [hx1, h3]; ring, by rw [hx0, hx1, h3]; ring, by rw [hx0, h3]; linear_combination hx4⟩

lemma isSigmaVec_chart0 {x : Fin 5 → ℂ} (h0 : x 0 = 1) :
    IsSigmaVec x ↔ x 2 = x 1 ^ 2 ∧ x 3 = x 1 ^ 3 ∧ x 4 ^ 2 = 1 - x 1 ^ 6 := by
  constructor
  · rintro ⟨h1, _, h3, h4⟩
    have hx2 : x 2 = x 1 ^ 2 := by rw [h0] at h1; linear_combination h1
    have hx3 : x 3 = x 1 ^ 3 := by rw [h0, hx2] at h3; linear_combination h3
    refine ⟨hx2, hx3, ?_⟩
    rw [h0, hx3] at h4; linear_combination h4
  · rintro ⟨hx2, hx3, hx4⟩
    refine ⟨by rw [h0, hx2]; ring, by rw [hx2, hx3]; ring, by rw [h0, hx2, hx3]; ring, by rw [h0, hx3]; linear_combination hx4⟩

lemma isSigmaVec_x3_zero {x : Fin 5 → ℂ} (hx : IsSigmaVec x) (hne : x ≠ 0) (h3 : x 3 = 0) :
    x 0 ≠ 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 4 = x 0 ∨ x 4 = -x 0) := by
  rcases hx with ⟨h1, h2, _, h4⟩
  have hx2 : x 2 = 0 := eq_zero_of_pow_eq_zero (by rw [h3] at h2; linear_combination -h2 : x 2 ^ 2 = 0)
  have hx1 : x 1 = 0 := eq_zero_of_pow_eq_zero (by rw [hx2] at h1; linear_combination -h1 : x 1 ^ 2 = 0)
  have hx4 : x 4 ^ 2 = x 0 ^ 2 := by rw [h3] at h4; linear_combination h4
  have hx0 : x 0 ≠ 0 := by
    intro h0
    have h40 : x 4 = 0 := eq_zero_of_pow_eq_zero (by rw [h0, zero_pow two_ne_zero] at hx4; exact hx4)
    apply hne; ext k; fin_cases k <;> assumption
  exact ⟨hx0, hx1, hx2, sq_eq_sq_iff_eq_or_eq_neg.mp hx4⟩

lemma isSigmaVec_cover {x : Fin 5 → ℂ} (hx : IsSigmaVec x) (hne : x ≠ 0) :
    x 3 ≠ 0 ∨ x 0 ≠ 0 := by
  by_cases h3 : x 3 ≠ 0
  · exact Or.inl h3
  · push Not at h3; exact Or.inr (isSigmaVec_x3_zero hx hne h3).1

lemma isEllVec_y2_zero {y : Fin 3 → ℂ} (hy : IsEllVec y) (hne : y ≠ 0) (h2 : y 2 = 0) :
    y 0 = 0 ∧ y 1 ≠ 0 := by
  have hy0 : y 0 = 0 := eq_zero_of_pow_eq_zero (show y 0 ^ 3 = 0 by simp only [IsEllVec, h2] at hy; linear_combination -hy)
  refine ⟨hy0, fun h1 => hne (by ext k; fin_cases k <;> assumption)⟩

lemma isEllVec_cover {y : Fin 3 → ℂ} (hy : IsEllVec y) (hne : y ≠ 0) :
    y 2 ≠ 0 ∨ y 1 ≠ 0 := by
  by_cases h2 : y 2 ≠ 0
  · exact Or.inl h2
  · push Not at h2; exact Or.inr (isEllVec_y2_zero hy hne h2).2

def sigVec (u v : ℂ) : Fin 5 → ℂ := ![u ^ 3, u ^ 2, u, 1, v]

lemma sigVec_ne_zero (u v : ℂ) : sigVec u v ≠ 0 := fun h => by
  have := congr_fun h 3; simp [sigVec] at this

lemma isSigmaVec_sigVec {u v : ℂ} (h : v ^ 2 = u ^ 6 - 1) : IsSigmaVec (sigVec u v) :=
  (isSigmaVec_chart3 (by simp [sigVec])).mpr ⟨by simp [sigVec], by simp [sigVec], by simpa [sigVec]⟩

def sigInfVec (t w : ℂ) : Fin 5 → ℂ := ![1, t, t ^ 2, t ^ 3, w]

lemma sigInfVec_ne_zero (t w : ℂ) : sigInfVec t w ≠ 0 := fun h => by
  have := congr_fun h 0; simp [sigInfVec] at this

lemma isSigmaVec_sigInfVec {t w : ℂ} (h : w ^ 2 = 1 - t ^ 6) : IsSigmaVec (sigInfVec t w) :=
  (isSigmaVec_chart0 (by simp [sigInfVec])).mpr
    ⟨by simp [sigInfVec], by simp [sigInfVec], by simpa [sigInfVec]⟩

def SigmaSet : Set (ProjSpace 4) := {p | IsSigmaVec p.rep}
def EllSet : Set (ProjSpace 2) := {p | IsEllVec p.rep}

lemma mem_SigmaSet_mk {x : Fin 5 → ℂ} (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ SigmaSet ↔ IsSigmaVec x := by
  obtain ⟨c, hc⟩ := rep_eq_unit_smul hx
  refine ⟨fun h => ?_, fun h => by simpa only [SigmaSet, Set.mem_ofPred_eq, hc] using isSigmaVec_smul h c⟩
  have := isSigmaVec_smul h ((c⁻¹ : ℂˣ) : ℂ)
  simpa [hc, inv_smul_smul] using this

lemma mem_EllSet_mk {y : Fin 3 → ℂ} (hy : y ≠ 0) :
    Projectivization.mk ℂ y hy ∈ EllSet ↔ IsEllVec y := by
  obtain ⟨c, hc⟩ := rep_eq_unit_smul hy
  refine ⟨fun h => ?_, fun h => by simpa only [EllSet, Set.mem_ofPred_eq, hc] using isEllVec_smul h c⟩
  have := isEllVec_smul h ((c⁻¹ : ℂˣ) : ℂ)
  simpa [hc, inv_smul_smul] using this

lemma isConnected_SigmaSet : IsConnected SigmaSet := by
  let A : Set (ℂ × ℂ) := {q | q.2 ^ 2 = q.1 ^ 6 - 1}
  have hA : IsConnected A := isConnected_doubleCover (by norm_num)
  let φ : ℂ × ℂ → ProjSpace 4 := fun q =>
    Projectivization.mk ℂ (sigVec q.1 q.2) (sigVec_ne_zero q.1 q.2)
  have hφ : Continuous φ :=
    continuous_projMk _ (continuous_pi fun k => by fin_cases k <;> simp [sigVec] <;> fun_prop) _
  have himg_sub : φ '' A ⊆ SigmaSet := by
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    exact (mem_SigmaSet_mk _).mpr (isSigmaVec_sigVec huv)
  have hsub_cl : SigmaSet ⊆ closure (φ '' A) := by
    intro p hp
    by_cases h3 : p.rep 3 ≠ 0
    · apply subset_closure
      let x := (p.rep 3)⁻¹ • p.rep
      have hx : IsSigmaVec x := isSigmaVec_smul hp _
      have hx3 : x 3 = 1 := inv_mul_cancel₀ h3
      obtain ⟨hx0, hx1, hx4⟩ := (isSigmaVec_chart3 hx3).mp hx
      refine ⟨(x 2, x 4), hx4, ?_⟩
      simp only [φ]
      rw [← Projectivization.mk_rep p]
      exact projMk_eq_of_smul _ _ (inv_ne_zero h3) (by ext k; fin_cases k <;> simp [sigVec, x, hx0, hx1, hx3])
    · push Not at h3
      obtain ⟨h0, h1, h2, h4⟩ := isSigmaVec_x3_zero hp p.rep_nonzero h3
      let sgn : ℂ := if p.rep 4 = p.rep 0 then 1 else -1
      have hsgn : sgn = 1 ∨ sgn = -1 := by
        by_cases h : p.rep 4 = p.rep 0 <;> simp [sgn, h]
      have hp_eq : p = Projectivization.mk ℂ (sigInfVec 0 sgn) (sigInfVec_ne_zero 0 sgn) := by
        rw [← Projectivization.mk_rep p]
        refine projMk_eq_of_smul _ _ h0 ?_
        ext k; fin_cases k <;> simp [sigInfVec, h1, h2, h3]
        rcases h4 with he | he
        · simp [sgn, he]
        · by_cases he' : p.rep 4 = p.rep 0 <;> simp [sgn, he', he]
      rw [hp_eq]
      let r : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
      let w : ℕ → ℂ := fun n => sgn * (Real.sqrt (1 - (r n) ^ 6) : ℂ)
      let seq : ℕ → Fin 5 → ℂ := fun n => sigInfVec (r n : ℂ) (w n)
      refine projMk_mem_closure_of_tendsto (seq := seq) (fun n => sigInfVec_ne_zero _ _) (sigInfVec_ne_zero 0 sgn) (fun n => ?_) ?_
      · have hrpos : 0 < r n := inv_pos.mpr (by positivity)
        have hrlt : r n < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hr6 : (r n) ^ 6 ≤ 1 := pow_le_one₀ hrpos.le hrlt.le
        have hrne : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with hs | hs <;> (rw [hs]; norm_num)
        refine ⟨((r n : ℂ)⁻¹, w n / (r n : ℂ) ^ 3), ?_, ?_⟩
        · show (w n / (r n : ℂ) ^ 3) ^ 2 = ((r n : ℂ)⁻¹) ^ 6 - 1
          have hws : (w n) ^ 2 = 1 - (r n : ℂ) ^ 6 := by
            simp only [w, mul_pow, hs2, one_mul, ← Complex.ofReal_pow,
              Real.sq_sqrt (sub_nonneg.mpr hr6), Complex.ofReal_sub, Complex.ofReal_one]
          rw [div_pow, hws]; field_simp [hrne]
        · exact projMk_eq_of_smul _ _ (inv_ne_zero (pow_ne_zero 3 hrne))
            (by ext k; fin_cases k <;> simp [sigVec, seq, sigInfVec, field])
      · have hrt : Filter.Tendsto r Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have hwt : Filter.Tendsto w Filter.atTop (nhds sgn) := by
          have hsub : Filter.Tendsto (fun n => (1 : ℝ) - (r n) ^ 6) Filter.atTop (nhds (1 - 0 ^ 6)) :=
            tendsto_const_nhds.sub (hrt.pow 6)
          have h1 : Filter.Tendsto (fun n => Real.sqrt (1 - (r n) ^ 6)) Filter.atTop (nhds 1) := by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp (by simpa using hsub)
          have h1c : Filter.Tendsto (fun n => ((Real.sqrt (1 - (r n) ^ 6) : ℝ) : ℂ)) Filter.atTop (nhds 1) := by
            simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
          simpa [w] using h1c.const_mul sgn
        have hrc : Filter.Tendsto (fun n => (r n : ℂ)) Filter.atTop (nhds 0) :=
          (Complex.continuous_ofReal.tendsto 0).comp hrt
        have hst : Filter.Tendsto seq Filter.atTop (nhds (sigInfVec 0 sgn)) := by
          rw [tendsto_pi_nhds]; intro k; fin_cases k
          · simp [seq, sigInfVec]
          · simpa [seq, sigInfVec] using hrc
          · simpa [seq, sigInfVec] using
              hrc.pow 2
          · simpa [seq, sigInfVec] using
              hrc.pow 3
          · simpa [seq, sigInfVec] using hwt
        exact hst
  exact (hA.image φ hφ.continuousOn).closure.isPreconnected |> fun _ =>
    ⟨(hA.image φ hφ.continuousOn).nonempty.mono himg_sub,
      (hA.image φ hφ.continuousOn).isPreconnected.subset_closure himg_sub hsub_cl⟩

def piVec (x : Fin 5 → ℂ) : Fin 3 → ℂ := ![x 1, x 4, x 3]

lemma piVec_smul (c : ℂ) (x : Fin 5 → ℂ) : piVec (c • x) = c • piVec x := by
  ext k; fin_cases k <;> simp [piVec]

lemma piVec_ell {x : Fin 5 → ℂ} (hx : IsSigmaVec x) : IsEllVec (piVec x) := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  simp only [IsEllVec, piVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination x 3 * h4 + x 0 * h3 + x 1 * h1

lemma piVec_ne_zero {x : Fin 5 → ℂ} (hx : IsSigmaVec x) (hne : x ≠ 0) : piVec x ≠ 0 := by
  intro h
  have h3 : x 3 = 0 := by simpa [piVec] using congr_fun h 2
  have h4 : x 4 = 0 := by simpa [piVec] using congr_fun h 1
  obtain ⟨h0, _, _, h40⟩ := isSigmaVec_x3_zero hx hne h3
  have h0sq : x 0 ^ 2 = 0 := by have := hx.2.2.2; rw [h4, h3] at this; linear_combination -this
  exact h0 (eq_zero_of_pow_eq_zero h0sq)

lemma isConnected_EllSet : IsConnected EllSet := by
  let A : Set (ℂ × ℂ) := {q | q.2 ^ 2 = q.1 ^ 3 - 1}
  have hA : IsConnected A := isConnected_doubleCover (by norm_num)
  let φ : ℂ × ℂ → ProjSpace 2 := fun q =>
    Projectivization.mk ℂ ![q.1, q.2, 1] (fun h => by have := congr_fun h 2; simp at this)
  have hφ : Continuous φ :=
    continuous_projMk _ (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop) _
  have himg_sub : φ '' A ⊆ EllSet := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_EllSet_mk]; simp only [IsEllVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; change b ^ 2 = a ^ 3 - 1 at hab; linear_combination hab
  have hsub_cl : EllSet ⊆ closure (φ '' A) := by
    intro p hp
    by_cases h2 : p.rep 2 ≠ 0
    · apply subset_closure
      refine ⟨(p.rep 0 / p.rep 2, p.rep 1 / p.rep 2), ?_, ?_⟩
      · have := isEllVec_smul hp (p.rep 2)⁻¹
        simp only [IsEllVec, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h2] at this
        simp only [A, Set.mem_ofPred_eq, div_eq_inv_mul]; linear_combination this
      · rw [← Projectivization.mk_rep p]
        exact projMk_eq_of_smul _ _ (inv_ne_zero h2)
          (by ext k; fin_cases k <;> simp [div_eq_inv_mul, inv_mul_cancel₀ h2])
    · push Not at h2
      obtain ⟨h0, h1⟩ := isEllVec_y2_zero hp p.rep_nonzero h2
      have hp_eq : p = Projectivization.mk ℂ ![0, 1, 0] (by simp) := by
        rw [← Projectivization.mk_rep p]
        exact projMk_eq_of_smul _ _ h1 (by ext k; fin_cases k <;> simp [h0, h2])
      rw [hp_eq]
      let r : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
      let w : ℕ → ℂ := fun n => (Real.sqrt (1 - (r n) ^ 6) : ℂ)
      let seq : ℕ → Fin 3 → ℂ := fun n => ![(r n : ℂ), w n, (r n : ℂ) ^ 3]
      have hne : ∀ n, seq n ≠ 0 := fun n h => by
        have hrpos : 0 < r n := inv_pos.mpr (by positivity)
        have := congr_fun h 0; simp [seq, hrpos.ne'] at this
      refine projMk_mem_closure_of_tendsto hne (by simp) (fun n => ?_) ?_
      · have hrpos : 0 < r n := inv_pos.mpr (by positivity)
        have hrlt : r n < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hr6 : (r n) ^ 6 ≤ 1 := pow_le_one₀ hrpos.le hrlt.le
        have hrne : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
        refine ⟨((r n : ℂ)⁻¹ ^ 2, w n / (r n : ℂ) ^ 3), ?_, ?_⟩
        · simp only [A, Set.mem_ofPred_eq, w, div_pow, ← Complex.ofReal_pow,
            Real.sq_sqrt (sub_nonneg.mpr hr6)]
          push_cast; field_simp [hrne]
        · exact projMk_eq_of_smul _ _ (inv_ne_zero (pow_ne_zero 3 hrne))
            (by ext k; fin_cases k <;> simp [seq, field])
      · have hrt : Filter.Tendsto r Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have hwt : Filter.Tendsto w Filter.atTop (nhds 1) := by
          have h1' : Filter.Tendsto (fun n => Real.sqrt (1 - (r n) ^ 6)) Filter.atTop (nhds 1) := by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp
              (by simpa using tendsto_const_nhds.sub (hrt.pow 6))
          simpa [w, Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1'
        have hrc : Filter.Tendsto (fun n => (r n : ℂ)) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hrt
        have hst : Filter.Tendsto seq Filter.atTop (nhds (![0, 1, 0] : Fin 3 → ℂ)) := by
          rw [tendsto_pi_nhds]; intro k; fin_cases k
          · exact hrc
          · exact hwt
          · simpa [seq] using hrc.pow 3
        exact hst
  exact ⟨(hA.image φ hφ.continuousOn).nonempty.mono himg_sub,
    (hA.image φ hφ.continuousOn).isPreconnected.subset_closure himg_sub hsub_cl⟩

/-- Global degree-4 everywhere-nonvanishing duplication morphism `[2]_E` on `E : Y²Z = X³ - Z³`. -/
def dupVec (y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![2 * y 0 * y 1 * (y 1 ^ 2 + 9 * y 2 ^ 2),
    y 1 ^ 4 - 18 * y 1 ^ 2 * y 2 ^ 2 - 27 * y 2 ^ 4,
    8 * y 1 ^ 3 * y 2]

lemma dupVec_smul (c : ℂ) (y : Fin 3 → ℂ) : dupVec (c • y) = c ^ 4 • dupVec y := by
  ext k; fin_cases k <;> simp [dupVec] <;> ring

lemma dupVec_ell {y : Fin 3 → ℂ} (hy : IsEllVec y) : IsEllVec (dupVec y) := by
  simp only [IsEllVec, dupVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy ⊢
  linear_combination 8 * y 1 ^ 3 * (y 1 ^ 2 + 9 * y 2 ^ 2) ^ 3 * hy

lemma dupVec_ne_zero {y : Fin 3 → ℂ} (hy : IsEllVec y) (hne : y ≠ 0) : dupVec y ≠ 0 := by
  intro h
  have h1 : y 1 ^ 4 - 18 * y 1 ^ 2 * y 2 ^ 2 - 27 * y 2 ^ 4 = 0 := by
    simpa [dupVec] using congr_fun h 1
  have h2 : 8 * y 1 ^ 3 * y 2 = 0 := by simpa [dupVec] using congr_fun h 2
  have hmul : y 1 = 0 ∨ y 2 = 0 := by
    rcases mul_eq_zero.mp h2 with h2' | hy2
    · rcases mul_eq_zero.mp h2' with h8 | hy1
      · norm_num at h8
      · exact Or.inl (eq_zero_of_pow_eq_zero hy1)
    · exact Or.inr hy2
  rcases hmul with hy1 | hy2
  · have hy2 : y 2 = 0 := eq_zero_of_pow_eq_zero (show y 2 ^ 4 = 0 by rw [hy1] at h1; linear_combination -h1 / 27)
    have hy0 : y 0 = 0 := eq_zero_of_pow_eq_zero (show y 0 ^ 3 = 0 by simp only [IsEllVec, hy1, hy2] at hy; linear_combination -hy)
    exact hne (by ext k; fin_cases k <;> assumption)
  · have hy1 : y 1 = 0 := eq_zero_of_pow_eq_zero (show y 1 ^ 4 = 0 by rw [hy2] at h1; linear_combination h1)
    have hy0 : y 0 = 0 := eq_zero_of_pow_eq_zero (show y 0 ^ 3 = 0 by simp only [IsEllVec, hy1, hy2] at hy; linear_combination -hy)
    exact hne (by ext k; fin_cases k <;> assumption)

def iterDup (m : ℕ) : (Fin 3 → ℂ) → (Fin 3 → ℂ) := dupVec^[m]

lemma iterDup_zero (y : Fin 3 → ℂ) : iterDup 0 y = y := rfl
lemma iterDup_succ (m : ℕ) (y : Fin 3 → ℂ) : iterDup (m + 1) y = dupVec (iterDup m y) :=
  Function.iterate_succ_apply' dupVec m y

lemma iterDup_smul (m : ℕ) (c : ℂ) (y : Fin 3 → ℂ) :
    iterDup m (c • y) = c ^ (4 ^ m) • iterDup m y := by
  induction m with
  | zero => simp [iterDup]
  | succ m ih =>
    rw [iterDup_succ, ih, dupVec_smul, ← pow_mul, ← pow_succ, ← iterDup_succ]

lemma iterDup_ell (m : ℕ) {y : Fin 3 → ℂ} (hy : IsEllVec y) : IsEllVec (iterDup m y) := by
  induction m with
  | zero => exact hy
  | succ m ih => rw [iterDup_succ]; exact dupVec_ell ih

lemma iterDup_ne_zero (m : ℕ) {y : Fin 3 → ℂ} (hy : IsEllVec y) (hne : y ≠ 0) :
    iterDup m y ≠ 0 := by
  induction m with
  | zero => exact hne
  | succ m ih => rw [iterDup_succ]; exact dupVec_ne_zero (iterDup_ell m hy) ih

lemma iterDup_ram (m : ℕ) {v : ℂ} (hv : v ^ 2 = -1) :
    ∃ c : ℂ, c ≠ 0 ∧ iterDup m ![0, v, 1] = c • ![0, (-1) ^ m * v, 1] := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp [iterDup]⟩
  | succ m ih =>
    obtain ⟨c, hc, heq⟩ := ih
    let v' : ℂ := (-1) ^ m * v
    have hv' : v' ^ 2 = -1 := by
      have hm1 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; simp
      calc v' ^ 2 = ((-1 : ℂ) ^ m) ^ 2 * v ^ 2 := by ring
        _ = -1 := by rw [hm1, hv, one_mul]
    have hv'ne : v' ≠ 0 := fun h0 => by simp [h0] at hv'
    refine ⟨c ^ 4 * (-8 * v'), mul_ne_zero (pow_ne_zero 4 hc) (mul_ne_zero (by norm_num) hv'ne), ?_⟩
    rw [iterDup_succ, heq, dupVec_smul]
    ext k; fin_cases k <;>
      simp only [dupVec, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · ring
    · change c ^ 4 * (v' ^ 4 - 18 * v' ^ 2 * 1 ^ 2 - 27 * 1 ^ 4) =
        c ^ 4 * (-8 * v') * ((-1) ^ (m + 1) * v)
      have hv4 : v' ^ 4 = 1 := by calc v' ^ 4 = (v' ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hv']; norm_num
      have hvv : v' * ((-1) ^ (m + 1) * v) = 1 := by
        calc v' * ((-1) ^ (m + 1) * v) = -v' ^ 2 := by simp only [v', pow_succ]; ring
          _ = 1 := by rw [hv']; norm_num
      calc c ^ 4 * (v' ^ 4 - 18 * v' ^ 2 * 1 ^ 2 - 27 * 1 ^ 4)
          = c ^ 4 * (-8) := by rw [hv4, hv']; ring
        _ = c ^ 4 * (-8 * (v' * ((-1) ^ (m + 1) * v))) := by rw [hvv, mul_one]
        _ = c ^ 4 * (-8 * v') * ((-1) ^ (m + 1) * v) := by ring
    · change c ^ 4 * (8 * v' ^ 3 * 1) = c ^ 4 * (-8 * v') * 1
      have hv3 : v' ^ 3 = -v' := by calc v' ^ 3 = v' ^ 2 * v' := by ring
        _ = -v' := by rw [hv']; ring
      rw [hv3]; ring

lemma differentiable_dupVec : Differentiable ℂ dupVec :=
  differentiable_pi.mpr fun k => by fin_cases k <;> simp [dupVec] <;> fun_prop

lemma differentiable_iterDup (m : ℕ) : Differentiable ℂ (iterDup m) := by
  induction m with
  | zero => exact differentiable_id
  | succ m ih =>
    have : iterDup (m + 1) = dupVec ∘ iterDup m := funext (iterDup_succ m)
    rw [this]; exact differentiable_dupVec.comp ih

lemma differentiable_piVec : Differentiable ℂ piVec :=
  differentiable_pi.mpr fun k => by fin_cases k <;> simp [piVec] <;> fun_prop

/-! ### Vector fields and projective normalization calculus on `Σ₂` and `E` -/

def sigChart : Bool → Fin 5
  | false => 3
  | true => 0

def ellChart : Bool → Fin 3
  | false => 2
  | true => 1

def p1Chart : Bool → Fin 2
  | false => 0
  | true => 1

noncomputable def sigVF : Bool → (Fin 5 → ℂ) → (Fin 5 → ℂ)
  | false, x => (1 / 2 : ℂ) • ![3 * x 2 ^ 2 * x 4, 2 * x 2 * x 4, x 4, 0, 3 * x 2 ^ 5]
  | true, x => (1 / 2 : ℂ) • ![0, -x 4, -2 * x 1 * x 4, -3 * x 1 ^ 2 * x 4, 3 * x 1 ^ 5]

def sigFactor : Bool → (Fin 5 → ℂ) → ℂ
  | false, x => x 2
  | true, _ => 1

noncomputable def ellVF : Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  | false, y => ![y 1, (3 / 2 : ℂ) * y 0 ^ 2, 0]
  | true, y => ![-(1 + 3 * y 2 ^ 2) / 2, 0, -(3 / 2 : ℂ) * y 0 ^ 2]

lemma sigVF_chart (a : Bool) (x : Fin 5 → ℂ) : sigVF a x (sigChart a) = 0 := by
  cases a <;> simp [sigVF, sigChart]

lemma ellVF_chart (b : Bool) (y : Fin 3 → ℂ) : ellVF b y (ellChart b) = 0 := by
  cases b <;> simp [ellVF, ellChart]

lemma sigVF_ne_zero (a : Bool) {x : Fin 5 → ℂ} (hx : IsSigmaVec x) (h1 : x (sigChart a) = 1) :
    sigVF a x ≠ 0 := by
  cases a
  · obtain ⟨_, _, h4⟩ := (isSigmaVec_chart3 h1).mp hx
    intro h
    have hv : x 4 = 0 := by simpa [sigVF] using congr_fun h 2
    have hu : x 2 = 0 := eq_zero_of_pow_eq_zero (n := 5) (by have := congr_fun h 4; simp only [sigVF, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Pi.zero_apply] at this; linear_combination (2 / 3 : ℂ) * this)
    simp [hv, hu] at h4
  · obtain ⟨_, _, h4⟩ := (isSigmaVec_chart0 h1).mp hx
    intro h
    have hw : x 4 = 0 := by simpa [sigVF] using congr_fun h 1
    have ht : x 1 = 0 := eq_zero_of_pow_eq_zero (n := 5) (by have := congr_fun h 4; simp only [sigVF, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Pi.zero_apply] at this; linear_combination (2 / 3 : ℂ) * this)
    simp [hw, ht] at h4

lemma ellVF_ne_zero (b : Bool) {y : Fin 3 → ℂ} (hy : IsEllVec y) (h1 : y (ellChart b) = 1) :
    ellVF b y ≠ 0 := by
  cases b
  · simp only [ellChart] at h1
    intro h
    have hy1 : y 1 = 0 := by simpa [ellVF] using congr_fun h 0
    have hy0 : y 0 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by have := congr_fun h 1; simp only [ellVF, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at this; linear_combination (2 / 3 : ℂ) * this)
    simp [IsEllVec, h1, hy0, hy1] at hy
  · simp only [ellChart] at h1
    intro h
    have hz : 1 + 3 * y 2 ^ 2 = 0 := by
      have := congr_fun h 0; simp only [ellVF, Matrix.cons_val_zero, Pi.zero_apply] at this
      linear_combination -2 * this
    have hx : y 0 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by have := congr_fun h 2; simp only [ellVF, Matrix.cons_val, Pi.zero_apply] at this; linear_combination -(2 / 3 : ℂ) * this)
    simp only [IsEllVec, h1, hx] at hy
    have : (2 : ℂ) * y 2 = 0 := by linear_combination 3 * hy - y 2 * hz
    have hy2 : y 2 = 0 := by simpa using this
    simp [hy2] at hz

/-- Projective normalization `v ↦ v / v i` and its directional derivative `(dv * v i - v * dv i) / (v i)^2`. -/
noncomputable def projNorm {n : ℕ} (i : Fin n) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun r => v r / v i

noncomputable def projDNorm {n : ℕ} (i : Fin n) (v dv : Fin n → ℂ) : Fin n → ℂ :=
  fun r => (dv r * v i - v r * dv i) / v i ^ 2

lemma hasDerivAt_projNorm {n : ℕ} (i : Fin n) {γ : ℂ → Fin n → ℂ} {dv : Fin n → ℂ} {z₀ : ℂ}
    (hd : HasDerivAt γ dv z₀) (hi : γ z₀ i ≠ 0) :
    HasDerivAt (fun z => projNorm i (γ z)) (projDNorm i (γ z₀) dv) z₀ :=
  hasDerivAt_pi.mpr fun r => ((hasDerivAt_pi.mp hd) r).div ((hasDerivAt_pi.mp hd) i) hi

lemma projNorm_eq_smul {n : ℕ} (i : Fin n) (v : Fin n → ℂ) :
    projNorm i v = (v i)⁻¹ • v := by ext r; simp [projNorm, div_eq_inv_mul, mul_comm]

lemma isSigmaVec_projNorm (i : Fin 5) {x : Fin 5 → ℂ} (hx : IsSigmaVec x) :
    IsSigmaVec (projNorm i x) := projNorm_eq_smul i x ▸ isSigmaVec_smul hx _

lemma isEllVec_projNorm (i : Fin 3) {y : Fin 3 → ℂ} (hy : IsEllVec y) :
    IsEllVec (projNorm i y) := projNorm_eq_smul i y ▸ isEllVec_smul hy _

lemma projNorm_one {n : ℕ} (i : Fin n) {v : Fin n → ℂ} (h1 : v i = 1) :
    projNorm i v = v := by ext r; simp [projNorm, h1]

lemma projDNorm_self {n : ℕ} (i : Fin n) {v dv : Fin n → ℂ} (h1 : v i = 1) (hd : dv i = 0) :
    projDNorm i v dv = dv := by
  ext r; simp [projDNorm, h1, hd]

lemma projDNorm_smul_vec {n : ℕ} (i : Fin n) {v dv : Fin n → ℂ} {c dc : ℂ}
    (hc : c ≠ 0) (hi : v i ≠ 0) :
    projDNorm i (c • v) (c • dv + dc • v) = projDNorm i v dv := by
  ext r; simp only [projDNorm, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  field_simp; ring

lemma projDNorm_trans {n : ℕ} (i j : Fin n) {v dv : Fin n → ℂ} (hi : v i ≠ 0) (hj : v j ≠ 0) :
    projDNorm j (projNorm i v) (projDNorm i v dv) = projDNorm j v dv := by
  ext r; simp only [projDNorm, projNorm]
  have hji : v j / v i ≠ 0 := div_ne_zero hj hi
  field_simp; ring

lemma sigVF_trans (a₁ a₂ : Bool) {x : Fin 5 → ℂ} (hx : IsSigmaVec x)
    (h1 : x (sigChart a₁) = 1) (h2 : x (sigChart a₂) ≠ 0) :
    ∃ c : ℂ, c = (if a₁ = a₂ then 1 else if a₁ = false then x 2 else x 1) ∧ c ≠ 0 ∧
      projDNorm (sigChart a₂) x (sigVF a₁ x) = c • sigVF a₂ (projNorm (sigChart a₂) x) ∧
      sigFactor a₁ x = c * sigFactor a₂ (projNorm (sigChart a₂) x) := by
  cases a₁ <;> cases a₂
  · refine ⟨1, rfl, one_ne_zero, ?_, by rw [projNorm_one _ h1]; simp [sigFactor]⟩
    rw [projNorm_one _ h1, one_smul]; exact projDNorm_self (sigChart false) h1 (sigVF_chart false x)
  · simp only [sigChart] at h1 h2
    obtain ⟨hx0, hx1, hx4⟩ := (isSigmaVec_chart3 h1).mp hx
    have hu : x 2 ≠ 0 := fun h0 => h2 (by simp [hx0, h0])
    refine ⟨x 2, rfl, hu, ?_, by simp [sigFactor]⟩
    ext r; fin_cases r <;>
      simp only [projDNorm, projNorm, sigChart, sigVF, Pi.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, h1]
    · ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; linear_combination -hx4
  · simp only [sigChart] at h1 h2
    obtain ⟨hx2, hx3, hx4⟩ := (isSigmaVec_chart0 h1).mp hx
    have ht : x 1 ≠ 0 := fun h0 => h2 (by simp [hx3, h0])
    refine ⟨x 1, rfl, ht, ?_, ?_⟩
    · ext r; fin_cases r <;>
        simp only [projDNorm, projNorm, sigChart, sigVF, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, hx2, hx3]
      · field_simp; ring
      · field_simp; ring
      · field_simp; ring
      · ring
      · field_simp; linear_combination hx4
    · simp only [sigFactor, projNorm, sigChart, hx2, hx3]; field_simp
  · refine ⟨1, rfl, one_ne_zero, ?_, by simp [sigFactor]⟩
    rw [projNorm_one _ h1, one_smul]; exact projDNorm_self (sigChart true) h1 (sigVF_chart true x)

lemma ellVF_trans (b₁ b₂ : Bool) {y : Fin 3 → ℂ} (hy : IsEllVec y)
    (h1 : y (ellChart b₁) = 1) (h2 : y (ellChart b₂) ≠ 0) :
    projDNorm (ellChart b₂) y (ellVF b₁ y) = ellVF b₂ (projNorm (ellChart b₂) y) := by
  cases b₁ <;> cases b₂
  · rw [projNorm_one _ h1]; exact projDNorm_self (ellChart false) h1 (ellVF_chart false y)
  · simp only [ellChart] at h1 h2
    simp only [IsEllVec, h1] at hy
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, ellVF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, h1]
    · field_simp; linear_combination 3 * hy
    · ring
    · field_simp; ring
  · simp only [ellChart] at h1 h2
    simp only [IsEllVec, h1] at hy
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, ellVF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, h1]
    · field_simp; linear_combination -3 * hy
    · field_simp; ring
    · ring
  · rw [projNorm_one _ h1]; exact projDNorm_self (ellChart true) h1 (ellVF_chart true y)

def dDupVec (y dy : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![2 * dy 0 * y 1 * (y 1 ^ 2 + 9 * y 2 ^ 2) + 2 * y 0 * dy 1 * (y 1 ^ 2 + 9 * y 2 ^ 2) +
      2 * y 0 * y 1 * (2 * y 1 * dy 1 + 18 * y 2 * dy 2),
    4 * y 1 ^ 3 * dy 1 - 36 * y 1 * dy 1 * y 2 ^ 2 - 36 * y 1 ^ 2 * y 2 * dy 2 -
      108 * y 2 ^ 3 * dy 2,
    24 * y 1 ^ 2 * dy 1 * y 2 + 8 * y 1 ^ 3 * dy 2]

lemma fderiv_dupVec_apply (y dy : Fin 3 → ℂ) :
    fderiv ℂ dupVec y dy = dDupVec y dy := by
  have hd : HasDerivAt (fun t : ℂ => dupVec (y + t • dy)) (dDupVec y dy) 0 := by
    refine hasDerivAt_pi.mpr fun k => ?_
    have h0 : HasDerivAt (fun t : ℂ => y 0 + t * dy 0) (dy 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (dy 0)).const_add (y 0)
    have h1 : HasDerivAt (fun t : ℂ => y 1 + t * dy 1) (dy 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (dy 1)).const_add (y 1)
    have h2 : HasDerivAt (fun t : ℂ => y 2 + t * dy 2) (dy 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (dy 2)).const_add (y 2)
    fin_cases k
    · change HasDerivAt (fun t : ℂ => 2 * (y 0 + t * dy 0) * (y 1 + t * dy 1) *
          ((y 1 + t * dy 1) ^ 2 + 9 * (y 2 + t * dy 2) ^ 2)) (dDupVec y dy 0) 0
      exact HasDerivAt.congr_deriv
        (((h0.const_mul 2).mul h1).mul ((h1.pow 2).add ((h2.pow 2).const_mul 9)))
        (by simp only [dDupVec, Matrix.cons_val_zero, Pi.mul_apply]; push_cast; ring)
    · change HasDerivAt (fun t : ℂ => (y 1 + t * dy 1) ^ 4 -
          18 * (y 1 + t * dy 1) ^ 2 * (y 2 + t * dy 2) ^ 2 - 27 * (y 2 + t * dy 2) ^ 4)
          (dDupVec y dy 1) 0
      exact HasDerivAt.congr_deriv
        (((h1.pow 4).sub (((h1.pow 2).const_mul 18).mul (h2.pow 2))).sub ((h2.pow 4).const_mul 27))
        (by simp only [dDupVec, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.pow_apply]; push_cast; ring)
    · change HasDerivAt (fun t : ℂ => 8 * (y 1 + t * dy 1) ^ 3 * (y 2 + t * dy 2))
          (dDupVec y dy 2) 0
      exact HasDerivAt.congr_deriv (((h1.pow 3).const_mul 8).mul h2)
        (by simp only [dDupVec, Matrix.cons_val, Pi.pow_apply]; push_cast; ring)
  have hlin : HasDerivAt (fun t : ℂ => y + t • dy) dy 0 :=
    hasDerivAt_pi.mpr fun k => by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (dy k)).const_add (y k)
  have hd2 : HasDerivAt (fun t : ℂ => dupVec (y + t • dy)) (fderiv ℂ dupVec y dy) 0 := by
    have hf : HasFDerivAt dupVec (fderiv ℂ dupVec y) (y + (0 : ℂ) • dy) := by
      rw [zero_smul, add_zero]; exact differentiable_dupVec.differentiableAt.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℂ) hf hlin
  exact hd2.unique hd

lemma dupVec_vf (b₁ b₂ : Bool) {y : Fin 3 → ℂ} (hy : IsEllVec y)
    (h1 : y (ellChart b₁) = 1) (h2 : dupVec y (ellChart b₂) ≠ 0) :
    projDNorm (ellChart b₂) (dupVec y) (fderiv ℂ dupVec y (ellVF b₁ y)) =
      (2 : ℂ) • ellVF b₂ (projNorm (ellChart b₂) (dupVec y)) := by
  rw [fderiv_dupVec_apply]
  cases b₁ <;> cases b₂
  · simp only [ellChart] at h1 h2
    have hx3 : y 0 ^ 3 = y 1 ^ 2 + 1 := by simp only [IsEllVec, h1] at hy; linear_combination -hy
    have hx4 : y 0 ^ 4 = y 0 * (y 1 ^ 2 + 1) := by linear_combination y 0 * hx3
    have hy1 : y 1 ≠ 0 := fun h0 => h2 (by simp [dupVec, h0])
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, dupVec, dDupVec, ellVF, h1,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · field_simp [hy1]; ring_nf; simp only [hx3]; ring
    · field_simp [hy1]; ring
    · ring
  · simp only [ellChart] at h1 h2
    have hx3 : y 0 ^ 3 = y 1 ^ 2 + 1 := by simp only [IsEllVec, h1] at hy; linear_combination -hy
    have hx5 : y 0 ^ 5 = y 0 ^ 2 * (y 1 ^ 2 + 1) := by linear_combination y 0 ^ 2 * hx3
    have hden : y 1 ^ 4 - 18 * y 1 ^ 2 * 1 ^ 2 - 27 * 1 ^ 4 ≠ 0 := by simpa [dupVec, h1] using h2
    set D : ℂ := y 1 ^ 4 - 18 * y 1 ^ 2 * 1 ^ 2 - 27 * 1 ^ 4
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, dupVec, dDupVec, ellVF, h1,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · change _ / D ^ 2 = 2 * (-(1 + 3 * (8 * y 1 ^ 3 * 1 / D) ^ 2) / 2)
      field_simp [hden]; simp only [D]; ring_nf; simp only [hx3]; ring
    · ring
    · change _ / D ^ 2 = 2 * (-(3 / 2) * (2 * y 0 * y 1 * (y 1 ^ 2 + 9 * 1 ^ 2) / D) ^ 2)
      field_simp [hden]
      ring
  · simp only [ellChart] at h1 h2
    have hx3 : y 0 ^ 3 = y 2 + y 2 ^ 3 := by simp only [IsEllVec, h1] at hy; linear_combination -hy
    have hx4 : y 0 ^ 4 = y 0 * (y 2 + y 2 ^ 3) := by linear_combination y 0 * hx3
    have hz : y 2 ≠ 0 := fun h0 => h2 (by simp [dupVec, h0])
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, dupVec, dDupVec, ellVF, h1,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · field_simp [hz]; ring_nf; simp only [hx3]; ring
    · field_simp [hz]; ring
    · ring
  · simp only [ellChart] at h1 h2
    have hx3 : y 0 ^ 3 = y 2 + y 2 ^ 3 := by simp only [IsEllVec, h1] at hy; linear_combination -hy
    have hx5 : y 0 ^ 5 = y 0 ^ 2 * (y 2 + y 2 ^ 3) := by linear_combination y 0 ^ 2 * hx3
    have hden : 1 ^ 4 - 18 * 1 ^ 2 * y 2 ^ 2 - 27 * y 2 ^ 4 ≠ 0 := by simpa [dupVec, h1] using h2
    set D : ℂ := 1 ^ 4 - 18 * 1 ^ 2 * y 2 ^ 2 - 27 * y 2 ^ 4
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, dupVec, dDupVec, ellVF, h1,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · change _ / D ^ 2 = 2 * (-(1 + 3 * (8 * 1 ^ 3 * y 2 / D) ^ 2) / 2)
      field_simp [hden]; simp only [D]; ring_nf; simp only [hx3]; ring
    · ring
    · change _ / D ^ 2 = 2 * (-(3 / 2) * (2 * y 0 * 1 * (1 ^ 2 + 9 * y 2 ^ 2) / D) ^ 2)
      field_simp [hden]
      ring

lemma dupVec_fderiv_smul (c : ℂ) (y dy : Fin 3 → ℂ) (dc : ℂ) :
    fderiv ℂ dupVec (c • y) (c • dy + dc • y) =
      c ^ 4 • fderiv ℂ dupVec y dy + (4 * c ^ 3 * dc) • dupVec y := by
  simp only [fderiv_dupVec_apply]
  ext k; fin_cases k <;>
    simp only [dDupVec, dupVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

lemma projDNorm_dupVec {y dy : Fin 3 → ℂ} {b₁ b₂ : Bool}
    (hy : IsEllVec y) (hb₁ : y (ellChart b₁) ≠ 0) (hb₂ : dupVec y (ellChart b₂) ≠ 0)
    {s : ℂ} (hdy : projDNorm (ellChart b₁) y dy = s • ellVF b₁ (projNorm (ellChart b₁) y)) :
    projDNorm (ellChart b₂) (dupVec y) (fderiv ℂ dupVec y dy) =
      (2 * s) • ellVF b₂ (projNorm (ellChart b₂) (dupVec y)) := by
  let c := y (ellChart b₁)
  let yn := projNorm (ellChart b₁) y
  have hyn_eq : y = c • yn := by ext k; simp [c, yn, projNorm, mul_div_cancel₀ _ hb₁]
  have hyn_ell : IsEllVec yn := isEllVec_projNorm _ hy
  have hyn1 : yn (ellChart b₁) = 1 := div_self hb₁
  have hdy_eq : dy = c • (s • ellVF b₁ yn) + (dy (ellChart b₁)) • yn := by
    ext k
    have hk := congr_fun hdy k
    simp only [projDNorm, Pi.smul_apply, smul_eq_mul, c, yn] at hk ⊢
    have hk' : dy k * c - y k * dy (ellChart b₁) = c ^ 2 * (s * ellVF b₁ yn k) := by
      rw [div_eq_iff (pow_ne_zero 2 hb₁)] at hk; linear_combination hk
    have hykc : y k / c * c = y k := div_mul_cancel₀ _ hb₁
    apply mul_right_cancel₀ hb₁
    calc dy k * c = c ^ 2 * (s * ellVF b₁ yn k) + y k * dy (ellChart b₁) := by linear_combination hk'
      _ = (c * (s * ellVF b₁ yn k) + dy (ellChart b₁) * (y k / c)) * c := by linear_combination -dy (ellChart b₁) * hykc
  have hdup_yn : dupVec yn (ellChart b₂) ≠ 0 := by
    rw [hyn_eq, dupVec_smul] at hb₂
    exact right_ne_zero_of_mul hb₂
  have hfd : fderiv ℂ dupVec y dy =
      c ^ 4 • (s • fderiv ℂ dupVec yn (ellVF b₁ yn)) +
        (4 * c ^ 3 * dy (ellChart b₁)) • dupVec yn := by
    have := dupVec_fderiv_smul c yn (s • ellVF b₁ yn) (dy (ellChart b₁))
    rw [← hyn_eq, ← hdy_eq, map_smul] at this; exact this
  have hdupy : dupVec y = c ^ 4 • dupVec yn := by conv_lhs => rw [hyn_eq]; exact dupVec_smul c yn
  have hpn : projNorm (ellChart b₂) (dupVec y) = projNorm (ellChart b₂) (dupVec yn) := by
    ext k; simp [hdupy, projNorm, c, mul_div_mul_left _ _ (pow_ne_zero 4 hb₁)]
  rw [hfd, hpn]
  conv_lhs => rw [hdupy]
  rw [projDNorm_smul_vec (ellChart b₂) (pow_ne_zero 4 hb₁) hdup_yn]
  have hsm : projDNorm (ellChart b₂) (dupVec yn) (s • fderiv ℂ dupVec yn (ellVF b₁ yn)) =
      s • projDNorm (ellChart b₂) (dupVec yn) (fderiv ℂ dupVec yn (ellVF b₁ yn)) := by
    ext k; simp [projDNorm]; ring
  rw [hsm, dupVec_vf b₁ b₂ hyn_ell hyn1 hdup_yn, smul_smul, mul_comm s 2]

lemma iterDup_vf (m : ℕ) {y dy : Fin 3 → ℂ} {b₁ b₂ : Bool}
    (hy : IsEllVec y) (hne : y ≠ 0) (hb₁ : y (ellChart b₁) ≠ 0)
    (hb₂ : iterDup m y (ellChart b₂) ≠ 0)
    {s : ℂ} (hdy : projDNorm (ellChart b₁) y dy = s • ellVF b₁ (projNorm (ellChart b₁) y)) :
    projDNorm (ellChart b₂) (iterDup m y) (fderiv ℂ (iterDup m) y dy) =
      ((2 : ℂ) ^ m * s) • ellVF b₂ (projNorm (ellChart b₂) (iterDup m y)) := by
  induction m generalizing b₂ with
  | zero =>
    simp only [iterDup_zero, show iterDup 0 = (fun z => z) from rfl, fderiv_fun_id,
      ContinuousLinearMap.id_apply, pow_zero, one_mul]
    have htr := ellVF_trans b₁ b₂ (isEllVec_projNorm _ hy)
      (div_self hb₁) (div_ne_zero (by simpa [iterDup] using hb₂) hb₁)
    have hpn : projNorm (ellChart b₂) (projNorm (ellChart b₁) y) = projNorm (ellChart b₂) y := by
      ext k; simp [projNorm]; field_simp
    have hb₂' : y (ellChart b₂) ≠ 0 := hb₂
    rw [← projDNorm_trans (ellChart b₁) (ellChart b₂) hb₁ hb₂', hdy]
    have hsm : ∀ u v : Fin 3 → ℂ, projDNorm (ellChart b₂) u (s • v) = s • projDNorm (ellChart b₂) u v :=
      fun u v => by ext k; simp [projDNorm]; ring
    rw [hsm, htr, hpn]
  | succ m ih =>
    have hmy_ell := iterDup_ell m hy
    have hmy_ne := iterDup_ne_zero m hy hne
    obtain ⟨bm, hbm⟩ : ∃ bm : Bool, iterDup m y (ellChart bm) ≠ 0 := by
      rcases isEllVec_cover hmy_ell hmy_ne with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have hstep := ih hbm
    have hcomp : fderiv ℂ (iterDup (m + 1)) y dy =
        fderiv ℂ dupVec (iterDup m y) (fderiv ℂ (iterDup m) y dy) := by
      have : iterDup (m + 1) = dupVec ∘ iterDup m := funext (iterDup_succ m)
      rw [this, fderiv_comp y differentiable_dupVec.differentiableAt
        (differentiable_iterDup m).differentiableAt, ContinuousLinearMap.comp_apply]
    rw [hcomp, iterDup_succ]
    rw [iterDup_succ] at hb₂
    rw [projDNorm_dupVec hmy_ell hbm hb₂ hstep, pow_succ', mul_assoc]

lemma piVec_vf (a b : Bool) {x : Fin 5 → ℂ} (hx : IsSigmaVec x)
    (h1 : x (sigChart a) = 1) (hb : piVec x (ellChart b) ≠ 0) :
    projDNorm (ellChart b) (piVec x) (piVec (sigVF a x)) =
      sigFactor a x • ellVF b (projNorm (ellChart b) (piVec x)) := by
  cases a <;> cases b
  · simp only [sigChart, ellChart, piVec, Matrix.cons_val] at h1 hb
    obtain ⟨_, hx1, _⟩ := (isSigmaVec_chart3 h1).mp hx
    ext s; fin_cases s <;>
      simp [projDNorm, projNorm, ellChart, piVec, sigVF, sigFactor, ellVF, h1, hx1] <;> ring
  · simp only [sigChart, ellChart, piVec, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 hb
    obtain ⟨_, hx1, hx4⟩ := (isSigmaVec_chart3 h1).mp hx
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, piVec, sigVF, sigFactor, ellVF, h1, hx1,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · field_simp [hb]; simp only [hx4]; ring
    · ring
    · field_simp [hb]; ring
  · simp only [sigChart, ellChart, piVec, Matrix.cons_val] at h1 hb
    obtain ⟨hx2, hx3, hx4⟩ := (isSigmaVec_chart0 h1).mp hx
    have ht : x 1 ≠ 0 := fun h0 => hb (by simp [hx3, h0])
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, piVec, sigVF, sigFactor, ellVF, hx3,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · field_simp [ht]; ring
    · field_simp [ht]; simp only [hx4]; ring
    · ring
  · simp only [sigChart, ellChart, piVec, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 hb
    obtain ⟨hx2, hx3, hx4⟩ := (isSigmaVec_chart0 h1).mp hx
    ext s; fin_cases s <;>
      simp only [projDNorm, projNorm, ellChart, piVec, sigVF, sigFactor, ellVF, hx3,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · field_simp [hb]; simp only [hx4]; ring
    · ring
    · field_simp [hb]; simp only [hx4]; ring

def emVec (m : ℕ) (x : Fin 5 → ℂ) : Fin 3 → ℂ := iterDup m (piVec x)

lemma emVec_ell (m : ℕ) {x : Fin 5 → ℂ} (hx : IsSigmaVec x) : IsEllVec (emVec m x) :=
  iterDup_ell m (piVec_ell hx)

lemma emVec_ne_zero (m : ℕ) {x : Fin 5 → ℂ} (hx : IsSigmaVec x) (hne : x ≠ 0) :
    emVec m x ≠ 0 :=
  iterDup_ne_zero m (piVec_ell hx) (piVec_ne_zero hx hne)

lemma emVec_smul (m : ℕ) (c : ℂ) (x : Fin 5 → ℂ) :
    emVec m (c • x) = c ^ (4 ^ m) • emVec m x := by
  rw [emVec, piVec_smul, iterDup_smul, emVec]

lemma differentiable_emVec (m : ℕ) : Differentiable ℂ (emVec m) :=
  (differentiable_iterDup m).comp differentiable_piVec

lemma emVec_vf (m : ℕ) (a b : Bool) {x : Fin 5 → ℂ} (hx : IsSigmaVec x)
    (h1 : x (sigChart a) = 1) (hb : emVec m x (ellChart b) ≠ 0) :
    projDNorm (ellChart b) (emVec m x) (fderiv ℂ (emVec m) x (sigVF a x)) =
      ((2 : ℂ) ^ m * sigFactor a x) • ellVF b (projNorm (ellChart b) (emVec m x)) := by
  have hne : x ≠ 0 := fun h0 => by simp [h0] at h1
  have hpne := piVec_ne_zero hx hne
  have hpell := piVec_ell hx
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, piVec x (ellChart b₀) ≠ 0 := by
    rcases isEllVec_cover hpell hpne with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hfp : fderiv ℂ piVec x (sigVF a x) = piVec (sigVF a x) := by
    let L : (Fin 5 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
      ContinuousLinearMap.pi fun s => match s with
        | 0 => ContinuousLinearMap.proj 1
        | 1 => ContinuousLinearMap.proj 4
        | 2 => ContinuousLinearMap.proj 3
    have hL : piVec = L := by ext y s; fin_cases s <;> rfl
    rw [hL, L.fderiv]
  have hfc : fderiv ℂ (emVec m) x (sigVF a x) =
      fderiv ℂ (iterDup m) (piVec x) (piVec (sigVF a x)) := by
    change fderiv ℂ (iterDup m ∘ piVec) x (sigVF a x) = _
    rw [fderiv_comp x (differentiable_iterDup m).differentiableAt
      differentiable_piVec.differentiableAt, ContinuousLinearMap.comp_apply, hfp]
  rw [hfc, emVec]
  exact iterDup_vf m hpell hpne hb₀ hb (piVec_vf a b₀ hx h1 hb₀)

/-! ### Section 3. The smooth projective 3-fold `X = Σ₂ × E × ℙ¹ ⊆ ℂP²⁹` -/

/-- General `d`-dimensional holomorphic coordinate-graph chart for a submanifold `M ⊆ ℂP^N`. -/
structure LocalSubmGraph (N d : ℕ) (M : Set (ProjSpace N))
    (i : Fin (N + 1)) (p : ProjSpace N) where
  hd : d ≤ N
  k : Fin d → Fin N
  inj_k : Function.Injective k
  W : Set (Fin d → ℂ)
  U : Set (Fin N → ℂ)
  γ : (Fin d → ℂ) → (Fin N → ℂ)
  isOpen_W : IsOpen W
  isOpen_U : IsOpen U
  mem_U : affineCoords i p ∈ U
  maps_W : ∀ x ∈ U, (fun s => x (k s)) ∈ W
  diff_γ : DifferentiableOn ℂ γ W
  coord_k : ∀ z ∈ W, ∀ s : Fin d, γ z (k s) = z s
  in_M : ∀ z ∈ W, mkLift i (γ z) ∈ M
  on_M : ∀ q ∈ M, q.rep i ≠ 0 → affineCoords i q ∈ U →
    γ (fun s => affineCoords i q (k s)) = affineCoords i q

lemma LocalSubmGraph.submersion {N d : ℕ} {M : Set (ProjSpace N)} {i : Fin (N + 1)}
    {p : ProjSpace N} (G : LocalSubmGraph N d M i p) :
    ∃ (U : Set (Fin N → ℂ)) (g : (Fin N → ℂ) → (Fin (N - d) → ℂ)),
      IsOpen U ∧ affineCoords i p ∈ U ∧ DifferentiableOn ℂ g U ∧
      (∀ x ∈ U, (∃ q ∈ M, q.rep i ≠ 0 ∧ affineCoords i q = x) ↔ g x = 0) ∧
      Function.Surjective (fderiv ℂ g (affineCoords i p)) := by
  classical
  let K : Finset (Fin N) := Finset.univ.image G.k
  have hKcard : K.card = d := by
    rw [Finset.card_image_of_injective _ G.inj_k, Finset.card_fin]
  have hccard : Fintype.card {j : Fin N // j ∉ K} = N - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hKcard]
  let e : Fin (N - d) ≃ {j : Fin N // j ∉ K} :=
    (Fintype.equivFinOfCardEq hccard).symm
  let π : (Fin N → ℂ) → (Fin d → ℂ) := fun x s => x (G.k s)
  have hπ : Differentiable ℂ π := differentiable_pi.mpr fun s =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (G.k s)).differentiable
  let g : (Fin N → ℂ) → (Fin (N - d) → ℂ) := fun x r => x (e r).1 - G.γ (π x) (e r).1
  have hγat : ∀ x ∈ G.U, DifferentiableAt ℂ G.γ (π x) :=
    fun x hx => G.diff_γ.differentiableAt (G.isOpen_W.mem_nhds (G.maps_W x hx))
  have hg : DifferentiableOn ℂ g G.U := fun x hx =>
    differentiableWithinAt_pi.mpr fun r =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (e r).1).differentiableAt.sub
        (((differentiableAt_pi.mp (hγat x hx)) (e r).1).comp x hπ.differentiableAt)).differentiableWithinAt
  refine ⟨G.U, g, G.isOpen_U, G.mem_U, hg, ?_, ?_⟩
  · intro x hx
    constructor
    · rintro ⟨q, hqM, hqi, rfl⟩
      ext r; simp [g, π, G.on_M q hqM hqi hx]
    · intro h0
      refine ⟨mkLift i (G.γ (π x)), G.in_M _ (G.maps_W x hx), ?_, ?_⟩
      · rw [mkLift_rep_ne_zero_iff, affineLift_self]; exact one_ne_zero
      · rw [affineCoords_mkLift]; ext j
        by_cases hj : j ∈ K
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hj
          exact G.coord_k _ (G.maps_W x hx) s
        · have := congr_fun h0 (e.symm ⟨j, hj⟩)
          simp only [g, Equiv.apply_symm_apply, Pi.zero_apply, sub_eq_zero] at this
          exact this.symm
  · intro w
    let x₀ := affineCoords i p
    let v : Fin N → ℂ := fun j => if hj : j ∉ K then w (e.symm ⟨j, hj⟩) else 0
    have hπv : fderiv ℂ π x₀ v = 0 := by
      have hπL : HasFDerivAt π (ContinuousLinearMap.pi fun s =>
          ContinuousLinearMap.proj (R := ℂ) (G.k s)) x₀ :=
        hasFDerivAt_pi.mpr fun s => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (G.k s)).hasFDerivAt
      rw [hπL.fderiv]; ext s
      have hmem : G.k s ∈ K := Finset.mem_image_of_mem G.k (Finset.mem_univ s)
      simp [v, hmem]
    refine ⟨v, ?_⟩
    have hgda : DifferentiableAt ℂ g x₀ := hg.differentiableAt (G.isOpen_U.mem_nhds G.mem_U)
    ext r
    have hcomp : DifferentiableAt ℂ (G.γ ∘ π) x₀ :=
      (hγat x₀ G.mem_U).comp x₀ hπ.differentiableAt
    have hr : fderiv ℂ (fun x => g x r) x₀ v =
        v (e r).1 - (fderiv ℂ (G.γ ∘ π) x₀ v) (e r).1 := by
      have h1 : HasFDerivAt (fun x : Fin N → ℂ => x (e r).1)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (e r).1) x₀ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (e r).1).hasFDerivAt
      have h2 : HasFDerivAt (fun x : Fin N → ℂ => G.γ (π x) (e r).1)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (e r).1).comp (fderiv ℂ (G.γ ∘ π) x₀)) x₀ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (e r).1).hasFDerivAt.comp x₀ hcomp.hasFDerivAt
      have hf := (h1.fun_sub h2).fderiv
      change fderiv ℂ (fun x => g x r) x₀ = _ at hf
      rw [hf]; rfl
    have hπ0 : fderiv ℂ (G.γ ∘ π) x₀ v = 0 := by
      rw [fderiv_comp x₀ (hγat x₀ G.mem_U) hπ.differentiableAt,
        ContinuousLinearMap.comp_apply, hπv, map_zero]
    have hgd : ∀ r', DifferentiableAt ℂ (fun x : Fin N → ℂ => g x r') x₀ := fun r' =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (e r').1).differentiableAt.sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (e r').1).differentiableAt.comp x₀ hcomp)
    change ((fderiv ℂ g x₀) v) r = w r
    rw [fderiv_pi hgd, ContinuousLinearMap.pi_apply, hr, hπ0, Pi.zero_apply, sub_zero]
    simp only [v, dif_pos (e r).2, Subtype.coe_eta, Equiv.symm_apply_apply]

/-- Local 1-parameter holomorphic chart for `Σ₂` in affine chart `sigChart a`. -/
lemma sigma_local_param (a : Bool) {x₀ : Fin 5 → ℂ} (hx₀ : IsSigmaVec x₀)
    (ha₀ : x₀ (sigChart a) = 1) :
    ∃ (k : Fin 5) (_ : k ≠ sigChart a) (W : Set ℂ) (V : Set (Fin 5 → ℂ)) (γ : ℂ → Fin 5 → ℂ),
      IsOpen W ∧ IsOpen V ∧ x₀ ∈ V ∧ (∀ x ∈ V, x k ∈ W) ∧
      DifferentiableOn ℂ γ W ∧
      (∀ z ∈ W, γ z k = z ∧ γ z (sigChart a) = 1 ∧ IsSigmaVec (γ z)) ∧
      (∀ x ∈ V, IsSigmaVec x → x (sigChart a) = 1 → γ (x k) = x) := by
  cases a
  · simp only [sigChart] at ha₀ ⊢
    obtain ⟨h0, h1, h4⟩ := (isSigmaVec_chart3 ha₀).mp hx₀
    by_cases hv : x₀ 4 ≠ 0
    · obtain ⟨B, V₄, hB, hV₄, hcB, hcV, hdiff, _, hpow, huniq, _⟩ :=
        nthRootFun_spec (n := 2) (by norm_num) hv
      let f : ℂ → ℂ := fun u => u ^ 6 - 1
      have hf : Differentiable ℂ f := by fun_prop
      let W : Set ℂ := f ⁻¹' B
      have hW : IsOpen W := hB.preimage hf.continuous
      let V : Set (Fin 5 → ℂ) := {x | x 2 ∈ W ∧ x 4 ∈ V₄}
      have hV : IsOpen V := (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 2) hW).inter (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 4) hV₄)
      have hxV : x₀ ∈ V := ⟨by simpa [W, f, ← h4] using hcB, hcV⟩
      let γ : ℂ → Fin 5 → ℂ := fun u => sigVec u (nthRootFun 2 (x₀ 4) (f u))
      have hγ : DifferentiableOn ℂ γ W := fun u hu =>
        differentiableWithinAt_pi.mpr fun r => by
          fin_cases r <;> simp only [γ, sigVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · fun_prop
          · fun_prop
          · fun_prop
          · fun_prop
          · exact (hdiff.comp hf.differentiableOn (fun _ h => h)) u hu
      refine ⟨2, (fun h => by cases h), W, V, γ, hW, hV, hxV, fun x hx => hx.1, hγ, ?_, ?_⟩
      · intro u hu
        exact ⟨rfl, rfl, isSigmaVec_sigVec (hpow (f u) hu).1⟩
      · intro x hx hs h3
        obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 h3).mp hs
        have hfv : nthRootFun 2 (x₀ 4) (f (x 2)) = x 4 := by
          have hxb : x 4 ^ 2 ∈ B := by have hw : f (x 2) ∈ B := hx.1; simpa [f, ← g4] using hw
          simpa [f, g4] using huniq (x 4) hx.2 hxb
        ext r; fin_cases r <;> simp [γ, sigVec, g0, g1, h3, hfv]
    · push Not at hv
      have hu6 : x₀ 2 ^ 6 = 1 := by simp [hv] at h4; linear_combination -h4
      have hu : x₀ 2 ≠ 0 := fun h0' => by simp [h0'] at hu6
      obtain ⟨B, V₂, hB, hV₂, hcB, hcV, hdiff, _, hpow, huniq, _⟩ :=
        nthRootFun_spec (n := 6) (by norm_num) hu
      let f : ℂ → ℂ := fun v => v ^ 2 + 1
      have hf : Differentiable ℂ f := by fun_prop
      let W : Set ℂ := f ⁻¹' B
      have hW : IsOpen W := hB.preimage hf.continuous
      let V : Set (Fin 5 → ℂ) := {x | x 4 ∈ W ∧ x 2 ∈ V₂}
      have hV : IsOpen V := (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 4) hW).inter (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 2) hV₂)
      have hxV : x₀ ∈ V := ⟨by simpa [W, f, hv, ← hu6] using hcB, hcV⟩
      let γ : ℂ → Fin 5 → ℂ := fun v => sigVec (nthRootFun 6 (x₀ 2) (f v)) v
      have hd1 : DifferentiableOn ℂ (fun v => nthRootFun 6 (x₀ 2) (f v)) W :=
        hdiff.comp hf.differentiableOn (fun _ h => h)
      have hγ : DifferentiableOn ℂ γ W := fun v hv' =>
        differentiableWithinAt_pi.mpr fun r => by
          fin_cases r <;> simp only [γ, sigVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact (hd1 v hv').pow 3
          · exact (hd1 v hv').pow 2
          · exact hd1 v hv'
          · exact differentiableWithinAt_const 1
          · exact differentiableWithinAt_id
      refine ⟨4, (fun h => by cases h), W, V, γ, hW, hV, hxV, fun x hx => hx.1, hγ, ?_, ?_⟩
      · intro v hv'
        refine ⟨rfl, rfl, isSigmaVec_sigVec ?_⟩
        rw [(hpow (f v) hv').1]; simp [f]
      · intro x hx hs h3
        obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 h3).mp hs
        have gx6 : x 2 ^ 6 = f (x 4) := by simp only [f]; linear_combination -g4
        have hfu : nthRootFun 6 (x₀ 2) (f (x 4)) = x 2 := by
          have hw : f (x 4) ∈ B := hx.1; rw [← gx6] at hw ⊢; exact huniq (x 2) hx.2 hw
        ext r; fin_cases r <;> simp [γ, sigVec, g0, g1, h3, hfu]
  · simp only [sigChart] at ha₀ ⊢
    obtain ⟨h2, h3, h4⟩ := (isSigmaVec_chart0 ha₀).mp hx₀
    by_cases hw : x₀ 4 ≠ 0
    · obtain ⟨B, V₄, hB, hV₄, hcB, hcV, hdiff, _, hpow, huniq, _⟩ :=
        nthRootFun_spec (n := 2) (by norm_num) hw
      let f : ℂ → ℂ := fun t => 1 - t ^ 6
      have hf : Differentiable ℂ f := by fun_prop
      let W : Set ℂ := f ⁻¹' B
      have hW : IsOpen W := hB.preimage hf.continuous
      let V : Set (Fin 5 → ℂ) := {x | x 1 ∈ W ∧ x 4 ∈ V₄}
      have hV : IsOpen V := (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 1) hW).inter (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 4) hV₄)
      have hxV : x₀ ∈ V := ⟨by simpa [W, f, ← h4] using hcB, hcV⟩
      let γ : ℂ → Fin 5 → ℂ := fun t => sigInfVec t (nthRootFun 2 (x₀ 4) (f t))
      have hd1 : DifferentiableOn ℂ (fun t => nthRootFun 2 (x₀ 4) (f t)) W :=
        hdiff.comp hf.differentiableOn (fun _ h => h)
      have hγ : DifferentiableOn ℂ γ W := fun t ht =>
        differentiableWithinAt_pi.mpr fun r => by
          fin_cases r <;> simp only [γ, sigInfVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact differentiableWithinAt_const 1
          · exact differentiableWithinAt_id
          · exact differentiableWithinAt_id.pow 2
          · exact differentiableWithinAt_id.pow 3
          · exact hd1 t ht
      refine ⟨1, (fun h => by cases h), W, V, γ, hW, hV, hxV, fun x hx => hx.1, hγ, ?_, ?_⟩
      · intro t ht
        exact ⟨rfl, rfl, isSigmaVec_sigInfVec (hpow (f t) ht).1⟩
      · intro x hx hs h0'
        obtain ⟨g2, g3, g4⟩ := (isSigmaVec_chart0 h0').mp hs
        have hfw : nthRootFun 2 (x₀ 4) (f (x 1)) = x 4 := by
          have hw' : f (x 1) ∈ B := hx.1; rw [show f (x 1) = x 4 ^ 2 from g4.symm] at hw' ⊢; exact huniq (x 4) hx.2 hw'
        ext r; fin_cases r <;> simp [γ, sigInfVec, h0', g2, g3, hfw]
    · push Not at hw
      have ht6 : x₀ 1 ^ 6 = 1 := by simp [hw] at h4; linear_combination h4
      have ht : x₀ 1 ≠ 0 := fun h0' => by simp [h0'] at ht6
      obtain ⟨B, V₁, hB, hV₁, hcB, hcV, hdiff, _, hpow, huniq, _⟩ :=
        nthRootFun_spec (n := 6) (by norm_num) ht
      let f : ℂ → ℂ := fun w => 1 - w ^ 2
      have hf : Differentiable ℂ f := by fun_prop
      let W : Set ℂ := f ⁻¹' B
      have hW : IsOpen W := hB.preimage hf.continuous
      let V : Set (Fin 5 → ℂ) := {x | x 4 ∈ W ∧ x 1 ∈ V₁}
      have hV : IsOpen V := (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 4) hW).inter (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 1) hV₁)
      have hxV : x₀ ∈ V := ⟨by simpa [W, f, hw, ← ht6] using hcB, hcV⟩
      let γ : ℂ → Fin 5 → ℂ := fun w => sigInfVec (nthRootFun 6 (x₀ 1) (f w)) w
      have hd1 : DifferentiableOn ℂ (fun w => nthRootFun 6 (x₀ 1) (f w)) W :=
        hdiff.comp hf.differentiableOn (fun _ h => h)
      have hγ : DifferentiableOn ℂ γ W := fun w hw' =>
        differentiableWithinAt_pi.mpr fun r => by
          fin_cases r <;> simp only [γ, sigInfVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact differentiableWithinAt_const 1
          · exact hd1 w hw'
          · exact (hd1 w hw').pow 2
          · exact (hd1 w hw').pow 3
          · exact differentiableWithinAt_id
      refine ⟨4, (fun h => by cases h), W, V, γ, hW, hV, hxV, fun x hx => hx.1, hγ, ?_, ?_⟩
      · intro w hw'
        refine ⟨rfl, rfl, isSigmaVec_sigInfVec ?_⟩
        rw [(hpow (f w) hw').1]; simp [f]
      · intro x hx hs h0'
        obtain ⟨g2, g3, g4⟩ := (isSigmaVec_chart0 h0').mp hs
        have gx6 : x 1 ^ 6 = f (x 4) := by simp only [f]; linear_combination g4
        have hft : nthRootFun 6 (x₀ 1) (f (x 4)) = x 1 := by
          have hw : f (x 4) ∈ B := hx.1; rw [← gx6] at hw ⊢; exact huniq (x 1) hx.2 hw
        ext r; fin_cases r <;> simp [γ, sigInfVec, h0', g2, g3, hft]

/-- Local 1-parameter holomorphic chart for `E` at any `y₀ ∈ E` (choosing `b` with `y₀ = O_E` when
`b = true` and `y₀ 2 = 1` when `b = false`). -/
lemma ell_local_param {y₀ : Fin 3 → ℂ} (hy₀ : IsEllVec y₀) (hne : y₀ ≠ 0) :
    ∃ (b : Bool), y₀ (ellChart b) ≠ 0 ∧
      let yn := projNorm (ellChart b) y₀
      ∃ (k : Fin 3) (_ : k ≠ ellChart b) (W : Set ℂ) (V : Set (Fin 3 → ℂ)) (γ : ℂ → Fin 3 → ℂ),
        IsOpen W ∧ IsOpen V ∧ yn ∈ V ∧ (∀ y ∈ V, y k ∈ W) ∧
        DifferentiableOn ℂ γ W ∧
        (∀ z ∈ W, γ z k = z ∧ γ z (ellChart b) = 1 ∧ IsEllVec (γ z)) ∧
        (∀ y ∈ V, IsEllVec y → y (ellChart b) = 1 → γ (y k) = y) := by
  by_cases h2 : y₀ 2 ≠ 0
  · refine ⟨false, h2, ?_⟩
    intro yn
    have hyn : IsEllVec yn := isEllVec_projNorm _ hy₀
    have hyn2 : yn 2 = 1 := div_self h2
    have heq : yn 1 ^ 2 = yn 0 ^ 3 - 1 := by
      simp only [IsEllVec, hyn2] at hyn; linear_combination hyn
    by_cases h1 : yn 1 ≠ 0
    · obtain ⟨B, V₁, hB, hV₁, hcB, hcV, hdiff, _, hpow, huniq, _⟩ :=
        nthRootFun_spec (n := 2) (by norm_num) h1
      let f : ℂ → ℂ := fun a => a ^ 3 - 1
      have hf : Differentiable ℂ f := by fun_prop
      let W : Set ℂ := f ⁻¹' B
      have hW : IsOpen W := hB.preimage hf.continuous
      let V : Set (Fin 3 → ℂ) := {y | y 0 ∈ W ∧ y 1 ∈ V₁}
      have hV : IsOpen V := (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 0) hW).inter (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 1) hV₁)
      let γ : ℂ → Fin 3 → ℂ := fun a => ![a, nthRootFun 2 (yn 1) (f a), 1]
      have hd1 : DifferentiableOn ℂ (fun a => nthRootFun 2 (yn 1) (f a)) W :=
        hdiff.comp hf.differentiableOn (fun _ h => h)
      refine ⟨0, (fun h => by cases h), W, V, γ, hW, hV, ⟨by simpa [W, f, ← heq] using hcB, hcV⟩,
        fun y hy => hy.1, fun a ha => differentiableWithinAt_pi.mpr fun s => by
          fin_cases s <;> simp only [γ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact differentiableWithinAt_id
          · exact hd1 a ha
          · exact differentiableWithinAt_const 1, ?_, ?_⟩
      · intro a ha
        refine ⟨rfl, rfl, ?_⟩
        have := (hpow (f a) ha).1
        simp only [IsEllVec, γ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f] at this ⊢
        linear_combination this
      · intro y hy he hy2
        have hys : y 1 ^ 2 = f (y 0) := by
          simp only [IsEllVec, ellChart] at he hy2; simp only [f, hy2] at he ⊢
          linear_combination he
        have hfy : nthRootFun 2 (yn 1) (f (y 0)) = y 1 := by
          have _hB : f _ ∈ B := hy.1; rw [← hys] at _hB; rw [← hys]; exact huniq (y 1) hy.2 _hB
        ext s; fin_cases s <;> simp [γ, hfy, show y 2 = 1 from hy2]
    · push Not at h1
      have ha3 : yn 0 ^ 3 = 1 := by simp [h1] at heq; linear_combination -heq
      have ha0 : yn 0 ≠ 0 := fun h0 => by simp [h0] at ha3
      obtain ⟨B, V₀, hB, hV₀, hcB, hcV, hdiff, _, hpow, huniq, _⟩ :=
        nthRootFun_spec (n := 3) (by norm_num) ha0
      let f : ℂ → ℂ := fun b => b ^ 2 + 1
      have hf : Differentiable ℂ f := by fun_prop
      let W : Set ℂ := f ⁻¹' B
      have hW : IsOpen W := hB.preimage hf.continuous
      let V : Set (Fin 3 → ℂ) := {y | y 1 ∈ W ∧ y 0 ∈ V₀}
      have hV : IsOpen V := (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 1) hW).inter (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 0) hV₀)
      let γ : ℂ → Fin 3 → ℂ := fun b => ![nthRootFun 3 (yn 0) (f b), b, 1]
      have hd1 : DifferentiableOn ℂ (fun b => nthRootFun 3 (yn 0) (f b)) W :=
        hdiff.comp hf.differentiableOn (fun _ h => h)
      refine ⟨1, (fun h => by cases h), W, V, γ, hW, hV, ⟨by simpa [W, f, h1, ← ha3] using hcB, hcV⟩,
        fun y hy => hy.1, fun b hb => differentiableWithinAt_pi.mpr fun s => by
          fin_cases s <;> simp only [γ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact hd1 b hb
          · exact differentiableWithinAt_id
          · exact differentiableWithinAt_const 1, ?_, ?_⟩
      · intro b hb
        refine ⟨rfl, rfl, ?_⟩
        have := (hpow (f b) hb).1
        simp only [IsEllVec, γ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f] at this ⊢
        linear_combination -this
      · intro y hy he hy2
        have hys : y 0 ^ 3 = f (y 1) := by
          simp only [IsEllVec, show y 2 = 1 from hy2] at he; simp only [f]; linear_combination -he
        have hfy : nthRootFun 3 (yn 0) (f (y 1)) = y 0 := by
          have _hB : f _ ∈ B := hy.1; rw [← hys] at _hB; rw [← hys]; exact huniq (y 0) hy.2 _hB
        ext s; fin_cases s <;> simp [γ, hfy, show y 2 = 1 from hy2]
  · push Not at h2
    obtain ⟨h0, h1⟩ := isEllVec_y2_zero hy₀ hne h2
    refine ⟨true, h1, ?_⟩
    intro yn
    have hyn0 : yn 0 = 0 := by simp [yn, projNorm, h0]
    have hyn2 : yn 2 = 0 := by simp [yn, projNorm, h2]
    obtain ⟨B, V₂, ψ, hB, hV₂, h0B, h0V, hdiff, _, hψ, huniq, _⟩ := cubic_local_inv
    let f : ℂ → ℂ := fun ξ => ξ ^ 3
    have hf : Differentiable ℂ f := by fun_prop
    let W : Set ℂ := f ⁻¹' B
    have hW : IsOpen W := hB.preimage hf.continuous
    let V : Set (Fin 3 → ℂ) := {y | y 0 ∈ W ∧ y 2 ∈ V₂}
    have hV : IsOpen V := (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 0) hW).inter (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 2) hV₂)
    let γ : ℂ → Fin 3 → ℂ := fun ξ => ![ξ, 1, ψ (f ξ)]
    have hd1 : DifferentiableOn ℂ (fun ξ => ψ (f ξ)) W :=
      hdiff.comp hf.differentiableOn (fun _ h => h)
    refine ⟨0, (fun h => by cases h), W, V, γ, hW, hV,
      ⟨by simpa [W, f, hyn0] using h0B, by simpa [hyn2] using h0V⟩,
      fun y hy => hy.1, fun ξ hξ => differentiableWithinAt_pi.mpr fun s => by
        fin_cases s <;> simp only [γ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact differentiableWithinAt_id
        · exact differentiableWithinAt_const 1
        · exact hd1 ξ hξ, ?_, ?_⟩
    · intro ξ hξ
      refine ⟨rfl, rfl, ?_⟩
      have := (hψ (f ξ) hξ).1
      simp only [IsEllVec, γ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f] at this ⊢
      linear_combination this
    · intro y hy he hy1
      have hys : y 2 + y 2 ^ 3 = f (y 0) := by
        simp only [IsEllVec, show y 1 = 1 from hy1] at he; simp only [f]; linear_combination he
      have hfy : ψ (f (y 0)) = y 2 := by
        have _hB : f _ ∈ B := hy.1; rw [← hys] at _hB; rw [← hys]; exact huniq (y 2) hy.2 _hB
      ext s; fin_cases s <;> simp [γ, hfy, show y 1 = 1 from hy1]

/-- Segre index bijection `Fin 5 × Fin 3 × Fin 2 ≃ Fin 30`. -/
def sIdx (a : Fin 5) (b : Fin 3) (c : Fin 2) : Fin 30 :=
  ⟨6 * a.1 + 2 * b.1 + c.1, by omega⟩

def sUnidx (i : Fin 30) : Fin 5 × Fin 3 × Fin 2 :=
  (⟨i.1 / 6, by omega⟩, ⟨(i.1 % 6) / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)

@[simp] lemma sUnidx_sIdx (a : Fin 5) (b : Fin 3) (c : Fin 2) :
    sUnidx (sIdx a b c) = (a, b, c) := by
  simp only [sUnidx, sIdx, Prod.mk.injEq, Fin.ext_iff]
  refine ⟨by omega, by omega, by omega⟩

@[simp] lemma sIdx_sUnidx (i : Fin 30) :
    sIdx (sUnidx i).1 (sUnidx i).2.1 (sUnidx i).2.2 = i := by
  simp only [sIdx, sUnidx, Fin.ext_iff]; omega

lemma sIdx_inj {a₁ a₂ : Fin 5} {b₁ b₂ : Fin 3} {c₁ c₂ : Fin 2}
    (h : sIdx a₁ b₁ c₁ = sIdx a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have := congr_arg sUnidx h; simpa using this

def segreVec (x : Fin 5 → ℂ) (y : Fin 3 → ℂ) (w : Fin 2 → ℂ) : Fin 30 → ℂ :=
  fun i => x (sUnidx i).1 * y (sUnidx i).2.1 * w (sUnidx i).2.2

@[simp] lemma segreVec_sIdx (x : Fin 5 → ℂ) (y : Fin 3 → ℂ) (w : Fin 2 → ℂ)
    (a : Fin 5) (b : Fin 3) (c : Fin 2) :
    segreVec x y w (sIdx a b c) = x a * y b * w c := by
  simp [segreVec]

lemma segreVec_ne_zero {x : Fin 5 → ℂ} {y : Fin 3 → ℂ} {w : Fin 2 → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) : segreVec x y w ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hy
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hw
  intro h
  have := congr_fun h (sIdx a b c)
  simp [mul_ne_zero (mul_ne_zero ha hb) hc] at this

def IsXVec (Z : Fin 30 → ℂ) : Prop :=
  (∀ a₁ a₂ b₁ b₂ c₁ c₂,
    Z (sIdx a₁ b₁ c₁) * Z (sIdx a₂ b₂ c₂) - Z (sIdx a₁ b₂ c₂) * Z (sIdx a₂ b₁ c₁) = 0) ∧
  (∀ a b₁ b₂ c₁ c₂,
    Z (sIdx a b₁ c₁) * Z (sIdx a b₂ c₂) - Z (sIdx a b₁ c₂) * Z (sIdx a b₂ c₁) = 0) ∧
  (∀ b c, IsSigmaVec (fun a => Z (sIdx a b c))) ∧
  (∀ a c, IsEllVec (fun b => Z (sIdx a b c)))

lemma isXVec_segre {x : Fin 5 → ℂ} {y : Fin 3 → ℂ} {w : Fin 2 → ℂ}
    (hx : IsSigmaVec x) (hy : IsEllVec y) : IsXVec (segreVec x y w) := by
  refine ⟨fun _ _ _ _ _ _ => by simp; ring, fun _ _ _ _ _ => by simp; ring,
    fun b c => ?_, fun a c => ?_⟩
  · have : (fun a => segreVec x y w (sIdx a b c)) = (y b * w c) • x := by
      ext a; simp; ring
    rw [this]; exact isSigmaVec_smul hx _
  · have : (fun b => segreVec x y w (sIdx a b c)) = (x a * w c) • y := by
      ext b; simp; ring
    rw [this]; exact isEllVec_smul hy _

lemma isXVec_smul {Z : Fin 30 → ℂ} (hZ : IsXVec Z) (r : ℂ) : IsXVec (r • Z) := by
  rcases hZ with ⟨h1, h2, h3, h4⟩
  refine ⟨fun a₁ a₂ b₁ b₂ c₁ c₂ => ?_, fun a b₁ b₂ c₁ c₂ => ?_,
    fun b c => isSigmaVec_smul (h3 b c) r, fun a c => isEllVec_smul (h4 a c) r⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r ^ 2 * h1 a₁ a₂ b₁ b₂ c₁ c₂
  · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r ^ 2 * h2 a b₁ b₂ c₁ c₂

lemma isXVec_norm {Z : Fin 30 → ℂ} {a₀ : Fin 5} {b₀ : Fin 3} {c₀ : Fin 2}
    (h1 : Z (sIdx a₀ b₀ c₀) = 1) :
    IsXVec Z ↔
      IsSigmaVec (fun a => Z (sIdx a b₀ c₀)) ∧
      IsEllVec (fun b => Z (sIdx a₀ b c₀)) ∧
      Z = segreVec (fun a => Z (sIdx a b₀ c₀)) (fun b => Z (sIdx a₀ b c₀))
        (fun c => Z (sIdx a₀ b₀ c)) := by
  constructor
  · rintro ⟨hm1, hm2, hs, he⟩
    refine ⟨hs b₀ c₀, he a₀ c₀, ?_⟩
    ext i; rw [← sIdx_sUnidx i]
    set a := (sUnidx i).1; set b := (sUnidx i).2.1; set c := (sUnidx i).2.2
    rw [segreVec_sIdx]
    have e1 := hm1 a a₀ b b₀ c c₀
    have e2 := hm2 a₀ b b₀ c c₀
    rw [h1] at e1 e2
    linear_combination e1 + Z (sIdx a b₀ c₀) * e2
  · rintro ⟨hs, he, heq⟩
    have h0 := isXVec_segre (w := fun c => Z (sIdx a₀ b₀ c)) hs he
    rwa [← heq] at h0

lemma isXVec_decomp {Z : Fin 30 → ℂ} (hZ : IsXVec Z) (hne : Z ≠ 0) :
    ∃ (x : Fin 5 → ℂ) (y : Fin 3 → ℂ) (w : Fin 2 → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧ IsSigmaVec x ∧ IsEllVec y ∧ Z = segreVec x y w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [← sIdx_sUnidx i] at hi
  set a₀ := (sUnidx i).1; set b₀ := (sUnidx i).2.1; set c₀ := (sUnidx i).2.2
  let Z' := (Z (sIdx a₀ b₀ c₀))⁻¹ • Z
  have h1 : Z' (sIdx a₀ b₀ c₀) = 1 := inv_mul_cancel₀ hi
  obtain ⟨hs, he, heq⟩ := (isXVec_norm h1).mp (isXVec_smul hZ _)
  refine ⟨fun a => Z' (sIdx a b₀ c₀), fun b => Z' (sIdx a₀ b c₀),
    (Z (sIdx a₀ b₀ c₀)) • fun c => Z' (sIdx a₀ b₀ c),
    fun h => by have := congr_fun h a₀; simp [h1] at this,
    fun h => by have := congr_fun h b₀; simp [h1] at this,
    fun h => by have := congr_fun h c₀; simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one, Pi.zero_apply] at this; exact hi this,
    hs, he, ?_⟩
  ext j
  have hj := congr_fun heq j
  simp only [Z', segreVec, Pi.smul_apply, smul_eq_mul] at hj ⊢
  have : Z j = Z (sIdx a₀ b₀ c₀) * ((Z (sIdx a₀ b₀ c₀))⁻¹ * Z j) := by
    rw [mul_inv_cancel_left₀ hi]
  rw [this, hj]; ring

def XSet : Set (ProjSpace 29) := {p | IsXVec p.rep}

lemma isXVec_affineLift {p : ProjSpace 29} (hp : p ∈ XSet) {i : Fin 30} (hi : p.rep i ≠ 0) :
    IsXVec (affineLift i (affineCoords i p)) := by
  have heq : affineLift i (affineCoords i p) = (p.rep i)⁻¹ • p.rep := by
    ext k; have hk := congr_fun (rep_eq_smul_affineLift hi) k
    simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢; rw [hk, inv_mul_cancel_left₀ hi]
  rw [heq]; exact isXVec_smul hp _

lemma mem_XSet_mk {Z : Fin 30 → ℂ} (hZ : Z ≠ 0) :
    Projectivization.mk ℂ Z hZ ∈ XSet ↔ IsXVec Z := by
  obtain ⟨c, hc⟩ := rep_eq_unit_smul hZ
  refine ⟨fun h => ?_, fun h => by simpa only [XSet, Set.mem_ofPred_eq, hc] using isXVec_smul h c⟩
  simpa [hc, inv_smul_smul] using isXVec_smul h ((c⁻¹ : ℂˣ) : ℂ)

lemma xSet_homPolys :
    ∃ P : Finset (MvPolynomial (Fin 30) ℂ),
      (∀ f ∈ P, ∃ k : ℕ, f.IsHomogeneous k) ∧
      XSet = {p : ProjSpace 29 | ∀ f ∈ P, MvPolynomial.eval p.rep f = 0} := by
  classical
  let m1 : Fin 5 × Fin 5 × Fin 3 × Fin 3 × Fin 2 × Fin 2 → MvPolynomial (Fin 30) ℂ :=
    fun ⟨a₁, a₂, b₁, b₂, c₁, c₂⟩ =>
      MvPolynomial.X (sIdx a₁ b₁ c₁) * MvPolynomial.X (sIdx a₂ b₂ c₂) -
        MvPolynomial.X (sIdx a₁ b₂ c₂) * MvPolynomial.X (sIdx a₂ b₁ c₁)
  let m2 : Fin 5 × Fin 3 × Fin 3 × Fin 2 × Fin 2 → MvPolynomial (Fin 30) ℂ :=
    fun ⟨a, b₁, b₂, c₁, c₂⟩ =>
      MvPolynomial.X (sIdx a b₁ c₁) * MvPolynomial.X (sIdx a b₂ c₂) -
        MvPolynomial.X (sIdx a b₁ c₂) * MvPolynomial.X (sIdx a b₂ c₁)
  let sq : Fin 4 × Fin 3 × Fin 2 → MvPolynomial (Fin 30) ℂ := fun ⟨r, b, c⟩ =>
    let v : Fin 5 → MvPolynomial (Fin 30) ℂ := fun a => MvPolynomial.X (sIdx a b c)
    match r with
    | 0 => v 0 * v 2 - v 1 ^ 2
    | 1 => v 1 * v 3 - v 2 ^ 2
    | 2 => v 0 * v 3 - v 1 * v 2
    | 3 => v 4 ^ 2 - v 0 ^ 2 + v 3 ^ 2
  let eqp : Fin 5 × Fin 2 → MvPolynomial (Fin 30) ℂ := fun ⟨a, c⟩ =>
    let v : Fin 3 → MvPolynomial (Fin 30) ℂ := fun b => MvPolynomial.X (sIdx a b c)
    v 1 ^ 2 * v 2 - v 0 ^ 3 + v 2 ^ 3
  have hX1 : ∀ i : Fin 30, (MvPolynomial.X i : MvPolynomial (Fin 30) ℂ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ
  have h2mul : ∀ i j : Fin 30,
      (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 30) ℂ).IsHomogeneous 2 :=
    fun i j => by simpa using (hX1 i).mul (hX1 j)
  have h2pow : ∀ i : Fin 30,
      ((MvPolynomial.X i : MvPolynomial (Fin 30) ℂ) ^ 2).IsHomogeneous 2 :=
    fun i => by simpa using (hX1 i).pow 2
  have h3pow : ∀ i : Fin 30,
      ((MvPolynomial.X i : MvPolynomial (Fin 30) ℂ) ^ 3).IsHomogeneous 3 :=
    fun i => by simpa using (hX1 i).pow 3
  let P : Finset (MvPolynomial (Fin 30) ℂ) :=
    Finset.univ.image m1 ∪ Finset.univ.image m2 ∪ Finset.univ.image sq ∪ Finset.univ.image eqp
  refine ⟨P, ?_, ?_⟩
  · intro f hf
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨⟨r, b, c⟩, rfl⟩) | ⟨⟨a, c⟩, rfl⟩
    · exact ⟨2, (h2mul _ _).sub (h2mul _ _)⟩
    · exact ⟨2, (h2mul _ _).sub (h2mul _ _)⟩
    · refine ⟨2, ?_⟩
      fin_cases r
      · exact (h2mul _ _).sub (h2pow _)
      · exact (h2mul _ _).sub (h2pow _)
      · exact (h2mul _ _).sub (h2mul _ _)
      · exact ((h2pow _).sub (h2pow _)).add (h2pow _)
    · have h21 : ((MvPolynomial.X (sIdx a 1 c) : MvPolynomial (Fin 30) ℂ) ^ 2 * MvPolynomial.X (sIdx a 2 c)).IsHomogeneous 3 := by simpa using (h2pow _).mul (hX1 _)
      exact ⟨3, (h21.sub (h3pow _)).add (h3pow _)⟩
  · ext p
    have hmemP : ∀ f, f ∈ P ↔
        (∃ t, m1 t = f) ∨ (∃ t, m2 t = f) ∨ (∃ t, sq t = f) ∨ (∃ t, eqp t = f) := by
      intro f
      simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, or_assoc]
    change IsXVec p.rep ↔ ∀ f ∈ P, MvPolynomial.eval p.rep f = 0
    simp_rw [hmemP]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ f (⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨⟨r, b, c⟩, rfl⟩ | ⟨⟨a, c⟩, rfl⟩)
      · simpa only [m1, map_sub, map_mul, MvPolynomial.eval_X] using h1 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
      · simpa only [m2, map_sub, map_mul, MvPolynomial.eval_X] using h2 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
      · rcases h3 b c with ⟨s0, s1, s2, s3⟩
        fin_cases r <;> simpa only [sq, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X]
      · simpa only [eqp, IsEllVec, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X] using h4 a c
    · intro hall
      refine ⟨fun a₁ a₂ b₁ b₂ c₁ c₂ => by
          simpa only [m1, map_sub, map_mul, MvPolynomial.eval_X] using
            hall _ (Or.inl ⟨(a₁, a₂, b₁, b₂, c₁, c₂), rfl⟩),
        fun a b₁ b₂ c₁ c₂ => by
          simpa only [m2, map_sub, map_mul, MvPolynomial.eval_X] using
            hall _ (Or.inr (Or.inl ⟨(a, b₁, b₂, c₁, c₂), rfl⟩)),
        fun b c => ⟨
          by simpa only [sq, map_sub, map_mul, map_pow, MvPolynomial.eval_X] using
            hall _ (Or.inr (Or.inr (Or.inl ⟨(0, b, c), rfl⟩))),
          by simpa only [sq, map_sub, map_mul, map_pow, MvPolynomial.eval_X] using
            hall _ (Or.inr (Or.inr (Or.inl ⟨(1, b, c), rfl⟩))),
          by simpa only [sq, map_sub, map_mul, map_pow, MvPolynomial.eval_X] using
            hall _ (Or.inr (Or.inr (Or.inl ⟨(2, b, c), rfl⟩))),
          by simpa only [sq, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X] using
            hall _ (Or.inr (Or.inr (Or.inl ⟨(3, b, c), rfl⟩)))⟩,
        fun a c => by
          simpa only [eqp, IsEllVec, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X] using
            hall _ (Or.inr (Or.inr (Or.inr ⟨(a, c), rfl⟩)))⟩

lemma isOpenQuotientMap_mk' (N : ℕ) :
    IsOpenQuotientMap (Projectivization.mk' ℂ : {v : Fin (N + 1) → ℂ // v ≠ 0} → ProjSpace N) := by
  refine ⟨fun p => ⟨⟨p.rep, p.rep_nonzero⟩, Projectivization.mk_rep p⟩, continuous_mk' N, ?_⟩
  intro U hU
  change IsOpen (Projectivization.mk' ℂ ⁻¹' (Projectivization.mk' ℂ '' U))
  have heq : Projectivization.mk' ℂ ⁻¹' (Projectivization.mk' ℂ '' U) =
      ⋃ c : ℂˣ, (fun v : {w : Fin (N + 1) → ℂ // w ≠ 0} =>
        (⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ : {w : Fin (N + 1) → ℂ // w ≠ 0})) ⁻¹' U := by
    ext v; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Projectivization.mk'_eq_mk]
    constructor
    · rintro ⟨u, huU, heq⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ u.1 v.1 u.2 v.2).mp heq
      exact ⟨c, by convert huU; ext k; exact congr_fun hc k⟩
    · rintro ⟨c, hcU⟩
      exact ⟨⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩, hcU,
        projMk_eq_of_smul _ _ c.ne_zero rfl⟩
  rw [heq]
  exact isOpen_iUnion fun c : ℂˣ => hU.preimage
    (Continuous.subtype_mk ((@continuous_const _ ℂ _ _ (c : ℂ)).smul continuous_subtype_val) _)

lemma isConnected_XSet : IsConnected XSet := by
  let S : Set (ProjSpace 4 × ProjSpace 2 × ProjSpace 1) :=
    SigmaSet ×ˢ (EllSet ×ˢ (Set.univ : Set (ProjSpace 1)))
  have hS : IsConnected S :=
    isConnected_SigmaSet.prod (isConnected_EllSet.prod isConnected_proj1)
  let ψ : ProjSpace 4 × ProjSpace 2 × ProjSpace 1 → ProjSpace 29 := fun ⟨p, q, r⟩ =>
    Projectivization.mk ℂ (segreVec p.rep q.rep r.rep)
      (segreVec_ne_zero p.rep_nonzero q.rep_nonzero r.rep_nonzero)
  have hψ : Continuous ψ := by
    let V (n : ℕ) := {v : Fin (n + 1) → ℂ // v ≠ 0}
    have hqprod : IsOpenQuotientMap
        (fun t : V 4 × V 2 × V 1 =>
          (Projectivization.mk' ℂ t.1, Projectivization.mk' ℂ t.2.1, Projectivization.mk' ℂ t.2.2)) :=
      (isOpenQuotientMap_mk' 4).prodMap ((isOpenQuotientMap_mk' 2).prodMap (isOpenQuotientMap_mk' 1))
    rw [hqprod.isQuotientMap.continuous_iff]
    let raw : V 4 × V 2 × V 1 → ProjSpace 29 := fun t =>
      Projectivization.mk ℂ (segreVec t.1.1 t.2.1.1 t.2.2.1)
        (segreVec_ne_zero t.1.2 t.2.1.2 t.2.2.2)
    have heq : ψ ∘ (fun t : V 4 × V 2 × V 1 =>
        (Projectivization.mk' ℂ t.1, Projectivization.mk' ℂ t.2.1, Projectivization.mk' ℂ t.2.2)) =
        raw := by
      ext ⟨x, y, w⟩
      simp only [Function.comp_apply, ψ, raw, Projectivization.mk'_eq_mk]
      obtain ⟨cx, hcx⟩ := rep_eq_unit_smul x.2
      obtain ⟨cy, hcy⟩ := rep_eq_unit_smul y.2
      obtain ⟨cw, hcw⟩ := rep_eq_unit_smul w.2
      refine projMk_eq_of_smul _ _ (mul_ne_zero (mul_ne_zero cx.ne_zero cy.ne_zero) cw.ne_zero) ?_
      ext i; simp only [segreVec, hcx, hcy, hcw, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    refine continuous_projMk _ (continuous_pi fun i => ?_) _
    simp only [segreVec]
    have c1 : Continuous (fun q : {v : Fin 5 → ℂ // v ≠ 0} × {v : Fin 3 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} => q.1.1 (sUnidx i).1) :=
      (continuous_apply (A := fun _ : Fin 5 => ℂ) _).comp (continuous_subtype_val.comp continuous_fst)
    have c2 : Continuous (fun q : {v : Fin 5 → ℂ // v ≠ 0} × {v : Fin 3 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} => q.2.1.1 (sUnidx i).2.1) :=
      (continuous_apply (A := fun _ : Fin 3 => ℂ) _).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have c3 : Continuous (fun q : {v : Fin 5 → ℂ // v ≠ 0} × {v : Fin 3 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} => q.2.2.1 (sUnidx i).2.2) :=
      (continuous_apply (A := fun _ : Fin 2 => ℂ) _).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    exact (c1.mul c2).mul c3
  have himg : ψ '' S = XSet := by
    ext p; constructor
    · rintro ⟨⟨p1, p2, p3⟩, ⟨h1, h2, _⟩, rfl⟩
      exact (mem_XSet_mk _).mpr (isXVec_segre h1 h2)
    · intro hp
      obtain ⟨x, y, w, hx, hy, hw, hs, he, heq⟩ := isXVec_decomp hp p.rep_nonzero
      refine ⟨(Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy, Projectivization.mk ℂ w hw),
        ⟨(mem_SigmaSet_mk hx).mpr hs, (mem_EllSet_mk hy).mpr he, trivial⟩, ?_⟩
      simp only [ψ]
      obtain ⟨cx, hcx⟩ := rep_eq_unit_smul hx
      obtain ⟨cy, hcy⟩ := rep_eq_unit_smul hy
      obtain ⟨cw, hcw⟩ := rep_eq_unit_smul hw
      refine (projMk_eq_of_smul _ p.rep_nonzero
        (mul_ne_zero (mul_ne_zero cx.ne_zero cy.ne_zero) cw.ne_zero) ?_).trans
        (Projectivization.mk_rep p)
      ext i; simp only [heq, segreVec, hcx, hcy, hcw, Pi.smul_apply, smul_eq_mul]; ring
  rw [← himg]
  exact hS.image ψ hψ.continuousOn

/-- Index `j : Fin 29` corresponding to `i ≠ i₀` under `i₀.succAbove`. -/
def predIdx {N : ℕ} (i₀ i : Fin (N + 1)) (h : i ≠ i₀) : Fin N :=
  if hlt : i.1 < i₀.1 then ⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₀.2)⟩
  else ⟨i.1 - 1, by have : i.1 ≠ i₀.1 := Fin.val_ne_of_ne h; omega⟩

@[simp] lemma succAbove_predIdx {N : ℕ} (i₀ i : Fin (N + 1)) (h : i ≠ i₀) :
    i₀.succAbove (predIdx i₀ i h) = i := by
  have hne : i.1 ≠ i₀.1 := Fin.val_ne_of_ne h
  by_cases hlt : i.1 < i₀.1
  · have hcs : (predIdx i₀ i h).castSucc < i₀ := by
      change (predIdx i₀ i h).1 < i₀.1; simp [predIdx, hlt]
    rw [Fin.succAbove_of_castSucc_lt _ _ hcs]; ext; simp [predIdx, hlt]
  · have hle : i₀ ≤ (predIdx i₀ i h).castSucc := by
      change i₀.1 ≤ (predIdx i₀ i h).1; simp [predIdx, hlt]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp [predIdx, hlt]; omega

lemma isSmoothProjVariety_XSet : IsSmoothProjVariety 29 3 XSet := by
  refine ⟨by norm_num, isConnected_XSet, xSet_homPolys, ?_⟩
  intro p hp i hi
  obtain ⟨x, y, w, hx, hy, hw, hs, he, hrep⟩ := isXVec_decomp hp p.rep_nonzero
  obtain ⟨a, ha⟩ : ∃ a : Bool, x (sigChart a) ≠ 0 := by
    rcases isSigmaVec_cover hs hx with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨b, hb, kB, hkB, WB, VB, γB, hWB, hVB, hynVB, hmapsB, hdiffB, hspecB, honB⟩ :=
    ell_local_param he hy
  obtain ⟨c, hc⟩ : ∃ c : Bool, w (p1Chart c) ≠ 0 := by
    by_cases h0 : w 0 ≠ 0
    · exact ⟨false, h0⟩
    · push Not at h0
      exact ⟨true, fun h1 => hw (by ext r; fin_cases r <;> assumption)⟩
  let a₀ := sigChart a; let b₀ := ellChart b; let c₀ := p1Chart c
  let i₀ := sIdx a₀ b₀ c₀
  have hi₀ : p.rep i₀ ≠ 0 := by
    rw [hrep, segreVec_sIdx]; exact mul_ne_zero (mul_ne_zero ha hb) hc
  let xn := projNorm a₀ x
  let yn := projNorm b₀ y
  let wn := projNorm c₀ w
  have hxn : IsSigmaVec xn := isSigmaVec_projNorm _ hs
  have hxn1 : xn a₀ = 1 := div_self ha
  obtain ⟨kA, hkA, WA, VA, γA, hWA, hVA, hxnVA, hmapsA, hdiffA, hspecA, honA⟩ :=
    sigma_local_param a hxn hxn1
  let kC := p1Chart (!c)
  have hkC : kC ≠ c₀ := by dsimp only [kC, c₀]; cases c <;> simp [p1Chart]
  let γC : ℂ → Fin 2 → ℂ := fun z r => if r = c₀ then 1 else z
  have hjA : sIdx kA b₀ c₀ ≠ i₀ := fun h => hkA (sIdx_inj h).1
  have hjB : sIdx a₀ kB c₀ ≠ i₀ := fun h => hkB (sIdx_inj h).2.1
  have hjC : sIdx a₀ b₀ kC ≠ i₀ := fun h => hkC (sIdx_inj h).2.2
  let k : Fin 3 → Fin 29 :=
    ![predIdx i₀ (sIdx kA b₀ c₀) hjA,
      predIdx i₀ (sIdx a₀ kB c₀) hjB,
      predIdx i₀ (sIdx a₀ b₀ kC) hjC]
  have hinj : Function.Injective k := by
    intro s₁ s₂ hs'
    have := congr_arg i₀.succAbove hs'
    fin_cases s₁ <;> fin_cases s₂ <;> simp only [k, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, succAbove_predIdx] at this ⊢
    · exact absurd (sIdx_inj this).1 hkA
    · exact absurd (sIdx_inj this).1 hkA
    · exact absurd (sIdx_inj this).1.symm hkA
    · exact absurd (sIdx_inj this).2.1 hkB
    · exact absurd (sIdx_inj this).1.symm hkA
    · exact absurd (sIdx_inj this).2.1.symm hkB
  let slA : (Fin 29 → ℂ) → (Fin 5 → ℂ) := fun z r => affineLift i₀ z (sIdx r b₀ c₀)
  let slB : (Fin 29 → ℂ) → (Fin 3 → ℂ) := fun z s => affineLift i₀ z (sIdx a₀ s c₀)
  let W : Set (Fin 3 → ℂ) := {t | t 0 ∈ WA ∧ t 1 ∈ WB}
  let U : Set (Fin 29 → ℂ) := {z | slA z ∈ VA ∧ slB z ∈ VB}
  have hW : IsOpen W := (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 0) hWA).inter (IsOpen.preimage (continuous_apply (A := fun _ => ℂ) 1) hWB)
  have hU : IsOpen U :=
    (hVA.preimage (continuous_pi fun r => (differentiable_affineLift_coord i₀ _).continuous)).inter
      (hVB.preimage (continuous_pi fun s => (differentiable_affineLift_coord i₀ _).continuous))
  have hslA_p : slA (affineCoords i₀ p) = xn := by
    ext r; have := congr_fun (rep_eq_smul_affineLift hi₀) (sIdx r b₀ c₀)
    have hi₀' : x a₀ * y b₀ * w c₀ ≠ 0 := by simpa [hrep, i₀, segreVec] using hi₀
    simp only [hrep, segreVec_sIdx, Pi.smul_apply, smul_eq_mul, i₀, slA, xn, projNorm] at this ⊢
    apply mul_left_cancel₀ hi₀'; rw [← this]; rw [show x a₀ * y b₀ * w c₀ * (x r / x a₀) = y b₀ * w c₀ * (x a₀ * (x r / x a₀)) by ring, mul_div_cancel₀ _ ha]; ring
  have hslB_p : slB (affineCoords i₀ p) = yn := by
    ext s; have := congr_fun (rep_eq_smul_affineLift hi₀) (sIdx a₀ s c₀)
    have hi₀' : x a₀ * y b₀ * w c₀ ≠ 0 := by simpa [hrep, i₀, segreVec] using hi₀
    simp only [hrep, segreVec_sIdx, Pi.smul_apply, smul_eq_mul, i₀, slB, yn, projNorm] at this ⊢
    apply mul_left_cancel₀ hi₀'; rw [← this]; rw [show x a₀ * y b₀ * w c₀ * (y s / y b₀) = x a₀ * w c₀ * (y b₀ * (y s / y b₀)) by ring, mul_div_cancel₀ _ hb]; ring
  let γ : (Fin 3 → ℂ) → (Fin 29 → ℂ) := fun t j =>
    segreVec (γA (t 0)) (γB (t 1)) (γC (t 2)) (i₀.succAbove j)
  have hγ : DifferentiableOn ℂ γ W := fun t ht =>
    differentiableWithinAt_pi.mpr fun j => by
      simp only [γ, segreVec]
      have hdA : DifferentiableWithinAt ℂ (fun t : Fin 3 → ℂ => γA (t 0) (sUnidx (i₀.succAbove j)).1) W t :=
        (((differentiableAt_pi.mp (hdiffA.differentiableAt (hWA.mem_nhds ht.1))) _).comp t
          (ContinuousLinearMap.proj (R := ℂ) 0).differentiableAt).differentiableWithinAt
      have hdB : DifferentiableWithinAt ℂ (fun t : Fin 3 → ℂ => γB (t 1) (sUnidx (i₀.succAbove j)).2.1) W t :=
        (((differentiableAt_pi.mp (hdiffB.differentiableAt (hWB.mem_nhds ht.2))) _).comp t
          (ContinuousLinearMap.proj (R := ℂ) 1).differentiableAt).differentiableWithinAt
      have hdC : DifferentiableWithinAt ℂ (fun t : Fin 3 → ℂ => γC (t 2) (sUnidx (i₀.succAbove j)).2.2) W t := by
        simp only [γC]; split_ifs
        · exact differentiableWithinAt_const 1
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).differentiableAt.differentiableWithinAt
      exact (hdA.mul hdB).mul hdC
  have hlift_γ : ∀ t ∈ W, affineLift i₀ (γ t) = segreVec (γA (t 0)) (γB (t 1)) (γC (t 2)) := by
    intro t ht; ext l
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i₀ l
    · simp [affineLift_self, i₀, a₀, b₀, c₀, segreVec, (hspecA _ ht.1).2.1, (hspecB _ ht.2).2.1, γC]
    · simp [affineLift_succAbove, γ]
  let G : LocalSubmGraph 29 3 XSet i₀ p :=
    { hd := by norm_num
      k := k
      inj_k := hinj
      W := W
      U := U
      γ := γ
      isOpen_W := hW
      isOpen_U := hU
      mem_U := ⟨by simpa [hslA_p] using hxnVA, by simpa [hslB_p] using hynVB⟩
      maps_W := fun z hz =>
        ⟨by have hm := hmapsA _ hz.1; simpa only [k, slA, Matrix.cons_val_zero, ← affineLift_succAbove i₀ z (predIdx i₀ (sIdx kA b₀ c₀) hjA), succAbove_predIdx] using hm,
         by have hm := hmapsB _ hz.2; simpa only [k, slB, Matrix.cons_val_one, Matrix.cons_val_zero, ← affineLift_succAbove i₀ z (predIdx i₀ (sIdx a₀ kB c₀) hjB), succAbove_predIdx] using hm⟩
      diff_γ := hγ
      coord_k := fun t ht s => by
        have hA1 : γA (t 0) a₀ = 1 := (hspecA _ ht.1).2.1
        have hB1 : γB (t 1) b₀ = 1 := (hspecB _ ht.2).2.1
        fin_cases s <;> simp [γ, k, (hspecA _ ht.1).1, (hspecB _ ht.2).1, hA1, hB1, γC, hkC]
      in_M := fun t ht => by
        rw [mkLift, mem_XSet_mk, hlift_γ t ht]
        exact isXVec_segre (hspecA _ ht.1).2.2 (hspecB _ ht.2).2.2
      on_M := fun q hqX hqi₀ hqU => by
        let Z := affineLift i₀ (affineCoords i₀ q)
        have hZX : IsXVec Z := isXVec_affineLift hqX hqi₀
        obtain ⟨hsZ, heZ, hZeq⟩ := (isXVec_norm (affineLift_self i₀ _)).mp hZX
        have hAeq : γA (affineCoords i₀ q (k 0)) = slA (affineCoords i₀ q) := by
          have hm := honA _ hqU.1 hsZ (affineLift_self i₀ _); simpa only [k, slA, Matrix.cons_val_zero, ← affineLift_succAbove i₀ (affineCoords i₀ q) (predIdx i₀ (sIdx kA b₀ c₀) hjA), succAbove_predIdx] using hm
        have hBeq : γB (affineCoords i₀ q (k 1)) = slB (affineCoords i₀ q) := by
          have hm := honB _ hqU.2 heZ (affineLift_self i₀ _); simpa only [k, slB, Matrix.cons_val_one, Matrix.cons_val_zero, ← affineLift_succAbove i₀ (affineCoords i₀ q) (predIdx i₀ (sIdx a₀ kB c₀) hjB), succAbove_predIdx] using hm
        have hCeq : γC (affineCoords i₀ q (k 2)) = fun r => Z (sIdx a₀ b₀ r) := by
          ext r; simp only [γC, k, Matrix.cons_val]; split_ifs with hr
          · subst hr; exact (affineLift_self i₀ _).symm
          · have hrc : r = kC := by dsimp only [c₀, kC] at *; fin_cases r <;> cases c <;> simp [p1Chart] at hr ⊢
            subst hrc; rw [← affineLift_succAbove i₀ (affineCoords i₀ q) (predIdx i₀ (sIdx a₀ b₀ kC) hjC)]; rw [succAbove_predIdx]
        ext j
        have := congr_fun hZeq (i₀.succAbove j)
        simp only [affineLift_succAbove] at this
        rw [this]; simp only [γ, hAeq, hBeq, hCeq, slA, slB, Z] }
  obtain ⟨U₀, g₀, hU₀, hp₀, hg₀, hz₀, hsurj₀⟩ := G.submersion
  exact submersion_transfer hi₀ hi hU₀ hp₀ hg₀ hz₀ hsurj₀

/-! ### Section 4. The singular holomorphic foliation `F` by curves on `X` -/

def singSet : Set (ProjSpace 29) :=
  {p ∈ XSet | (∀ b c, p.rep (sIdx 0 b c) = 0) ∧ (∀ a b, p.rep (sIdx a b 0) = 0)}

lemma singSet_decomp {p : ProjSpace 29} :
    p ∈ singSet ↔
      ∃ (v : ℂ) (y : Fin 3 → ℂ), v ^ 2 = -1 ∧ y ≠ 0 ∧ IsEllVec y ∧
        ∃ hne, p = Projectivization.mk ℂ (segreVec (sigVec 0 v) y ![0, 1]) hne := by
  constructor
  · rintro ⟨hpX, h0, hw0⟩
    obtain ⟨x, y, w, hx, hy, hw, hs, he, hrep⟩ := isXVec_decomp hpX p.rep_nonzero
    obtain ⟨b₁, hb₁⟩ := Function.ne_iff.mp hy
    obtain ⟨c₁, hc₁⟩ := Function.ne_iff.mp hw
    have hx0 : x 0 = 0 := by
      have := h0 b₁ c₁; rw [hrep, segreVec_sIdx] at this
      rcases mul_eq_zero.mp this with h' | h'
      · exact (mul_eq_zero.mp h').resolve_right hb₁
      · exact absurd h' hc₁
    have hx3 : x 3 ≠ 0 := fun h3 => (isSigmaVec_x3_zero hs hx h3).1 hx0
    have hw0' : w 0 = 0 := by
      have := hw0 3 b₁; rw [hrep, segreVec_sIdx] at this
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hx3 hb₁)
    have hw1 : w 1 ≠ 0 := fun h1 => hw (by ext r; fin_cases r <;> assumption)
    let xn := projNorm 3 x
    have hxn : IsSigmaVec xn := isSigmaVec_projNorm _ hs
    obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 (div_self hx3)).mp hxn
    have hu : xn 2 = 0 := eq_zero_of_pow_eq_zero (by simp [xn, projNorm, hx0] at g0; exact g0.symm)
    have hv : xn 4 ^ 2 = -1 := by simpa [hu] using g4
    have hne' : segreVec (sigVec 0 (xn 4)) y ![0, 1] ≠ 0 :=
      segreVec_ne_zero (sigVec_ne_zero _ _) hy (by simp)
    refine ⟨xn 4, y, hv, hy, he, hne', ?_⟩
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (x 3 * w 1) (mul_ne_zero hx3 hw1), ?_⟩
    ext i; rw [← sIdx_sUnidx i]
    set a := (sUnidx i).1; set b := (sUnidx i).2.1; set c := (sUnidx i).2.2
    have hxa : x a = x 3 * sigVec 0 (xn 4) a := by
      have : xn a = sigVec 0 (xn 4) a := by
        have hx31 : xn 3 = 1 := div_self hx3
        exact (show ∀ a' : Fin 5, xn a' = sigVec 0 (xn 4) a' from fun a' => by fin_cases a' <;> simp [sigVec, g0, g1, hu, hx31]) a
      rw [← this]; simp [xn, projNorm, mul_div_cancel₀ _ hx3]
    have hwc : w c = w 1 * (![0, 1] : Fin 2 → ℂ) c := (show ∀ c' : Fin 2, w c' = w 1 * (![0, 1] : Fin 2 → ℂ) c' from fun c' => by fin_cases c' <;> simp [hw0']) c
    simp only [hrep, segreVec_sIdx, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0, hxa, hwc]; ring
  · rintro ⟨v, y, hv, _, he, hne, rfl⟩
    have hs : IsSigmaVec (sigVec 0 v) := isSigmaVec_sigVec (by simpa using hv)
    obtain ⟨c, hc⟩ := rep_eq_unit_smul hne
    refine ⟨(mem_XSet_mk hne).mpr (isXVec_segre hs he),
      fun b r => by rw [hc]; simp [segreVec, sigVec], fun a b => by rw [hc]; simp [segreVec]⟩

lemma isClosed_singSet : IsClosed singSet := by
  obtain ⟨P, hPh, hPX⟩ := xSet_homPolys
  rw [isClosed_proj_iff]
  have heq : {v : {w : Fin 30 → ℂ // w ≠ 0} | Projectivization.mk' ℂ v ∈ singSet} =
      (⋂ f ∈ P, {v | MvPolynomial.eval v.1 f = 0}) ∩
      (⋂ b : Fin 3, ⋂ c : Fin 2, {v | v.1 (sIdx 0 b c) = 0}) ∩
      (⋂ a : Fin 5, ⋂ b : Fin 3, {v | v.1 (sIdx a b 0) = 0}) := by
    ext ⟨v, hv⟩
    simp only [singSet, hPX, Projectivization.mk'_eq_mk, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, and_assoc]
    obtain ⟨u, hu⟩ := rep_eq_unit_smul hv
    have h1iff : (∀ f ∈ P, MvPolynomial.eval (Projectivization.mk ℂ v hv).rep f = 0) ↔
        ∀ f ∈ P, MvPolynomial.eval v f = 0 :=
      forall₂_congr fun f hf => by obtain ⟨k, hk⟩ := hPh f hf; exact hom_eval_eq_zero_iff hk hv
    have h2iff : (∀ (b : Fin 3) (c : Fin 2), (Projectivization.mk ℂ v hv).rep (sIdx 0 b c) = 0) ↔
        ∀ (b : Fin 3) (c : Fin 2), v (sIdx 0 b c) = 0 :=
      forall₂_congr fun b c => by simp [hu, u.ne_zero]
    have h3iff : (∀ (a : Fin 5) (b : Fin 3), (Projectivization.mk ℂ v hv).rep (sIdx a b 0) = 0) ↔
        ∀ (a : Fin 5) (b : Fin 3), v (sIdx a b 0) = 0 :=
      forall₂_congr fun a b => by simp [hu, u.ne_zero]
    rw [h1iff, h2iff, h3iff]
  rw [heq]
  refine ((isClosed_biInter fun f _ => isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const)
  exact (MvPolynomial.continuous_eval f).comp continuous_subtype_val

lemma codim_singSet : HasComplexCodimAtLeastTwo 29 3 singSet := by
  right
  refine ⟨by norm_num, {singSet}, by simp, ?_⟩
  intro M hM; rw [Finset.mem_singleton.mp hM]
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  intro p hp i hi
  obtain ⟨v₀, y, hv₀, hy, he, hne, hpeq⟩ := singSet_decomp.mp hp
  have hv₀ne : v₀ ≠ 0 := fun h0 => by simp [h0] at hv₀
  obtain ⟨b, hb, kB, hkB, WB, VB, γB, hWB, hVB, hynVB, hmapsB, hdiffB, hspecB, honB⟩ :=
    ell_local_param he hy
  let b₀ := ellChart b
  let i₀ := sIdx 3 b₀ 1
  have hi₀ : p.rep i₀ ≠ 0 := by
    rw [hpeq, mk_rep_ne_zero_iff]; simp [i₀, b₀, segreVec, sigVec, hb]
  have hjB : sIdx 3 kB 1 ≠ i₀ := fun h => hkB (sIdx_inj h).2.1
  let k : Fin 1 → Fin 29 := ![predIdx i₀ (sIdx 3 kB 1) hjB]
  let slB : (Fin 29 → ℂ) → (Fin 3 → ℂ) := fun z s => affineLift i₀ z (sIdx 3 s 1)
  let slv : (Fin 29 → ℂ) → ℂ := fun z => affineLift i₀ z (sIdx 4 b₀ 1)
  let U : Set (Fin 29 → ℂ) := {z | slB z ∈ VB ∧ dist (slv z) v₀ < ‖v₀‖}
  have hU : IsOpen U :=
    (hVB.preimage (continuous_pi fun s => (differentiable_affineLift_coord i₀ _).continuous)).inter
      (isOpen_lt ((differentiable_affineLift_coord i₀ _).continuous.dist continuous_const)
        continuous_const)
  have hslB_p : slB (affineCoords i₀ p) = projNorm b₀ y := by
    ext s; rw [hpeq]; simp only [slB]
    rcases Fin.eq_self_or_eq_succAbove i₀ (sIdx 3 s 1) with _he | ⟨j, _he⟩
    · have hs : s = b₀ := (sIdx_inj _he).2.1; rw [_he, affineLift_self, hs]; simp [projNorm, b₀, div_self hb]
    · rw [_he, affineLift_succAbove, affineCoords_mk hne i₀ (by simp [i₀, b₀, segreVec, sigVec, hb])]; dsimp only; rw [← _he]
      simp [i₀, b₀, segreVec, sigVec, projNorm]
  have hslv_p : slv (affineCoords i₀ p) = v₀ := by
    have hj4 : sIdx 4 b₀ 1 ≠ i₀ := fun h => by have := congr_arg Fin.val (sIdx_inj h).1; norm_num at this
    simp only [slv]; rw [← succAbove_predIdx i₀ (sIdx 4 b₀ 1) hj4, affineLift_succAbove, hpeq,
      affineCoords_mk hne i₀ (by simp [i₀, b₀, segreVec, sigVec, hb])]
    simp [i₀, b₀, segreVec, sigVec, mul_div_cancel_right₀ _ hb]
  let W : Set (Fin 1 → ℂ) := {t | t 0 ∈ WB}
  let γ : (Fin 1 → ℂ) → (Fin 29 → ℂ) := fun t j =>
    segreVec (sigVec 0 v₀) (γB (t 0)) ![0, 1] (i₀.succAbove j)
  have hγ : DifferentiableOn ℂ γ W := fun t ht =>
    differentiableWithinAt_pi.mpr fun j => by
      simp only [γ, segreVec]
      have hdB : DifferentiableWithinAt ℂ (fun t : Fin 1 → ℂ => γB (t 0) (sUnidx (i₀.succAbove j)).2.1) W t :=
        (((differentiableAt_pi.mp (hdiffB.differentiableAt (hWB.mem_nhds ht))) _).comp t
          (ContinuousLinearMap.proj (R := ℂ) 0).differentiableAt).differentiableWithinAt
      exact (hdB.const_mul _).mul_const _
  have hlift_γ : ∀ t ∈ W, affineLift i₀ (γ t) = segreVec (sigVec 0 v₀) (γB (t 0)) ![0, 1] := by
    intro t ht; ext l
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i₀ l
    · simp [affineLift_self, i₀, b₀, segreVec, sigVec, (hspecB _ ht).2.1]
    · simp [affineLift_succAbove, γ]
  let G : LocalSubmGraph 29 1 singSet i₀ p :=
    { hd := by norm_num
      k := k
      inj_k := Function.injective_of_subsingleton k
      W := W
      U := U
      γ := γ
      isOpen_W := hWB.preimage (continuous_apply 0)
      isOpen_U := hU
      mem_U := ⟨by simpa [hslB_p] using hynVB, by simp [hslv_p, norm_pos_iff.mpr hv₀ne]⟩
      maps_W := fun z hz => by have hm := hmapsB _ hz.1; simpa only [W, Set.mem_ofPred_eq, k, slB, Matrix.cons_val_zero, ← affineLift_succAbove i₀ z (predIdx i₀ (sIdx 3 kB 1) hjB), succAbove_predIdx] using hm
      diff_γ := hγ
      coord_k := fun t ht s => by
        fin_cases s; simp [γ, k, sigVec, (hspecB _ ht).1]
      in_M := fun t ht => by
        refine singSet_decomp.mpr ⟨v₀, γB (t 0), hv₀, ?_, (hspecB _ ht).2.2, ?_, ?_⟩
        · intro h0; have := congr_fun h0 b₀; simp [b₀, (hspecB _ ht).2.1] at this
        · exact hlift_γ t ht ▸ affineLift_ne_zero i₀ (γ t)
        · simp_rw [mkLift, hlift_γ t ht]
      on_M := fun q hqS hqi₀ hqU => by
        obtain ⟨v₁, y₁, hv₁, hy₁, he₁, hne₁, hqeq⟩ := singSet_decomp.mp hqS
        have hy₁b : y₁ b₀ ≠ 0 := by
          rw [hqeq, mk_rep_ne_zero_iff] at hqi₀; simp [i₀, sigVec] at hqi₀; exact hqi₀
        have hZ : affineLift i₀ (affineCoords i₀ q) =
            segreVec (sigVec 0 v₁) (projNorm b₀ y₁) ![0, 1] := by
          ext l; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i₀ l
          · simp [affineLift_self, i₀, sigVec, projNorm, div_self hy₁b]
          · rw [affineLift_succAbove, hqeq, affineCoords_mk hne₁ i₀ (by simp [i₀, b₀, segreVec, sigVec, hy₁b])]
            dsimp only; rw [← sIdx_sUnidx (i₀.succAbove j)]
            simp only [i₀, segreVec_sIdx, sigVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_one, projNorm, div_eq_mul_inv]; ring
        have hv1eq : v₁ = v₀ := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv₁.trans hv₀.symm) with rfl | rfl
          · rfl
          · have hdist := hqU.2
            have : slv (affineCoords i₀ q) = -v₀ := by
              simp [slv, hZ, sigVec, projNorm, div_self hy₁b]
            rw [this, dist_eq_norm, show -v₀ - v₀ = -(2 : ℂ) * v₀ by ring, norm_mul,
              show ‖-(2 : ℂ)‖ = 2 by norm_num] at hdist
            linarith [norm_pos_iff.mpr hv₀ne]
        subst hv1eq
        have hBeq : γB (affineCoords i₀ q (k 0)) = projNorm b₀ y₁ := by
          have hslq : slB (affineCoords i₀ q) = projNorm b₀ y₁ := by
            ext s; simp [slB, hZ, sigVec]
          have hyn1 : IsEllVec (projNorm b₀ y₁) := isEllVec_projNorm _ he₁
          have harg : affineCoords i₀ q (k 0) = projNorm b₀ y₁ kB := by
            have hm := congr_fun hslq kB; simpa only [k, slB, Matrix.cons_val_zero, ← affineLift_succAbove i₀ (affineCoords i₀ q) (predIdx i₀ (sIdx 3 kB 1) hjB), succAbove_predIdx] using hm
          rw [harg]; exact honB _ (hslq ▸ hqU.1) hyn1 (div_self hy₁b)
        ext j
        have := congr_fun hZ (i₀.succAbove j)
        rw [affineLift_succAbove] at this
        rw [this]; simp [γ, hBeq] }
  obtain ⟨U₀, g₀, hU₀, hp₀, hg₀, hz₀, hsurj₀⟩ := G.submersion
  exact submersion_transfer hi₀ hi hU₀ hp₀ hg₀ hz₀ hsurj₀

abbrev FolIdx : Type := Bool × Bool × Bool

def folChart (t : FolIdx) : Fin 30 :=
  sIdx (sigChart t.1) (ellChart t.2.1) (p1Chart t.2.2)

noncomputable def folFullVec (t : FolIdx) (z : Fin 29 → ℂ) : Fin 30 → ℂ :=
  let Z := affineLift (folChart t) z
  let a₀ := sigChart t.1; let b₀ := ellChart t.2.1; let c₀ := p1Chart t.2.2
  let x : Fin 5 → ℂ := fun a => Z (sIdx a b₀ c₀)
  let y : Fin 3 → ℂ := fun b => Z (sIdx a₀ b c₀)
  let w : Fin 2 → ℂ := fun c => Z (sIdx a₀ b₀ c)
  let s₁ : ℂ := if t.2.2 = false then 1 else w 0
  let s₂ : ℂ := if t.2.2 = false then w 1 else 1
  let dx : Fin 5 → ℂ := s₁ • sigVF t.1 x
  let dy : Fin 3 → ℂ := (s₂ * sigFactor t.1 x) • ellVF t.2.1 y
  fun i => (dx (sUnidx i).1 * y (sUnidx i).2.1 + x (sUnidx i).1 * dy (sUnidx i).2.1) *
    w (sUnidx i).2.2

noncomputable def folVec (t : FolIdx) (z : Fin 29 → ℂ) : Fin 29 → ℂ :=
  fun j => folFullVec t z ((folChart t).succAbove j)

lemma folFullVec_chart (t : FolIdx) (z : Fin 29 → ℂ) :
    folFullVec t z (folChart t) = 0 := by
  simp [folFullVec, folChart, sigVF_chart, ellVF_chart]

lemma differentiable_folVec (t : FolIdx) : Differentiable ℂ (folVec t) := by
  refine differentiable_pi.mpr fun j => ?_
  have hZ : ∀ l, Differentiable ℂ (fun z : Fin 29 → ℂ => affineLift (folChart t) z l) :=
    differentiable_affineLift_coord (folChart t)
  have hdx : ∀ a, Differentiable ℂ (fun z : Fin 29 → ℂ =>
      sigVF t.1 (fun r => affineLift (folChart t) z (sIdx r (ellChart t.2.1) (p1Chart t.2.2))) a) := by
    intro a; cases h1 : t.1 <;> fin_cases a <;> simp only [sigVF, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop (disch := trivial)
  have hdy : ∀ b, Differentiable ℂ (fun z : Fin 29 → ℂ =>
      ellVF t.2.1 (fun s => affineLift (folChart t) z (sIdx (sigChart t.1) s (p1Chart t.2.2))) b) := by
    intro b; cases h2 : t.2.1 <;> fin_cases b <;> simp only [ellVF,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop
  have hsf : Differentiable ℂ (fun z : Fin 29 → ℂ =>
      sigFactor t.1 (fun r => affineLift (folChart t) z (sIdx r (ellChart t.2.1) (p1Chart t.2.2)))) := by
    cases t.1 <;> simp only [sigFactor]
    · exact hZ _
    · exact differentiable_const 1
  have hs1 : Differentiable ℂ (fun z : Fin 29 → ℂ =>
      if t.2.2 = false then (1 : ℂ) else
        affineLift (folChart t) z (sIdx (sigChart t.1) (ellChart t.2.1) 0)) := by
    split_ifs; exacts [differentiable_const 1, hZ _]
  have hs2 : Differentiable ℂ (fun z : Fin 29 → ℂ =>
      if t.2.2 = false then
        affineLift (folChart t) z (sIdx (sigChart t.1) (ellChart t.2.1) 1) else (1 : ℂ)) := by
    split_ifs; exacts [hZ _, differentiable_const 1]
  simp only [folVec, folFullVec, Pi.smul_apply, smul_eq_mul]
  exact (((hs1.mul (hdx _)).mul (hZ _)).add ((hZ _).mul ((hs2.mul hsf).mul (hdy _)))).mul (hZ _)

/-- Local smooth curve in `Σ₂` with velocity `sigVF a x₀` at `x₀`. -/
lemma sigma_vf_curve (a : Bool) {x₀ : Fin 5 → ℂ} (hx₀ : IsSigmaVec x₀)
    (h1 : x₀ (sigChart a) = 1) :
    ∃ γ : ℂ → Fin 5 → ℂ, γ 0 = x₀ ∧ HasDerivAt γ (sigVF a x₀) 0 ∧
      ∀ᶠ τ in nhds (0 : ℂ), γ τ (sigChart a) = 1 ∧ IsSigmaVec (γ τ) := by
  cases a
  · simp only [sigChart] at h1 ⊢
    obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 h1).mp hx₀
    have hx₀eq : x₀ = sigVec (x₀ 2) (x₀ 4) := by
      ext r; fin_cases r <;> simp [sigVec, g0, g1, h1]
    by_cases hv : x₀ 4 ≠ 0
    · obtain ⟨B, _, hB, _, hcB, _, _, hval, hpow, _, hder⟩ :=
        nthRootFun_spec (n := 2) (by norm_num) hv
      let u : ℂ → ℂ := fun τ => x₀ 2 + (x₀ 4 / 2) * τ
      let f : ℂ → ℂ := fun τ => (u τ) ^ 6 - 1
      let v : ℂ → ℂ := fun τ => nthRootFun 2 (x₀ 4) (f τ)
      have hu : HasDerivAt u (x₀ 4 / 2) 0 := by
        simpa [u, mul_comm] using ((hasDerivAt_id (0 : ℂ)).const_mul (x₀ 4 / 2)).const_add (x₀ 2)
      have hf : HasDerivAt f (6 * x₀ 2 ^ 5 * (x₀ 4 / 2)) 0 := by
        simpa [f, u] using (hu.pow 6).sub_const 1
      have hf0 : f 0 = x₀ 4 ^ 2 := by simp [f, u, g4]
      have hvd : HasDerivAt v ((3 / 2 : ℂ) * x₀ 2 ^ 5) 0 := by
        have hc := (hf0 ▸ hder).comp 0 hf
        exact HasDerivAt.congr_deriv hc (by rw [hf0]; simp only [Nat.cast_ofNat]; field_simp [hv]; ring)
      have hv0 : v 0 = x₀ 4 := by simp [v, hf0, hval]
      refine ⟨fun τ => sigVec (u τ) (v τ), by simpa [u, hv0] using hx₀eq.symm, ?_, ?_⟩
      · refine hasDerivAt_pi.mpr fun r => ?_
        fin_cases r <;> simp only [sigVec, sigVF, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact (hu.pow 3).congr_deriv (by simp [u]; ring)
        · exact (hu.pow 2).congr_deriv (by simp [u]; ring)
        · exact (hu).congr_deriv (by ring)
        · exact (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_deriv (by ring)
        · exact (hvd).congr_deriv (by ring)
      · filter_upwards [hf.continuousAt.eventually (hB.mem_nhds (hf0 ▸ hcB))] with τ hτ
        exact ⟨rfl, isSigmaVec_sigVec (hpow (f τ) hτ).1⟩
    · push Not at hv
      have hu6 : x₀ 2 ^ 6 = 1 := by simp [hv] at g4; linear_combination -g4
      have hu0 : x₀ 2 ≠ 0 := fun h0 => by simp [h0] at hu6
      obtain ⟨B, _, hB, _, hcB, _, _, hval, hpow, _, hder⟩ :=
        nthRootFun_spec (n := 6) (by norm_num) hu0
      let v : ℂ → ℂ := fun τ => (3 / 2 : ℂ) * x₀ 2 ^ 5 * τ
      let f : ℂ → ℂ := fun τ => (v τ) ^ 2 + 1
      let u : ℂ → ℂ := fun τ => nthRootFun 6 (x₀ 2) (f τ)
      have hvd : HasDerivAt v ((3 / 2 : ℂ) * x₀ 2 ^ 5) 0 := by
        simpa [v] using (hasDerivAt_id (0 : ℂ)).const_mul ((3 / 2 : ℂ) * x₀ 2 ^ 5)
      have hfd : HasDerivAt f 0 0 := by
        exact ((hvd.pow 2).add_const 1).congr_deriv (by simp [v])
      have hf0 : f 0 = x₀ 2 ^ 6 := by simp [f, v, hu6]
      have hud : HasDerivAt u 0 0 := by
        exact ((hf0 ▸ hder).comp 0 hfd).congr_deriv (by simp)
      have hu_0 : u 0 = x₀ 2 := by simp [u, hf0, hval]
      refine ⟨fun τ => sigVec (u τ) (v τ), by simpa [hu_0, v, hv] using hx₀eq.symm, ?_, ?_⟩
      · refine hasDerivAt_pi.mpr fun r => ?_
        fin_cases r <;> simp only [sigVec, sigVF, hv, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact (hud.pow 3).congr_deriv (by ring)
        · exact (hud.pow 2).congr_deriv (by ring)
        · exact (hud).congr_deriv (by ring)
        · exact (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_deriv (by ring)
        · exact (hvd).congr_deriv (by ring)
      · filter_upwards [hfd.continuousAt.eventually (hB.mem_nhds (hf0 ▸ hcB))] with τ hτ
        refine ⟨rfl, isSigmaVec_sigVec ?_⟩
        rw [(hpow (f τ) hτ).1]; simp [f]
  · simp only [sigChart] at h1 ⊢
    obtain ⟨g2, g3, g4⟩ := (isSigmaVec_chart0 h1).mp hx₀
    have hx₀eq : x₀ = sigInfVec (x₀ 1) (x₀ 4) := by
      ext r; fin_cases r <;> simp [sigInfVec, h1, g2, g3]
    by_cases hw : x₀ 4 ≠ 0
    · obtain ⟨B, _, hB, _, hcB, _, _, hval, hpow, _, hder⟩ :=
        nthRootFun_spec (n := 2) (by norm_num) hw
      let t : ℂ → ℂ := fun τ => x₀ 1 + (-x₀ 4 / 2) * τ
      let f : ℂ → ℂ := fun τ => 1 - (t τ) ^ 6
      let w : ℂ → ℂ := fun τ => nthRootFun 2 (x₀ 4) (f τ)
      have htd : HasDerivAt t (-x₀ 4 / 2) 0 := by
        simpa [t] using ((hasDerivAt_id (0 : ℂ)).const_mul (-x₀ 4 / 2)).const_add (x₀ 1)
      have hfd : HasDerivAt f (-(6 * x₀ 1 ^ 5 * (-x₀ 4 / 2))) 0 := by
        simpa [f, t] using (htd.pow 6).const_sub 1
      have hf0 : f 0 = x₀ 4 ^ 2 := by simp [f, t, g4]
      have hwd : HasDerivAt w ((3 / 2 : ℂ) * x₀ 1 ^ 5) 0 := by
        exact HasDerivAt.congr_deriv ((hf0 ▸ hder).comp 0 hfd) (by rw [hf0]; simp only [Nat.cast_ofNat]; field_simp [hw]; ring)
      have hw0 : w 0 = x₀ 4 := by simp [w, hf0, hval]
      refine ⟨fun τ => sigInfVec (t τ) (w τ), by simpa [t, hw0] using hx₀eq.symm, ?_, ?_⟩
      · refine hasDerivAt_pi.mpr fun r => ?_
        fin_cases r <;> simp only [sigInfVec, sigVF, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_deriv (by ring)
        · exact (htd).congr_deriv (by ring)
        · exact (htd.pow 2).congr_deriv (by simp [t]; ring)
        · exact (htd.pow 3).congr_deriv (by simp [t]; ring)
        · exact (hwd).congr_deriv (by ring)
      · filter_upwards [hfd.continuousAt.eventually (hB.mem_nhds (hf0 ▸ hcB))] with τ hτ
        exact ⟨rfl, isSigmaVec_sigInfVec (hpow (f τ) hτ).1⟩
    · push Not at hw
      have ht6 : x₀ 1 ^ 6 = 1 := by simp [hw] at g4; linear_combination g4
      have ht0 : x₀ 1 ≠ 0 := fun h0 => by simp [h0] at ht6
      obtain ⟨B, _, hB, _, hcB, _, _, hval, hpow, _, hder⟩ :=
        nthRootFun_spec (n := 6) (by norm_num) ht0
      let w : ℂ → ℂ := fun τ => (3 / 2 : ℂ) * x₀ 1 ^ 5 * τ
      let f : ℂ → ℂ := fun τ => 1 - (w τ) ^ 2
      let t : ℂ → ℂ := fun τ => nthRootFun 6 (x₀ 1) (f τ)
      have hwd : HasDerivAt w ((3 / 2 : ℂ) * x₀ 1 ^ 5) 0 := by
        simpa [w] using (hasDerivAt_id (0 : ℂ)).const_mul ((3 / 2 : ℂ) * x₀ 1 ^ 5)
      have hfd : HasDerivAt f 0 0 := by
        exact ((hwd.pow 2).const_sub 1).congr_deriv (by simp [w])
      have hf0 : f 0 = x₀ 1 ^ 6 := by simp [f, w, ht6]
      have htd : HasDerivAt t 0 0 := by exact ((hf0 ▸ hder).comp 0 hfd).congr_deriv (by simp)
      have ht_0 : t 0 = x₀ 1 := by simp [t, hf0, hval]
      refine ⟨fun τ => sigInfVec (t τ) (w τ), by simpa [ht_0, w, hw] using hx₀eq.symm, ?_, ?_⟩
      · refine hasDerivAt_pi.mpr fun r => ?_
        fin_cases r <;> simp only [sigInfVec, sigVF, hw, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_deriv (by ring)
        · exact (htd).congr_deriv (by ring)
        · exact (htd.pow 2).congr_deriv (by ring)
        · exact (htd.pow 3).congr_deriv (by ring)
        · exact (hwd).congr_deriv (by ring)
      · filter_upwards [hfd.continuousAt.eventually (hB.mem_nhds (hf0 ▸ hcB))] with τ hτ
        refine ⟨rfl, isSigmaVec_sigInfVec ?_⟩
        rw [(hpow (f τ) hτ).1]; simp [f]

/-- Local smooth curve in `E` with velocity `ellVF b y₀` at `y₀`. -/
lemma ell_vf_curve (b : Bool) {y₀ : Fin 3 → ℂ} (hy₀ : IsEllVec y₀)
    (h1 : y₀ (ellChart b) = 1) :
    ∃ γ : ℂ → Fin 3 → ℂ, γ 0 = y₀ ∧ HasDerivAt γ (ellVF b y₀) 0 ∧
      ∀ᶠ τ in nhds (0 : ℂ), γ τ (ellChart b) = 1 ∧ IsEllVec (γ τ) := by
  have hbase : ∀ z₀ : Fin 3 → ℂ, IsEllVec z₀ → z₀ 2 = 1 →
      ∃ γ : ℂ → Fin 3 → ℂ, γ 0 = z₀ ∧ HasDerivAt γ (ellVF false z₀) 0 ∧
        ∀ᶠ τ in nhds (0 : ℂ), γ τ 2 = 1 ∧ IsEllVec (γ τ) := by
    intro z₀ hz₀ hz2
    have heq : z₀ 1 ^ 2 = z₀ 0 ^ 3 - 1 := by
      simp only [IsEllVec, hz2] at hz₀; linear_combination hz₀
    have hz₀eq : z₀ = ![z₀ 0, z₀ 1, 1] := by ext s; fin_cases s <;> simp [hz2]
    by_cases h1' : z₀ 1 ≠ 0
    · obtain ⟨B, _, hB, _, hcB, _, _, hval, hpow, _, hder⟩ :=
        nthRootFun_spec (n := 2) (by norm_num) h1'
      let a : ℂ → ℂ := fun τ => z₀ 0 + z₀ 1 * τ
      let f : ℂ → ℂ := fun τ => (a τ) ^ 3 - 1
      let β : ℂ → ℂ := fun τ => nthRootFun 2 (z₀ 1) (f τ)
      have had : HasDerivAt a (z₀ 1) 0 := by
        simpa [a] using ((hasDerivAt_id (0 : ℂ)).const_mul (z₀ 1)).const_add (z₀ 0)
      have hfd : HasDerivAt f (3 * z₀ 0 ^ 2 * z₀ 1) 0 := by
        simpa [f, a] using (had.pow 3).sub_const 1
      have hf0 : f 0 = z₀ 1 ^ 2 := by simp [f, a, heq]
      have hβd : HasDerivAt β ((3 / 2 : ℂ) * z₀ 0 ^ 2) 0 := by
        exact HasDerivAt.congr_deriv ((hf0 ▸ hder).comp 0 hfd) (by rw [hf0]; simp only [Nat.cast_ofNat]; field_simp [h1'])
      refine ⟨fun τ => ![a τ, β τ, 1], by simpa [a, β, hf0, hval] using hz₀eq.symm,
        hasDerivAt_pi.mpr fun s => by
          fin_cases s <;> simp only [ellVF
            ]
          · exact had
          · exact hβd
          · exact hasDerivAt_const (0 : ℂ) (1 : ℂ), ?_⟩
      filter_upwards [hfd.continuousAt.eventually (hB.mem_nhds (hf0 ▸ hcB))] with τ hτ
      refine ⟨rfl, ?_⟩
      have := (hpow (f τ) hτ).1
      simp only [IsEllVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f] at this ⊢
      linear_combination this
    · push Not at h1'
      have ha3 : z₀ 0 ^ 3 = 1 := by simp [h1'] at heq; linear_combination -heq
      have ha0 : z₀ 0 ≠ 0 := fun h0 => by simp [h0] at ha3
      obtain ⟨B, _, hB, _, hcB, _, _, hval, hpow, _, hder⟩ :=
        nthRootFun_spec (n := 3) (by norm_num) ha0
      let β : ℂ → ℂ := fun τ => (3 / 2 : ℂ) * z₀ 0 ^ 2 * τ
      let f : ℂ → ℂ := fun τ => (β τ) ^ 2 + 1
      let a : ℂ → ℂ := fun τ => nthRootFun 3 (z₀ 0) (f τ)
      have hβd : HasDerivAt β ((3 / 2 : ℂ) * z₀ 0 ^ 2) 0 := by
        simpa [β] using (hasDerivAt_id (0 : ℂ)).const_mul ((3 / 2 : ℂ) * z₀ 0 ^ 2)
      have hfd : HasDerivAt f 0 0 := HasDerivAt.congr_deriv ((hβd.pow 2).add_const 1) (by simp [β])
      have hf0 : f 0 = z₀ 0 ^ 3 := by simp [f, β, ha3]
      have had : HasDerivAt a 0 0 := by exact ((hf0 ▸ hder).comp 0 hfd).congr_deriv (by simp)
      refine ⟨fun τ => ![a τ, β τ, 1], by simpa [a, β, hf0, hval, h1'] using hz₀eq.symm,
        hasDerivAt_pi.mpr fun s => by
          fin_cases s <;> simp only [ellVF, h1'
            ]
          · exact had
          · exact hβd
          · exact hasDerivAt_const (0 : ℂ) (1 : ℂ), ?_⟩
      filter_upwards [hfd.continuousAt.eventually (hB.mem_nhds (hf0 ▸ hcB))] with τ hτ
      refine ⟨rfl, ?_⟩
      have := (hpow (f τ) hτ).1
      simp only [IsEllVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f] at this ⊢
      linear_combination -this
  cases b
  · exact hbase y₀ hy₀ h1
  · simp only [ellChart] at h1 ⊢
    by_cases h2 : y₀ 2 ≠ 0
    · let z₀ := projNorm 2 y₀
      have hz₀ : IsEllVec z₀ := isEllVec_projNorm _ hy₀
      have hz2 : z₀ 2 = 1 := div_self h2
      have hz1 : z₀ 1 ≠ 0 := by simp [z₀, projNorm, h1, h2]
      obtain ⟨γ₀, hγ0, hγd, hγev⟩ := hbase z₀ hz₀ hz2
      have hpn : projNorm 1 z₀ = y₀ := by
        ext s; simp [z₀, projNorm, h1, div_mul_cancel₀ _ h2]
      refine ⟨fun τ => projNorm 1 (γ₀ τ), by simp [hγ0, hpn], ?_, ?_⟩
      · have hd := hasDerivAt_projNorm 1 hγd (by simpa [hγ0] using hz1)
        rw [hγ0] at hd
        have htr := ellVF_trans false true hz₀ hz2 hz1; simp only [ellChart] at htr; rw [htr, hpn] at hd; exact hd
      · have hne1 : ∀ᶠ τ in nhds (0 : ℂ), γ₀ τ 1 ≠ 0 :=
          ((hasDerivAt_pi.mp hγd) 1).continuousAt.eventually (isOpen_ne.mem_nhds (by simpa [hγ0] using hz1))
        filter_upwards [hγev, hne1] with τ ⟨_, he⟩ h1ne
        exact ⟨div_self h1ne, isEllVec_projNorm _ he⟩
    · push Not at h2
      have h0 : y₀ 0 = 0 := eq_zero_of_pow_eq_zero (n := 3) (by have h' : y₀ 1 ^ 2 * y₀ 2 - y₀ 0 ^ 3 + y₀ 2 ^ 3 = 0 := hy₀; rw [h1, h2] at h'; linear_combination -h')
      have hy₀eq : y₀ = ![0, 1, 0] := by ext s; fin_cases s <;> simp [h0, h1, h2]
      obtain ⟨B, _, ψ, hB, _, h0B, _, _, hψ0, hψ, _, hder⟩ := cubic_local_inv
      let ξ : ℂ → ℂ := fun τ => -(1 / 2 : ℂ) * τ
      let f : ℂ → ℂ := fun τ => (ξ τ) ^ 3
      let ζ : ℂ → ℂ := fun τ => ψ (f τ)
      have hξd : HasDerivAt ξ (-(1 / 2 : ℂ)) 0 := by
        simpa [ξ] using (hasDerivAt_id (0 : ℂ)).const_mul (-(1 / 2 : ℂ))
      have hfd : HasDerivAt f 0 0 := by exact (hξd.pow 3).congr_deriv (by simp [ξ])
      have hζd : HasDerivAt ζ 0 0 := by
        have hf0' : f 0 = 0 := by simp [f, ξ]
        exact HasDerivAt.congr_deriv (HasDerivAt.comp (0 : ℂ) (hf0' ▸ hder 0 h0B) hfd) (by simp)
      refine ⟨fun τ => ![ξ τ, 1, ζ τ], by simpa [ξ, ζ, f, hψ0] using hy₀eq.symm,
        hasDerivAt_pi.mpr fun s => by
          fin_cases s <;> simp only [ellVF, h0, h2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact (hξd).congr_deriv (by ring)
          · exact hasDerivAt_const (0 : ℂ) (1 : ℂ)
          · exact HasDerivAt.congr_deriv hζd (by ring), ?_⟩
      filter_upwards [hfd.continuousAt.eventually (hB.mem_nhds (by simpa [f, ξ] using h0B))] with τ hτ
      refine ⟨rfl, ?_⟩
      have := (hψ (f τ) hτ).1
      simp only [IsEllVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f] at this ⊢
      linear_combination this

lemma folX_cocycle_calc (t₁ t₂ : FolIdx) {p : ProjSpace 29} (hp : p ∈ XSet)
    (hi₁ : p.rep (folChart t₁) ≠ 0) (hi₂ : p.rep (folChart t₂) ≠ 0) :
    let uA : (Fin 29 → ℂ) → ℂ := fun z =>
      if t₁.1 = t₂.1 then 1
      else if t₁.1 = false then
        affineLift (folChart t₁) z (sIdx 2 (ellChart t₁.2.1) (p1Chart t₁.2.2))
      else affineLift (folChart t₁) z (sIdx 1 (ellChart t₁.2.1) (p1Chart t₁.2.2))
    let uC : (Fin 29 → ℂ) → ℂ := fun z =>
      if t₁.2.2 = t₂.2.2 then 1
      else if t₁.2.2 = false then
        affineLift (folChart t₁) z (sIdx (sigChart t₁.1) (ellChart t₁.2.1) 1)
      else affineLift (folChart t₁) z (sIdx (sigChart t₁.1) (ellChart t₁.2.1) 0)
    uA (affineCoords (folChart t₁) p) * uC (affineCoords (folChart t₁) p) ≠ 0 ∧
      fderiv ℂ (chartTransition (folChart t₁) (folChart t₂)) (affineCoords (folChart t₁) p)
        (folVec t₁ (affineCoords (folChart t₁) p)) =
        (uA (affineCoords (folChart t₁) p) * uC (affineCoords (folChart t₁) p)) •
          folVec t₂ (affineCoords (folChart t₂) p) := by
  intro uA uC
  let z₁ := affineCoords (folChart t₁) p
  let Z₁ := affineLift (folChart t₁) z₁
  let a₁ := sigChart t₁.1; let b₁ := ellChart t₁.2.1; let c₁ := p1Chart t₁.2.2
  let a₂ := sigChart t₂.1; let b₂ := ellChart t₂.2.1; let c₂ := p1Chart t₂.2.2
  have hZ₁X : IsXVec Z₁ := isXVec_affineLift hp hi₁
  obtain ⟨hx₁, hy₁, hZ₁eq⟩ := (isXVec_norm (affineLift_self (folChart t₁) z₁)).mp hZ₁X
  set x₁ : Fin 5 → ℂ := fun a => Z₁ (sIdx a b₁ c₁)
  set y₁ : Fin 3 → ℂ := fun b => Z₁ (sIdx a₁ b c₁)
  set w₁ : Fin 2 → ℂ := fun c => Z₁ (sIdx a₁ b₁ c)
  have hx11 : x₁ a₁ = 1 := affineLift_self (folChart t₁) z₁
  have hy11 : y₁ b₁ = 1 := affineLift_self (folChart t₁) z₁
  have hw11 : w₁ c₁ = 1 := affineLift_self (folChart t₁) z₁
  have hZ₁2 : Z₁ (folChart t₂) ≠ 0 := affineLift_affineCoords_ne_zero hi₁ hi₂
  have hprod : x₁ a₂ * y₁ b₂ * w₁ c₂ ≠ 0 := by
    have he := congr_fun hZ₁eq (folChart t₂); dsimp only [Z₁] at he hZ₁2; rw [he] at hZ₁2; simpa [folChart, a₂, b₂, c₂, segreVec] using hZ₁2
  have hxa₂ : x₁ a₂ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hyb₂ : y₁ b₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hwc₂ : w₁ c₂ ≠ 0 := right_ne_zero_of_mul hprod
  obtain ⟨cA, hcA_eq, hcA_ne, hdx_tr, hsf_tr⟩ := sigVF_trans t₁.1 t₂.1 hx₁ hx11 hxa₂
  have huA_eq : uA z₁ = cA := hcA_eq.symm
  have hdy_tr := ellVF_trans t₁.2.1 t₂.2.1 hy₁ hy11 hyb₂
  have huC_ne : uC z₁ ≠ 0 := by
    have hwc₂' : Z₁ (sIdx a₁ b₁ (p1Chart t₂.2.2)) ≠ 0 := hwc₂
    cases hc1 : t₁.2.2 <;> cases hc2 : t₂.2.2 <;>
      simp only [uC, hc1, hc2, p1Chart, ↓reduceIte, reduceCtorEq] at hwc₂' ⊢
    exacts [one_ne_zero, hwc₂', hwc₂', one_ne_zero]
  refine ⟨mul_ne_zero (huA_eq ▸ hcA_ne) huC_ne, ?_⟩
  let s₁₁ : ℂ := if t₁.2.2 = false then 1 else w₁ 0
  let s₁₂ : ℂ := if t₁.2.2 = false then w₁ 1 else 1
  let w₂ := projNorm c₂ w₁
  let s₂₁ : ℂ := if t₂.2.2 = false then 1 else w₂ 0
  let s₂₂ : ℂ := if t₂.2.2 = false then w₂ 1 else 1
  have hs1_rel : s₁₁ = uC z₁ * s₂₁ := by
    have hwc₂' : w₁ (p1Chart t₂.2.2) ≠ 0 := hwc₂
    have hw11' : w₁ (p1Chart t₁.2.2) = 1 := hw11
    rw [show uC z₁ = if t₁.2.2 = t₂.2.2 then 1 else if t₁.2.2 = false then w₁ 1 else w₁ 0 from rfl]
    cases hc1 : t₁.2.2 <;> cases hc2 : t₂.2.2 <;>
      simp only [s₁₁, s₂₁, w₂, projNorm, c₂, p1Chart, hc1, hc2, ↓reduceIte, reduceCtorEq, one_mul, mul_one] at hwc₂' hw11' ⊢
    · rw [hw11']; exact (mul_div_cancel₀ _ hwc₂').symm
    · rw [hw11', div_one]
  have hs2_rel : s₁₂ = uC z₁ * s₂₂ := by
    have hwc₂' : w₁ (p1Chart t₂.2.2) ≠ 0 := hwc₂
    have hw11' : w₁ (p1Chart t₁.2.2) = 1 := hw11
    rw [show uC z₁ = if t₁.2.2 = t₂.2.2 then 1 else if t₁.2.2 = false then w₁ 1 else w₁ 0 from rfl]
    cases hc1 : t₁.2.2 <;> cases hc2 : t₂.2.2 <;>
      simp only [s₁₂, s₂₂, w₂, projNorm, c₂, p1Chart, hc1, hc2, ↓reduceIte, reduceCtorEq, one_mul, mul_one] at hwc₂' hw11' ⊢
    · rw [hw11', div_one]
    · rw [hw11']; exact (mul_div_cancel₀ _ hwc₂').symm
  -- Compute fderiv of chartTransition via linear curve z₁ + τ • v₁
  let v₁ := folVec t₁ z₁
  let dZ₁ := folFullVec t₁ z₁
  have hlift_d : HasDerivAt (fun τ : ℂ => affineLift (folChart t₁) (z₁ + τ • v₁)) dZ₁ 0 := by
    refine hasDerivAt_pi.mpr fun l => ?_
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove (folChart t₁) l
    · simp only [affineLift_self, dZ₁, folFullVec_chart]; exact hasDerivAt_const (0 : ℂ) (1 : ℂ)
    · simp only [affineLift_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁, folVec, dZ₁]
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (folFullVec t₁ z₁ ((folChart t₁).succAbove j))).const_add (z₁ j)
  have htr_d : HasDerivAt (fun τ : ℂ => chartTransition (folChart t₁) (folChart t₂) (z₁ + τ • v₁))
      (fun j => projDNorm (folChart t₂) Z₁ dZ₁ ((folChart t₂).succAbove j)) 0 := by
    have := hasDerivAt_projNorm (folChart t₂) hlift_d (by simpa using hZ₁2)
    exact hasDerivAt_pi.mpr fun j => by
      simpa [chartTransition, projNorm] using (hasDerivAt_pi.mp this) ((folChart t₂).succAbove j)
  have htr_fd : HasDerivAt (fun τ : ℂ => chartTransition (folChart t₁) (folChart t₂) (z₁ + τ • v₁))
      (fderiv ℂ (chartTransition (folChart t₁) (folChart t₂)) z₁ v₁) 0 := by
    have hlin : HasDerivAt (fun τ : ℂ => z₁ + τ • v₁) v₁ 0 :=
      hasDerivAt_pi.mpr fun j => by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v₁ j)).const_add (z₁ j)
    have hf : HasFDerivAt (chartTransition (folChart t₁) (folChart t₂)) (fderiv ℂ (chartTransition (folChart t₁) (folChart t₂)) z₁) (z₁ + (0 : ℂ) • v₁) := by rw [zero_smul, add_zero]; exact (differentiableAt_chartTransition hZ₁2).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℂ) hf hlin
  rw [htr_fd.unique htr_d]
  -- Relate Z₂ = projNorm (folChart t₂) Z₁ to segreVec x₂ y₂ w₂
  let x₂ := projNorm a₂ x₁
  let y₂ := projNorm b₂ y₁
  have hZ₂_eq : affineLift (folChart t₂) (affineCoords (folChart t₂) p) = segreVec x₂ y₂ w₂ := by
    rw [← chartTransition_affineCoords hi₁ hi₂]
    ext l
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove (folChart t₂) l
    · simp [affineLift_self, folChart, a₂, b₂, c₂, x₂, y₂, w₂, projNorm,
        div_self hxa₂, div_self hyb₂, div_self hwc₂]
    · rw [affineLift_succAbove, chartTransition]
      have h1' := congr_fun hZ₁eq ((folChart t₂).succAbove j)
      have h2' := congr_fun hZ₁eq (folChart t₂)
      change affineLift (folChart t₁) z₁ ((folChart t₂).succAbove j) / affineLift (folChart t₁) z₁ (folChart t₂) = _
      rw [h1', h2']
      simp only [segreVec, folChart, sUnidx_sIdx, x₂, y₂, w₂, projNorm, a₂, b₂, c₂]
      field_simp [hxa₂, hyb₂, hwc₂]
  have hsl2 : (fun a => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a b₂ c₂)) = x₂ ∧
      (fun b => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ b c₂)) = y₂ ∧
      (fun c => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ b₂ c)) = w₂ :=
    ⟨by ext a; simp [hZ₂_eq, x₂, y₂, w₂, projNorm, div_self hyb₂, div_self hwc₂],
     by ext b; simp [hZ₂_eq, x₂, y₂, w₂, projNorm, div_self hxa₂, div_self hwc₂],
     by ext c; simp [hZ₂_eq, x₂, y₂, w₂, projNorm, div_self hxa₂, div_self hyb₂]⟩
  ext j
  set l := (folChart t₂).succAbove j
  set a := (sUnidx l).1; set b := (sUnidx l).2.1; set c := (sUnidx l).2.2
  have hpdx := congr_fun hdx_tr a
  have hpdy := congr_fun hdy_tr b
  simp only [projDNorm, Pi.smul_apply, smul_eq_mul] at hpdx hpdy
  have hZ1l : Z₁ l = x₁ a * y₁ b * w₁ c := congr_fun hZ₁eq l
  have hZ1t : Z₁ (folChart t₂) = x₁ a₂ * y₁ b₂ * w₁ c₂ := by
    have he := congr_fun hZ₁eq (folChart t₂); simpa [Z₁, folChart, a₂, b₂, c₂, segreVec] using he
  have hdZ1l : dZ₁ l = (s₁₁ * sigVF t₁.1 x₁ a * y₁ b +
      x₁ a * (s₁₂ * sigFactor t₁.1 x₁ * ellVF t₁.2.1 y₁ b)) * w₁ c := rfl
  have hdZ1t : dZ₁ (folChart t₂) = (s₁₁ * sigVF t₁.1 x₁ a₂ * y₁ b₂ +
      x₁ a₂ * (s₁₂ * sigFactor t₁.1 x₁ * ellVF t₁.2.1 y₁ b₂)) * w₁ c₂ := by
    have : dZ₁ (sIdx a₂ b₂ c₂) = ((s₁₁ * sigVF t₁.1 x₁ a₂) * y₁ b₂ +
        x₁ a₂ * ((s₁₂ * sigFactor t₁.1 x₁) * ellVF t₁.2.1 y₁ b₂)) * w₁ c₂ := by
      dsimp only [dZ₁, folFullVec, s₁₁, s₁₂, x₁, y₁, w₁, Z₁, a₁, b₁, c₁]; simp only [sUnidx_sIdx, Pi.smul_apply, smul_eq_mul]
    exact this
  have hrhs : folVec t₂ (affineCoords (folChart t₂) p) j =
      (s₂₁ * sigVF t₂.1 x₂ a * y₂ b +
        x₂ a * (s₂₂ * sigFactor t₂.1 x₂ * ellVF t₂.2.1 y₂ b)) * w₂ c := by
    have h20 : affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ b₂ 0) = w₂ 0 := congr_fun hsl2.2.2 0
    have h21 : affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ b₂ 1) = w₂ 1 := congr_fun hsl2.2.2 1
    have hfx : (fun r => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx r b₂ c₂)) = x₂ := hsl2.1
    have hfy : (fun s => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ s c₂)) = y₂ := hsl2.2.1
    have hfw : (fun r => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ b₂ r)) = w₂ := hsl2.2.2
    change (((if t₂.2.2 = false then 1 else affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ b₂ 0)) *
        sigVF t₂.1 (fun r => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx r b₂ c₂)) a) *
        (fun s => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ s c₂)) b +
      (fun r => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx r b₂ c₂)) a *
        (((if t₂.2.2 = false then affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ b₂ 1) else 1) *
          sigFactor t₂.1 (fun r => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx r b₂ c₂))) *
          ellVF t₂.2.1 (fun s => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ s c₂)) b)) *
      (fun r => affineLift (folChart t₂) (affineCoords (folChart t₂) p) (sIdx a₂ b₂ r)) c = _
    rw [hfx, hfy, hfw, h20, h21]
  simp only [projDNorm, Pi.smul_apply, smul_eq_mul, hZ1l, hZ1t, hdZ1l, hdZ1t, hrhs]; rw [huA_eq]
  calc
    (((s₁₁ * sigVF t₁.1 x₁ a * y₁ b + x₁ a * (s₁₂ * sigFactor t₁.1 x₁ * ellVF t₁.2.1 y₁ b)) * w₁ c) *
        (x₁ a₂ * y₁ b₂ * w₁ c₂) -
      x₁ a * y₁ b * w₁ c *
        ((s₁₁ * sigVF t₁.1 x₁ a₂ * y₁ b₂ + x₁ a₂ * (s₁₂ * sigFactor t₁.1 x₁ * ellVF t₁.2.1 y₁ b₂)) * w₁ c₂)) /
        (x₁ a₂ * y₁ b₂ * w₁ c₂) ^ 2
      = (s₁₁ * ((sigVF t₁.1 x₁ a * x₁ a₂ - x₁ a * sigVF t₁.1 x₁ a₂) / x₁ a₂ ^ 2) * (y₁ b / y₁ b₂) +
          (x₁ a / x₁ a₂) * (s₁₂ * sigFactor t₁.1 x₁ *
            ((ellVF t₁.2.1 y₁ b * y₁ b₂ - y₁ b * ellVF t₁.2.1 y₁ b₂) / y₁ b₂ ^ 2))) *
          (w₁ c / w₁ c₂) := by
        field_simp [hxa₂, hyb₂, hwc₂]; ring
    _ = cA * uC z₁ * ((s₂₁ * sigVF t₂.1 x₂ a * y₂ b +
          x₂ a * (s₂₂ * sigFactor t₂.1 x₂ * ellVF t₂.2.1 y₂ b)) * w₂ c) := by
        rw [hpdx, hpdy, hs1_rel, hs2_rel, hsf_tr]
        simp only [x₂, y₂, w₂, projNorm, a₂, b₂, c₂]; ring

noncomputable def folX : HolomorphicCurveFoliation 29 3 XSet where
  sing := singSet
  sing_subset := fun _ hp => hp.1
  isClosed_sing := isClosed_singSet
  codim_sing := codim_singSet
  ι := FolIdx
  chart := folChart
  dom := fun _ => Set.univ
  vec := folVec
  isOpen_dom := fun _ => isOpen_univ
  diff_vec := fun t => (differentiable_folVec t).differentiableOn
  covers := fun p hp => by
    obtain ⟨x, y, w, hx, hy, hw, hs, he, hrep⟩ := isXVec_decomp hp p.rep_nonzero
    obtain ⟨a, ha⟩ : ∃ a : Bool, x (sigChart a) ≠ 0 :=
      (isSigmaVec_cover hs hx).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨b, hb⟩ : ∃ b : Bool, y (ellChart b) ≠ 0 :=
      (isEllVec_cover he hy).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨c, hc⟩ : ∃ c : Bool, w (p1Chart c) ≠ 0 := by
      by_cases h0 : w 0 ≠ 0
      · exact ⟨false, h0⟩
      · push Not at h0; exact ⟨true, fun h1 => hw (by ext r; fin_cases r <;> assumption)⟩
    refine ⟨(a, b, c), ?_, trivial⟩
    rw [hrep, folChart, segreVec_sIdx]; exact mul_ne_zero (mul_ne_zero ha hb) hc
  tangent_vec := fun t p hp hi _ => by
    let z := affineCoords (folChart t) p
    let Z := affineLift (folChart t) z
    let a₀ := sigChart t.1; let b₀ := ellChart t.2.1; let c₀ := p1Chart t.2.2
    have hZX : IsXVec Z := isXVec_affineLift hp hi
    obtain ⟨hx, hy, hZeq⟩ := (isXVec_norm (affineLift_self (folChart t) z)).mp hZX
    set x : Fin 5 → ℂ := fun a => Z (sIdx a b₀ c₀)
    set y : Fin 3 → ℂ := fun b => Z (sIdx a₀ b c₀)
    set w : Fin 2 → ℂ := fun c => Z (sIdx a₀ b₀ c)
    obtain ⟨γx, hγx0, hγxd, hγxev⟩ := sigma_vf_curve t.1 hx (affineLift_self (folChart t) z)
    obtain ⟨γy, hγy0, hγyd, hγyev⟩ := ell_vf_curve t.2.1 hy (affineLift_self (folChart t) z)
    let vx : Fin 29 → ℂ := fun j =>
      let l := (folChart t).succAbove j
      sigVF t.1 x (sUnidx l).1 * y (sUnidx l).2.1 * w (sUnidx l).2.2
    let vy : Fin 29 → ℂ := fun j =>
      let l := (folChart t).succAbove j
      x (sUnidx l).1 * ellVF t.2.1 y (sUnidx l).2.1 * w (sUnidx l).2.2
    have hvx : IsTangentVec XSet (folChart t) p vx := by
      let Γx : ℂ → Fin 29 → ℂ := fun τ j => segreVec (γx τ) y w ((folChart t).succAbove j)
      refine isTangentVec_of_curve (γ := Γx) (z₀ := 0) ?_ ?_ ?_
      · ext j; have hzj := congr_fun hZeq ((folChart t).succAbove j)
        change affineLift (folChart t) z ((folChart t).succAbove j) = _ at hzj; rw [affineLift_succAbove] at hzj; simp only [Γx, hγx0]; exact hzj.symm
      · exact hasDerivAt_pi.mpr fun j => by
          simpa [Γx, segreVec, vx] using
            (((hasDerivAt_pi.mp hγxd) _).mul_const _).mul_const _
      · filter_upwards [hγxev] with τ ⟨h1, hs⟩
        rw [mkLift, mem_XSet_mk]
        have : affineLift (folChart t) (Γx τ) = segreVec (γx τ) y w := by
          ext l; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove (folChart t) l
          · have hy1' : y b₀ = 1 := affineLift_self (folChart t) z
            have hw1' : w c₀ = 1 := affineLift_self (folChart t) z
            simp [affineLift_self, folChart, segreVec, b₀, c₀, h1, hy1', hw1']
          · simp [affineLift_succAbove, Γx]
        rw [this]; exact isXVec_segre hs hy
    have hvy : IsTangentVec XSet (folChart t) p vy := by
      let Γy : ℂ → Fin 29 → ℂ := fun τ j => segreVec x (γy τ) w ((folChart t).succAbove j)
      refine isTangentVec_of_curve (γ := Γy) (z₀ := 0) ?_ ?_ ?_
      · ext j; have hzj := congr_fun hZeq ((folChart t).succAbove j)
        change affineLift (folChart t) z ((folChart t).succAbove j) = _ at hzj; rw [affineLift_succAbove] at hzj; simp only [Γy, hγy0]; exact hzj.symm
      · exact hasDerivAt_pi.mpr fun j => by
          simpa [Γy, segreVec, vy] using
            (((hasDerivAt_pi.mp hγyd) _).const_mul _).mul_const _
      · filter_upwards [hγyev] with τ ⟨h1, he⟩
        rw [mkLift, mem_XSet_mk]
        have : affineLift (folChart t) (Γy τ) = segreVec x (γy τ) w := by
          ext l; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove (folChart t) l
          · have hx1' : x a₀ = 1 := affineLift_self (folChart t) z
            have hw1' : w c₀ = 1 := affineLift_self (folChart t) z
            simp [affineLift_self, folChart, segreVec, a₀, c₀, h1, hx1', hw1']
          · simp [affineLift_succAbove, Γy]
        rw [this]; exact isXVec_segre hx he
    let s₁ : ℂ := if t.2.2 = false then 1 else w 0
    let s₂ : ℂ := if t.2.2 = false then w 1 else 1
    have heq : folVec t z = s₁ • vx + (s₂ * sigFactor t.1 x) • vy := by
      ext j; simp only [folVec, folFullVec, vx, vy, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        z, Z, a₀, b₀, c₀, x, y, w, s₁, s₂]; ring
    rw [heq]
    exact isTangentVec_add (isTangentVec_smul hvx s₁) (isTangentVec_smul hvy _)
  zero_iff_sing := fun t p hp hi _ => by
    let z := affineCoords (folChart t) p
    let Z := affineLift (folChart t) z
    let a₀ := sigChart t.1; let b₀ := ellChart t.2.1; let c₀ := p1Chart t.2.2
    have hZX : IsXVec Z := isXVec_affineLift hp hi
    obtain ⟨hx, hy, hZeq⟩ := (isXVec_norm (affineLift_self (folChart t) z)).mp hZX
    set x : Fin 5 → ℂ := fun a => Z (sIdx a b₀ c₀)
    set y : Fin 3 → ℂ := fun b => Z (sIdx a₀ b c₀)
    set w : Fin 2 → ℂ := fun c => Z (sIdx a₀ b₀ c)
    have hx1 : x a₀ = 1 := affineLift_self (folChart t) z
    have hy1 : y b₀ = 1 := affineLift_self (folChart t) z
    have hw1 : w c₀ = 1 := affineLift_self (folChart t) z
    let s₁ : ℂ := if t.2.2 = false then 1 else w 0
    let s₂ : ℂ := if t.2.2 = false then w 1 else 1
    constructor
    · intro h0
      have hfull : folFullVec t z = 0 := by
        ext l; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove (folChart t) l
        · exact folFullVec_chart t z
        · exact congr_fun h0 j
      have hs1 : s₁ = 0 := by
        by_contra hne
        apply sigVF_ne_zero t.1 hx hx1
        ext a
        have := congr_fun hfull (sIdx a b₀ c₀)
        simp only [folFullVec, sUnidx_sIdx, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          a₀, b₀, c₀, Z, y, hy1, ellVF_chart, mul_zero, add_zero, mul_one] at this
        exact (mul_eq_zero.mp this).resolve_left hne
      have htc : t.2.2 = true ∧ w 0 = 0 := by
        cases hc : t.2.2 <;> simp [s₁, hc] at hs1
        exact ⟨rfl, hs1⟩
      have hs2 : s₂ = 1 := by simp [s₂, htc.1]
      have hsf : sigFactor t.1 x = 0 := by
        by_contra hne
        apply ellVF_ne_zero t.2.1 hy hy1
        ext b
        have := congr_fun hfull (sIdx a₀ b c₀)
        have hfeq : folFullVec t z (sIdx a₀ b c₀) = ((if t.2.2 = false then 1 else w 0) * sigVF t.1 x a₀ * y b + x a₀ * ((if t.2.2 = false then w 1 else 1) * sigFactor t.1 x * ellVF t.2.1 y b)) * w c₀ := by dsimp only [folFullVec, x, y, w, Z, a₀, b₀, c₀]; simp only [sUnidx_sIdx, Pi.smul_apply, smul_eq_mul]
        rw [Pi.zero_apply] at this; rw [hfeq] at this
        have hs2' : (if t.2.2 = false then w 1 else 1) = 1 := hs2
        rw [sigVF_chart, show x a₀ = 1 from hx1, show w c₀ = 1 from hw1, hs2'] at this
        simp only [mul_zero, zero_mul, zero_add, one_mul, mul_one] at this
        exact (mul_eq_zero.mp this).resolve_left hne
      have hta : t.1 = false ∧ x 2 = 0 := by
        cases ha : t.1 <;> simp [sigFactor, ha] at hsf
        exact ⟨rfl, hsf⟩
      have hx0 : x 0 = 0 := by
        have hx3 : x 3 = 1 := by simpa [a₀, sigChart, hta.1] using hx1
        obtain ⟨g0, _, _⟩ := (isSigmaVec_chart3 hx3).mp hx
        simp [g0, hta.2]
      refine ⟨hp, fun b c => ?_, fun a b => ?_⟩
      · rw [congr_fun (rep_eq_smul_affineLift hi) (sIdx 0 b c), Pi.smul_apply,
          congr_fun hZeq (sIdx 0 b c)]
        simp [hx0]
      · rw [congr_fun (rep_eq_smul_affineLift hi) (sIdx a b 0), Pi.smul_apply,
          congr_fun hZeq (sIdx a b 0)]
        simp [htc.2]
    · rintro ⟨_, h0, hw0⟩
      have htc : t.2.2 = true := by
        cases hc : t.2.2
        · exfalso; apply hi; simpa [folChart, p1Chart, hc] using hw0 a₀ b₀
        · rfl
      have hw0' : w 0 = 0 := by
        have := hw0 a₀ b₀
        rw [congr_fun (rep_eq_smul_affineLift hi) (sIdx a₀ b₀ 0)] at this
        exact (mul_eq_zero.mp this).resolve_left hi
      have hta : t.1 = false := by
        cases ha : t.1
        · rfl
        · exfalso; apply hi; simpa [folChart, sigChart, ha] using h0 b₀ c₀
      have hx0 : x 0 = 0 := by
        have := h0 b₀ c₀
        rw [congr_fun (rep_eq_smul_affineLift hi) (sIdx 0 b₀ c₀)] at this
        exact (mul_eq_zero.mp this).resolve_left hi
      have hx2 : x 2 = 0 := by
        have hx3 : x 3 = 1 := by simpa [a₀, sigChart, hta] using hx1
        obtain ⟨g0, _, _⟩ := (isSigmaVec_chart3 hx3).mp hx
        exact eq_zero_of_pow_eq_zero (g0.symm.trans hx0)
      ext j
      have hfv0 : folFullVec t z ((folChart t).succAbove j) = 0 := by
        dsimp only [folFullVec]
        change (((if t.2.2 = false then 1 else w 0) * sigVF t.1 x _) * y _ + x _ * (((if t.2.2 = false then w 1 else 1) * sigFactor t.1 x) * ellVF t.2.1 y _)) * w _ = 0
        have hsf0 : sigFactor t.1 x = 0 := by simp [sigFactor, hta, hx2]
        simp [htc, hw0', hsf0]
      exact hfv0
  cocycle := fun t₁ t₂ p hp hi₁ _ hi₂ _ => by
    let uA : (Fin 29 → ℂ) → ℂ := fun z =>
      if t₁.1 = t₂.1 then 1
      else if t₁.1 = false then
        affineLift (folChart t₁) z (sIdx 2 (ellChart t₁.2.1) (p1Chart t₁.2.2))
      else affineLift (folChart t₁) z (sIdx 1 (ellChart t₁.2.1) (p1Chart t₁.2.2))
    let uC : (Fin 29 → ℂ) → ℂ := fun z =>
      if t₁.2.2 = t₂.2.2 then 1
      else if t₁.2.2 = false then
        affineLift (folChart t₁) z (sIdx (sigChart t₁.1) (ellChart t₁.2.1) 1)
      else affineLift (folChart t₁) z (sIdx (sigChart t₁.1) (ellChart t₁.2.1) 0)
    let u : (Fin 29 → ℂ) → ℂ := fun z => uA z * uC z
    have hduA : Differentiable ℂ uA := by
      simp only [uA]; split_ifs <;>
        first | exact differentiable_const 1 | exact differentiable_affineLift_coord _ _
    have hduC : Differentiable ℂ uC := by
      simp only [uC]; split_ifs <;>
        first | exact differentiable_const 1 | exact differentiable_affineLift_coord _ _
    have hdu : Differentiable ℂ u := hduA.mul hduC
    refine ⟨{z | u z ≠ 0}, u, isOpen_ne.preimage hdu.continuous,
      (folX_cocycle_calc t₁ t₂ hp hi₁ hi₂).1, hdu.differentiableOn, fun _ hx => hx,
      fun q hq hq1 hq2 _ _ => (folX_cocycle_calc t₁ t₂ hq hq1 hq2).2⟩

/-! ### Section 5. The smooth projective compact leaf curves `C_m ⊆ X` (`m : ℕ`) -/

def cVec (m : ℕ) (x : Fin 5 → ℂ) : Fin 30 → ℂ :=
  segreVec x (emVec m x) ![1, (2 : ℂ) ^ m]

lemma cVec_ne_zero (m : ℕ) {x : Fin 5 → ℂ} (hx : IsSigmaVec x) (hne : x ≠ 0) :
    cVec m x ≠ 0 :=
  segreVec_ne_zero hne (emVec_ne_zero m hx hne) (by simp)

lemma cVec_smul (m : ℕ) (c : ℂ) (x : Fin 5 → ℂ) :
    cVec m (c • x) = (c ^ (4 ^ m + 1)) • cVec m x := by
  ext i; simp only [cVec, segreVec, emVec_smul, Pi.smul_apply, smul_eq_mul, pow_succ]; ring

lemma isXVec_cVec (m : ℕ) {x : Fin 5 → ℂ} (hx : IsSigmaVec x) : IsXVec (cVec m x) :=
  isXVec_segre hx (emVec_ell m hx)

def IsCVec (m : ℕ) (Z : Fin 30 → ℂ) : Prop :=
  IsXVec Z ∧
  (∀ a b, (2 : ℂ) ^ m * Z (sIdx a b 0) - Z (sIdx a b 1) = 0) ∧
  (∀ a₀ b₀ c₀ b₁ b₂,
    Z (sIdx a₀ b₁ c₀) * emVec m (fun a => Z (sIdx a b₀ c₀)) b₂ -
      Z (sIdx a₀ b₂ c₀) * emVec m (fun a => Z (sIdx a b₀ c₀)) b₁ = 0)

lemma isCVec_smul (m : ℕ) {Z : Fin 30 → ℂ} (hZ : IsCVec m Z) (r : ℂ) : IsCVec m (r • Z) := by
  rcases hZ with ⟨h1, h2, h3⟩
  refine ⟨isXVec_smul h1 r, fun a b => ?_, fun a₀ b₀ c₀ b₁ b₂ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r * h2 a b
  · have hsl : (fun a => (r • Z) (sIdx a b₀ c₀)) = r • (fun a => Z (sIdx a b₀ c₀)) := rfl
    rw [hsl, emVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination r ^ (4 ^ m + 1) * h3 a₀ b₀ c₀ b₁ b₂

lemma isCVec_cVec (m : ℕ) {x : Fin 5 → ℂ} (hx : IsSigmaVec x) : IsCVec m (cVec m x) := by
  refine ⟨isXVec_cVec m hx, fun a b => by simp [cVec]; ring, fun a₀ b₀ c₀ b₁ b₂ => ?_⟩
  have hsl : (fun a => cVec m x (sIdx a b₀ c₀)) = (emVec m x b₀ * (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) c₀) • x := by
    ext a; simp [cVec]; ring
  rw [hsl, emVec_smul]
  simp only [cVec, segreVec_sIdx, Pi.smul_apply, smul_eq_mul]; ring

def CSet (m : ℕ) : Set (ProjSpace 29) := {p | IsCVec m p.rep}

lemma mem_CSet_mk (m : ℕ) {Z : Fin 30 → ℂ} (hZ : Z ≠ 0) :
    Projectivization.mk ℂ Z hZ ∈ CSet m ↔ IsCVec m Z := by
  obtain ⟨c, hc⟩ := rep_eq_unit_smul hZ
  refine ⟨fun h => ?_, fun h => by simpa only [CSet, Set.mem_ofPred_eq, hc] using isCVec_smul m h c⟩
  simpa [hc, inv_smul_smul] using isCVec_smul m h ((c⁻¹ : ℂˣ) : ℂ)

lemma mem_CSet_iff (m : ℕ) (p : ProjSpace 29) :
    p ∈ CSet m ↔ ∃ (x : Fin 5 → ℂ) (hx : IsSigmaVec x) (hne : x ≠ 0),
      p = Projectivization.mk ℂ (cVec m x) (cVec_ne_zero m hx hne) := by
  constructor
  · rintro ⟨hX, hw, hem⟩
    obtain ⟨x, y, w, hx, hy, hwne, hs, he, hrep⟩ := isXVec_decomp hX p.rep_nonzero
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hx
    obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hy
    have hw1 : w 1 = (2 : ℂ) ^ m * w 0 := by
      have := hw a₀ b₀; simp only [hrep, segreVec_sIdx] at this
      apply mul_left_cancel₀ (mul_ne_zero ha₀ hb₀)
      linear_combination -this
    have hw0 : w 0 ≠ 0 := fun h0 => hwne (by ext c; fin_cases c <;> simp [h0, hw1])
    obtain ⟨b₂, hb₂⟩ := Function.ne_iff.mp (emVec_ne_zero m hs hx)
    have hyeq : ∀ b₁, y b₁ = (y b₂ / emVec m x b₂) * emVec m x b₁ := by
      intro b₁
      have := hem a₀ b₀ 0 b₁ b₂
      have hsl : (fun a => p.rep (sIdx a b₀ 0)) = (y b₀ * w 0) • x := by
        ext a; simp [hrep]; ring
      rw [hsl, emVec_smul] at this
      simp only [hrep, segreVec_sIdx, Pi.smul_apply, smul_eq_mul] at this
      have hfac : x a₀ * w 0 * (y b₀ * w 0) ^ (4 ^ m) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha₀ hw0) (pow_ne_zero _ (mul_ne_zero hb₀ hw0))
      have hmin : y b₁ * emVec m x b₂ = y b₂ * emVec m x b₁ := by
        apply mul_left_cancel₀ hfac; linear_combination this
      rw [div_mul_eq_mul_div, eq_div_iff hb₂]; linear_combination hmin
    have hyb₂ : y b₂ ≠ 0 := fun h0 => hy (by ext b₁; simp [hyeq b₁, h0])
    refine ⟨x, hs, hx, ?_⟩
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
    let lam : ℂ := (y b₂ / emVec m x b₂) * w 0
    have hlam : lam ≠ 0 := mul_ne_zero (div_ne_zero hyb₂ hb₂) hw0
    refine ⟨Units.mk0 lam hlam, ?_⟩
    ext i; rw [← sIdx_sUnidx i]
    set a := (sUnidx i).1; set b := (sUnidx i).2.1; set c := (sUnidx i).2.2
    have hwc : w c = w 0 * (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) c := (show ∀ c' : Fin 2, w c' = w 0 * (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) c' from fun c' => by fin_cases c' <;> simp [hw1, mul_comm]) c
    simp only [hrep, cVec, segreVec_sIdx, hyeq b, hwc, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0, lam]; ring
  · rintro ⟨x, hs, hne, rfl⟩
    exact (mem_CSet_mk m _).mpr (isCVec_cVec m hs)

noncomputable def emMvPoly : ℕ → Fin 3 → MvPolynomial (Fin 5) ℂ
  | 0 => ![MvPolynomial.X 1, MvPolynomial.X 4, MvPolynomial.X 3]
  | m + 1 =>
    let q := emMvPoly m
    ![MvPolynomial.C 2 * q 0 * q 1 * (q 1 ^ 2 + MvPolynomial.C 9 * q 2 ^ 2),
      q 1 ^ 4 - MvPolynomial.C 18 * q 1 ^ 2 * q 2 ^ 2 - MvPolynomial.C 27 * q 2 ^ 4,
      MvPolynomial.C 8 * q 1 ^ 3 * q 2]

lemma emMvPoly_spec (m : ℕ) :
    (∀ b, (emMvPoly m b).IsHomogeneous (4 ^ m)) ∧
    (∀ (x : Fin 5 → ℂ) b, MvPolynomial.eval x (emMvPoly m b) = emVec m x b) := by
  induction m with
  | zero =>
    refine ⟨fun b => by fin_cases b <;> simpa [emMvPoly] using MvPolynomial.isHomogeneous_X ℂ _,
      fun x b => by fin_cases b <;> simp [emMvPoly, emVec, iterDup, piVec]⟩
  | succ m ih =>
    rcases ih with ⟨hh, he⟩
    have hc : ∀ r : ℂ, (MvPolynomial.C r : MvPolynomial (Fin 5) ℂ).IsHomogeneous 0 :=
      fun r => MvPolynomial.isHomogeneous_C _ r
    have h2 : ∀ b, (emMvPoly m b ^ 2).IsHomogeneous (2 * 4 ^ m) := fun b => by convert (hh b).pow 2 using 1; ring
    have h3 : ∀ b, (emMvPoly m b ^ 3).IsHomogeneous (3 * 4 ^ m) := fun b => by convert (hh b).pow 3 using 1; ring
    have h4 : ∀ b, (emMvPoly m b ^ 4).IsHomogeneous (4 ^ (m + 1)) := fun b => by
      convert (hh b).pow 4 using 1; ring
    refine ⟨fun b => ?_, fun x b => ?_⟩
    · fin_cases b <;> simp only [emMvPoly, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · have hp1 : (MvPolynomial.C 2 * emMvPoly m 0 * emMvPoly m 1).IsHomogeneous (2 * 4 ^ m) := by
          convert ((hc 2).mul (hh 0)).mul (hh 1) using 1; ring
        have hp2 : (emMvPoly m 1 ^ 2 + MvPolynomial.C 9 * emMvPoly m 2 ^ 2).IsHomogeneous (2 * 4 ^ m) :=
          (h2 1).add (by simpa using (hc 9).mul (h2 2))
        convert hp1.mul hp2 using 1; ring
      · have hp1 : (MvPolynomial.C 18 * emMvPoly m 1 ^ 2 * emMvPoly m 2 ^ 2).IsHomogeneous (4 ^ (m + 1)) := by
          convert ((hc 18).mul (h2 1)).mul (h2 2) using 1; ring
        have hp2 : (MvPolynomial.C 27 * emMvPoly m 2 ^ 4).IsHomogeneous (4 ^ (m + 1)) := by
          simpa using (hc 27).mul (h4 2)
        exact ((h4 1).sub hp1).sub hp2
      · convert ((hc 8).mul (h3 1)).mul (hh 2) using 1; ring
    · fin_cases b <;> simp [emMvPoly, emVec, iterDup_succ, dupVec,
        show ∀ s, MvPolynomial.eval x (emMvPoly m s) = iterDup m (piVec x) s from he x]

lemma cSet_homPolys (m : ℕ) :
    ∃ P : Finset (MvPolynomial (Fin 30) ℂ),
      (∀ f ∈ P, ∃ k : ℕ, f.IsHomogeneous k) ∧
      CSet m = {p : ProjSpace 29 | ∀ f ∈ P, MvPolynomial.eval p.rep f = 0} := by
  classical
  obtain ⟨PX, hPXh, hPX⟩ := xSet_homPolys
  let pw : Fin 5 × Fin 3 → MvPolynomial (Fin 30) ℂ := fun ⟨a, b⟩ =>
    MvPolynomial.C ((2 : ℂ) ^ m) * MvPolynomial.X (sIdx a b 0) - MvPolynomial.X (sIdx a b 1)
  let liftEm (b₀ : Fin 3) (c₀ : Fin 2) (s : Fin 3) : MvPolynomial (Fin 30) ℂ :=
    MvPolynomial.rename (fun a : Fin 5 => sIdx a b₀ c₀) (emMvPoly m s)
  have hlift_hom : ∀ b₀ c₀ s, (liftEm b₀ c₀ s).IsHomogeneous (4 ^ m) := fun b₀ c₀ s => by
    intro d hd
    have hinj : Function.Injective (fun a : Fin 5 => sIdx a b₀ c₀) := fun a₁ a₂ h => (sIdx_inj h).1
    have hsupp := MvPolynomial.support_rename_of_injective (h := hinj) (p := emMvPoly m s)
    have hmem : d ∈ (emMvPoly m s).support.image (Finsupp.mapDomain (fun a : Fin 5 => sIdx a b₀ c₀)) := by
      rw [← hsupp]; exact MvPolynomial.mem_support_iff.mpr hd
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hmem
    have h0 := (emMvPoly_spec m).1 s (MvPolynomial.mem_support_iff.mp hd₀)
    have hsum : (Finsupp.mapDomain (fun a : Fin 5 => sIdx a b₀ c₀) d₀).sum (fun _ e => e) =
        d₀.sum (fun _ e => e) :=
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, hsum] using h0
  have hlift_eval : ∀ (Z : Fin 30 → ℂ) b₀ c₀ s,
      MvPolynomial.eval Z (liftEm b₀ c₀ s) = emVec m (fun a => Z (sIdx a b₀ c₀)) s := by
    intro Z b₀ c₀ s
    simp [liftEm, MvPolynomial.eval_rename, Function.comp_def, (emMvPoly_spec m).2]
  let pem : Fin 5 × Fin 3 × Fin 2 × Fin 3 × Fin 3 → MvPolynomial (Fin 30) ℂ :=
    fun ⟨a₀, b₀, c₀, b₁, b₂⟩ =>
      MvPolynomial.X (sIdx a₀ b₁ c₀) * liftEm b₀ c₀ b₂ -
        MvPolynomial.X (sIdx a₀ b₂ c₀) * liftEm b₀ c₀ b₁
  let P := PX ∪ Finset.univ.image pw ∪ Finset.univ.image pem
  refine ⟨P, ?_, ?_⟩
  · intro f hf
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨⟨a, b⟩, rfl⟩) | ⟨⟨a₀, b₀, c₀, b₁, b₂⟩, rfl⟩
    · exact hPXh f hf
    · have hcx : (MvPolynomial.C ((2 : ℂ) ^ m) * MvPolynomial.X (sIdx a b 0) : MvPolynomial (Fin 30) ℂ).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C _ ((2 : ℂ) ^ m)).mul (MvPolynomial.isHomogeneous_X ℂ (sIdx a b 0))
      exact ⟨1, hcx.sub (MvPolynomial.isHomogeneous_X ℂ (sIdx a b 1))⟩
    · have hterm : ∀ s₁ s₂,
          (MvPolynomial.X (sIdx a₀ s₁ c₀) * liftEm b₀ c₀ s₂).IsHomogeneous (4 ^ m + 1) :=
        fun s₁ s₂ => by convert (MvPolynomial.isHomogeneous_X ℂ (sIdx a₀ s₁ c₀)).mul (hlift_hom b₀ c₀ s₂) using 1; ring
      exact ⟨4 ^ m + 1, (hterm b₁ b₂).sub (hterm b₂ b₁)⟩
  · ext p
    have hXiff : p.rep ∈ {Z | IsXVec Z} ↔ ∀ f ∈ PX, MvPolynomial.eval p.rep f = 0 := by
      have := Set.ext_iff.mp hPX p; simpa [XSet] using this
    simp only [CSet, IsCVec, P, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩ f hf
      rcases hf with (hf | ⟨⟨a, b⟩, rfl⟩) | ⟨⟨a₀, b₀, c₀, b₁, b₂⟩, rfl⟩
      · exact hXiff.mp h1 f hf
      · simpa [pw] using h2 a b
      · simpa [pem, hlift_eval] using h3 a₀ b₀ c₀ b₁ b₂
    · intro hall
      refine ⟨hXiff.mpr fun f hf => hall f (Or.inl (Or.inl hf)),
        fun a b => by simpa [pw] using hall (pw (a, b)) (Or.inl (Or.inr ⟨(a, b), rfl⟩)),
        fun a₀ b₀ c₀ b₁ b₂ => by
          simpa [pem, hlift_eval] using
            hall (pem (a₀, b₀, c₀, b₁, b₂)) (Or.inr ⟨(a₀, b₀, c₀, b₁, b₂), rfl⟩)⟩

/-- Canonical 1D `LocalCurveGraph` for `CSet m` at `p ∈ CSet m` in chart `folChart (a, b, c)`. -/
lemma cSet_localGraph (m : ℕ) (t : FolIdx) {p : ProjSpace 29}
    (hp : p ∈ CSet m) (hi : p.rep (folChart t) ≠ 0) :
    ∃ G : LocalCurveGraph 28 (CSet m) (folChart t) p,
      ∃ lam : ℂ, lam ≠ 0 ∧ G.v₀ = lam • folVec t (affineCoords (folChart t) p) := by
  obtain ⟨x, hs, hxne, hpeq⟩ := (mem_CSet_iff m p).mp hp
  let a₀ := sigChart t.1; let b₀ := ellChart t.2.1; let c₀ := p1Chart t.2.2
  let i₀ := folChart t
  have hprod : x a₀ * emVec m x b₀ * (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) c₀ ≠ 0 := by
    rw [hpeq, mk_rep_ne_zero_iff] at hi; simpa [i₀, folChart, cVec, a₀, b₀, c₀] using hi
  have hxa : x a₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hyb : emVec m x b₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hwc : (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) c₀ ≠ 0 := right_ne_zero_of_mul hprod
  let xn := projNorm a₀ x
  have hxn : IsSigmaVec xn := isSigmaVec_projNorm _ hs
  have hxn1 : xn a₀ = 1 := div_self hxa
  have hybn : emVec m xn b₀ ≠ 0 := by
    have : xn = (x a₀)⁻¹ • x := projNorm_eq_smul _ _
    rw [this, emVec_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hxa)) hyb
  obtain ⟨kA, hkA, WA, VA, γA, hWA, hVA, hxnVA, hmapsA, hdiffA, hspecA, honA⟩ :=
    sigma_local_param t.1 hxn hxn1
  have hjA : sIdx kA b₀ c₀ ≠ i₀ := fun h => hkA (sIdx_inj h).1
  let k0 : Fin 29 := predIdx i₀ (sIdx kA b₀ c₀) hjA
  let W : Set ℂ := {z ∈ WA | emVec m (γA z) b₀ ≠ 0}
  have hW : IsOpen W :=
    hdiffA.continuousOn.isOpen_inter_preimage hWA
      (isOpen_ne.preimage ((continuous_apply (A := fun _ : Fin 3 => ℂ) b₀).comp (differentiable_emVec m).continuous))
  let slA : (Fin 29 → ℂ) → (Fin 5 → ℂ) := fun z r => affineLift i₀ z (sIdx r b₀ c₀)
  let U : Set (Fin 29 → ℂ) := {z | slA z ∈ VA ∧ z k0 ∈ W}
  have hU : IsOpen U :=
    (hVA.preimage (continuous_pi fun r => (differentiable_affineLift_coord i₀ _).continuous)).inter
      (hW.preimage (continuous_apply (A := fun _ : Fin 29 => ℂ) k0))
  let wc : Fin 2 → ℂ := projNorm c₀ ![1, (2 : ℂ) ^ m]
  have hcVec_coords : ∀ (x' : Fin 5 → ℂ) (hx' : IsSigmaVec x') (h1' : x' a₀ = 1)
      (hy' : emVec m x' b₀ ≠ 0),
      affineCoords i₀ (Projectivization.mk ℂ (cVec m x')
        (cVec_ne_zero m hx' (fun h0 => by simp [h0] at h1'))) =
        fun j => segreVec x' (projNorm b₀ (emVec m x')) wc (i₀.succAbove j) := by
    intro x' hx' h1' hy'
    have hci : cVec m x' i₀ ≠ 0 := by
      simp [cVec, i₀, folChart, a₀, b₀, c₀, h1', mul_ne_zero hy' hwc]
    rw [affineCoords_mk _ i₀ hci]; ext j
    simp only [cVec, segreVec, i₀, folChart, sUnidx_sIdx, a₀, b₀, c₀, h1', one_mul,
      projNorm, wc]
    field_simp [hy', hwc]
  have hp_xn : p = Projectivization.mk ℂ (cVec m xn)
      (cVec_ne_zero m hxn (fun h0 => by simp [h0] at hxn1)) := by
    have hxane : x a₀ ≠ 0 := fun h0 => by simp [xn, projNorm, h0] at hxn1
    rw [hpeq]; refine (projMk_eq_of_smul _ _ (pow_ne_zero (4 ^ m + 1) (inv_ne_zero hxane)) ?_).symm
    have hxeq : xn = (x a₀)⁻¹ • x := projNorm_eq_smul _ _
    rw [hxeq, cVec_smul]
  have hslA_p : slA (affineCoords i₀ p) = xn := by
    ext r; simp only [slA]
    rcases Fin.eq_self_or_eq_succAbove i₀ (sIdx r b₀ c₀) with _he | ⟨j, _he⟩
    · have hr : r = a₀ := (sIdx_inj _he).1; rw [← _he, hr]; simp [affineLift_self, hxn1]
    · rw [_he, affineLift_succAbove, hp_xn, hcVec_coords xn hxn hxn1 hybn]
      have hsec := congr_arg (fun l => segreVec xn (projNorm b₀ (emVec m xn)) wc l) _he.symm
      simpa [segreVec, projNorm, wc, div_self hybn, div_self hwc] using hsec
  have hpk0 : affineCoords i₀ p k0 = xn kA := by
    have hm := congr_fun hslA_p kA; simpa only [k0, slA, ← affineLift_succAbove i₀ (affineCoords i₀ p) (predIdx i₀ (sIdx kA b₀ c₀) hjA), succAbove_predIdx] using hm
  have hγA_p : γA (xn kA) = xn := honA xn hxnVA hxn hxn1
  have hmemU : affineCoords i₀ p ∈ U :=
    ⟨by simpa [hslA_p] using hxnVA,
     by rw [hpk0]; exact ⟨hmapsA xn hxnVA, by simpa [hγA_p] using hybn⟩⟩
  let γ : ℂ → Fin 29 → ℂ := fun z j =>
    segreVec (γA z) (projNorm b₀ (emVec m (γA z))) wc (i₀.succAbove j)
  have hγ_diff : DifferentiableOn ℂ γ W := fun z hz => by
    have hdA : DifferentiableAt ℂ γA z := hdiffA.differentiableAt (hWA.mem_nhds hz.1)
    have hdE : DifferentiableAt ℂ (fun u => emVec m (γA u)) z :=
      (differentiable_emVec m).differentiableAt.comp z hdA
    have hdP : DifferentiableAt ℂ (fun u => projNorm b₀ (emVec m (γA u))) z :=
      differentiableAt_pi.mpr fun s =>
        ((differentiableAt_pi.mp hdE) s).div ((differentiableAt_pi.mp hdE) b₀) hz.2
    refine differentiableWithinAt_pi.mpr fun j => ?_
    simp only [γ, segreVec]
    exact ((((differentiableAt_pi.mp hdA) _).mul
      ((differentiableAt_pi.mp hdP) _)).mul_const _).differentiableWithinAt
  have hγ_at : DifferentiableAt ℂ γ (affineCoords i₀ p k0) :=
    hγ_diff.differentiableAt (hW.mem_nhds hmemU.2)
  have hγ_lift : ∀ z ∈ W, affineLift i₀ (γ z) =
      segreVec (γA z) (projNorm b₀ (emVec m (γA z))) wc := by
    intro z hz; ext l
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i₀ l
    · simp [affineLift_self, i₀, folChart, b₀, c₀, (hspecA z hz.1).2.1,
        projNorm, wc, div_self hz.2, div_self hwc]
    · simp [affineLift_succAbove, γ]
  let G : LocalCurveGraph 28 (CSet m) i₀ p :=
    { k := k0
      W := W
      U := U
      γ := γ
      v₀ := deriv γ (affineCoords i₀ p k0)
      isOpen_W := hW
      isOpen_U := hU
      mem_U := hmemU
      maps_W := fun _ hz => hz.2
      hasDeriv := hγ_at.hasDerivAt
      diff_γ := hγ_diff
      coord_k := fun z hz => by
        simp [γ, k0, (hspecA z hz.1).1, projNorm, wc, div_self hz.2, div_self hwc]
      in_C := fun z hz => by
        rw [mkLift, mem_CSet_mk, hγ_lift z hz]
        have heq : segreVec (γA z) (projNorm b₀ (emVec m (γA z))) wc =
            (emVec m (γA z) b₀ * (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) c₀)⁻¹ • cVec m (γA z) := by
          ext l; simp only [cVec, segreVec, projNorm, wc, Pi.smul_apply, smul_eq_mul]
          field_simp [hz.2, hwc]
        rw [heq]; exact isCVec_smul m (isCVec_cVec m (hspecA z hz.1).2.2) _
      on_C := fun q hqC hqi hqU => by
        obtain ⟨xq, hsq, hxqne, hqeq⟩ := (mem_CSet_iff m q).mp hqC
        have hqp : xq a₀ * emVec m xq b₀ * (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) c₀ ≠ 0 := by
          rw [hqeq, mk_rep_ne_zero_iff] at hqi; simpa [i₀, folChart, cVec, a₀, b₀, c₀] using hqi
        have hxqa : xq a₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hqp)
        have hyqb : emVec m xq b₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hqp)
        let xqn := projNorm a₀ xq
        have hxqn : IsSigmaVec xqn := isSigmaVec_projNorm _ hsq
        have hxqn1 : xqn a₀ = 1 := div_self hxqa
        have hyqbn : emVec m xqn b₀ ≠ 0 := by
          have : xqn = (xq a₀)⁻¹ • xq := projNorm_eq_smul _ _
          rw [this, emVec_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hxqa)) hyqb
        have hq_n : q = Projectivization.mk ℂ (cVec m xqn)
            (cVec_ne_zero m hxqn (fun h0 => by simp [h0] at hxqn1)) := by
          rw [hqeq]
          have hsm : xq = xq a₀ • xqn := by ext r; simp [xqn, projNorm, mul_div_cancel₀ _ hxqa]
          exact projMk_eq_of_smul _ _ (pow_ne_zero (4 ^ m + 1) hxqa) (by conv_lhs => rw [hsm]; rw [cVec_smul])
        have hslq : slA (affineCoords i₀ q) = xqn := by
          ext r; simp only [slA]
          rcases Fin.eq_self_or_eq_succAbove i₀ (sIdx r b₀ c₀) with _he | ⟨j, _he⟩
          · have hr' : r = a₀ := (sIdx_inj _he).1; rw [_he, affineLift_self, hr', hxqn1]
          · rw [_he, affineLift_succAbove, hq_n, hcVec_coords xqn hxqn hxqn1 hyqbn]; dsimp only; rw [← _he]
            simp [segreVec, projNorm, wc, div_self hyqbn, div_self hwc]
        have hqk0 : affineCoords i₀ q k0 = xqn kA := by
          have hm := congr_fun hslq kA; simpa only [k0, slA, ← affineLift_succAbove i₀ (affineCoords i₀ q) (predIdx i₀ (sIdx kA b₀ c₀) hjA), succAbove_predIdx] using hm
        have hAeq : γA (affineCoords i₀ q k0) = xqn := by
          rw [hqk0]; exact honA xqn (hslq ▸ hqU.1) hxqn hxqn1
        ext j; dsimp only [γ]
        rw [hAeq, hq_n, hcVec_coords xqn hxqn hxqn1 hyqbn] }
  -- Show folVec t (affineCoords i₀ p) is nonzero and tangent to CSet m!
  have hfol_tan : IsTangentVec (CSet m) i₀ p (folVec t (affineCoords i₀ p)) ∧
      folVec t (affineCoords i₀ p) ≠ 0 := by
    obtain ⟨γx, hγx0, hγxd, hγxev⟩ := sigma_vf_curve t.1 hxn hxn1
    let s₁ : ℂ := if t.2.2 = false then 1 else wc 0
    let s₂ : ℂ := if t.2.2 = false then wc 1 else 1
    have hs1_ne : s₁ ≠ 0 := by
      cases hc : t.2.2 <;> simp [s₁, hc, wc, projNorm, c₀, p1Chart]
    have hs2_eq : s₂ = (2 : ℂ) ^ m * s₁ := by
      cases hc : t.2.2 <;> simp [s₁, s₂, hc, wc, projNorm, c₀, p1Chart]
    have hfol_eq : folVec t (affineCoords i₀ p) = s₁ • fun j =>
        let l := i₀.succAbove j
        (sigVF t.1 xn (sUnidx l).1 * projNorm b₀ (emVec m xn) (sUnidx l).2.1 +
          xn (sUnidx l).1 * (((2 : ℂ) ^ m * sigFactor t.1 xn) *
            ellVF t.2.1 (projNorm b₀ (emVec m xn)) (sUnidx l).2.1)) * wc (sUnidx l).2.2 := by
      have hslB : (fun b => affineLift i₀ (affineCoords i₀ p) (sIdx a₀ b c₀)) =
          projNorm b₀ (emVec m xn) := by
        ext b; rcases Fin.eq_self_or_eq_succAbove i₀ (sIdx a₀ b c₀) with _he | ⟨j, _he⟩
        · have hb' : b = b₀ := (sIdx_inj _he).2.1; rw [_he, affineLift_self, hb']; simp [projNorm, div_self hybn]
        · rw [_he, affineLift_succAbove, hp_xn, hcVec_coords xn hxn hxn1 hybn]; dsimp only; rw [← _he]; simp [segreVec, hxn1, wc, projNorm, div_self hwc]
      have hslC : (fun c => affineLift i₀ (affineCoords i₀ p) (sIdx a₀ b₀ c)) = wc := by
        ext c; rcases Fin.eq_self_or_eq_succAbove i₀ (sIdx a₀ b₀ c) with _he | ⟨j, _he⟩
        · have hc' : c = c₀ := (sIdx_inj _he).2.2; rw [_he, affineLift_self, hc']; simp [wc, projNorm, div_self hwc]
        · rw [_he, affineLift_succAbove, hp_xn, hcVec_coords xn hxn hxn1 hybn]; dsimp only; rw [← _he]; simp [segreVec, hxn1, projNorm, div_self hybn]
      have hs1_def : (if t.2.2 = false then 1 else affineLift i₀ (affineCoords i₀ p) (sIdx a₀ b₀ 0)) = s₁ := by rw [congr_fun hslC 0]
      have hs2_def : (if t.2.2 = false then affineLift i₀ (affineCoords i₀ p) (sIdx a₀ b₀ 1) else 1) = s₂ := by rw [congr_fun hslC 1]
      ext j
      let l := i₀.succAbove j
      have hfv : folVec t (affineCoords i₀ p) j =
          (s₁ * sigVF t.1 (slA (affineCoords i₀ p)) (sUnidx l).1 *
            (fun b => affineLift i₀ (affineCoords i₀ p) (sIdx a₀ b c₀)) (sUnidx l).2.1 +
          (slA (affineCoords i₀ p)) (sUnidx l).1 *
            (s₂ * sigFactor t.1 (slA (affineCoords i₀ p)) *
              ellVF t.2.1 (fun b => affineLift i₀ (affineCoords i₀ p) (sIdx a₀ b c₀)) (sUnidx l).2.1)) *
          (fun c => affineLift i₀ (affineCoords i₀ p) (sIdx a₀ b₀ c)) (sUnidx l).2.2 := by rw [← hs1_def, ← hs2_def]; rfl
      rw [hfv, hslA_p, hslB, hslC, hs2_eq]; simp only [Pi.smul_apply, smul_eq_mul, l]; ring
    let Γ : ℂ → Fin 29 → ℂ := fun τ j =>
      segreVec (γx τ) (projNorm b₀ (emVec m (γx τ))) wc (i₀.succAbove j)
    have hEd : HasDerivAt (fun τ => emVec m (γx τ)) (fderiv ℂ (emVec m) xn (sigVF t.1 xn)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (show HasFDerivAt (emVec m) (fderiv ℂ (emVec m) xn) (γx 0) by
        rw [hγx0]; exact (differentiable_emVec m).differentiableAt.hasFDerivAt) hγxd
    have hPd : HasDerivAt (fun τ => projNorm b₀ (emVec m (γx τ)))
        (((2 : ℂ) ^ m * sigFactor t.1 xn) • ellVF t.2.1 (projNorm b₀ (emVec m xn))) 0 := by
      have := hasDerivAt_projNorm b₀ hEd (by simpa [hγx0] using hybn)
      rw [hγx0, emVec_vf m t.1 t.2.1 hxn hxn1 hybn] at this; exact this
    have hΓtan : IsTangentVec (CSet m) i₀ p (fun j =>
        let l := i₀.succAbove j
        (sigVF t.1 xn (sUnidx l).1 * projNorm b₀ (emVec m xn) (sUnidx l).2.1 +
          xn (sUnidx l).1 * (((2 : ℂ) ^ m * sigFactor t.1 xn) *
            ellVF t.2.1 (projNorm b₀ (emVec m xn)) (sUnidx l).2.1)) * wc (sUnidx l).2.2) := by
      refine isTangentVec_of_curve (γ := Γ) (z₀ := 0) ?_ ?_ ?_
      · rw [hp_xn, hcVec_coords xn hxn hxn1 hybn]; ext j; simp [Γ, hγx0]
      · refine hasDerivAt_pi.mpr fun j => ?_
        simpa [Γ, segreVec, hγx0, Pi.smul_apply, smul_eq_mul] using
          ((((hasDerivAt_pi.mp hγxd) _).mul ((hasDerivAt_pi.mp hPd) _)).mul_const _)
      · have hEne : ∀ᶠ τ in nhds (0 : ℂ), emVec m (γx τ) b₀ ≠ 0 :=
          ((hasDerivAt_pi.mp hEd) b₀).continuousAt.eventually
            (isOpen_ne.mem_nhds (by simpa [hγx0] using hybn))
        filter_upwards [hγxev, hEne] with τ ⟨h1', hs'⟩ hne'
        rw [mkLift, mem_CSet_mk]
        have : affineLift i₀ (Γ τ) =
            (emVec m (γx τ) b₀ * (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) c₀)⁻¹ • cVec m (γx τ) := by
          ext l; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i₀ l
          · simp only [affineLift_self, cVec, i₀, folChart, b₀, c₀, segreVec_sIdx, h1',
              one_mul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero hne' hwc)]
          · simp only [affineLift_succAbove, Γ, cVec, segreVec, projNorm, wc,
              Pi.smul_apply, smul_eq_mul]; field_simp [hne', hwc]
        rw [this]; exact isCVec_smul m (isCVec_cVec m hs') _
    refine ⟨hfol_eq ▸ isTangentVec_smul hΓtan s₁, fun h0 => ?_⟩
    apply sigVF_ne_zero t.1 hxn hxn1
    ext r
    by_cases hr : r = a₀
    · subst hr; exact sigVF_chart t.1 xn
    · have hjr : sIdx r b₀ c₀ ≠ i₀ := fun h => hr (sIdx_inj h).1
      have := congr_fun (hfol_eq ▸ h0) (predIdx i₀ (sIdx r b₀ c₀) hjr)
      have heb0 : ellVF t.2.1 (projNorm b₀ (emVec m xn)) b₀ = 0 := ellVF_chart t.2.1 _
      simp only [succAbove_predIdx, sUnidx_sIdx, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, heb0, mul_zero, add_zero, projNorm, div_self hybn, wc, div_self hwc, mul_one] at this
      exact (mul_eq_zero.mp this).resolve_left hs1_ne
  obtain ⟨c, hc⟩ := (G.tangent_iff hp hi _).mp hfol_tan.1
  have hcne : c ≠ 0 := fun h0 => hfol_tan.2 (by simp [hc, h0])
  exact ⟨G, c⁻¹, inv_ne_zero hcne, by rw [hc, inv_smul_smul₀ hcne]⟩

lemma cSet_covers (m : ℕ) {p : ProjSpace 29} (hp : p ∈ CSet m) :
    ∃ a b : Bool, p.rep (folChart (a, b, false)) ≠ 0 := by
  obtain ⟨x, hs, hne, rfl⟩ := (mem_CSet_iff m p).mp hp
  obtain ⟨a, ha⟩ : ∃ a : Bool, x (sigChart a) ≠ 0 :=
    (isSigmaVec_cover hs hne).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨b, hb⟩ : ∃ b : Bool, emVec m x (ellChart b) ≠ 0 :=
    (isEllVec_cover (emVec_ell m hs) (emVec_ne_zero m hs hne)).elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  refine ⟨a, b, ?_⟩
  rw [mk_rep_ne_zero_iff]; simp [folChart, p1Chart, cVec, mul_ne_zero ha hb]

lemma isConnected_CSet (m : ℕ) : IsConnected (CSet m) := by
  classical
  let ψ : ProjSpace 4 → ProjSpace 29 := fun q =>
    if h : IsSigmaVec q.rep then
      Projectivization.mk ℂ (cVec m q.rep) (cVec_ne_zero m h q.rep_nonzero)
    else Projectivization.mk ℂ (fun _ => 1) (fun h => one_ne_zero (congr_fun h 0))
  have hcont : ContinuousOn ψ SigmaSet := by
    let V := {v : Fin 5 → ℂ // v ≠ 0}
    let S' : Set V := {v | IsSigmaVec v.1}
    -- Use closed/open quotient restriction on S': mk' is a quotient map V → ProjSpace 4,
    -- and S' = mk' ⁻¹' SigmaSet is saturated, verify via open sets directly!
    rw [continuousOn_iff_continuous_domRestrict]
    have hq : Topology.IsQuotientMap
        (fun v : S' => (⟨Projectivization.mk' ℂ v.1,
          (mem_SigmaSet_mk v.1.2).mpr v.2⟩ : SigmaSet)) := by
      refine ⟨⟨?_⟩, fun ⟨q, hq⟩ => ⟨⟨⟨q.rep, q.rep_nonzero⟩, hq⟩,
        Subtype.ext (Projectivization.mk_rep q)⟩⟩
      ext U; simp only [isOpen_induced_iff, isOpen_coinduced]
      constructor
      · rintro ⟨O, hO, rfl⟩
        exact ⟨Projectivization.mk' ℂ ⁻¹' O, hO, rfl⟩
      · intro hU
        -- Not needed: prove directly that S' is closed! Use isClosed_coinduced below.
        let W : Set (ProjSpace 4) := SigmaSetᶜ ∪ Subtype.val '' U
        have hW : IsOpen W := by
          change IsOpen (Projectivization.mk' ℂ ⁻¹' W)
          have hS'cl : IsClosed S' := by
            have ca : ∀ k : Fin 5, Continuous (fun v : {v : Fin 5 → ℂ // v ≠ 0} => v.1 k) :=
              fun k => (continuous_apply (A := fun _ : Fin 5 => ℂ) k).comp continuous_subtype_val
            exact (isClosed_eq (((ca 0).mul (ca 2)).sub ((ca 1).pow 2)) continuous_const).inter
              ((isClosed_eq (((ca 1).mul (ca 3)).sub ((ca 2).pow 2)) continuous_const).inter
              ((isClosed_eq (((ca 0).mul (ca 3)).sub ((ca 1).mul (ca 2))) continuous_const).inter
              (isClosed_eq ((((ca 4).pow 2).sub ((ca 0).pow 2)).add ((ca 3).pow 2)) continuous_const)))
          obtain ⟨O', hO', hO'eq⟩ := hU
          have : Projectivization.mk' ℂ ⁻¹' W = S'ᶜ ∪ O' := by
            ext v; constructor
            · intro hv
              rcases hv with hns | ⟨⟨q, hq⟩, hqU, hqeq⟩
              · exact Or.inl fun hs => hns ((mem_SigmaSet_mk v.2).mpr hs)
              · have hvs : v ∈ S' := by
                  have : Projectivization.mk' ℂ v ∈ SigmaSet := hqeq.symm ▸ hq
                  exact (mem_SigmaSet_mk v.2).mp this
                have : (⟨v, hvs⟩ : S') ∈ (fun w : S' => (⟨Projectivization.mk' ℂ w.1,
                    (mem_SigmaSet_mk w.1.2).mpr w.2⟩ : SigmaSet)) ⁻¹' U := by
                  have hsub : (⟨Projectivization.mk' ℂ v, (mem_SigmaSet_mk v.2).mpr hvs⟩ : SigmaSet) = ⟨q, hq⟩ := Subtype.ext hqeq.symm
                  change (⟨Projectivization.mk' ℂ v, (mem_SigmaSet_mk v.2).mpr hvs⟩ : SigmaSet) ∈ U; rw [hsub]; exact hqU
                rw [← hO'eq] at this; exact Or.inr this
            · rintro (hns | hO)
              · exact Or.inl fun hs => hns ((mem_SigmaSet_mk v.2).mp hs)
              · by_cases hvs : v ∈ S'
                · have : (⟨v, hvs⟩ : S') ∈ Subtype.val ⁻¹' O' := hO
                  rw [hO'eq] at this
                  exact Or.inr ⟨_, this, rfl⟩
                · exact Or.inl fun hs => hvs ((mem_SigmaSet_mk v.2).mp hs)
          rw [this]; exact hS'cl.isOpen_compl.union hO'
        refine ⟨W, hW, ?_⟩
        ext ⟨q, hq⟩; simp [W]
    rw [hq.continuous_iff]
    let raw : S' → ProjSpace 29 := fun v =>
      Projectivization.mk ℂ (cVec m v.1.1) (cVec_ne_zero m v.2 v.1.2)
    have heq : SigmaSet.domRestrict ψ ∘
        (fun v : S' => (⟨Projectivization.mk' ℂ v.1, (mem_SigmaSet_mk v.1.2).mpr v.2⟩ : SigmaSet)) =
        raw := by
      ext v
      have hqs : IsSigmaVec (Projectivization.mk ℂ v.1.1 v.1.2).rep :=
        (mem_SigmaSet_mk v.1.2).mpr v.2
      simp only [Function.comp_apply, Set.domRestrict_apply, ψ, Projectivization.mk'_eq_mk, raw]
      rw [dif_pos (show IsSigmaVec (Projectivization.mk ℂ v.1.1 v.1.2).rep from hqs)]
      obtain ⟨c, hc⟩ := rep_eq_unit_smul v.1.2
      exact projMk_eq_of_smul _ _ (pow_ne_zero (4 ^ m + 1) c.ne_zero) (by rw [hc]; exact cVec_smul m (c : ℂ) v.1.1)
    change Continuous (SigmaSet.domRestrict ψ ∘
        (fun v : S' => (⟨Projectivization.mk' ℂ v.1, (mem_SigmaSet_mk v.1.2).mpr v.2⟩ : SigmaSet)))
    rw [heq]
    refine continuous_projMk _ (continuous_pi fun i => ?_) _
    simp only [cVec, segreVec]
    exact ((((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)).mul
      (((continuous_apply _).comp (differentiable_emVec m).continuous).comp
        (continuous_subtype_val.comp continuous_subtype_val))).mul continuous_const)
  have himg : ψ '' SigmaSet = CSet m := by
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩
      dsimp only [ψ]; rw [dif_pos (show IsSigmaVec q.rep from hq)]
      exact (mem_CSet_iff m _).mpr ⟨q.rep, hq, q.rep_nonzero, rfl⟩
    · intro hp
      obtain ⟨x, hs, hne, rfl⟩ := (mem_CSet_iff m p).mp hp
      have hmk : IsSigmaVec (Projectivization.mk ℂ x hne).rep := (mem_SigmaSet_mk hne).mpr hs
      refine ⟨Projectivization.mk ℂ x hne, hmk, ?_⟩
      simp only [ψ, dif_pos hmk]
      obtain ⟨c, hc⟩ := rep_eq_unit_smul hne
      exact projMk_eq_of_smul _ _ (pow_ne_zero _ c.ne_zero) (by rw [hc, cVec_smul])
  rw [← himg]
  exact isConnected_SigmaSet.image ψ hcont

lemma isSmoothProjVariety_CSet (m : ℕ) : IsSmoothProjVariety 29 1 (CSet m) := by
  refine ⟨by norm_num, isConnected_CSet m, cSet_homPolys m, ?_⟩
  intro p hp i hi
  obtain ⟨a, b, hi₀⟩ := cSet_covers m hp
  obtain ⟨G, _⟩ := cSet_localGraph m (a, b, false) hp hi₀
  obtain ⟨U₀, g₀, hU₀, hp₀, hg₀, hz₀, hsurj₀⟩ := G.submersion
  exact submersion_transfer hi₀ hi hU₀ hp₀ hg₀ hz₀ hsurj₀

lemma isSmoothLeaf_CSet (m : ℕ) : folX.IsSmoothLeaf (CSet m) := by
  refine ⟨fun _ hp => hp.1, Set.disjoint_left.mpr fun p hpC hpS => ?_, ?_⟩
  · obtain ⟨x, hs, hne, rfl⟩ := (mem_CSet_iff m p).mp hpC
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp (emVec_ne_zero m hs hne)
    have h0 := hpS.2.2 a b
    have hne0 : (Projectivization.mk ℂ (cVec m x) (cVec_ne_zero m hs hne)).rep (sIdx a b 0) ≠ 0 := by
      rw [mk_rep_ne_zero_iff]; simp [cVec, mul_ne_zero ha hb]
    exact hne0 h0
  · intro t p hpC hi _ v
    obtain ⟨G, lam, hlam, hv₀⟩ := cSet_localGraph m t hpC hi
    change IsTangentVec (CSet m) (folChart t) p v ↔ ∃ c : ℂ, v = c • folVec t (affineCoords (folChart t) p)
    rw [G.tangent_iff hpC hi v, hv₀]
    refine ⟨fun ⟨c, hc⟩ => ⟨c * lam, by rw [hc, smul_smul]⟩,
      fun ⟨c, hc⟩ => ⟨c * lam⁻¹, by rw [hc, smul_smul, mul_assoc, inv_mul_cancel₀ hlam, mul_one]⟩⟩

/-! ### Section 6. Every leaf curve `C_m` has genus `g = 2` (`dim_ℂ H^0(C_m, Ω^1_{C_m}) = 2`) -/

/-- Explicit holomorphic formula for `x ↦ fderiv ℂ (chartTransition i j) x` on `{affineLift i x j ≠ 0}`. -/
noncomputable def liftCoordCLM {N : ℕ} (i : Fin (N + 1)) (l : Fin (N + 1)) :
    (Fin N → ℂ) →L[ℂ] ℂ :=
  if h : l = i then 0 else ContinuousLinearMap.proj (R := ℂ) (predIdx i l h)

lemma hasFDerivAt_affineLift_coord {N : ℕ} (i l : Fin (N + 1)) (x : Fin N → ℂ) :
    HasFDerivAt (fun y : Fin N → ℂ => affineLift i y l) (liftCoordCLM i l) x := by
  by_cases h : l = i
  · subst h; simp only [liftCoordCLM, ↓reduceDIte, affineLift_self]
    exact hasFDerivAt_const 1 x
  · simp only [liftCoordCLM, h, ↓reduceDIte]
    have heq : (fun y : Fin N → ℂ => affineLift i y l) = fun y => y (predIdx i l h) := by
      ext y; conv_lhs => rw [← succAbove_predIdx i l h, affineLift_succAbove]
    rw [heq]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) (predIdx i l h)).hasFDerivAt

noncomputable def chartTransCLM {N : ℕ} (i j : Fin (N + 1)) (x : Fin N → ℂ) :
    (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) :=
  ContinuousLinearMap.pi fun r =>
    ((affineLift i x j ^ 2)⁻¹) •
      (affineLift i x j • liftCoordCLM i (j.succAbove r) -
        affineLift i x (j.succAbove r) • liftCoordCLM i j)

lemma fderiv_chartTransition_eq_clm {N : ℕ} {i j : Fin (N + 1)} {x : Fin N → ℂ}
    (h : affineLift i x j ≠ 0) :
    fderiv ℂ (chartTransition i j) x = chartTransCLM i j x := by
  refine (hasFDerivAt_pi.mpr fun r => ?_).fderiv
  have h1 := hasFDerivAt_affineLift_coord i (j.succAbove r) x
  have h2 := hasFDerivAt_affineLift_coord i j x
  have h2inv : HasFDerivAt (fun y : Fin N → ℂ => (affineLift i y j)⁻¹)
      ((-(affineLift i x j ^ 2)⁻¹) • liftCoordCLM i j) x := by
    exact ((hasFDerivAt_inv h).comp x h2).congr_fderiv (by ext v; simp [mul_comm])
  change HasFDerivAt (fun y : Fin N → ℂ => affineLift i y (j.succAbove r) * (affineLift i y j)⁻¹) _ x
  exact HasFDerivAt.congr_fderiv (h1.fun_mul h2inv) (by ext v; simp; field_simp [h]; ring)

lemma differentiableOn_chartTransCLM {N : ℕ} (i j : Fin (N + 1)) :
    DifferentiableOn ℂ (chartTransCLM i j) {x | affineLift i x j ≠ 0} := by
  intro x (hx : affineLift i x j ≠ 0)
  have hdf : ∀ r : Fin N, DifferentiableAt ℂ (fun y =>
      ((affineLift i y j ^ 2)⁻¹) •
        (affineLift i y j • liftCoordCLM i (j.succAbove r) -
          affineLift i y (j.succAbove r) • liftCoordCLM i j)) x := fun r => by
    have hinv : DifferentiableAt ℂ (fun y => (affineLift i y j ^ 2)⁻¹) x :=
      ((differentiable_affineLift_coord i j).differentiableAt.pow 2).inv (pow_ne_zero 2 hx)
    have hnum : DifferentiableAt ℂ (fun y =>
        affineLift i y j • liftCoordCLM i (j.succAbove r) -
          affineLift i y (j.succAbove r) • liftCoordCLM i j) x :=
      ((differentiable_affineLift_coord i j).differentiableAt.smul_const _).sub
        ((differentiable_affineLift_coord i (j.succAbove r)).differentiableAt.smul_const _)
    exact hinv.smul hnum
  let compPi : (Fin N → (Fin N → ℂ) →L[ℂ] ℂ) →L[ℂ] ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) :=
    { toLinearMap :=
        { toFun := ContinuousLinearMap.pi
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_clm_apply.mpr fun v => continuous_pi fun r =>
        (ContinuousLinearMap.apply ℂ ℂ v).continuous.comp
          (continuous_apply (A := fun _ : Fin N => (Fin N → ℂ) →L[ℂ] ℂ) r) }
  exact (compPi.differentiableAt.comp x (differentiableAt_pi.mpr hdf)).differentiableWithinAt

/-- Pairing of basis 1-form `ω_idx` (`ω₀ = du/v`, `ω₁ = u du/v`) with `folVec (a, b, false)`. -/
noncomputable def bScalar (idx : Fin 2) (a b : Bool) (z : Fin 29 → ℂ) : ℂ :=
  let Z := affineLift (folChart (a, b, false)) z
  if a = false then
    (if idx = 0 then 1 else Z (sIdx 2 (ellChart b) 0)) / 2
  else
    (if idx = 0 then Z (sIdx 1 (ellChart b) 0) else 1) / 2

lemma bScalar_compat (m : ℕ) (idx : Fin 2) (a₁ b₁ a₂ b₂ : Bool) {p : ProjSpace 29}
    (hp : p ∈ CSet m) (h1 : p.rep (folChart (a₁, b₁, false)) ≠ 0)
    (h2 : p.rep (folChart (a₂, b₂, false)) ≠ 0) :
    let uA : ℂ :=
      if a₁ = a₂ then 1
      else if a₁ = false then
        affineLift (folChart (a₁, b₁, false)) (affineCoords (folChart (a₁, b₁, false)) p)
          (sIdx 2 (ellChart b₁) 0)
      else
        affineLift (folChart (a₁, b₁, false)) (affineCoords (folChart (a₁, b₁, false)) p)
          (sIdx 1 (ellChart b₁) 0)
    bScalar idx a₁ b₁ (affineCoords (folChart (a₁, b₁, false)) p) =
      uA * bScalar idx a₂ b₂ (affineCoords (folChart (a₂, b₂, false)) p) := by
  intro uA
  have hZX1 : IsXVec (affineLift (folChart (a₁, b₁, false)) (affineCoords (folChart (a₁, b₁, false)) p)) := isXVec_affineLift hp.1 h1
  set Z₁ := affineLift (folChart (a₁, b₁, false)) (affineCoords (folChart (a₁, b₁, false)) p)
  set Z₂ := affineLift (folChart (a₂, b₂, false)) (affineCoords (folChart (a₂, b₂, false)) p)
  obtain ⟨hx₁, _, hZ₁eq⟩ := (isXVec_norm (affineLift_self (folChart (a₁, b₁, false)) _)).mp hZX1
  have hZ₁2 : Z₁ (folChart (a₂, b₂, false)) ≠ 0 := affineLift_affineCoords_ne_zero h1 h2
  have hrel : ∀ a : Fin 5, Z₂ (sIdx a (ellChart b₂) 0) =
      Z₁ (sIdx a (ellChart b₁) 0) / Z₁ (sIdx (sigChart a₂) (ellChart b₁) 0) := by
    intro a
    have htr := chartTransition_affineCoords h1 h2
    have hZ2l : Z₂ (sIdx a (ellChart b₂) 0) = Z₁ (sIdx a (ellChart b₂) 0) / Z₁ (folChart (a₂, b₂, false)) := by
      rcases Fin.eq_self_or_eq_succAbove (folChart (a₂, b₂, false)) (sIdx a (ellChart b₂) 0) with he | ⟨j, he⟩
      · rw [he]; simp [Z₂, affineLift_self, div_self hZ₁2]
      · rw [he]; simp [Z₂, Z₁, affineLift_succAbove, ← htr, chartTransition]
    have hA1 := congr_fun hZ₁eq (sIdx a (ellChart b₂) 0)
    have hA2 := congr_fun hZ₁eq (folChart (a₂, b₂, false))
    dsimp only [Z₁] at hA1 hA2 hZ2l ⊢
    rw [hZ2l, hA1, hA2]
    simp only [folChart, p1Chart, segreVec_sIdx]
    have hprod : Z₁ (sIdx (sigChart a₂) (ellChart b₁) 0) *
        Z₁ (sIdx (sigChart a₁) (ellChart b₂) 0) * Z₁ (sIdx (sigChart a₁) (ellChart b₁) 0) ≠ 0 := by
      have hZ2' : Z₁ (folChart (a₂, b₂, false)) ≠ 0 := hZ₁2
      dsimp only [Z₁] at hZ2' ⊢; rw [hA2] at hZ2'; simpa [folChart, p1Chart] using hZ2'
    have hxa : Z₁ (sIdx (sigChart a₂) (ellChart b₁) 0) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
    have hyb : Z₁ (sIdx (sigChart a₁) (ellChart b₂) 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
    have hwc : Z₁ (sIdx (sigChart a₁) (ellChart b₁) 0) ≠ 0 := right_ne_zero_of_mul hprod
    have hden' := mul_ne_zero (mul_ne_zero hxa hyb) hwc
    dsimp only [Z₁, folChart, p1Chart] at hden' hxa ⊢
    rw [div_eq_div_iff hden' hxa]; ring
  have hx11 : Z₁ (sIdx (sigChart a₁) (ellChart b₁) 0) = 1 :=
    affineLift_self (folChart (a₁, b₁, false)) _
  have hxa2 : Z₁ (sIdx (sigChart a₂) (ellChart b₁) 0) ≠ 0 := by
    have hprod : Z₁ (folChart (a₂, b₂, false)) ≠ 0 := hZ₁2
    have hA2 := congr_fun hZ₁eq (folChart (a₂, b₂, false))
    dsimp only [Z₁] at hprod hA2; rw [hA2] at hprod
    simp only [folChart, p1Chart, segreVec_sIdx] at hprod
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hf10 : (1 : Fin 2) ≠ 0 := fun h => zero_ne_one (congr_arg Fin.val h).symm
  have hbS : ∀ (id' : Fin 2) (a' b' : Bool) (z : Fin 29 → ℂ),
      bScalar id' a' b' z = (if a' = false then (if id' = 0 then 1 else affineLift (folChart (a', b', false)) z (sIdx 2 (ellChart b') 0)) / 2
        else (if id' = 0 then affineLift (folChart (a', b', false)) z (sIdx 1 (ellChart b') 0) else 1) / 2) := fun _ _ _ _ => rfl
  simp only [hbS, uA]
  change ∀ a : Fin 5, affineLift (folChart (a₂, b₂, false)) (affineCoords (folChart (a₂, b₂, false)) p) (sIdx a (ellChart b₂) 0) =
    affineLift (folChart (a₁, b₁, false)) (affineCoords (folChart (a₁, b₁, false)) p) (sIdx a (ellChart b₁) 0) /
    affineLift (folChart (a₁, b₁, false)) (affineCoords (folChart (a₁, b₁, false)) p) (sIdx (sigChart a₂) (ellChart b₁) 0) at hrel
  cases a₁ <;> cases a₂ <;> fin_cases idx
  · simp
  · have h31 : affineLift (folChart (false, b₁, false)) (affineCoords (folChart (false, b₁, false)) p) (sIdx 3 (ellChart b₁) 0) = 1 := hx11
    simp only [Fin.mk_one, hf10, ↓reduceIte, hrel 2, sigChart, h31, div_one, one_mul]
  · have hx3' : (fun a => Z₁ (sIdx a (ellChart b₁) 0)) 3 = 1 := hx11
    obtain ⟨g0, g1, _⟩ := (isSigmaVec_chart3 hx3').mp hx₁
    have g0' : affineLift (folChart (false, b₁, false)) (affineCoords (folChart (false, b₁, false)) p) (sIdx 0 (ellChart b₁) 0) = affineLift (folChart (false, b₁, false)) (affineCoords (folChart (false, b₁, false)) p) (sIdx 2 (ellChart b₁) 0) ^ 3 := g0
    have g1' : affineLift (folChart (false, b₁, false)) (affineCoords (folChart (false, b₁, false)) p) (sIdx 1 (ellChart b₁) 0) = affineLift (folChart (false, b₁, false)) (affineCoords (folChart (false, b₁, false)) p) (sIdx 2 (ellChart b₁) 0) ^ 2 := g1
    have hxa2' : affineLift (folChart (false, b₁, false)) (affineCoords (folChart (false, b₁, false)) p) (sIdx 0 (ellChart b₁) 0) ≠ 0 := hxa2
    have hu : affineLift (folChart (false, b₁, false)) (affineCoords (folChart (false, b₁, false)) p) (sIdx 2 (ellChart b₁) 0) ≠ 0 :=
      fun h0 => hxa2' (by rw [g0', h0]; norm_num)
    simp only [Fin.zero_eta, ↓reduceIte, reduceCtorEq, hrel 1, sigChart, g0', g1']; field_simp [hu]
  · simp only [Fin.mk_one, hf10, ↓reduceIte, reduceCtorEq]; ring
  · simp only [Fin.zero_eta, ↓reduceIte, reduceCtorEq]; ring
  · have hx0' : (fun a => Z₁ (sIdx a (ellChart b₁) 0)) 0 = 1 := hx11
    obtain ⟨g2, g3, _⟩ := (isSigmaVec_chart0 hx0').mp hx₁
    have g2' : affineLift (folChart (true, b₁, false)) (affineCoords (folChart (true, b₁, false)) p) (sIdx 2 (ellChart b₁) 0) = affineLift (folChart (true, b₁, false)) (affineCoords (folChart (true, b₁, false)) p) (sIdx 1 (ellChart b₁) 0) ^ 2 := g2
    have g3' : affineLift (folChart (true, b₁, false)) (affineCoords (folChart (true, b₁, false)) p) (sIdx 3 (ellChart b₁) 0) = affineLift (folChart (true, b₁, false)) (affineCoords (folChart (true, b₁, false)) p) (sIdx 1 (ellChart b₁) 0) ^ 3 := g3
    have hxa2' : affineLift (folChart (true, b₁, false)) (affineCoords (folChart (true, b₁, false)) p) (sIdx 3 (ellChart b₁) 0) ≠ 0 := hxa2
    have ht : affineLift (folChart (true, b₁, false)) (affineCoords (folChart (true, b₁, false)) p) (sIdx 1 (ellChart b₁) 0) ≠ 0 :=
      fun h0 => hxa2' (by rw [g3', h0]; norm_num)
    simp only [Fin.mk_one, hf10, ↓reduceIte, Bool.true_eq_false, hrel 2, sigChart, g2', g3']; field_simp [ht]
  · have h01 : affineLift (folChart (true, b₁, false)) (affineCoords (folChart (true, b₁, false)) p) (sIdx 0 (ellChart b₁) 0) = 1 := hx11
    simp only [Fin.zero_eta, ↓reduceIte, Bool.true_eq_false, hrel 1, sigChart, h01, div_one, one_mul]
  · simp only [Fin.mk_one, hf10, ↓reduceIte, Bool.true_eq_false]; ring

/-- Extract the unique coefficient `c` in `v = c • folVec t (affineCoords (folChart t) p)`. -/
lemma folVec_ne_zero_on_CSet (m : ℕ) (t : FolIdx) {p : ProjSpace 29}
    (hp : p ∈ CSet m) (hi : p.rep (folChart t) ≠ 0) :
    folVec t (affineCoords (folChart t) p) ≠ 0 := by
  intro h0
  have hs := (folX.zero_iff_sing t p hp.1 hi trivial).mp h0
  exact Set.disjoint_left.mp (isSmoothLeaf_CSet m).2.1 hp hs

open Classical in
noncomputable def bEvalChart (_ : ℕ) (idx : Fin 2) (a b : Bool) (p : ProjSpace 29)
    (i : Fin 30) (v : Fin 29 → ℂ) : ℂ :=
  let t : FolIdx := (a, b, false)
  let vt := fderiv ℂ (chartTransition i (folChart t)) (affineCoords i p) v
  if h : ∃ c : ℂ, vt = c • folVec t (affineCoords (folChart t) p) then
    h.choose * bScalar idx a b (affineCoords (folChart t) p)
  else 0

lemma bEvalChart_spec (m : ℕ) (idx : Fin 2) (a b : Bool) {p : ProjSpace 29} {i : Fin 30}
    {v : Fin 29 → ℂ} (hp : p ∈ CSet m) (_ : p.rep i ≠ 0)
    (ht : p.rep (folChart (a, b, false)) ≠ 0) {c : ℂ}
    (hc : fderiv ℂ (chartTransition i (folChart (a, b, false))) (affineCoords i p) v =
      c • folVec (a, b, false) (affineCoords (folChart (a, b, false)) p)) :
    bEvalChart m idx a b p i v =
      c * bScalar idx a b (affineCoords (folChart (a, b, false)) p) := by
  have hex : ∃ c' : ℂ, fderiv ℂ (chartTransition i (folChart (a, b, false))) (affineCoords i p) v =
      c' • folVec (a, b, false) (affineCoords (folChart (a, b, false)) p) := ⟨c, hc⟩
  simp only [bEvalChart, dif_pos hex]
  have hne := folVec_ne_zero_on_CSet m (a, b, false) hp ht
  have heq : hex.choose = c := smul_left_injective ℂ hne (hex.choose_spec.symm.trans hc)
  rw [heq]

lemma bEvalChart_indep (m : ℕ) (idx : Fin 2) (a₁ b₁ a₂ b₂ : Bool) {p : ProjSpace 29}
    {i : Fin 30} {v : Fin 29 → ℂ} (hp : p ∈ CSet m) (hi : p.rep i ≠ 0)
    (hv : IsTangentVec (CSet m) i p v)
    (h1 : p.rep (folChart (a₁, b₁, false)) ≠ 0) (h2 : p.rep (folChart (a₂, b₂, false)) ≠ 0) :
    bEvalChart m idx a₁ b₁ p i v = bEvalChart m idx a₂ b₂ p i v := by
  let t₁ : FolIdx := (a₁, b₁, false); let t₂ : FolIdx := (a₂, b₂, false)
  have hvt1 := isTangentVec_chartTransition hi h1 hv
  obtain ⟨c₁, hc₁⟩ := ((isSmoothLeaf_CSet m).2.2 t₁ p hp h1 trivial _).mp hvt1
  have hchain : fderiv ℂ (chartTransition i (folChart t₂)) (affineCoords i p) v =
      fderiv ℂ (chartTransition (folChart t₁) (folChart t₂)) (affineCoords (folChart t₁) p)
        (fderiv ℂ (chartTransition i (folChart t₁)) (affineCoords i p) v) := by
    have hev : chartTransition (folChart t₁) (folChart t₂) ∘ chartTransition i (folChart t₁)
        =ᶠ[nhds (affineCoords i p)] chartTransition i (folChart t₂) := by
      have ho1 := (isOpen_lift_ne_zero i (folChart t₁)).mem_nhds
        (affineLift_affineCoords_ne_zero hi h1)
      have ho2 := (isOpen_lift_ne_zero i (folChart t₂)).mem_nhds
        (affineLift_affineCoords_ne_zero hi h2)
      filter_upwards [ho1, ho2] with x hx1 hx2
      have hx12 : affineLift (folChart t₁) (chartTransition i (folChart t₁) x) (folChart t₂) ≠ 0 := by
        have := congr_fun (affineLift_eq_smul_chartTransition hx1) (folChart t₂)
        intro h0; simp [h0] at this; exact hx2 this
      rw [Function.comp_apply, ← affineCoords_mkLift (folChart t₂) (chartTransition _ _ _),
        mkLift_chartTransition hx12, mkLift_chartTransition hx1,
        ← mkLift_chartTransition hx2, affineCoords_mkLift]
    have hd1 := differentiableAt_chartTransition (affineLift_affineCoords_ne_zero hi h1)
    have hd12 : DifferentiableAt ℂ (chartTransition (folChart t₁) (folChart t₂))
        (chartTransition i (folChart t₁) (affineCoords i p)) := by
      rw [chartTransition_affineCoords hi h1]
      exact differentiableAt_chartTransition (affineLift_affineCoords_ne_zero h1 h2)
    rw [← hev.fderiv_eq, fderiv_comp _ hd12 hd1, chartTransition_affineCoords hi h1,
      ContinuousLinearMap.comp_apply]
  have hcoc := (folX_cocycle_calc t₁ t₂ hp.1 h1 h2).2
  simp only [t₁, t₂, ↓reduceIte, mul_one] at hcoc
  have hsc := bScalar_compat m idx a₁ b₁ a₂ b₂ hp h1 h2
  let uA12 : ℂ := match a₁, a₂ with
    | false, false => 1
    | false, true => affineLift (folChart t₁) (affineCoords (folChart t₁) p) (sIdx 2 (ellChart b₁) 0)
    | true, false => affineLift (folChart t₁) (affineCoords (folChart t₁) p) (sIdx 1 (ellChart b₁) 0)
    | true, true => 1
  have hcoc' : fderiv ℂ (chartTransition (folChart t₁) (folChart t₂)) (affineCoords (folChart t₁) p)
      (folVec t₁ (affineCoords (folChart t₁) p)) = uA12 • folVec t₂ (affineCoords (folChart t₂) p) := by
    have huA12 : (if a₁ = a₂ then 1 else if a₁ = false then
        affineLift (folChart (a₁, b₁, false)) (affineCoords (folChart (a₁, b₁, false)) p) (sIdx 2 (ellChart b₁) (p1Chart false))
      else affineLift (folChart (a₁, b₁, false)) (affineCoords (folChart (a₁, b₁, false)) p) (sIdx 1 (ellChart b₁) (p1Chart false))) = uA12 := by
      cases a₁ <;> cases a₂ <;> simp [uA12, t₁, p1Chart]
    rw [huA12] at hcoc; exact hcoc
  change fderiv ℂ (chartTransition i (folChart t₁)) (affineCoords i p) v = c₁ • folVec t₁ (affineCoords (folChart t₁) p) at hc₁
  have hc₂ : fderiv ℂ (chartTransition i (folChart t₂)) (affineCoords i p) v =
      (c₁ * uA12) • folVec t₂ (affineCoords (folChart t₂) p) := by
    rw [hchain, hc₁, map_smul, hcoc', smul_smul]
  rw [bEvalChart_spec m idx a₁ b₁ hp hi h1 hc₁, bEvalChart_spec m idx a₂ b₂ hp hi h2 hc₂, hsc]
  cases a₁ <;> cases a₂ <;> simp only [uA12, t₁, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> ring

open Classical in
noncomputable def bForm (m : ℕ) (idx : Fin 2) : HolomorphicOneForm 29 (CSet m) where
  toFun p i v := if h : p ∈ CSet m ∧ p.rep i ≠ 0 ∧ IsTangentVec (CSet m) i p v then
      let ab := cSet_covers m h.1
      bEvalChart m idx ab.choose ab.choose_spec.choose p i v
    else 0
  zero_outside p i v h := by
    classical
    have hn : ¬ (p ∈ CSet m ∧ p.rep i ≠ 0 ∧ IsTangentVec (CSet m) i p v) := by
      rintro ⟨h1, h2, h3⟩; rcases h with h | h | h <;> contradiction
    simp [dif_neg hn]
  add_tangent p hp i hi v w hv hw := by
    classical
    have hvw := isTangentVec_add hv hw
    simp only [dif_pos (show p ∈ CSet m ∧ p.rep _ ≠ 0 ∧ IsTangentVec (CSet m) _ p _ from ⟨hp, hi, hv⟩),
      dif_pos (show p ∈ CSet m ∧ p.rep _ ≠ 0 ∧ IsTangentVec (CSet m) _ p _ from ⟨hp, hi, hw⟩),
      dif_pos (show p ∈ CSet m ∧ p.rep _ ≠ 0 ∧ IsTangentVec (CSet m) _ p _ from ⟨hp, hi, hvw⟩)]
    set a := (cSet_covers m hp).choose
    set b := (cSet_covers m hp).choose_spec.choose
    have ht : p.rep (folChart (a, b, false)) ≠ 0 := (cSet_covers m hp).choose_spec.choose_spec
    obtain ⟨cv, hcv⟩ := ((isSmoothLeaf_CSet m).2.2 (a, b, false) p hp ht trivial _).mp
      (isTangentVec_chartTransition hi ht hv)
    obtain ⟨cw, hcw⟩ := ((isSmoothLeaf_CSet m).2.2 (a, b, false) p hp ht trivial _).mp
      (isTangentVec_chartTransition hi ht hw)
    have hcvw : fderiv ℂ (chartTransition i (folChart (a, b, false))) (affineCoords i p) (v + w) =
        (cv + cw) • folVec (a, b, false) (affineCoords (folChart (a, b, false)) p) := by
      change fderiv ℂ (chartTransition i (folChart (a, b, false))) (affineCoords i p) v = cv • folVec (a, b, false) (affineCoords (folChart (a, b, false)) p) at hcv
      change fderiv ℂ (chartTransition i (folChart (a, b, false))) (affineCoords i p) w = cw • folVec (a, b, false) (affineCoords (folChart (a, b, false)) p) at hcw
      rw [map_add, hcv, hcw, add_smul]
    rw [bEvalChart_spec m idx a b hp hi ht hcv, bEvalChart_spec m idx a b hp hi ht hcw,
      bEvalChart_spec m idx a b hp hi ht hcvw, add_mul]
  smul_tangent p hp i hi c v hv := by
    classical
    have hcv' := isTangentVec_smul hv c
    simp only [dif_pos (show p ∈ CSet m ∧ p.rep _ ≠ 0 ∧ IsTangentVec (CSet m) _ p _ from ⟨hp, hi, hv⟩),
      dif_pos (show p ∈ CSet m ∧ p.rep _ ≠ 0 ∧ IsTangentVec (CSet m) _ p _ from ⟨hp, hi, hcv'⟩)]
    set a := (cSet_covers m hp).choose
    set b := (cSet_covers m hp).choose_spec.choose
    have ht : p.rep (folChart (a, b, false)) ≠ 0 := (cSet_covers m hp).choose_spec.choose_spec
    obtain ⟨cv, hcv⟩ := ((isSmoothLeaf_CSet m).2.2 (a, b, false) p hp ht trivial _).mp
      (isTangentVec_chartTransition hi ht hv)
    have hsm : fderiv ℂ (chartTransition i (folChart (a, b, false))) (affineCoords i p) (c • v) =
        (c * cv) • folVec (a, b, false) (affineCoords (folChart (a, b, false)) p) := by
      change fderiv ℂ (chartTransition i (folChart (a, b, false))) (affineCoords i p) v = cv • folVec (a, b, false) (affineCoords (folChart (a, b, false)) p) at hcv
      change fderiv ℂ (chartTransition i (folChart (a, b, false))) (affineCoords i p) v = _ at hcv
      rw [map_smul, hcv, smul_smul]
    rw [bEvalChart_spec m idx a b hp hi ht hcv, bEvalChart_spec m idx a b hp hi ht hsm, mul_assoc]
  compat p hp i j hi hj v hv := by
    classical
    have hvj := isTangentVec_chartTransition hi hj hv
    simp only [dif_pos (show p ∈ CSet m ∧ p.rep _ ≠ 0 ∧ IsTangentVec (CSet m) _ p _ from ⟨hp, hi, hv⟩),
      dif_pos (show p ∈ CSet m ∧ p.rep _ ≠ 0 ∧ IsTangentVec (CSet m) _ p _ from ⟨hp, hj, hvj⟩)]
    set a := (cSet_covers m hp).choose
    set b := (cSet_covers m hp).choose_spec.choose
    have ht : p.rep (folChart (a, b, false)) ≠ 0 := (cSet_covers m hp).choose_spec.choose_spec
    let t0 : FolIdx := (a, b, false)
    obtain ⟨cv, hcv⟩ := ((isSmoothLeaf_CSet m).2.2 t0 p hp ht trivial _).mp
      (isTangentVec_chartTransition hi ht hv)
    have hchain : fderiv ℂ (chartTransition j (folChart t0)) (affineCoords j p)
        (fderiv ℂ (chartTransition i j) (affineCoords i p) v) =
        fderiv ℂ (chartTransition i (folChart t0)) (affineCoords i p) v := by
      have hev : chartTransition j (folChart t0) ∘ chartTransition i j
          =ᶠ[nhds (affineCoords i p)] chartTransition i (folChart t0) := by
        filter_upwards [(isOpen_lift_ne_zero i j).mem_nhds (affineLift_affineCoords_ne_zero hi hj),
          (isOpen_lift_ne_zero i (folChart t0)).mem_nhds (affineLift_affineCoords_ne_zero hi ht)]
          with x hx1 hx2
        have hx12 : affineLift j (chartTransition i j x) (folChart t0) ≠ 0 := by
          have := congr_fun (affineLift_eq_smul_chartTransition hx1) (folChart t0)
          intro h0; simp [h0] at this; exact hx2 this
        rw [Function.comp_apply, ← affineCoords_mkLift (folChart t0) (chartTransition _ _ _),
          mkLift_chartTransition hx12, mkLift_chartTransition hx1,
          ← mkLift_chartTransition hx2, affineCoords_mkLift]
      have hd1 := differentiableAt_chartTransition (affineLift_affineCoords_ne_zero hi hj)
      have hd2 : DifferentiableAt ℂ (chartTransition j (folChart t0))
          (chartTransition i j (affineCoords i p)) := by
        rw [chartTransition_affineCoords hi hj]
        exact differentiableAt_chartTransition (affineLift_affineCoords_ne_zero hj ht)
      rw [← hev.fderiv_eq, fderiv_comp _ hd2 hd1, chartTransition_affineCoords hi hj,
        ContinuousLinearMap.comp_apply]
    rw [bEvalChart_spec m idx a b hp hj ht (hchain.trans hcv),
      bEvalChart_spec m idx a b hp hi ht hcv]
  holomorphic p hp i hi := by
    classical
    obtain ⟨a, b, ht⟩ := cSet_covers m hp
    let t0 : FolIdx := (a, b, false)
    let i₀ := folChart t0
    let b₀ := ellChart b
    -- Build ambient holomorphic 1-form α₀ on an open U₀ ∋ affineCoords i₀ p
    have hα₀ : ∃ (U₀ : Set (Fin 29 → ℂ)) (α₀ : (Fin 29 → ℂ) → (Fin 29 → ℂ) →L[ℂ] ℂ),
        IsOpen U₀ ∧ affineCoords i₀ p ∈ U₀ ∧ DifferentiableOn ℂ α₀ U₀ ∧
        ∀ q ∈ CSet m, q.rep i₀ ≠ 0 → affineCoords i₀ q ∈ U₀ →
          α₀ (affineCoords i₀ q) (folVec t0 (affineCoords i₀ q)) =
            bScalar idx a b (affineCoords i₀ q) := by
      have hZ_sig : ∀ q ∈ CSet m, ∀ hq : q.rep i₀ ≠ 0,
          IsSigmaVec (fun r => affineLift i₀ (affineCoords i₀ q) (sIdx r b₀ 0)) ∧
          affineLift i₀ (affineCoords i₀ q) (sIdx (sigChart a) b₀ 0) = 1 ∧
          ∀ (r : Fin 5) (hr : sIdx r b₀ 0 ≠ i₀),
            folVec t0 (affineCoords i₀ q) (predIdx i₀ (sIdx r b₀ 0) hr) =
              sigVF a (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) r := by
        intro q hq hqi
        have hZX : IsXVec (affineLift i₀ (affineCoords i₀ q)) := isXVec_affineLift hq.1 hqi
        obtain ⟨hs, _, _⟩ := (isXVec_norm (affineLift_self i₀ (affineCoords i₀ q))).mp hZX
        refine ⟨hs, affineLift_self i₀ _, fun r hr => ?_⟩
        simp only [folVec, folFullVec, succAbove_predIdx, sUnidx_sIdx, t0, p1Chart, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, i₀, b₀, ellVF_chart, mul_zero, add_zero]
        have h1' : affineLift (folChart (a, b, false)) (affineCoords (folChart (a, b, false)) q)
            (sIdx (sigChart a) (ellChart b) 0) = 1 := affineLift_self _ _
        simp [h1']
      cases ha : a
      · have hju : sIdx 2 b₀ 0 ≠ i₀ := fun h => by have h1 : (2 : Fin 5) = sigChart a := (sIdx_inj h).1; rw [ha] at h1; exact (by norm_num : (2 : ℕ) ≠ 3) (congr_arg Fin.val h1)
        have hjv : sIdx 4 b₀ 0 ≠ i₀ := fun h => by have h1 : (4 : Fin 5) = sigChart a := (sIdx_inj h).1; rw [ha] at h1; exact (by norm_num : (4 : ℕ) ≠ 3) (congr_arg Fin.val h1)
        let ku := predIdx i₀ (sIdx 2 b₀ 0) hju
        let kv := predIdx i₀ (sIdx 4 b₀ 0) hjv
        by_cases hv0 : affineCoords i₀ p kv ≠ 0
        · let num : (Fin 29 → ℂ) → ℂ := fun z => if idx = 0 then 1 else z ku
          have hnum : Differentiable ℂ num := by
            simp only [num]; split_ifs; exacts [differentiable_const 1, differentiable_apply ku]
          let U₀ : Set (Fin 29 → ℂ) := {z | z kv ≠ 0}
          refine ⟨U₀, fun z => (num z / z kv) • ContinuousLinearMap.proj (R := ℂ) ku,
            isOpen_ne.preimage (continuous_apply kv), hv0,
            fun z (hz : z kv ≠ 0) => (by have h1 : DifferentiableAt ℂ num z := hnum.differentiableAt; have h2 : DifferentiableAt ℂ (fun y : Fin 29 → ℂ => y kv) z := (differentiable_apply kv).differentiableAt; have hd : DifferentiableAt ℂ (fun y : Fin 29 → ℂ => num y / y kv) z := (by simp only [div_eq_mul_inv]; exact h1.mul (h2.inv hz)); exact (hd.smul_const _).differentiableWithinAt),
            fun q hq hqi (hqU : affineCoords i₀ q kv ≠ 0) => ?_⟩
          have ⟨_, _, hf⟩ := hZ_sig q hq hqi
          simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
            ku, hf 2 hju, bScalar, num]
          subst ha
          have hu_eq : affineLift i₀ (affineCoords i₀ q) (sIdx 2 b₀ 0) = affineCoords i₀ q ku := by
            rw [← succAbove_predIdx i₀ (sIdx 2 b₀ 0) hju, affineLift_succAbove]
          have hv_eq : affineLift i₀ (affineCoords i₀ q) (sIdx 4 b₀ 0) = affineCoords i₀ q kv := by
            rw [← succAbove_predIdx i₀ (sIdx 4 b₀ 0) hjv, affineLift_succAbove]
          have h1' : sigVF false (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) 2 = (1 / 2) * affineCoords i₀ q kv := by
            dsimp only [sigVF]; rw [Pi.smul_apply, smul_eq_mul, hv_eq]; rfl
          have h2' : (if idx = 0 then (1 : ℂ) else affineLift i₀ (affineCoords i₀ q) (sIdx 2 b₀ 0)) =
              (if idx = 0 then 1 else affineCoords i₀ q ku) := by rw [hu_eq]
          simp only [if_true]
          change ((if idx = 0 then (1 : ℂ) else affineCoords i₀ q ku) / affineCoords i₀ q kv) *
              sigVF false (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) 2 =
            (if idx = 0 then 1 else affineLift i₀ (affineCoords i₀ q) (sIdx 2 b₀ 0)) / 2
          rw [h1', h2', show (if idx = 0 then (1 : ℂ) else affineCoords i₀ q ku) / affineCoords i₀ q kv * (1 / 2 * affineCoords i₀ q kv) =
            ((if idx = 0 then 1 else affineCoords i₀ q ku) / affineCoords i₀ q kv * affineCoords i₀ q kv) / 2 by ring, div_mul_cancel₀ _ hqU]
        · push Not at hv0
          have ⟨hsp, h1p, _⟩ := hZ_sig p hp ht
          have hu0 : affineCoords i₀ p ku ≠ 0 := by
            subst ha
            obtain ⟨_, _, g4⟩ := (isSigmaVec_chart3 h1p).mp hsp
            have hv' : affineLift i₀ (affineCoords i₀ p) (sIdx 4 b₀ 0) = 0 := by
              rw [← succAbove_predIdx i₀ (sIdx 4 b₀ 0) hjv, affineLift_succAbove]; exact hv0
            have hu' : affineLift i₀ (affineCoords i₀ p) (sIdx 2 b₀ 0) = affineCoords i₀ p ku := by
              rw [← succAbove_predIdx i₀ (sIdx 2 b₀ 0) hju, affineLift_succAbove]
            intro h0; simp [hv', hu', h0] at g4
          let num : (Fin 29 → ℂ) → ℂ := fun z => if idx = 0 then 1 else z ku
          have hnum : Differentiable ℂ num := by
            simp only [num]; split_ifs; exacts [differentiable_const 1, differentiable_apply ku]
          let U₀ : Set (Fin 29 → ℂ) := {z | z ku ≠ 0}
          refine ⟨U₀, fun z => (num z / (3 * z ku ^ 5)) • ContinuousLinearMap.proj (R := ℂ) kv,
            isOpen_ne.preimage (continuous_apply ku), hu0,
            fun z (hz : z ku ≠ 0) => (by have h1 : DifferentiableAt ℂ num z := hnum.differentiableAt; have h2 : DifferentiableAt ℂ (fun y : Fin 29 → ℂ => 3 * y ku ^ 5) z := (((differentiable_apply ku).differentiableAt.pow 5).const_mul 3); have hd : DifferentiableAt ℂ (fun y : Fin 29 → ℂ => num y / (3 * y ku ^ 5)) z := (by simp only [div_eq_mul_inv]; exact h1.mul (h2.inv (mul_ne_zero (by norm_num) (pow_ne_zero 5 hz)))); exact (hd.smul_const _).differentiableWithinAt),
            fun q hq hqi (hqU : affineCoords i₀ q ku ≠ 0) => ?_⟩
          have ⟨_, _, hf⟩ := hZ_sig q hq hqi
          simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
            kv, hf 4 hjv, bScalar, num]
          subst ha
          have hu_eq : affineLift i₀ (affineCoords i₀ q) (sIdx 2 b₀ 0) = affineCoords i₀ q ku := by
            rw [← succAbove_predIdx i₀ (sIdx 2 b₀ 0) hju, affineLift_succAbove]
          have h1' : sigVF false (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) 4 =
              (1 / 2) * (3 * (affineCoords i₀ q ku) ^ 5) := by
            dsimp only [sigVF]; rw [Pi.smul_apply, smul_eq_mul, hu_eq]; rfl
          have h2' : (if idx = 0 then (1 : ℂ) else affineLift i₀ (affineCoords i₀ q) (sIdx 2 b₀ 0)) =
              (if idx = 0 then 1 else affineCoords i₀ q ku) := by rw [hu_eq]
          simp only [if_true]
          change ((if idx = 0 then (1 : ℂ) else affineCoords i₀ q ku) / (3 * (affineCoords i₀ q ku) ^ 5)) *
              sigVF false (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) 4 =
            (if idx = 0 then 1 else affineLift i₀ (affineCoords i₀ q) (sIdx 2 b₀ 0)) / 2
          have hden : 3 * (affineCoords i₀ q ku) ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hqU)
          rw [h1', h2', show (if idx = 0 then (1 : ℂ) else affineCoords i₀ q ku) / (3 * (affineCoords i₀ q ku) ^ 5) * (1 / 2 * (3 * (affineCoords i₀ q ku) ^ 5)) =
            ((if idx = 0 then 1 else affineCoords i₀ q ku) / (3 * (affineCoords i₀ q ku) ^ 5) * (3 * (affineCoords i₀ q ku) ^ 5)) / 2 by ring, div_mul_cancel₀ _ hden]
      · have hjt : sIdx 1 b₀ 0 ≠ i₀ := fun h => by have h1 : (1 : Fin 5) = sigChart a := (sIdx_inj h).1; rw [ha] at h1; exact (by norm_num : (1 : ℕ) ≠ 0) (congr_arg Fin.val h1)
        have hjw : sIdx 4 b₀ 0 ≠ i₀ := fun h => by have h1 : (4 : Fin 5) = sigChart a := (sIdx_inj h).1; rw [ha] at h1; exact (by norm_num : (4 : ℕ) ≠ 0) (congr_arg Fin.val h1)
        let kt := predIdx i₀ (sIdx 1 b₀ 0) hjt
        let kw := predIdx i₀ (sIdx 4 b₀ 0) hjw
        by_cases hw0 : affineCoords i₀ p kw ≠ 0
        · let num : (Fin 29 → ℂ) → ℂ := fun z => -(if idx = 0 then z kt else 1)
          have hnum : Differentiable ℂ num := by
            refine Differentiable.neg ?_
            split_ifs; exacts [differentiable_apply kt, differentiable_const 1]
          let U₀ : Set (Fin 29 → ℂ) := {z | z kw ≠ 0}
          refine ⟨U₀, fun z => (num z / z kw) • ContinuousLinearMap.proj (R := ℂ) kt,
            isOpen_ne.preimage (continuous_apply kw), hw0,
            fun z (hz : z kw ≠ 0) => (by have h1 : DifferentiableAt ℂ num z := hnum.differentiableAt; have h2 : DifferentiableAt ℂ (fun y : Fin 29 → ℂ => y kw) z := (differentiable_apply kw).differentiableAt; have hd : DifferentiableAt ℂ (fun y : Fin 29 → ℂ => num y / y kw) z := (by simp only [div_eq_mul_inv]; exact h1.mul (h2.inv hz)); exact (hd.smul_const _).differentiableWithinAt),
            fun q hq hqi (hqU : affineCoords i₀ q kw ≠ 0) => ?_⟩
          have ⟨_, _, hf⟩ := hZ_sig q hq hqi
          simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
            kt, hf 1 hjt, bScalar, num]
          subst ha
          have ht_eq : affineLift i₀ (affineCoords i₀ q) (sIdx 1 b₀ 0) = affineCoords i₀ q kt := by
            rw [← succAbove_predIdx i₀ (sIdx 1 b₀ 0) hjt, affineLift_succAbove]
          have hw_eq : affineLift i₀ (affineCoords i₀ q) (sIdx 4 b₀ 0) = affineCoords i₀ q kw := by
            rw [← succAbove_predIdx i₀ (sIdx 4 b₀ 0) hjw, affineLift_succAbove]
          have h1' : sigVF true (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) 1 =
              (1 / 2) * -(affineCoords i₀ q kw) := by
            dsimp only [sigVF]; rw [Pi.smul_apply, smul_eq_mul, hw_eq]; rfl
          have h2' : (if idx = 0 then affineLift i₀ (affineCoords i₀ q) (sIdx 1 b₀ 0) else 1) =
              (if idx = 0 then affineCoords i₀ q kt else 1) := by rw [ht_eq]
          simp only [Bool.true_eq_false, if_false]
          change (-(if idx = 0 then affineCoords i₀ q kt else 1) / affineCoords i₀ q kw) *
              sigVF true (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) 1 =
            (if idx = 0 then affineLift i₀ (affineCoords i₀ q) (sIdx 1 b₀ 0) else 1) / 2
          rw [h1', h2', show -(if idx = 0 then affineCoords i₀ q kt else 1) / affineCoords i₀ q kw * (1 / 2 * -(affineCoords i₀ q kw)) =
            ((if idx = 0 then affineCoords i₀ q kt else 1) / affineCoords i₀ q kw * affineCoords i₀ q kw) / 2 by ring, div_mul_cancel₀ _ hqU]
        · push Not at hw0
          have ⟨hsp, h1p, _⟩ := hZ_sig p hp ht
          have ht0' : affineCoords i₀ p kt ≠ 0 := by
            subst ha
            obtain ⟨_, _, g4⟩ := (isSigmaVec_chart0 h1p).mp hsp
            have hw' : affineLift i₀ (affineCoords i₀ p) (sIdx 4 b₀ 0) = 0 := by
              rw [← succAbove_predIdx i₀ (sIdx 4 b₀ 0) hjw, affineLift_succAbove]; exact hw0
            have ht' : affineLift i₀ (affineCoords i₀ p) (sIdx 1 b₀ 0) = affineCoords i₀ p kt := by
              rw [← succAbove_predIdx i₀ (sIdx 1 b₀ 0) hjt, affineLift_succAbove]
            intro h0; simp [hw', ht', h0] at g4
          let num : (Fin 29 → ℂ) → ℂ := fun z => if idx = 0 then z kt else 1
          have hnum : Differentiable ℂ num := by
            simp only [num]; split_ifs; exacts [differentiable_apply kt, differentiable_const 1]
          let U₀ : Set (Fin 29 → ℂ) := {z | z kt ≠ 0}
          refine ⟨U₀, fun z => (num z / (3 * z kt ^ 5)) • ContinuousLinearMap.proj (R := ℂ) kw,
            isOpen_ne.preimage (continuous_apply kt), ht0',
            fun z (hz : z kt ≠ 0) => (by have h1 : DifferentiableAt ℂ num z := hnum.differentiableAt; have h2 : DifferentiableAt ℂ (fun y : Fin 29 → ℂ => 3 * y kt ^ 5) z := (((differentiable_apply kt).differentiableAt.pow 5).const_mul 3); have hd : DifferentiableAt ℂ (fun y : Fin 29 → ℂ => num y / (3 * y kt ^ 5)) z := (by simp only [div_eq_mul_inv]; exact h1.mul (h2.inv (mul_ne_zero (by norm_num) (pow_ne_zero 5 hz)))); exact (hd.smul_const _).differentiableWithinAt),
            fun q hq hqi (hqU : affineCoords i₀ q kt ≠ 0) => ?_⟩
          have ⟨_, _, hf⟩ := hZ_sig q hq hqi
          simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
            kw, hf 4 hjw, bScalar, num]
          subst ha
          have ht_eq : affineLift i₀ (affineCoords i₀ q) (sIdx 1 b₀ 0) = affineCoords i₀ q kt := by
            rw [← succAbove_predIdx i₀ (sIdx 1 b₀ 0) hjt, affineLift_succAbove]
          have h1' : sigVF true (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) 4 =
              (1 / 2) * (3 * (affineCoords i₀ q kt) ^ 5) := by
            dsimp only [sigVF]; rw [Pi.smul_apply, smul_eq_mul, ht_eq]; rfl
          have h2' : (if idx = 0 then affineLift i₀ (affineCoords i₀ q) (sIdx 1 b₀ 0) else 1) =
              (if idx = 0 then affineCoords i₀ q kt else 1) := by rw [ht_eq]
          simp only [Bool.true_eq_false, if_false]
          change ((if idx = 0 then affineCoords i₀ q kt else 1) / (3 * (affineCoords i₀ q kt) ^ 5)) *
              sigVF true (fun r' => affineLift i₀ (affineCoords i₀ q) (sIdx r' b₀ 0)) 4 =
            (if idx = 0 then affineLift i₀ (affineCoords i₀ q) (sIdx 1 b₀ 0) else 1) / 2
          have hden : 3 * (affineCoords i₀ q kt) ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hqU)
          rw [h1', h2', show (if idx = 0 then affineCoords i₀ q kt else 1) / (3 * (affineCoords i₀ q kt) ^ 5) * (1 / 2 * (3 * (affineCoords i₀ q kt) ^ 5)) =
            ((if idx = 0 then affineCoords i₀ q kt else 1) / (3 * (affineCoords i₀ q kt) ^ 5) * (3 * (affineCoords i₀ q kt) ^ 5)) / 2 by ring, div_mul_cancel₀ _ hden]
    obtain ⟨U₀, α₀, hU₀, hp₀, hd₀, hval₀⟩ := hα₀
    let V : Set (Fin 29 → ℂ) := {x | affineLift i x i₀ ≠ 0}
    have hV : IsOpen V := isOpen_lift_ne_zero i i₀
    have hcV : ContinuousOn (chartTransition i i₀) V :=
      fun x hx => (differentiableAt_chartTransition hx).continuousAt.continuousWithinAt
    let U : Set (Fin 29 → ℂ) := V ∩ chartTransition i i₀ ⁻¹' U₀
    have hU : IsOpen U := hcV.isOpen_inter_preimage hV hU₀
    have hpU : affineCoords i p ∈ U :=
      ⟨affineLift_affineCoords_ne_zero hi ht, by change chartTransition i i₀ (affineCoords i p) ∈ U₀; rw [chartTransition_affineCoords hi ht]; exact hp₀⟩
    let α : (Fin 29 → ℂ) → (Fin 29 → ℂ) →L[ℂ] ℂ :=
      fun x => (α₀ (chartTransition i i₀ x)).comp (chartTransCLM i i₀ x)
    have hdα : DifferentiableOn ℂ α U := fun x hx => by
      have h1 : DifferentiableWithinAt ℂ (fun y => α₀ (chartTransition i i₀ y)) U x :=
        (hd₀.differentiableAt (hU₀.mem_nhds hx.2)).comp_differentiableWithinAt x
          (differentiableAt_chartTransition hx.1).differentiableWithinAt
      have h2 : DifferentiableWithinAt ℂ (chartTransCLM i i₀) U x :=
        (differentiableOn_chartTransCLM i i₀).mono Set.inter_subset_left x hx
      exact h1.clm_comp h2
    refine ⟨U, α, hU, hpU, hdα, fun q hq hqi hqU v hv => ?_⟩
    simp only [dif_pos (show q ∈ CSet m ∧ q.rep i ≠ 0 ∧ IsTangentVec (CSet m) i q v from ⟨hq, hqi, hv⟩)]
    have hqt : q.rep i₀ ≠ 0 := by
      rw [congr_fun (rep_eq_smul_affineLift hqi) i₀]; exact mul_ne_zero hqi hqU.1
    rw [bEvalChart_indep m idx _ _ a b hq hqi hv (cSet_covers m hq).choose_spec.choose_spec hqt]
    obtain ⟨c, hc⟩ := ((isSmoothLeaf_CSet m).2.2 t0 q hq hqt trivial _).mp
      (isTangentVec_chartTransition hqi hqt hv)
    change fderiv ℂ (chartTransition i i₀) (affineCoords i q) v = c • folVec (a, b, false) (affineCoords i₀ q) at hc
    rw [bEvalChart_spec m idx a b hq hqi hqt hc]
    have hqU₀ : affineCoords i₀ q ∈ U₀ := by have h2' : chartTransition i i₀ (affineCoords i q) ∈ U₀ := hqU.2; rw [chartTransition_affineCoords hqi hqt] at h2'; exact h2'
    simp only [α, ContinuousLinearMap.comp_apply, ← fderiv_chartTransition_eq_clm hqU.1, chartTransition_affineCoords hqi hqt, hc, map_smul, smul_eq_mul]
    exact congr_arg (c * ·) (hval₀ q hq hqt hqU₀).symm

lemma bForm_on_folVec (m : ℕ) (idx : Fin 2) (a b : Bool) {p : ProjSpace 29}
    (hp : p ∈ CSet m) (ht : p.rep (folChart (a, b, false)) ≠ 0) :
    (bForm m idx).toFun p (folChart (a, b, false))
      (folVec (a, b, false) (affineCoords (folChart (a, b, false)) p)) =
      bScalar idx a b (affineCoords (folChart (a, b, false)) p) := by
  classical
  let i₀ := folChart (a, b, false)
  let v := folVec (a, b, false) (affineCoords i₀ p)
  have hv : IsTangentVec (CSet m) i₀ p v :=
    ((isSmoothLeaf_CSet m).2.2 (a, b, false) p hp ht trivial v).mpr ⟨1, (one_smul ℂ v).symm⟩
  change (if h : p ∈ CSet m ∧ p.rep i₀ ≠ 0 ∧ IsTangentVec (CSet m) i₀ p v then
    bEvalChart m idx (cSet_covers m h.1).choose (cSet_covers m h.1).choose_spec.choose p i₀ v
    else 0) = _
  rw [dif_pos ⟨hp, ht, hv⟩,
    bEvalChart_indep m idx _ _ a b hp ht hv (cSet_covers m hp).choose_spec.choose_spec ht]
  have hid : fderiv ℂ (chartTransition i₀ i₀) (affineCoords i₀ p) v = (1 : ℂ) • v := by
    have hself : chartTransition i₀ i₀ = id := by
      ext x j; simp [chartTransition, affineLift_self, affineLift_succAbove]
    simp [hself]
  simpa using bEvalChart_spec m idx a b hp ht ht hid

/-- Riemann removable singularity across a finite set of bounded singularities in `ℂ`. -/
lemma entire_of_diff_compl_finite {F : Set ℂ} (hF : F.Finite) {f : ℂ → ℂ}
    (hdf : DifferentiableOn ℂ f Fᶜ)
    (hbdd : ∀ w ∈ F, ∃ M : ℝ, ∀ᶠ z in nhdsWithin w {w}ᶜ, ‖f z‖ ≤ M) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ∈ Fᶜ, g z = f z := by
  classical
  induction F, hF using Set.Finite.induction_on generalizing f with
  | empty => exact ⟨f, differentiableOn_univ.mp (by simpa using hdf), fun _ _ => rfl⟩
  | @insert w S hw hS ih =>
    obtain ⟨M, hM⟩ := hbdd w (Set.mem_insert w S)
    have hopen : IsOpen (Sᶜ : Set ℂ) := hS.isClosed.isOpen_compl
    have hwS : Sᶜ ∈ nhds w := hopen.mem_nhds hw
    have hd_punc : ∀ᶠ z in nhdsWithin w {w}ᶜ, DifferentiableAt ℂ f z := by
      have ho : IsOpen ((insert w S)ᶜ : Set ℂ) := (hS.insert w).isClosed.isOpen_compl
      have hmem : (insert w S)ᶜ ∈ nhdsWithin w {w}ᶜ := by
        rw [mem_nhdsWithin]
        refine ⟨Sᶜ, hopen, hw, fun z ⟨hzS, hzw⟩ => ?_⟩
        simp [Set.mem_insert_iff, show z ≠ w from hzw, show z ∉ S from hzS]
      filter_upwards [hmem] with z hz
      exact hdf.differentiableAt (ho.mem_nhds hz)
    have hlo : (fun z : ℂ => f z - 0) =o[nhdsWithin w {w}ᶜ] fun z => (z - w)⁻¹ := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have hM' : 0 < max M 1 := by positivity
      have hball : Metric.ball w (ε / max M 1) ∈ nhdsWithin w {w}ᶜ :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds w (div_pos hε hM'))
      filter_upwards [hM, hball, self_mem_nhdsWithin] with z hfz hzb hzw
      have hzw0 : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
      rw [Metric.mem_ball, dist_eq_norm] at hzb
      rw [sub_zero, norm_inv]
      have h1 : ‖f z‖ * ‖z - w‖ ≤ ε :=
        calc ‖f z‖ * ‖z - w‖ ≤ max M 1 * (ε / max M 1) :=
              mul_le_mul (hfz.trans (le_max_left M 1)) hzb.le hzw0.le hM'.le
          _ = ε := mul_div_cancel₀ ε hM'.ne'
      exact (le_div_iff₀ hzw0).mpr (by linarith)
    have hupd : DifferentiableAt ℂ (Function.update f w (Filter.limUnder (nhdsWithin w {w}ᶜ) f)) w := by
      have ho : IsOpen ((insert w S)ᶜ : Set ℂ) := (hS.insert w).isClosed.isOpen_compl
      have hsub : {z ∈ Sᶜ | z ≠ w} = (insert w S)ᶜ := by
        ext z; simp [Set.mem_insert_iff, and_comm]
      have hlo' : (fun z => f z - f w) =o[nhdsWithin w {w}ᶜ] fun z => (z - w)⁻¹ := by
        have hconst : (fun _ : ℂ => f w) =o[nhdsWithin w {w}ᶜ] fun z => (z - w)⁻¹ :=
          Asymptotics.isLittleO_of_tendsto'
            (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz h0 => (sub_ne_zero.mpr hz (inv_eq_zero.mp h0)).elim)
            (by
              have hcont : Continuous (fun z : ℂ => f w * (z - w)) := continuous_const.mul (continuous_id.sub continuous_const)
              have ht : Filter.Tendsto (fun z : ℂ => f w * (z - w)) (nhds w) (nhds 0) := by simpa using hcont.tendsto w
              exact (ht.mono_left nhdsWithin_le_nhds).congr fun z => by rw [div_inv_eq_mul])
        simpa using hlo.sub hconst
      have hdo := Complex.differentiableOn_update_limUnder_of_isLittleO hwS
        (hdf.mono fun z hz => by simp [Set.mem_insert_iff, show z ≠ w from hz.2, show z ∉ S from hz.1]) hlo'

      exact hdo.differentiableAt hwS
    let f₁ := Function.update f w (Filter.limUnder (nhdsWithin w {w}ᶜ) f)
    have hdf₁ : DifferentiableOn ℂ f₁ Sᶜ := by
      intro z hz
      by_cases hzw : z = w
      · subst hzw; exact hupd.differentiableWithinAt
      · have hzi : z ∈ (insert w S)ᶜ := by simp [Set.mem_insert_iff, hzw, show z ∉ S from hz]
        have hev : f₁ =ᶠ[nhds z] f := by
          filter_upwards [isOpen_ne.mem_nhds hzw] with y hy
          exact Function.update_of_ne hy _ f
        exact (hev.differentiableAt_iff.mpr
          (hdf.differentiableAt ((hS.insert w).isClosed.isOpen_compl.mem_nhds hzi))).differentiableWithinAt
    have hbdd₁ : ∀ u ∈ S, ∃ M' : ℝ, ∀ᶠ z in nhdsWithin u {u}ᶜ, ‖f₁ z‖ ≤ M' := by
      intro u hu
      obtain ⟨M', hM'⟩ := hbdd u (Set.mem_insert_of_mem w hu)
      have huw : u ≠ w := fun h => hw (h ▸ hu)
      refine ⟨M', ?_⟩
      filter_upwards [hM', nhdsWithin_le_nhds (isOpen_ne.mem_nhds huw)] with z hz hzw
      simpa [f₁, Function.update_of_ne hzw] using hz
    obtain ⟨g, hg, hgeq⟩ := ih hdf₁ hbdd₁
    refine ⟨g, hg, fun z hz => ?_⟩
    have hzw : z ≠ w := fun h => hz (h ▸ Set.mem_insert w S)
    have hzS : z ∈ Sᶜ := fun h => hz (Set.mem_insert_of_mem w h)
    rw [hgeq z hzS]; exact Function.update_of_ne hzw _ f

/-- Entire function with at most linear growth at infinity is affine linear. -/
lemma entire_affine_of_linear_growth {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {C R : ℝ} (hR : 0 < R) (_ : 0 ≤ C) (hb : ∀ z : ℂ, R ≤ ‖z‖ → ‖g z‖ ≤ C * ‖z‖) :
    ∃ c₀ c₁ : ℂ, ∀ z : ℂ, g z = c₀ + c₁ * z := by
  have hd : Differentiable ℂ (dslope g 0) := differentiableOn_univ.mp ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ (0 : ℂ)))).mpr hg.differentiableOn)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  let M : ℝ := max M₀ (C + ‖g 0‖ / R)
  have hbdd : ∀ z : ℂ, ‖dslope g 0 z‖ ≤ M := by
    intro z
    by_cases hz : ‖z‖ ≤ R
    · exact (hM₀ z (by simpa using hz)).trans (le_max_left _ _)
    · push Not at hz
      have hzne : z ≠ 0 := norm_pos_iff.mp (hR.trans hz)
      rw [dslope_of_ne g (show z ≠ 0 from hzne), slope_def_field, sub_zero, norm_div]
      refine le_trans ?_ (le_max_right M₀ _)
      calc ‖g z - g 0‖ / ‖z‖ ≤ (‖g z‖ + ‖g 0‖) / ‖z‖ :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) (hR.trans hz).le
        _ ≤ (C * ‖z‖ + ‖g 0‖) / ‖z‖ :=
            div_le_div_of_nonneg_right (add_le_add_left (hb z hz.le) _) (hR.trans hz).le
        _ = C + ‖g 0‖ / ‖z‖ := by field_simp [(hR.trans hz).ne']
        _ ≤ C + ‖g 0‖ / R := add_le_add_right
            (div_le_div_of_nonneg_left (norm_nonneg _) hR hz.le) C
  have hconst : ∀ z : ℂ, dslope g 0 z = dslope g 0 0 := fun z =>
    hd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨M, Set.forall_mem_range.mpr hbdd⟩) z 0
  refine ⟨g 0, dslope g 0 0, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · have := hconst z
    rw [dslope_of_ne g hz, slope_def_field, sub_zero, div_eq_iff hz] at this
    linear_combination this

open Classical in
/-- Evaluate any `ω : HolomorphicOneForm 29 (CSet m)` against `2 • sigVF a x` at `x ∈ Σ₂`. -/
noncomputable def omegaPair (m : ℕ) (ω : HolomorphicOneForm 29 (CSet m))
    (a : Bool) (x : Fin 5 → ℂ) : ℂ :=
  if h : IsSigmaVec x ∧ x (sigChart a) = 1 then
    let b : Bool := if emVec m x 2 ≠ 0 then false else true
    let p := Projectivization.mk ℂ (cVec m x) (cVec_ne_zero m h.1 (fun h0 => by simp [h0] at h))
    let i₀ := folChart (a, b, false)
    2 * ω.toFun p i₀ (folVec (a, b, false) (affineCoords i₀ p))
  else 0

lemma omegaPair_chart (m : ℕ) (ω : HolomorphicOneForm 29 (CSet m))
    (a b : Bool) {x : Fin 5 → ℂ} (hx : IsSigmaVec x) (h1 : x (sigChart a) = 1)
    (hb : emVec m x (ellChart b) ≠ 0) :
    let p := Projectivization.mk ℂ (cVec m x) (cVec_ne_zero m hx (fun h0 => by simp [h0] at h1))
    let i₀ := folChart (a, b, false)
    omegaPair m ω a x = 2 * ω.toFun p i₀ (folVec (a, b, false) (affineCoords i₀ p)) := by
  intro p i₀
  have hne : x ≠ 0 := fun h0 => by simp [h0] at h1
  simp only [omegaPair, dif_pos (⟨hx, h1⟩ : IsSigmaVec x ∧ _)]
  set b₁ : Bool := if emVec m x 2 ≠ 0 then false else true
  have hb₁ : emVec m x (ellChart b₁) ≠ 0 := by
    by_cases h2 : emVec m x 2 ≠ 0
    · simp [b₁, h2, ellChart]
    · simp only [b₁, h2, ↓reduceIte, ellChart]
      exact (isEllVec_cover (emVec_ell m hx) (emVec_ne_zero m hx hne)).resolve_left h2
  have hpC : p ∈ CSet m := (mem_CSet_mk m _).mpr (isCVec_cVec m hx)
  have hpi₁ : p.rep (folChart (a, b₁, false)) ≠ 0 := by
    rw [mk_rep_ne_zero_iff]; simp [folChart, p1Chart, cVec, h1, hb₁]
  have hpi : p.rep i₀ ≠ 0 := by
    rw [mk_rep_ne_zero_iff]; simp [i₀, folChart, p1Chart, cVec, h1, hb]
  have hcoc := (folX_cocycle_calc (a, b₁, false) (a, b, false) hpC.1 hpi₁ hpi).2
  simp only [↓reduceIte, mul_one, one_smul] at hcoc
  have htan : IsTangentVec (CSet m) (folChart (a, b₁, false)) p
      (folVec (a, b₁, false) (affineCoords (folChart (a, b₁, false)) p)) :=
    ((isSmoothLeaf_CSet m).2.2 (a, b₁, false) p hpC hpi₁ trivial _).mpr ⟨1, (one_smul ℂ _).symm⟩
  rw [← ω.compat p hpC _ i₀ hpi₁ hpi _ htan, hcoc]

lemma omegaPair_holo (m : ℕ) (ω : HolomorphicOneForm 29 (CSet m)) (a : Bool)
    {γ : ℂ → Fin 5 → ℂ} {z₀ : ℂ} (hd : DifferentiableAt ℂ γ z₀)
    (hev : ∀ᶠ z in nhds z₀, IsSigmaVec (γ z) ∧ γ z (sigChart a) = 1) :
    DifferentiableAt ℂ (fun z => omegaPair m ω a (γ z)) z₀ := by
  have ⟨hx₀, h1₀⟩ := hev.self_of_nhds
  have hne₀ : γ z₀ ≠ 0 := fun h0 => by simp [h0] at h1₀
  obtain ⟨b, hb₀⟩ : ∃ b : Bool, emVec m (γ z₀) (ellChart b) ≠ 0 :=
    (isEllVec_cover (emVec_ell m hx₀) (emVec_ne_zero m hx₀ hne₀)).elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  let t : FolIdx := (a, b, false)
  let i₀ := folChart t
  let p₀ := Projectivization.mk ℂ (cVec m (γ z₀)) (cVec_ne_zero m hx₀ hne₀)
  have hp₀ : p₀ ∈ CSet m := (mem_CSet_mk m _).mpr (isCVec_cVec m hx₀)
  have hpi₀ : p₀.rep i₀ ≠ 0 := by
    rw [mk_rep_ne_zero_iff]; simp [i₀, t, folChart, p1Chart, cVec, h1₀, hb₀]
  obtain ⟨U, α, hU, hpU, hdα, hαeq⟩ := ω.holomorphic p₀ hp₀ i₀ hpi₀
  let coords : ℂ → Fin 29 → ℂ := fun z j =>
    cVec m (γ z) (i₀.succAbove j) / cVec m (γ z) i₀
  have hci₀ : cVec m (γ z₀) i₀ ≠ 0 := by simp [cVec, i₀, t, folChart, p1Chart, h1₀, hb₀]
  have hd_cVec : DifferentiableAt ℂ (fun z => cVec m (γ z)) z₀ := by
    have hdE : DifferentiableAt ℂ (fun z => emVec m (γ z)) z₀ :=
      (differentiable_emVec m).differentiableAt.comp z₀ hd
    exact differentiableAt_pi.mpr fun l =>
      (((differentiableAt_pi.mp hd) _).mul ((differentiableAt_pi.mp hdE) _)).mul_const _
  have hd_coords : DifferentiableAt ℂ coords z₀ :=
    differentiableAt_pi.mpr fun j =>
      ((differentiableAt_pi.mp hd_cVec) _).div ((differentiableAt_pi.mp hd_cVec) i₀) hci₀
  have hc0 : coords z₀ = affineCoords i₀ p₀ := (affineCoords_mk _ i₀ hci₀).symm
  let expr : ℂ → ℂ := fun z => 2 * α (coords z) (folVec t (coords z))
  have hd_expr : DifferentiableAt ℂ expr z₀ := by
    have h1 : DifferentiableAt ℂ (fun z => α (coords z)) z₀ :=
      (hdα.differentiableAt (hU.mem_nhds (hc0 ▸ hpU))).comp z₀ hd_coords
    have h2 : DifferentiableAt ℂ (fun z => folVec t (coords z)) z₀ :=
      (differentiable_folVec t).differentiableAt.comp z₀ hd_coords
    exact (h1.clm_apply h2).const_mul 2
  have heq : (fun z => omegaPair m ω a (γ z)) =ᶠ[nhds z₀] expr := by
    have h1 := ((differentiable_emVec m).continuous.continuousAt.comp hd.continuousAt)
    have heb : ∀ᶠ z in nhds z₀, emVec m (γ z) (ellChart b) ≠ 0 :=
      ((continuous_apply (ellChart b)).continuousAt.comp h1).eventually (isOpen_ne.mem_nhds hb₀)
    have hcU : ∀ᶠ z in nhds z₀, coords z ∈ U :=
      hd_coords.continuousAt.eventually (hU.mem_nhds (hc0 ▸ hpU))
    filter_upwards [hev, heb, hcU] with z ⟨hxz, h1z⟩ hbz hzU
    rw [omegaPair_chart m ω a b hxz h1z hbz]
    have hnez : γ z ≠ 0 := fun h0 => by simp [h0] at h1z
    let pz := Projectivization.mk ℂ (cVec m (γ z)) (cVec_ne_zero m hxz hnez)
    have hpz : pz ∈ CSet m := (mem_CSet_mk m _).mpr (isCVec_cVec m hxz)
    have hcz : cVec m (γ z) i₀ ≠ 0 := by simp [cVec, i₀, t, folChart, p1Chart, h1z, hbz]
    have hpzi : pz.rep i₀ ≠ 0 := (mk_rep_ne_zero_iff _ i₀).mpr hcz
    have hac : affineCoords i₀ pz = coords z := affineCoords_mk _ i₀ hcz
    have htan : IsTangentVec (CSet m) i₀ pz (folVec t (affineCoords i₀ pz)) :=
      ((isSmoothLeaf_CSet m).2.2 t pz hpz hpzi trivial _).mpr ⟨1, (one_smul ℂ _).symm⟩
    rw [hαeq pz hpz hpzi (hac ▸ hzU) _ htan, hac]
  exact heq.differentiableAt_iff.mpr hd_expr

lemma omegaPair_trans (m : ℕ) (ω : HolomorphicOneForm 29 (CSet m)) {u v : ℂ}
    (huv : v ^ 2 = u ^ 6 - 1) (hu : u ≠ 0) :
    omegaPair m ω false (sigVec u v) = u * omegaPair m ω true (sigInfVec u⁻¹ (v / u ^ 3)) := by
  have hs0 : IsSigmaVec (sigVec u v) := isSigmaVec_sigVec huv
  have hinf : (v / u ^ 3) ^ 2 = 1 - (u⁻¹) ^ 6 := by
    rw [div_pow, huv]; field_simp [hu]
  have hs1 : IsSigmaVec (sigInfVec u⁻¹ (v / u ^ 3)) := isSigmaVec_sigInfVec hinf
  obtain ⟨b, hb⟩ : ∃ b : Bool, emVec m (sigVec u v) (ellChart b) ≠ 0 :=
    (isEllVec_cover (emVec_ell m hs0) (emVec_ne_zero m hs0 (sigVec_ne_zero u v))).elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  have hrel : sigInfVec u⁻¹ (v / u ^ 3) = (u ^ 3)⁻¹ • sigVec u v := by
    ext r; fin_cases r <;> simp [sigInfVec, sigVec] <;> field_simp [hu]
  have hb1 : emVec m (sigInfVec u⁻¹ (v / u ^ 3)) (ellChart b) ≠ 0 := by
    rw [hrel, emVec_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 3 hu))) hb
  have hpeq : Projectivization.mk ℂ (cVec m (sigInfVec u⁻¹ (v / u ^ 3)))
      (cVec_ne_zero m hs1 (sigInfVec_ne_zero _ _)) =
      Projectivization.mk ℂ (cVec m (sigVec u v)) (cVec_ne_zero m hs0 (sigVec_ne_zero u v)) := by
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((u ^ 3)⁻¹ ^ (4 ^ m + 1))
      (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 3 hu))), ?_⟩
    simp_rw [hrel, cVec_smul]; rfl
  let p := Projectivization.mk ℂ (cVec m (sigVec u v)) (cVec_ne_zero m hs0 (sigVec_ne_zero u v))
  have hp : p ∈ CSet m := (mem_CSet_mk m _).mpr (isCVec_cVec m hs0)
  have hi0 : p.rep (folChart (false, b, false)) ≠ 0 := by
    dsimp only [p]; rw [mk_rep_ne_zero_iff]; simpa [folChart, sigChart, p1Chart, cVec, segreVec, sigVec] using hb
  have hi1 : p.rep (folChart (true, b, false)) ≠ 0 := by
    dsimp only [p]; rw [mk_rep_ne_zero_iff]; simp only [folChart, sigChart, p1Chart, cVec, segreVec_sIdx, Matrix.cons_val_zero, mul_one, ne_eq, mul_eq_zero, not_or]; exact ⟨by simp [sigVec, pow_ne_zero 3 hu], hb⟩
  rw [omegaPair_chart m ω false b hs0 rfl hb, omegaPair_chart m ω true b hs1 rfl hb1]
  simp only [hpeq]
  have htan : IsTangentVec (CSet m) (folChart (false, b, false)) p
      (folVec (false, b, false) (affineCoords (folChart (false, b, false)) p)) :=
    ((isSmoothLeaf_CSet m).2.2 (false, b, false) p hp hi0 trivial _).mpr ⟨1, (one_smul ℂ _).symm⟩
  have hcoc := (folX_cocycle_calc (false, b, false) (true, b, false) hp.1 hi0 hi1).2
  have hu_coord : affineLift (folChart (false, b, false))
      (affineCoords (folChart (false, b, false)) p) (sIdx 2 (ellChart b) 0) = u := by
    have hj : sIdx 2 (ellChart b) 0 ≠ folChart (false, b, false) := fun h => by
      have := (sIdx_inj h).1; simp [sigChart] at this
    rw [← succAbove_predIdx _ _ hj, affineLift_succAbove, affineCoords_mk _ _ (by simpa [folChart, sigChart, p1Chart, cVec, segreVec, sigVec] using hb)]; dsimp only; rw [succAbove_predIdx]
    simp only [folChart, sigChart, p1Chart, cVec, segreVec_sIdx, sigVec, Matrix.cons_val_zero, Matrix.cons_val, mul_one, one_mul]; exact mul_div_cancel_right₀ u hb
  simp only [Bool.false_eq_true, ↓reduceIte, p1Chart, mul_one, hu_coord] at hcoc
  have htan1 : IsTangentVec (CSet m) (folChart (true, b, false)) p
      (folVec (true, b, false) (affineCoords (folChart (true, b, false)) p)) :=
    ((isSmoothLeaf_CSet m).2.2 (true, b, false) p hp hi1 trivial _).mpr ⟨1, (one_smul ℂ _).symm⟩
  rw [← ω.compat p hp _ _ hi0 hi1 _ htan, hcoc, ω.smul_tangent p hp _ hi1 u _ htan1]
  ring

lemma hasGenus_CSet (m : ℕ) : HasGenus 29 (CSet m) 2 := by
  refine ⟨bForm m, ?_, ?_⟩
  · -- Linear independence: evaluate at (u, v) = (0, I) and (1, 0)
    intro c hc
    have heval : ∀ (u v : ℂ), v ^ 2 = u ^ 6 - 1 → c 0 + c 1 * u = 0 := by
      intro u v huv
      have hs : IsSigmaVec (sigVec u v) := isSigmaVec_sigVec huv
      let p := Projectivization.mk ℂ (cVec m (sigVec u v))
        (cVec_ne_zero m hs (sigVec_ne_zero u v))
      have hp : p ∈ CSet m := (mem_CSet_mk m _).mpr (isCVec_cVec m hs)
      obtain ⟨b, hb⟩ : ∃ b : Bool, emVec m (sigVec u v) (ellChart b) ≠ 0 :=
        (isEllVec_cover (emVec_ell m hs) (emVec_ne_zero m hs (sigVec_ne_zero u v))).elim
          (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      let i₀ := folChart (false, b, false)
      have hi : p.rep i₀ ≠ 0 := by
        dsimp only [p]; rw [mk_rep_ne_zero_iff]; simpa [i₀, folChart, sigChart, p1Chart, cVec, segreVec, sigVec] using hb
      have htan : IsTangentVec (CSet m) i₀ p (folVec (false, b, false) (affineCoords i₀ p)) :=
        ((isSmoothLeaf_CSet m).2.2 (false, b, false) p hp hi trivial _).mpr ⟨1, (one_smul ℂ _).symm⟩
      have h0 := hc p hp i₀ hi _ htan
      rw [Fin.sum_univ_two, bForm_on_folVec m 0 false b hp hi,
        bForm_on_folVec m 1 false b hp hi] at h0
      have hu_eq : affineLift i₀ (affineCoords i₀ p) (sIdx 2 (ellChart b) 0) = u := by
        have hj : sIdx 2 (ellChart b) 0 ≠ i₀ := fun h => by
          have := (sIdx_inj h).1; simp [sigChart] at this
        rw [← succAbove_predIdx _ _ hj, affineLift_succAbove, affineCoords_mk _ _ (by simpa [i₀, folChart, sigChart, p1Chart, cVec, segreVec, sigVec] using hb)]; dsimp only; rw [succAbove_predIdx]
        simp only [i₀, folChart, sigChart, p1Chart, cVec, segreVec_sIdx, sigVec, Matrix.cons_val_zero, Matrix.cons_val, mul_one, one_mul]; exact mul_div_cancel_right₀ u hb
      have hf10 : (1 : Fin 2) ≠ 0 := fun h => zero_ne_one (congr_arg Fin.val h).symm
      simp only [bScalar, ↓reduceIte, hf10, show folChart (false, b, false) = i₀ from rfl, hu_eq] at h0
      linear_combination 2 * h0
    have h0 := heval 0 Complex.I (by simp)
    have h1 := heval 1 0 (by norm_num)
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]
    · linear_combination h0
    · linear_combination h1 - h0
  · -- Spanning: every ω ∈ H^0(C_m, Ω^1) is c₀ ω₀ + c₁ ω₁ via removable singularities + Liouville
    intro ω
    let Φ : ℂ → ℂ → ℂ := fun u v => omegaPair m ω false (sigVec u v)
    let F : Set ℂ := {u | u ^ 6 - 1 = 0}
    have hF : F.Finite := by
      have hne : (Polynomial.X ^ 6 - 1 : Polynomial ℂ) ≠ 0 := by
        intro h; have := congr_arg (Polynomial.eval 0) h; norm_num at this
      exact ((Polynomial.X ^ 6 - 1 : Polynomial ℂ).roots.toFinset : Set ℂ).toFinite.subset
        fun u (hu : u ^ 6 - 1 = 0) => by simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hu]
    let vBranch : ℂ → ℂ := fun u => (u ^ 6 - 1) ^ (1 / 2 : ℂ)
    have hvB_sq : ∀ u : ℂ, (vBranch u) ^ 2 = u ^ 6 - 1 := fun u => by
      simp only [vBranch, ← Complex.cpow_nat_mul]; norm_num
    -- Boundedness of Φ(u, v) near infinity: ‖Φ(u, v)‖ ≤ C_inf * ‖u‖ for ‖u‖ ≥ 2
    have hinf_bdd : ∃ C_inf : ℝ, 0 < C_inf ∧
        (∀ sgn : ℂ, sgn = 1 ∨ sgn = -1 →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t w : ℂ, ‖t‖ < δ → ‖w - sgn‖ < δ → w ^ 2 = 1 - t ^ 6 →
            ‖omegaPair m ω true (sigInfVec t w)‖ ≤ C_inf) ∧
        ∀ u v : ℂ, 2 ≤ ‖u‖ → v ^ 2 = u ^ 6 - 1 → ‖Φ u v‖ ≤ C_inf * ‖u‖ := by
      have hloc_inf : ∀ sgn : ℂ, sgn = 1 ∨ sgn = -1 →
          ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ t w : ℂ, ‖t‖ < δ → ‖w - sgn‖ < δ → w ^ 2 = 1 - t ^ 6 →
            ‖omegaPair m ω true (sigInfVec t w)‖ ≤ M := by
        intro sgn hsgn
        have hsne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with hs | hs <;> (rw [hs]; norm_num)
        obtain ⟨B, Vw, hB, hVw, hcB, hcV, hdiff, hval, hpow, huniq, _⟩ :=
          nthRootFun_spec (n := 2) (by norm_num) hsne
        let f : ℂ → ℂ := fun t => 1 - t ^ 6
        let γ : ℂ → Fin 5 → ℂ := fun t => sigInfVec t (nthRootFun 2 sgn (f t))
        have h0B : (0 : ℂ) ∈ f ⁻¹' B := by simpa [f, hs2] using hcB
        have hdγ : DifferentiableAt ℂ γ 0 :=
          differentiableAt_pi.mpr fun r => by
            fin_cases r <;> simp only [γ, sigInfVec
              ]
            · exact differentiableAt_const 1
            · exact differentiableAt_id
            · exact differentiableAt_id.pow 2
            · exact differentiableAt_id.pow 3
            · exact (hdiff.differentiableAt (hB.mem_nhds (by simpa [f, hs2] using hcB))).comp 0
                (by fun_prop)
        have hcont : ContinuousAt (fun t => omegaPair m ω true (γ t)) 0 := by
          refine (omegaPair_holo m ω true hdγ ?_).continuousAt
          filter_upwards [(hB.preimage (by fun_prop : Continuous f)).mem_nhds h0B] with t ht
          exact ⟨isSigmaVec_sigInfVec (hpow (f t) ht).1, rfl⟩
        let M : ℝ := ‖omegaPair m ω true (γ 0)‖ + 1
        have hballM : ∀ᶠ t in nhds (0 : ℂ), ‖omegaPair m ω true (γ t)‖ ≤ M := by
          filter_upwards [hcont.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t ht
          rw [dist_eq_norm] at ht
          have := norm_sub_norm_le (omegaPair m ω true (γ t)) (omegaPair m ω true (γ 0))
          linarith
        obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem hballM ((hB.preimage (by fun_prop : Continuous f)).mem_nhds h0B))
        obtain ⟨δ₂, hδ₂, hd2⟩ := Metric.mem_nhds_iff.mp (hVw.mem_nhds hcV)
        refine ⟨M, min δ₁ δ₂, by positivity, lt_min hδ₁ hδ₂, fun t w ht hw htw => ?_⟩
        have ht1 : t ∈ Metric.ball (0 : ℂ) δ₁ := by
          simpa using lt_of_lt_of_le ht (min_le_left _ _)
        have hw2 : w ∈ Vw := hd2 (by
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_lt_of_le hw (min_le_right _ _))
        have hweq : nthRootFun 2 sgn (f t) = w := by
          simpa [f, htw] using huniq w hw2 (by simpa [f, ← htw] using (hd1 ht1).2)
        have : sigInfVec t w = γ t := by simp [γ, hweq]
        rw [this]; exact (hd1 ht1).1
      obtain ⟨M₁, δ₁, hM₁, hδ₁, hb₁⟩ := hloc_inf 1 (Or.inl rfl)
      obtain ⟨M₂, δ₂, hM₂, hδ₂, hb₂⟩ := hloc_inf (-1) (Or.inr rfl)
      let δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      -- For ‖u‖ ≥ R₀ (large), t = u⁻¹ has ‖t‖ < δ and w = v / u^3 has w^2 = 1 - t^6 close to 1,
      -- so min(‖w - 1‖, ‖w + 1‖) < δ.
      let R₀ : ℝ := max 2 (max ((δ / 2)⁻¹) ((min (δ / 2) 1)⁻¹))
      have hR₀ : 2 ≤ R₀ := le_max_left _ _
      have hlarge : ∀ u v : ℂ, R₀ ≤ ‖u‖ → v ^ 2 = u ^ 6 - 1 →
          ‖Φ u v‖ ≤ max M₁ M₂ * ‖u‖ := by
        intro u v hu huv
        have hupos : 0 < ‖u‖ := lt_of_lt_of_le (by norm_num) (hR₀.trans hu)
        have hune : u ≠ 0 := norm_pos_iff.mp hupos
        rw [show Φ u v = u * omegaPair m ω true (sigInfVec u⁻¹ (v / u ^ 3)) from
          omegaPair_trans m ω huv hune, norm_mul, mul_comm ‖u‖]
        refine mul_le_mul_of_nonneg_right ?_ hupos.le
        set t := u⁻¹; set w := v / u ^ 3
        have ht_le : ‖t‖ ≤ min (δ / 2) 1 := by
          rw [norm_inv]
          have : (min (δ / 2) 1)⁻¹ ≤ ‖u‖ :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
          exact inv_le_of_inv_le₀ (lt_min (half_pos hδ) zero_lt_one) this
        have ht_lt : ‖t‖ < δ := lt_of_le_of_lt (ht_le.trans (min_le_left _ _)) (half_lt_self hδ)
        have ht1 : ‖t‖ ≤ 1 := ht_le.trans (min_le_right _ _)
        have htw : w ^ 2 = 1 - t ^ 6 := by simp only [w, t, div_pow, huv]; field_simp [hune]
        have hw2_1 : ‖w - 1‖ * ‖w + 1‖ < δ := by
          rw [← norm_mul, show (w - 1) * (w + 1) = w ^ 2 - 1 by ring, htw,
            show 1 - t ^ 6 - 1 = -t ^ 6 by ring, norm_neg, norm_pow]
          have : ‖t‖ ^ 6 ≤ ‖t‖ := by
            calc ‖t‖ ^ 6 = ‖t‖ * ‖t‖ ^ 5 := by ring
              _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) ht1) (norm_nonneg _)
              _ = ‖t‖ := mul_one _
          exact lt_of_le_of_lt this ht_lt
        by_cases hwm : ‖w - 1‖ < δ
        · exact (hb₁ t w (lt_of_lt_of_le ht_lt (min_le_left _ _))
            (lt_of_lt_of_le hwm (min_le_left _ _)) htw).trans (le_max_left _ _)
        · push Not at hwm
          have hwp : ‖w - (-1)‖ < δ := by
            rw [sub_neg_eq_add]
            by_contra hge; push Not at hge
            have : δ ≤ ‖w - 1‖ * ‖w + 1‖ := by
              have h1 : ‖w - 1‖ + ‖w + 1‖ ≥ 2 := by
                have := norm_sub_le (w + 1) (w - 1)
                rw [show (w + 1) - (w - 1) = (2 : ℂ) by ring, show ‖(2 : ℂ)‖ = 2 by norm_num] at this
                linarith
              -- Actually ‖w^2 - 1‖ ≤ (δ/2)^6 and max(‖w-1‖,‖w+1‖) ≥ 1!
              have h6 : ‖w - 1‖ * ‖w + 1‖ ≤ δ / 2 := by
                rw [← norm_mul, show (w - 1) * (w + 1) = -t ^ 6 by rw [show (w-1)*(w+1) = w^2-1 by ring, htw]; ring,
                  norm_neg, norm_pow]
                calc ‖t‖ ^ 6 ≤ ‖t‖ := by
                      calc ‖t‖ ^ 6 = ‖t‖ * ‖t‖ ^ 5 := by ring
                        _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) ht1) (norm_nonneg _)
                        _ = ‖t‖ := mul_one _
                  _ ≤ δ / 2 := ht_le.trans (min_le_left _ _)
              have hmax : 1 ≤ ‖w - 1‖ ∨ 1 ≤ ‖w + 1‖ := by
                by_contra hn; push Not at hn; linarith
              rcases hmax with hm | hm
              · calc δ = 1 * δ := (one_mul δ).symm
                  _ ≤ ‖w - 1‖ * ‖w + 1‖ := mul_le_mul hm hge hδ.le (by linarith)
              · calc δ = δ * 1 := (mul_one δ).symm
                  _ ≤ ‖w - 1‖ * ‖w + 1‖ := mul_le_mul hwm hm zero_le_one (hδ.le.trans hwm)
            linarith
          exact (hb₂ t w (lt_of_lt_of_le ht_lt (min_le_right _ _))
            (lt_of_lt_of_le hwp (min_le_right _ _)) htw).trans (le_max_right _ _)
      -- On the compact annulus {2 ≤ ‖u‖ ≤ R₀, v^2 = u^6 - 1}, Φ(u, v) is continuous hence bounded!
      let K : Set (ℂ × ℂ) := {q | 2 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ R₀ ∧ q.2 ^ 2 = q.1 ^ 6 - 1}
      have hKcomp : IsCompact K := by
        refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
        · exact (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
            ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
            (isClosed_eq (continuous_snd.pow 2) ((continuous_fst.pow 6).sub continuous_const)))
        · rw [isBounded_iff_forall_norm_le]
          refine ⟨max R₀ (R₀ ^ 6 + 1), fun ⟨u, v⟩ ⟨_, hu, hv⟩ => ?_⟩
          rw [Prod.norm_def]
          refine max_le (hu.trans (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
          have hv2 : ‖v‖ ^ 2 ≤ R₀ ^ 6 + 1 := by
            rw [← norm_pow, hv]
            calc ‖u ^ 6 - 1‖ ≤ ‖u ^ 6‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = ‖u‖ ^ 6 + 1 := by simp
              _ ≤ R₀ ^ 6 + 1 := add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hu 6) 1
          by_cases hv1 : ‖v‖ ≤ 1
          · have : (0 : ℝ) ≤ R₀ ^ 6 := by positivity
            linarith
          · push Not at hv1
            have : ‖v‖ ≤ ‖v‖ ^ 2 := by nlinarith
            linarith
      have hKcont : ContinuousOn (fun q : ℂ × ℂ => Φ q.1 q.2) K := by
        intro ⟨u₀, v₀⟩ ⟨hu2, _, huv₀⟩
        have hvne : v₀ ≠ 0 := by
          intro h0; simp [h0] at huv₀
          have : ‖u₀‖ ^ 6 = 1 := by
            rw [← norm_pow, show u₀ ^ 6 = 1 by linear_combination -huv₀, norm_one]
          have : (2 : ℝ) ^ 6 ≤ ‖u₀‖ ^ 6 := pow_le_pow_left₀ (by norm_num) hu2 6
          linarith
        obtain ⟨B, Vv, hB, hVv, hcB, hcV, hdiff, _, hpow, huniq, _⟩ :=
          nthRootFun_spec (n := 2) (by norm_num) hvne
        let f : ℂ → ℂ := fun u => u ^ 6 - 1
        let γ : ℂ → Fin 5 → ℂ := fun u => sigVec u (nthRootFun 2 v₀ (f u))
        have hu0B : u₀ ∈ f ⁻¹' B := by simpa [f, ← huv₀] using hcB
        have hdγ : DifferentiableAt ℂ γ u₀ :=
          differentiableAt_pi.mpr fun r => by
            fin_cases r <;> simp only [γ, sigVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · fun_prop
            · fun_prop
            · fun_prop
            · fun_prop
            · exact (hdiff.differentiableAt (hB.mem_nhds hu0B)).comp u₀ (by fun_prop)
        have hc1 : ContinuousAt (fun u => omegaPair m ω false (γ u)) u₀ :=
          (omegaPair_holo m ω false hdγ (by
            filter_upwards [(hB.preimage (by fun_prop : Continuous f)).mem_nhds hu0B] with u hu
            exact ⟨isSigmaVec_sigVec (hpow (f u) hu).1, rfl⟩)).continuousAt
        have hc2 : ContinuousWithinAt (fun q : ℂ × ℂ => omegaPair m ω false (γ q.1)) K (u₀, v₀) :=
          (hc1.comp (f := Prod.fst) (x := (u₀, v₀)) continuous_fst.continuousAt).continuousWithinAt
        have hγ0' : Φ u₀ v₀ = omegaPair m ω false (γ u₀) := by
          have hfv : f u₀ = v₀ ^ 2 := huv₀.symm
          dsimp only [Φ, γ]; rw [hfv, huniq v₀ hcV (hfv ▸ hcB)]
        refine hc2.congr_of_eventuallyEq ?_ hγ0'
        have ho : (f ⁻¹' B) ×ˢ Vv ∈ nhds (u₀, v₀) :=
          ((hB.preimage (by fun_prop : Continuous f)).prod hVv).mem_nhds ⟨hu0B, hcV⟩
        filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with ⟨u, v⟩ ⟨huB, hvV⟩ ⟨_, _, huv⟩
        have hveq : nthRootFun 2 v₀ (f u) = v := by
          simpa [f, huv] using huniq v hvV (by simpa [f, ← huv] using huB)
        simp [Φ, γ, hveq]
      obtain ⟨MK, hMK⟩ := hKcomp.exists_bound_of_continuousOn hKcont
      let C_inf : ℝ := max (max M₁ M₂) (max MK 0 / 2) + 1
      refine ⟨C_inf, by positivity, fun sgn hsgn => ?_, fun u v hu2 huv => ?_⟩
      · rcases hsgn with rfl | rfl
        · exact ⟨δ₁, hδ₁, fun t w ht hw htw =>
            (hb₁ t w ht hw htw).trans (by
              have h1' := le_max_left M₁ M₂
              have h2' := le_max_left (max M₁ M₂) (max MK 0 / 2)
              dsimp only [C_inf]; linarith)⟩
        · exact ⟨δ₂, hδ₂, fun t w ht hw htw =>
            (hb₂ t w ht hw htw).trans (by
              have h1' := le_max_right M₁ M₂
              have h2' := le_max_left (max M₁ M₂) (max MK 0 / 2)
              dsimp only [C_inf]; linarith)⟩
      · by_cases huR : R₀ ≤ ‖u‖
        · exact (hlarge u v huR huv).trans
            (mul_le_mul_of_nonneg_right (by linarith [le_max_left (max M₁ M₂) (max MK 0 / 2)])
              (by linarith))
        · push Not at huR
          have h1 := hMK (u, v) ⟨hu2, huR.le, huv⟩
          calc ‖Φ u v‖ ≤ max MK 0 := h1.trans (le_max_left _ _)
            _ = (max MK 0 / 2) * 2 := by ring
            _ ≤ C_inf * ‖u‖ := mul_le_mul
                (by linarith [le_max_right (max M₁ M₂) (max MK 0 / 2)]) hu2
                (by norm_num) (by positivity)
    obtain ⟨C_inf, hC_pos, hinf_loc, hinf_lin⟩ := hinf_bdd
    -- Local differentiability of g_even(u) = (Φ(u,v) - Φ(u,-v))/(2v) and g_odd(u) = (Φ(u,v)+Φ(u,-v))/2
    have hsheet_holo : ∀ u₀ ∈ Fᶜ, ∀ v₀ : ℂ, v₀ ^ 2 = u₀ ^ 6 - 1 →
        ∃ (O : Set ℂ) (vf : ℂ → ℂ), IsOpen O ∧ u₀ ∈ O ∧ DifferentiableOn ℂ vf O ∧
          vf u₀ = v₀ ∧ (∀ u ∈ O, (vf u) ^ 2 = u ^ 6 - 1 ∧ vf u ≠ 0) ∧
          DifferentiableAt ℂ (fun u => Φ u (vf u)) u₀ := by
      intro u₀ hu₀ v₀ hv₀
      have hvne : v₀ ≠ 0 := fun h0 => hu₀ (by simpa [F, h0] using hv₀.symm)
      obtain ⟨B, _, hB, _, hcB, _, hdiff, hval, hpow, _, _⟩ :=
        nthRootFun_spec (n := 2) (by norm_num) hvne
      let f : ℂ → ℂ := fun u => u ^ 6 - 1
      let vf : ℂ → ℂ := fun u => nthRootFun 2 v₀ (f u)
      let O : Set ℂ := (f ⁻¹' B) ∩ Fᶜ
      have hO : IsOpen O := (hB.preimage (by fun_prop : Continuous f)).inter hF.isClosed.isOpen_compl
      have huO : u₀ ∈ O := ⟨by simpa [f, ← hv₀] using hcB, hu₀⟩
      have hdvf : DifferentiableOn ℂ vf O :=
        hdiff.comp (by fun_prop : DifferentiableOn ℂ f O) (fun _ h => h.1)
      have hdγ : DifferentiableAt ℂ (fun u => sigVec u (vf u)) u₀ :=
        differentiableAt_pi.mpr fun r => by
          fin_cases r <;> simp only [sigVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · fun_prop
          · fun_prop
          · fun_prop
          · fun_prop
          · exact hdvf.differentiableAt (hO.mem_nhds huO)
      refine ⟨O, vf, hO, huO, hdvf, by simpa [vf, f, ← hv₀] using hval,
        fun u hu => ⟨(hpow (f u) hu.1).1, fun h0 => hu.2 (by have hsq := (hpow (f u) hu.1).1; change (vf u) ^ 2 = u ^ 6 - 1 at hsq; rw [h0, zero_pow (by norm_num)] at hsq; exact hsq.symm)⟩,
        omegaPair_holo m ω false hdγ (by
          filter_upwards [hO.mem_nhds huO] with u hu
          exact ⟨isSigmaVec_sigVec (hpow (f u) hu.1).1, rfl⟩)⟩
    -- Local boundedness near any branch point w ∈ F (w^6 = 1)
    have hbranch_bdd : ∀ w ∈ F, ∃ M : ℝ,
        ∀ᶠ u in nhdsWithin w {w}ᶜ,
          ‖(Φ u (vBranch u) - Φ u (-vBranch u)) / (2 * vBranch u)‖ ≤ M ∧
          ‖(Φ u (vBranch u) + Φ u (-vBranch u)) / 2‖ ≤ M := by
      intro w (hw : w ^ 6 - 1 = 0)
      have hw6 : w ^ 6 = 1 := sub_eq_zero.mp hw
      have hwne : w ≠ 0 := fun h0 => by simp [h0] at hw6
      obtain ⟨B, Vu, hB, hVu, hcB, hcV, hdiff, hval, hpow, huniq, _⟩ :=
        nthRootFun_spec (n := 6) (by norm_num) hwne
      let f : ℂ → ℂ := fun v => v ^ 2 + 1
      let uf : ℂ → ℂ := fun v => nthRootFun 6 w (f v)
      let h : ℂ → ℂ := fun v => Φ (uf v) v
      have h0B : (0 : ℂ) ∈ f ⁻¹' B := by simpa [f, ← hw6] using hcB
      have hhd : DifferentiableAt ℂ h 0 := by
        have hduf : DifferentiableAt ℂ uf 0 :=
          (hdiff.differentiableAt (hB.mem_nhds (by simpa [f, ← hw6] using hcB))).comp 0 (by fun_prop)
        have hdγ : DifferentiableAt ℂ (fun v => sigVec (uf v) v) 0 :=
          differentiableAt_pi.mpr fun r => by
            fin_cases r <;> simp only [sigVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · exact hduf.pow 3
            · exact hduf.pow 2
            · exact hduf
            · exact differentiableAt_const 1
            · exact differentiableAt_id
        exact omegaPair_holo m ω false hdγ (by
          filter_upwards [(hB.preimage (by fun_prop : Continuous f)).mem_nhds h0B] with v hv
          refine ⟨isSigmaVec_sigVec ?_, rfl⟩
          rw [(hpow (f v) hv).1]; simp [f])
      -- Use dslope h 0 directly: (h v - h (-v)) / (2 * v) = (dslope h 0 v + dslope h 0 (-v)) / 2!
      have hdsl : ContinuousAt (dslope h 0) 0 := continuousAt_dslope_same.mpr hhd
      let M : ℝ := max (‖dslope h 0 0‖ + 1) (‖h 0‖ + 1)
      have hv_ev : ∀ᶠ v in nhds (0 : ℂ),
          v ∈ f ⁻¹' B ∧ ‖dslope h 0 v‖ ≤ M ∧ ‖h v‖ ≤ M := by
        have h1 : ∀ᶠ v in nhds (0 : ℂ), ‖dslope h 0 v‖ ≤ M := by
          filter_upwards [hdsl.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with v hv
          rw [dist_eq_norm] at hv
          have := norm_sub_norm_le (dslope h 0 v) (dslope h 0 0)
          linarith [le_max_left (‖dslope h 0 0‖ + 1) (‖h 0‖ + 1)]
        have h2 : ∀ᶠ v in nhds (0 : ℂ), ‖h v‖ ≤ M := by
          filter_upwards [hhd.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with v hv
          rw [dist_eq_norm] at hv
          have := norm_sub_norm_le (h v) (h 0)
          linarith [le_max_right (‖dslope h 0 0‖ + 1) (‖h 0‖ + 1)]
        exact Filter.inter_mem ((hB.preimage (by fun_prop : Continuous f)).mem_nhds h0B)
          (Filter.inter_mem h1 h2)
      obtain ⟨δ, hδ, hδspec⟩ := Metric.mem_nhds_iff.mp hv_ev
      have hvB_small : ∀ᶠ u in nhds w, ‖vBranch u‖ < δ := by
        have h1 : ContinuousAt (fun u : ℂ => u ^ 6 - 1) w := by fun_prop
        have hball : ∀ᶠ u in nhds w, ‖u ^ 6 - 1‖ < min (δ ^ 2) 1 := by
          have h0m : Metric.ball (0 : ℂ) (min (δ ^ 2) 1) ∈ nhds (w ^ 6 - 1) := by rw [show w ^ 6 - 1 = 0 from hw]; exact Metric.ball_mem_nhds 0 (lt_min (sq_pos_of_pos hδ) zero_lt_one)
          simpa using h1.eventually h0m
        filter_upwards [hball] with u hu
        have hsq : ‖vBranch u‖ ^ 2 < δ ^ 2 := by
          rw [← norm_pow, hvB_sq]; exact lt_of_lt_of_le hu (min_le_left _ _)
        nlinarith [norm_nonneg (vBranch u)]
      have hF_avoid : ∀ᶠ u in nhdsWithin w {w}ᶜ, u ∉ F := by
        have hcl : IsClosed (F \ {w}) := (hF.sdiff).isClosed
        exact mem_nhdsWithin.mpr ⟨(F \ {w})ᶜ, hcl.isOpen_compl, fun h => h.2 rfl, fun u ⟨hu1, hu2⟩ huF => hu1 ⟨huF, hu2⟩⟩
      refine ⟨M, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hvB_small, nhdsWithin_le_nhds (hVu.mem_nhds hcV),
        hF_avoid] with u hvs huV huF
      set v := vBranch u
      have hvne : v ≠ 0 := fun h0 => huF (by have hsq := hvB_sq u; change v ^ 2 = u ^ 6 - 1 at hsq; rw [h0, zero_pow (by norm_num)] at hsq; exact hsq.symm)
      have hvp := hδspec (show v ∈ Metric.ball 0 δ by simpa using hvs)
      have hvm := hδspec (show -v ∈ Metric.ball 0 δ by simpa using hvs)
      have hufv : uf v = u := by
        have hfv : f v = u ^ 6 := by simp [f, v, hvB_sq]
        simpa [uf, hfv] using huniq u huV (by simpa [hfv] using hvp.1)
      have hufm : uf (-v) = u := by simp [uf, f, ← hufv]
      have hhv : Φ u v = h v := by simp [h, hufv]
      have hhm : Φ u (-v) = h (-v) := by simp [h, hufm]
      rw [hhv, hhm]
      refine ⟨?_, ?_⟩
      · have heq : (h v - h (-v)) / (2 * v) = (dslope h 0 v + dslope h 0 (-v)) / 2 := by
          rw [dslope_of_ne h hvne, dslope_of_ne h (neg_ne_zero.mpr hvne),
            slope_def_field, slope_def_field, sub_zero, sub_zero]
          field_simp [hvne]; ring
        rw [heq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have := norm_add_le (dslope h 0 v) (dslope h 0 (-v))
        linarith [hvp.2.1, hvm.2.1]
      · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have := norm_add_le (h v) (h (-v))
        linarith [hvp.2.2, hvm.2.2]
    -- Part 1: g_even ≡ 0 (so Φ(u, -v) = Φ(u, v))
    let gEven : ℂ → ℂ := fun u => (Φ u (vBranch u) - Φ u (-vBranch u)) / (2 * vBranch u)
    have hdEven : DifferentiableOn ℂ gEven Fᶜ := by
      intro u₀ hu₀
      obtain ⟨O, vf, hO, huO, hdvf, _, hvf, hd1⟩ := hsheet_holo u₀ hu₀ (vBranch u₀) (hvB_sq u₀)
      -- Direct: define local function q(u) = (Φ(u, vf u) - Φ(u, -vf u)) / (2 * vf u)!
      have hd2' : DifferentiableAt ℂ (fun u => Φ u (-vf u)) u₀ :=
        omegaPair_holo m ω false
          (differentiableAt_pi.mpr fun r => by
            fin_cases r <;> simp only [sigVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · fun_prop
            · fun_prop
            · fun_prop
            · fun_prop
            · exact (hdvf.differentiableAt (hO.mem_nhds huO)).neg)
          (by filter_upwards [hO.mem_nhds huO] with u hu
              exact ⟨isSigmaVec_sigVec (by simpa using (hvf u hu).1), rfl⟩)
      have hdq : DifferentiableAt ℂ (fun u => (Φ u (vf u) - Φ u (-vf u)) / (2 * vf u)) u₀ :=
        (hd1.sub hd2').div ((hdvf.differentiableAt (hO.mem_nhds huO)).const_mul 2)
          (mul_ne_zero two_ne_zero (hvf u₀ huO).2)
      have heq : gEven =ᶠ[nhds u₀] fun u => (Φ u (vf u) - Φ u (-vf u)) / (2 * vf u) := by
        filter_upwards [hO.mem_nhds huO] with u hu
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hvB_sq u).trans (hvf u hu).1.symm) with h | h
        · simp [gEven, h]
        · simp only [gEven, h, neg_neg, mul_neg, div_neg]
          ring
      exact (heq.differentiableAt_iff.mpr hdq).differentiableWithinAt
    obtain ⟨GE, hGE, hGEeq⟩ := entire_of_diff_compl_finite hF hdEven
      (fun w hw => ⟨(hbranch_bdd w hw).choose, (hbranch_bdd w hw).choose_spec.mono fun _ h => h.1⟩)
    have hGE_zero : ∀ u : ℂ, GE u = 0 := by
      -- Bound globally and evaluate limit → 0 along n : ℕ
      obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
        hGE.continuous.continuousOn
      have hconst : ∀ u : ℂ, GE u = GE 0 := fun u =>
        hGE.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨max M₀ C_inf, Set.forall_mem_range.mpr fun z => by
          by_cases hz : ‖z‖ ≤ 2
          · exact (hM₀ z (by simpa using hz)).trans (le_max_left _ _)
          · have hz' : 2 < ‖z‖ := not_le.mp hz
            -- Repeat bound for 2 ≤ ‖z‖
            have huF : z ∈ Fᶜ := fun (h : z ^ 6 - 1 = 0) => by
              have h1 : ‖z‖ ^ 6 = 1 := by rw [← norm_pow, sub_eq_zero.mp h, norm_one]
              linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hz'.le 6]
            have hv_ge : ‖z‖ ≤ ‖vBranch z‖ := by
              have h2 : ‖z‖ ^ 6 - 1 ≤ ‖vBranch z‖ ^ 2 := by
                rw [← norm_pow (vBranch z) 2, hvB_sq]; have hns := norm_sub_norm_le (z ^ 6) (1 : ℂ); rw [norm_pow, norm_one] at hns; linarith
              have hu6 : ‖z‖ ^ 2 ≤ ‖z‖ ^ 6 - 1 := by
                have h4 : (4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
                have h16 : (16 : ℝ) ≤ ‖z‖ ^ 4 := by nlinarith
                nlinarith
              nlinarith [norm_nonneg (vBranch z), norm_nonneg z]
            rw [hGEeq z huF]; simp only [gEven, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
            have h1 := hinf_lin z (vBranch z) hz'.le (hvB_sq z)
            have h2 := hinf_lin z (-vBranch z) hz'.le (by simpa using hvB_sq z)
            have hsub := (norm_sub_le (Φ z (vBranch z)) (Φ z (-vBranch z))).trans (add_le_add h1 h2)
            refine le_trans ?_ (le_max_right M₀ C_inf)
            rw [div_le_iff₀ (by linarith)]; nlinarith⟩) u 0
      -- Show ‖GE 0‖ ≤ ε for every ε > 0 by picking real R ≥ max 2 (C_inf / ε)
      have h0 : ‖GE 0‖ = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
        rw [zero_add]
        let R : ℝ := max 2 (2 * Real.sqrt (C_inf / ε) + 2)
        have hR2 : 2 ≤ R := le_max_left _ _
        let z : ℂ := (R : ℂ)
        have hz : ‖z‖ = R := by simp [z, abs_of_pos (by linarith : 0 < R)]
        have hzF : z ∈ Fᶜ := fun (h : z ^ 6 - 1 = 0) => by
          have h1 : R ^ 6 = 1 := by rw [← hz, ← norm_pow, sub_eq_zero.mp h, norm_one]
          linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hR2 6]
        have hv_r3 : R ^ 2 * R / 2 ≤ ‖vBranch z‖ := by
          have h2 : R ^ 6 - 1 ≤ ‖vBranch z‖ ^ 2 := by
            rw [← norm_pow (vBranch z) 2, hvB_sq]; have hns := norm_sub_norm_le (z ^ 6) (1 : ℂ); rw [norm_pow, hz, norm_one] at hns; linarith
          have h6 : (R ^ 3 / 2) ^ 2 ≤ R ^ 6 - 1 := by
            have hR4 : (4 : ℝ) ≤ R ^ 2 := by nlinarith
            have : (8 : ℝ) ≤ R ^ 3 := by nlinarith
            nlinarith
          nlinarith [norm_nonneg (vBranch z)]
        rw [← hconst z, hGEeq z hzF]
        simp only [gEven, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h1 := hinf_lin z (vBranch z) (by linarith) (hvB_sq z)
        have h2 := hinf_lin z (-vBranch z) (by linarith) (by simpa using hvB_sq z)
        have hsub := (norm_sub_le (Φ z (vBranch z)) (Φ z (-vBranch z))).trans (add_le_add h1 h2)
        rw [hz] at hsub
        have hvpos : 0 < ‖vBranch z‖ := by nlinarith
        rw [div_le_iff₀ (by positivity)]

        -- Strengthen R: take C_inf / ε ≤ R^2 / 2!
        have hR2half : 2 * (C_inf / ε) ≤ R ^ 2 := by
          have hs : 2 * Real.sqrt (C_inf / ε) + 2 ≤ R := le_max_right _ _
          have hnn : 0 ≤ Real.sqrt (C_inf / ε) := Real.sqrt_nonneg _
          have hsq := Real.sq_sqrt (show 0 ≤ C_inf / ε by positivity)
          have hsq : (Real.sqrt (C_inf / ε)) ^ 2 = C_inf / ε := Real.sq_sqrt (by positivity)
          nlinarith
        have hC2 : 2 * C_inf ≤ ε * R ^ 2 := by
          have := (div_le_iff₀ hε).mp (show C_inf / ε ≤ R ^ 2 / 2 by linarith)
          linarith
        calc ‖Φ z (vBranch z) - Φ z (-vBranch z)‖ ≤ 2 * C_inf * R := by linarith
          _ ≤ ε * R ^ 2 * R := mul_le_mul_of_nonneg_right hC2 (by linarith)
          _ = ε * (2 * (R ^ 2 * R / 2)) := by ring
          _ ≤ ε * (2 * ‖vBranch z‖) := by nlinarith
      intro u; rw [hconst u]; exact norm_eq_zero.mp h0
    have hΦ_sym : ∀ u v : ℂ, v ^ 2 = u ^ 6 - 1 → Φ u (-v) = Φ u v := by
      intro u v huv
      by_cases hv : v = 0
      · simp [hv]
      · have huF : u ∈ Fᶜ := fun (h : u ^ 6 - 1 = 0) => hv (eq_zero_of_pow_eq_zero (n := 2) (by rw [huv, h]))
        have h0 : gEven u = 0 := by rw [← hGEeq u huF, hGE_zero]
        have hvne : 2 * vBranch u ≠ 0 := mul_ne_zero two_ne_zero (fun h => huF (by have hsq := hvB_sq u; rw [h, zero_pow (by norm_num)] at hsq; exact hsq.symm))
        have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hvne)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (huv.trans (hvB_sq u).symm) with rfl | rfl
        · exact heq.symm
        · simpa using heq
    -- Part 2: gOdd(u) = (Φ(u, v) + Φ(u, -v)) / 2 (= Φ(u, v)) is entire of linear growth → c₀ + c₁ u
    let gOdd : ℂ → ℂ := fun u => (Φ u (vBranch u) + Φ u (-vBranch u)) / 2
    have hdOdd : DifferentiableOn ℂ gOdd Fᶜ := by
      intro u₀ hu₀
      obtain ⟨O, vf, hO, huO, hdvf, _, hvf, hd1⟩ := hsheet_holo u₀ hu₀ (vBranch u₀) (hvB_sq u₀)
      have hd2 : DifferentiableAt ℂ (fun u => Φ u (-vf u)) u₀ :=
        omegaPair_holo m ω false
          (differentiableAt_pi.mpr fun r => by
            fin_cases r <;> simp only [sigVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · fun_prop
            · fun_prop
            · fun_prop
            · fun_prop
            · exact (hdvf.differentiableAt (hO.mem_nhds huO)).neg)
          (by filter_upwards [hO.mem_nhds huO] with u hu
              exact ⟨isSigmaVec_sigVec (by simpa using (hvf u hu).1), rfl⟩)
      have hdq : DifferentiableAt ℂ (fun u => (Φ u (vf u) + Φ u (-vf u)) / 2) u₀ :=
        (hd1.add hd2).div_const 2
      have heq : gOdd =ᶠ[nhds u₀] fun u => (Φ u (vf u) + Φ u (-vf u)) / 2 := by
        filter_upwards [hO.mem_nhds huO] with u hu
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hvB_sq u).trans (hvf u hu).1.symm) with h | h
        · simp [gOdd, h]
        · simp [gOdd, h, add_comm]
      exact (heq.differentiableAt_iff.mpr hdq).differentiableWithinAt
    obtain ⟨GO, hGO, hGOeq⟩ := entire_of_diff_compl_finite hF hdOdd
      (fun w hw => ⟨(hbranch_bdd w hw).choose, (hbranch_bdd w hw).choose_spec.mono fun _ h => h.2⟩)
    obtain ⟨c₀, c₁, hGO_aff⟩ := entire_affine_of_linear_growth hGO (R := 2) (C := C_inf)
      (by norm_num) hC_pos.le (fun u hu => by
        have huF : u ∈ Fᶜ := fun (h : u ^ 6 - 1 = 0) => by
          have h1 : ‖u‖ ^ 6 = 1 := by rw [← norm_pow, sub_eq_zero.mp h, norm_one]
          linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hu 6]
        rw [hGOeq u huF]
        have hg2 : gOdd u = Φ u (vBranch u) := by simp only [gOdd, hΦ_sym u (vBranch u) (hvB_sq u)]; ring
        rw [hg2]; exact hinf_lin u (vBranch u) hu (hvB_sq u))
    have hΦ_eq : ∀ u v : ℂ, v ^ 2 = u ^ 6 - 1 → Φ u v = c₀ + c₁ * u := by
      intro u v huv
      by_cases huF : u ∈ Fᶜ
      · have h1 : GO u = Φ u (vBranch u) := by rw [hGOeq u huF]; simp only [gOdd, hΦ_sym u (vBranch u) (hvB_sq u)]; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (huv.trans (hvB_sq u).symm) with rfl | rfl
        · rw [← h1, hGO_aff]
        · rw [hΦ_sym u (vBranch u) (hvB_sq u), ← h1, hGO_aff]
      · have hu6 : u ^ 6 = 1 := sub_eq_zero.mp (Set.notMem_compl_iff.mp huF)
        have hv0 : v = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [huv, hu6, sub_self])
        subst hv0
        have hune : u ≠ 0 := fun h0 => by simp [h0] at hu6
        obtain ⟨B, _, hB, _, hcB, _, hdiff, hval, hpow, _, _⟩ :=
          nthRootFun_spec (n := 6) (by norm_num) hune
        let uf : ℂ → ℂ := fun w => nthRootFun 6 u (w ^ 2 + 1)
        have hduf : DifferentiableAt ℂ uf 0 :=
          (hdiff.differentiableAt (hB.mem_nhds (by simpa [← hu6] using hcB))).comp 0 (by fun_prop)
        have huf0 : uf 0 = u := by simpa [uf, ← hu6] using hval
        have hcontL : ContinuousAt (fun w => Φ (uf w) w) 0 :=
          (omegaPair_holo m ω false
            (differentiableAt_pi.mpr fun r => by
              fin_cases r <;> simp only [sigVec
                ]
              · exact hduf.pow 3
              · exact hduf.pow 2
              · exact hduf
              · exact differentiableAt_const 1
              · exact differentiableAt_id)
            (by filter_upwards [(hB.preimage (by fun_prop : Continuous fun w : ℂ => w ^ 2 + 1)).mem_nhds
                  (show (0 : ℂ) ^ 2 + 1 ∈ B by simpa [hu6] using hcB)] with w hw
                exact ⟨isSigmaVec_sigVec (by rw [(hpow _ hw).1]; ring), rfl⟩)).continuousAt
        have hcontR : ContinuousAt (fun w => c₀ + c₁ * uf w) 0 :=
          continuousAt_const.add (continuousAt_const.mul hduf.continuousAt)
        have hev : (fun w => Φ (uf w) w) =ᶠ[nhdsWithin 0 {0}ᶜ] fun w => c₀ + c₁ * uf w := by
          have ho := (hB.preimage (by fun_prop : Continuous fun w : ℂ => w ^ 2 + 1)).mem_nhds
            (show (0 : ℂ) ^ 2 + 1 ∈ B by simpa [hu6] using hcB)
          filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with w hw hwne
          have hsq : w ^ 2 = (uf w) ^ 6 - 1 := by rw [(hpow _ hw).1]; ring
          have hufF : uf w ∈ Fᶜ := fun (h : (uf w) ^ 6 - 1 = 0) => hwne (eq_zero_of_pow_eq_zero (n := 2) (by rw [hsq, h]))
          have h1 : GO (uf w) = Φ (uf w) (vBranch (uf w)) := by
            rw [hGOeq (uf w) hufF]; simp only [gOdd, hΦ_sym _ _ (hvB_sq _)]; ring
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (hvB_sq (uf w)).symm) with he | he
          · exact (congr_arg (Φ (uf w)) he).trans (h1.symm.trans (hGO_aff (uf w)))
          · exact (congr_arg (Φ (uf w)) he).trans ((hΦ_sym _ _ (hvB_sq _)).trans (h1.symm.trans (hGO_aff (uf w))))
        have htL : Filter.Tendsto (fun w => Φ (uf w) w) (nhdsWithin 0 {0}ᶜ) (nhds (Φ u 0)) := by
          simpa [huf0] using hcontL.continuousWithinAt.tendsto
        have htR : Filter.Tendsto (fun w => c₀ + c₁ * uf w) (nhdsWithin 0 {0}ᶜ) (nhds (c₀ + c₁ * u)) := by
          simpa [huf0] using hcontR.continuousWithinAt.tendsto
        exact tendsto_nhds_unique htL (htR.congr' hev.symm)
    -- Also at infinity ∞_± = sigInfVec 0 (±1): omegaPair true (sigInfVec 0 sgn) = c₁
    have hΦ_inf : ∀ sgn : ℂ, sgn = 1 ∨ sgn = -1 →
        omegaPair m ω true (sigInfVec 0 sgn) = c₁ := by
      intro sgn hsgn
      have hsne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      obtain ⟨B, _, hB, _, hcB, _, hdiff, hval, hpow, _, _⟩ :=
        nthRootFun_spec (n := 2) (by norm_num) hsne
      let wf : ℂ → ℂ := fun t => nthRootFun 2 sgn (1 - t ^ 6)
      have h0B : (0 : ℂ) ∈ (fun t : ℂ => 1 - t ^ 6) ⁻¹' B := by simpa [hs2] using hcB
      have hdwf : DifferentiableAt ℂ wf 0 :=
        (hdiff.differentiableAt (hB.mem_nhds (by simpa [hs2] using hcB))).comp 0 (by fun_prop)
      have hwf0 : wf 0 = sgn := by simpa [wf, hs2] using hval
      have hcontL : ContinuousAt (fun t => omegaPair m ω true (sigInfVec t (wf t))) 0 :=
        (omegaPair_holo m ω true
          (differentiableAt_pi.mpr fun r => by
            fin_cases r <;> simp only [sigInfVec
              ]
            · exact differentiableAt_const 1
            · exact differentiableAt_id
            · exact differentiableAt_id.pow 2
            · exact differentiableAt_id.pow 3
            · exact hdwf)
          (by filter_upwards [(hB.preimage (by fun_prop : Continuous fun t : ℂ => 1 - t ^ 6)).mem_nhds h0B]
                with t ht
              exact ⟨isSigmaVec_sigInfVec (hpow _ ht).1, rfl⟩)).continuousAt
      have hev : (fun t => omegaPair m ω true (sigInfVec t (wf t)))
          =ᶠ[nhdsWithin 0 {0}ᶜ] fun t => c₀ * t + c₁ := by
        filter_upwards [nhdsWithin_le_nhds
          ((hB.preimage (by fun_prop : Continuous fun t : ℂ => 1 - t ^ 6)).mem_nhds h0B),
          self_mem_nhdsWithin] with t ht htne
        have hws : (wf t) ^ 2 = 1 - t ^ 6 := (hpow _ ht).1
        have huv : (wf t / t ^ 3) ^ 2 = (t⁻¹) ^ 6 - 1 := by rw [div_pow, hws, sub_div, ← pow_mul, div_self (pow_ne_zero 6 htne), inv_pow, one_div]
        have htr := omegaPair_trans m ω huv (inv_ne_zero htne)
        have harg : (t⁻¹)⁻¹ = t ∧ (wf t / t ^ 3) / (t⁻¹) ^ 3 = wf t := ⟨inv_inv t, by rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero 3 htne)]⟩
        rw [harg.1, harg.2] at htr
        have hfeq := hΦ_eq t⁻¹ (wf t / t ^ 3) huv
        change Φ t⁻¹ (wf t / t ^ 3) = _ at htr
        rw [hfeq] at htr
        apply mul_left_cancel₀ (inv_ne_zero htne)
        rw [← htr]; rw [show t⁻¹ * (c₀ * t + c₁) = c₀ * (t * t⁻¹) + c₁ * t⁻¹ by ring, mul_inv_cancel₀ htne, mul_one]
      have htL : Filter.Tendsto (fun t => omegaPair m ω true (sigInfVec t (wf t)))
          (nhdsWithin 0 {0}ᶜ) (nhds (omegaPair m ω true (sigInfVec 0 sgn))) := by
        simpa [hwf0] using hcontL.continuousWithinAt.tendsto
      have htR : Filter.Tendsto (fun t : ℂ => c₀ * t + c₁) (nhdsWithin 0 {0}ᶜ) (nhds c₁) := by
        have hc : ContinuousAt (fun t : ℂ => c₀ * t + c₁) 0 := by fun_prop
        simpa using hc.continuousWithinAt.tendsto
      exact tendsto_nhds_unique htL (htR.congr' hev.symm)
    -- Conclude ω = c₀ • bForm m 0 + c₁ • bForm m 1 everywhere on CSet m!
    refine ⟨![c₀, c₁], fun p hp i hi v hv => ?_⟩
    obtain ⟨x, hs, hne, hpeq⟩ := (mem_CSet_iff m p).mp hp
    have hon_std : ∀ (a b : Bool) (h1 : x (sigChart a) = 1) (hb : emVec m x (ellChart b) ≠ 0)
        (hpi₀ : p.rep (folChart (a, b, false)) ≠ 0),
        ω.toFun p (folChart (a, b, false))
          (folVec (a, b, false) (affineCoords (folChart (a, b, false)) p)) =
          c₀ * (bForm m 0).toFun p (folChart (a, b, false))
            (folVec (a, b, false) (affineCoords (folChart (a, b, false)) p)) +
          c₁ * (bForm m 1).toFun p (folChart (a, b, false))
            (folVec (a, b, false) (affineCoords (folChart (a, b, false)) p)) := by
      intro a b h1 hb hpi₀
      rw [bForm_on_folVec m 0 a b hp hpi₀, bForm_on_folVec m 1 a b hp hpi₀]
      have hpair := omegaPair_chart m ω a b hs h1 hb
      rw [← hpeq] at hpair
      have hω : ω.toFun p (folChart (a, b, false))
          (folVec (a, b, false) (affineCoords (folChart (a, b, false)) p)) =
          omegaPair m ω a x / 2 := by linear_combination -hpair / 2
      rw [hω]
      have hf10 : (1 : Fin 2) ≠ 0 := fun h => zero_ne_one (congr_arg Fin.val h).symm
      cases a
      · have hx3' : x 3 = 1 := h1
        obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 hx3').mp hs
        have hxeq : x = sigVec (x 2) (x 4) := by ext r; fin_cases r <;> simp [sigVec, g0, g1, hx3']
        have hu_eq : affineLift (folChart (false, b, false))
            (affineCoords (folChart (false, b, false)) p) (sIdx 2 (ellChart b) 0) = x 2 := by
          have hj : sIdx 2 (ellChart b) 0 ≠ folChart (false, b, false) := fun h => by
            have := (sIdx_inj h).1; simp [sigChart] at this
          rw [← succAbove_predIdx _ _ hj, affineLift_succAbove, hpeq,
            affineCoords_mk _ _ (by simp [folChart, sigChart, p1Chart, cVec, hx3', hb])]; dsimp only; rw [succAbove_predIdx]
          simp [folChart, sigChart, p1Chart, cVec, hx3', mul_div_cancel_right₀ _ hb]
        rw [hxeq, show omegaPair m ω false (sigVec (x 2) (x 4)) = c₀ + c₁ * x 2 from hΦ_eq _ _ g4]
        simp only [bScalar, ↓reduceIte, hf10, hu_eq]; ring
      · have hx0' : x 0 = 1 := h1
        obtain ⟨g2, g3, g4⟩ := (isSigmaVec_chart0 hx0').mp hs
        have hxeq : x = sigInfVec (x 1) (x 4) := by ext r; fin_cases r <;> simp [sigInfVec, hx0', g2, g3]
        have ht_eq : affineLift (folChart (true, b, false))
            (affineCoords (folChart (true, b, false)) p) (sIdx 1 (ellChart b) 0) = x 1 := by
          have hj : sIdx 1 (ellChart b) 0 ≠ folChart (true, b, false) := fun h => by
            have := (sIdx_inj h).1; simp [sigChart] at this
          rw [← succAbove_predIdx _ _ hj, affineLift_succAbove, hpeq,
            affineCoords_mk _ _ (by simp [folChart, sigChart, p1Chart, cVec, hx0', hb])]; dsimp only; rw [succAbove_predIdx]
          simp [folChart, sigChart, p1Chart, cVec, hx0', mul_div_cancel_right₀ _ hb]
        have hval : omegaPair m ω true x = c₀ * x 1 + c₁ := by
          by_cases htne : x 1 = 0
          · have hsgn : x 4 = 1 ∨ x 4 = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [htne] using g4)
            rw [hxeq, htne, hΦ_inf (x 4) hsgn]; simp only [sigInfVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
          · have huv : (x 4 / x 1 ^ 3) ^ 2 = ((x 1)⁻¹) ^ 6 - 1 := by rw [div_pow, g4]; field_simp [htne]
            have htr := omegaPair_trans m ω huv (inv_ne_zero htne)
            rw [inv_inv, show (x 4 / x 1 ^ 3) / (x 1)⁻¹ ^ 3 = x 4 by field_simp [htne]] at htr
            have hfeq : omegaPair m ω false (sigVec (x 1)⁻¹ (x 4 / x 1 ^ 3)) = c₀ + c₁ * (x 1)⁻¹ := hΦ_eq _ _ huv
            rw [hxeq]; apply mul_left_cancel₀ (inv_ne_zero htne)
            rw [← htr, hfeq]; simp only [sigInfVec, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [htne]
        rw [hval]; simp only [bScalar, Bool.true_eq_false, ↓reduceIte, hf10, ht_eq]; ring
    obtain ⟨a, ha⟩ : ∃ a : Bool, x (sigChart a) ≠ 0 :=
      (isSigmaVec_cover hs hne).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    let xn := projNorm (sigChart a) x
    have hxn : IsSigmaVec xn := isSigmaVec_projNorm _ hs
    have hxn1 : xn (sigChart a) = 1 := div_self ha
    have hxnne : xn ≠ 0 := fun h0 => by simp [h0] at hxn1
    obtain ⟨b, hb⟩ : ∃ b : Bool, emVec m xn (ellChart b) ≠ 0 :=
      (isEllVec_cover (emVec_ell m hxn) (emVec_ne_zero m hxn hxnne)).elim
        (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    have hpeqn : p = Projectivization.mk ℂ (cVec m xn) (cVec_ne_zero m hxn hxnne) := by
      rw [hpeq]
      have hsm : x = x (sigChart a) • xn := by ext r; simp [xn, projNorm, mul_div_cancel₀ _ ha]
      exact projMk_eq_of_smul _ _ (pow_ne_zero (4 ^ m + 1) ha) (by conv_lhs => rw [hsm]; rw [cVec_smul])
    let i₀ := folChart (a, b, false)
    have hpi₀ : p.rep i₀ ≠ 0 := by
      rw [hpeqn, mk_rep_ne_zero_iff]; simp [i₀, folChart, p1Chart, cVec, hxn1, hb]
    -- Re-run hon_std on xn
    have hbase : ω.toFun p i₀ (folVec (a, b, false) (affineCoords i₀ p)) =
        c₀ * (bForm m 0).toFun p i₀ (folVec (a, b, false) (affineCoords i₀ p)) +
        c₁ * (bForm m 1).toFun p i₀ (folVec (a, b, false) (affineCoords i₀ p)) := by
      clear hon_std hpeq
      rw [bForm_on_folVec m 0 a b hp hpi₀, bForm_on_folVec m 1 a b hp hpi₀]
      have hpair := omegaPair_chart m ω a b hxn hxn1 hb
      rw [← hpeqn] at hpair
      have hω : ω.toFun p i₀ (folVec (a, b, false) (affineCoords i₀ p)) =
          omegaPair m ω a xn / 2 := by linear_combination -hpair / 2
      rw [hω]
      have hf10 : (1 : Fin 2) ≠ 0 := fun h => zero_ne_one (congr_arg Fin.val h).symm
      cases a
      · have hx3' : xn 3 = 1 := hxn1
        obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 hx3').mp hxn
        have hxeq : xn = sigVec (xn 2) (xn 4) := by ext r; fin_cases r <;> simp [sigVec, g0, g1, hx3']
        have hu_eq : affineLift i₀ (affineCoords i₀ p) (sIdx 2 (ellChart b) 0) = xn 2 := by
          have hj : sIdx 2 (ellChart b) 0 ≠ i₀ := fun h => by
            have := (sIdx_inj h).1; simp [sigChart] at this
          rw [← succAbove_predIdx _ _ hj, affineLift_succAbove, hpeqn,
            affineCoords_mk _ _ (by simp [i₀, folChart, sigChart, p1Chart, cVec, hx3', hb])]; dsimp only; rw [succAbove_predIdx]
          simp [i₀, folChart, sigChart, p1Chart, cVec, hx3', mul_div_cancel_right₀ _ hb]
        rw [hxeq, show omegaPair m ω false (sigVec (xn 2) (xn 4)) = c₀ + c₁ * xn 2 from hΦ_eq _ _ g4]
        simp only [bScalar, ↓reduceIte, hf10, show folChart (false, b, false) = i₀ from rfl, hu_eq]; ring
      · have hx0' : xn 0 = 1 := hxn1
        obtain ⟨g2, g3, g4⟩ := (isSigmaVec_chart0 hx0').mp hxn
        have hxeq : xn = sigInfVec (xn 1) (xn 4) := by ext r; fin_cases r <;> simp [sigInfVec, hx0', g2, g3]
        have ht_eq : affineLift i₀ (affineCoords i₀ p) (sIdx 1 (ellChart b) 0) = xn 1 := by
          have hj : sIdx 1 (ellChart b) 0 ≠ i₀ := fun h => by
            have := (sIdx_inj h).1; simp [sigChart] at this
          rw [← succAbove_predIdx _ _ hj, affineLift_succAbove, hpeqn,
            affineCoords_mk _ _ (by simp [i₀, folChart, sigChart, p1Chart, cVec, hx0', hb])]; dsimp only; rw [succAbove_predIdx]
          simp [i₀, folChart, sigChart, p1Chart, cVec, hx0', mul_div_cancel_right₀ _ hb]
        have hval : omegaPair m ω true xn = c₀ * xn 1 + c₁ := by
          by_cases htne : xn 1 = 0
          · have hsgn : xn 4 = 1 ∨ xn 4 = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [htne] using g4)
            rw [hxeq, htne, hΦ_inf (xn 4) hsgn]; simp only [sigInfVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
          · have huv : (xn 4 / xn 1 ^ 3) ^ 2 = ((xn 1)⁻¹) ^ 6 - 1 := by rw [div_pow, g4]; field_simp [htne]
            have htr := omegaPair_trans m ω huv (inv_ne_zero htne)
            rw [inv_inv, show (xn 4 / xn 1 ^ 3) / (xn 1)⁻¹ ^ 3 = xn 4 by field_simp [htne]] at htr
            have hfeq : omegaPair m ω false (sigVec (xn 1)⁻¹ (xn 4 / xn 1 ^ 3)) = c₀ + c₁ * (xn 1)⁻¹ := hΦ_eq _ _ huv
            rw [hxeq]; apply mul_left_cancel₀ (inv_ne_zero htne)
            rw [← htr, hfeq]; simp only [sigInfVec, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [htne]
        rw [hval]; simp only [bScalar, Bool.true_eq_false, ↓reduceIte, hf10, show folChart (true, b, false) = i₀ from rfl, ht_eq]; ring
    obtain ⟨lam, hlam⟩ := ((isSmoothLeaf_CSet m).2.2 (a, b, false) p hp hpi₀ trivial _).mp
      (isTangentVec_chartTransition hi hpi₀ hv)
    change fderiv ℂ (chartTransition i i₀) (affineCoords i p) v = lam • folVec (a, b, false) (affineCoords i₀ p) at hlam
    have htan₀ : IsTangentVec (CSet m) i₀ p (folVec (a, b, false) (affineCoords i₀ p)) :=
      ((isSmoothLeaf_CSet m).2.2 (a, b, false) p hp hpi₀ trivial _).mpr ⟨1, (one_smul ℂ _).symm⟩
    rw [Fin.sum_univ_two, ← ω.compat p hp i i₀ hi hpi₀ v hv,
      ← (bForm m 0).compat p hp i i₀ hi hpi₀ v hv,
      ← (bForm m 1).compat p hp i i₀ hi hpi₀ v hv,
      hlam, ω.smul_tangent p hp i₀ hpi₀ lam _ htan₀,
      (bForm m 0).smul_tangent p hp i₀ hpi₀ lam _ htan₀,
      (bForm m 1).smul_tangent p hp i₀ hpi₀ lam _ htan₀, hbase]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-! ### Section 7. Exact hyperplane degree `HasProjectiveDegree 29 (C_m) (6 + 6 * 4^m)` -/

section Degree

open Polynomial

noncomputable def revPoly (D : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (D + 1), C (P.coeff k) * X ^ (D - k)

lemma revPoly_eval {D : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ D) {t : ℂ} (ht : t ≠ 0) :
    (revPoly D P).eval t = t ^ D * P.eval t⁻¹ := by
  rw [revPoly, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, inv_pow]
  have : t ^ D = t ^ (D - k) * t ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [this]; field_simp [pow_ne_zero k ht]

lemma revPoly_rootMult_zero {D : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ D) :
    (revPoly D P).rootMultiplicity 0 = D - P.natDegree := by
  set d := P.natDegree
  let Q : ℂ[X] := ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ (d - k)
  have heq : revPoly D P = (X - C 0) ^ (D - d) * Q := by
    simp only [C_0, sub_zero, revPoly, Q, Finset.mul_sum]
    have hsplit : ∑ k ∈ Finset.range (D + 1), C (P.coeff k) * X ^ (D - k) =
        ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ (D - k) := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1)) ?_).symm
      intro k _ hk
      have hgt : d < k := by simp only [Finset.mem_range] at hk; omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : D - k = (D - d) + (d - k) := by omega
    rw [this, pow_add]; ring
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [eval_finsetSum, Finset.sum_eq_single d]
    · simp [d, Polynomial.coeff_natDegree, leadingCoeff_ne_zero.mpr hP]
    · intro k hk hne
      have hlt : k < d := by simp only [Finset.mem_range] at hk; omega
      simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  have hrev_ne : revPoly D P ≠ 0 := by
    rw [heq]; simp only [C_0, sub_zero]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => hQ0 (by simp [h]))
  refine le_antisymm ?_ ((le_rootMultiplicity_iff hrev_ne).mpr ⟨Q, heq⟩)
  by_contra hlt; push Not at hlt
  obtain ⟨R, hR⟩ := (le_rootMultiplicity_iff hrev_ne).mp (Nat.succ_le_of_lt hlt)
  rw [heq, pow_succ] at hR
  have hX0 : (X - C (0 : ℂ) : ℂ[X]) ≠ 0 := by simp [X_ne_zero]
  have hQR : Q = (X - C 0) * R :=
    mul_left_cancel₀ (pow_ne_zero (D - d) hX0) (by linear_combination hR)
  apply hQ0; rw [hQR]; simp

/-- Weighted coordinate ring `ℂ[u] ⊕ ℂ[u]·v` (`v² = u⁶ - 1`) of `Σ₂`. -/
abbrev HRing : Type := ℂ[X] × ℂ[X]

def hEval (r : HRing) (u v : ℂ) : ℂ := r.1.eval u + v * r.2.eval u

def degLE (D : ℕ) (P : ℂ[X]) : Prop := P = 0 ∨ P.natDegree ≤ D

lemma degLE_natDegree {D : ℕ} {P : ℂ[X]} (h : degLE D P) : P.natDegree ≤ D := by
  rcases h with rfl | h; exacts [by simp, h]

lemma degLE_zero (D : ℕ) : degLE D 0 := Or.inl rfl

lemma degLE_add {D : ℕ} {P Q : ℂ[X]} (hP : degLE D P) (hQ : degLE D Q) : degLE D (P + Q) :=
  Or.inr ((natDegree_add_le P Q).trans (max_le (degLE_natDegree hP) (degLE_natDegree hQ)))

lemma degLE_sub {D : ℕ} {P Q : ℂ[X]} (hP : degLE D P) (hQ : degLE D Q) : degLE D (P - Q) :=
  Or.inr ((natDegree_sub_le P Q).trans (max_le (degLE_natDegree hP) (degLE_natDegree hQ)))

lemma degLE_smul {D : ℕ} (c : ℂ) {P : ℂ[X]} (hP : degLE D P) : degLE D (C c * P) :=
  Or.inr (natDegree_C_mul_le c P |>.trans (degLE_natDegree hP))

lemma degLE_mul {D₁ D₂ : ℕ} {P Q : ℂ[X]} (hP : degLE D₁ P) (hQ : degLE D₂ Q) :
    degLE (D₁ + D₂) (P * Q) := by
  rcases hP with rfl | hP; · exact Or.inl (by simp)
  rcases hQ with rfl | hQ; · exact Or.inl (by simp)
  exact Or.inr (natDegree_mul_le.trans (Nat.add_le_add hP hQ))

lemma degLE_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) {P : ℂ[X]} (hP : degLE D₁ P) : degLE D₂ P :=
  hP.imp id fun h' => h'.trans h

lemma degLE_X6m1 : degLE 6 (X ^ 6 - 1 : ℂ[X]) :=
  Or.inr ((natDegree_sub_le _ _).trans (by simp))

def WtLE (D : ℕ) (r : HRing) : Prop := degLE D r.1 ∧ (r.2 = 0 ∨ r.2.natDegree + 3 ≤ D)

lemma wtLE_zero (D : ℕ) : WtLE D (0, 0) := ⟨Or.inl rfl, Or.inl rfl⟩

lemma wtLE_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) {r : HRing} (hr : WtLE D₁ r) : WtLE D₂ r :=
  ⟨degLE_mono h hr.1, hr.2.imp id fun h' => h'.trans h⟩

noncomputable def hAdd (r s : HRing) : HRing := (r.1 + s.1, r.2 + s.2)
noncomputable def hSub (r s : HRing) : HRing := (r.1 - s.1, r.2 - s.2)
noncomputable def hSmul (c : ℂ) (r : HRing) : HRing := (C c * r.1, C c * r.2)
noncomputable def hMul (r s : HRing) : HRing :=
  (r.1 * s.1 + (X ^ 6 - 1) * (r.2 * s.2), r.1 * s.2 + r.2 * s.1)

lemma wtLE_add {D : ℕ} {r s : HRing} (hr : WtLE D r) (hs : WtLE D s) : WtLE D (hAdd r s) := by
  refine ⟨degLE_add hr.1 hs.1, ?_⟩
  rcases hr.2 with h1 | h1; · simpa [hAdd, h1] using hs.2
  rcases hs.2 with h2 | h2; · simpa [hAdd, h2] using Or.inr h1
  exact Or.inr (Nat.add_le_add_right (natDegree_add_le r.2 s.2) 3 |>.trans (by omega))

lemma wtLE_sub {D : ℕ} {r s : HRing} (hr : WtLE D r) (hs : WtLE D s) : WtLE D (hSub r s) := by
  refine ⟨degLE_sub hr.1 hs.1, ?_⟩
  rcases hr.2 with h1 | h1
  · rcases hs.2 with h2 | h2
    · exact Or.inl (by simp [hSub, h1, h2])
    · exact Or.inr (by simpa [hSub, h1] using h2)
  · rcases hs.2 with h2 | h2
    · exact Or.inr (by simpa [hSub, h2] using h1)
    · exact Or.inr (Nat.add_le_add_right (natDegree_sub_le r.2 s.2) 3 |>.trans (by omega))

lemma wtLE_smul {D : ℕ} (c : ℂ) {r : HRing} (hr : WtLE D r) : WtLE D (hSmul c r) := by
  refine ⟨degLE_smul c hr.1, ?_⟩
  rcases hr.2 with h1 | h1
  · exact Or.inl (by simp [hSmul, h1])
  · exact Or.inr ((Nat.add_le_add_right (natDegree_C_mul_le c r.2) 3).trans h1)

lemma wtLE_mul {D₁ D₂ : ℕ} {r s : HRing} (hr : WtLE D₁ r) (hs : WtLE D₂ s) :
    WtLE (D₁ + D₂) (hMul r s) := by
  refine ⟨degLE_add (degLE_mul hr.1 hs.1) ?_, ?_⟩
  · rcases hr.2 with h1 | h1; · exact Or.inl (by simp [h1])
    rcases hs.2 with h2 | h2; · exact Or.inl (by simp [h2])
    refine degLE_mono (by omega : 6 + (r.2.natDegree + s.2.natDegree) ≤ D₁ + D₂)
      (degLE_mul degLE_X6m1 (degLE_mul (Or.inr le_rfl) (Or.inr le_rfl)))
  · have h12 : r.1 * s.2 = 0 ∨ (r.1 * s.2).natDegree + 3 ≤ D₁ + D₂ := by
      rcases hr.1 with h1 | h1; · exact Or.inl (by simp [h1])
      rcases hs.2 with h2 | h2; · exact Or.inl (by simp [h2])
      exact Or.inr (by have := natDegree_mul_le (p := r.1) (q := s.2); omega)
    have h21 : r.2 * s.1 = 0 ∨ (r.2 * s.1).natDegree + 3 ≤ D₁ + D₂ := by
      rcases hr.2 with h1 | h1; · exact Or.inl (by simp [h1])
      rcases hs.1 with h2 | h2; · exact Or.inl (by simp [h2])
      exact Or.inr (by have := natDegree_mul_le (p := r.2) (q := s.1); omega)
    rcases h12 with h1 | h1; · simpa [hMul, h1] using h21
    rcases h21 with h2 | h2; · simpa [hMul, h2] using Or.inr h1
    exact Or.inr ((Nat.add_le_add_right (natDegree_add_le _ _) 3).trans (by omega))

lemma hEval_add (r s : HRing) (u v : ℂ) : hEval (hAdd r s) u v = hEval r u v + hEval s u v := by
  simp [hEval, hAdd]; ring
lemma hEval_sub (r s : HRing) (u v : ℂ) : hEval (hSub r s) u v = hEval r u v - hEval s u v := by
  simp [hEval, hSub]; ring
lemma hEval_smul (c : ℂ) (r : HRing) (u v : ℂ) : hEval (hSmul c r) u v = c * hEval r u v := by
  simp [hEval, hSmul]; ring
lemma hEval_mul (r s : HRing) {u v : ℂ} (huv : v ^ 2 = u ^ 6 - 1) :
    hEval (hMul r s) u v = hEval r u v * hEval s u v := by
  simp only [hEval, hMul, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ← huv]; ring

noncomputable def hRev (D : ℕ) (r : HRing) : HRing :=
  (revPoly D r.1, revPoly (D - 3) r.2)

lemma hRev_eval {D : ℕ} (hD : 3 ≤ D) {r : HRing} (hr : WtLE D r) {t w : ℂ} (ht : t ≠ 0) :
    (hRev D r).1.eval t + w * (hRev D r).2.eval t =
      t ^ D * hEval r t⁻¹ (w / t ^ 3) := by
  have h1 : r.1.natDegree ≤ D := degLE_natDegree hr.1
  have h2 : r.2.natDegree ≤ D - 3 := by
    rcases hr.2 with h | h; · simp [h]
    · omega
  simp only [hRev, hEval, revPoly_eval h1 ht, revPoly_eval h2 ht]
  have hpow : t ^ D = t ^ 3 * t ^ (D - 3) := by rw [← pow_add]; congr 1; omega
  conv_rhs => rw [mul_add]; congr; rfl; rw [hpow]
  field_simp [pow_ne_zero 3 ht]

noncomputable def hNorm (r : HRing) : ℂ[X] := r.1 ^ 2 - (X ^ 6 - 1) * r.2 ^ 2

lemma hNorm_degLE {D : ℕ} {r : HRing} (hr : WtLE D r) : degLE (2 * D) (hNorm r) := by
  refine degLE_sub ?_ ?_
  · rw [sq, show 2 * D = D + D by ring]; exact degLE_mul hr.1 hr.1
  · rcases hr.2 with h2 | h2
    · exact Or.inl (by simp [h2])
    · have hg2 : degLE (r.2.natDegree + r.2.natDegree) (r.2 ^ 2) := by
        rw [sq]; exact degLE_mul (Or.inr le_rfl) (Or.inr le_rfl)
      exact degLE_mono (by omega) (degLE_mul degLE_X6m1 hg2)

lemma hNorm_rev {D : ℕ} (hD : 3 ≤ D) {r : HRing} (hr : WtLE D r) :
    (hRev D r).1 ^ 2 - (1 - X ^ 6) * (hRev D r).2 ^ 2 = revPoly (2 * D) (hNorm r) := by
  set P := (hRev D r).1 ^ 2 - (1 - X ^ 6) * (hRev D r).2 ^ 2
  set Q := revPoly (2 * D) (hNorm r)
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hev : ∀ n : ℕ, (P - Q).eval ((n : ℂ) + 1) = 0 := by
    intro n
    have ht : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = 1 - ((n : ℂ) + 1) ^ 6 :=
      ⟨(1 - ((n : ℂ) + 1) ^ 6) ^ (1 / 2 : ℂ), by rw [← Complex.cpow_nat_mul]; norm_num⟩
    have h1 := hRev_eval hD hr (w := w) ht
    have h2 := hRev_eval hD hr (w := -w) ht
    have hprod : P.eval ((n : ℂ) + 1) =
        ((hRev D r).1.eval ((n : ℂ) + 1) + w * (hRev D r).2.eval ((n : ℂ) + 1)) *
        ((hRev D r).1.eval ((n : ℂ) + 1) + (-w) * (hRev D r).2.eval ((n : ℂ) + 1)) := by
      simp only [P, eval_sub, eval_pow, eval_mul, eval_one, eval_X, ← hw]; ring
    rw [eval_sub, hprod, h1, h2, revPoly_eval (degLE_natDegree (hNorm_degLE hr)) ht]
    have hvsq : (w / ((n : ℂ) + 1) ^ 3) ^ 2 = (((n : ℂ) + 1)⁻¹) ^ 6 - 1 := by
      rw [div_pow, hw]; field_simp [ht]
    simp only [hNorm, hEval, eval_sub, eval_pow, eval_mul, eval_X, eval_one, ← hvsq,
      neg_div, pow_mul']
    ring
  have hinf : Set.Infinite {z : ℂ | (P - Q).eval z = 0} :=
    Set.infinite_range_of_injective (f := fun n : ℕ => (n : ℂ) + 1)
      (fun a b h => Nat.cast_injective (add_right_cancel h)) |>.mono
      (by rintro _ ⟨n, rfl⟩; exact hev n)
  exact hinf (((P - Q).roots.toFinset : Set ℂ).toFinite.subset
    fun z hz => by simpa [mem_roots hsub, IsRoot] using hz)

noncomputable def emHRing : ℕ → Fin 3 → HRing
  | 0 => ![(X ^ 2, 0), (0, 1), (1, 0)]
  | m + 1 =>
    let q := emHRing m
    let q1_2 := hMul (q 1) (q 1)
    let q2_2 := hMul (q 2) (q 2)
    ![hMul (hMul (hSmul 2 (q 0)) (q 1)) (hAdd q1_2 (hSmul 9 q2_2)),
      hSub (hSub (hMul q1_2 q1_2) (hSmul 18 (hMul q1_2 q2_2))) (hSmul 27 (hMul q2_2 q2_2)),
      hMul (hSmul 8 (hMul q1_2 (q 1))) (q 2)]

lemma emHRing_spec (m : ℕ) :
    (∀ b, WtLE (3 * 4 ^ m) (emHRing m b)) ∧
    (∀ (u v : ℂ), v ^ 2 = u ^ 6 - 1 → ∀ b, hEval (emHRing m b) u v = emVec m (sigVec u v) b) := by
  induction m with
  | zero =>
    refine ⟨fun b => ?_, fun u v _ b => ?_⟩
    · fin_cases b <;> simp [emHRing, WtLE, degLE]
    · fin_cases b <;> simp [emHRing, hEval, emVec, iterDup, piVec, sigVec]
  | succ m ih =>
    rcases ih with ⟨hw, he⟩
    set d := 3 * 4 ^ m
    have h2 : ∀ b, WtLE (d + d) (hMul (emHRing m b) (emHRing m b)) :=
      fun b => wtLE_mul (hw b) (hw b)
    have hd4 : (d + d) + (d + d) = 3 * 4 ^ (m + 1) := by simp only [d]; ring
    refine ⟨fun b => ?_, fun u v huv b => ?_⟩
    · fin_cases b <;> simp only [emHRing, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · rw [← hd4]
        exact wtLE_mul (wtLE_mul (wtLE_smul 2 (hw 0)) (hw 1))
          (wtLE_add (h2 1) (wtLE_smul 9 (h2 2)))
      · rw [← hd4]
        exact wtLE_sub (wtLE_sub (wtLE_mul (h2 1) (h2 1))
          (wtLE_smul 18 (wtLE_mul (h2 1) (h2 2))))
          (wtLE_smul 27 (wtLE_mul (h2 2) (h2 2)))
      · rw [← hd4]
        have : (d + d + d) + d = (d + d) + (d + d) := by ring
        rw [← this]
        exact wtLE_mul (wtLE_smul 8 (wtLE_mul (h2 1) (hw 1))) (hw 2)
    · have hm : ∀ s, hEval (emHRing m s) u v = iterDup m (piVec (sigVec u v)) s := he u v huv
      fin_cases b <;> simp only [emHRing, emVec, iterDup_succ, dupVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hEval_mul _ _ huv, hEval_add, hEval_sub,
        hEval_smul, hm] <;> ring

lemma emHRing_inf (m : ℕ) {sgn : ℂ} (hsgn : sgn = 1 ∨ sgn = -1) (b : Fin 3) :
    let r := hRev (3 * 4 ^ m) (emHRing m b)
    r.1.eval 0 + sgn * r.2.eval 0 = sgn ^ (4 ^ m) * (![0, 1, 0] : Fin 3 → ℂ) b := by
  have hd : 3 ≤ 3 * 4 ^ m := by
    have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    omega
  have hsne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  obtain ⟨B, _, hB, _, hcB, _, hdiff, hval, hpow, _, _⟩ :=
    nthRootFun_spec (n := 2) (by norm_num) hsne
  let wf : ℂ → ℂ := fun t => nthRootFun 2 sgn (1 - t ^ 6)
  have h0B : (0 : ℂ) ∈ (fun t : ℂ => 1 - t ^ 6) ⁻¹' B := by simpa [hs2] using hcB
  have hcwf : ContinuousAt wf 0 :=
    ((hdiff.differentiableAt (hB.mem_nhds (by simpa [hs2] using hcB))).comp 0 (by fun_prop)).continuousAt
  have hwf0 : wf 0 = sgn := by simpa [wf, hs2] using hval
  set r := hRev (3 * 4 ^ m) (emHRing m b)
  have htL : Filter.Tendsto (fun t => r.1.eval t + wf t * r.2.eval t)
      (nhdsWithin 0 {0}ᶜ) (nhds (r.1.eval 0 + sgn * r.2.eval 0)) := by
    have hc : ContinuousAt (fun t => r.1.eval t + wf t * r.2.eval t) 0 :=
      r.1.continuous.continuousAt.add (hcwf.mul r.2.continuous.continuousAt)
    simpa [hwf0] using hc.continuousWithinAt.tendsto
  have hev : (fun t => r.1.eval t + wf t * r.2.eval t) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun t => emVec m (sigInfVec t (wf t)) b := by
    filter_upwards [nhdsWithin_le_nhds
      ((hB.preimage (by fun_prop : Continuous fun t : ℂ => 1 - t ^ 6)).mem_nhds h0B),
      self_mem_nhdsWithin] with t ht htne
    have hws : (wf t) ^ 2 = 1 - t ^ 6 := (hpow _ ht).1
    have huv : (wf t / t ^ 3) ^ 2 = (t⁻¹) ^ 6 - 1 := by rw [div_pow, hws, sub_div, ← pow_mul, div_self (pow_ne_zero 6 htne), inv_pow, one_div]
    rw [hRev_eval hd ((emHRing_spec m).1 b) htne, (emHRing_spec m).2 _ _ huv b]
    have hsig : sigInfVec t (wf t) = (t ^ 3) • sigVec t⁻¹ (wf t / t ^ 3) := by
      have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 htne
      ext a; fin_cases a <;> simp [sigInfVec, sigVec, inv_pow, mul_inv_cancel₀ ht3, mul_div_cancel₀ _ ht3]
      · rw [show t ^ 3 * (t ^ 2)⁻¹ = t * (t ^ 2 * (t ^ 2)⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero 2 htne), mul_one]
      · rw [show t ^ 3 * t⁻¹ = t ^ 2 * (t * t⁻¹) by ring, mul_inv_cancel₀ htne, mul_one]
    rw [hsig, emVec_smul, Pi.smul_apply, smul_eq_mul, ← pow_mul]
  have hinf_em : emVec m (sigInfVec 0 sgn) = sgn ^ (4 ^ m) • ![0, 1, 0] := by
    have : piVec (sigInfVec 0 sgn) = sgn • ![0, 1, 0] := by
      ext s; fin_cases s <;> simp [piVec, sigInfVec]
    rw [emVec, this, iterDup_smul]
    congr 1
    exact (show ∀ n : ℕ, (dupVec^[n]) ![0, 1, 0] = ![0, 1, 0] from by intro n; induction n with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; ext s; fin_cases s <;> simp [dupVec]) m
  have htR : Filter.Tendsto (fun t => emVec m (sigInfVec t (wf t)) b)
      (nhdsWithin 0 {0}ᶜ) (nhds (sgn ^ (4 ^ m) * (![0, 1, 0] : Fin 3 → ℂ) b)) := by
    have hc1 : ContinuousAt (fun t => sigInfVec t (wf t)) 0 :=
      continuousAt_pi.mpr fun a => by
        fin_cases a <;> simp only [sigInfVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact continuousAt_const
        · exact continuousAt_id
        · exact continuousAt_id.pow 2
        · exact continuousAt_id.pow 3
        · exact hcwf
    have hc2 : ContinuousAt (fun t => emVec m (sigInfVec t (wf t)) b) 0 :=
      (continuous_apply b).continuousAt.comp ((differentiable_emVec m).continuous.continuousAt.comp hc1)
    simpa [hwf0, hinf_em] using hc2.continuousWithinAt.tendsto
  exact tendsto_nhds_unique htL (htR.congr' hev.symm)

noncomputable def sigHRing : Fin 5 → HRing :=
  ![(X ^ 3, 0), (X ^ 2, 0), (X, 0), (1, 0), (0, 1)]

noncomputable def hSumList : List HRing → HRing
  | [] => (0, 0)
  | r :: rs => hAdd r (hSumList rs)

lemma hSumList_spec (L : List HRing) (D : ℕ) (hD : ∀ r ∈ L, WtLE D r) :
    WtLE D (hSumList L) ∧
    (∀ u v, hEval (hSumList L) u v = (L.map fun r => hEval r u v).sum) := by
  induction L with
  | nil => exact ⟨wtLE_zero D, fun _ _ => by simp [hSumList, hEval]⟩
  | cons r rs ih =>
    rcases ih (fun s hs => hD s (List.mem_cons_of_mem r hs)) with ⟨hw, he⟩
    exact ⟨wtLE_add (hD r List.mem_cons_self) hw,
      fun u v => by simp [hSumList, hEval_add, he]⟩

noncomputable def secTerm (m : ℕ) (ℓ : (Fin 30 → ℂ) →ₗ[ℂ] ℂ) (i : Fin 30) : HRing :=
  let t := sUnidx i
  hSmul (ℓ (Pi.single i 1) * (![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) t.2.2)
    (hMul (sigHRing t.1) (emHRing m t.2.1))

noncomputable def secHRing (m : ℕ) (ℓ : (Fin 30 → ℂ) →ₗ[ℂ] ℂ) : HRing :=
  hSumList ((List.finRange 30).map (secTerm m ℓ))

lemma secHRing_spec (m : ℕ) (ℓ : (Fin 30 → ℂ) →ₗ[ℂ] ℂ) :
    let D := 3 + 3 * 4 ^ m
    WtLE D (secHRing m ℓ) ∧
    (∀ u v, v ^ 2 = u ^ 6 - 1 → hEval (secHRing m ℓ) u v = ℓ (cVec m (sigVec u v))) ∧
    (∀ t w, w ^ 2 = 1 - t ^ 6 →
      (hRev D (secHRing m ℓ)).1.eval t + w * (hRev D (secHRing m ℓ)).2.eval t =
        ℓ (cVec m (sigInfVec t w))) := by
  intro D
  have h3 : 3 ≤ D := by omega
  have hsig : ∀ a, WtLE 3 (sigHRing a) := fun a => by
    fin_cases a <;> simp [sigHRing, WtLE, degLE, natDegree_X]
  have hterm : ∀ r ∈ (List.finRange 30).map (secTerm m ℓ), WtLE D r := by
    intro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact wtLE_smul _ (wtLE_mul (hsig _) ((emHRing_spec m).1 _))
  obtain ⟨hw, he⟩ := hSumList_spec _ D hterm
  have hfin : ∀ u v, v ^ 2 = u ^ 6 - 1 → hEval (secHRing m ℓ) u v = ℓ (cVec m (sigVec u v)) := by
    intro u v huv
    rw [secHRing, he, List.map_map, ← Fin.sum_univ_def]; dsimp only [Function.comp_def, secTerm]
    have hlin : cVec m (sigVec u v) = ∑ i : Fin 30, cVec m (sigVec u v) i • Pi.single i (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsig_ev : hEval (sigHRing (sUnidx i).1) u v = sigVec u v (sUnidx i).1 := by
      generalize (sUnidx i).1 = a; fin_cases a <;> simp [sigHRing, hEval, sigVec]
    rw [hEval_smul, hEval_mul _ _ huv, hsig_ev, (emHRing_spec m).2 u v huv, map_smul, smul_eq_mul]
    simp only [cVec, segreVec]; ring
  refine ⟨hw, hfin, fun t w htw => ?_⟩
  by_cases ht : t ≠ 0
  · have hrev := @hRev_eval D h3 (secHRing m ℓ) hw t w ht
    dsimp only [hEval] at hrev ⊢
    rw [hrev]
    have huv : (w / t ^ 3) ^ 2 = (t⁻¹) ^ 6 - 1 := by rw [div_pow, htw]; field_simp [ht]
    have hfe := hfin _ _ huv; dsimp only [hEval] at hfe; rw [hfe]
    have hsig' : sigInfVec t w = (t ^ 3) • sigVec t⁻¹ (w / t ^ 3) := by
      ext a; fin_cases a <;> simp [sigInfVec, sigVec] <;> field_simp [ht]
    have hD : t ^ D = (t ^ 3) ^ (4 ^ m + 1) := by simp only [D, ← pow_mul]; congr 1; ring
    rw [hsig', cVec_smul, map_smul, smul_eq_mul, hD]
  · push Not at ht; subst ht
    have hsgn : w = 1 ∨ w = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using htw)
    have hsne : w ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    obtain ⟨B, _, hB, _, hcB, _, hdiff, hval, hpow, _, _⟩ :=
      nthRootFun_spec (n := 2) (by norm_num) hsne
    let wf : ℂ → ℂ := fun t => nthRootFun 2 w (1 - t ^ 6)
    have hw21 : w ^ 2 = 1 := by simpa using htw
    have h0B : (0 : ℂ) ∈ (fun t : ℂ => 1 - t ^ 6) ⁻¹' B := by simpa [hw21] using hcB
    have hcwf : ContinuousAt wf 0 :=
      ((hdiff.differentiableAt (hB.mem_nhds (by simpa [hw21] using hcB))).comp 0 (by fun_prop)).continuousAt
    have hwf0 : wf 0 = w := by simpa [wf, hw21] using hval
    set r := hRev D (secHRing m ℓ)
    have htL : Filter.Tendsto (fun t => r.1.eval t + wf t * r.2.eval t)
        (nhdsWithin 0 {0}ᶜ) (nhds (r.1.eval 0 + w * r.2.eval 0)) := by
      have hc : ContinuousAt (fun t => r.1.eval t + wf t * r.2.eval t) 0 :=
        r.1.continuous.continuousAt.add (hcwf.mul r.2.continuous.continuousAt)
      simpa [hwf0] using hc.continuousWithinAt.tendsto
    have htR : Filter.Tendsto (fun t => ℓ (cVec m (sigInfVec t (wf t))))
        (nhdsWithin 0 {0}ᶜ) (nhds (ℓ (cVec m (sigInfVec 0 w)))) := by
      have hc1 : ContinuousAt (fun t => sigInfVec t (wf t)) 0 :=
        continuousAt_pi.mpr fun a => by
          fin_cases a <;> simp only [sigInfVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact continuousAt_const
          · exact continuousAt_id
          · exact continuousAt_id.pow 2
          · exact continuousAt_id.pow 3
          · exact hcwf
      have hc2 : ContinuousAt (fun t => cVec m (sigInfVec t (wf t))) 0 :=
        continuousAt_pi.mpr fun i =>
          (((continuousAt_pi.mp hc1) _).mul
            ((continuous_apply _).continuousAt.comp
              ((differentiable_emVec m).continuous.continuousAt.comp hc1))).mul continuousAt_const
      simpa [Function.comp_def, hwf0] using (ContinuousAt.comp (g := ℓ) (f := fun t => cVec m (sigInfVec t (wf t))) ℓ.continuous_of_finiteDimensional.continuousAt hc2).continuousWithinAt.tendsto
    have hev : (fun t => r.1.eval t + wf t * r.2.eval t) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t => ℓ (cVec m (sigInfVec t (wf t))) := by
      filter_upwards [nhdsWithin_le_nhds
        ((hB.preimage (by fun_prop : Continuous fun t : ℂ => 1 - t ^ 6)).mem_nhds h0B),
        self_mem_nhdsWithin] with t ht htne
      have hws : (wf t) ^ 2 = 1 - t ^ 6 := (hpow _ ht).1
      have hrev' := @hRev_eval D h3 (secHRing m ℓ) hw t (wf t) htne; dsimp only [hEval] at hrev' ⊢; rw [hrev']
      have huv : (wf t / t ^ 3) ^ 2 = (t⁻¹) ^ 6 - 1 := by rw [div_pow, hws, sub_div, ← pow_mul, div_self (pow_ne_zero 6 htne), inv_pow, one_div]
      have hfe := hfin _ _ huv; dsimp only [hEval] at hfe; rw [hfe]
      have hsig' : sigInfVec t (wf t) = (t ^ 3) • sigVec t⁻¹ (wf t / t ^ 3) := by
        have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 htne
        ext a; fin_cases a <;> simp [sigInfVec, sigVec, inv_pow, mul_inv_cancel₀ ht3, mul_div_cancel₀ _ ht3]
        · rw [show t ^ 3 * (t ^ 2)⁻¹ = t * (t ^ 2 * (t ^ 2)⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero 2 htne), mul_one]
        · rw [show t ^ 3 * t⁻¹ = t ^ 2 * (t * t⁻¹) by ring, mul_inv_cancel₀ htne, mul_one]
      have hD : t ^ D = (t ^ 3) ^ (4 ^ m + 1) := by simp only [D, ← pow_mul]; congr 1; ring
      rw [hsig', cVec_smul, map_smul, smul_eq_mul, hD]
    exact tendsto_nhds_unique htL (htR.congr' hev.symm)

/-- Algebraic `rootMultiplicity` formula for `N = F^2 - S * G^2` at a simple fiber over `u₀`. -/
lemma norm_rootMult_eq_fiber_card {F G S : ℂ[X]} {u₀ : ℂ}
    (hN : F ^ 2 - S * G ^ 2 ≠ 0)
    (hSsep : S.eval u₀ = 0 → (derivative S).eval u₀ ≠ 0)
    (hsimple : ∀ v : ℂ, v ^ 2 = S.eval u₀ → F.eval u₀ + v * G.eval u₀ = 0 →
      v * (derivative F).eval u₀ + (v ^ 2 * (derivative G).eval u₀ +
        ((derivative S).eval u₀ / 2) * G.eval u₀) ≠ 0) :
    (F ^ 2 - S * G ^ 2).rootMultiplicity u₀ =
      {v : ℂ | v ^ 2 = S.eval u₀ ∧ F.eval u₀ + v * G.eval u₀ = 0}.ncard := by
  set N := F ^ 2 - S * G ^ 2
  have hdN : (derivative N).eval u₀ =
      2 * F.eval u₀ * (derivative F).eval u₀ -
        (derivative S).eval u₀ * G.eval u₀ ^ 2 -
        2 * S.eval u₀ * G.eval u₀ * (derivative G).eval u₀ := by
    simp [N, derivative_sub, derivative_pow, derivative_mul]; ring
  have hrm0 : N.eval u₀ ≠ 0 → N.rootMultiplicity u₀ = 0 := fun h =>
    rootMultiplicity_eq_zero h
  have hrm1 : N.eval u₀ = 0 → (derivative N).eval u₀ ≠ 0 → N.rootMultiplicity u₀ = 1 := by
    intro h0 hd
    refine le_antisymm ?_ ((rootMultiplicity_pos hN).mpr h0)
    by_contra hgt; push Not at hgt
    obtain ⟨Q, hQ⟩ := (le_rootMultiplicity_iff hN).mp (Nat.succ_le_of_lt hgt)
    have : derivative N = 2 * (X - C u₀) * Q + (X - C u₀) ^ 2 * derivative Q := by
      have hd2 : derivative ((X - C u₀ : ℂ[X]) ^ 2) = 2 * (X - C u₀) := by
        rw [sq, derivative_mul, derivative_sub, derivative_X, derivative_C]; simp; ring
      rw [hQ, derivative_mul, hd2]
    apply hd; rw [this]; simp
  by_cases hS0 : S.eval u₀ = 0
  · have hSp := hSsep hS0
    by_cases hF0 : F.eval u₀ = 0
    · have hGne : G.eval u₀ ≠ 0 := by
        intro hG0
        apply hsimple 0 (by simp [hS0]) (by simp [hF0])
        simp [hG0]
      have hset : {v : ℂ | v ^ 2 = S.eval u₀ ∧ F.eval u₀ + v * G.eval u₀ = 0} = {0} := by
        ext v; simp [hS0, hF0, hGne]
      rw [hset, Set.ncard_singleton]
      exact hrm1 (by simp [N, hF0, hS0]) (by rw [hdN, hF0, hS0]; simp [hSp, hGne])
    · have hset : {v : ℂ | v ^ 2 = S.eval u₀ ∧ F.eval u₀ + v * G.eval u₀ = 0} = ∅ := by
        ext v; simp [hS0]; rintro rfl; simp [hF0]
      rw [hset, Set.ncard_empty]
      exact hrm0 (by simp [N, hS0, pow_ne_zero 2 hF0])
  · obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℂ, v₀ ^ 2 = S.eval u₀ :=
      ⟨(S.eval u₀) ^ (1 / 2 : ℂ), by rw [← Complex.cpow_nat_mul]; norm_num⟩
    have hvne : v₀ ≠ 0 := fun h0 => hS0 (by simpa [h0] using hv₀.symm)
    have hne_neg : v₀ ≠ -v₀ := fun h => hvne (by linear_combination h / 2)
    have hNfac : N.eval u₀ = (F.eval u₀ + v₀ * G.eval u₀) * (F.eval u₀ - v₀ * G.eval u₀) := by
      simp only [N, eval_sub, eval_pow, eval_mul, ← hv₀]; ring
    have h1root : ∀ s : ℂ, s ^ 2 = S.eval u₀ →
        F.eval u₀ + s * G.eval u₀ = 0 → F.eval u₀ - s * G.eval u₀ ≠ 0 →
        N.rootMultiplicity u₀ = 1 := by
      intro s hs hplus hminus
      have hF : F.eval u₀ = -s * G.eval u₀ := by linear_combination hplus
      have hsp := hsimple s hs hplus
      refine hrm1 (by simp only [N, eval_sub, eval_pow, eval_mul, ← hs, hF]; ring) ?_
      intro hd0
      have : (F.eval u₀ - s * G.eval u₀) *
          (s * (derivative F).eval u₀ + (s ^ 2 * (derivative G).eval u₀ +
            ((derivative S).eval u₀ / 2) * G.eval u₀)) = 0 := by
        rw [hF]; rw [hdN, ← hs, hF] at hd0; linear_combination s * hd0
      exact (mul_eq_zero.mp this).elim hminus hsp
    by_cases hp : F.eval u₀ + v₀ * G.eval u₀ = 0
    · by_cases hm : F.eval u₀ - v₀ * G.eval u₀ = 0
      · have hset : {v : ℂ | v ^ 2 = S.eval u₀ ∧ F.eval u₀ + v * G.eval u₀ = 0} = {v₀, -v₀} := by
          ext v; constructor
          · rintro ⟨hv, _⟩; exact sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans hv₀.symm)
          · rintro (rfl | rfl)
            · exact ⟨hv₀, hp⟩
            · exact ⟨by simpa using hv₀, by linear_combination hm⟩
        rw [hset, Set.ncard_pair hne_neg]
        have hF0 : F.eval u₀ = 0 := by linear_combination (hp + hm) / 2
        have hG0 : G.eval u₀ = 0 :=
          mul_left_cancel₀ hvne (by linear_combination (hp - hm) / 2)
        obtain ⟨F₁, hF₁⟩ := dvd_iff_isRoot.mpr hF0
        obtain ⟨G₁, hG₁⟩ := dvd_iff_isRoot.mpr hG0
        have hF1e : F₁.eval u₀ = (derivative F).eval u₀ := by
          rw [hF₁, derivative_mul]; simp
        have hG1e : G₁.eval u₀ = (derivative G).eval u₀ := by
          rw [hG₁, derivative_mul]; simp
        let Q := F₁ ^ 2 - S * G₁ ^ 2
        have hNQ : N = (X - C u₀) ^ 2 * Q := by simp only [N, Q, hF₁, hG₁]; ring
        have hQne : Q.eval u₀ ≠ 0 := by
          have hsp1 := hsimple v₀ hv₀ hp
          have hsp2 := hsimple (-v₀) (by simpa using hv₀) (by linear_combination hm)
          rw [hG0, mul_zero, add_zero, ← hF1e, ← hG1e,
            show v₀ * F₁.eval u₀ + v₀ ^ 2 * G₁.eval u₀ = v₀ * (F₁.eval u₀ + v₀ * G₁.eval u₀) by ring] at hsp1
          rw [hG0, mul_zero, add_zero, ← hF1e, ← hG1e,
            show -v₀ * F₁.eval u₀ + (-v₀) ^ 2 * G₁.eval u₀ = -v₀ * (F₁.eval u₀ - v₀ * G₁.eval u₀) by ring] at hsp2
          have : Q.eval u₀ = (F₁.eval u₀ + v₀ * G₁.eval u₀) * (F₁.eval u₀ - v₀ * G₁.eval u₀) := by
            simp only [Q, eval_sub, eval_pow, eval_mul, ← hv₀]; ring
          rw [this]
          exact mul_ne_zero (right_ne_zero_of_mul hsp1) (right_ne_zero_of_mul hsp2)
        refine le_antisymm ?_ ((le_rootMultiplicity_iff hN).mpr ⟨Q, hNQ⟩)
        by_contra hgt; push Not at hgt
        obtain ⟨R, hR⟩ := (le_rootMultiplicity_iff hN).mp (Nat.succ_le_of_lt hgt)
        rw [hNQ, pow_succ] at hR
        have hXu : (X - C u₀ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero u₀
        have hQR : Q = (X - C u₀) * R :=
          mul_left_cancel₀ (pow_ne_zero 2 hXu) (by linear_combination hR)
        apply hQne; rw [hQR]; simp
      · have hset : {v : ℂ | v ^ 2 = S.eval u₀ ∧ F.eval u₀ + v * G.eval u₀ = 0} = {v₀} := by
          ext v; constructor
          · rintro ⟨hv, hz⟩
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans hv₀.symm) with rfl | rfl
            · rfl
            · exact absurd (by linear_combination hz) hm
          · rintro rfl; exact ⟨hv₀, hp⟩
        rw [hset, Set.ncard_singleton]; exact h1root v₀ hv₀ hp hm
    · by_cases hm : F.eval u₀ - v₀ * G.eval u₀ = 0
      · have hset : {v : ℂ | v ^ 2 = S.eval u₀ ∧ F.eval u₀ + v * G.eval u₀ = 0} = {-v₀} := by
          ext v; constructor
          · rintro ⟨hv, hz⟩
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans hv₀.symm) with rfl | rfl
            · exact absurd hz hp
            · rfl
          · rintro rfl; exact ⟨by simpa using hv₀, by linear_combination hm⟩
        rw [hset, Set.ncard_singleton]
        exact h1root (-v₀) (by simpa using hv₀) (by linear_combination hm)
          (by simpa [sub_neg_eq_add] using hp)
      · have hset : {v : ℂ | v ^ 2 = S.eval u₀ ∧ F.eval u₀ + v * G.eval u₀ = 0} = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hv hz
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans hv₀.symm) with rfl | rfl
          · exact hp hz
          · exact hm (by linear_combination hz)
        rw [hset, Set.ncard_empty]; exact hrm0 (hNfac ▸ mul_ne_zero hp hm)

/-- Transversality criterion along any curve `τ ↦ cVec m (γ τ)` with velocity matching `sigVF`. -/
lemma transverse_iff_curve (m : ℕ) {ℓ : (Fin 30 → ℂ) →ₗ[ℂ] ℂ} {x₀ : Fin 5 → ℂ}
    (a : Bool) (hx₀ : IsSigmaVec x₀) (h1 : x₀ (sigChart a) = 1)
    (hz : ℓ (cVec m x₀) = 0) :
    let hne : x₀ ≠ 0 := fun h0 => by simp [h0] at h1
    let p := Projectivization.mk ℂ (cVec m x₀) (cVec_ne_zero m hx₀ hne)
    (∀ i : Fin 30, p.rep i ≠ 0 →
      ∃ v : Fin 29 → ℂ, IsTangentVec (CSet m) i p v ∧
        fderiv ℂ (fun x => ℓ (affineLift i x)) (affineCoords i p) v ≠ 0) ↔
    (∀ γ : ℂ → Fin 5 → ℂ, γ 0 = x₀ → HasDerivAt γ (sigVF a x₀) 0 →
      deriv (fun τ => ℓ (cVec m (γ τ))) 0 ≠ 0) ∧
    (∃ γ : ℂ → Fin 5 → ℂ, γ 0 = x₀ ∧ HasDerivAt γ (sigVF a x₀) 0 ∧
      (∀ᶠ τ in nhds (0 : ℂ), γ τ (sigChart a) = 1 ∧ IsSigmaVec (γ τ)) ∧
      deriv (fun τ => ℓ (cVec m (γ τ))) 0 ≠ 0) := by
  intro hne p
  have hp : p ∈ CSet m := (mem_CSet_mk m _).mpr (isCVec_cVec m hx₀)
  obtain ⟨b, hb⟩ : ∃ b : Bool, emVec m x₀ (ellChart b) ≠ 0 :=
    (isEllVec_cover (emVec_ell m hx₀) (emVec_ne_zero m hx₀ hne)).elim
      (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  let t : FolIdx := (a, b, false)
  let i₀ := folChart t
  have hci₀ : cVec m x₀ i₀ ≠ 0 := by simp [cVec, i₀, t, folChart, p1Chart, h1, hb]
  have hpi₀ : p.rep i₀ ≠ 0 := (mk_rep_ne_zero_iff _ i₀).mpr hci₀
  -- Derivative of τ ↦ ℓ (cVec m (γ τ)) depends only on γ 0 = x₀ and γ' 0 = sigVF a x₀
  let Lc : (Fin 5 → ℂ) →L[ℂ] ℂ :=
    ℓ.toContinuousLinearMap.comp (fderiv ℂ (cVec m) x₀)
  have hdiff_cVec : Differentiable ℂ (cVec m) := fun x =>
    differentiableAt_pi.mpr fun l =>
      (((differentiable_apply _).differentiableAt.mul
        ((differentiableAt_pi.mp (differentiable_emVec m).differentiableAt) _)).mul_const _)
  have hγ_der : ∀ γ : ℂ → Fin 5 → ℂ, γ 0 = x₀ → HasDerivAt γ (sigVF a x₀) 0 →
      HasDerivAt (fun τ => ℓ (cVec m (γ τ))) (Lc (sigVF a x₀)) 0 := by
    intro γ h0 hd
    have hfdC : HasFDerivAt (cVec m) (fderiv ℂ (cVec m) x₀) (γ 0) := by
      rw [h0]; exact hdiff_cVec.differentiableAt.hasFDerivAt
    have h1' : HasDerivAt (fun τ => cVec m (γ τ)) (fderiv ℂ (cVec m) x₀ (sigVF a x₀)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hfdC hd
    exact HasFDerivAt.comp_hasDerivAt 0 ℓ.toContinuousLinearMap.hasFDerivAt h1'
  -- Relate fderiv (ℓ ∘ affineLift i₀) (folVec t) to Lc (sigVF a x₀) / cVec m x₀ i₀
  obtain ⟨γ₀, hγ0, hγd, hγev⟩ := sigma_vf_curve a hx₀ h1
  have hrel_i₀ : fderiv ℂ (fun z => ℓ (affineLift i₀ z)) (affineCoords i₀ p)
      (folVec t (affineCoords i₀ p)) = Lc (sigVF a x₀) / cVec m x₀ i₀ := by
    let coords : ℂ → Fin 29 → ℂ := fun τ j => cVec m (γ₀ τ) (i₀.succAbove j) / cVec m (γ₀ τ) i₀
    have hcd : HasDerivAt coords (folVec t (affineCoords i₀ p)) 0 := by
      have hEd : HasDerivAt (fun τ => emVec m (γ₀ τ)) (fderiv ℂ (emVec m) x₀ (sigVF a x₀)) 0 := by
        exact HasFDerivAt.comp_hasDerivAt 0 (show HasFDerivAt (emVec m) _ (γ₀ 0) by rw [hγ0]; exact (differentiable_emVec m).differentiableAt.hasFDerivAt) hγd
      have hPd : HasDerivAt (fun τ => projNorm (ellChart b) (emVec m (γ₀ τ)))
          (((2 : ℂ) ^ m * sigFactor a x₀) • ellVF b (projNorm (ellChart b) (emVec m x₀))) 0 := by
        have := hasDerivAt_projNorm (ellChart b) hEd (by simpa [hγ0] using hb)
        rw [hγ0, emVec_vf m a b hx₀ h1 hb] at this; exact this
      have hev_c : coords =ᶠ[nhds 0] fun τ j =>
          segreVec (γ₀ τ) (projNorm (ellChart b) (emVec m (γ₀ τ))) ![1, (2 : ℂ) ^ m]
            (i₀.succAbove j) := by
        have hne_e : ∀ᶠ τ in nhds (0 : ℂ), emVec m (γ₀ τ) (ellChart b) ≠ 0 :=
          ((hasDerivAt_pi.mp hEd) _).continuousAt.eventually (isOpen_ne.mem_nhds (by simpa [hγ0] using hb))
        filter_upwards [hγev, hne_e] with τ ⟨h1', _⟩ hne'
        ext j; simp only [coords, cVec, segreVec, i₀, t, folChart, p1Chart, sUnidx_sIdx,
          h1', one_mul, Matrix.cons_val_zero, mul_one, projNorm]
        field_simp [hne']
      have hslA : (fun r => affineLift i₀ (affineCoords i₀ p) (sIdx r (ellChart b) 0)) = x₀ := by
        ext r; rcases Fin.eq_self_or_eq_succAbove i₀ (sIdx r (ellChart b) 0) with _he | ⟨j, _he⟩
        · have hr' : r = sigChart a := (sIdx_inj _he).1; rw [_he, affineLift_self, hr', h1]
        · rw [_he, affineLift_succAbove, affineCoords_mk _ i₀ hci₀]; dsimp only; rw [← _he]; simp [cVec, i₀, t, folChart, p1Chart, h1, mul_div_cancel_right₀ _ hb]
      have hslB : (fun s => affineLift i₀ (affineCoords i₀ p) (sIdx (sigChart a) s 0)) = projNorm (ellChart b) (emVec m x₀) := by
        ext s; rcases Fin.eq_self_or_eq_succAbove i₀ (sIdx (sigChart a) s 0) with _he | ⟨j, _he⟩
        · have hs' : s = ellChart b := (sIdx_inj _he).2.1; rw [_he, affineLift_self, hs']; simp [projNorm, div_self hb]
        · rw [_he, affineLift_succAbove, affineCoords_mk _ i₀ hci₀]; dsimp only; rw [← _he]; simp [cVec, i₀, t, folChart, p1Chart, h1, projNorm]
      have hslC : (fun c => affineLift i₀ (affineCoords i₀ p) (sIdx (sigChart a) (ellChart b) c)) = ![1, (2 : ℂ) ^ m] := by
        ext c; fin_cases c
        · exact affineLift_self i₀ _
        · have hj : sIdx (sigChart a) (ellChart b) 1 ≠ i₀ := fun h => by have := (sIdx_inj h).2.2; simp [t, p1Chart] at this
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [← succAbove_predIdx _ _ hj, affineLift_succAbove, affineCoords_mk _ i₀ hci₀]; dsimp only; rw [succAbove_predIdx]
          simp [cVec, i₀, t, folChart, p1Chart, h1, mul_div_cancel_left₀ _ hb]
      refine hev_c.hasDerivAt_iff.mpr (hasDerivAt_pi.mpr fun j => ?_)
      have hd1 := (((hasDerivAt_pi.mp hγd) (sUnidx (i₀.succAbove j)).1).mul
        ((hasDerivAt_pi.mp hPd) (sUnidx (i₀.succAbove j)).2.1)).mul_const
        ((![1, (2 : ℂ) ^ m] : Fin 2 → ℂ) (sUnidx (i₀.succAbove j)).2.2)
      refine HasDerivAt.congr_deriv hd1 (Eq.symm ?_)
      dsimp only [folVec, folFullVec, t, p1Chart]
      simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, show folChart (a, b, false) = i₀ from rfl,
        congr_fun hslA _, congr_fun hslB _, congr_fun hslC _, hγ0, one_mul]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdl : Differentiable ℂ (fun z => ℓ (affineLift i₀ z)) :=
      ℓ.toContinuousLinearMap.differentiable.comp (differentiable_affineLift i₀)
    have hc0 : coords 0 = affineCoords i₀ p := by
      simpa [coords, hγ0] using (affineCoords_mk _ i₀ hci₀).symm
    have hcomp1 : HasDerivAt (fun τ => ℓ (affineLift i₀ (coords τ)))
        (fderiv ℂ (fun z => ℓ (affineLift i₀ z)) (affineCoords i₀ p)
          (folVec t (affineCoords i₀ p))) 0 := by
      exact HasFDerivAt.comp_hasDerivAt 0 (show HasFDerivAt (fun z => ℓ (affineLift i₀ z)) _ (coords 0) by rw [hc0]; exact hdl.differentiableAt.hasFDerivAt) hcd
    have heq_fn : (fun τ => ℓ (affineLift i₀ (coords τ))) =ᶠ[nhds 0]
        fun τ => ℓ (cVec m (γ₀ τ)) / cVec m (γ₀ τ) i₀ := by
      have hcdi : ContinuousAt (fun τ => cVec m (γ₀ τ) i₀) 0 :=
        ((continuous_apply i₀).continuousAt.comp
          (hdiff_cVec.continuous.continuousAt.comp hγd.continuousAt))
      filter_upwards [hcdi.eventually (isOpen_ne.mem_nhds (by simpa [hγ0] using hci₀))] with τ hτ
      have : affineLift i₀ (coords τ) = (cVec m (γ₀ τ) i₀)⁻¹ • cVec m (γ₀ τ) := by
        ext l; obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i₀ l
        · simp [affineLift_self, inv_mul_cancel₀ hτ]
        · simp [affineLift_succAbove, coords, div_eq_inv_mul]
      rw [this, map_smul, smul_eq_mul, div_eq_inv_mul]
    have hdci : HasDerivAt (fun τ => cVec m (γ₀ τ) i₀) (fderiv ℂ (cVec m) x₀ (sigVF a x₀) i₀) 0 := by
      exact HasFDerivAt.comp_hasDerivAt 0 (show HasFDerivAt (fun x => cVec m x i₀) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 30 => ℂ) i₀).comp (fderiv ℂ (cVec m) x₀)) (γ₀ 0) by rw [hγ0]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 30 => ℂ) i₀).hasFDerivAt.comp x₀ hdiff_cVec.differentiableAt.hasFDerivAt) hγd
    have hcomp2 : HasDerivAt (fun τ => ℓ (cVec m (γ₀ τ)) / cVec m (γ₀ τ) i₀)
        (Lc (sigVF a x₀) / cVec m x₀ i₀) 0 := by
      exact HasDerivAt.congr_deriv ((hγ_der γ₀ hγ0 hγd).div hdci (by simpa [hγ0] using hci₀)) (by rw [hγ0, hz]; field_simp [hci₀]; ring)
    exact hcomp1.unique (heq_fn.hasDerivAt_iff.mpr hcomp2)
  -- Chart independence of nonvanishing of fderiv (ℓ ∘ affineLift i) on T_p (CSet m)
  have hchart_iff : ∀ i : Fin 30, p.rep i ≠ 0 →
      ((∃ v, IsTangentVec (CSet m) i p v ∧
        fderiv ℂ (fun x => ℓ (affineLift i x)) (affineCoords i p) v ≠ 0) ↔
       Lc (sigVF a x₀) ≠ 0) := by
    intro i hi
    have hℓ0 : ℓ (affineLift i₀ (affineCoords i₀ p)) = 0 := by
      have := congr_arg ℓ (rep_eq_smul_affineLift hpi₀)
      obtain ⟨u, hu⟩ := rep_eq_unit_smul (cVec_ne_zero m hx₀ hne)
      have hp0 : ℓ p.rep = 0 := by simp [p, hu, hz]
      rw [hp0, map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hpi₀
    have hrel_i : ∀ v, fderiv ℂ (fun x => ℓ (affineLift i x)) (affineCoords i p) v =
        affineLift i (affineCoords i p) i₀ *
          fderiv ℂ (fun z => ℓ (affineLift i₀ z)) (affineCoords i₀ p)
            (fderiv ℂ (chartTransition i i₀) (affineCoords i p) v) := by
      intro v
      have hev : (fun x => ℓ (affineLift i x)) =ᶠ[nhds (affineCoords i p)]
          fun x => affineLift i x i₀ * ℓ (affineLift i₀ (chartTransition i i₀ x)) := by
        filter_upwards [(isOpen_lift_ne_zero i i₀).mem_nhds
          (affineLift_affineCoords_ne_zero hi hpi₀)] with x hx
        conv_lhs => rw [affineLift_eq_smul_chartTransition hx, map_smul, smul_eq_mul]
      have hd1 := (differentiable_affineLift_coord i i₀).differentiableAt (x := affineCoords i p)
      have hd2 : DifferentiableAt ℂ (fun x => ℓ (affineLift i₀ (chartTransition i i₀ x)))
          (affineCoords i p) :=
        (ℓ.toContinuousLinearMap.differentiable.comp (differentiable_affineLift i₀)).differentiableAt.comp
          _ (differentiableAt_chartTransition (affineLift_affineCoords_ne_zero hi hpi₀))
      rw [hev.fderiv_eq, fderiv_fun_mul hd1 hd2]
      simp only [add_apply, smul_apply, smul_eq_mul,
        chartTransition_affineCoords hi hpi₀, hℓ0, zero_mul, add_zero]
      congr 1
      have hf_diff : DifferentiableAt ℂ (fun z => ℓ (affineLift i₀ z)) (chartTransition i i₀ (affineCoords i p)) :=
        (ℓ.toContinuousLinearMap.differentiable.comp (differentiable_affineLift i₀)).differentiableAt
      have hfc := fderiv_comp (affineCoords i p) hf_diff
        (differentiableAt_chartTransition (affineLift_affineCoords_ne_zero hi hpi₀))
      change fderiv ℂ (fun x => ℓ (affineLift i₀ (chartTransition i i₀ x))) (affineCoords i p) = _ at hfc
      rw [hfc, ContinuousLinearMap.comp_apply, chartTransition_affineCoords hi hpi₀]
    have hane := affineLift_affineCoords_ne_zero hi hpi₀
    constructor
    · rintro ⟨v, hv, hne'⟩
      rw [hrel_i v] at hne'
      obtain ⟨c, hc⟩ := ((isSmoothLeaf_CSet m).2.2 t p hp hpi₀ trivial _).mp
        (isTangentVec_chartTransition hi hpi₀ hv)
      change fderiv ℂ (chartTransition i i₀) (affineCoords i p) v = c • folVec t (affineCoords i₀ p) at hc
      rw [hc, map_smul, smul_eq_mul, hrel_i₀] at hne'
      intro hL; simp [hL] at hne'
    · intro hL
      have hji := affineLift_affineCoords_ne_zero hpi₀ hi
      let v := fderiv ℂ (chartTransition i₀ i) (affineCoords i₀ p) (folVec t (affineCoords i₀ p))
      have htan0 : IsTangentVec (CSet m) i₀ p (folVec t (affineCoords i₀ p)) :=
        ((isSmoothLeaf_CSet m).2.2 t p hp hpi₀ trivial _).mpr ⟨1, (one_smul ℂ _).symm⟩
      refine ⟨v, isTangentVec_chartTransition hpi₀ hi htan0, ?_⟩
      have hinv := congr_arg (fun L => L (folVec t (affineCoords i₀ p)))
        (fderiv_chartTransition_comp hji)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        chartTransition_affineCoords hpi₀ hi] at hinv
      rw [hrel_i v, hinv, hrel_i₀]
      exact mul_ne_zero hane (div_ne_zero hL hci₀)
  constructor
  · intro hall
    have hL : Lc (sigVF a x₀) ≠ 0 := (hchart_iff i₀ hpi₀).mp (hall i₀ hpi₀)
    exact ⟨fun γ h0 hd => (hγ_der γ h0 hd).deriv.symm ▸ hL,
      ⟨γ₀, hγ0, hγd, hγev, (hγ_der γ₀ hγ0 hγd).deriv.symm ▸ hL⟩⟩
  · rintro ⟨hall, _⟩ i hi
    exact (hchart_iff i hi).mpr ((hγ_der γ₀ hγ0 hγd).deriv ▸ hall γ₀ hγ0 hγd)

lemma cSet_degree_count (m : ℕ) {ℓ : (Fin 30 → ℂ) →ₗ[ℂ] ℂ}
    (htr : IsTransverseHyperplane 29 (CSet m) ℓ) :
    (CSet m ∩ hyperplane 29 ℓ).ncard = 6 + 6 * 4 ^ m := by
  classical
  let D := 3 + 3 * 4 ^ m
  have h3 : 3 ≤ D := by omega
  have h2D : 2 * D = 6 + 6 * 4 ^ m := by simp only [D]; ring
  obtain ⟨hw, hfin_ev, hinf_ev⟩ := secHRing_spec m ℓ
  set F := (secHRing m ℓ).1; set G := (secHRing m ℓ).2
  set N := hNorm (secHRing m ℓ)
  have hNdeg : N.natDegree ≤ 2 * D := degLE_natDegree (hNorm_degLE hw)
  have hmem_hyp : ∀ {Z : Fin 30 → ℂ} (hZ : Z ≠ 0),
      Projectivization.mk ℂ Z hZ ∈ hyperplane 29 ℓ ↔ ℓ Z = 0 := by
    intro Z hZ; obtain ⟨c, hc⟩ := rep_eq_unit_smul hZ
    simp [hyperplane, hc, c.ne_zero]
  -- N ≠ 0 (otherwise (1, 0) ∈ C_m ∩ L_ℓ has zero derivative!)
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hFG0 : ∀ u v : ℂ, v ^ 2 = u ^ 6 - 1 → ℓ (cVec m (sigVec u v)) = 0 := by
      intro u v huv
      have h0 : (F.eval u + v * G.eval u) * (F.eval u - v * G.eval u) = 0 := by
        have : N.eval u = 0 := by simp [hN0]
        rw [← this]; simp only [N, hNorm, eval_sub, eval_pow, eval_mul, eval_X, eval_one, ← huv]; ring
      rcases mul_eq_zero.mp h0 with h | h
      · rwa [← hfin_ev u v huv]
      · -- Also F + v G = 0: if F = 0 ∨ G = 0 direct; in general F^2 = (X^6-1) G^2 forces G = 0 since X^6-1 has simple root 1!
        have hF2 : F ^ 2 = (X ^ 6 - 1) * G ^ 2 := sub_eq_zero.mp hN0
        have hG0 : G = 0 := by
          by_contra hGne
          have h1 : (X ^ 6 - 1 : ℂ[X]).rootMultiplicity 1 = 1 := by
            have hne6 : (X ^ 6 - 1 : ℂ[X]) ≠ 0 := fun h => by
              have := congr_arg (eval 0) h; norm_num at this
            refine le_antisymm ?_ ((rootMultiplicity_pos hne6).mpr (by norm_num))
            by_contra hgt; push Not at hgt
            obtain ⟨Q, hQ⟩ := (le_rootMultiplicity_iff hne6).mp (Nat.succ_le_of_lt hgt)
            have hd := congr_arg (fun p : ℂ[X] => (derivative p).eval 1) hQ
            simp [derivative_mul, derivative_pow] at hd
          have hFne : F ≠ 0 := fun hf => by
            simp [hf] at hF2
            rcases hF2 with h6 | hg
            · have := congr_arg (eval 0) h6; norm_num at this
            · exact hGne hg
          have hne6 : (X ^ 6 - 1 : ℂ[X]) ≠ 0 := fun h => by
            have := congr_arg (eval 0) h; norm_num at this
          have hm1 := congr_arg (rootMultiplicity 1) hF2
          rw [sq F, sq G, rootMultiplicity_mul (mul_ne_zero hFne hFne),
            rootMultiplicity_mul (mul_ne_zero hne6 (mul_ne_zero hGne hGne)),
            rootMultiplicity_mul (mul_ne_zero hGne hGne), h1] at hm1
          omega
        have hF0 : F = 0 := by simpa [hG0] using hF2
        rw [← hfin_ev u v huv]; simp [hEval, F, G, hF0, hG0]
    have hs : IsSigmaVec (sigVec 1 0) := isSigmaVec_sigVec (by norm_num)
    let p := Projectivization.mk ℂ (cVec m (sigVec 1 0)) (cVec_ne_zero m hs (sigVec_ne_zero 1 0))
    have hp : p ∈ CSet m ∩ hyperplane 29 ℓ :=
      ⟨(mem_CSet_mk m _).mpr (isCVec_cVec m hs), (hmem_hyp _).mpr (hFG0 1 0 (by norm_num))⟩
    obtain ⟨_, γ, _, _, hγev, hder⟩ :=
      (transverse_iff_curve m false hs rfl (hFG0 1 0 (by norm_num))).mp (htr.2 p hp)
    apply hder
    have hev : (fun τ => ℓ (cVec m (γ τ))) =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [hγev] with τ ⟨h1, hst⟩
      obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 h1).mp hst
      have : γ τ = sigVec (γ τ 2) (γ τ 4) := by
        have h3' : γ τ 3 = 1 := h1
        ext r; fin_cases r <;> simp [sigVec, g0, g1, h3']
      rw [this]; exact hFG0 _ _ g4
    rw [hev.deriv_eq, deriv_const]
  -- Simple-zero verification for finite points u₀ ∈ ℂ
  have hfin_mult : ∀ u₀ : ℂ, N.rootMultiplicity u₀ =
      {v : ℂ | v ^ 2 = u₀ ^ 6 - 1 ∧ F.eval u₀ + v * G.eval u₀ = 0}.ncard := by
    intro u₀
    refine Eq.trans (norm_rootMult_eq_fiber_card (F := F) (G := G) (S := X ^ 6 - 1) (u₀ := u₀) hN_ne ?_ ?_) (by simp only [eval_sub, eval_pow, eval_X, eval_one])
    · intro h0
      have hu6 : u₀ ^ 6 = 1 := sub_eq_zero.mp (by simpa using h0)
      have hune : u₀ ≠ 0 := fun h => by simp [h] at hu6
      simp [pow_ne_zero 5 hune]; norm_num
    · intro v₀ hv₀ hz
      have huv : v₀ ^ 2 = u₀ ^ 6 - 1 := by simpa using hv₀
      have hs : IsSigmaVec (sigVec u₀ v₀) := isSigmaVec_sigVec huv
      have hℓ0 : ℓ (cVec m (sigVec u₀ v₀)) = 0 := by rw [← hfin_ev u₀ v₀ huv]; exact hz
      let p := Projectivization.mk ℂ (cVec m (sigVec u₀ v₀))
        (cVec_ne_zero m hs (sigVec_ne_zero u₀ v₀))
      have hp : p ∈ CSet m ∩ hyperplane 29 ℓ :=
        ⟨(mem_CSet_mk m _).mpr (isCVec_cVec m hs), (hmem_hyp _).mpr hℓ0⟩
      obtain ⟨_, γ, hγ0, hγd, hγev, hder⟩ :=
        (transverse_iff_curve m false hs rfl hℓ0).mp (htr.2 p hp)
      have hev : (fun τ => ℓ (cVec m (γ τ))) =ᶠ[nhds 0]
          fun τ => F.eval (γ τ 2) + γ τ 4 * G.eval (γ τ 2) := by
        filter_upwards [hγev] with τ ⟨h1, hst⟩
        obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 h1).mp hst
        have : γ τ = sigVec (γ τ 2) (γ τ 4) := by
          have h3' : γ τ 3 = 1 := h1; ext r; fin_cases r <;> simp [sigVec, g0, g1, h3']
        rw [this, ← hfin_ev _ _ g4]; rfl
      have hdu : HasDerivAt (fun τ => γ τ 2) (v₀ / 2) 0 := by
        exact ((hasDerivAt_pi.mp hγd) 2).congr_deriv (by simp [sigVF, sigVec]; ring)
      have hdv : HasDerivAt (fun τ => γ τ 4) ((3 / 2 : ℂ) * u₀ ^ 5) 0 := by
        exact ((hasDerivAt_pi.mp hγd) 4).congr_deriv (by simp [sigVF, sigVec]; ring)
      have hu0 : γ 0 2 = u₀ := by simp [hγ0, sigVec]
      have hv0 : γ 0 4 = v₀ := by simp [hγ0, sigVec]
      have hdF : HasDerivAt (fun τ => F.eval (γ τ 2)) ((derivative F).eval u₀ * (v₀ / 2)) 0 := by
        have h1 : HasDerivAt (fun x => F.eval x) ((derivative F).eval u₀) (γ 0 2) := hu0.symm ▸ F.hasDerivAt u₀
        exact HasDerivAt.comp (0 : ℂ) h1 hdu
      have hdG : HasDerivAt (fun τ => G.eval (γ τ 2)) ((derivative G).eval u₀ * (v₀ / 2)) 0 := by
        have h1 : HasDerivAt (fun x => G.eval x) ((derivative G).eval u₀) (γ 0 2) := hu0.symm ▸ G.hasDerivAt u₀
        exact HasDerivAt.comp (0 : ℂ) h1 hdu
      have hdtot : HasDerivAt (fun τ => F.eval (γ τ 2) + γ τ 4 * G.eval (γ τ 2))
          ((derivative F).eval u₀ * (v₀ / 2) + ((3 / 2 : ℂ) * u₀ ^ 5 * G.eval u₀ + v₀ * ((derivative G).eval u₀ * (v₀ / 2)))) 0 :=
        HasDerivAt.congr_deriv (hdF.add (hdv.mul hdG)) (by rw [hu0, hv0])
      rw [hev.deriv_eq, hdtot.deriv] at hder
      intro h0; apply hder
      simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C, eval_pow, eval_X] at h0
      linear_combination h0 / 2
  -- Simple-zero verification at infinity t₀ = 0
  set Ft := (hRev D (secHRing m ℓ)).1; set Gt := (hRev D (secHRing m ℓ)).2
  have hinf_mult : 2 * D - N.natDegree =
      {w : ℂ | w ^ 2 = 1 ∧ Ft.eval 0 + w * Gt.eval 0 = 0}.ncard := by
    rw [← revPoly_rootMult_zero hN_ne hNdeg, ← hNorm_rev h3 hw]
    have hNt_ne : Ft ^ 2 - (1 - X ^ 6) * Gt ^ 2 ≠ 0 := by
      rw [hNorm_rev h3 hw]
      intro h0
      have := revPoly_eval hNdeg (t := 1) one_ne_zero
      -- Use existence of non-root of N
      obtain ⟨z, hz⟩ : ∃ z : ℂ, z ≠ 0 ∧ N.eval z ≠ 0 := by
        obtain ⟨z, hz⟩ := ((N.roots.toFinset ∪ {0} : Finset ℂ) : Set ℂ).toFinite.exists_notMem
        simp only [Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset, mem_roots hN_ne,
          IsRoot, Finset.mem_singleton, not_or] at hz
        exact ⟨z, hz.2, hz.1⟩
      have h1 := revPoly_eval hNdeg (inv_ne_zero hz.1)
      rw [h0, eval_zero, inv_inv] at h1
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz.1)) hz.2 h1.symm
    convert norm_rootMult_eq_fiber_card (F := Ft) (G := Gt) (S := 1 - X ^ 6) (u₀ := 0)
      hNt_ne (fun h => by norm_num at h) ?_ using 3
    · ext w; simp
    · intro w₀ hw₀ hz
      have htw : w₀ ^ 2 = 1 - (0 : ℂ) ^ 6 := by simpa using hw₀
      have hs : IsSigmaVec (sigInfVec 0 w₀) := isSigmaVec_sigInfVec htw
      have hℓ0 : ℓ (cVec m (sigInfVec 0 w₀)) = 0 := by rw [← hinf_ev 0 w₀ htw]; exact hz
      let p := Projectivization.mk ℂ (cVec m (sigInfVec 0 w₀))
        (cVec_ne_zero m hs (sigInfVec_ne_zero 0 w₀))
      have hp : p ∈ CSet m ∩ hyperplane 29 ℓ :=
        ⟨(mem_CSet_mk m _).mpr (isCVec_cVec m hs), (hmem_hyp _).mpr hℓ0⟩
      obtain ⟨_, γ, hγ0, hγd, hγev, hder⟩ :=
        (transverse_iff_curve m true hs rfl hℓ0).mp (htr.2 p hp)
      have hev : (fun τ => ℓ (cVec m (γ τ))) =ᶠ[nhds 0]
          fun τ => Ft.eval (γ τ 1) + γ τ 4 * Gt.eval (γ τ 1) := by
        filter_upwards [hγev] with τ ⟨h1, hst⟩
        obtain ⟨g2, g3, g4⟩ := (isSigmaVec_chart0 h1).mp hst
        have : γ τ = sigInfVec (γ τ 1) (γ τ 4) := by
          have h0' : γ τ 0 = 1 := h1
          ext r; fin_cases r <;> simp [sigInfVec, h0', g2, g3]
        exact (congr_arg (fun z => ℓ (cVec m z)) this).trans (hinf_ev _ _ g4).symm
      have hdt : HasDerivAt (fun τ => γ τ 1) (-w₀ / 2) 0 := by
        exact HasDerivAt.congr_deriv ((hasDerivAt_pi.mp hγd) 1) (by simp [sigVF, sigInfVec]; ring)
      have hdw : HasDerivAt (fun τ => γ τ 4) 0 0 := by
        simpa [sigVF, sigInfVec] using (hasDerivAt_pi.mp hγd) 4
      have ht0 : γ 0 1 = 0 := by simp [hγ0, sigInfVec]
      have hw0 : γ 0 4 = w₀ := by simp [hγ0, sigInfVec]
      have hdF : HasDerivAt (fun τ => Ft.eval (γ τ 1)) ((derivative Ft).eval 0 * (-w₀ / 2)) 0 :=
        HasDerivAt.comp (h₂ := fun z => Ft.eval z) (h := fun τ => γ τ 1) 0
          (ht0.symm ▸ Ft.hasDerivAt 0) hdt
      have hdG : HasDerivAt (fun τ => Gt.eval (γ τ 1)) ((derivative Gt).eval 0 * (-w₀ / 2)) 0 :=
        HasDerivAt.comp (h₂ := fun z => Gt.eval z) (h := fun τ => γ τ 1) 0
          (ht0.symm ▸ Gt.hasDerivAt 0) hdt
      have hdtot : HasDerivAt (fun τ => Ft.eval (γ τ 1) + γ τ 4 * Gt.eval (γ τ 1))
          ((derivative Ft).eval 0 * (-w₀ / 2) + (0 * Gt.eval (γ 0 1) + γ 0 4 * ((derivative Gt).eval 0 * (-w₀ / 2)))) 0 :=
        hdF.add (hdw.mul hdG)
      rw [ht0, hw0] at hdtot
      rw [hev.deriv_eq, hdtot.deriv] at hder
      intro h0; apply hder
      simp only [derivative_sub, derivative_one, derivative_X_pow, zero_sub, eval_neg, eval_mul,
        eval_pow, eval_X, zero_pow (by norm_num : 5 ≠ 0), mul_zero, neg_zero,
        zero_div] at h0
      linear_combination -h0 / 2
  -- Partition CSet m ∩ hyperplane 29 ℓ into finite points (x 3 ≠ 0) and infinite points (x 3 = 0)
  let mkFin : ℂ × ℂ → ProjSpace 29 := fun q =>
    if h : q.2 ^ 2 = q.1 ^ 6 - 1 then
      Projectivization.mk ℂ (cVec m (sigVec q.1 q.2))
        (cVec_ne_zero m (isSigmaVec_sigVec h) (sigVec_ne_zero q.1 q.2))
    else Projectivization.mk ℂ (fun _ => 1) (fun h => one_ne_zero (congr_fun h 0))
  let mkInf : ℂ → ProjSpace 29 := fun w =>
    if h : w ^ 2 = 1 then
      Projectivization.mk ℂ (cVec m (sigInfVec 0 w))
        (cVec_ne_zero m (isSigmaVec_sigInfVec (by simpa using h)) (sigInfVec_ne_zero 0 w))
    else Projectivization.mk ℂ (fun _ => 1) (fun h => one_ne_zero (congr_fun h 0))
  let Sfin : Set (ℂ × ℂ) := {q | q.2 ^ 2 = q.1 ^ 6 - 1 ∧ F.eval q.1 + q.2 * G.eval q.1 = 0}
  let Sinf : Set ℂ := {w | w ^ 2 = 1 ∧ Ft.eval 0 + w * Gt.eval 0 = 0}
  have hSfin_eq : Sfin = ⋃ u₀ ∈ (N.roots.toFinset : Set ℂ),
      (fun v => (u₀, v)) '' {v : ℂ | v ^ 2 = u₀ ^ 6 - 1 ∧ F.eval u₀ + v * G.eval u₀ = 0} := by
    ext ⟨u, v⟩; simp only [Sfin, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
      Multiset.mem_toFinset, mem_roots hN_ne, IsRoot, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, hz⟩
      refine ⟨u, ?_, v, ⟨huv, hz⟩, rfl, rfl⟩
      have hevN : N.eval u = (F.eval u + v * G.eval u) * (F.eval u - v * G.eval u) := by
        simp only [N, hNorm, eval_sub, eval_pow, eval_mul, eval_X, eval_one, ← huv]; ring
      simp [hevN, hz, hN_ne]
    · rintro ⟨u₀, _, v₀, ⟨huv, hz⟩, rfl, rfl⟩; exact ⟨huv, hz⟩
  have hfib_fin : ∀ u₀ : ℂ,
      {v : ℂ | v ^ 2 = u₀ ^ 6 - 1 ∧ F.eval u₀ + v * G.eval u₀ = 0}.Finite := fun u₀ => by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℂ, v₀ ^ 2 = u₀ ^ 6 - 1 :=
      ⟨(u₀ ^ 6 - 1) ^ (1 / 2 : ℂ), by rw [← Complex.cpow_nat_mul]; norm_num⟩
    exact ({v₀, -v₀} : Set ℂ).toFinite.subset fun v ⟨hv, _⟩ =>
      sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans hv₀.symm)
  have hSfin_fin : Sfin.Finite := by
    rw [hSfin_eq]
    exact N.roots.toFinset.finite_toSet.biUnion fun u₀ _ => (hfib_fin u₀).image _
  have hSfin_card : Sfin.ncard = N.natDegree := by
    let Rf := N.roots.toFinset
    have hsum : Sfin.ncard = ∑ u₀ ∈ Rf, N.rootMultiplicity u₀ := by
      have : Sfin = ⋃ u₀ ∈ Rf,
          (fun v => (u₀, v)) '' {v : ℂ | v ^ 2 = u₀ ^ 6 - 1 ∧ F.eval u₀ + v * G.eval u₀ = 0} :=
        hSfin_eq
      rw [this]
      let fib : ℂ → Set (ℂ × ℂ) := fun u₀ =>
        (fun v => (u₀, v)) '' {v : ℂ | v ^ 2 = u₀ ^ 6 - 1 ∧ F.eval u₀ + v * G.eval u₀ = 0}
      have hbi : ∀ T : Finset ℂ, (⋃ u₀ ∈ T, fib u₀).ncard = ∑ u₀ ∈ T, N.rootMultiplicity u₀ := by
        intro T; induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          have hdis : Disjoint (fib a) (⋃ u₀ ∈ T, fib u₀) :=
            Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ h2 => by
              simp only [Set.mem_iUnion, fib, Set.mem_image] at h2
              obtain ⟨b, hb, _, _, h2'⟩ := h2
              have hab : a = b := congr_arg Prod.fst (h1.trans h2'.symm); exact ha (hab ▸ hb)
          have hTf : (⋃ u₀ ∈ T, fib u₀).Finite := T.finite_toSet.biUnion fun u₀ _ => (hfib_fin u₀).image _
          rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdis ((hfib_fin a).image _) hTf,
            Finset.sum_insert ha, ih, Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hfin_mult]
      exact hbi Rf
    rw [hsum]
    have hsp := IsAlgClosed.splits N
    rw [hsp.natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq N.roots]
    exact Finset.sum_congr rfl fun u₀ _ => (count_roots N).symm
  have hSinf_fin : Sinf.Finite :=
    ({1, -1} : Set ℂ).toFinite.subset fun w ⟨hw, _⟩ =>
      sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hw)
  have hpart : CSet m ∩ hyperplane 29 ℓ = mkFin '' Sfin ∪ mkInf '' Sinf := by
    ext p; constructor
    · rintro ⟨hpC, hpH⟩
      obtain ⟨x, hs, hne, rfl⟩ := (mem_CSet_iff m p).mp hpC
      by_cases h3 : x 3 ≠ 0
      · left
        let xn := projNorm 3 x
        have hxn : IsSigmaVec xn := isSigmaVec_projNorm _ hs
        have hxn3 : xn 3 = 1 := div_self h3
        obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 hxn3).mp hxn
        have hxeq : x = x 3 • sigVec (xn 2) (xn 4) := by
          ext a; have hxa : xn a = sigVec (xn 2) (xn 4) a := by fin_cases a <;> simp [sigVec, g0, g1, hxn3]
          rw [Pi.smul_apply, smul_eq_mul, ← hxa]; simp only [xn, projNorm, mul_div_cancel₀ _ h3]
        have hpeq : Projectivization.mk ℂ (cVec m x) (cVec_ne_zero m hs hne) =
            Projectivization.mk ℂ (cVec m (sigVec (xn 2) (xn 4)))
              (cVec_ne_zero m (isSigmaVec_sigVec g4) (sigVec_ne_zero _ _)) :=
          projMk_eq_of_smul _ _ (pow_ne_zero (4 ^ m + 1) h3) (by conv_lhs => rw [hxeq]; rw [cVec_smul])
        have hℓ0 : ℓ (cVec m (sigVec (xn 2) (xn 4))) = 0 := (hmem_hyp _).mp (hpeq ▸ hpH)
        exact ⟨(xn 2, xn 4), ⟨g4, by rw [← hℓ0, ← hfin_ev _ _ g4]; rfl⟩,
          by simp [mkFin, dif_pos g4, hpeq]⟩
      · push Not at h3; right
        obtain ⟨h0, h1, h2, h4⟩ := isSigmaVec_x3_zero hs hne h3
        let w := x 4 / x 0
        have hw1 : w ^ 2 = 1 := by rcases h4 with he | he <;> simp [w, he, div_self h0, neg_div]
        have hxeq : x = x 0 • sigInfVec 0 w := by ext a; fin_cases a <;> simp [sigInfVec, h1, h2, h3, w, mul_div_cancel₀ _ h0]
        have hpeq : Projectivization.mk ℂ (cVec m x) (cVec_ne_zero m hs hne) =
            Projectivization.mk ℂ (cVec m (sigInfVec 0 w))
              (cVec_ne_zero m (isSigmaVec_sigInfVec (by simpa using hw1)) (sigInfVec_ne_zero 0 w)) :=
          projMk_eq_of_smul _ _ (pow_ne_zero (4 ^ m + 1) h0) (by conv_lhs => rw [hxeq]; rw [cVec_smul])
        have hℓ0 : ℓ (cVec m (sigInfVec 0 w)) = 0 := (hmem_hyp _).mp (hpeq ▸ hpH)
        exact ⟨w, ⟨hw1, by rw [hinf_ev 0 w (by simpa using hw1), hℓ0]⟩, by dsimp only [mkInf]; rw [dif_pos hw1, hpeq]⟩
    · rintro (⟨⟨u, v⟩, ⟨huv, hz⟩, rfl⟩ | ⟨w, ⟨hw1, hz⟩, rfl⟩)
      · simp only [mkFin, dif_pos huv]
        exact ⟨(mem_CSet_mk m _).mpr (isCVec_cVec m (isSigmaVec_sigVec huv)),
          (hmem_hyp _).mpr (by rw [← hfin_ev u v huv]; exact hz)⟩
      · simp only [mkInf, dif_pos hw1]
        exact ⟨(mem_CSet_mk m _).mpr (isCVec_cVec m (isSigmaVec_sigInfVec (by simpa using hw1))),
          (hmem_hyp _).mpr (by rw [← hinf_ev 0 w (by simpa using hw1)]; exact hz)⟩
  have hproj_x : ∀ {x₁ x₂ : Fin 5 → ℂ} (h1 : IsSigmaVec x₁) (h2 : IsSigmaVec x₂)
      (hn1 : x₁ ≠ 0) (hn2 : x₂ ≠ 0),
      Projectivization.mk ℂ (cVec m x₁) (cVec_ne_zero m h1 hn1) =
      Projectivization.mk ℂ (cVec m x₂) (cVec_ne_zero m h2 hn2) →
      ∃ c : ℂ, c ≠ 0 ∧ x₂ = c • x₁ := by
    intro x₁ x₂ h1 h2 hn1 hn2 heq
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq
    obtain ⟨b₁, hb₁⟩ := Function.ne_iff.mp (emVec_ne_zero m h1 hn1)
    obtain ⟨b₂, hb₂⟩ := Function.ne_iff.mp (emVec_ne_zero m h2 hn2)
    have hden' : (u : ℂ) * emVec m x₂ b₂ ≠ 0 := mul_ne_zero u.ne_zero hb₂
    have hrel' : ∀ a, x₂ a = (emVec m x₁ b₂ / ((u : ℂ) * emVec m x₂ b₂)) * x₁ a := by
      intro a
      have := congr_fun hu (sIdx a b₂ 0)
      simp only [cVec, segreVec_sIdx, Pi.smul_apply, Units.smul_def, smul_eq_mul,
        Matrix.cons_val_zero, mul_one] at this
      rw [div_mul_eq_mul_div, eq_div_iff hden']; linear_combination this
    let c := emVec m x₁ b₂ / ((u : ℂ) * emVec m x₂ b₂)
    have hxeq : x₂ = c • x₁ := funext hrel'
    exact ⟨c, fun hc => hn2 (by simp [hxeq, hc]), hxeq⟩
  have hinj_fin : Set.InjOn mkFin Sfin := by
    rintro ⟨u₁, v₁⟩ ⟨h1, _⟩ ⟨u₂, v₂⟩ ⟨h2, _⟩ heq
    simp only [mkFin, dif_pos h1, dif_pos h2] at heq
    obtain ⟨c, _, hc⟩ := hproj_x (isSigmaVec_sigVec h1) (isSigmaVec_sigVec h2)
      (sigVec_ne_zero _ _) (sigVec_ne_zero _ _) heq
    have hc1 : c = 1 := by simpa [sigVec] using (congr_fun hc 3).symm
    rw [hc1, one_smul] at hc
    exact Prod.ext (by simpa [sigVec] using (congr_fun hc 2).symm)
      (by simpa [sigVec] using (congr_fun hc 4).symm)
  have hinj_inf : Set.InjOn mkInf Sinf := by
    intro w₁ ⟨h1, _⟩ w₂ ⟨h2, _⟩ heq
    simp only [mkInf, dif_pos h1, dif_pos h2] at heq
    obtain ⟨c, _, hc⟩ := hproj_x (isSigmaVec_sigInfVec (by simpa using h1))
      (isSigmaVec_sigInfVec (by simpa using h2)) (sigInfVec_ne_zero _ _) (sigInfVec_ne_zero _ _) heq
    have hc1 : c = 1 := by simpa [sigInfVec] using (congr_fun hc 0).symm
    rw [hc1, one_smul] at hc
    simpa [sigInfVec] using (congr_fun hc 4).symm
  have hdisj : Disjoint (mkFin '' Sfin) (mkInf '' Sinf) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨u, v⟩, ⟨huv, _⟩, rfl⟩ ⟨w, ⟨hw1, _⟩, heq⟩
    simp only [mkFin, dif_pos huv, mkInf, dif_pos hw1] at heq
    obtain ⟨c, hcne, hc⟩ := hproj_x (isSigmaVec_sigInfVec (by simpa using hw1))
      (isSigmaVec_sigVec huv) (sigInfVec_ne_zero _ _) (sigVec_ne_zero _ _) heq
    have := congr_fun hc 3; simp [sigVec, sigInfVec] at this
  rw [hpart, Set.ncard_union_eq hdisj (hSfin_fin.image _) (hSinf_fin.image _),
    hinj_fin.ncard_image, hinj_inf.ncard_image,
    hSfin_card, ← hinf_mult, Nat.add_sub_of_le hNdeg, h2D]

/-- Existence of a hyperplane in `ℂP²⁹` meeting `C_m` transversely. -/
lemma cSet_exists_transverse (m : ℕ) : ∃ ℓ, IsTransverseHyperplane 29 (CSet m) ℓ := by
  classical
  -- Choose λ ∈ ℂ \ {0, 1, -1} avoiding all u^3 where emVec m (sigVec u v) 0 = 2 * emVec m (sigVec u v) 2
  let rE : HRing := hSub (emHRing m 0) (hSmul 2 (emHRing m 2))
  let NE : ℂ[X] := hNorm rE
  have hNE_ne : NE ≠ 0 := by
    intro h0
    have := congr_arg (eval 0) h0
    obtain ⟨c, hc, hram⟩ := iterDup_ram m (v := Complex.I) (by simp)
    have hev : ∀ s, hEval (emHRing m s) 0 Complex.I = c * (![0, (-1) ^ m * Complex.I, 1] : Fin 3 → ℂ) s := by
      intro s
      rw [(emHRing_spec m).2 0 Complex.I (by simp) s]
      have : piVec (sigVec 0 Complex.I) = ![0, Complex.I, 1] := by
        ext k; fin_cases k <;> simp [piVec, sigVec]
      rw [emVec, this, hram]; rfl
    obtain ⟨cM, hcM, hramM⟩ := iterDup_ram m (v := -Complex.I) (by simp)
    have hevM : ∀ s, hEval (emHRing m s) 0 (-Complex.I) =
        cM * (![0, (-1) ^ m * (-Complex.I), 1] : Fin 3 → ℂ) s := by
      intro s
      rw [(emHRing_spec m).2 0 (-Complex.I) (by simp) s]
      have : piVec (sigVec 0 (-Complex.I)) = ![0, -Complex.I, 1] := by
        ext k; fin_cases k <;> simp [piVec, sigVec]
      rw [emVec, this, hramM]; rfl
    have hr1 : hEval rE 0 Complex.I = -2 * c := by
      rw [hEval_sub, hEval_smul, hev 0, hev 2]; simp
    have hr2 : hEval rE 0 (-Complex.I) = -2 * cM := by
      rw [hEval_sub, hEval_smul, hevM 0, hevM 2]; simp
    have hfac : NE.eval 0 = hEval rE 0 Complex.I * hEval rE 0 (-Complex.I) := by
      simp only [NE, hNorm, hEval, eval_sub, eval_pow, eval_mul, eval_X, eval_one,
        show (0 : ℂ) ^ 6 - 1 = Complex.I ^ 2 by simp]; ring
    rw [eval_zero] at this
    rw [hfac, hr1, hr2] at this
    have hprod_ne : (-2 * c) * (-2 * cM) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc) (mul_ne_zero (by norm_num) hcM)
    exact hprod_ne this
  let bad : Finset ℂ := {0, 1, -1} ∪ NE.roots.toFinset.image (fun u : ℂ => u ^ 3)
  obtain ⟨lam, hlam⟩ := (bad : Set ℂ).toFinite.exists_notMem
  simp only [bad, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Multiset.mem_toFinset, mem_roots hNE_ne, IsRoot, not_or, not_exists,
    not_and] at hlam
  rcases hlam with ⟨⟨hlam0, hlam1, hlamm1⟩, hlam_disj⟩
  -- ℓ(Z) = Z(0,0,0) - 2 Z(0,2,0) - lam Z(3,0,0) + 2 lam Z(3,2,0)
  let ℓ : (Fin 30 → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.proj (sIdx 0 0 0) - (2 : ℂ) • LinearMap.proj (sIdx 0 2 0) -
      lam • LinearMap.proj (sIdx 3 0 0) + (2 * lam) • LinearMap.proj (sIdx 3 2 0)
  have hℓ_cVec : ∀ x : Fin 5 → ℂ,
      ℓ (cVec m x) = (x 0 - lam * x 3) * (emVec m x 0 - 2 * emVec m x 2) := by
    intro x
    simp only [ℓ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, cVec, segreVec_sIdx, Matrix.cons_val_zero]
    ring
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0
    have := congr_arg (fun L : (Fin 30 → ℂ) →ₗ[ℂ] ℂ => L (Pi.single (sIdx 0 0 0) 1)) h0
    have h1 : sIdx 0 0 0 ≠ sIdx 0 2 0 := fun h => by have := congr_arg Fin.val (sIdx_inj h).2.1; norm_num at this
    have h2 : sIdx 0 0 0 ≠ sIdx 3 0 0 := fun h => by have := congr_arg Fin.val (sIdx_inj h).1; norm_num at this
    have h3 : sIdx 0 0 0 ≠ sIdx 3 2 0 := fun h => by have := congr_arg Fin.val (sIdx_inj h).1; norm_num at this
    simp [ℓ, Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h2.symm, Pi.single_eq_of_ne h3.symm] at this
  refine ⟨ℓ, hℓ_ne, fun p ⟨hpC, hpH⟩ => ?_⟩
  obtain ⟨x, hs, hne, rfl⟩ := (mem_CSet_iff m p).mp hpC
  obtain ⟨a, ha⟩ : ∃ a : Bool, x (sigChart a) ≠ 0 :=
    (isSigmaVec_cover hs hne).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  let xn := projNorm (sigChart a) x
  have hxn : IsSigmaVec xn := isSigmaVec_projNorm _ hs
  have hxn1 : xn (sigChart a) = 1 := div_self ha
  have hxnne : xn ≠ 0 := fun h0 => by simp [h0] at hxn1
  have hpeq : Projectivization.mk ℂ (cVec m x) (cVec_ne_zero m hs hne) =
      Projectivization.mk ℂ (cVec m xn) (cVec_ne_zero m hxn hxnne) := by
    have hsm : x = x (sigChart a) • xn := by ext r; simp [xn, projNorm, mul_div_cancel₀ _ ha]
    exact projMk_eq_of_smul _ _ (pow_ne_zero (4 ^ m + 1) ha) (by conv_lhs => rw [hsm]; rw [cVec_smul])
  rw [hpeq] at hpH ⊢
  have hℓ0 : ℓ (cVec m xn) = 0 := by
    obtain ⟨u, hu⟩ := rep_eq_unit_smul (cVec_ne_zero m hxn hxnne)
    have : ℓ ((u : ℂ) • cVec m xn) = 0 := hu ▸ hpH
    rw [map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left u.ne_zero
  have hder_ne : ∀ γ : ℂ → Fin 5 → ℂ, γ 0 = xn → HasDerivAt γ (sigVF a xn) 0 →
      deriv (fun τ => ℓ (cVec m (γ τ))) 0 ≠ 0 := by
    intro γ hγ0 hγd
    have hf1 : HasDerivAt (fun τ => γ τ 0 - lam * γ τ 3)
        (sigVF a xn 0 - lam * sigVF a xn 3) 0 :=
      ((hasDerivAt_pi.mp hγd) 0).sub (((hasDerivAt_pi.mp hγd) 3).const_mul lam)
    have hfdE : HasFDerivAt (emVec m) (fderiv ℂ (emVec m) xn) (γ 0) := by
      rw [hγ0]; exact (differentiable_emVec m).differentiableAt.hasFDerivAt
    have hdE : HasDerivAt (fun τ => emVec m (γ τ)) (fderiv ℂ (emVec m) xn (sigVF a xn)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hfdE hγd
    have hf2 : HasDerivAt (fun τ => emVec m (γ τ) 0 - 2 * emVec m (γ τ) 2)
        (fderiv ℂ (emVec m) xn (sigVF a xn) 0 - 2 * fderiv ℂ (emVec m) xn (sigVF a xn) 2) 0 :=
      ((hasDerivAt_pi.mp hdE) 0).sub (((hasDerivAt_pi.mp hdE) 2).const_mul 2)
    have hprod_d : HasDerivAt (fun τ => ℓ (cVec m (γ τ)))
        ((sigVF a xn 0 - lam * sigVF a xn 3) * (emVec m xn 0 - 2 * emVec m xn 2) +
          (xn 0 - lam * xn 3) *
            (fderiv ℂ (emVec m) xn (sigVF a xn) 0 - 2 * fderiv ℂ (emVec m) xn (sigVF a xn) 2)) 0 := by
      simp_rw [hℓ_cVec]
      exact (hf1.mul hf2).congr_deriv (by simp [hγ0])
    rw [hprod_d.deriv]
    have hfac0 := hℓ_cVec xn ▸ hℓ0
    -- Factor 1 and Factor 2 never vanish simultaneously
    have hnot_both : ¬ (xn 0 - lam * xn 3 = 0 ∧ emVec m xn 0 - 2 * emVec m xn 2 = 0) := by
      rintro ⟨hz1, hz2⟩
      have hx3ne : xn 3 ≠ 0 := by
        intro h3; simp [h3] at hz1; exact (isSigmaVec_x3_zero hxn hxnne h3).1 hz1
      have ha_f : a = false := by
        cases ha' : a
        · rfl
        · have hx0 : xn 0 = 1 := by simpa [sigChart, ha'] using hxn1
          obtain ⟨g2, g3, g4⟩ := (isSigmaVec_chart0 hx0).mp hxn
          have htne : xn 1 ≠ 0 := fun h0 => hx3ne (by simp [g3, h0])
          let u := (xn 1)⁻¹; let v := xn 4 / (xn 1) ^ 3
          have huv : v ^ 2 = u ^ 6 - 1 := by simp only [u, v, div_pow, g4]; field_simp [htne]
          have hsig : sigVec u v = (xn 3)⁻¹ • xn := by
            ext r; fin_cases r <;> simp [sigVec, u, v, hx0, g2, g3] <;> field_simp [htne]
          have hu3 : u ^ 3 = lam := by
            have h13 : (xn 1) ^ 3 = xn 3 := g3.symm; simp only [u, inv_pow, h13]
            have : lam * xn 3 = 1 := by rw [hx0] at hz1; linear_combination -hz1
            apply mul_left_cancel₀ hx3ne; rw [mul_inv_cancel₀ hx3ne]; linear_combination -this
          have hr0 : hEval rE u v = 0 := by
            rw [hEval_sub, hEval_smul, (emHRing_spec m).2 u v huv 0, (emHRing_spec m).2 u v huv 2,
              hsig, emVec_smul]
            simp only [Pi.smul_apply, smul_eq_mul]
            linear_combination (xn 3)⁻¹ ^ (4 ^ m) * hz2
          have hNE0 : NE.eval u = 0 := by
            have : NE.eval u = hEval rE u v * hEval rE u (-v) := by
              simp only [NE, hNorm, hEval, eval_sub, eval_pow, eval_mul, eval_X, eval_one, ← huv]; ring
            simp [this, hr0]
          exact absurd hu3 (hlam_disj u hNE0)
      subst ha_f
      obtain ⟨g0, _, g4⟩ := (isSigmaVec_chart3 hxn1).mp hxn
      have hu3 : xn 2 ^ 3 = lam := by
        rw [g0, show xn 3 = 1 from hxn1] at hz1; linear_combination hz1
      have hr0 : hEval rE (xn 2) (xn 4) = 0 := by
        have hxeq : sigVec (xn 2) (xn 4) = xn := by
          obtain ⟨_, g1, _⟩ := (isSigmaVec_chart3 hxn1).mp hxn
          ext r; fin_cases r <;> simp [sigVec, g0, g1, show xn 3 = 1 from hxn1]
        rw [hEval_sub, hEval_smul, (emHRing_spec m).2 _ _ g4 0, (emHRing_spec m).2 _ _ g4 2, hxeq]
        exact hz2
      have hNE0 : NE.eval (xn 2) = 0 := by
        have : NE.eval (xn 2) = hEval rE (xn 2) (xn 4) * hEval rE (xn 2) (-xn 4) := by
          simp only [NE, hNorm, hEval, eval_sub, eval_pow, eval_mul, eval_X, eval_one, ← g4]; ring
        simp [this, hr0]
      exact hlam_disj (xn 2) hNE0 hu3
    rcases mul_eq_zero.mp hfac0 with hz1 | hz2
    · have hz2 : emVec m xn 0 - 2 * emVec m xn 2 ≠ 0 := fun h => hnot_both ⟨hz1, h⟩
      rw [hz1, zero_mul, add_zero]
      refine mul_ne_zero ?_ hz2
      cases a
      · obtain ⟨g0, _, g4⟩ := (isSigmaVec_chart3 hxn1).mp hxn
        have hu3 : xn 2 ^ 3 = lam := by
          rw [g0, show xn 3 = 1 from hxn1] at hz1; linear_combination hz1
        have hune : xn 2 ≠ 0 := fun h0 => hlam0 (by simp [← hu3, h0])
        have hvne : xn 4 ≠ 0 := by
          intro h0
          have : lam ^ 2 = 1 := by
            rw [← hu3, show (xn 2 ^ 3) ^ 2 = xn 2 ^ 6 by ring]
            simp [h0] at g4; linear_combination -g4
          exact (sq_eq_one_iff.mp this).elim hlam1 hlamm1
        simp only [sigVF, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val,
          mul_zero, sub_zero]
        exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hune)) hvne)
      · obtain ⟨_, g3, g4⟩ := (isSigmaVec_chart0 hxn1).mp hxn
        have hlt3 : lam * xn 1 ^ 3 = 1 := by
          rw [show xn 0 = 1 from hxn1, g3] at hz1; linear_combination -hz1
        have htne : xn 1 ≠ 0 := fun h0 => by simp [h0] at hlt3
        have hwne : xn 4 ≠ 0 := by
          intro h0
          have ht6 : xn 1 ^ 6 = 1 := by simp [h0] at g4; linear_combination g4
          have : lam ^ 2 = 1 := by
            have := congr_arg (· ^ 2) hlt3
            simp only [mul_pow, show (xn 1 ^ 3) ^ 2 = xn 1 ^ 6 by ring, ht6, mul_one, one_pow] at this
            exact this
          exact (sq_eq_one_iff.mp this).elim hlam1 hlamm1
        simp only [sigVF, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val,
          mul_zero, zero_sub]
        have : -((lam * ((1 / 2 : ℂ) * (-3 * xn 1 ^ 2 * xn 4)))) =
            (3 / 2 : ℂ) * lam * xn 1 ^ 2 * xn 4 := by ring
        rw [this]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam0) (pow_ne_zero 2 htne)) hwne
    · have hz1 : xn 0 - lam * xn 3 ≠ 0 := fun h => hnot_both ⟨h, hz2⟩
      rw [hz2, mul_zero, zero_add]
      refine mul_ne_zero hz1 ?_
      -- sigFactor a xn ≠ 0 because at ramification (0, ±I), emVec 0 - 2 emVec 2 ≠ 0!
      have hsf_ne : sigFactor a xn ≠ 0 := by
        cases a
        · simp only [sigFactor]; intro hu0
          obtain ⟨g0, g1, g4⟩ := (isSigmaVec_chart3 hxn1).mp hxn
          have hv2 : xn 4 ^ 2 = -1 := by simpa [hu0] using g4
          have hpv : piVec xn = ![0, xn 4, 1] := by
            ext s; fin_cases s <;> simp [piVec, g1, hu0, show xn 3 = 1 from hxn1]
          obtain ⟨c, hc, hram⟩ := iterDup_ram m hv2
          rw [emVec, hpv, hram] at hz2
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val,
            mul_zero, mul_one, zero_sub] at hz2
          exact mul_ne_zero (by norm_num) hc (neg_eq_zero.mp hz2)
        · simp [sigFactor]
      set y := emVec m xn
      have hy : IsEllVec y := emVec_ell m hxn
      have hyne : y ≠ 0 := emVec_ne_zero m hxn hxnne
      by_cases hy2 : y 2 ≠ 0
      · have hvf := emVec_vf m a false hxn hxn1 hy2
        have h0 := congr_fun hvf 0
        simp only [projDNorm, ellChart, Pi.smul_apply, smul_eq_mul, ellVF, projNorm,
          Matrix.cons_val_zero] at h0
        have hy0 : y 0 = 2 * y 2 := by linear_combination hz2
        have hy1_ne : y 1 ≠ 0 := by
          intro h1; simp only [IsEllVec, hy0, h1] at hy
          have : (-7 : ℂ) * y 2 ^ 3 = 0 := by linear_combination hy
          exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hy2) this
        set dy := fderiv ℂ (emVec m) xn (sigVF a xn)
        have hdiff : dy 0 - 2 * dy 2 = (2 : ℂ) ^ m * sigFactor a xn * y 1 := by
          have hy0' : emVec m xn 0 = 2 * emVec m xn 2 := hy0
          rw [div_eq_iff (pow_ne_zero 2 hy2), hy0'] at h0
          apply mul_right_cancel₀ hy2
          have : (2 : ℂ) ^ m * sigFactor a xn * (y 1 / y 2) * y 2 ^ 2 =
              (2 : ℂ) ^ m * sigFactor a xn * y 1 * y 2 := by field_simp [hy2]
          rw [this] at h0; linear_combination h0
        rw [hdiff]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero m two_ne_zero) hsf_ne) hy1_ne
      · push Not at hy2
        obtain ⟨hy0, hy1⟩ := isEllVec_y2_zero hy hyne hy2
        have hvf := emVec_vf m a true hxn hxn1 hy1
        have h0 := congr_fun hvf 0
        have h2 := congr_fun hvf 2
        simp only [projDNorm, ellChart, Pi.smul_apply, smul_eq_mul, ellVF, projNorm,
          Matrix.cons_val_zero, Matrix.cons_val
          ] at h0 h2
        set dy := fderiv ℂ (emVec m) xn (sigVF a xn)
        have hdy0 : dy 0 = (2 : ℂ) ^ m * sigFactor a xn * (-(1 / 2 : ℂ)) * y 1 := by
          rw [div_eq_iff (pow_ne_zero 2 hy1)] at h0
          have h0' : dy 0 * y 1 = 2 ^ m * sigFactor a xn * -(1 / 2) * y 1 ^ 2 := by
            have := h0; simp only [y, dy, hy0, hy2] at this ⊢; linear_combination this
          apply mul_right_cancel₀ hy1; linear_combination h0'
        have hdy2 : dy 2 = 0 := by
          rw [div_eq_iff (pow_ne_zero 2 hy1)] at h2
          have h2' : dy 2 * y 1 = 0 := by
            have := h2; simp only [y, dy, hy0, hy2] at this ⊢; linear_combination this
          exact (mul_eq_zero.mp h2').resolve_right hy1
        rw [hdy0, hdy2, mul_zero, sub_zero]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m two_ne_zero) hsf_ne)
          (by norm_num)) hy1
  refine (transverse_iff_curve m a hxn hxn1 hℓ0).mpr ⟨hder_ne, ?_⟩
  obtain ⟨γ₀, h0, hd, hev⟩ := sigma_vf_curve a hxn hxn1
  exact ⟨γ₀, h0, hd, hev, hder_ne γ₀ h0 hd⟩

lemma hasProjectiveDegree_CSet (m : ℕ) : HasProjectiveDegree 29 (CSet m) (6 + 6 * 4 ^ m) :=
  ⟨cSet_exists_transverse m, fun _ htr => cSet_degree_count m htr⟩

end Degree

/-! ### Section 8. Main disproof of MathOverflow 484057 -/

theorem disproof_main :
    ¬ (∀ (N d : ℕ) (X : Set (ProjSpace N)),
        IsSmoothProjVariety N d X →
        ∀ (F : HolomorphicCurveFoliation N d X) (g : ℕ),
          1 < g →
          ∃ R : ℝ, ∀ (C : Set (ProjSpace N)) (k : ℕ),
            IsSmoothProjVariety N 1 C →
            HasGenus N C g →
            F.IsSmoothLeaf C →
            HasProjectiveDegree N C k →
            (k : ℝ) ≤ R) := by
  intro hmain
  obtain ⟨R, hR⟩ := hmain 29 3 XSet isSmoothProjVariety_XSet folX 2 (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt R
  have hle := hR (CSet m) (6 + 6 * 4 ^ m) (isSmoothProjVariety_CSet m)
    (hasGenus_CSet m) (isSmoothLeaf_CSet m) (hasProjectiveDegree_CSet m)
  have hpow : m ≤ 4 ^ m := Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
  have hgt : (m : ℝ) < ((6 + 6 * 4 ^ m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m < 6 + 6 * 4 ^ m)
  linarith

end MO484057Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484057.main) :=
  MO484057Proof.disproof_main
