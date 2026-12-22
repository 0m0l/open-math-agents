import OMAStatements.S_mo_335867
import Mathlib.Data.Nat.Pairing

/-!
Crux: test two atomic quadratures with the same weights on opposite ends of
each within-cell difference. Conversely compare any quadrature with one fixed
representative per cell. The errors lie in a *single* small convex hull, so
taking the limit needs completeness but no local convexity.
-/

open Filter MeasureTheory Set Topology OMA.S_mo_335867
noncomputable section
namespace TVSQuadrature

variable {X E : Type} [MeasurableSpace X] [AddCommGroup E] [Module ℝ E]

private lemma exists_rule (μ : Law X) (p : SimpleFunc X ℕ) : ∃ q, Matches μ p q := by
  classical
  have : IsProbabilityMeasure μ.val := μ.property
  have h : ∀ i : p.range, ∃ x, p x = i.val :=
    fun i => SimpleFunc.mem_range.mp i.property
  choose x hx using h
  let w := fun k : ℕ => μ.val (p ⁻¹' {k})
  have hf : ∀ k, w k ≠ ⊤ := fun k => measure_ne_top _ _
  have ht : ∑ i : p.range, (w i.val).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => hf i.val)]
    change (∑ i ∈ p.range.attach, w i.val).toReal = _
    rw [Finset.sum_attach p.range w]
    simp [w, p.sum_range_measure_preimage_singleton, measure_univ]
  refine ⟨⟨p.range, inferInstance, fun i => (w i.val).toReal, x,
    fun _ => ENNReal.toReal_nonneg, ht⟩, ?_⟩
  intro s
  change (∑ i ∈ p.range.attach, s.indicator (fun _ => ENNReal.ofReal (w i.val).toReal)
    (p (x i))) = _
  simp only [hx, ENNReal.ofReal_toReal (hf _)]
  rw [Finset.sum_attach p.range (fun k => s.indicator (fun _ => w k) k)]
  simp only [Set.indicator]
  rw [← Finset.sum_filter, show (∑ k ∈ p.range with k ∈ s, w k) = _ from
    p.sum_measure_preimage_singleton (μ := μ) (p.range.filter (· ∈ s))]
  congr 1
  ext a
  simp

private def rules (μ : Law X) : Filter (Rule X) :=
  ⨅ p : SimpleFunc X ℕ, 𝓟 {q | Matches μ p q}

private lemma basis (μ : Law X) :
    (rules μ).HasBasis (fun _ => True) (fun p : SimpleFunc X ℕ => {q | Matches μ p q}) := by
  classical
  have : Nonempty (SimpleFunc X ℕ) := ⟨SimpleFunc.const X 0⟩
  apply hasBasis_iInf_principal
  intro p r
  let u := (p.pair r).map (fun z => Nat.pair z.1 z.2)
  refine ⟨u, ?_, ?_⟩
  · intro q h s
    have H := h ((fun k => (Nat.unpair k).1) ⁻¹' s)
    simpa [u, Set.indicator, Set.preimage, Function.comp_def] using H
  · intro q h s
    have H := h ((fun k => (Nat.unpair k).2) ⁻¹' s)
    simpa [u, Set.indicator, Set.preimage, Function.comp_def] using H

private lemma exact_simple {μ : Law X} {p : SimpleFunc X ℕ} {q : Rule X}
    (h : Matches μ p q) (g : ℕ → E) :
    sample (g ∘ p) q = ∑ k ∈ p.range, μ.val.real (p ⁻¹' {k}) • g k := by
  classical
  unfold sample
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => p (q.node i))
    (t := p.range) (fun i _ => p.mem_range_self (q.node i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : (∑ i : q.ι with p (q.node i) = k, q.w i) = μ.val.real (p ⁻¹' {k}) := by
    have H := h {k}
    simp only [Set.indicator, Set.mem_singleton_iff, ← Finset.sum_filter] at H
    rw [measureReal_def, ← H, ENNReal.toReal_sum (by simp)]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.toReal_ofReal (q.pos i)).symm
  rw [← hw, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => by rw [Function.comp_apply, (Finset.mem_filter.mp hi).2]

variable [UniformSpace E] [IsUniformAddGroup E]

omit [Module ℝ E] in
private lemma shrink {U : Set E} (h : U ∈ 𝓝 (0 : E)) :
    ∃ V ∈ 𝓝 (0 : E), ∀ a ∈ V, ∀ b ∈ V, a - b ∈ U := by
  have H : Tendsto (fun z : E × E => z.1 - z.2) (𝓝 (0 : E) ×ˢ 𝓝 (0 : E)) (𝓝 0) := by
    simpa using (tendsto_fst (f := 𝓝 (0 : E)) (g := 𝓝 (0 : E))).sub tendsto_snd
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (H h)
  exact ⟨A ∩ B, inter_mem hA hB, fun a ha b hb => hAB (a := (a,b)) ⟨ha.1, hb.2⟩⟩

private lemma osc {f : X → E} (hf : Controlled f) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ p : SimpleFunc X ℕ, ∀ (μ : Law X) q r, Matches μ p q → Matches μ p r →
      sample f q - sample f r ∈ U := by
  classical
  obtain ⟨V, hV, hsub⟩ := shrink hU
  obtain ⟨p, hp⟩ := hf V hV
  refine ⟨p, fun μ q r hq hr => ?_⟩
  let g : ℕ → E := fun k => if h : ∃ x, p x = k then f h.choose else 0
  have aux (a : Rule X) : sample f a - sample (g ∘ p) a ∈ V := by
    apply hp
    refine mem_convexHull_of_exists_fintype a.w (fun i => f (a.node i) - g (p (a.node i)))
      a.pos a.total (fun i => ?_) ?_
    · have h : ∃ x, p x = p (a.node i) := ⟨_, rfl⟩
      exact ⟨_, h.choose, h.choose_spec.symm, by simp only [g, dif_pos h]⟩
    · simp [sample, smul_sub, Finset.sum_sub_distrib]
  have H := hsub _ (aux q) _ (aux r)
  rwa [exact_simple hq, exact_simple hr, sub_sub_sub_cancel_right] at H

private lemma calibrated (μ : Law X) (p : SimpleFunc X ℕ) :
    ∀ᶠ q in rules μ, Matches μ p q :=
  (basis μ).mem_iff.mpr ⟨p, trivial, Subset.rfl⟩

private lemma proper (μ : Law X) : (rules μ).NeBot :=
  (basis μ).neBot_iff.mpr (fun {p} _ => exists_rule μ p)

private lemma converges {f : X → E} {I : Law X → E} (hI : HasIntegral f I) (μ : Law X) :
    Tendsto (sample f) (rules μ) (𝓝 (I μ)) := by
  have H : Tendsto (fun q => sample f q - I μ) (rules μ) (𝓝 0) := by
    refine tendsto_iff_forall_eventually_mem.mpr fun U hU => ?_
    obtain ⟨p, hp⟩ := hI U hU
    exact (calibrated μ p).mono (fun q hq => hp μ q hq)
  simpa using H.add (tendsto_const_nhds (x := I μ))

private lemma construct [CompleteSpace E] [T2Space E] {f : X → E} (hf : Controlled f) :
    ∃! I, HasIntegral f I := by
  have aux (μ : Law X) : ∃ y, Tendsto (sample f) (rules μ) (𝓝 y) := by
    apply CompleteSpace.complete
    refine (IsUniformAddGroup.cauchy_map_iff_tendsto _ _).mpr ⟨proper μ, ?_⟩
    refine tendsto_iff_forall_eventually_mem.mpr fun U hU => ?_
    obtain ⟨p, hp⟩ := osc hf hU
    exact ((calibrated μ p).prod_mk (calibrated μ p)).mono
      (fun z hz => hp μ z.1 z.2 hz.1 hz.2)
  choose I hI using aux
  refine ⟨I, ?_, ?_⟩
  · intro U hU
    obtain ⟨V, hV, hclosed, hVU⟩ := exists_mem_nhds_isClosed_subset hU
    obtain ⟨p, hp⟩ := osc hf hV
    refine ⟨p, fun μ q hq => ?_⟩
    have := proper μ
    exact hVU (hclosed.mem_of_tendsto (tendsto_const_nhds.sub (hI μ))
      ((calibrated μ p).mono (fun r hr => hp μ q r hq hr)))
  · intro J hJ
    funext μ
    have := proper μ
    exact tendsto_nhds_unique (converges hJ μ) (hI μ)

private lemma necessary {f : X → E} {I : Law X → E} (hI : HasIntegral f I) :
    Controlled f := by
  classical
  intro U hU
  obtain ⟨V, hV, hsub⟩ := shrink hU
  obtain ⟨p, hp⟩ := hI V hV
  refine ⟨p, fun z hz => ?_⟩
  obtain ⟨ι, fin, w, v, hw, hw1, hv, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
  change ∀ i, ∃ x y, p x = p y ∧ f x - f y = v i at hv
  choose x y hxy hdiff using hv
  let m := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)
  have hm : IsProbabilityMeasure m := by
    constructor
    simp only [m, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hw1, ENNReal.ofReal_one]
  let μ : Law X := ⟨m, hm⟩
  let q : Rule X := ⟨ι, fin, w, x, hw, hw1⟩
  let r : Rule X := ⟨ι, fin, w, y, hw, hw1⟩
  have hq : Matches μ p q := by
    intro s
    change (∑ i, s.indicator (fun _ => ENNReal.ofReal (w i)) (p (x i))) = m _
    unfold m
    rw [Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ (p.measurableSet_preimage s)]
    by_cases h : p (x i) ∈ s <;> simp [h, Set.indicator]
  have hr : Matches μ p r := by
    intro s
    rw [← hq s]
    change (∑ i, s.indicator (fun _ => ENNReal.ofReal (w i)) (p (y i))) =
      ∑ i, s.indicator (fun _ => ENNReal.ofReal (w i)) (p (x i))
    simp only [hxy]
  have H := hsub _ (hp μ q hq) _ (hp μ r hr)
  rw [sub_sub_sub_cancel_right] at H
  simpa only [← hdiff, smul_sub, Finset.sum_sub_distrib] using
    (show (∑ i, w i • f (x i)) - (∑ i, w i • f (y i)) ∈ U from H)

private lemma linear [ContinuousSMul ℝ E] (f g : X → E) (I J : Law X → E)
    (a : ℝ) (hf : HasIntegral f I) (hg : HasIntegral g J) :
    HasIntegral (fun x => a • f x + g x) (fun μ => a • I μ + J μ) := by
  classical
  intro U hU
  have H : Tendsto (fun z : E × E => a • z.1 + z.2)
      (𝓝 (0 : E) ×ˢ 𝓝 (0 : E)) (𝓝 0) := by
    simpa using ((tendsto_fst (f := 𝓝 (0 : E)) (g := 𝓝 (0 : E))).const_smul a).add
      tendsto_snd
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (H hU)
  obtain ⟨p, hp⟩ := hf A hA
  obtain ⟨r, hr⟩ := hg B hB
  let u := (p.pair r).map (fun z => Nat.pair z.1 z.2)
  refine ⟨u, fun μ q hq => ?_⟩
  have h₁ : Matches μ p q := fun s => by
    simpa [u, Set.indicator, Set.preimage] using hq ((fun k => (Nat.unpair k).1) ⁻¹' s)
  have h₂ : Matches μ r q := fun s => by
    simpa [u, Set.indicator, Set.preimage] using hq ((fun k => (Nat.unpair k).2) ⁻¹' s)
  have hv : a • (sample f q - I μ) + (sample g q - J μ) ∈ U :=
    hAB (a := (sample f q - I μ, sample g q - J μ)) ⟨hp μ q h₁, hr μ q h₂⟩
  have eq : sample (fun x => a • f x + g x) q = a • sample f q + sample g q := by
    simp only [sample, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)
  rw [eq, add_sub_add_comm, ← smul_sub]
  exact hv

end TVSQuadrature
open TVSQuadrature

theorem OMA.solution : type_of% @OMA.S_mo_335867.main := by
  intro X E _ _ _ _ _ _ _ _
  refine ⟨fun f => ⟨construct, fun h => necessary h.exists.choose_spec⟩, ?_, linear⟩
  intro p g U hU
  refine ⟨p, fun μ q hq => ?_⟩
  rw [exact_simple hq, sub_self]
  exact mem_of_mem_nhds hU
