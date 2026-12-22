import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2

/-!
The variational argument for containing a thin existential projection in a
critical-value discriminant. The algebraic construction of the critical-value
polynomial is independent of this argument.
-/

open Set Filter Metric
open scoped Topology

namespace MaxwellCriticalValues

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]

/-- Compact energy sublevels and a lower bound by energy give a global minimum. -/
theorem exists_global_minimum (f E : Z → ℝ) (z₀ : Z)
    (hf : Continuous f) (hE : ∀ c, IsCompact {z | E z ≤ c})
    (hlower : ∀ z, E z ≤ f z) :
    ∃ z, ∀ w, f z ≤ f w := by
  obtain ⟨z, hz, hmin⟩ :=
    (hE (f z₀)).exists_isMinOn ⟨z₀, hlower z₀⟩ hf.continuousOn
  refine ⟨z, fun w ↦ ?_⟩
  by_cases hw : E w ≤ f z₀
  · exact hmin hw
  · exact (hmin (hlower z₀)).trans ((lt_of_not_ge hw).le.trans (hlower w))

/-- The minimum value varies continuously if a common energy bounds every slice. -/
theorem continuous_global_minimum {f : P × Z → ℝ} {E : Z → ℝ} {m : P → ℝ}
    (hf : Continuous f) (hE : ∀ c, IsCompact {z | E z ≤ c})
    (hlower : ∀ p z, E z ≤ f (p, z))
    (hmin : ∀ p, ∃ z, f (p, z) = m p ∧ ∀ w, m p ≤ f (p, w)) :
    Continuous m := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_order.2
  constructor
  · intro c hc
    let U : Set (P × Z) := {y | c < f y}
    have hU : IsOpen U := isOpen_lt continuous_const hf
    have hprod : ({p} : Set P) ×ˢ {z | E z ≤ c} ⊆ U := by
      obtain ⟨z, _, hleast⟩ := hmin p
      rintro ⟨p', w⟩ ⟨hp', _⟩
      have hp'' : p' = p := hp'
      subst p'
      exact hc.trans_le (hleast w)
    obtain ⟨u, v, huo, _, hpu, hsubv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton (hE c) hU hprod
    filter_upwards [huo.mem_nhds (hpu (mem_singleton p))] with p' hp'
    obtain ⟨w, hw, _⟩ := hmin p'
    by_contra! hle
    have hw' : w ∈ {z | E z ≤ c} := (hlower p' w).trans (hw.trans_le hle)
    have hlt : c < f (p', w) := huv ⟨hp', hsubv hw'⟩
    exact (not_lt_of_ge hle) (hw ▸ hlt)
  · intro c hc
    obtain ⟨z, hz, _⟩ := hmin p
    have hslice : Continuous (fun p' : P ↦ f (p', z)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    have hneigh : {p' : P | f (p', z) < c} ∈ 𝓝 p :=
      (isOpen_lt hslice continuous_const).mem_nhds (hz.trans_lt hc)
    filter_upwards [hneigh] with p' hp'
    obtain ⟨_, _, hleast⟩ := hmin p'
    exact (hleast z).trans_lt hp'

/-- Arbitrarily small values within one compact energy sublevel give a zero. -/
theorem exists_zero_of_forall_approximation {f E : Z → ℝ} {K : Set Z} {B δ : ℝ}
    (hδ : 0 < δ) (hf : Continuous f) (hnonneg : ∀ z, 0 ≤ f z)
    (hK : IsCompact (K ∩ {z | E z ≤ B}))
    (happrox : ∀ ε : ℝ, 0 < ε → ε < δ → ∃ z, z ∈ K ∧ E z ≤ B ∧ f z ≤ ε * B) :
    ∃ z ∈ K, E z ≤ B ∧ f z = 0 := by
  obtain ⟨z₀, hz₀, hz₀B, _⟩ := happrox (δ / 2) (by linarith) (by linarith)
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨z₀, hz₀, hz₀B⟩ hf.continuousOn
  refine ⟨z, hz.1, hz.2, le_antisymm ?_ (hnonneg z)⟩
  by_contra! hpos
  let ε : ℝ := min (δ / 2) (f z / (2 * (|B| + 1)))
  have hdenom : 0 < 2 * (|B| + 1) := by linarith [abs_nonneg B]
  have hε : 0 < ε := lt_min (by linarith) (div_pos hpos hdenom)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨w, hwK, hwB, hw⟩ := happrox ε hε hεδ
  have hsmall : ε * (2 * (|B| + 1)) ≤ f z :=
    (le_div_iff₀ hdenom).1 (min_le_right _ _)
  have hstrict : ε * B < ε * (2 * (|B| + 1)) :=
    mul_lt_mul_of_pos_left (by linarith [le_abs_self B, abs_nonneg B]) hε
  exact (not_lt_of_ge ((hmin ⟨hwK, hwB⟩).trans hw)) (hstrict.trans_le hsmall)

section Discriminant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A nonzero threshold at zero regularization would give an open set of
parameters admitting an exact zero. Thus every threshold vanishes at each
parameter of a projection with empty interior. -/
theorem critical_threshold_zero_of_thin_projection
    {F : V × Z → ℝ} {E : Z → ℝ} {A : V × ℝ → ℝ → ℝ}
    (hF : Continuous F) (hF₀ : ∀ p z, 0 ≤ F (p, z))
    (hE : Continuous E) (hE₀ : ∀ z, 0 ≤ E z)
    (hK : ∀ B, IsCompact {z | E z ≤ B})
    (hA : ∀ B, Continuous (fun y ↦ A y B))
    (hcritical : ∀ p ε, 0 < ε → ∀ z,
      (∀ w, F (p, z) / ε + E z ≤ F (p, w) / ε + E w) →
      A (p, ε) (F (p, z) / ε + E z) = 0)
    (hthin : interior {p | ∃ z, F (p, z) = 0} = ∅)
    {p₀ : V} {z₀ : Z} (hz₀ : F (p₀, z₀) = 0)
    (B : ℝ) (hB : E z₀ < B) :
    A (p₀, 0) B = 0 := by
  by_contra hA₀
  have hopen : IsOpen {y | A y B ≠ 0} := isOpen_ne_fun (hA B) continuous_const
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hopen.mem_nhds hA₀)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨δ, hδ, hδv⟩ := Metric.mem_nhds_iff.1 hv
  have hball : ball p₀ r ⊆ {p | ∃ z, F (p, z) = 0} := by
    intro p hp
    suffices h : ∃ z ∈ (univ : Set Z), E z ≤ B ∧ F (p, z) = 0 by
      obtain ⟨z, _, _, hz⟩ := h
      exact ⟨z, hz⟩
    apply exists_zero_of_forall_approximation (δ := δ) (E := E) (B := B) hδ
      (hF.comp (continuous_const.prodMk continuous_id)) (hF₀ p)
      (by simpa using hK B)
    intro ε hε hεδ
    let f : V × Z → ℝ := fun y ↦ F y / ε + E y.2
    have hf : Continuous f := (hF.div_const ε).add (hE.comp continuous_snd)
    have hlower : ∀ p z, E z ≤ f (p, z) := fun p z ↦
      le_add_of_nonneg_left (div_nonneg (hF₀ p z) hε.le)
    have hmin : ∀ p, ∃ z, ∀ w, f (p, z) ≤ f (p, w) :=
      fun p ↦ exists_global_minimum _ E z₀
        (hf.comp (continuous_const.prodMk continuous_id)) hK (hlower p)
    choose z hz using hmin
    let m : V → ℝ := fun p ↦ f (p, z p)
    have hm : Continuous m :=
      continuous_global_minimum hf hK hlower (fun p ↦ ⟨z p, rfl, hz p⟩)
    have hno : B ∉ m '' ball p₀ r := by
      rintro ⟨p', hp', hp'B⟩
      have hεv : ε ∈ v := hδv (by simpa [Real.dist_eq, abs_of_pos hε] using hεδ)
      have hne : A (p', ε) B ≠ 0 := huv ⟨hru hp', hεv⟩
      apply hne
      rw [← hp'B]
      exact hcritical p' ε hε (z p') (hz p')
    have hstart : m p₀ < B := (hz p₀ z₀).trans_lt (by simpa [f, hz₀] using hB)
    have hmp : m p < B := by
      by_contra! hge
      apply hno
      exact ((convex_ball p₀ r).isPreconnected.intermediate_value
        (mem_ball_self hr) hp hm.continuousOn) ⟨hstart.le, hge⟩
    refine ⟨z p, mem_univ _, (hlower p (z p)).trans hmp.le, ?_⟩
    have hn := hE₀ (z p)
    change F (p, z p) / ε + E (z p) < B at hmp
    change F (p, z p) ≤ ε * B
    rw [mul_comm ε B]
    exact (div_le_iff₀ hε).1 (by linarith)
  have hi : p₀ ∈ interior {p | ∃ z, F (p, z) = 0} :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds _ hr) hball)
  simp [hthin] at hi

/-- The specialization at zero regularization is the zero value polynomial
at every parameter in the thin projection. Any one of its coefficient
functions therefore suffices for the discriminant. -/
theorem critical_polynomial_eq_zero_of_thin_projection
    {F : V × Z → ℝ} {E : Z → ℝ} {A : V × ℝ → Polynomial ℝ}
    (hF : Continuous F) (hF₀ : ∀ p z, 0 ≤ F (p, z))
    (hE : Continuous E) (hE₀ : ∀ z, 0 ≤ E z)
    (hK : ∀ B, IsCompact {z | E z ≤ B})
    (hA : ∀ B, Continuous (fun y ↦ (A y).eval B))
    (hcritical : ∀ p ε, 0 < ε → ∀ z,
      (∀ w, F (p, z) / ε + E z ≤ F (p, w) / ε + E w) →
      (A (p, ε)).eval (F (p, z) / ε + E z) = 0)
    (hthin : interior {p | ∃ z, F (p, z) = 0} = ∅)
    {p₀ : V} {z₀ : Z} (hz₀ : F (p₀, z₀) = 0) :
    A (p₀, 0) = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Ioi_infinite (E z₀)).mono
  intro B hB
  exact critical_threshold_zero_of_thin_projection hF hF₀ hE hE₀ hK hA hcritical
    hthin hz₀ B hB

end Discriminant

/-- On the closure of a reciprocal-graph component the residual is one
at the boundary. A critical-value bound then gives a bounded zero in the
interior of the constraint region. -/
theorem exists_bounded_zero_in_interior
    {F E : Z → ℝ} {A : ℝ × ℝ → ℝ} {K : Set Z}
    (hF : Continuous F) (hF₀ : ∀ z, 0 ≤ F z)
    (hE : Continuous E) (hE₀ : ∀ z, 0 ≤ E z)
    (hcompact : ∀ B, IsCompact {z | E z ≤ B})
    (hK : IsClosed K)
    (hgap : ∀ z ∈ K, z ∉ interior K → 1 ≤ F z)
    (hA : Continuous A)
    (hcritical : ∀ ε, 0 < ε → ∀ z, IsLocalMin (fun w ↦ F w / ε + E w) z →
      A (ε, F z / ε + E z) = 0)
    {z₀ : Z} (hz₀ : z₀ ∈ K) (hzero : F z₀ = 0)
    (B : ℝ) (hbound : ∀ t, B ≤ t → A (0, t) ≠ 0) :
    ∃ z ∈ interior K, E z ≤ B ∧ F z = 0 := by
  let W : Set (ℝ × ℝ) := {y | A y ≠ 0}
  have hw : IsOpen W := isOpen_ne_fun hA continuous_const
  have hprod : ({0} : Set ℝ) ×ˢ Icc B (E z₀) ⊆ W := by
    rintro ⟨ε, t⟩ ⟨hε, ht⟩
    have hε' : ε = 0 := hε
    subst ε
    exact hbound t ht.1
  obtain ⟨u, v, huo, _, hzeroU, hIccV, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hw hprod
  obtain ⟨δ, hδ, hδu⟩ :=
    Metric.mem_nhds_iff.1 (huo.mem_nhds (hzeroU (mem_singleton 0)))
  let δ' : ℝ := min δ (1 / (E z₀ + 1))
  have hpositive : 0 < E z₀ + 1 := by linarith [hE₀ z₀]
  have hδ' : 0 < δ' := lt_min hδ (div_pos one_pos hpositive)
  suffices h : ∃ z ∈ K, E z ≤ B ∧ F z = 0 by
    obtain ⟨z, hz, hzB, hFz⟩ := h
    refine ⟨z, ?_, hzB, hFz⟩
    by_contra hzint
    have h := hgap z hz hzint
    linarith
  apply exists_zero_of_forall_approximation hδ' hF hF₀ ((hcompact B).inter_left hK)
  intro ε hε hεδ
  let f : Z → ℝ := fun z ↦ F z / ε + E z
  have hf : Continuous f := (hF.div_const ε).add hE
  have hlower (z : Z) : E z ≤ f z :=
    le_add_of_nonneg_left (div_nonneg (hF₀ z) hε.le)
  have hstart : f z₀ = E z₀ := by simp [f, hzero]
  have hz₀sub : z₀ ∈ K ∩ {z | E z ≤ E z₀} :=
    ⟨hz₀, show E z₀ ≤ E z₀ from le_rfl⟩
  obtain ⟨z, hz, hmin⟩ := ((hcompact (E z₀)).inter_left hK).exists_isMinOn
    ⟨z₀, hz₀sub⟩ hf.continuousOn
  have hval : f z ≤ E z₀ := (hmin hz₀sub).trans_eq hstart
  have hminK : IsMinOn f K z := by
    intro w hwK
    by_cases hwB : E w ≤ E z₀
    · exact hmin ⟨hwK, hwB⟩
    · exact hval.trans ((lt_of_not_ge hwB).le.trans (hlower w))
  have hsmall : ε * E z₀ < 1 := by
    have hε' := hεδ.trans_le (min_le_right δ (1 / (E z₀ + 1)))
    have hh := (lt_div_iff₀ hpositive).1 hε'
    rw [mul_add, mul_one] at hh
    linarith
  have hFz : F z ≤ ε * E z₀ := by
    have h₀ := hE₀ z
    change F z / ε + E z ≤ E z₀ at hval
    exact ((div_le_iff₀ hε).1 (by linarith)).trans_eq (mul_comm _ _)
  have hzint : z ∈ interior K := by
    by_contra hz'
    exact (not_lt_of_ge (hgap z hz.1 hz')) (hFz.trans_lt hsmall)
  have hcrit := hcritical ε hε z (hminK.isLocalMin (mem_interior_iff_mem_nhds.1 hzint))
  have hvalB : f z < B := by
    by_contra! hle
    have hεlt : ε < δ := hεδ.trans_le (min_le_left _ _)
    have hεu : ε ∈ u := hδu (by simpa [Real.dist_eq, abs_of_pos hε] using hεlt)
    have hne : A (ε, f z) ≠ 0 := huv ⟨hεu, hIccV ⟨hle, hval⟩⟩
    exact hne hcrit
  have h₀ := hE₀ z
  refine ⟨z, hz.1, (hlower z).trans hvalB.le, ?_⟩
  change F z / ε + E z < B at hvalB
  exact ((div_le_iff₀ hε).1 (by linarith)).trans_eq (mul_comm _ _)

section ReciprocalGraph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Minimize over the closure of a single parameter component. Crossing to
another component of the reciprocal graph would require `P = 0`, at which
the squared residual is one. -/
theorem exists_bounded_reciprocal_component_point
    {P : V → ℝ} {a : V} {E : V × ℝ → ℝ} {A : ℝ × ℝ → ℝ}
    (hP : Continuous P) (ha : P a ≠ 0)
    (hE : Continuous E) (hE₀ : ∀ z, 0 ≤ E z)
    (hcompact : ∀ B, IsCompact {z | E z ≤ B})
    (hA : Continuous A)
    (hcritical : ∀ ε, 0 < ε → ∀ z,
      IsLocalMin (fun w : V × ℝ ↦ (P w.1 * w.2 - 1)^2 / ε + E w) z →
      A (ε, (P z.1 * z.2 - 1)^2 / ε + E z) = 0)
    (B : ℝ) (hbound : ∀ t, B ≤ t → A (0, t) ≠ 0) :
    ∃ z : V × ℝ, z.1 ∈ connectedComponentIn {x | P x ≠ 0} a ∧
      P z.1 * z.2 = 1 ∧ E z ≤ B := by
  let U : Set V := {x | P x ≠ 0}
  let C := connectedComponentIn U a
  let K := closure C ×ˢ (univ : Set ℝ)
  let F : V × ℝ → ℝ := fun z ↦ (P z.1 * z.2 - 1)^2
  have haC : a ∈ C := mem_connectedComponentIn ha
  have hU : IsOpen U := isOpen_ne_fun hP continuous_const
  have hCsub : C ⊆ U := connectedComponentIn_subset _ _
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hopenC : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hCsub hx))
    have hsub := (convex_ball x r).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hr) hball
    rw [← connectedComponentIn_eq hx] at hsub
    exact mem_of_superset (ball_mem_nhds _ hr) hsub
  have hclosedInter : closure C ∩ U ⊆ C := by
    have hpre := hC.subset_closure (fun _ hx ↦ ⟨subset_closure hx, hCsub hx⟩ :
      C ⊆ closure C ∩ U) inter_subset_left
    exact hpre.subset_connectedComponentIn ⟨subset_closure haC, ha⟩ inter_subset_right
  have hgap (z : V × ℝ) (hz : z ∈ K) (hboundary : z ∉ interior K) : 1 ≤ F z := by
    have hzero : P z.1 = 0 := by
      by_contra hn
      have hzC := hclosedInter ⟨hz.1, hn⟩
      have hzCprod : z ∈ C ×ˢ (univ : Set ℝ) := ⟨hzC, mem_univ _⟩
      have hsubset : C ×ˢ (univ : Set ℝ) ⊆ K :=
        prod_mono_left subset_closure
      exact hboundary (mem_interior_iff_mem_nhds.2
        (mem_of_superset ((hopenC.prod isOpen_univ).mem_nhds hzCprod) hsubset))
    simp [F, hzero]
  have hF : Continuous F :=
    (((hP.comp continuous_fst).mul continuous_snd).sub continuous_const).pow 2
  have hz₀ : (a, (P a)⁻¹) ∈ K := ⟨subset_closure haC, mem_univ _⟩
  have hzero : F (a, (P a)⁻¹) = 0 := by simp [F, mul_inv_cancel₀ ha]
  obtain ⟨z, hz, hzB, hFz⟩ := exists_bounded_zero_in_interior hF
    (fun z ↦ sq_nonneg _) hE hE₀ hcompact (isClosed_closure.prod isClosed_univ)
    hgap hA hcritical hz₀ hzero B hbound
  have hprod : P z.1 * z.2 = 1 := by
    have hh : P z.1 * z.2 - 1 = 0 := eq_zero_of_pow_eq_zero hFz
    exact sub_eq_zero.mp hh
  have hne : P z.1 ≠ 0 := by intro hh; simp [hh] at hprod
  have hzK : z ∈ K := interior_subset hz
  exact ⟨z, hclosedInter ⟨hzK.1, hne⟩, hprod, hzB⟩

/-- The nonzero specialized critical-value polynomial gives the radius
threshold directly through its Cauchy root bound. -/
theorem exists_reciprocal_component_point_at_cauchy_bound
    {P : V → ℝ} {a : V} {E : V × ℝ → ℝ} {A : ℝ → Polynomial ℝ}
    (hP : Continuous P) (ha : P a ≠ 0)
    (hE : Continuous E) (hE₀ : ∀ z, 0 ≤ E z)
    (hcompact : ∀ B, IsCompact {z | E z ≤ B})
    (hA : Continuous (fun y : ℝ × ℝ ↦ (A y.1).eval y.2)) (hA₀ : A 0 ≠ 0)
    (hcritical : ∀ ε, 0 < ε → ∀ z,
      IsLocalMin (fun w : V × ℝ ↦ (P w.1 * w.2 - 1)^2 / ε + E w) z →
      (A ε).eval ((P z.1 * z.2 - 1)^2 / ε + E z) = 0) :
    ∃ z : V × ℝ, z.1 ∈ connectedComponentIn {x | P x ≠ 0} a ∧
      P z.1 * z.2 = 1 ∧ E z ≤ ((A 0).cauchyBound : ℝ) := by
  apply exists_bounded_reciprocal_component_point hP ha hE hE₀ hcompact hA hcritical
  intro t ht hz
  have hr : (A 0).IsRoot t := hz
  have hn : ‖t‖ < ((A 0).cauchyBound : ℝ) := by
    exact_mod_cast hr.norm_lt_cauchyBound hA₀
  rw [Real.norm_eq_abs] at hn
  exact (not_lt_of_ge (ht.trans (le_abs_self t))) hn

end ReciprocalGraph


end MaxwellCriticalValues

/-!
Pure-power reductions at critical points of an even-power perturbation.
The coefficients are constructed before specialization, so a single basis
and matrix can be used as the parameters and perturbation vary.
-/

open scoped BigOperators Matrix

namespace MaxwellCriticalValues

section PowerReduction

variable {ι J R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
variable [CommRing R] [CommRing S]

def monomialValue (x : ι → S) (α : ι → ℕ) : S :=
  ∏ i, x i ^ α i

omit [DecidableEq ι] in
private theorem monomialValue_add (x : ι → S) (α β : ι → ℕ) :
    monomialValue x (fun i ↦ α i + β i) = monomialValue x α * monomialValue x β := by
  simp only [monomialValue, pow_add, Finset.prod_mul_distrib]

/-- Equations replacing a pure power by terms of smaller total degree. -/
def SatisfiesPowerRelations (φ : R →+* S) (x : ι → S) (N : ℕ)
    (coef : ι → J → R) (exp : ι → J → ι → ℕ) : Prop :=
  ∀ i, x i ^ N = ∑ j, φ (coef i j) * monomialValue x (exp i j)

private def subtractPower (N : ℕ) (α : ι → ℕ) (i : ι) : ι → ℕ :=
  fun k ↦ if k = i then α k - N else α k

private theorem sum_subtractPower (N : ℕ) {α : ι → ℕ} {i : ι} (hi : N ≤ α i) :
    (∑ k, subtractPower N α i k) + N = ∑ k, α k := by
  have hpoint : ∀ k, subtractPower N α i k + (if k = i then N else 0) = α k := by
    intro k
    by_cases h : k = i
    · subst k
      simp [subtractPower, Nat.sub_add_cancel hi]
    · simp [subtractPower, h]
  calc
    (∑ k, subtractPower N α i k) + N =
        (∑ k, subtractPower N α i k) + ∑ k, (if k = i then N else 0) := by simp
    _ = ∑ k, α k := by simp only [← Finset.sum_add_distrib, hpoint]

private theorem monomialValue_subtractPower (x : ι → S) (N : ℕ)
    {α : ι → ℕ} {i : ι} (hi : N ≤ α i) :
    monomialValue x α = monomialValue x (subtractPower N α i) * x i ^ N := by
  let β : ι → ℕ := fun k ↦ if k = i then N else 0
  have hα : α = fun k ↦ subtractPower N α i k + β k := by
    funext k
    by_cases h : k = i
    · subst k
      simp [β, subtractPower, Nat.sub_add_cancel hi]
    · simp [β, subtractPower, h]
  have hβ : monomialValue x β = x i ^ N := by
    classical
    rw [monomialValue, Finset.prod_eq_single i]
    · simp [β]
    · intro k _ hki
      simp [β, hki]
    · simp
  conv_lhs => rw [hα]
  rw [monomialValue_add, hβ]

/-- Each monomial reduces to the box `ι → Fin N`. Its coefficients work for
every specialization to any fixed target ring and every critical point. -/
theorem exists_power_reduction_with_bound (N : ℕ) (hN : 0 < N)
    (coef : ι → J → R) (exp : ι → J → ι → ℕ)
    (hdeg : ∀ i j, (∑ k, exp i j k) < N)
    (Bound : ℕ → R → Prop)
    (hmono : ∀ {d e r}, d ≤ e → Bound d r → Bound e r)
    (hzero : Bound 0 0) (hone : Bound 0 1)
    (hstep : ∀ i d (b : J → R), (∀ j, Bound d (b j)) →
      Bound (d + 1) (∑ j, coef i j * b j))
    (α : ι → ℕ) :
    ∃ c : (ι → Fin N) → R, (∀ β, Bound (∑ i, α i) (c β)) ∧ ∀ (φ : R →+* S) (x : ι → S),
      SatisfiesPowerRelations φ x N coef exp →
      monomialValue x α =
        ∑ β : ι → Fin N, φ (c β) * monomialValue x (fun i ↦ (β i).val) := by
  classical
  generalize hd : (∑ k, α k) = d
  induction d using Nat.strong_induction_on generalizing α with
  | h d ih =>
    by_cases hbox : ∀ i, α i < N
    · let β₀ : ι → Fin N := fun i ↦ ⟨α i, hbox i⟩
      refine ⟨fun β ↦ if β = β₀ then 1 else 0, ?_, fun φ x _ ↦ ?_⟩
      · intro β
        change Bound d (if β = β₀ then 1 else 0)
        by_cases h : β = β₀
        · simpa only [if_pos h] using hmono (Nat.zero_le d) hone
        · simpa only [if_neg h] using hmono (Nat.zero_le d) hzero
      · simp [β₀, apply_ite φ]
    · push Not at hbox
      obtain ⟨i, hi⟩ := hbox
      let γ : J → ι → ℕ := fun j k ↦ subtractPower N α i k + exp i j k
      have hγ : ∀ j, (∑ k, γ j k) < d := by
        intro j
        simp only [γ, Finset.sum_add_distrib]
        have hsub := sum_subtractPower N hi
        have hlt := hdeg i j
        omega
      have hex (j : J) := ih _ (hγ j) (γ j) rfl
      choose c hcb hc using hex
      refine ⟨fun β ↦ ∑ j, coef i j * c j β, ?_, fun φ x hx ↦ ?_⟩
      · intro β
        have hd₀ : 0 < d := by
          have hh := sum_subtractPower N hi
          omega
        have hB := hstep i (d - 1) (fun j ↦ c j β)
          (fun j ↦ hmono (by have := hγ j; omega) (hcb j β))
        simpa only [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hd₀)] using hB
      · calc
          monomialValue x α = ∑ j, φ (coef i j) * monomialValue x (γ j) := by
            simp only [monomialValue_subtractPower x N hi, hx i, Finset.mul_sum,
              γ, monomialValue_add]
            apply Finset.sum_congr rfl
            intro j _
            ac_rfl
          _ = ∑ β : ι → Fin N, φ (∑ j, coef i j * c j β) *
                monomialValue x (fun k ↦ (β k).val) := by
            simp only [hc _ φ x hx, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]

/-- Each monomial reduces to the box `ι → Fin N`. Its coefficients work for
every specialization to any fixed target ring and every critical point. -/
theorem exists_power_reduction (N : ℕ) (hN : 0 < N)
    (coef : ι → J → R) (exp : ι → J → ι → ℕ)
    (hdeg : ∀ i j, (∑ k, exp i j k) < N)
    (α : ι → ℕ) :
    ∃ c : (ι → Fin N) → R, ∀ (φ : R →+* S) (x : ι → S),
      SatisfiesPowerRelations φ x N coef exp →
      monomialValue x α =
        ∑ β : ι → Fin N, φ (c β) * monomialValue x (fun i ↦ (β i).val) := by
  obtain ⟨c, _, hc⟩ := exists_power_reduction_with_bound (S := S) N hN coef exp hdeg
    (fun _ _ ↦ True) (fun _ _ ↦ trivial) trivial trivial
    (fun _ _ _ _ ↦ trivial) α
  exact ⟨c, hc⟩

/-- A submultiplicative coefficient norm grows by at most one factor of
the relation norm at each unit of input total degree. -/
theorem exists_power_reduction_with_weight (N : ℕ) (hN : 0 < N)
    (coef : ι → J → R) (exp : ι → J → ι → ℕ)
    (hdeg : ∀ i j, (∑ k, exp i j k) < N)
    (w : R → ℝ) (hw₀ : ∀ q, 0 ≤ w q) (hzero : w 0 ≤ 1) (hone : w 1 ≤ 1)
    (hsum : ∀ b : J → R, w (∑ j, b j) ≤ ∑ j, w (b j))
    (hmul : ∀ a b, w (a * b) ≤ w a * w b)
    {C : ℝ} (hC : 1 ≤ C) (hcoef : ∀ i, ∑ j, w (coef i j) ≤ C)
    (α : ι → ℕ) :
    ∃ c : (ι → Fin N) → R, (∀ β, w (c β) ≤ C^(∑ i, α i)) ∧ ∀ (φ : R →+* S) (x : ι → S),
      SatisfiesPowerRelations φ x N coef exp →
      monomialValue x α =
        ∑ β : ι → Fin N, φ (c β) * monomialValue x (fun i ↦ (β i).val) := by
  apply exists_power_reduction_with_bound (S := S) N hN coef exp hdeg
    (fun d q ↦ w q ≤ C^d)
  · intro d e q hde hqw
    exact hqw.trans (pow_le_pow_right₀ hC hde)
  · simpa only [pow_zero] using hzero
  · simpa only [pow_zero] using hone
  · intro i d b hb
    calc
      w (∑ j, coef i j * b j) ≤ ∑ j, w (coef i j * b j) := hsum _
      _ ≤ ∑ j, w (coef i j) * C^d :=
        Finset.sum_le_sum (fun j _ ↦ (hmul _ _).trans
          (mul_le_mul_of_nonneg_left (hb j) (hw₀ _)))
      _ = (∑ j, w (coef i j)) * C^d := (Finset.sum_mul ..).symm
      _ ≤ C ^ (d + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (hcoef i) (pow_nonneg (by linarith) _)

/-- The parameter degree grows by at most the degree of one relation
coefficient per unit of total degree reduced. -/
theorem exists_power_reduction_with_parameter_degree {ρ : Type*} (N : ℕ) (hN : 0 < N)
    (coef : ι → J → MvPolynomial ρ ℤ) (exp : ι → J → ι → ℕ)
    (hdeg : ∀ i j, (∑ k, exp i j k) < N)
    (D : ℕ) (hc : ∀ i j, (coef i j).totalDegree ≤ D)
    (α : ι → ℕ) :
    ∃ c : (ι → Fin N) → MvPolynomial ρ ℤ,
      (∀ β, (c β).totalDegree ≤ (∑ i, α i) * D) ∧
      ∀ (φ : MvPolynomial ρ ℤ →+* S) (x : ι → S),
        SatisfiesPowerRelations φ x N coef exp →
        monomialValue x α =
          ∑ β : ι → Fin N, φ (c β) * monomialValue x (fun i ↦ (β i).val) := by
  apply exists_power_reduction_with_bound (S := S) N hN coef exp hdeg
    (fun d q ↦ q.totalDegree ≤ d * D)
  · intro d e q hde hq
    exact hq.trans (Nat.mul_le_mul_right D hde)
  · simp
  · simp
  · intro i d b hb
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hc i j) (hb j))

end PowerReduction

section CriticalMatrix

variable {ι J L R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype L]
variable [CommRing R] [Field S]

/-- Every critical value makes a specialization of the same matrix singular.
The matrix has exactly `N ^ Fintype.card ι` rows and columns. -/
theorem exists_power_matrix {N : ℕ} (hN : 0 < N)
    (coef : ι → J → R) (exp : ι → J → ι → ℕ)
    (hdeg : ∀ i j, (∑ k, exp i j k) < N)
    (valueCoef : L → R) (valueExp : L → ι → ℕ) :
    ∃ M : Matrix (ι → Fin N) (ι → Fin N) R,
      ∀ (φ : R →+* S) (x : ι → S),
        SatisfiesPowerRelations φ x N coef exp →
        let value := ∑ j, φ (valueCoef j) * monomialValue x (valueExp j)
        (Matrix.scalar (ι → Fin N) value - M.map φ).det = 0 := by
  classical
  have hex (α : ι → Fin N) (j : L) :=
    exists_power_reduction (S := S) N hN coef exp hdeg
      (fun i ↦ valueExp j i + (α i).val)
  choose c hc using hex
  let M : Matrix (ι → Fin N) (ι → Fin N) R :=
    fun α β ↦ ∑ j, valueCoef j * c α j β
  refine ⟨M, fun φ x hx ↦ ?_⟩
  let v : (ι → Fin N) → S := fun α ↦ monomialValue x (fun i ↦ (α i).val)
  have hv : v ≠ 0 := by
    intro hv₀
    have h := congrFun hv₀ (fun _ ↦ (⟨0, hN⟩ : Fin N))
    simp [v, monomialValue] at h
  let t : S := ∑ j, φ (valueCoef j) * monomialValue x (valueExp j)
  change (Matrix.scalar (ι → Fin N) t - M.map φ).det = 0
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨v, hv, ?_⟩
  have hm : M.map φ *ᵥ v = t • v := by
    ext α
    change (∑ β, φ (∑ j, valueCoef j * c α j β) * v β) = t * v α
    calc
      _ = ∑ j, φ (valueCoef j) * (∑ β, φ (c α j β) * v β) := by
        simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = t * v α := by
        simp only [v, ← hc _ _ φ x hx, monomialValue_add, t, Finset.sum_mul, mul_assoc]
  rw [Matrix.sub_mulVec, hm, Matrix.scalar_apply, Matrix.diagonal_const_mulVec, sub_self]

end CriticalMatrix

/-- The factor `b!` comes from the number of terms in the determinant. -/
theorem determinant_weight_le {β R : Type*} [Fintype β] [DecidableEq β] [CommRing R]
    (M : Matrix β β R) (w : R → ℝ) {L : ℝ}
    (hw₀ : ∀ q, 0 ≤ w q)
    (hsum : ∀ b : Equiv.Perm β → R, w (∑ σ, b σ) ≤ ∑ σ, w (b σ))
    (hprod : ∀ b : β → R, w (∏ i, b i) ≤ ∏ i, w (b i))
    (hsign : ∀ (σ : Equiv.Perm β) (q : R), w (Equiv.Perm.sign σ • q) ≤ w q)
    (hentry : ∀ i j, w (M i j) ≤ L) :
    w M.det ≤ (Nat.factorial (Fintype.card β) : ℝ) * L ^ Fintype.card β := by
  classical
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm β, w (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := hsum _
    _ ≤ ∑ _σ : Equiv.Perm β, L ^ Fintype.card β := by
      apply Finset.sum_le_sum
      intro σ _
      apply (hsign _ _).trans ((hprod _).trans ?_)
      simpa only [Finset.prod_const, Finset.card_univ] using
        (Finset.prod_le_prod (s := Finset.univ) (g := fun _ : β ↦ L)
          (fun i _ ↦ hw₀ (M (σ i) i)) (fun i _ ↦ hentry (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

open Polynomial in
/-- Reversing the polynomial in the reciprocal regularization parameter
preserves the root condition and makes its specialization at zero nonzero
as a polynomial over the unspecialized coefficient ring. -/
theorem reverse_critical_polynomial {R S : Type*} [CommRing R] [Field S]
    {p : Polynomial R} (hp : p ≠ 0) :
    p.reverse.coeff 0 ≠ 0 ∧
      ∀ (φ : R →+* S) (ε : S), ε ≠ 0 →
        (p.reverse.eval₂ φ ε = 0 ↔ p.eval₂ φ ε⁻¹ = 0) := by
  refine ⟨?_, fun φ ε hε ↦ ?_⟩
  · rw [coeff_zero_reverse]
    exact leadingCoeff_ne_zero.2 hp
  · letI := invertibleOfNonzero (inv_ne_zero hε)
    simpa only [invOf_eq_inv, inv_inv] using
      eval₂_reverse_eq_zero_iff φ ε⁻¹ p


end MaxwellCriticalValues

/-!
A finite mixed system of polynomial equations and strict inequalities is
the projection of the zeros of a single nonnegative integer polynomial.
-/

open MvPolynomial
open scoped BigOperators

namespace MaxwellCriticalValues

variable {ι J : Type*} [Fintype J]

noncomputable def residual (strict : J → Bool) (f : J → MvPolynomial ι ℤ) (j : J) :
    MvPolynomial (ι ⊕ J) ℤ :=
  if strict j then rename Sum.inl (f j) * X (.inr j)^2 - 1
  else rename Sum.inl (f j)

noncomputable def residualSum (strict : J → Bool) (f : J → MvPolynomial ι ℤ) :
    MvPolynomial (ι ⊕ J) ℤ :=
  ∑ j, residual strict f j ^ 2

theorem residualSum_degree (strict : J → Bool) (f : J → MvPolynomial ι ℤ)
    (D : ℕ) (hD : ∀ j, (f j).totalDegree ≤ D) :
    (residualSum strict f).totalDegree ≤ 2 * (D + 2) := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_pow _ _).trans
  apply Nat.mul_le_mul_left
  have hr := (totalDegree_rename_le (Sum.inl : ι → ι ⊕ J) (f j)).trans (hD j)
  unfold residual
  split
  · have hx : (X (.inr j) : MvPolynomial (ι ⊕ J) ℤ).totalDegree = 1 :=
      totalDegree_X _
    have hp : ((X (.inr j) : MvPolynomial (ι ⊕ J) ℤ)^2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by rw [hx])
    exact (totalDegree_sub _ _).trans
      (max_le ((totalDegree_mul _ _).trans (Nat.add_le_add hr hp)) (by simp))
  · exact hr.trans (Nat.le_add_right _ _)

private noncomputable def evalReal (x : ι → ℝ) :
    MvPolynomial ι ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) x

omit [Fintype J] in
private theorem eval_residual (strict : J → Bool) (f : J → MvPolynomial ι ℤ)
    (x : ι → ℝ) (s : J → ℝ) (j : J) :
    evalReal (Sum.elim x s) (residual strict f j) =
      if strict j then evalReal x (f j) * s j ^ 2 - 1 else evalReal x (f j) := by
  unfold residual
  split <;> simp [evalReal, eval₂_rename, Function.comp_def]

theorem residualSum_nonnegative (strict : J → Bool) (f : J → MvPolynomial ι ℤ)
    (x : ι ⊕ J → ℝ) :
    0 ≤ eval₂Hom (Int.castRingHom ℝ) x (residualSum strict f) := by
  simp only [residualSum, map_sum, map_pow]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem exists_residualSum_zero_iff (strict : J → Bool) (f : J → MvPolynomial ι ℤ)
    (x : ι → ℝ) :
    (∃ s : J → ℝ, eval₂Hom (Int.castRingHom ℝ) (Sum.elim x s) (residualSum strict f) = 0) ↔
      ∀ j, if strict j then 0 < eval₂Hom (Int.castRingHom ℝ) x (f j)
        else eval₂Hom (Int.castRingHom ℝ) x (f j) = 0 := by
  classical
  change (∃ s : J → ℝ, evalReal (Sum.elim x s) (residualSum strict f) = 0) ↔
    ∀ j, if strict j then 0 < evalReal x (f j) else evalReal x (f j) = 0
  have hsum (s : J → ℝ) :
      evalReal (Sum.elim x s) (residualSum strict f) = 0 ↔
      ∀ j, evalReal (Sum.elim x s) (residual strict f j) = 0 := by
    simp only [residualSum, map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp
  constructor
  · rintro ⟨s, hs⟩ j
    have hh := (hsum s).1 hs j
    rw [eval_residual] at hh
    by_cases hj : strict j
    · simp [hj] at hh ⊢
      by_contra! hle
      have hp := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg (s j))
      linarith
    · simpa [hj] using hh
  · intro hs
    let s (j : J) : ℝ := (Real.sqrt (evalReal x (f j)))⁻¹
    refine ⟨s, (hsum s).2 ?_⟩
    intro j
    rw [eval_residual]
    by_cases hj : strict j
    · have hpos : 0 < evalReal x (f j) := by simpa [hj] using hs j
      simp only [hj, if_true, s, inv_pow, Real.sq_sqrt hpos.le,
        mul_inv_cancel₀ hpos.ne', sub_self]
    · simpa [hj] using hs j


end MaxwellCriticalValues

/-!
The determinant built from a matrix with polynomial entries can be viewed
as a polynomial in the perturbation parameter, with value-polynomial
coefficients. The nonzero proof only needs a real specialization.
-/

open scoped BigOperators Matrix

namespace MaxwellCriticalValues

open Polynomial

variable {β R S : Type*} [Fintype β] [DecidableEq β] [CommRing R] [CommRing S]

noncomputable def criticalDeterminant (M : Matrix β β (Polynomial R)) :
    Polynomial (Polynomial R) :=
  (Matrix.scalar β (Polynomial.C Polynomial.X) -
    M.map (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R))).det

theorem eval₂_criticalDeterminant (M : Matrix β β (Polynomial R))
    (φ : R →+* S) (u t : S) :
    (criticalDeterminant M).eval₂ (Polynomial.eval₂RingHom φ t) u =
      (Matrix.scalar β t - M.map (Polynomial.eval₂RingHom φ u)).det := by
  let e := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ t) u
  change e (criticalDeterminant M) = _
  unfold criticalDeterminant
  rw [RingHom.map_det]
  congr 1
  ext i j
  have he (q : Polynomial R) :
      (q.map Polynomial.C).eval₂ (Polynomial.eval₂RingHom φ t) u = q.eval₂ φ u := by
    rw [Polynomial.eval₂_map]
    congr 2
    ext x
    simp
  by_cases hij : i = j
  · subst j
    simp [Matrix.scalar_apply, he, e]
  · simp [Matrix.scalar_apply, hij, he, e]

/-- Every real matrix is nonsingular after subtracting it from a sufficiently
large scalar matrix. An entrywise sum of absolute values suffices. -/
theorem exists_scalar_sub_det_ne_zero (M : Matrix β β ℝ) :
    ∃ t : ℝ, (Matrix.scalar β t - M).det ≠ 0 := by
  classical
  by_cases hβ : Nonempty β
  · let T := 1 + ∑ i, ∑ j, |M i j|
    refine ⟨T, fun h ↦ ?_⟩
    obtain ⟨v, hv, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset β)
      (fun j ↦ |v j|) ⟨Classical.choice hβ, Finset.mem_univ _⟩
    have hvpos : 0 < |v i| := by
      by_contra! hle
      apply hv
      funext j
      have hh := (hi j (Finset.mem_univ _)).trans hle
      exact abs_eq_zero.1 (le_antisymm hh (abs_nonneg _))
    have hrowle : (∑ j, |M i j|) ≤ ∑ k, ∑ j, |M k j| :=
      Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M k j))
        (Finset.mem_univ i)
    have hrow : (∑ j, |M i j|) < T := by dsimp [T]; linarith
    have hT : 0 ≤ T := (Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j)).trans hrow.le
    rw [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.diagonal_const_mulVec,
      sub_eq_zero] at heq
    have hcomponent : T * v i = ∑ j, M i j * v j := congrFun heq i
    have hnorm : T * |v i| ≤ (∑ j, |M i j|) * |v i| := by
      calc
        T * |v i| = |∑ j, M i j * v j| := by rw [← hcomponent, abs_mul, abs_of_nonneg hT]
        _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |M i j| * |v i| := by
          exact Finset.sum_le_sum (fun j hj ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hi j hj) (abs_nonneg _))
        _ = _ := (Finset.sum_mul ..).symm
    exact (not_lt_of_ge hnorm) (mul_lt_mul_of_pos_right hrow hvpos)
  · haveI : IsEmpty β := not_nonempty_iff.mp hβ
    exact ⟨0, by simp⟩

theorem criticalDeterminant_ne_zero (M : Matrix β β (Polynomial R)) (φ : R →+* ℝ) :
    criticalDeterminant M ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_scalar_sub_det_ne_zero (M.map (Polynomial.eval₂RingHom φ 0))
  intro h
  have hh := eval₂_criticalDeterminant M φ 0 t
  rw [h, Polynomial.eval₂_zero] at hh
  exact ht hh.symm

/-- A single nonzero polynomial controls the value at every simultaneous
solution of the pure-power relations, uniformly in the parameters. -/
theorem exists_normalized_critical_value_polynomial
    {ι J L : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype L]
    (φ₀ : R →+* ℝ) {N : ℕ} (hN : 0 < N)
    (coef : ι → J → Polynomial R) (exp : ι → J → ι → ℕ)
    (hdeg : ∀ i j, (∑ k, exp i j k) < N)
    (valueCoef : L → Polynomial R) (valueExp : L → ι → ℕ) :
    ∃ a : Polynomial (Polynomial R), a.coeff 0 ≠ 0 ∧
      ∀ (φ : R →+* ℝ) (ε : ℝ) (x : ι → ℝ), ε ≠ 0 →
        SatisfiesPowerRelations (Polynomial.eval₂RingHom φ ε⁻¹) x N coef exp →
        let value := ∑ j, Polynomial.eval₂RingHom φ ε⁻¹ (valueCoef j) *
          monomialValue x (valueExp j)
        a.eval₂ (Polynomial.eval₂RingHom φ value) ε = 0 := by
  obtain ⟨M, hM⟩ := exists_power_matrix (S := ℝ) hN coef exp hdeg valueCoef valueExp
  have hn := criticalDeterminant_ne_zero M φ₀
  refine ⟨(criticalDeterminant M).reverse, (reverse_critical_polynomial (S := ℝ) hn).1,
    fun φ ε x hε hx ↦ ?_⟩
  let value := ∑ j, Polynomial.eval₂RingHom φ ε⁻¹ (valueCoef j) *
    monomialValue x (valueExp j)
  change (criticalDeterminant M).reverse.eval₂ (Polynomial.eval₂RingHom φ value) ε = 0
  apply ((reverse_critical_polynomial hn).2 (Polynomial.eval₂RingHom φ value) ε hε).2
  rw [eval₂_criticalDeterminant]
  exact hM (Polynomial.eval₂RingHom φ ε⁻¹) x hx

/-- Specialize the parameters and perturbation, retaining a polynomial in
the value variable. -/
noncomputable def valueSpecialization (a : Polynomial (Polynomial R))
    (φ : R →+* ℝ) (ε : ℝ) : Polynomial ℝ :=
  a.eval₂ (Polynomial.mapRingHom φ) (Polynomial.C ε)

theorem eval_valueSpecialization (a : Polynomial (Polynomial R))
    (φ : R →+* ℝ) (ε t : ℝ) :
    (valueSpecialization a φ ε).eval t = a.eval₂ (Polynomial.eval₂RingHom φ t) ε := by
  change Polynomial.evalRingHom t (a.eval₂ (Polynomial.mapRingHom φ) (Polynomial.C ε)) = _
  rw [Polynomial.hom_eval₂]
  have h : (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom φ) =
      Polynomial.eval₂RingHom φ t := by
    apply RingHom.ext
    intro q
    exact Polynomial.eval_map φ t
  rw [h]
  simp

theorem valueSpecialization_zero (a : Polynomial (Polynomial R)) (φ : R →+* ℝ) :
    valueSpecialization a φ 0 = (a.coeff 0).map φ := by
  simp [valueSpecialization, Polynomial.eval₂_at_zero]

/-- Every coefficient of the specialized value polynomial is the
corresponding specialization of the original coefficient. -/
theorem valueSpecialization_zero_coeff (a : Polynomial (Polynomial R)) (φ : R →+* ℝ)
    (j : ℕ) :
    (valueSpecialization a φ 0).coeff j = φ ((a.coeff 0).coeff j) := by
  rw [valueSpecialization_zero, Polynomial.coeff_map]

theorem valueSpecialization_zero_ne_zero (a : Polynomial (Polynomial R)) (φ : R →+* ℝ)
    (hφ : Function.Injective φ) (ha : a.coeff 0 ≠ 0) :
    valueSpecialization a φ 0 ≠ 0 := by
  rw [valueSpecialization_zero]
  exact (Polynomial.map_ne_zero_iff hφ).2 ha

theorem continuous_eval₂_family {X : Type*} [TopologicalSpace X] {f : X → R →+* ℝ}
    {v : X → ℝ} (hf : ∀ q, Continuous (fun x ↦ f x q)) (hv : Continuous v)
    (p : Polynomial R) : Continuous (fun x ↦ p.eval₂ (f x) (v x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    exact continuous_add.comp (hp.prodMk hq)
  | monomial n r =>
    simp only [Polynomial.eval₂_monomial]
    exact continuous_mul.comp ((hf r).prodMk (hv.pow n))

theorem continuous_eval_valueSpecialization (a : Polynomial (Polynomial R))
    (φ : R →+* ℝ) :
    Continuous (fun y : ℝ × ℝ ↦ (valueSpecialization a φ y.1).eval y.2) := by
  simp only [eval_valueSpecialization]
  apply continuous_eval₂_family _ continuous_fst
  intro q
  exact continuous_eval₂_family (fun _ ↦ continuous_const) continuous_snd q

/-- The nonzero leading coefficient of the formal specialization gives a
single discriminant for the entire thin projection. -/
theorem exists_nonzero_discriminant_of_critical_polynomial
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Z]
    {F : V × Z → ℝ} {E : Z → ℝ}
    (hF : Continuous F) (hF₀ : ∀ p z, 0 ≤ F (p, z))
    (hE : Continuous E) (hE₀ : ∀ z, 0 ≤ E z)
    (hK : ∀ B, IsCompact {z | E z ≤ B})
    (φ : V → R →+* ℝ) (hφ : ∀ c, Continuous (fun p ↦ φ p c))
    (a : Polynomial (Polynomial R)) (ha : a.coeff 0 ≠ 0)
    (hcritical : ∀ p ε, 0 < ε → ∀ z,
      (∀ w, F (p, z) / ε + E z ≤ F (p, w) / ε + E w) →
      let value := F (p, z) / ε + E z
      a.eval₂ (Polynomial.eval₂RingHom (φ p) value) ε = 0)
    (hthin : interior {p | ∃ z, F (p, z) = 0} = ∅) :
    ∃ c : R, c ≠ 0 ∧ ∀ p, (∃ z, F (p, z) = 0) → φ p c = 0 := by
  let A (y : V × ℝ) := valueSpecialization a (φ y.1) y.2
  have hcA (B : ℝ) : Continuous (fun y ↦ (A y).eval B) := by
    simp only [A, eval_valueSpecialization]
    apply continuous_eval₂_family _ continuous_snd
    intro q
    exact continuous_eval₂_family (fun r ↦ (hφ r).comp continuous_fst) continuous_const q
  have hcrit (p : V) (ε : ℝ) (hε : 0 < ε) (z : Z)
      (hz : ∀ w, F (p, z) / ε + E z ≤ F (p, w) / ε + E w) :
      (A (p, ε)).eval (F (p, z) / ε + E z) = 0 := by
    change (valueSpecialization a (φ p) ε).eval _ = 0
    rw [eval_valueSpecialization]
    exact hcritical p ε hε z hz
  refine ⟨(a.coeff 0).leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 ha, ?_⟩
  rintro p ⟨z, hz⟩
  have hA₀ := critical_polynomial_eq_zero_of_thin_projection hF hF₀ hE hE₀ hK hcA
    hcrit hthin hz
  change φ p ((a.coeff 0).coeff (a.coeff 0).natDegree) = 0
  have hspecial : valueSpecialization a (φ p) 0 = 0 := hA₀
  simp only [← valueSpecialization_zero_coeff, hspecial, Polynomial.coeff_zero]


end MaxwellCriticalValues

/-! Compactness and coordinate bounds for an even-power perturbation. -/

open Set
open scoped BigOperators

namespace MaxwellCriticalValues

variable {ι : Type*} [Fintype ι]

noncomputable def powerEnergy (d : ℕ) (z : ι → ℝ) : ℝ :=
  ∑ i, z i ^ (2*d)

private theorem powerEnergy_term_nonnegative (d : ℕ) (x : ℝ) :
    0 ≤ x ^ (2*d) :=
  (show Even (2*d) from ⟨d, by omega⟩).pow_nonneg x

theorem powerEnergy_nonnegative (d : ℕ) (z : ι → ℝ) :
    0 ≤ powerEnergy d z :=
  Finset.sum_nonneg fun i _ ↦ powerEnergy_term_nonnegative d (z i)

theorem powerEnergy_continuous (d : ℕ) : Continuous (powerEnergy (ι := ι) d) :=
  continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).pow _)

theorem abs_le_of_powerEnergy_le {d : ℕ} (hd : 0 < d) {z : ι → ℝ} {B : ℝ}
    (hz : powerEnergy d z ≤ B) (i : ι) :
    |z i| ≤ max 1 B := by
  by_cases h : |z i| ≤ 1
  · exact h.trans (le_max_left _ _)
  · have hterm : z i ^ (2*d) ≤ powerEnergy d z :=
      Finset.single_le_sum (fun j _ ↦ powerEnergy_term_nonnegative d (z j))
        (Finset.mem_univ i)
    have hpower : |z i| ^ (2*d) = z i ^ (2*d) := by
      rw [← abs_pow, abs_of_nonneg (powerEnergy_term_nonnegative d (z i))]
    have habs : |z i| ≤ |z i| ^ (2*d) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (show 1 ≤ 2*d by omega)
    rw [hpower] at habs
    exact (habs.trans (hterm.trans hz)).trans (le_max_right _ _)

theorem norm_le_of_powerEnergy_le {d : ℕ} (hd : 0 < d) {z : ι → ℝ} {B : ℝ}
    (hz : powerEnergy d z ≤ B) : ‖z‖ ≤ max 1 B := by
  have hB : 0 ≤ max (1 : ℝ) B := zero_le_one.trans (le_max_left _ _)
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le_of_powerEnergy_le hd hz i

theorem isCompact_powerEnergy_sublevel {d : ℕ} (hd : 0 < d) (B : ℝ) :
    IsCompact {z : ι → ℝ | powerEnergy d z ≤ B} := by
  refine (isCompact_closedBall (0 : ι → ℝ) (max 1 B)).of_isClosed_subset
    (isClosed_le (powerEnergy_continuous d) continuous_const) ?_
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using norm_le_of_powerEnergy_le hd hz

theorem hasDerivAt_powerEnergy_update [DecidableEq ι] (d : ℕ) (z : ι → ℝ) (i : ι) :
    HasDerivAt (fun t ↦ powerEnergy d (Function.update z i t))
      ((↑(2*d : ℕ) : ℝ) * z i ^ (2*d-1)) (z i) := by
  let c (j : ι) : ℝ := if j = i then (↑(2*d : ℕ) : ℝ) * z i ^ (2*d-1) else 0
  have hc : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun t ↦ (Function.update z i t j) ^ (2*d)) (c j) (z i) := by
    intro j _
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, c, if_pos rfl] using hasDerivAt_pow (2*d) (z i)
    · simpa only [Function.update_of_ne hj, c, if_neg hj] using
        hasDerivAt_const (z i) (z j ^ (2*d))
  simpa [powerEnergy, c] using HasDerivAt.fun_sum hc

/-- At a local minimum the coordinate derivatives of the residual give
the pure-power system with inverse regularization parameter. -/
theorem power_relation_of_local_minimum [DecidableEq ι]
    {d : ℕ} (hd : 0 < d) {F : (ι → ℝ) → ℝ} {z : ι → ℝ} {ε : ℝ}
    (hmin : IsLocalMin (fun w ↦ (↑(2*d : ℕ) : ℝ) * F w / ε + powerEnergy d w) z)
    (i : ι) {D : ℝ} (hD : HasDerivAt (fun t ↦ F (Function.update z i t)) D (z i)) :
    z i ^ (2*d-1) = -(ε⁻¹ * D) := by
  have hcont : Continuous fun t : ℝ ↦ Function.update z i t :=
    continuous_const.update i continuous_id
  have hs : IsLocalMin (fun t ↦ (↑(2*d : ℕ) : ℝ) * F (Function.update z i t) / ε +
      powerEnergy d (Function.update z i t)) (z i) := by
    let G (w : ι → ℝ) : ℝ := (↑(2*d : ℕ) : ℝ) * F w / ε + powerEnergy d w
    have hu : ContinuousAt (fun t : ℝ ↦ Function.update z i t) (z i) := hcont.continuousAt
    have hG : IsLocalMin G (Function.update z i (z i)) := by
      simpa only [Function.update_eq_self] using hmin
    simpa only [G, Function.comp_def] using hG.comp_continuous hu
  have hzero := hs.hasDerivAt_eq_zero
    (((hD.const_mul (↑(2*d : ℕ) : ℝ)).div_const ε).add (hasDerivAt_powerEnergy_update d z i))
  have hk : (↑(2*d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show 2*d ≠ 0 by omega)
  have heq : (↑(2*d : ℕ) : ℝ) * (D / ε + z i ^ (2*d-1)) = 0 := by
    rw [mul_add, ← mul_div_assoc]
    exact hzero
  have h := (mul_eq_zero.mp heq).resolve_left hk
  rw [div_eq_mul_inv, mul_comm D] at h
  linarith

/-- The extra real variable in the reciprocal graph uses the same energy
as the original coordinates. -/
noncomputable def pairPowerEnergy (d : ℕ) (z : (ι → ℝ) × ℝ) : ℝ :=
  powerEnergy d (Sum.elim z.1 (fun _ : Unit ↦ z.2))

theorem pairPowerEnergy_nonnegative (d : ℕ) (z : (ι → ℝ) × ℝ) :
    0 ≤ pairPowerEnergy d z :=
  powerEnergy_nonnegative _ _

theorem pairPowerEnergy_continuous (d : ℕ) : Continuous (pairPowerEnergy (ι := ι) d) := by
  apply (powerEnergy_continuous d).comp
  apply continuous_pi
  rintro (i | u)
  · exact (continuous_apply i).comp continuous_fst
  · exact continuous_snd

theorem norm_le_of_pairPowerEnergy_le {d : ℕ} (hd : 0 < d) {z : (ι → ℝ) × ℝ} {B : ℝ}
    (hz : pairPowerEnergy d z ≤ B) : ‖z‖ ≤ max 1 B := by
  have hB : 0 ≤ max (1 : ℝ) B := zero_le_one.trans (le_max_left _ _)
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hB).2 ?_) ?_
  · intro i
    rw [Real.norm_eq_abs]
    exact abs_le_of_powerEnergy_le hd hz (.inl i : ι ⊕ Unit)
  · rw [Real.norm_eq_abs]
    exact abs_le_of_powerEnergy_le hd hz (.inr () : ι ⊕ Unit)

theorem isCompact_pairPowerEnergy_sublevel {d : ℕ} (hd : 0 < d) (B : ℝ) :
    IsCompact {z : (ι → ℝ) × ℝ | pairPowerEnergy d z ≤ B} := by
  refine (isCompact_closedBall (0 : (ι → ℝ) × ℝ) (max 1 B)).of_isClosed_subset
    (isClosed_le (pairPowerEnergy_continuous d) continuous_const) ?_
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using norm_le_of_pairPowerEnergy_le hd hz

/-- An explicit radius in the product supremum norm, from a nonzero
specialized critical-value polynomial. -/
theorem exists_reciprocal_component_point_at_power_cauchy_radius
    {P : (ι → ℝ) → ℝ} {a : ι → ℝ} {A : ℝ → Polynomial ℝ} {d : ℕ}
    (hd : 0 < d) (hP : Continuous P) (ha : P a ≠ 0)
    (hA : Continuous (fun y : ℝ × ℝ ↦ (A y.1).eval y.2)) (hA₀ : A 0 ≠ 0)
    (hcritical : ∀ ε, 0 < ε → ∀ z,
      IsLocalMin (fun w : (ι → ℝ) × ℝ ↦ (P w.1 * w.2 - 1)^2 / ε + pairPowerEnergy d w) z →
      (A ε).eval ((P z.1 * z.2 - 1)^2 / ε + pairPowerEnergy d z) = 0) :
    ∃ z : (ι → ℝ) × ℝ, z.1 ∈ connectedComponentIn {x | P x ≠ 0} a ∧
      P z.1 * z.2 = 1 ∧ ‖z‖ ≤ ((A 0).cauchyBound : ℝ) := by
  obtain ⟨z, hz, hzGraph, hzE⟩ :=
    exists_reciprocal_component_point_at_cauchy_bound hP ha (pairPowerEnergy_continuous d)
      (pairPowerEnergy_nonnegative d) (isCompact_pairPowerEnergy_sublevel hd) hA hA₀ hcritical
  have hB : 1 ≤ ((A 0).cauchyBound : ℝ) := by
    exact_mod_cast Polynomial.one_le_cauchyBound (A 0)
  refine ⟨z, hz, hzGraph, ?_⟩
  simpa only [max_eq_right hB] using norm_le_of_pairPowerEnergy_le hd hzE


end MaxwellCriticalValues

section

/-!
# Finite fibers that persist under variation of a parameter

If the points of a fiber have unique local continuations, points outside
that fiber remain excluded locally, and nearby fibers stay in a compact
set, then nearby fibers are in bijection with the original fiber.
-/

open Filter Set
open scoped Topology ENat

namespace MaxwellFiniteFibers

section Topological

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [T2Space X]

/-- A continuous branch with a local uniqueness statement in the product. -/
def HasLocalBranch (Z : P → Set X) (p : P) (x : X) : Prop :=
  ∃ b : P → X, b p = x ∧ ContinuousAt b p ∧ (∀ᶠ q in 𝓝 p, b q ∈ Z q) ∧
    ∀ᶠ z : P × X in 𝓝 (p, x), z.2 ∈ Z z.1 → b z.1 = z.2

private theorem eventually_branches_injective {ι : Type*} [Finite ι] {p : P}
    (b : ι → P → X) (hcont : ∀ i, ContinuousAt (b i) p)
    (hinj : Function.Injective (fun i => b i p)) :
    ∀ᶠ q in 𝓝 p, Function.Injective (fun i => b i q) := by
  classical
  have hdifferent (x y : ι) : ∀ᶠ q in 𝓝 p, x ≠ y → b x q ≠ b y q := by
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ h => (h hxy).elim
    · have hne : b x p ≠ b y p := fun h => hxy (hinj h)
      have hh := ((hcont x).ne_iff_eventually_ne (hcont y)).mp hne
      exact hh.mono fun _ h _ => h
  filter_upwards [eventually_all.mpr (fun x => eventually_all.mpr (hdifferent x))] with q hq
  intro x y he
  by_contra hn
  exact hq x y hn he

theorem eventually_le_encard_of_local_branches (Z : P → Set X) (p : P) (T : Set X)
    (hbranch : ∀ x ∈ T, HasLocalBranch Z p x) (k : ℕ) (hk : (k : ℕ∞) ≤ T.encard) :
    ∀ᶠ q in 𝓝 p, (k : ℕ∞) ≤ (Z q).encard := by
  classical
  obtain ⟨S, hST, hcard⟩ := exists_subset_encard_eq hk
  have hFin : S.Finite := (encard_le_coe_iff.mp hcard.le).1
  let _ : Finite S := hFin.to_subtype
  simp only [HasLocalBranch] at hbranch
  choose b hb hcont hroot _ using fun x : S => hbranch x.1 (hST x.2)
  have hinj : Function.Injective (fun x => b x p) := by
    intro a b' h
    exact Subtype.ext ((hb a).symm.trans (h.trans (hb b')))
  filter_upwards [eventually_all.mpr hroot, eventually_branches_injective b hcont hinj] with q hq hqinj
  let f : S → Z q := fun x => ⟨b x q, hq x⟩
  rw [← hcard]
  exact ENat.card_le_card_of_injective (f := f) fun a b' h => hqinj (congrArg Subtype.val h)

theorem eventually_equiv_of_compact_fibers (Z : P → Set X) (p : P)
    (hbranch : ∀ x ∈ Z p, HasLocalBranch Z p x)
    (hexclude : ∀ x ∉ Z p, ∀ᶠ z : P × X in 𝓝 (p, x), z.2 ∉ Z z.1)
    {K : Set X} (hK : IsCompact K) (hbound : ∀ᶠ q in 𝓝 p, Z q ⊆ K) :
    ∀ᶠ q in 𝓝 p, Nonempty (Z p ≃ Z q) := by
  classical
  simp only [HasLocalBranch] at hbranch
  choose b hb hcont hroot huniq using fun x : Z p => hbranch x.1 x.2
  have hbox (x : Z p) : ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 (x : X),
      U ×ˢ V ⊆ {z : P × X | z.2 ∈ Z z.1 → b x z.1 = z.2} :=
    mem_nhds_prod_iff.mp (huniq x)
  choose U hU V hV hUV using hbox
  have hdiscrete : IsDiscrete (Z p) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
    let t : Z p := ⟨x, hx⟩
    refine ⟨interior (V t), isOpen_interior, ?_⟩
    ext y
    constructor
    · rintro ⟨hyV, hyZ⟩
      have hmem : (p, y) ∈ U t ×ˢ V t := ⟨mem_of_mem_nhds (hU t), interior_subset hyV⟩
      have hxy : b t p = y := hUV t hmem hyZ
      exact mem_singleton_iff.mpr (hxy.symm.trans (hb t))
    · rintro rfl
      exact ⟨mem_interior_iff_mem_nhds.mpr (hV t), hx⟩
  have hclosed : IsClosed (Z p) := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have ht : Tendsto (fun y : X => (p, y)) (𝓝 x) (𝓝 (p, x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ht.eventually (hexclude x hx)
  have hfinite : (Z p).Finite := (hK.of_isClosed_subset hclosed (mem_of_mem_nhds hbound)).finite hdiscrete
  let _ : Finite (Z p) := hfinite.to_subtype
  let W : Set X := ⋃ x : Z p, interior (V x)
  have hW : IsOpen W := isOpen_iUnion fun _ => isOpen_interior
  have hZW : Z p ⊆ W := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hV ⟨x, hx⟩)⟩
  have hno : ∀ᶠ q in 𝓝 p, ∀ y ∈ K ∩ Wᶜ, y ∉ Z q :=
    (hK.inter_right hW.isClosed_compl).eventually_forall_of_forall_eventually fun y hy =>
      hexclude y (fun h => hy.2 (hZW h))
  have hinj : Function.Injective (fun x => b x p) := by
    intro a b' h
    exact Subtype.ext ((hb a).symm.trans (h.trans (hb b')))
  filter_upwards [hbound, hno, eventually_all.mpr hU, eventually_all.mpr hroot,
    eventually_branches_injective b hcont hinj] with q hq hnot hqU hqroot hqne
  let f : Z p → Z q := fun x => ⟨b x q, hqroot x⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · exact fun _ _ he => hqne (congrArg Subtype.val he)
  · intro y
    have hyW : y.1 ∈ W := by
      by_contra hn
      exact hnot y ⟨hq y.2, hn⟩ y.2
    obtain ⟨x, hxy⟩ := mem_iUnion.mp hyW
    have hmem : (q, y.1) ∈ U x ×ˢ V x := ⟨hqU x, interior_subset hxy⟩
    exact ⟨x, Subtype.ext (hUV x hmem y.2)⟩

theorem eventually_encard_eq_of_compact_fibers (Z : P → Set X) (p : P)
    (hbranch : ∀ x ∈ Z p, HasLocalBranch Z p x)
    (hexclude : ∀ x ∉ Z p, ∀ᶠ z : P × X in 𝓝 (p, x), z.2 ∉ Z z.1)
    {K : Set X} (hK : IsCompact K) (hbound : ∀ᶠ q in 𝓝 p, Z q ⊆ K) :
    ∀ᶠ q in 𝓝 p, (Z q).encard = (Z p).encard :=
  (eventually_equiv_of_compact_fibers Z p hbranch hexclude hK hbound).mono fun _ ⟨e⟩ => encard_congr e.symm

end Topological

theorem eq_on_preconnected_of_eventually_eq {P Y : Type*} [TopologicalSpace P] (f : P → Y)
    {S : Set P} (hS : IsPreconnected S)
    (hlocal : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, f q = f p) {p q : P} (hp : p ∈ S) (hq : q ∈ S) :
    f q = f p := by
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let A : Set S := {v | f v.1 = f p}
  have hloc (v : S) : ∀ᶠ w : S in 𝓝 v, f w.1 = f v.1 :=
    continuous_subtype_val.continuousAt.tendsto.eventually (hlocal v.1 v.2)
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun v hv =>
    (hloc v).mono fun _ he => he.trans hv
  have hc : IsClosed A := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun v hv =>
    (hloc v).mono fun _ he h => hv (he.symm.trans h))
  have ha : A = univ := (show IsClopen A from ⟨hc, ho⟩).eq_univ ⟨⟨p, hp⟩, rfl⟩
  have hmem : (⟨q, hq⟩ : S) ∈ A := by rw [ha]; exact mem_univ _
  exact hmem

end MaxwellFiniteFibers

end


section

/-!
# Polynomial description of Maxwell's degenerate equilibria

The free variables are the charges and their sites. The witness variables
are the critical point, the positive inverse distances, and a nonzero vector
in the kernel of the spatial derivative. The kernel vector keeps the
degree of the equations at most nine.
-/

open scoped BigOperators

namespace MaxwellAlgebraic

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Parameters (n : ℕ) := Fin n ⊕ (Fin n × Fin 3)
abbrev Witnesses (n : ℕ) := (Fin 3 ⊕ Fin n) ⊕ Fin 3
abbrev Variables (n : ℕ) := Parameters n ⊕ Witnesses n
abbrev Poly (n : ℕ) := MvPolynomial (Variables n) ℤ

section Polynomials

open MvPolynomial

variable {n : ℕ}

noncomputable def charge (j : Fin n) : Poly n := X (.inl (.inl j))
noncomputable def site (j : Fin n) (i : Fin 3) : Poly n := X (.inl (.inr (j, i)))
noncomputable def position (i : Fin 3) : Poly n := X (.inr (.inl (.inl i)))
noncomputable def inverseDistance (j : Fin n) : Poly n := X (.inr (.inl (.inr j)))
noncomputable def kernelVector (i : Fin 3) : Poly n := X (.inr (.inr i))

noncomputable def displacement (j : Fin n) (i : Fin 3) : Poly n := position i - site j i

noncomputable def distanceEquation (j : Fin n) : Poly n :=
  inverseDistance j ^ 2 * (∑ i, displacement j i ^ 2) - 1

noncomputable def forceEquation (i : Fin 3) : Poly n :=
  ∑ j : Fin n, charge j * inverseDistance j ^ 3 * displacement j i

noncomputable def kernelEquation (i : Fin 3) : Poly n :=
  ∑ j : Fin n, charge j * (inverseDistance j ^ 3 * kernelVector i -
    C 3 * inverseDistance j ^ 5 * displacement j i *
      (∑ k, displacement j k * kernelVector k))

noncomputable def kernelNonzero : Poly n := ∑ i, kernelVector i ^ 2

abbrev Tests (n : ℕ) := (Fin n ⊕ Fin n) ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Unit)

noncomputable def testPolynomial : Tests n → Poly n :=
  Sum.elim (Sum.elim inverseDistance distanceEquation)
    (Sum.elim (Sum.elim forceEquation kernelEquation) (fun _ => kernelNonzero))

theorem test_count (n : ℕ) : Fintype.card (Tests n) = 2*n+7 := by
  simp [Tests]
  omega

theorem parameter_witness_count (n : ℕ) :
    Fintype.card (Parameters n) = 4*n ∧ Fintype.card (Witnesses n) = n+6 := by
  simp [Parameters, Witnesses]
  omega

private theorem degree_sum_le {ι : Type*} [Fintype ι] {f : ι → Poly n} {d : ℕ}
    (h : ∀ i, (f i).totalDegree ≤ d) : (∑ i, f i).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun i _ => h i

private theorem degree_mul_le {P Q : Poly n} {d e : ℕ}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ e) :
    (P*Q).totalDegree ≤ d+e :=
  (totalDegree_mul P Q).trans (Nat.add_le_add hP hQ)

private theorem degree_sub_le {P Q : Poly n} {d : ℕ}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    (P-Q).totalDegree ≤ d :=
  (totalDegree_sub P Q).trans (max_le hP hQ)

private theorem degree_displacement (j : Fin n) (i : Fin 3) :
    (displacement j i).totalDegree ≤ 1 :=
  degree_sub_le (by simp [position]) (by simp [site])

theorem degree_distanceEquation (j : Fin n) : (distanceEquation j).totalDegree ≤ 4 := by
  apply degree_sub_le ?_ (by simp)
  exact degree_mul_le (d := 2) (e := 2) (by simp [inverseDistance]) <|
    degree_sum_le fun i => (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left _ (degree_displacement j i))

theorem degree_forceEquation (i : Fin 3) : (forceEquation (n := n) i).totalDegree ≤ 5 :=
  degree_sum_le fun j => degree_mul_le (d := 4) (e := 1)
    (degree_mul_le (d := 1) (e := 3) (by simp [charge]) (by simp [inverseDistance]))
    (degree_displacement j i)

theorem degree_kernelEquation (i : Fin 3) : (kernelEquation (n := n) i).totalDegree ≤ 9 := by
  apply degree_sum_le
  intro j
  apply degree_mul_le (d := 1) (e := 8) (by simp [charge])
  apply degree_sub_le
  · exact (degree_mul_le (d := 3) (e := 1) (by simp [inverseDistance])
      (by simp [kernelVector])).trans (by decide)
  · apply degree_mul_le (d := 6) (e := 2)
    · exact degree_mul_le (d := 5) (e := 1)
        (degree_mul_le (d := 0) (e := 5) (totalDegree_C (3 : ℤ)).le (by simp [inverseDistance]))
        (degree_displacement j i)
    · exact degree_sum_le fun k => degree_mul_le (d := 1) (e := 1)
        (degree_displacement j k) (by simp [kernelVector])

theorem degree_testPolynomial (t : Tests n) : (testPolynomial t).totalDegree ≤ 9 := by
  rcases t with (j | j) | ((i | i) | ⟨⟩)
  · simp [testPolynomial, inverseDistance]
  · exact (degree_distanceEquation j).trans (by decide)
  · exact (degree_forceEquation i).trans (by decide)
  · exact degree_kernelEquation i
  · have h : (kernelNonzero (n := n)).totalDegree ≤ 2 :=
      degree_sum_le fun i => by simp [kernelVector]
    exact h.trans (by decide)

end Polynomials

section Evaluation

variable {n : ℕ}

def parameterValues (q : Fin n → ℝ) (a : Fin n → Space) : Parameters n → ℝ :=
  Sum.elim q (fun ji => a ji.1 ji.2)

def witnessValues (x : Space) (u : Fin n → ℝ) (v : Space) : Witnesses n → ℝ :=
  Sum.elim (Sum.elim x u) v

def values (q : Fin n → ℝ) (a : Fin n → Space) (x : Space)
    (u : Fin n → ℝ) (v : Space) : Variables n → ℝ :=
  Sum.elim (parameterValues q a) (witnessValues x u v)

noncomputable def evaluate (q : Fin n → ℝ) (a : Fin n → Space) (x : Space)
    (u : Fin n → ℝ) (v : Space) : Poly n →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (values q a x u v)

noncomputable def forceWithInverse (q : Fin n → ℝ) (a : Fin n → Space)
    (x : Space) (u : Fin n → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, q j * u j ^ 3 * (x i - a j i)

noncomputable def derivativeWithInverse (q : Fin n → ℝ) (a : Fin n → Space)
    (x : Space) (u : Fin n → ℝ) (v : Space) (i : Fin 3) : ℝ :=
  ∑ j, q j * (u j ^ 3 * v i -
    3 * u j ^ 5 * (x i - a j i) * (∑ k, (x k - a j k) * v k))

theorem evaluate_distanceEquation (q : Fin n → ℝ) (a : Fin n → Space)
    (x : Space) (u : Fin n → ℝ) (v : Space) (j : Fin n) :
    evaluate q a x u v (distanceEquation j) = u j ^ 2 * ‖x - a j‖ ^ 2 - 1 := by
  simp [evaluate, values, parameterValues, witnessValues, distanceEquation, inverseDistance, displacement, position, site,
    EuclideanSpace.real_norm_sq_eq]

theorem evaluate_forceEquation (q : Fin n → ℝ) (a : Fin n → Space)
    (x : Space) (u : Fin n → ℝ) (v : Space) (i : Fin 3) :
    evaluate q a x u v (forceEquation i) = forceWithInverse q a x u i := by
  simp [evaluate, values, parameterValues, witnessValues, forceEquation, forceWithInverse, displacement, position, site,
    charge, inverseDistance]

theorem evaluate_kernelEquation (q : Fin n → ℝ) (a : Fin n → Space)
    (x : Space) (u : Fin n → ℝ) (v : Space) (i : Fin 3) :
    evaluate q a x u v (kernelEquation i) = derivativeWithInverse q a x u v i := by
  simp [evaluate, values, parameterValues, witnessValues, kernelEquation, derivativeWithInverse, displacement, position,
    site, charge, inverseDistance, kernelVector]

theorem evaluate_kernelNonzero (q : Fin n → ℝ) (a : Fin n → Space)
    (x : Space) (u : Fin n → ℝ) (v : Space) :
    evaluate q a x u v kernelNonzero = ‖v‖ ^ 2 := by
  simp [evaluate, values, parameterValues, witnessValues, kernelNonzero, kernelVector, EuclideanSpace.real_norm_sq_eq]

theorem inverse_of_distanceEquation {u r : ℝ} (hu : 0 < u) (hr : 0 ≤ r)
    (h : u ^ 2 * r ^ 2 - 1 = 0) : u = r⁻¹ := by
  have hsq : (u*r)^2 = 1^2 := by rw [mul_pow]; linarith
  have hmul := (sq_eq_sq₀ (mul_nonneg hu.le hr) (by norm_num : (0 : ℝ) ≤ 1)).1 hsq
  have hr' : r ≠ 0 := by
    intro hz
    simp [hz] at hmul
  simpa [one_div] using (eq_div_iff hr').2 hmul

def Satisfies (q : Fin n → ℝ) (a : Fin n → Space) (x : Space)
    (u : Fin n → ℝ) (v : Space) : Prop :=
  (∀ j, 0 < evaluate q a x u v (inverseDistance j)) ∧
  (∀ j, evaluate q a x u v (distanceEquation j) = 0) ∧
  (∀ i, evaluate q a x u v (forceEquation i) = 0) ∧
  (∀ i, evaluate q a x u v (kernelEquation i) = 0) ∧
  0 < evaluate q a x u v kernelNonzero

theorem satisfies_iff (q : Fin n → ℝ) (a : Fin n → Space) (x : Space)
    (u : Fin n → ℝ) (v : Space) :
    Satisfies q a x u v ↔ (∀ j, x ≠ a j) ∧ (∀ j, u j = ‖x - a j‖⁻¹) ∧
      (∀ i, forceWithInverse q a x u i = 0) ∧
      (∀ i, derivativeWithInverse q a x u v i = 0) ∧ v ≠ 0 := by
  simp only [Satisfies, evaluate_distanceEquation, evaluate_forceEquation,
    evaluate_kernelEquation, evaluate_kernelNonzero, show ∀ j,
      evaluate q a x u v (inverseDistance j) = u j by simp [evaluate, values, parameterValues, witnessValues, inverseDistance]]
  constructor
  · rintro ⟨hu, hr, hf, hd, hv⟩
    refine ⟨fun j h => ?_, fun j => inverse_of_distanceEquation (hu j) (norm_nonneg _) (hr j),
      hf, hd, fun h => ?_⟩
    · have hbad := hr j
      simp [h] at hbad
    · simp [h] at hv
  · rintro ⟨hr, hu, hf, hd, hv⟩
    have hpos (j : Fin n) : 0 < ‖x - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hr j))
    refine ⟨fun j => hu j ▸ inv_pos.mpr (hpos j), fun j => ?_, hf, hd,
      pow_pos (norm_pos_iff.mpr hv) _⟩
    rw [hu j, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hpos j).ne'), sub_self]

end Evaluation

section Analysis

open Filter Set InnerProductSpace
open scoped ContDiff Gradient InnerProductSpace Topology

variable {n : ℕ}

/-- The point-charge potential from the Maxwell statement. -/
noncomputable def potential (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) : ℝ :=
  ∑ j, q j / dist x (a j)

def equilibria (q : Fin n → ℝ) (a : Fin n → Space) : Set Space :=
  {x | x ∉ range a ∧ ∇ (potential q a) x = 0}

def HasNondegenerateHessianAt (V : Space → ℝ) (x : Space) : Prop :=
  ∀ v ≠ 0, ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0

private noncomputable def kernel (y : Space) : Space := (‖y‖ ^ 3)⁻¹ • y

private noncomputable def force (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) : Space :=
  ∑ j, q j • kernel (x - a j)

-- The norm, Coulomb-kernel and Hessian derivative calculations are adapted
-- from the accepted Maxwell probability proof (PR #193414).
private theorem normDerivative {y : Space} (hy : y ≠ 0) :
    HasFDerivAt (fun z : Space => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hr := norm_ne_zero_iff.mpr hy
  have hs : HasFDerivAt (fun z : Space => ‖z‖^2) (2 • innerSL ℝ y) y := by
    simpa using (hasFDerivAt_id y).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hr) using 1
  · funext z
    simp [Real.sqrt_sq (norm_nonneg z)]
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

private theorem kernelDerivative {y : Space} (hy : y ≠ 0) :
    HasFDerivAt kernel
      ((‖y‖^3)⁻¹ • ContinuousLinearMap.id ℝ Space +
        (-(3 / ‖y‖^5)) • (innerSL ℝ y).smulRight y) y := by
  have hr := norm_ne_zero_iff.mpr hy
  have hpow : HasFDerivAt (fun z : Space => ‖z‖^3) ((3 * ‖y‖) • innerSL ℝ y) y := by
    convert! (normDerivative hy).pow 3 using 1
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, smul_smul]
    congr 1
    norm_num
    field_simp
  have hi := (hasDerivAt_inv (pow_ne_zero 3 hr)).comp_hasFDerivAt y hpow
  have h := hi.smul (hasFDerivAt_id y)
  change HasFDerivAt kernel
    ((‖y‖^3)⁻¹ • ContinuousLinearMap.id ℝ Space +
      ((-((‖y‖^3)^2)⁻¹) • ((3 * ‖y‖) • innerSL ℝ y)).smulRight y) y at h
  have hc : -((‖y‖^3)^2)⁻¹ * (3 * ‖y‖) = -(3 / ‖y‖^5) := by
    field_simp
  rw [smul_smul, hc] at h
  convert h using 1
  ext v
  simp [smul_smul]

private theorem forceDerivative (q : Fin n → ℝ) (a : Fin n → Space)
    {x : Space} (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (force q a) x = ∑ j, q j • fderiv ℝ kernel (x-a j) := by
  have hterm (j : Fin n) :=
    ((kernelDerivative (sub_ne_zero.mpr (hx j))).comp x
      ((hasFDerivAt_id x).sub_const (a j))).const_smul (q j)
  have hkernel (j : Fin n) := (kernelDerivative (sub_ne_zero.mpr (hx j))).fderiv
  have hD := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)).fderiv
  change fderiv ℝ (fun y : Space => ∑ j, q j • kernel (y - a j)) x = _
  simpa only [Pi.smul_apply, Function.comp_apply, id_eq, ContinuousLinearMap.comp_id,
    hkernel] using hD

private theorem sumCoordinate {ι : Type*} (s : Finset ι) (z : ι → Space) (i : Fin 3) :
    (∑ j ∈ s, z j) i = ∑ j ∈ s, z j i :=
  map_sum (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) i) z s

private theorem forceCoordinate (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) (i : Fin 3) :
    force q a x i = forceWithInverse q a x (fun j => ‖x - a j‖⁻¹) i := by
  simp only [force, kernel, forceWithInverse, sumCoordinate, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, inv_pow, mul_assoc]

private theorem derivativeCoordinate (q : Fin n → ℝ) (a : Fin n → Space)
    {x : Space} (hx : ∀ j, x ≠ a j) (v : Space) (i : Fin 3) :
    fderiv ℝ (force q a) x v i =
      derivativeWithInverse q a x (fun j => ‖x - a j‖⁻¹) v i := by
  rw [forceDerivative q a hx]
  simp only [sum_apply, smul_apply, sumCoordinate,
    PiLp.smul_apply, smul_eq_mul, derivativeWithInverse, inv_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [(kernelDerivative (sub_ne_zero.mpr (hx j))).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply', conj_trivial]
  ring

private theorem gradient_neg_force (q : Fin n → ℝ) (a : Fin n → Space)
    {x : Space} (hx : x ∉ range a) : ∇ (potential q a) x = -force q a x := by
  have hterm (j : Fin n) : HasFDerivAt (fun z => q j / dist z (a j))
      ((-q j / dist x (a j)^3) • innerSL ℝ (x - a j)) x := by
    have hn : x - a j ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨j, h.symm⟩)
    have hdist : HasFDerivAt (fun z => dist z (a j))
        ((dist x (a j))⁻¹ • innerSL ℝ (x - a j)) x := by
      simpa only [dist_eq_norm, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (normDerivative hn).comp x ((hasFDerivAt_id x).sub_const (a j))
    have hr : dist x (a j) ≠ 0 := by simpa [dist_eq_norm] using norm_ne_zero_iff.mpr hn
    convert! ((hasDerivAt_inv hr).comp_hasFDerivAt x hdist).const_mul (q j) using 1
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  have hD : fderiv ℝ (potential q a) x = ∑ j, (-q j / dist x (a j)^3) • innerSL ℝ (x - a j) :=
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)).fderiv
  apply (toDual ℝ Space).injective
  rw [toDual_gradient]
  change fderiv ℝ (potential q a) x = innerSL ℝ (-force q a x)
  rw [hD, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [kernel, map_smul, dist_eq_norm, neg_smul, div_eq_mul_inv, smul_smul]

private noncomputable def dualInverse : StrongDual ℝ Space →L[ℝ] Space :=
  (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem hessian_via_gradient {V : Space → ℝ} {x : Space}
    (h : ContDiffAt ℝ 2 V x) (v w : Space) :
    iteratedFDeriv ℝ 2 V x ![v,w] = ⟪fderiv ℝ (∇ V) x v, w⟫_ℝ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (h.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hg := dualInverse.hasFDerivAt.comp x hd.hasFDerivAt
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ V) x v w = _
  change _ = ⟪fderiv ℝ (dualInverse ∘ fderiv ℝ V) x v, w⟫_ℝ
  rw [hg.fderiv, ContinuousLinearMap.comp_apply]
  exact (toDual_symm_apply (𝕜 := ℝ)).symm

private theorem hessian_force (q : Fin n → ℝ) (a : Fin n → Space)
    {x : Space} (hx : x ∉ range a) (v w : Space) :
    iteratedFDeriv ℝ 2 (potential q a) x ![v,w] = ⟪-fderiv ℝ (force q a) x v, w⟫_ℝ := by
  have hs : ContDiffAt ℝ 2 (potential q a) x := by
    apply ContDiffAt.sum
    intro j _
    have hn : x - a j ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨j, h.symm⟩)
    simp_rw [dist_eq_norm]
    exact contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).norm ℝ hn)
      (norm_ne_zero_iff.mpr hn)
  have heq : ∇ (potential q a) =ᶠ[𝓝 x] fun y => -force q a y := by
    filter_upwards [(finite_range a).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact gradient_neg_force q a hy
  rw [hessian_via_gradient hs, heq.fderiv_eq, fderiv_fun_neg, neg_apply]

theorem exists_polynomial_witness_iff_degenerate_equilibrium
    (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) :
    (∃ (u : Fin n → ℝ) (v : Space), Satisfies q a x u v) ↔
      x ∈ equilibria q a ∧ ¬ HasNondegenerateHessianAt (potential q a) x := by
  classical
  constructor
  · rintro ⟨u, v, h⟩
    obtain ⟨hx, hu, hf, hd, hv⟩ := (satisfies_iff q a x u v).1 h
    have hout : x ∉ range a := by rintro ⟨j, rfl⟩; exact hx j rfl
    have hu' : u = fun j => ‖x - a j‖⁻¹ := funext hu
    subst u
    have hf' : force q a x = 0 := by
      ext i
      simpa [forceCoordinate] using hf i
    have hd' : fderiv ℝ (force q a) x v = 0 := by
      ext i
      simpa [derivativeCoordinate q a hx v i] using hd i
    refine ⟨⟨hout, by rw [gradient_neg_force q a hout, hf', neg_zero]⟩, ?_⟩
    intro hreg
    obtain ⟨w, hw⟩ := hreg v hv
    rw [hessian_force q a hout, hd', neg_zero, inner_zero_left] at hw
    exact hw rfl
  · rintro ⟨⟨hout, hgrad⟩, hdeg⟩
    have hx (j : Fin n) : x ≠ a j := fun h => hout ⟨j, h.symm⟩
    rw [gradient_neg_force q a hout, neg_eq_zero] at hgrad
    have hdeg' : ∃ v ≠ 0, ∀ w, iteratedFDeriv ℝ 2 (potential q a) x ![v,w] = 0 := by
      by_contra hnone
      apply hdeg
      intro v hv
      by_contra hnone'
      exact hnone ⟨v, hv, fun w => of_not_not fun h => hnone' ⟨w, h⟩⟩
    obtain ⟨v, hv, hzero⟩ := hdeg'
    let z := fderiv ℝ (force q a) x v
    have hz : z = 0 := by
      have h := hzero z
      rw [hessian_force q a hout, ← show z = fderiv ℝ (force q a) x v from rfl,
        inner_neg_left, neg_eq_zero, inner_self_eq_zero] at h
      exact h
    refine ⟨fun j => ‖x - a j‖⁻¹, v, (satisfies_iff q a x _ v).2 ⟨hx, fun _ => rfl, ?_, ?_, hv⟩⟩
    · intro i
      rw [← forceCoordinate, hgrad, PiLp.zero_apply]
    · intro i
      rw [← derivativeCoordinate q a hx, show fderiv ℝ (force q a) x v = 0 from hz,
        PiLp.zero_apply]

end Analysis

section SingleBlock

variable {n : ℕ}

def strictlyPositive : Tests n → Bool
  | .inl (.inl _) => true
  | .inl (.inr _) => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true

def testHolds (p : Parameters n → ℝ) (w : Witnesses n → ℝ) (t : Tests n) : Prop :=
  let e := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Sum.elim p w) (testPolynomial t)
  if strictlyPositive t then 0 < e else e = 0

theorem all_tests_iff_satisfies (q : Fin n → ℝ) (a : Fin n → Space)
    (x : Space) (u : Fin n → ℝ) (v : Space) :
    (∀ t, testHolds (parameterValues q a) (witnessValues x u v) t) ↔ Satisfies q a x u v := by
  constructor
  · intro h
    exact ⟨fun j => h (.inl (.inl j)), fun j => h (.inl (.inr j)),
      fun i => h (.inr (.inl (.inl i))), fun i => h (.inr (.inl (.inr i))), h (.inr (.inr ()))⟩
  · rintro ⟨hu, hr, hf, hd, hv⟩ t
    rcases t with (j | j) | ((i | i) | ⟨⟩)
    · exact hu j
    · exact hr j
    · exact hf i
    · exact hd i
    · exact hv

/-- A single existential block over `n + 6` reals detects whether the
configuration has any degenerate equilibrium. -/
theorem exists_sign_test_witness_iff (q : Fin n → ℝ) (a : Fin n → Space) :
    (∃ w : Witnesses n → ℝ, ∀ t, testHolds (parameterValues q a) w t) ↔
      ∃ x ∈ equilibria q a, ¬ HasNondegenerateHessianAt (potential q a) x := by
  constructor
  · rintro ⟨w, hw⟩
    let x : Space := WithLp.toLp 2 (fun i => w (.inl (.inl i)))
    let u : Fin n → ℝ := fun j => w (.inl (.inr j))
    let v : Space := WithLp.toLp 2 (fun i => w (.inr i))
    have hvalues : witnessValues x u v = w := by
      funext t
      rcases t with (i | j) | i <;> rfl
    rw [← hvalues] at hw
    obtain ⟨hx, hd⟩ := (exists_polynomial_witness_iff_degenerate_equilibrium q a x).1
      ⟨u, v, (all_tests_iff_satisfies q a x u v).1 hw⟩
    exact ⟨x, hx, hd⟩
  · rintro ⟨x, hx, hd⟩
    obtain ⟨u, v, hw⟩ := (exists_polynomial_witness_iff_degenerate_equilibrium q a x).2 ⟨hx, hd⟩
    exact ⟨witnessValues x u v, (all_tests_iff_satisfies q a x u v).2 hw⟩

end SingleBlock

section SignedWitnesses

variable {n : ℕ}

def flipSigns (s : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if s i then -x i else x i

def SignedWitness (q : Fin n → ℝ) (a : Fin n → Space) (x : Space)
    (u : Fin n → ℝ) (v : Space) : Prop :=
  (∀ j, u j ^ 2 * ‖x - a j‖ ^ 2 - 1 = 0) ∧
  (∀ i, forceWithInverse q a x u i = 0) ∧
  (∀ i, derivativeWithInverse q a x u v i = 0) ∧ v ≠ 0

private theorem signedWitness_flip_iff (s : Fin n → Bool) (q : Fin n → ℝ) (a : Fin n → Space)
    (x : Space) (u : Fin n → ℝ) (v : Space) :
    SignedWitness (flipSigns s q) a x (flipSigns s u) v ↔ SignedWitness q a x u v := by
  have hsq (j : Fin n) : (flipSigns s u j)^2 = (u j)^2 := by
    unfold flipSigns
    split_ifs <;> simp
  have hf (i : Fin 3) : forceWithInverse (flipSigns s q) a x (flipSigns s u) i =
      forceWithInverse q a x u i := by
    unfold forceWithInverse
    apply Finset.sum_congr rfl
    intro j _
    unfold flipSigns
    split_ifs <;> ring
  have hd (i : Fin 3) : derivativeWithInverse (flipSigns s q) a x (flipSigns s u) v i =
      derivativeWithInverse q a x u v i := by
    unfold derivativeWithInverse
    apply Finset.sum_congr rfl
    intro j _
    unfold flipSigns
    split_ifs <;> ring
  simp only [SignedWitness, hsq, hf, hd]

/-- Dropping the positivity test on the inverse distances corresponds
exactly to allowing each charge to change sign. -/
theorem exists_signed_witness_iff_sign_flips (q : Fin n → ℝ) (a : Fin n → Space) (x : Space) :
    (∃ (u : Fin n → ℝ) (v : Space), SignedWitness q a x u v) ↔
      ∃ s : Fin n → Bool, x ∈ equilibria (flipSigns s q) a ∧
        ¬ HasNondegenerateHessianAt (potential (flipSigns s q) a) x := by
  classical
  constructor
  · rintro ⟨u, v, hu⟩
    let s (j : Fin n) := decide (u j < 0)
    have habs (j : Fin n) : flipSigns s u j = |u j| := by
      simp only [s, flipSigns, decide_eq_true_eq]
      split_ifs with h
      · exact (abs_of_neg h).symm
      · exact (abs_of_nonneg (le_of_not_gt h)).symm
    have hpos (j : Fin n) : 0 < flipSigns s u j := by
      rw [habs, abs_pos]
      intro hz
      have h := hu.1 j
      simp [hz] at h
    have hsigned := (signedWitness_flip_iff s q a x u v).2 hu
    refine ⟨s, (exists_polynomial_witness_iff_degenerate_equilibrium _ a x).1 ⟨flipSigns s u, v, ?_⟩⟩
    refine ⟨fun j => ?_, fun j => ?_, fun i => ?_, fun i => ?_, ?_⟩
    · simpa [evaluate, values, parameterValues, witnessValues, inverseDistance] using hpos j
    · rw [evaluate_distanceEquation]
      exact hsigned.1 j
    · rw [evaluate_forceEquation]
      exact hsigned.2.1 i
    · rw [evaluate_kernelEquation]
      exact hsigned.2.2.1 i
    · rw [evaluate_kernelNonzero]
      exact pow_pos (norm_pos_iff.mpr hsigned.2.2.2) _
  · rintro ⟨s, hs⟩
    obtain ⟨u, v, h⟩ := (exists_polynomial_witness_iff_degenerate_equilibrium _ a x).2 hs
    have hsign : SignedWitness (flipSigns s q) a x u v := by
      obtain ⟨_, hdist, hf, hd, hv⟩ := h
      simp only [evaluate_distanceEquation] at hdist
      simp only [evaluate_forceEquation] at hf
      simp only [evaluate_kernelEquation] at hd
      simp only [evaluate_kernelNonzero] at hv
      exact ⟨hdist, hf, hd, fun hzero => by simp [hzero] at hv⟩
    have herr := (signedWitness_flip_iff s (flipSigns s q) a x u v).2 hsign
    have hcancel : flipSigns s (flipSigns s q) = q := by
      funext i
      unfold flipSigns
      split_ifs <;> simp
    rw [hcancel] at herr
    exact ⟨flipSigns s u, v, herr⟩

end SignedWitnesses

section EquilibriumContinuation

open Filter Set Metric InnerProductSpace
open scoped ContDiff Gradient InnerProductSpace Topology ENat

variable {n : ℕ}

abbrev Configuration (n : ℕ) := (Fin n → ℝ) × (Fin n → Space)

abbrev equilibriumFiber (p : Configuration n) : Set Space := equilibria p.1 p.2

private noncomputable def jointForce (z : Configuration n × Space) : Space :=
  force z.1.1 z.1.2 z.2

private theorem mem_fiber_iff {p : Configuration n} {x : Space} :
    x ∈ equilibriumFiber p ↔ (∀ i, x ≠ p.2 i) ∧ jointForce (p, x) = 0 := by
  have hr : x ∉ range p.2 ↔ ∀ i, x ≠ p.2 i := by
    constructor
    · exact fun h i he => h ⟨i, he.symm⟩
    · intro h
      rintro ⟨i, rfl⟩
      exact h i rfl
  change (x ∉ range p.2 ∧ ∇ (potential p.1 p.2) x = 0) ↔ _
  rw [← hr]
  apply and_congr_right
  intro hx
  rw [gradient_neg_force p.1 p.2 hx, neg_eq_zero]
  rfl

private theorem kernel_contDiffAt {y : Space} (hy : y ≠ 0) : ContDiffAt ℝ 1 kernel y := by
  have hn : ContDiffAt ℝ 1 (fun z : Space => ‖z‖) y := contDiffAt_id.norm ℝ hy
  exact ((hn.pow 3).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))).smul contDiffAt_id

private theorem isOpen_away : IsOpen {z : Configuration n × Space | ∀ i, z.2 ≠ z.1.2 i} := by
  have heq : {z : Configuration n × Space | ∀ i, z.2 ≠ z.1.2 i} =
      ⋂ i : Fin n, {z : Configuration n × Space | z.2 ≠ z.1.2 i} := by ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun continuous_snd
    ((continuous_apply i).comp (continuous_snd.comp continuous_fst))

private theorem jointForce_contDiffAt {z : Configuration n × Space}
    (hz : ∀ i, z.2 ≠ z.1.2 i) : ContDiffAt ℝ 1 jointForce z := by
  change ContDiffAt ℝ 1 (fun v : Configuration n × Space => ∑ i, v.1.1 i • kernel (v.2 - v.1.2 i)) z
  apply ContDiffAt.sum
  intro i _
  have hq : ContDiffAt ℝ 1 (fun v : Configuration n × Space => v.1.1 i) z := by fun_prop
  have hd : ContDiffAt ℝ 1 (fun v : Configuration n × Space => v.2 - v.1.2 i) z := by fun_prop
  have hk : ContDiffAt ℝ 1 (fun v : Configuration n × Space => kernel (v.2 - v.1.2 i)) z :=
    (kernel_contDiffAt (sub_ne_zero.mpr (hz i))).fun_comp z hd
  exact hq.smul hk

private theorem spatialDerivative_eq (p : Configuration n) (x : Space) (hx : ∀ i, x ≠ p.2 i) :
    fderiv ℝ jointForce (p, x) ∘L ContinuousLinearMap.inr ℝ (Configuration n) Space =
      fderiv ℝ (force p.1 p.2) x := by
  have hinc : HasFDerivAt (fun y : Space => (p, y))
      (ContinuousLinearMap.inr ℝ (Configuration n) Space) x := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  have hf := (jointForce_contDiffAt (z := (p, x)) hx).differentiableAt one_ne_zero
  exact (hf.hasFDerivAt.comp x hinc).fderiv.symm

private theorem forceDerivative_invertible (p : Configuration n) {x : Space}
    (hx : x ∉ range p.2) (hreg : HasNondegenerateHessianAt (potential p.1 p.2) x) :
    (fderiv ℝ (force p.1 p.2) x).IsInvertible := by
  let L := fderiv ℝ (force p.1 p.2) x
  have hker : ∀ v, L v = 0 → v = 0 := by
    intro v hv
    by_contra hn
    obtain ⟨w, hw⟩ := hreg v hn
    rw [hessian_force p.1 p.2 hx, show fderiv ℝ (force p.1 p.2) x v = 0 from hv,
      neg_zero, inner_zero_left] at hw
    exact hw rfl
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr hker
  have hj : Function.Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hj), rfl⟩

theorem hasLocalBranch_of_nondegenerate (p : Configuration n) (x : Space)
    (hx : x ∈ equilibriumFiber p) (hreg : HasNondegenerateHessianAt (potential p.1 p.2) x) :
    MaxwellFiniteFibers.HasLocalBranch equilibriumFiber p x := by
  have ⟨haway, hz⟩ := mem_fiber_iff.mp hx
  have hc := jointForce_contDiffAt (z := (p, x)) haway
  have hi : (fderiv ℝ jointForce (p, x) ∘L
      ContinuousLinearMap.inr ℝ (Configuration n) Space).IsInvertible := by
    rw [spatialDerivative_eq p x haway]
    exact forceDerivative_invertible p hx.1 hreg
  let b := hc.implicitFunction one_ne_zero hi
  have hb : b p = x := hc.implicitFunction_apply_self one_ne_zero hi
  have hbc : ContinuousAt b p := (hc.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  have hbc' : Tendsto (fun q => (q, b q)) (𝓝 p) (𝓝 (p, x)) := by
    exact tendsto_id.prodMk_nhds (by simpa only [hb] using hbc.tendsto)
  refine ⟨b, hb, hbc, ?_, ?_⟩
  · have haway' := hbc'.eventually ((isOpen_away (n := n)).mem_nhds haway)
    filter_upwards [haway', hc.eventually_apply_implicitFunction one_ne_zero hi] with q hq hzero
    exact mem_fiber_iff.mpr ⟨hq, hzero.trans hz⟩
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with z hq hz'
    have hzero := (mem_fiber_iff.mp hz').2
    exact hq.mp (hzero.trans hz.symm)

def nondegenerateFiber (p : Configuration n) : Set Space :=
  {x ∈ equilibriumFiber p | HasNondegenerateHessianAt (potential p.1 p.2) x}

/-- Any finite number of nondegenerate equilibria persists under small
perturbations, including at configurations with zero total charge. -/
theorem eventually_encard_ge_of_nondegenerate (p : Configuration n) (k : ℕ)
    (hk : (k : ℕ∞) ≤ (nondegenerateFiber p).encard) :
    ∀ᶠ q in 𝓝 p, (k : ℕ∞) ≤ (equilibriumFiber q).encard :=
  MaxwellFiniteFibers.eventually_le_encard_of_local_branches equilibriumFiber p
    (nondegenerateFiber p) (fun x hx => hasLocalBranch_of_nondegenerate p x hx.1 hx.2) k hk

private noncomputable def otherCharges (i : Fin n) (z : Configuration n × Space) : Space :=
  ∑ j ∈ Finset.univ.erase i, z.1.1 j • kernel (z.2 - z.1.2 j)

private theorem otherCharges_continuousAt_site (p : Configuration n) (hinj : Function.Injective p.2)
    (i : Fin n) : ContinuousAt (otherCharges i) (p, p.2 i) := by
  unfold otherCharges
  apply tendsto_finsetSum
  intro j hj
  have hij := Ne.symm (Finset.mem_erase.mp hj).1
  have hn : p.2 i - p.2 j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hinj h))
  have hd : ContinuousAt (fun z : Configuration n × Space => z.2 - z.1.2 j) (p, p.2 i) := by fun_prop
  have hq : ContinuousAt (fun z : Configuration n × Space => z.1.1 j) (p, p.2 i) := by fun_prop
  have hk : ContinuousAt (fun z : Configuration n × Space => kernel (z.2 - z.1.2 j)) (p, p.2 i) :=
    ContinuousAt.comp' (f := fun z : Configuration n × Space => z.2 - z.1.2 j)
      (g := kernel) (kernel_contDiffAt hn).continuousAt hd
  exact (hq.smul hk).tendsto

private theorem norm_charge_kernel_mul_sq (q : ℝ) {y : Space} (hy : y ≠ 0) :
    ‖y‖^2 * ‖q • kernel y‖ = |q| := by
  have hn := norm_pos_iff.mpr hy
  rw [norm_smul, kernel, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hn _))]
  field_simp

private theorem eventually_no_equilibrium_at_site (p : Configuration n)
    (hinj : Function.Injective p.2) (hq : ∀ i, p.1 i ≠ 0) (i : Fin n) :
    ∀ᶠ z : Configuration n × Space in 𝓝 (p, p.2 i), z.2 ∉ equilibriumFiber z.1 := by
  let A : Configuration n × Space → ℝ := fun z => ‖z.2-z.1.2 i‖^2 * ‖otherCharges i z‖
  let B : Configuration n × Space → ℝ := fun z => |z.1.1 i|
  have hOther := otherCharges_continuousAt_site p hinj i
  have hdiff : ContinuousAt (fun z : Configuration n × Space => z.2 - z.1.2 i) (p, p.2 i) := by
    fun_prop
  have hA : ContinuousAt A (p, p.2 i) := (hdiff.norm.pow 2).mul hOther.norm
  have hB : ContinuousAt B (p, p.2 i) := by unfold B; fun_prop
  have hlt : A (p, p.2 i) < B (p, p.2 i) := by
    simpa [A, B] using abs_pos.mpr (hq i)
  filter_upwards [hA.eventually_lt hB hlt] with z hz
  intro hroot
  obtain ⟨haway, hF⟩ := mem_fiber_iff.mp hroot
  change (∑ j, z.1.1 j • kernel (z.2 - z.1.2 j)) = 0 at hF
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hF
  have hbalance : otherCharges i z = -(z.1.1 i • kernel (z.2 - z.1.2 i)) :=
    add_eq_zero_iff_eq_neg.mp hF
  have he : A z = B z := by
    unfold A B
    rw [hbalance, norm_neg, norm_charge_kernel_mul_sq _ (sub_ne_zero.mpr (haway i))]
  exact (ne_of_lt hz) he

private theorem eventually_no_equilibrium (p : Configuration n)
    (hinj : Function.Injective p.2) (hq : ∀ i, p.1 i ≠ 0) {x : Space}
    (hx : x ∉ equilibriumFiber p) :
    ∀ᶠ z : Configuration n × Space in 𝓝 (p, x), z.2 ∉ equilibriumFiber z.1 := by
  by_cases hs : x ∈ range p.2
  · obtain ⟨i, rfl⟩ := hs
    exact eventually_no_equilibrium_at_site p hinj hq i
  · have haway (i : Fin n) : x ≠ p.2 i := fun h => hs ⟨i, h.symm⟩
    have hf : jointForce (p, x) ≠ 0 := fun h => hx (mem_fiber_iff.mpr ⟨haway, h⟩)
    have hc := (jointForce_contDiffAt (z := (p, x)) haway).continuousAt
    exact (hc.eventually_ne hf).mono fun _ hz h => hz (mem_fiber_iff.mp h).2

private theorem kernel_smul_positive {s : ℝ} (hs : 0 < s) (y : Space) :
    kernel (s • y) = (s⁻¹)^2 • kernel y := by
  by_cases hy : y = 0
  · simp [hy, kernel]
  have hr := norm_ne_zero_iff.mpr hy
  simp only [kernel, norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
  congr 1
  field_simp [hs.ne', hr]

private noncomputable def scaledForce (z : (Configuration n × ℝ) × Space) : Space :=
  ∑ j, z.1.1.1 j • kernel (z.2 - z.1.2 • z.1.1.2 j)

private theorem scaledForce_on_ray (p : Configuration n) {s : ℝ} (hs : 0 < s) (x : Space) :
    scaledForce ((p, s), s • x) = (s⁻¹)^2 • jointForce (p, x) := by
  simp only [scaledForce, jointForce, force, ← smul_sub, kernel_smul_positive hs, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm (p.1 j) _ _

private theorem scaledForce_continuousAt_zero (p : Configuration n) {u : Space} (hu : u ≠ 0) :
    ContinuousAt scaledForce ((p, 0), u) := by
  unfold scaledForce
  apply tendsto_finsetSum
  intro j _
  have hq : ContinuousAt (fun z : (Configuration n × ℝ) × Space => z.1.1.1 j) ((p, 0), u) := by
    fun_prop
  have hd : ContinuousAt (fun z : (Configuration n × ℝ) × Space => z.2 - z.1.2 • z.1.1.2 j)
      ((p, 0), u) := by fun_prop
  have hk : ContinuousAt kernel (u - (0 : ℝ) • p.2 j) := by
    simpa only [zero_smul, sub_zero] using (kernel_contDiffAt hu).continuousAt
  have hk' : ContinuousAt (fun z : (Configuration n × ℝ) × Space =>
      kernel (z.2 - z.1.2 • z.1.1.2 j)) ((p, 0), u) :=
    ContinuousAt.comp' (f := fun z : (Configuration n × ℝ) × Space => z.2 - z.1.2 • z.1.1.2 j)
      (g := kernel) hk hd
  exact (hq.smul hk').tendsto

private theorem eventually_scaledForce_nonzero (p : Configuration n) (hQ : (∑ j, p.1 j) ≠ 0) :
    ∀ᶠ h : Configuration n × ℝ in 𝓝 (p, 0), ∀ u ∈ sphere (0 : Space) 1, scaledForce (h, u) ≠ 0 := by
  apply (isCompact_sphere (0 : Space) 1).eventually_forall_of_forall_eventually
  intro u hu
  have hun : ‖u‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hu
  have hune : u ≠ 0 := by
    intro h
    simp [h] at hun
  have hvalue : scaledForce ((p, 0), u) = (∑ j, p.1 j) • u := by
    simp [scaledForce, kernel, hun, Finset.sum_smul]
  have hn : scaledForce ((p, 0), u) ≠ 0 := by
    rw [hvalue]
    exact smul_ne_zero hQ hune
  exact (scaledForce_continuousAt_zero p hune).eventually_ne hn

/-- A nonzero total charge excludes equilibria near infinity uniformly over
a neighborhood of the configuration. -/
theorem eventually_equilibria_bounded (p : Configuration n) (hQ : (∑ j, p.1 j) ≠ 0) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, equilibriumFiber q ⊆ closedBall (0 : Space) R := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (eventually_scaledForce_nonzero p hQ)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨1 + 1/ε, ?_⟩
  filter_upwards [hU] with q hq
  intro x hx
  by_contra hb
  have hR : 1 + 1/ε < ‖x‖ := lt_of_not_ge (by simpa only [mem_closedBall, dist_zero_right] using hb)
  have h₁ : 0 < 1 / ε := one_div_pos.mpr hε
  have hn : 0 < ‖x‖ := by linarith
  let s : ℝ := ‖x‖⁻¹
  have hs : 0 < s := inv_pos.mpr hn
  have hsε : s < ε := by
    have hlt : 1/ε < ‖x‖ := by linarith
    simpa [s, one_div] using one_div_lt_one_div_of_lt h₁ hlt
  have hsV : s ∈ V := hεV (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs] using hsε)
  have hunit : s • x ∈ sphere (0 : Space) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact inv_mul_cancel₀ hn.ne'
  have hnzero : scaledForce ((q, s), s • x) ≠ 0 := hUV ⟨hq, hsV⟩ (s • x) hunit
  have hzero := (mem_fiber_iff.mp hx).2
  rw [scaledForce_on_ray q hs x, hzero, smul_zero] at hnzero
  exact hnzero rfl

def RegularConfiguration (p : Configuration n) : Prop :=
  Function.Injective p.2 ∧ (∀ i, p.1 i ≠ 0) ∧ (∑ i, p.1 i) ≠ 0 ∧
    ∀ x ∈ equilibriumFiber p, HasNondegenerateHessianAt (potential p.1 p.2) x

theorem equilibria_encard_eventually_eq {p : Configuration n} (hp : RegularConfiguration p) :
    ∀ᶠ q in 𝓝 p, (equilibriumFiber q).encard = (equilibriumFiber p).encard := by
  obtain ⟨hinj, hq, hQ, hreg⟩ := hp
  obtain ⟨R, hR⟩ := eventually_equilibria_bounded p hQ
  exact MaxwellFiniteFibers.eventually_encard_eq_of_compact_fibers equilibriumFiber p
    (fun x hx => hasLocalBranch_of_nondegenerate p x hx (hreg x hx))
    (fun _ hx => eventually_no_equilibrium p hinj hq hx) (isCompact_closedBall _ _) hR

theorem equilibria_encard_eq_on_regular_component {C : Set (Configuration n)}
    (hC : IsPreconnected C) (hreg : ∀ p ∈ C, RegularConfiguration p)
    {p q : Configuration n} (hp : p ∈ C) (hq : q ∈ C) :
    (equilibriumFiber q).encard = (equilibriumFiber p).encard :=
  MaxwellFiniteFibers.eq_on_preconnected_of_eventually_eq (fun z => (equilibriumFiber z).encard)
    hC (fun z hz => equilibria_encard_eventually_eq (hreg z hz)) hp hq

end EquilibriumContinuation

end MaxwellAlgebraic

end


section

/-!
# Eliminating an auxiliary square root

The eliminant of `p` modulo `Y² = a` is the product of its evaluations
at the two square roots of `a`. When `a ≥ 0`, real solvability of that
quadratic constraint is exactly tested by the vanishing of the eliminant.
-/

open scoped BigOperators

namespace MaxwellQuadraticElimination

variable {R : Type*} [CommRing R]

noncomputable def evenPart (a : R) (p : Polynomial R) : R :=
  ∑ m ∈ p.support, if m % 2 = 0 then p.coeff m * a^(m/2) else 0

noncomputable def oddPart (a : R) (p : Polynomial R) : R :=
  ∑ m ∈ p.support, if m % 2 = 0 then 0 else p.coeff m * a^(m/2)

noncomputable def quadraticEliminant (a : R) (p : Polynomial R) : R :=
  (evenPart a p)^2 - a * (oddPart a p)^2

theorem eval_eq_evenPart_add_oddPart {a y : R} (p : Polynomial R) (hy : y^2 = a) :
    p.eval y = evenPart a p + oddPart a p * y := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, evenPart, oddPart,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hm : 2 * (m / 2) + m % 2 = m := by omega
  have hpow : y^m = a^(m/2) * y^(m%2) := by
    calc
      y^m = y^(2*(m/2)+m%2) := congrArg (fun k : ℕ => y^k) hm.symm
      _ = _ := by rw [pow_add, pow_mul, hy]
  by_cases h : m % 2 = 0
  · simp [h, hpow]
  · have h₁ : m % 2 = 1 := by omega
    simp [h₁, hpow, mul_assoc]

theorem eval_neg_mul_eval {a y : R} (p : Polynomial R) (hy : y^2 = a) :
    p.eval (-y) * p.eval y = quadraticEliminant a p := by
  have hy' : (-y)^2 = a := by simpa only [neg_sq] using hy
  rw [eval_eq_evenPart_add_oddPart p hy', eval_eq_evenPart_add_oddPart p hy, quadraticEliminant, ← hy]
  ring

theorem quadraticEliminant_eq_zero_iff {a : ℝ} (ha : 0 ≤ a) (p : Polynomial ℝ) :
    quadraticEliminant a p = 0 ↔ ∃ y : ℝ, y^2 = a ∧ p.eval y = 0 := by
  constructor
  · intro h
    let y := Real.sqrt a
    have hy : y^2 = a := Real.sq_sqrt ha
    have hm : p.eval (-y) * p.eval y = 0 := (eval_neg_mul_eval p hy).trans h
    rcases mul_eq_zero.mp hm with hm | hm
    · exact ⟨-y, by simpa only [neg_sq] using hy, hm⟩
    · exact ⟨y, hy, hm⟩
  · rintro ⟨y, hy, hzero⟩
    rw [← eval_neg_mul_eval p hy, hzero, mul_zero]

private theorem map_evenPart {S : Type*} [CommRing S] (f : R →+* S) (a : R) (p : Polynomial R) :
    f (evenPart a p) = evenPart (f a) (p.map f) := by
  classical
  unfold evenPart
  rw [map_sum, Finset.sum_subset (Polynomial.support_map_subset f p)]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Polynomial.coeff_map]
    split_ifs <;> simp
  · intro i _ hi
    simp [Polynomial.notMem_support_iff.mp hi]

private theorem map_oddPart {S : Type*} [CommRing S] (f : R →+* S) (a : R) (p : Polynomial R) :
    f (oddPart a p) = oddPart (f a) (p.map f) := by
  classical
  unfold oddPart
  rw [map_sum, Finset.sum_subset (Polynomial.support_map_subset f p)]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Polynomial.coeff_map]
    split_ifs <;> simp
  · intro i _ hi
    simp [Polynomial.notMem_support_iff.mp hi]

theorem map_quadraticEliminant {S : Type*} [CommRing S] (f : R →+* S) (a : R) (p : Polynomial R) :
    f (quadraticEliminant a p) = quadraticEliminant (f a) (p.map f) := by
  simp only [quadraticEliminant, map_sub, map_pow, map_mul, map_evenPart, map_oddPart]

theorem eval_quadraticEliminant_eq_zero_iff {σ : Type*} (x : σ → ℝ)
    {a : MvPolynomial σ ℝ} (ha : 0 ≤ MvPolynomial.eval x a)
    (p : Polynomial (MvPolynomial σ ℝ)) :
    MvPolynomial.eval x (quadraticEliminant a p) = 0 ↔
      ∃ y : ℝ, y^2 = MvPolynomial.eval x a ∧ (p.map (MvPolynomial.eval x)).eval y = 0 := by
  rw [map_quadraticEliminant]
  exact quadraticEliminant_eq_zero_iff ha _

theorem totalDegree_quadraticEliminant_le {σ : Type*} {a : MvPolynomial σ R}
    (ha : a.totalDegree ≤ 2) (p : Polynomial (MvPolynomial σ R)) {D : ℕ}
    (hp : ∀ i ∈ p.support, (p.coeff i).totalDegree + i ≤ D) :
    (quadraticEliminant a p).totalDegree ≤ 2*D+2 := by
  have hterm (i : ℕ) (hi : i ∈ p.support) : (p.coeff i * a^(i/2)).totalDegree ≤ D := by
    have hpow := (MvPolynomial.totalDegree_pow a (i/2)).trans (Nat.mul_le_mul_left _ ha)
    have hmul := (MvPolynomial.totalDegree_mul (p.coeff i) (a^(i/2))).trans (Nat.add_le_add_left hpow _)
    have hcoeff := hp i hi
    omega
  have he : (evenPart a p).totalDegree ≤ D := by
    unfold evenPart
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    split_ifs
    · exact hterm i hi
    · simp
  have ho : (oddPart a p).totalDegree ≤ D := by
    unfold oddPart
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    split_ifs
    · simp
    · exact hterm i hi
  unfold quadraticEliminant
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_pow _ 2).trans ((Nat.mul_le_mul_left _ he).trans (by omega))
  · have hs :=
      (MvPolynomial.totalDegree_pow (oddPart a p) 2).trans (Nat.mul_le_mul_left _ ho)
    exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add ha hs).trans (by omega))

end MaxwellQuadraticElimination

end

/-!
# Quantitative integer representatives for Maxwell R3.H2.R2.H1

The main grid theorem turns a point on a component of `P(x)t = 1`, a bound
on its radius, and bounds on the degree and coefficients of `P` into bounded
integer numerators. The resulting rational point belongs to the original
component of `{x | P(x) ≠ 0}`. The final section bounds degrees and sums of
absolute coefficients for products of polynomials.
-/

open Set Metric Filter
open scoped BigOperators Topology NNReal

namespace MaxwellIntegerTransfer

section ReciprocalGraph

variable {E : Type*} [NormedAddCommGroup E]

def reciprocalGraph (P : E → ℝ) : Set (E × ℝ) :=
  {y | P y.1 * y.2 = 1}

theorem first_mem_component_of_mem_graph_component
    {P : E → ℝ} {a : E} (ha : P a ≠ 0) {y : E × ℝ}
    (hy : y ∈ connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹)) :
    y.1 ∈ connectedComponentIn {x | P x ≠ 0} a := by
  have haGraph : (a, (P a)⁻¹) ∈ reciprocalGraph P := mul_inv_cancel₀ ha
  have hsubset :
      Prod.fst '' connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹) ⊆
        {x | P x ≠ 0} := by
    rintro _ ⟨z, hz, rfl⟩ hzero
    have hprod : z ∈ reciprocalGraph P := connectedComponentIn_subset _ _ hz
    change P z.1 * z.2 = 1 at hprod
    simp [hzero] at hprod
  have hconn : IsPreconnected
      (Prod.fst '' connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹)) :=
    isPreconnected_connectedComponentIn.image Prod.fst continuous_fst.continuousOn
  apply hconn.subset_connectedComponentIn _ hsubset (mem_image_of_mem _ hy)
  exact mem_image_of_mem Prod.fst (mem_connectedComponentIn haGraph)

theorem norm_le_and_margin_of_graph
    {P : E → ℝ} {y : E × ℝ} {R : ℝ} (hR : 0 < R)
    (hy : y ∈ reciprocalGraph P) (hbound : ‖y‖ ≤ R) :
    ‖y.1‖ ≤ R ∧ 1 / R ≤ |P y.1| := by
  refine ⟨(norm_fst_le y).trans hbound, (div_le_iff₀ hR).2 ?_⟩
  have ht : |y.2| ≤ R := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le y).trans hbound
  have heq : |P y.1| * |y.2| = 1 := by
    rw [← abs_mul, show P y.1 * y.2 = 1 from hy, abs_one]
  calc
    1 = |P y.1| * |y.2| := heq.symm
    _ ≤ |P y.1| * R := mul_le_mul_of_nonneg_left ht (abs_nonneg _)

end ReciprocalGraph

section Grid

variable {ι : Type*} [Fintype ι]

noncomputable def gridPoint (M : ℕ) (z : ι → ℤ) : ι → ℝ :=
  fun i => (z i : ℝ) / M

theorem exists_gridPoint_close (x : ι → ℝ) {M : ℕ} (hM : 0 < M) :
    ∃ z : ι → ℤ, ‖x - gridPoint M z‖ < 1 / (M : ℝ) ∧
      ∀ i, (z i).natAbs ≤ (M : ℝ) * ‖x‖ + 1 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  let z : ι → ℤ := fun i => ⌊x i * M⌋
  have hx (i : ι) : (z i : ℝ) ≤ x i * M := Int.floor_le _
  have hz (i : ι) : x i * M < (z i : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨z, (pi_norm_lt_iff (one_div_pos.mpr hm)).2 ?_, ?_⟩
  · intro i
    change ‖x i - (z i : ℝ) / M‖ < _
    have hle : (z i : ℝ) / M ≤ x i := (div_le_iff₀ hm).2 (hx i)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
    apply (lt_div_iff₀ hm).2
    rw [sub_mul, div_mul_cancel₀ _ hm.ne']
    linarith only [hz i]
  · intro i
    have hi : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    have habs : |(z i : ℝ)| ≤ (M : ℝ) * ‖x‖ + 1 := by
      have h := abs_le.mp hi
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hb := mul_le_mul_of_nonneg_right h.1 hm.le
        nlinarith only [hb, hz i]
      · have hb := mul_le_mul_of_nonneg_right h.2 hm.le
        nlinarith only [hb, hx i]
    simpa only [Nat.cast_natAbs, Int.cast_abs] using habs

theorem gridPoint_mem_component
    {P : (ι → ℝ) → ℝ} {a : ι → ℝ} {T : ℝ} (hT : 1 ≤ T)
    (hmarg : 1 / T ≤ |P a|)
    (hlip : ∀ b, ‖b - a‖ < 1 → |P b - P a| ≤ T * ‖b - a‖)
    {b : ι → ℝ} (hb : ‖b - a‖ < 1 / (T*T)) :
    b ∈ connectedComponentIn {x | P x ≠ 0} a := by
  have htp : 0 < T := by linarith
  have hr : 0 < 1 / (T*T) := by positivity
  have hrad : 1 / (T*T) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hsubset : ball a (1 / (T*T)) ⊆ {x | P x ≠ 0} := by
    intro p hp hzero
    have hp' : ‖p-a‖ < 1 / (T*T) := by simpa [mem_ball, dist_eq_norm] using hp
    have hsmall : T * ‖p-a‖ < 1/T := by
      apply (lt_div_iff₀ htp).2
      have h := (lt_div_iff₀ (mul_pos htp htp)).1 hp'
      nlinarith only [h]
    have h := hlip p (hp'.trans_le hrad)
    rw [hzero, zero_sub, abs_neg] at h
    exact (not_lt_of_ge (hmarg.trans h)) hsmall
  apply (convex_ball _ _).isPreconnected.subset_connectedComponentIn
    (mem_ball_self hr) hsubset
  simpa [mem_ball, dist_eq_norm] using hb

theorem exists_gridPoint_in_component
    {P : (ι → ℝ) → ℝ} {a : ι → ℝ} {T : ℝ} (hT : 1 ≤ T)
    (hnorm : ‖a‖ ≤ T) (hmarg : 1 / T ≤ |P a|)
    (hlip : ∀ b, ‖b - a‖ < 1 → |P b - P a| ≤ T * ‖b - a‖)
    {M : ℕ} (hM : 0 < M) (hsize : T*T ≤ M) :
    ∃ z : ι → ℤ, gridPoint M z ∈ connectedComponentIn {x | P x ≠ 0} a ∧
      ∀ i, (z i).natAbs ≤ (M : ℝ) * T + 1 := by
  have htp : 0 < T := by linarith
  obtain ⟨z, hz, hh⟩ := exists_gridPoint_close a hM
  refine ⟨z, gridPoint_mem_component hT hmarg hlip ?_, fun i => (hh i).trans ?_⟩
  · rw [norm_sub_rev]
    exact hz.trans_le (one_div_le_one_div_of_le (mul_pos htp htp) hsize)
  · gcongr

def doubleExp (w : ℕ) : ℕ := 2 ^ (2 ^ w)

theorem two_le_doubleExp (w : ℕ) : 2 ≤ doubleExp w := by
  have h : 0 < (2 : ℕ)^w := pow_pos (by decide) _
  simpa only [doubleExp, pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.one_le_iff_ne_zero.mpr h.ne')

theorem doubleExp_mono : Monotone doubleExp := by
  intro u v huv
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) huv)

theorem doubleExp_maxwell_exponent {n u B e : ℕ} (hn : 0 < n) (hu : u ≤ B*n^e) :
    doubleExp (2*u+4) ≤ doubleExp ((2*B+4)*n^e) := by
  apply doubleExp_mono
  have hn' : 1 ≤ n^e := Nat.one_le_iff_ne_zero.mpr (pow_pos hn _).ne'
  have h4 : 4 ≤ 4*n^e := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 hn'
  calc
    2*u+4 ≤ 2*(B*n^e)+4 := by gcongr
    _ ≤ 2*(B*n^e)+4*n^e := Nat.add_le_add_left h4 (2*(B*n^e))
    _ = _ := by ring

theorem exists_dyadic_gridPoint_in_component
    {P : (ι → ℝ) → ℝ} {a : ι → ℝ} (w : ℕ)
    (hnorm : ‖a‖ ≤ (doubleExp w : ℝ))
    (hmarg : 1 / (doubleExp w : ℝ) ≤ |P a|)
    (hlip : ∀ b, ‖b - a‖ < 1 → |P b - P a| ≤ (doubleExp w : ℝ) * ‖b - a‖) :
    ∃ z : ι → ℤ, gridPoint (doubleExp w ^ 2) z ∈ connectedComponentIn {x | P x ≠ 0} a ∧
      ∀ i, (z i).natAbs ≤ doubleExp (w + 2) := by
  let T := doubleExp w
  have h2 : (2 : ℝ) ≤ T := by exact_mod_cast two_le_doubleExp w
  have hM : 0 < T^2 := pow_pos (lt_of_lt_of_le (by decide) (two_le_doubleExp w)) _
  have hM' : (T : ℝ)*T ≤ (↑(T^2) : ℝ) := by rw [Nat.cast_pow, pow_two]
  obtain ⟨z,hz,hbound⟩ :=
    exists_gridPoint_in_component (show (1:ℝ) ≤ T by linarith) hnorm hmarg hlip hM hM'
  refine ⟨z,hz,fun i => ?_⟩
  have hfour : T^4 = doubleExp (w+2) := by
    dsimp [T,doubleExp]
    rw [← pow_mul, pow_add (a := (2:ℕ)) w 2]
    rfl
  have hpow : (↑(T^2) : ℝ) * T + 1 ≤ (↑(doubleExp (w+2)) : ℝ) := by
    rw [← hfour, Nat.cast_pow, Nat.cast_pow]
    have h1 : (1:ℝ) ≤ (T:ℝ)^3 := one_le_pow₀ (by linarith)
    have hh := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ T from h2)
      (show 0 ≤ (T:ℝ)^3 by positivity)
    nlinarith only [h1,hh]
  exact_mod_cast (hbound i).trans hpow

end Grid

noncomputable def coefficientMass {ι : Type*} (P : MvPolynomial ι ℝ) : ℝ :=
  ∑ d ∈ P.support, |P.coeff d|

section PolynomialEstimate

variable {ι : Type*}

private theorem abs_multiset_prod_le (s : Multiset ι) (x : ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, |x i| ≤ R) :
    |(s.map x).prod| ≤ R ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hx i) ih (abs_nonneg _) hR

private theorem abs_multiset_prod_sub_le (s : Multiset ι) (x y : ι → ℝ)
    {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) (hxy : ∀ i, |x i-y i| ≤ δ) :
    |(s.map x).prod - (s.map y).prod| ≤ (s.card : ℝ) * R ^ s.card * δ := by
  have hRp : 0 ≤ R := by linarith
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, pow_succ]
    let X := (s.map x).prod
    let Y := (s.map y).prod
    have hyprod := abs_multiset_prod_le s y hRp hy
    have hmain : |x i| * |X-Y| ≤ R * ((s.card : ℝ) * R^s.card * δ) :=
      mul_le_mul (hx i) ih (abs_nonneg _) hRp
    have hpert : |x i-y i| * |Y| ≤ δ * R^s.card :=
      mul_le_mul (hxy i) hyprod (abs_nonneg _) hδ
    change |x i * X-y i * Y| ≤ _
    calc
      _ = |x i * (X-Y) + (x i-y i)*Y| := by congr 1; ring
      _ ≤ |x i| * |X-Y| + |x i-y i| * |Y| := by
        simpa only [abs_mul] using (abs_add_le (x i*(X-Y)) ((x i-y i)*Y))
      _ ≤ R*((s.card : ℝ)*R^s.card*δ) + δ*R^s.card := add_le_add hmain hpert
      _ ≤ R*((s.card : ℝ)*R^s.card*δ) + R*(δ*R^s.card) :=
        add_le_add (le_refl _) (le_mul_of_one_le_left (mul_nonneg hδ (pow_nonneg hRp _)) hR)
      _ = _ := by ring

private theorem multiset_prod_eval (d : ι →₀ ℕ) (x : ι → ℝ) :
    (d.toMultiset.map x).prod = ∏ i ∈ d.support, x i ^ d i := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mvPolynomial_eval_sub_le [Fintype ι] (P : MvPolynomial ι ℝ)
    {R : ℝ} (hR : 1 ≤ R) {x y : ι → ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤
      coefficientMass P * (P.totalDegree : ℝ) * R ^ P.totalDegree * ‖x-y‖ := by
  classical
  have hRp : 0 ≤ R := by linarith
  have hx' (i : ι) : |x i| ≤ R :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx
  have hy' (i : ι) : |y i| ≤ R :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i : |y i| ≤ ‖y‖).trans hy
  have hxy (i : ι) : |x i-y i| ≤ ‖x-y‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x-y) i
  let m (d : ι →₀ ℕ) (z : ι → ℝ) := ∏ i ∈ d.support, z i ^ d i
  have hterm (d : ι →₀ ℕ) (hd : d ∈ P.support) :
      |m d x - m d y| ≤ (P.totalDegree : ℝ) * R^P.totalDegree * ‖x-y‖ := by
    have hdeg : d.toMultiset.card ≤ P.totalDegree := by
      rw [Finsupp.card_toMultiset]
      exact MvPolynomial.le_totalDegree hd
    calc
      _ ≤ (d.toMultiset.card : ℝ) * R^d.toMultiset.card * ‖x-y‖ := by
        simpa only [m, multiset_prod_eval] using
          abs_multiset_prod_sub_le d.toMultiset x y hR (norm_nonneg _) hx' hy' hxy
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul (by exact_mod_cast hdeg) (pow_le_pow_right₀ hR hdeg)
          (by positivity) (by positivity)
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_sub_distrib]
  change |∑ d ∈ P.support, (P.coeff d*m d x - P.coeff d*m d y)| ≤ _
  calc
    _ ≤ ∑ d ∈ P.support, |P.coeff d*m d x - P.coeff d*m d y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ P.support, |P.coeff d| * ((P.totalDegree : ℝ) * R^P.totalDegree * ‖x-y‖) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hterm d hd) (abs_nonneg _)
    _ = _ := by
      rw [coefficientMass, ← Finset.sum_mul]
      ring

end PolynomialEstimate

theorem exists_small_integer_gridPoint_of_reciprocal_component {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) {a : ι → ℝ} (ha : MvPolynomial.eval a P ≠ 0)
    (w : ℕ) {R : ℝ} (hR : 1 ≤ R) (hRT : R ≤ (doubleExp w : ℝ))
    (hgraph : ∃ y ∈ connectedComponentIn (reciprocalGraph (fun x => MvPolynomial.eval x P))
          (a, (MvPolynomial.eval a P)⁻¹), ‖y‖ ≤ R)
    (hcoeff : coefficientMass P * (P.totalDegree : ℝ) * (R+1) ^ P.totalDegree ≤
        (doubleExp w : ℝ)) :
    ∃ z : ι → ℤ, gridPoint (doubleExp w ^ 2) z ∈
        connectedComponentIn {x | MvPolynomial.eval x P ≠ 0} a ∧
      ∀ i, (z i).natAbs ≤ doubleExp (w+2) := by
  obtain ⟨y,hy,hybound⟩ := hgraph
  have hygraph : y ∈ reciprocalGraph (fun x => MvPolynomial.eval x P) :=
    connectedComponentIn_subset _ _ hy
  have hRpos : 0 < R := by linarith
  obtain ⟨hy₁,hy₂⟩ := norm_le_and_margin_of_graph hRpos hygraph hybound
  have hycomp := first_mem_component_of_mem_graph_component
    (P := fun x => MvPolynomial.eval x P) ha hy
  rw [connectedComponentIn_eq hycomp]
  have hmarg := (one_div_le_one_div_of_le hRpos hRT).trans hy₂
  apply exists_dyadic_gridPoint_in_component w (hy₁.trans hRT) hmarg
  intro b hb
  have hn := norm_add_le (b-y.1) y.1
  rw [sub_add_cancel] at hn
  have hb' : ‖b‖ ≤ R+1 := by linarith
  have hR' : 1 ≤ R+1 := by linarith
  exact (mvPolynomial_eval_sub_le P hR' hb' (hy₁.trans (by linarith)))
    |>.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- A singly exponential degree and doubly exponential radius and coefficient
norm give a doubly exponential Lipschitz bound on the enlarged box. -/
theorem polynomial_lipschitz_budget (u D : ℕ) {A R : ℝ}
    (hR₀ : 1 ≤ R) (hA : A ≤ (doubleExp u : ℝ))
    (hR : R ≤ (doubleExp u : ℝ)) (hD : D ≤ 2 ^ u) :
    A * (D : ℝ) * (R+1)^D ≤ (doubleExp (2*u+2) : ℝ) := by
  let t : ℕ := 2 ^ u
  let T : ℝ := doubleExp u
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hT : 2 ≤ T := by
    change (2 : ℝ) ≤ (doubleExp u : ℝ)
    exact_mod_cast two_le_doubleExp u
  have htT : (t : ℝ) ≤ T := by
    have h : t ≤ 2 ^ t := Nat.le_of_lt (Nat.lt_two_pow_self (n := t))
    change (t : ℝ) ≤ ((2 ^ t : ℕ) : ℝ)
    exact_mod_cast h
  have hDT : (D : ℝ) ≤ T := (by exact_mod_cast hD : (D : ℝ) ≤ t).trans htT
  have hbox : R+1 ≤ T^2 := by
    have hmul := mul_nonneg (show 0 ≤ T-2 by linarith) (show 0 ≤ T by linarith)
    nlinarith only [hR, hT, hmul]
  have hpow : (doubleExp u)^(2+2*D) ≤ doubleExp (2*u+2) := by
    unfold doubleExp
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have heq : 2 ^ (2*u+2) = 4*t^2 := by
      rw [show 2*u+2 = u+u+2 by omega, pow_add, pow_add]
      change t*t*2^2 = 4*t^2
      ring
    rw [heq]
    change t * (2+2*D) ≤ 4*t^2
    calc
      _ ≤ t*(2+2*t) := by gcongr
      _ ≤ 4*t^2 := by
        have h := Nat.mul_le_mul_right t ht
        nlinarith only [h]
  calc
    _ ≤ T*T*(T^2)^D := by gcongr
    _ = T^(2+2*D) := by rw [pow_add, pow_mul, pow_two T]
    _ ≤ _ := by
      dsimp [T]
      exact_mod_cast hpow

theorem exists_integer_gridPoint_of_singly_exponential_degree {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) {a : ι → ℝ} (ha : MvPolynomial.eval a P ≠ 0)
    (u : ℕ) {R : ℝ} (hR : 1 ≤ R) (hRT : R ≤ (doubleExp u : ℝ))
    (hgraph : ∃ y ∈ connectedComponentIn (reciprocalGraph (fun x => MvPolynomial.eval x P))
          (a, (MvPolynomial.eval a P)⁻¹), ‖y‖ ≤ R)
    (hdeg : P.totalDegree ≤ 2^u)
    (hcoeff : coefficientMass P ≤ (doubleExp u : ℝ)) :
    ∃ z : ι → ℤ, gridPoint (doubleExp (2*u+2) ^ 2) z ∈
        connectedComponentIn {x | MvPolynomial.eval x P ≠ 0} a ∧
      ∀ i, (z i).natAbs ≤ doubleExp (2*u+4) := by
  have hT : (doubleExp u : ℝ) ≤ (doubleExp (2*u+2) : ℝ) := by
    exact_mod_cast doubleExp_mono (show u ≤ 2*u+2 by omega)
  have hbudget := polynomial_lipschitz_budget u P.totalDegree hR hcoeff hRT hdeg
  simpa only [Nat.add_assoc] using
    exists_small_integer_gridPoint_of_reciprocal_component P ha (2*u+2)
      hR (hRT.trans hT) hgraph hbudget

section CoefficientBudget

variable {ι : Type*}

theorem coefficientMass_nonneg (P : MvPolynomial ι ℝ) : 0 ≤ coefficientMass P :=
  Finset.sum_nonneg fun d _ => abs_nonneg (P.coeff d)

theorem support_card_le_degree_box [Fintype ι] (P : MvPolynomial ι ℝ) :
    P.support.card ≤ (P.totalDegree+1)^Fintype.card ι := by
  classical
  let toBox (d : P.support) (i : ι) : Fin (P.totalDegree+1) :=
    ⟨d.val i, Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support i d.property).trans
      (MvPolynomial.degreeOf_le_totalDegree P i))⟩
  have hinj : Function.Injective toBox := by
    intro d e h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective toBox hinj

theorem coefficientMass_le_of_coeff_bound [Fintype ι] (P : MvPolynomial ι ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hcoeff : ∀ d ∈ P.support, |P.coeff d| ≤ A) :
    coefficientMass P ≤ ((P.totalDegree : ℝ)+1)^Fintype.card ι * A := by
  calc
    _ ≤ ∑ _d ∈ P.support, A := Finset.sum_le_sum hcoeff
    _ = (P.support.card : ℝ) * A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast support_card_le_degree_box P) hA

theorem coefficientMass_mul_le (P Q : MvPolynomial ι ℝ) :
    coefficientMass (P*Q) ≤ coefficientMass P * coefficientMass Q := by
  classical
  let S := P.support ×ˢ Q.support
  let deg (e : (ι →₀ ℕ) × (ι →₀ ℕ)) := e.1 + e.2
  let mass (e : (ι →₀ ℕ) × (ι →₀ ℕ)) := |P.coeff e.1| * |Q.coeff e.2|
  have hterm (d : ι →₀ ℕ) :
      |(P*Q).coeff d| ≤ ∑ e ∈ S with deg e = d, mass e := by
    have hcoef : (P*Q).coeff d = ∑ e ∈ S,
        if deg e = d then P.coeff e.1 * Q.coeff e.2 else 0 := by
      simpa only [S, deg, Finset.sum_product, MvPolynomial.coeff, MvPolynomial.support,
        Finsupp.sum] using (AddMonoidAlgebra.coeff_mul P Q d)
    rw [hcoef, Finset.sum_filter]
    calc
      _ ≤ ∑ e ∈ S, |(if deg e = d then P.coeff e.1 * Q.coeff e.2 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        split_ifs <;> simp [mass, abs_mul]
  calc
    _ ≤ ∑ d ∈ (P*Q).support, ∑ e ∈ S with deg e = d, mass e :=
      Finset.sum_le_sum fun d _ => hterm d
    _ = ∑ e ∈ S with deg e ∈ (P*Q).support, mass e :=
      Finset.sum_fiberwise_eq_sum_filter S _ deg mass
    _ ≤ ∑ e ∈ S, mass e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
        mul_nonneg (abs_nonneg _) (abs_nonneg _)
    _ = _ := by
      dsimp [S, mass, coefficientMass]
      rw [Finset.sum_product, Finset.sum_mul]
      simp_rw [Finset.mul_sum]

theorem coefficientMass_prod_le {κ : Type*} (s : Finset κ) (P : κ → MvPolynomial ι ℝ) :
    coefficientMass (∏ j ∈ s, P j) ≤ ∏ j ∈ s, coefficientMass (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientMass]
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (coefficientMass_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (coefficientMass_nonneg _))

theorem product_degree_and_coefficientMass {κ : Type*} (s : Finset κ)
    (P : κ → MvPolynomial ι ℝ) (D : ℕ) {A : ℝ}
    (hdeg : ∀ j ∈ s, (P j).totalDegree ≤ D)
    (hcoeff : ∀ j ∈ s, coefficientMass (P j) ≤ A) :
    (∏ j ∈ s, P j).totalDegree ≤ s.card * D ∧
      coefficientMass (∏ j ∈ s, P j) ≤ A^s.card := by
  constructor
  · calc
      _ ≤ ∑ j ∈ s, (P j).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j ∈ s, D := Finset.sum_le_sum hdeg
      _ = _ := by simp
  · calc
      _ ≤ ∏ j ∈ s, coefficientMass (P j) := coefficientMass_prod_le s P
      _ ≤ ∏ _j ∈ s, A := Finset.prod_le_prod (fun j _ => coefficientMass_nonneg (P j)) hcoeff
      _ = _ := by simp

end CoefficientBudget

section ComponentRadius

variable {ι : Type*} [Fintype ι]

noncomputable def radiusEnergy (z : (ι → ℝ) × ℝ) : ℝ :=
  (∑ i, (z.1 i)^2) + z.2^2

private theorem radiusEnergy_nonneg (z : (ι → ℝ) × ℝ) : 0 ≤ radiusEnergy z := by
  unfold radiusEnergy
  positivity

private theorem continuous_radiusEnergy : Continuous (radiusEnergy (ι := ι)) := by
  unfold radiusEnergy
  fun_prop

theorem norm_le_sqrt_radiusEnergy (z : (ι → ℝ) × ℝ) : ‖z‖ ≤ Real.sqrt (radiusEnergy z) := by
  have hlo : 0 ≤ Real.sqrt (radiusEnergy z) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (radiusEnergy_nonneg z)
  refine norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hlo).mpr fun i => ?_, ?_⟩
  · rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) hlo).mp
    rw [sq_abs, hsq]
    have hi : z.1 i ^ 2 ≤ ∑ j, z.1 j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z.1 j)) (Finset.mem_univ i)
    unfold radiusEnergy
    linarith only [hi, sq_nonneg z.2]
  · rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) hlo).mp
    rw [sq_abs, hsq]
    unfold radiusEnergy
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg (z.1 i))

omit [Fintype ι] in
private theorem pair_on_graph {P : (ι → ℝ) → ℝ} {a : ι → ℝ} (ha : P a ≠ 0) :
    (a, (P a)⁻¹) ∈ reciprocalGraph P := mul_inv_cancel₀ ha

omit [Fintype ι] in
private theorem rhs_eq_inv_of_mem_graph {P : (ι → ℝ) → ℝ} {z : (ι → ℝ) × ℝ}
    (hz : z ∈ reciprocalGraph P) : P z.1 ≠ 0 ∧ z.2 = (P z.1)⁻¹ := by
  have hm : P z.1 * z.2 = 1 := hz
  have hne : P z.1 ≠ 0 := by
    intro h
    simp [h] at hm
  have hm' : z.2 * P z.1 = (1 : ℝ) := (mul_comm _ _).trans hm
  exact ⟨hne, by simpa only [one_div] using (eq_div_iff hne).mpr hm'⟩

theorem exists_graph_component_min_energy {P : (ι → ℝ) → ℝ} (hP : Continuous P)
    {a : ι → ℝ} (ha : P a ≠ 0) :
    ∃ z ∈ connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹),
      IsMinOn radiusEnergy (connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹)) z := by
  let anchor := (a, (P a)⁻¹)
  let G := reciprocalGraph P
  let C := connectedComponentIn G anchor
  have haG : anchor ∈ G := pair_on_graph ha
  have haC : anchor ∈ C := mem_connectedComponentIn haG
  have hG : IsClosed G := isClosed_eq ((hP.comp continuous_fst).mul continuous_snd) continuous_const
  have hC : IsClosed C := by
    dsimp [C]
    rw [connectedComponentIn_eq_image haG]
    exact hG.isClosedMap_subtype_val _ isClosed_connectedComponent
  let B := closedBall (0 : (ι → ℝ) × ℝ) (Real.sqrt (radiusEnergy anchor))
  have haB : anchor ∈ B := by
    simpa [B, mem_closedBall, dist_zero_right] using norm_le_sqrt_radiusEnergy anchor
  have hcompact : IsCompact (C ∩ B) := (isCompact_closedBall _ _).inter_left hC
  obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn ⟨anchor, haC, haB⟩
    (continuous_radiusEnergy.continuousOn : ContinuousOn radiusEnergy (C ∩ B))
  refine ⟨z, hz.1, fun y hy => ?_⟩
  change radiusEnergy z ≤ radiusEnergy y
  by_cases hyB : y ∈ B
  · exact hmin ⟨hy, hyB⟩
  · have hza : radiusEnergy z ≤ radiusEnergy anchor := hmin ⟨haC, haB⟩
    apply hza.trans
    by_contra hn
    have hb : ‖y‖ ≤ Real.sqrt (radiusEnergy anchor) :=
      (norm_le_sqrt_radiusEnergy y).trans (Real.sqrt_le_sqrt (le_of_not_ge hn))
    exact hyB (by simpa [B, mem_closedBall, dist_zero_right] using hb)

private theorem graph_energy_local_min {P : (ι → ℝ) → ℝ} (hP : Continuous P)
    {a : ι → ℝ} {z : (ι → ℝ) × ℝ}
    (hz : z ∈ connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹))
    (hmin : IsMinOn radiusEnergy (connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹)) z) :
    IsLocalMin (fun x => radiusEnergy (x, (P x)⁻¹)) z.1 := by
  let U := {x | P x ≠ 0}
  let C := connectedComponentIn U z.1
  let f : (ι → ℝ) → (ι → ℝ) × ℝ := fun x => (x, (P x)⁻¹)
  have hzG : z ∈ reciprocalGraph P := connectedComponentIn_subset _ _ hz
  obtain ⟨hzU, hzinv⟩ := rhs_eq_inv_of_mem_graph hzG
  have hfz : f z.1 = z := Prod.ext rfl hzinv.symm
  have hC : C ⊆ U := connectedComponentIn_subset _ _
  have hcont : ContinuousOn f U := continuous_id.continuousOn.prodMk <|
    hP.continuousOn.inv₀ (fun _ hx => hx)
  have hfg : f '' C ⊆ reciprocalGraph P := by
    rintro _ ⟨x, hx, rfl⟩
    exact pair_on_graph (hC hx)
  have hfpre : IsPreconnected (f '' C) :=
    isPreconnected_connectedComponentIn.image f (hcont.mono hC)
  have himg : f '' C ⊆ connectedComponentIn (reciprocalGraph P) z :=
    hfpre.subset_connectedComponentIn
      (hfz ▸ mem_image_of_mem f (mem_connectedComponentIn hzU)) hfg
  have hU : IsOpen U := (isClosed_eq hP continuous_const).isOpen_compl
  have hmem : C ∈ 𝓝 z.1 := connectedComponentIn_mem_nhds (hU.mem_nhds hzU)
  filter_upwards [hmem] with x hx
  change radiusEnergy (f z.1) ≤ radiusEnergy (f x)
  rw [hfz]
  apply hmin
  rw [connectedComponentIn_eq hz]
  exact himg (mem_image_of_mem _ hx)

omit [Fintype ι] in
private theorem continuous_mvEval (P : MvPolynomial ι ℝ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : ι → ℝ => a)
  | add P Q hp hq =>
    have heq : (fun x => MvPolynomial.eval x (P + Q)) =
        ((fun x => MvPolynomial.eval x P) + fun x => MvPolynomial.eval x Q) := by
      funext x
      exact map_add (MvPolynomial.eval x) P Q
    rw [heq]
    exact hp.add hq
  | mul_X P i hp =>
    have heq : (fun x => MvPolynomial.eval x (P * MvPolynomial.X i)) =
        ((fun x => MvPolynomial.eval x P) * fun x => x i) := by
      funext x
      simp [map_mul, MvPolynomial.eval_X]
    rw [heq]
    exact hp.mul (continuous_apply i)

/-- The energies attained at local minima of a real function on a second
countable space are countable. Each value is the infimum on a basis element. -/
theorem countable_local_minimum_values {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (F : X → ℝ) : Set.Countable {r | ∃ x, IsLocalMin F x ∧ r = F x} := by
  let infimum : Set X → ℝ := fun V => sInf (F '' V)
  apply ((TopologicalSpace.countable_countableBasis X).image infimum).mono
  rintro r ⟨x, hx, rfl⟩
  have he : {y | F x ≤ F y} ∈ 𝓝 x := hx
  obtain ⟨V, hV, hxV, hsub⟩ := (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp he
  refine ⟨V, hV, ?_⟩
  exact IsLeast.csInf_eq ⟨mem_image_of_mem F hxV, by rintro _ ⟨y, hy, rfl⟩; exact hsub hy⟩

/-- The energy values that can occur at a local minimum on the reciprocal graph. -/
def graphMinimumEnergy (P : (ι → ℝ) → ℝ) : Set ℝ :=
  {r | ∃ z : (ι → ℝ) × ℝ, z ∈ reciprocalGraph P ∧ r = radiusEnergy z ∧
      IsLocalMin (fun x => radiusEnergy (x, (P x)⁻¹)) z.1}

theorem graphMinimumEnergy_countable (P : (ι → ℝ) → ℝ) : (graphMinimumEnergy P).Countable := by
  apply (countable_local_minimum_values (fun x => radiusEnergy (x, (P x)⁻¹))).mono
  rintro r ⟨z, hg, hr, hmin⟩
  exact ⟨z.1, hmin, by simpa only [← (rhs_eq_inv_of_mem_graph hg).2] using hr⟩

theorem graphMinimumEnergy_interior_eq_empty (P : (ι → ℝ) → ℝ) :
    interior (graphMinimumEnergy P) = ∅ := by
  by_contra hn
  obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hr)
  have hz : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (ball r ε) = 0 :=
    ((graphMinimumEnergy_countable P).mono hb).measure_zero _
  rw [Real.volume_ball, ENNReal.ofReal_eq_zero] at hz
  linarith

/-- An existential block for the candidate and a universal block for the
competitors express the local minimum condition using polynomial comparisons. -/
theorem graphMinimumEnergy_iff_local_comparisons {P : (ι → ℝ) → ℝ} (hP : Continuous P) (r : ℝ) :
    r ∈ graphMinimumEnergy P ↔
      ∃ z : (ι → ℝ) × ℝ, z ∈ reciprocalGraph P ∧ r = radiusEnergy z ∧ ∃ δ > 0,
        ∀ w ∈ reciprocalGraph P,
          (∀ i, -δ < w.1 i - z.1 i ∧ w.1 i - z.1 i < δ) → radiusEnergy z ≤ radiusEnergy w := by
  constructor
  · rintro ⟨z, hz, hr, hm⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hm
    refine ⟨z, hz, hr, δ, hδ, fun w hw hnear => ?_⟩
    have hwball : w.1 ∈ ball z.1 δ := by
      rw [mem_ball, dist_eq_norm]
      apply (pi_norm_lt_iff hδ).mpr
      intro i
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_lt] using hnear i
    have hle : radiusEnergy (z.1, (P z.1)⁻¹) ≤ radiusEnergy (w.1, (P w.1)⁻¹) := hball hwball
    simpa only [← (rhs_eq_inv_of_mem_graph hz).2, ← (rhs_eq_inv_of_mem_graph hw).2] using hle
  · rintro ⟨z, hz, hr, δ, hδ, hmin⟩
    refine ⟨z, hz, hr, ?_⟩
    obtain ⟨hzP, hzI⟩ := rhs_eq_inv_of_mem_graph hz
    have hU : IsOpen {x | P x ≠ 0} := (isClosed_eq hP continuous_const).isOpen_compl
    filter_upwards [hU.mem_nhds hzP, Metric.ball_mem_nhds z.1 hδ] with x hx hxb
    have hxG : (x, (P x)⁻¹) ∈ reciprocalGraph P := pair_on_graph hx
    have hnorm : ‖x - z.1‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hxb
    have hnear (i : ι) : -δ < x i - z.1 i ∧ x i - z.1 i < δ :=
      by simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_lt] using (pi_norm_lt_iff hδ).mp hnorm i
    change radiusEnergy (z.1, (P z.1)⁻¹) ≤ radiusEnergy (x, (P x)⁻¹)
    simpa only [← hzI] using hmin (x, (P x)⁻¹) hxG hnear

theorem exists_graph_component_with_minimum_energy {P : (ι → ℝ) → ℝ} (hP : Continuous P)
    {a : ι → ℝ} (ha : P a ≠ 0) :
    ∃ z ∈ connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹),
      radiusEnergy z ∈ graphMinimumEnergy P := by
  obtain ⟨z, hz, hmin⟩ := exists_graph_component_min_energy hP ha
  exact ⟨z, hz, z, connectedComponentIn_subset _ _ hz, rfl, graph_energy_local_min hP hz hmin⟩

theorem graph_radius_of_minimum_energy_bound {P : (ι → ℝ) → ℝ} (hP : Continuous P)
    {a : ι → ℝ} (ha : P a ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hmin : ∀ r ∈ graphMinimumEnergy P, r ≤ R^2) :
    ∃ z ∈ connectedComponentIn (reciprocalGraph P) (a, (P a)⁻¹), ‖z‖ ≤ R := by
  obtain ⟨z, hz, hc⟩ := exists_graph_component_with_minimum_energy hP ha
  have hn : Real.sqrt (radiusEnergy z) ≤ Real.sqrt (R^2) := Real.sqrt_le_sqrt (hmin _ hc)
  exact ⟨z, hz, (norm_le_sqrt_radiusEnergy z).trans (by simpa only [Real.sqrt_sq hR] using hn)⟩

end ComponentRadius

section SignDescriptions

variable {X J : Type*} [TopologicalSpace X]

/-- Membership can be determined from the signs of finitely many functions. -/
def DeterminedBySigns (S : Set X) (s : Finset J) (f : J → X → ℝ) : Prop :=
  ∀ x y, (∀ j ∈ s, (0 < f j x ↔ 0 < f j y) ∧ (f j x < 0 ↔ f j y < 0)) →
    (x ∈ S ↔ y ∈ S)

theorem exists_test_zero_of_empty_interior {S : Set X} {s : Finset J} {f : J → X → ℝ}
    (hS : interior S = ∅) (hcont : ∀ j ∈ s, Continuous (f j))
    (hdet : DeterminedBySigns S s f) {x : X} (hx : x ∈ S) :
    ∃ j ∈ s, f j x = 0 ∧ f j ≠ 0 := by
  classical
  by_contra hn
  have hnear (j : J) (hj : j ∈ s) : ∀ᶠ y in 𝓝 x,
      (0 < f j x ↔ 0 < f j y) ∧ (f j x < 0 ↔ f j y < 0) := by
    by_cases hz : f j = 0
    · simp [hz]
    · have hnx : f j x ≠ 0 := fun h => hn ⟨j, hj, h, hz⟩
      rcases lt_or_gt_of_ne hnx with hneg | hpos
      · have hh : ∀ᶠ y in 𝓝 x, f j y < 0 :=
          (hcont j hj).continuousAt.eventually_lt continuousAt_const hneg
        exact hh.mono fun y hy => ⟨iff_of_false hneg.not_gt hy.not_gt, iff_of_true hneg hy⟩
      · have hh : ∀ᶠ y in 𝓝 x, 0 < f j y :=
          continuousAt_const.eventually_lt (hcont j hj).continuousAt hpos
        exact hh.mono fun y hy => ⟨iff_of_true hpos hy, iff_of_false hpos.not_gt hy.not_gt⟩
  have hm : ∀ᶠ y in 𝓝 x, y ∈ S :=
    ((Filter.eventually_all_finset s).mpr hnear).mono (fun y hy => (hdet x y hy).mp hx)
  have hxin : x ∈ interior S := mem_interior_iff_mem_nhds.mpr hm
  simp only [hS, mem_empty_iff_false] at hxin

theorem exists_polynomial_vanishing_on_sign_determined_set {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (s : Finset J) (P : J → MvPolynomial ι ℝ)
    (hS : interior S = ∅) (hdet : DeterminedBySigns S s (fun j x => MvPolynomial.eval x (P j))) :
    ∃ (Q : MvPolynomial ι ℝ) (t : Finset J), t ⊆ s ∧ Q = (∏ j ∈ t, P j) ∧ Q ≠ 0 ∧
      (∀ x ∈ S, MvPolynomial.eval x Q = 0) ∧ Q.totalDegree ≤ ∑ j ∈ s, (P j).totalDegree := by
  classical
  let t := s.filter (fun j => P j ≠ 0)
  let Q := ∏ j ∈ t, P j
  refine ⟨Q, t, Finset.filter_subset _ _, rfl,
    Finset.prod_ne_zero_iff.mpr (fun j hj => (Finset.mem_filter.mp hj).2), ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, hz, hne⟩ := exists_test_zero_of_empty_interior hS
      (fun j _ => continuous_mvEval (P j)) hdet hx
    have hn : P j ≠ 0 := by
      intro h
      apply hne
      funext y
      simp [h]
    rw [show Q = ∏ i ∈ t, P i from rfl, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hj, hn⟩) hz
  · exact (MvPolynomial.totalDegree_finsetProd _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _)

theorem exists_bounded_polynomial_for_sign_set {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (s : Finset J) (P : J → MvPolynomial ι ℝ) (u : ℕ)
    (hS : interior S = ∅) (hdet : DeterminedBySigns S s (fun j x => MvPolynomial.eval x (P j)))
    (hcard : s.card ≤ 2^u) (hdeg : ∀ j ∈ s, (P j).totalDegree ≤ 2^u)
    (hcoeff : ∀ j ∈ s, coefficientMass (P j) ≤ (doubleExp u : ℝ)) :
    ∃ (Q : MvPolynomial ι ℝ) (t : Finset J), t ⊆ s ∧ Q = (∏ j ∈ t, P j) ∧ Q ≠ 0 ∧
      (∀ x ∈ S, MvPolynomial.eval x Q = 0) ∧ Q.totalDegree ≤ 2^(2*u) ∧
      coefficientMass Q ≤ (doubleExp (2*u) : ℝ) := by
  obtain ⟨Q, t, hts, rfl, hQ, hzero, _⟩ :=
    exists_polynomial_vanishing_on_sign_determined_set s P hS hdet
  obtain ⟨hd, hc⟩ := product_degree_and_coefficientMass t P (2^u)
    (fun j hj => hdeg j (hts hj)) (fun j hj => hcoeff j (hts hj))
  have ht : t.card ≤ 2^u := (Finset.card_le_card hts).trans hcard
  have hp : (2 : ℕ)^u * 2^u = 2^(2*u) := by rw [← pow_add, two_mul]
  have hbase : 1 ≤ (doubleExp u : ℝ) := by
    exact_mod_cast ((by decide : (1 : ℕ) ≤ 2).trans (two_le_doubleExp u))
  refine ⟨_, t, hts, rfl, hQ, hzero,
    hd.trans ((Nat.mul_le_mul_right (2^u) ht).trans_eq hp), hc.trans ?_⟩
  calc
    _ ≤ (doubleExp u : ℝ) ^ ((2 : ℕ)^u) := pow_le_pow_right₀ hbase ht
    _ = _ := by
      rw [← Nat.cast_pow]
      congr 1
      simp only [doubleExp, ← pow_mul, hp]

theorem exists_integer_polynomial_for_sign_set {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (s : Finset J) (P : J → MvPolynomial ι ℤ) (u : ℕ)
    (hS : interior S = ∅) (hcard : s.card ≤ 2^u)
    (hdet : DeterminedBySigns S s
      (fun j x => MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (P j))))
    (hdeg : ∀ j ∈ s, (MvPolynomial.map (Int.castRingHom ℝ) (P j)).totalDegree ≤ 2^u)
    (hcoeff : ∀ j ∈ s, coefficientMass (MvPolynomial.map (Int.castRingHom ℝ) (P j)) ≤
      (doubleExp u : ℝ)) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧
      (∀ x ∈ S, MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) Q) = 0) ∧
      (MvPolynomial.map (Int.castRingHom ℝ) Q).totalDegree ≤ 2^(2*u) ∧
      coefficientMass (MvPolynomial.map (Int.castRingHom ℝ) Q) ≤ (doubleExp (2*u) : ℝ) := by
  let c := MvPolynomial.map (σ := ι) (Int.castRingHom ℝ)
  obtain ⟨Q, t, _, hprod, hne, hzero, hdegQ, hmass⟩ :=
    exists_bounded_polynomial_for_sign_set s (fun j => c (P j)) u hS hdet hcard hdeg hcoeff
  let Z := ∏ j ∈ t, P j
  have hmap : c Z = Q := (map_prod c _ _).trans hprod.symm
  have hZ : Z ≠ 0 := by
    intro hz
    apply hne
    rw [← hmap, hz, map_zero]
  refine ⟨Z, hZ, ?_⟩
  change (∀ x ∈ S, MvPolynomial.eval x (c Z) = 0) ∧
    (c Z).totalDegree ≤ 2^(2*u) ∧ coefficientMass (c Z) ≤ (doubleExp (2*u) : ℝ)
  rw [hmap]
  exact ⟨hzero, hdegQ, hmass⟩

theorem dense_nonzero_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) (hP : P ≠ 0) :
    Dense {x | MvPolynomial.eval x P ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨a, ha⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  by_contra hn
  apply hP
  let box (i : ι) := Ioo (a i - ε) (a i + ε)
  apply MvPolynomial.funext_set box (fun i => Set.Ioo_infinite (by linarith))
  intro x hx
  rw [map_zero]
  by_contra hzero
  have hxB : x ∈ ball a ε := by
    rw [mem_ball, dist_eq_norm]
    apply (pi_norm_lt_iff hε).mpr
    intro i
    have hi : a i - ε < x i ∧ x i < a i + ε := hx i (mem_univ i)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  exact hn ⟨x, hb hxB, hzero⟩

private theorem root_norm_le_of_cauchy_bound {p : Polynomial ℝ} (hp : p ≠ 0)
    {x B : ℝ} (hx : p.IsRoot x) (hB : (p.cauchyBound : ℝ) ≤ B) : x ≤ B := by
  have hnorm : ‖x‖ < (p.cauchyBound : ℝ) := by
    exact_mod_cast hx.norm_lt_cauchyBound hp
  exact (le_abs_self x).trans ((by simpa only [Real.norm_eq_abs] using hnorm.le :
      |x| ≤ (p.cauchyBound : ℝ)).trans hB)

theorem cauchyBound_le_of_coeff_bounds (p : Polynomial ℝ) {H : ℝ≥0}
    (hLead : 1 ≤ ‖p.leadingCoeff‖₊) (hCoeff : ∀ i, ‖p.coeff i‖₊ ≤ H) :
    p.cauchyBound ≤ H + 1 := by
  unfold Polynomial.cauchyBound
  refine add_le_add ?_ le_rfl
  exact (div_le_self zero_le hLead).trans (Finset.sup_le fun i _ => hCoeff i)

theorem cauchyBound_of_integer_coeff_bounds (p : Polynomial ℤ) {H : ℝ≥0}
    (hCoeff : ∀ i, |(p.coeff i : ℝ)| ≤ H) :
    (p.map (Int.castRingHom ℝ)).cauchyBound ≤ H + 1 := by
  by_cases hp : p = 0
  · simp [hp]
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hNat : 1 ≤ p.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hReal : (1 : ℝ) ≤ (p.leadingCoeff.natAbs : ℝ) := by exact_mod_cast hNat
  apply cauchyBound_le_of_coeff_bounds
  · rw [Polynomial.leadingCoeff_map_of_injective hinj]
    change (1 : ℝ) ≤ ‖(p.leadingCoeff : ℝ)‖
    simpa only [Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs] using hReal
  · intro i
    rw [Polynomial.coeff_map]
    change ‖(p.coeff i : ℝ)‖ ≤ (H : ℝ)
    simpa only [Real.norm_eq_abs] using hCoeff i

private theorem continuous_polyEval (p : Polynomial ℝ) : Continuous p.eval := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)

/-- A bounded one-variable sign description of the local minimum energies gives
a point of bounded norm on every component of the reciprocal graph. -/
theorem graph_radius_of_minimum_sign_description {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) {a : ι → ℝ} (ha : MvPolynomial.eval a P ≠ 0)
    (s : Finset J) (Q : J → Polynomial ℝ)
    (hdet : DeterminedBySigns (graphMinimumEnergy (fun x => MvPolynomial.eval x P)) s (fun j x => (Q j).eval x))
    {R : ℝ} (hR : 0 ≤ R) (hsize : ∀ j ∈ s, ((Q j).cauchyBound : ℝ) ≤ R^2) :
    ∃ z ∈ connectedComponentIn (reciprocalGraph (fun x => MvPolynomial.eval x P))
      (a, (MvPolynomial.eval a P)⁻¹), ‖z‖ ≤ R := by
  apply graph_radius_of_minimum_energy_bound (continuous_mvEval P) ha hR
  intro r hr
  obtain ⟨j, hj, hroot, hne⟩ := exists_test_zero_of_empty_interior (graphMinimumEnergy_interior_eq_empty _)
    (fun j _ => continuous_polyEval (Q j)) hdet hr
  have hq : Q j ≠ 0 := by
    intro h
    apply hne
    funext y
    simp [h]
  exact root_norm_le_of_cauchy_bound hq hroot (hsize j hj)

theorem exists_integer_gridPoint_of_minimum_sign_description {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) {a : ι → ℝ} (ha : MvPolynomial.eval a P ≠ 0) (u : ℕ)
    (hdeg : P.totalDegree ≤ 2^u) (hcoeff : coefficientMass P ≤ (doubleExp u : ℝ))
    (s : Finset J) (Q : J → Polynomial ℝ)
    (hdet : DeterminedBySigns (graphMinimumEnergy (fun x => MvPolynomial.eval x P)) s (fun j x => (Q j).eval x))
    (hsize : ∀ j ∈ s, ((Q j).cauchyBound : ℝ) ≤ (doubleExp u : ℝ)^2) :
    ∃ z : ι → ℤ, gridPoint (doubleExp (2*u+2) ^ 2) z ∈
        connectedComponentIn {x | MvPolynomial.eval x P ≠ 0} a ∧
      ∀ i, (z i).natAbs ≤ doubleExp (2*u+4) := by
  have hR : (1 : ℝ) ≤ (doubleExp u : ℝ) := by
    exact_mod_cast (show 1 ≤ doubleExp u from (by decide : (1 : ℕ) ≤ 2).trans (two_le_doubleExp u))
  exact exists_integer_gridPoint_of_singly_exponential_degree P ha u hR le_rfl
    (graph_radius_of_minimum_sign_description P ha s Q hdet (by linarith) hsize) hdeg hcoeff

theorem exists_integer_gridPoint_of_integer_sign_tests {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) {a : ι → ℝ} (ha : MvPolynomial.eval a P ≠ 0) (u : ℕ)
    (hdeg : P.totalDegree ≤ 2^u) (hcoeff : coefficientMass P ≤ (doubleExp u : ℝ))
    (s : Finset J) (Q : J → Polynomial ℤ)
    (hdet : DeterminedBySigns (graphMinimumEnergy (fun x => MvPolynomial.eval x P)) s
      (fun j x => ((Q j).map (Int.castRingHom ℝ)).eval x))
    (hsize : ∀ j ∈ s, ∀ i, |((Q j).coeff i : ℝ)| ≤ (doubleExp u : ℝ)) :
    ∃ z : ι → ℤ, gridPoint (doubleExp (2*u+2) ^ 2) z ∈
        connectedComponentIn {x | MvPolynomial.eval x P ≠ 0} a ∧
      ∀ i, (z i).natAbs ≤ doubleExp (2*u+4) := by
  let H : ℝ≥0 := (doubleExp u : ℕ)
  have htwo : (2 : ℝ) ≤ doubleExp u := by exact_mod_cast two_le_doubleExp u
  refine exists_integer_gridPoint_of_minimum_sign_description P ha u hdeg hcoeff s
    (fun j => (Q j).map (Int.castRingHom ℝ)) hdet (fun j hj => ?_)
  have hbound := cauchyBound_of_integer_coeff_bounds (Q j) (H := H) (hsize j hj)
  have hle : (((Q j).map (Int.castRingHom ℝ)).cauchyBound : ℝ) ≤ (doubleExp u : ℝ) + 1 := by
    simpa [H] using NNReal.coe_le_coe.mpr hbound
  have hprod := mul_nonneg (show 0 ≤ (doubleExp u : ℝ) - 2 by linarith)
    (show 0 ≤ (doubleExp u : ℝ) by linarith)
  exact hle.trans (by nlinarith only [htwo, hprod])

end SignDescriptions

end MaxwellIntegerTransfer

/-! Apply the critical-value construction to actual integer polynomials.
Representing the polynomial by its support avoids differentiating any
implicit root or introducing denominators into the coefficients. -/

open scoped BigOperators
open Set

namespace MaxwellCriticalValues

section Evaluation

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

abbrev ParameterRing (ρ : Type*) := MvPolynomial ρ ℤ
abbrev InputPolynomial (ρ ι : Type*) := MvPolynomial (ρ ⊕ ι) ℤ

noncomputable def parameterEvaluation (p : ρ → ℝ) : ParameterRing ρ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) p

noncomputable def polynomialWithParameters (f : InputPolynomial ρ ι)
    (p : ρ → ℝ) (z : ι → ℝ) : ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Sum.elim p z) f

noncomputable def coefficientTerm (f : InputPolynomial ρ ι) (m : f.support) :
    ParameterRing ρ :=
  MvPolynomial.C (f.coeff m.val) *
    ∏ j : ρ, (MvPolynomial.X j)^m.val (.inl j)

def witnessExponent {f : InputPolynomial ρ ι} (m : f.support) (i : ι) : ℕ :=
  m.val (.inr i)

theorem polynomialWithParameters_eq_sum (f : InputPolynomial ρ ι) (p : ρ → ℝ) (z : ι → ℝ) :
    polynomialWithParameters f p z =
      ∑ m : f.support, parameterEvaluation p (coefficientTerm f m) *
        monomialValue z (witnessExponent m) := by
  classical
  unfold polynomialWithParameters
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Fintype.prod_sum_type, coefficientTerm, map_mul, map_prod, map_pow,
    parameterEvaluation, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
    monomialValue, witnessExponent, mul_assoc, Sum.elim_inl, Sum.elim_inr]

theorem continuous_parameterEvaluation (q : ParameterRing ρ) :
    Continuous (fun p : ρ → ℝ ↦ parameterEvaluation p q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa [parameterEvaluation] using
      (continuous_const : Continuous (fun _ : ρ → ℝ ↦ (c : ℝ)))
  | add p q hp hq =>
    simp only [map_add]
    exact continuous_add.comp (hp.prodMk hq)
  | mul_X p i hp =>
    simp only [map_mul]
    have hi : Continuous (fun v : ρ → ℝ ↦ parameterEvaluation v (MvPolynomial.X i)) := by
      simpa [parameterEvaluation] using (continuous_apply i :
        Continuous (fun v : ρ → ℝ ↦ v i))
    exact continuous_mul.comp (hp.prodMk hi)

theorem continuous_polynomialWithParameters (f : InputPolynomial ρ ι) :
    Continuous (fun w : (ρ → ℝ) × (ι → ℝ) ↦ polynomialWithParameters f w.1 w.2) := by
  let ψ : ((ρ → ℝ) × (ι → ℝ)) → (ρ ⊕ ι → ℝ) := fun w ↦ Sum.elim w.1 w.2
  have hψ : Continuous ψ := by
    apply continuous_pi
    rintro (j | i)
    · exact (continuous_apply j).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  exact (continuous_parameterEvaluation f).comp hψ

def derivativeExponent (α : ι → ℕ) (i : ι) : ι → ℕ :=
  Function.update α i (α i - 1)

theorem monomialValue_update_eq (z : ι → ℝ) (α : ι → ℕ) (i : ι) (t : ℝ) :
    monomialValue (Function.update z i t) α =
      (∏ j ∈ Finset.univ.erase i, z j ^ α j) * t ^ α i := by
  unfold monomialValue
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem hasDerivAt_monomialValue_update (z : ι → ℝ) (α : ι → ℕ) (i : ι) :
    HasDerivAt (fun t ↦ monomialValue (Function.update z i t) α)
      ((α i : ℝ) * monomialValue z (derivativeExponent α i)) (z i) := by
  have h := (hasDerivAt_pow (α i) (z i)).const_mul
    (∏ j ∈ Finset.univ.erase i, z j ^ α j)
  have he : monomialValue z (derivativeExponent α i) =
      (∏ j ∈ Finset.univ.erase i, z j ^ α j) * z i ^ (α i - 1) := by
    unfold monomialValue derivativeExponent
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simpa only [monomialValue_update_eq, he, mul_left_comm] using h

noncomputable def coordinateDerivative (f : InputPolynomial ρ ι)
    (p : ρ → ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  ∑ m : f.support, parameterEvaluation p (coefficientTerm f m) *
    (witnessExponent m i : ℝ) * monomialValue z (derivativeExponent (witnessExponent m) i)

theorem hasDerivAt_polynomialWithParameters_update (f : InputPolynomial ρ ι)
    (p : ρ → ℝ) (z : ι → ℝ) (i : ι) :
    HasDerivAt (fun t ↦ polynomialWithParameters f p (Function.update z i t))
      (coordinateDerivative f p z i) (z i) := by
  classical
  simp only [polynomialWithParameters_eq_sum, coordinateDerivative]
  apply HasDerivAt.fun_sum
  intro m _
  simpa only [mul_assoc] using (hasDerivAt_monomialValue_update z (witnessExponent m) i).const_mul
    (parameterEvaluation p (coefficientTerm f m))

theorem witnessExponent_sum_le {f : InputPolynomial ρ ι} (m : f.support) :
    (∑ i, witnessExponent m i) ≤ f.totalDegree := by
  classical
  have h := MvPolynomial.le_totalDegree m.property
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type] at h
  exact (Nat.le_add_left _ _).trans h

theorem derivativeExponent_sum_le (α : ι → ℕ) (i : ι) :
    (∑ j, derivativeExponent α i j) ≤ ∑ j, α j := by
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j = i
  · subst j
    simp [derivativeExponent]
  · simp [derivativeExponent, Function.update_of_ne hj]

noncomputable def relationCoefficient (f : InputPolynomial ρ ι) (i : ι) (m : f.support) :
    Polynomial (ParameterRing ρ) :=
  -(Polynomial.X * Polynomial.C
    (coefficientTerm f m * (witnessExponent m i : ParameterRing ρ)))

noncomputable def objectiveCoefficient (f : InputPolynomial ρ ι) (d : ℕ)
    (j : f.support ⊕ ι) : Polynomial (ParameterRing ρ) :=
  match j with
  | .inl m => Polynomial.X * Polynomial.C ((2*d : ℕ) * coefficientTerm f m)
  | .inr _ => 1

def objectiveExponent (f : InputPolynomial ρ ι) (d : ℕ) (j : f.support ⊕ ι) : ι → ℕ :=
  match j with
  | .inl m => witnessExponent m
  | .inr i => fun k ↦ if k = i then 2*d else 0

theorem eval_objective (f : InputPolynomial ρ ι) (d : ℕ)
    (p : ρ → ℝ) (x : ι → ℝ) (u : ℝ) :
    (∑ j, Polynomial.eval₂RingHom (parameterEvaluation p) u (objectiveCoefficient f d j) *
      monomialValue x (objectiveExponent f d j)) =
      u * (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p x + powerEnergy d x := by
  classical
  rw [Fintype.sum_sum_type, polynomialWithParameters_eq_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro m _
    simp only [objectiveCoefficient, objectiveExponent, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul, map_natCast, mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [objectiveCoefficient, objectiveExponent, map_one, one_mul, monomialValue]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

theorem purePowerRelations_of_local_minimum (f : InputPolynomial ρ ι)
    (d : ℕ) (hd : 0 < d) (p : ρ → ℝ) (z : ι → ℝ) (ε : ℝ)
    (hmin : IsLocalMin (fun w ↦ (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p w / ε +
      powerEnergy d w) z) :
    SatisfiesPowerRelations (Polynomial.eval₂RingHom (parameterEvaluation p) ε⁻¹) z (2*d-1)
      (relationCoefficient f) (fun i m ↦ derivativeExponent (witnessExponent m) i) := by
  intro i
  have h := power_relation_of_local_minimum hd hmin i
    (hasDerivAt_polynomialWithParameters_update f p z i)
  rw [h, coordinateDerivative, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp [relationCoefficient]
  ring

/-- The nonzero integer critical-value polynomial for an actual input residual. -/
theorem exists_input_critical_value_polynomial (f : InputPolynomial ρ ι)
    (d : ℕ) (hd : f.totalDegree < 2*d-1) :
    ∃ a : Polynomial (Polynomial (ParameterRing ρ)), a.coeff 0 ≠ 0 ∧
      ∀ p ε, 0 < ε → ∀ z,
        IsLocalMin (fun w ↦ (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p w / ε +
          powerEnergy d w) z →
        let value := (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p z / ε +
          powerEnergy d z
        a.eval₂ (Polynomial.eval₂RingHom (parameterEvaluation p) value) ε = 0 := by
  have hdpos : 0 < d := by omega
  have hN : 0 < 2*d-1 := by omega
  obtain ⟨a, ha, hpoly⟩ := exists_normalized_critical_value_polynomial
    (parameterEvaluation (0 : ρ → ℝ)) hN (relationCoefficient f)
    (fun i m ↦ derivativeExponent (witnessExponent m) i)
    (fun i m ↦ ((derivativeExponent_sum_le (witnessExponent m) i).trans
      (witnessExponent_sum_le m)).trans_lt hd)
    (objectiveCoefficient f d) (objectiveExponent f d)
  refine ⟨a, ha, fun p ε hε z hmin ↦ ?_⟩
  have h := hpoly (parameterEvaluation p) ε z hε.ne'
    (purePowerRelations_of_local_minimum f d hdpos p z ε hmin)
  dsimp only at h ⊢
  rw [eval_objective] at h
  have he : ε⁻¹ * (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p z =
      (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p z / ε := by
    rw [div_eq_mul_inv]
    ring
  simpa only [he] using h

end Evaluation


end MaxwellCriticalValues

/-! The integer residual for a degenerate equilibrium of the Maxwell field. -/

open Set
open scoped BigOperators

namespace MaxwellAlgebraic

open MaxwellCriticalValues

abbrev ResidualWitnesses (n : ℕ) := Witnesses n ⊕ Tests n

private def regroupVariables {n : ℕ} : Variables n ⊕ Tests n → Parameters n ⊕ ResidualWitnesses n
  | .inl (.inl p) => .inl p
  | .inl (.inr w) => .inr (.inl w)
  | .inr t => .inr (.inr t)

noncomputable def maxwellResidual (n : ℕ) : InputPolynomial (Parameters n) (ResidualWitnesses n) :=
  MvPolynomial.rename regroupVariables (residualSum (strictlyPositive (n := n)) testPolynomial)

theorem maxwellResidual_degree (n : ℕ) : (maxwellResidual n).totalDegree ≤ 22 := by
  exact (MvPolynomial.totalDegree_rename_le _ _).trans
    (residualSum_degree strictlyPositive testPolynomial 9 degree_testPolynomial)

theorem maxwellResidual_witness_count (n : ℕ) :
    Fintype.card (ResidualWitnesses n) = 3*n+13 := by
  change Fintype.card (Witnesses n ⊕ Tests n) = _
  rw [Fintype.card_sum, (parameter_witness_count n).2, test_count]
  omega

def configurationFromParameters {n : ℕ} (p : Parameters n → ℝ) : Configuration n :=
  (fun j ↦ p (.inl j), fun j ↦ WithLp.toLp 2 (fun i ↦ p (.inr (j, i))))

theorem configurationFromParameters_continuous (n : ℕ) :
    Continuous (configurationFromParameters (n := n)) := by
  apply Continuous.prodMk
  · exact continuous_pi fun j ↦ continuous_apply (Sum.inl j : Parameters n)
  · apply continuous_pi
    intro j
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_apply (Sum.inr (j, i) : Parameters n))

theorem parameterValues_configurationFromParameters {n : ℕ} (p : Parameters n → ℝ) :
    parameterValues (configurationFromParameters p).1 (configurationFromParameters p).2 = p := by
  funext j
  rcases j with j | ⟨j, i⟩ <;> rfl

theorem configurationFromParameters_parameterValues {n : ℕ} (p : Configuration n) :
    configurationFromParameters (parameterValues p.1 p.2) = p := by
  ext j <;> rfl

private theorem eval_maxwellResidual_split {n : ℕ} (p : Parameters n → ℝ)
    (w : Witnesses n → ℝ) (s : Tests n → ℝ) :
    polynomialWithParameters (maxwellResidual n) p (Sum.elim w s) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Sum.elim (Sum.elim p w) s)
        (residualSum (strictlyPositive (n := n)) testPolynomial) := by
  unfold polynomialWithParameters maxwellResidual
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  congr 1
  funext t
  rcases t with (i | j) | k <;> rfl

theorem maxwellResidual_nonnegative {n : ℕ} (p : Parameters n → ℝ) (z : ResidualWitnesses n → ℝ) :
    0 ≤ polynomialWithParameters (maxwellResidual n) p z := by
  let w (i : Witnesses n) := z (.inl i)
  let s (i : Tests n) := z (.inr i)
  have he : z = Sum.elim w s := by funext j; cases j <;> rfl
  rw [he, eval_maxwellResidual_split]
  exact residualSum_nonnegative _ _ _

theorem exists_maxwellResidual_zero_iff {n : ℕ} (p : Parameters n → ℝ) :
    (∃ z, polynomialWithParameters (maxwellResidual n) p z = 0) ↔
      ∃ x ∈ equilibriumFiber (configurationFromParameters p),
        ¬ HasNondegenerateHessianAt
          (potential (configurationFromParameters p).1 (configurationFromParameters p).2) x := by
  let q := (configurationFromParameters p).1
  let a := (configurationFromParameters p).2
  have he : parameterValues q a = p := parameterValues_configurationFromParameters p
  rw [← exists_sign_test_witness_iff q a, he]
  constructor
  · rintro ⟨z, hz⟩
    let w (i : Witnesses n) := z (.inl i)
    let s (i : Tests n) := z (.inr i)
    have hsplit : z = Sum.elim w s := by funext j; cases j <;> rfl
    rw [hsplit, eval_maxwellResidual_split] at hz
    exact ⟨w, (exists_residualSum_zero_iff strictlyPositive testPolynomial (Sum.elim p w)).1 ⟨s,hz⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs⟩ :=
      (exists_residualSum_zero_iff strictlyPositive testPolynomial (Sum.elim p w)).2 hw
    exact ⟨Sum.elim w s, (eval_maxwellResidual_split p w s).trans hs⟩

theorem exists_maxwell_critical_polynomial (n : ℕ) :
    ∃ a : Polynomial (Polynomial (ParameterRing (Parameters n))), a.coeff 0 ≠ 0 ∧
      ∀ p ε, 0 < ε → ∀ z,
        IsLocalMin (fun w ↦ 24 * polynomialWithParameters (maxwellResidual n) p w / ε +
          powerEnergy 12 w) z →
        let value := 24 * polynomialWithParameters (maxwellResidual n) p z / ε +
          powerEnergy 12 z
        a.eval₂ (Polynomial.eval₂RingHom (parameterEvaluation p) value) ε = 0 := by
  have h := exists_input_critical_value_polynomial (maxwellResidual n) 12
    ((maxwellResidual_degree n).trans_lt (by decide : 22 < 2*12-1))
  norm_num at h
  exact h


end MaxwellAlgebraic

/-! A degenerate equilibrium forces a critical value of the map which
recovers one charge site from the position of the equilibrium. -/

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace MaxwellAlgebraic

open MaxwellCriticalValues

private noncomputable def inverseKernel (v : Space) : Space :=
  (‖v‖ * Real.sqrt ‖v‖)⁻¹ • v

private theorem inverseKernel_kernel {v : Space} (hv : v ≠ 0) : inverseKernel (kernel v) = v := by
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hk : ‖kernel v‖ = ‖v‖⁻¹ ^ 2 := by
    rw [kernel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
    field_simp [hr.ne']
  have hs : Real.sqrt (‖v‖⁻¹ ^ 2) = ‖v‖⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.le)
  rw [inverseKernel, hk, hs, kernel, smul_smul]
  have hc : ((‖v‖⁻¹ ^ 2) * ‖v‖⁻¹)⁻¹ * (‖v‖ ^ 3)⁻¹ = 1 := by
    field_simp [hr.ne']
  rw [hc, one_smul]

private theorem inverseKernel_contDiffAt {v : Space} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 inverseKernel v := by
  have hp := norm_pos_iff.mpr hv
  have hr : ContDiffAt ℝ 1 (fun y : Space ↦ ‖y‖) v := contDiffAt_norm ℝ hv
  have hdenom : ‖v‖ * Real.sqrt ‖v‖ ≠ 0 := (mul_pos hp (Real.sqrt_pos.2 hp)).ne'
  exact ((hr.mul (hr.sqrt hp.ne')).inv hdenom).smul contDiffAt_id

private noncomputable def remainingForce {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space)
    (j : Fin n) (x : Space) : Space :=
  ∑ i ∈ Finset.univ.erase j, q i • kernel (x-a i)

private theorem force_update_site {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space)
    (j : Fin n) (u x : Space) :
    force q (Function.update a j u) x = q j • kernel (x-u) + remainingForce q a j x := by
  unfold force remainingForce
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem remainingForce_contDiffAt {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space)
    (j : Fin n) {x : Space} (h : ∀ i ≠ j, x ≠ a i) :
    ContDiffAt ℝ 1 (remainingForce q a j) x := by
  unfold remainingForce
  apply ContDiffAt.sum
  intro i hi
  have hdiff : ContDiffAt ℝ 1 (fun y : Space ↦ y-a i) x := contDiffAt_id.sub contDiffAt_const
  exact (contDiffAt_const (c := q i)).smul
    ((kernel_contDiffAt (sub_ne_zero.mpr (h i (Finset.ne_of_mem_erase hi)))).fun_comp x hdiff)

private noncomputable def recoverSite {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space)
    (j : Fin n) (x : Space) : Space :=
  x - inverseKernel ((q j)⁻¹ • (-remainingForce q a j x))

private theorem recovered_critical_site {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) (j : Fin n)
    (hq : q j ≠ 0) {u x : Space} (hx : x ∈ equilibriumFiber (q, Function.update a j u))
    (hbad : ¬ HasNondegenerateHessianAt (potential q (Function.update a j u)) x) :
    recoverSite q a j x = u ∧ DifferentiableAt ℝ (recoverSite q a j) x ∧
      (fderiv ℝ (recoverSite q a j) x).det = 0 := by
  obtain ⟨haway, hbalance⟩ := mem_fiber_iff.mp hx
  have hxu : x ≠ u := by simpa using haway j
  have hothers (i : Fin n) (hi : i ≠ j) : x ≠ a i := by
    simpa [Function.update_of_ne hi] using haway i
  change force q (Function.update a j u) x = 0 at hbalance
  rw [force_update_site] at hbalance
  have hkernel : (q j)⁻¹ • (-remainingForce q a j x) = kernel (x-u) := by
    have h := eq_neg_of_add_eq_zero_left hbalance
    simpa [smul_smul, inv_mul_cancel₀ hq] using
      (congrArg (fun y : Space ↦ (q j)⁻¹ • y) h).symm
  have hrecovered : recoverSite q a j x = u := by
    unfold recoverSite
    rw [hkernel, inverseKernel_kernel (sub_ne_zero.mpr hxu)]
    abel
  have hK : DifferentiableAt ℝ (fun y : Space ↦ kernel (y-u)) x :=
    ((kernel_contDiffAt (sub_ne_zero.mpr hxu)).fun_comp x
      (contDiffAt_id.sub contDiffAt_const)).differentiableAt one_ne_zero
  have hO := (remainingForce_contDiffAt q a j hothers).differentiableAt one_ne_zero
  let L := fderiv ℝ (fun y : Space ↦ kernel (y-u)) x
  let M := fderiv ℝ (remainingForce q a j) x
  have hfield : HasFDerivAt (force q (Function.update a j u)) (q j • L + M) x := by
    rw [funext (force_update_site q a j u)]
    change HasFDerivAt ((q j • fun y : Space ↦ kernel (y-u)) + remainingForce q a j)
      (q j • L + M) x
    exact (hK.hasFDerivAt.const_smul (q j)).add hO.hasFDerivAt
  have hxrange : x ∉ range (Function.update a j u) := fun ⟨i, hi⟩ ↦ haway i hi.symm
  unfold HasNondegenerateHessianAt at hbad
  push Not at hbad
  obtain ⟨v, hv, hessianZero⟩ := hbad
  have hvec : (q j • L + M) v = 0 := by
    have h := hessianZero ((q j • L + M) v)
    rw [hessian_force q (Function.update a j u) hxrange, hfield.fderiv, inner_neg_left,
      neg_eq_zero] at h
    exact inner_self_eq_zero.mp h
  have hLv : (q j)⁻¹ • (-M v) = L v := by
    have he : q j • L v + M v = 0 := hvec
    simpa [smul_smul, inv_mul_cancel₀ hq] using
      (congrArg (fun y : Space ↦ (q j)⁻¹ • y) (eq_neg_of_add_eq_zero_left he)).symm
  have hr : kernel (x-u) ≠ 0 := by
    apply smul_ne_zero _ (sub_ne_zero.mpr hxu)
    exact inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxu)))
  have hi := (inverseKernel_contDiffAt hr).differentiableAt one_ne_zero
  let I := fderiv ℝ inverseKernel (kernel (x-u))
  have hg : HasFDerivAt (fun y ↦ (q j)⁻¹ • (-remainingForce q a j y))
      ((q j)⁻¹ • (-M)) x := by
    change HasFDerivAt ((q j)⁻¹ • (-remainingForce q a j)) ((q j)⁻¹ • (-M)) x
    exact hO.hasFDerivAt.neg.const_smul ((q j)⁻¹)
  have hInvAt : HasFDerivAt inverseKernel I ((q j)⁻¹ • (-remainingForce q a j x)) := by
    rw [hkernel]
    exact hi.hasFDerivAt
  have hR : HasFDerivAt (recoverSite q a j)
      (ContinuousLinearMap.id ℝ Space - I.comp ((q j)⁻¹ • (-M))) x := by
    change HasFDerivAt (id - (inverseKernel ∘ fun y ↦ (q j)⁻¹ • (-remainingForce q a j y)))
      (ContinuousLinearMap.id ℝ Space - I.comp ((q j)⁻¹ • (-M))) x
    exact (hasFDerivAt_id x).sub (hInvAt.comp x hg)
  have hc : HasFDerivAt (fun y : Space ↦ y - inverseKernel (kernel (y-u)))
      (ContinuousLinearMap.id ℝ Space - I.comp L) x := by
    change HasFDerivAt (id - (inverseKernel ∘ fun y ↦ kernel (y-u)))
      (ContinuousLinearMap.id ℝ Space - I.comp L) x
    exact (hasFDerivAt_id x).sub (hi.hasFDerivAt.comp x hK.hasFDerivAt)
  have heq : (fun y : Space ↦ y - inverseKernel (kernel (y-u))) =ᶠ[𝓝 x] fun _ ↦ u := by
    filter_upwards [isOpen_ne.mem_nhds hxu] with y hy
    rw [inverseKernel_kernel (sub_ne_zero.mpr hy)]
    abel
  have hconst : ContinuousLinearMap.id ℝ Space - I.comp L = 0 := by
    rw [← hc.fderiv, heq.fderiv_eq]; simp
  have hvzero : (fderiv ℝ (recoverSite q a j) x) v = 0 := by
    rw [hR.fderiv, ← show (ContinuousLinearMap.id ℝ Space - I.comp L) v = 0 from
      by rw [hconst]; rfl]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hLv]
  refine ⟨hrecovered, hR.differentiableAt, ?_⟩
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hz
  exact hv (LinearMap.ker_eq_bot.mp hz (by simpa using hvzero))

theorem exists_site_without_degenerate_equilibria {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space)
    (j : Fin n) (hq : q j ≠ 0) {U : Set Space} {u : Space} (hU : U ∈ 𝓝 u) :
    ∃ b ∈ U, ∀ x ∈ equilibriumFiber (q, Function.update a j b),
      HasNondegenerateHessianAt (potential q (Function.update a j b)) x := by
  let r := recoverSite q a j
  let bad : Set Space := {x | DifferentiableAt ℝ r x ∧ (fderiv ℝ r x).det = 0}
  have hnull : volume (r '' bad) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x ↦ fderiv ℝ r x)
    · exact fun x hx ↦ hx.1.hasFDerivAt.hasFDerivWithinAt
    · exact fun x hx ↦ hx.2
  have hnot : ¬ U ⊆ r '' bad := fun h =>
    (Measure.measure_pos_of_mem_nhds volume hU).not_ge (hnull ▸ measure_mono h)
  obtain ⟨b, hb, hbn⟩ := Set.not_subset.mp hnot
  refine ⟨b, hb, fun x hx ↦ ?_⟩
  by_contra hb'
  obtain ⟨her, hdiff, hdet⟩ := recovered_critical_site q a j hq hx hb'
  exact hbn ⟨x, ⟨hdiff, hdet⟩, her⟩

theorem parameterValues_continuous (n : ℕ) :
    Continuous (fun p : Configuration n ↦ parameterValues p.1 p.2) := by
  apply continuous_pi
  rintro (j | ⟨j, i⟩)
  · exact (continuous_apply j).comp continuous_fst
  · exact (continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp ((continuous_apply j).comp continuous_snd))

theorem maxwellResidual_projection_has_empty_interior {n : ℕ} (hn : 0 < n) :
    interior {p : Parameters n → ℝ | ∃ z,
      MaxwellCriticalValues.polynomialWithParameters (maxwellResidual n) p z = 0} = ∅ := by
  classical
  let S : Set (Parameters n → ℝ) :=
    {p | ∃ z, MaxwellCriticalValues.polynomialWithParameters (maxwellResidual n) p z = 0}
  change interior S = ∅
  by_contra hnonempty
  have hU : (interior S).Nonempty := Set.nonempty_iff_ne_empty.2 hnonempty
  let j : Fin n := ⟨0, hn⟩
  have hdense : Dense {p : Parameters n → ℝ | p (.inl j) ≠ 0} := by
    simpa using MaxwellIntegerTransfer.dense_nonzero_eval (MvPolynomial.X (.inl j) :
      MvPolynomial (Parameters n) ℝ) (MvPolynomial.X_ne_zero _)
  obtain ⟨p, hpj, hp⟩ := hdense.exists_mem_open isOpen_interior hU
  let q := (configurationFromParameters p).1
  let a := (configurationFromParameters p).2
  let g (u : Space) := parameterValues q (Function.update a j u)
  have hg : Continuous g := (parameterValues_continuous n).comp
    (continuous_const.prodMk (continuous_const.update j continuous_id))
  have hgpoint : g (a j) = p := by
    unfold g
    rw [Function.update_eq_self]
    exact parameterValues_configurationFromParameters p
  have hU' : g ⁻¹' interior S ∈ 𝓝 (a j) :=
    (isOpen_interior.preimage hg).mem_nhds (by simpa only [mem_preimage, hgpoint] using hp)
  obtain ⟨b, hb, hgood⟩ :=
    exists_site_without_degenerate_equilibria q a j hpj hU'
  have hb' : g b ∈ S := interior_subset hb
  obtain ⟨x, hx, hbad⟩ := (exists_maxwellResidual_zero_iff (g b)).1 hb'
  have heq : configurationFromParameters (g b) = (q, Function.update a j b) :=
    configurationFromParameters_parameterValues (q, Function.update a j b)
  rw [heq] at hx hbad
  exact hbad (hgood x hx)

theorem exists_maxwell_discriminant {n : ℕ} (hn : 0 < n) :
    ∃ c : MaxwellCriticalValues.ParameterRing (Parameters n), c ≠ 0 ∧
      ∀ p, (∃ z, MaxwellCriticalValues.polynomialWithParameters (maxwellResidual n) p z = 0) →
        MaxwellCriticalValues.parameterEvaluation p c = 0 := by
  let F (z : (Parameters n → ℝ) × (ResidualWitnesses n → ℝ)) :=
    24 * polynomialWithParameters (maxwellResidual n) z.1 z.2
  have hF : Continuous F := continuous_const.mul (continuous_polynomialWithParameters _)
  have hF₀ : ∀ p z, 0 ≤ F (p,z) :=
    fun p z ↦ mul_nonneg (by norm_num) (maxwellResidual_nonnegative p z)
  have hthin : interior {p | ∃ z, F (p,z) = 0} = ∅ := by
    simpa [F] using maxwellResidual_projection_has_empty_interior hn
  obtain ⟨a, ha, hcrit⟩ := exists_maxwell_critical_polynomial n
  obtain ⟨c, hc, h⟩ := exists_nonzero_discriminant_of_critical_polynomial
    hF hF₀ (powerEnergy_continuous 12) (powerEnergy_nonnegative 12)
    (isCompact_powerEnergy_sublevel (by decide : 0 < 12)) parameterEvaluation
    continuous_parameterEvaluation a ha
    (fun p ε hε z hz ↦ hcrit p ε hε z (Filter.Eventually.of_forall hz)) hthin
  refine ⟨c, hc, fun p hp ↦ h p ?_⟩
  simpa [F] using hp


end MaxwellAlgebraic

/-! Coefficient bounds for the integer residual, and for iterated polynomial
rings used by the critical-value determinant. -/

open scoped BigOperators

namespace MaxwellCriticalValues

structure CoefficientWeight (R : Type*) [CommRing R] where
  weight : R → ℝ
  nonnegative : ∀ a, 0 ≤ weight a
  zero : weight 0 = 0
  one : weight 1 = 1
  neg : ∀ a, weight (-a) = weight a
  add_le : ∀ a b, weight (a+b) ≤ weight a + weight b
  mul_le : ∀ a b, weight (a*b) ≤ weight a * weight b

namespace CoefficientWeight

variable {R : Type*} [CommRing R]

theorem sum_le (w : CoefficientWeight R) {J : Type*} (s : Finset J) (f : J → R) :
    w.weight (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w.weight (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (w.add_le _ _).trans (add_le_add_right ih _)

theorem prod_le (w : CoefficientWeight R) {J : Type*} (s : Finset J) (f : J → R) :
    w.weight (∏ j ∈ s, f j) ≤ ∏ j ∈ s, w.weight (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (w.mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (w.nonnegative _))

theorem pow_le (w : CoefficientWeight R) (a : R) (n : ℕ) :
    w.weight (a^n) ≤ w.weight a ^ n := by
  simpa using w.prod_le (Finset.univ : Finset (Fin n)) (fun _ ↦ a)

theorem sub_le (w : CoefficientWeight R) (a b : R) :
    w.weight (a-b) ≤ w.weight a + w.weight b := by
  simpa [sub_eq_add_neg, w.neg] using w.add_le a (-b)

noncomputable def algebraMass {A : Type*} [AddCommMonoid A]
    (w : CoefficientWeight R) (p : AddMonoidAlgebra R A) : ℝ :=
  ∑ e ∈ p.coeff.support, w.weight (p.coeff e)

theorem algebraMass_coefficient_le {A : Type*} [AddCommMonoid A]
    (w : CoefficientWeight R) (p : AddMonoidAlgebra R A) (e : A) :
    w.weight (p.coeff e) ≤ algebraMass w p := by
  classical
  by_cases h : e ∈ p.coeff.support
  · exact Finset.single_le_sum (fun m _ ↦ w.nonnegative (p.coeff m)) h
  · rw [Finsupp.notMem_support_iff.1 h, w.zero]
    exact Finset.sum_nonneg fun m _ ↦ w.nonnegative (p.coeff m)

theorem algebraMass_single {A : Type*} [AddCommMonoid A]
    (w : CoefficientWeight R) (e : A) (r : R) :
    algebraMass w (AddMonoidAlgebra.single e r) = w.weight r := by
  classical
  by_cases hr : r = 0
  · simp [hr, algebraMass, w.zero]
  · simp [algebraMass, AddMonoidAlgebra.coeff_single, Finsupp.support_single_ne_zero, hr]

noncomputable def algebraWeight {A : Type*} [AddCommMonoid A]
    (w : CoefficientWeight R) : CoefficientWeight (AddMonoidAlgebra R A) where
  weight := algebraMass w
  nonnegative := fun p ↦ Finset.sum_nonneg fun e _ ↦ w.nonnegative (p.coeff e)
  zero := by simp [algebraMass]
  one := by
    rw [AddMonoidAlgebra.one_def, algebraMass_single, w.one]
  neg := by
    intro p
    have hh : (-p).coeff.support = p.coeff.support := Finsupp.support_neg p.coeff
    simp [algebraMass, hh, w.neg]
  add_le := by
    classical
    intro p q
    let U := p.coeff.support ∪ q.coeff.support
    have hp : (∑ e ∈ U, w.weight (p.coeff e)) = algebraMass w p := by
      exact (Finset.sum_subset Finset.subset_union_left
        (fun e _ he ↦ by rw [Finsupp.notMem_support_iff.1 he, w.zero])).symm
    have hq : (∑ e ∈ U, w.weight (q.coeff e)) = algebraMass w q := by
      exact (Finset.sum_subset Finset.subset_union_right
        (fun e _ he ↦ by rw [Finsupp.notMem_support_iff.1 he, w.zero])).symm
    calc
      algebraMass w (p+q) ≤ ∑ e ∈ U, w.weight ((p+q).coeff e) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add
          (fun e _ _ ↦ w.nonnegative ((p+q).coeff e))
      _ ≤ ∑ e ∈ U, (w.weight (p.coeff e) + w.weight (q.coeff e)) :=
        Finset.sum_le_sum (fun e _ ↦ w.add_le (p.coeff e) (q.coeff e))
      _ = _ := by rw [Finset.sum_add_distrib, hp, hq]
  mul_le := by
    classical
    intro p q
    let S := p.coeff.support ×ˢ q.coeff.support
    let deg (e : A × A) := e.1 + e.2
    let mass (e : A × A) := w.weight (p.coeff e.1) * w.weight (q.coeff e.2)
    have hterm (d : A) :
        w.weight ((p*q).coeff d) ≤ ∑ e ∈ S with deg e = d, mass e := by
      have hcoef : (p*q).coeff d = ∑ e ∈ S,
          if deg e = d then p.coeff e.1 * q.coeff e.2 else 0 := by
        simpa only [S, deg, Finset.sum_product, Finsupp.sum] using
          (AddMonoidAlgebra.coeff_mul p q d)
      rw [hcoef, Finset.sum_filter]
      refine (w.sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      split_ifs
      · exact w.mul_le _ _
      · rw [w.zero]
    calc
      algebraMass w (p*q) ≤ ∑ d ∈ (p*q).coeff.support, ∑ e ∈ S with deg e = d, mass e :=
        Finset.sum_le_sum fun d _ ↦ hterm d
      _ = ∑ e ∈ S with deg e ∈ (p*q).coeff.support, mass e :=
        Finset.sum_fiberwise_eq_sum_filter S _ deg mass
      _ ≤ ∑ e ∈ S, mass e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun e _ _ ↦ mul_nonneg (w.nonnegative _) (w.nonnegative _))
      _ = _ := by
        dsimp [S, mass, algebraMass]
        rw [Finset.sum_product, Finset.sum_mul]
        simp_rw [Finset.mul_sum]

noncomputable def comap {S : Type*} [CommRing S] (w : CoefficientWeight R)
    (φ : S →+* R) : CoefficientWeight S where
  weight a := w.weight (φ a)
  nonnegative _ := w.nonnegative _
  zero := by rw [map_zero, w.zero]
  one := by rw [map_one, w.one]
  neg _ := by rw [map_neg, w.neg]
  add_le _ _ := by rw [map_add]; exact w.add_le _ _
  mul_le _ _ := by rw [map_mul]; exact w.mul_le _ _

noncomputable def polynomialWeight (w : CoefficientWeight R) : CoefficientWeight (Polynomial R) :=
  (algebraWeight w).comap (Polynomial.toFinsuppIso R : Polynomial R ≃+* AddMonoidAlgebra R ℕ).toRingHom

theorem polynomialWeight_eq (w : CoefficientWeight R) (p : Polynomial R) :
    (polynomialWeight w).weight p = ∑ e ∈ p.support, w.weight (p.coeff e) := by
  rfl

theorem polynomialWeight_coefficient_le (w : CoefficientWeight R) (p : Polynomial R) (e : ℕ) :
    w.weight (p.coeff e) ≤ (polynomialWeight w).weight p :=
  algebraMass_coefficient_le w p.toFinsupp e

theorem polynomialWeight_C (w : CoefficientWeight R) (r : R) :
    (polynomialWeight w).weight (Polynomial.C r) = w.weight r := by
  exact algebraMass_single w 0 r

theorem polynomialWeight_X (w : CoefficientWeight R) :
    (polynomialWeight w).weight (Polynomial.X : Polynomial R) = 1 := by
  exact (algebraMass_single w 1 1).trans w.one

noncomputable def intWeight : CoefficientWeight ℤ where
  weight a := |(a : ℝ)|
  nonnegative _ := abs_nonneg _
  zero := by simp
  one := by simp
  neg _ := by simp
  add_le _ _ := by rw [Int.cast_add]; exact abs_add_le _ _
  mul_le _ _ := by rw [Int.cast_mul, abs_mul]

noncomputable def intPolynomialWeight (ρ : Type*) : CoefficientWeight (MvPolynomial ρ ℤ) :=
  algebraWeight intWeight

noncomputable def intPolynomialMass {ρ : Type*} (p : MvPolynomial ρ ℤ) : ℝ :=
  (intPolynomialWeight ρ).weight p

theorem intPolynomialMass_C {ρ : Type*} (r : ℤ) :
    intPolynomialMass (MvPolynomial.C r : MvPolynomial ρ ℤ) = |(r : ℝ)| :=
  algebraMass_single intWeight 0 r

theorem intPolynomialMass_X {ρ : Type*} (i : ρ) :
    intPolynomialMass (MvPolynomial.X i : MvPolynomial ρ ℤ) = 1 :=
  (algebraMass_single intWeight (Finsupp.single i 1) 1).trans intWeight.one

theorem intPolynomialMass_rename {ρ σ : Type*} (f : ρ → σ) (hf : Function.Injective f)
    (p : MvPolynomial ρ ℤ) : intPolynomialMass (MvPolynomial.rename f p) = intPolynomialMass p := by
  classical
  change (∑ d ∈ (MvPolynomial.rename f p).support, |(((MvPolynomial.rename f p).coeff d : ℤ) : ℝ)|) =
    ∑ d ∈ p.support, |((p.coeff d : ℤ) : ℝ)|
  rw [MvPolynomial.support_rename_of_injective hf, Finset.sum_image]
  · simp only [MvPolynomial.coeff_rename_mapDomain f hf]
  · exact fun _ _ _ _ h ↦ (Finsupp.mapDomain_injective hf) h

end CoefficientWeight


end MaxwellCriticalValues

/-! Initial coefficient heights of the concrete Maxwell polynomials. -/

open scoped BigOperators

namespace MaxwellAlgebraic

open MaxwellCriticalValues CoefficientWeight

private theorem mass_displacement {n : ℕ} (j : Fin n) (i : Fin 3) :
    intPolynomialMass (displacement j i) ≤ 2 := by
  unfold displacement
  refine ((intPolynomialWeight _).sub_le _ _).trans ?_
  change intPolynomialMass (position i : Poly n) + intPolynomialMass (site j i) ≤ 2
  norm_num [position, site, intPolynomialMass_X]

private theorem mass_dist {n : ℕ} (j : Fin n) :
    intPolynomialMass (distanceEquation j) ≤ 13 := by
  let w := intPolynomialWeight (Variables n)
  have hP (i : Fin 3) : w.weight (displacement j i ^ 2) ≤ 4 := by
    refine (w.pow_le _ _).trans ?_
    have h := mass_displacement j i
    change w.weight _ ≤ 2 at h
    calc
      w.weight (displacement j i)^2 ≤ (2 : ℝ)^2 :=
        pow_le_pow_left₀ (w.nonnegative _) h 2
      _ = 4 := by norm_num
  have hS : w.weight (∑ i, displacement j i ^ 2) ≤ 12 := by
    refine (w.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hP i
      _ = 12 := by norm_num
  have hU : w.weight (inverseDistance j ^ 2) ≤ 1 := by
    refine (w.pow_le _ _).trans ?_
    change intPolynomialMass (inverseDistance j) ^ 2 ≤ 1
    simp [inverseDistance, intPolynomialMass_X]
  change w.weight (distanceEquation j) ≤ 13
  unfold distanceEquation
  calc
    _ ≤ w.weight (inverseDistance j ^ 2 * ∑ i, displacement j i ^ 2) + w.weight 1 :=
      w.sub_le _ _
    _ ≤ w.weight (inverseDistance j ^ 2) *
          w.weight (∑ i, displacement j i ^ 2) + 1 := by
      rw [w.one]
      exact add_le_add_left (w.mul_le _ _) _
    _ ≤ 13 := by
      have h := mul_le_mul hU hS (w.nonnegative _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith

private theorem mass_force {n : ℕ} (i : Fin 3) :
    intPolynomialMass (forceEquation (n := n) i) ≤ 2 * n := by
  let w := intPolynomialWeight (Variables n)
  have hx (j : Fin n) : w.weight (charge j * inverseDistance j ^ 3) ≤ 1 := by
    refine (w.mul_le _ _).trans ?_
    have h := w.pow_le (inverseDistance j) 3
    rw [show w.weight (charge j) = 1 from intPolynomialMass_X _, one_mul]
    rw [show w.weight (inverseDistance j) = 1 from intPolynomialMass_X _, one_pow] at h
    exact h
  change w.weight (forceEquation i) ≤ 2 * n
  unfold forceEquation
  refine (w.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin n, (2 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ (w.mul_le _ _).trans
        (by
          have hd : w.weight (displacement j i) ≤ 2 := mass_displacement j i
          have h := mul_le_mul (hx j) hd (w.nonnegative (displacement j i)) (by norm_num : (0 : ℝ) ≤ 1)
          simpa using h)
    _ = _ := by simp [mul_comm]

private theorem mass_kernel {n : ℕ} (i : Fin 3) :
    intPolynomialMass (kernelEquation (n := n) i) ≤ 37 * n := by
  let w := intPolynomialWeight (Variables n)
  have hq (j : Fin n) : w.weight (charge j) = 1 := intPolynomialMass_X _
  have hv (k : Fin 3) : w.weight (kernelVector (n := n) k) = 1 := intPolynomialMass_X _
  have hd (j : Fin n) (k : Fin 3) : w.weight (displacement j k) ≤ 2 := mass_displacement j k
  have hu (j : Fin n) (m : ℕ) : w.weight (inverseDistance j ^ m) ≤ 1 := by
    have h := w.pow_le (inverseDistance j) m
    rw [show w.weight (inverseDistance j) = 1 from intPolynomialMass_X _, one_pow] at h
    exact h
  have h₃ : w.weight (MvPolynomial.C 3 : Poly n) = 3 := by
    change intPolynomialMass (MvPolynomial.C 3 : Poly n) = 3
    rw [intPolynomialMass_C]; norm_num
  have hfirst (j : Fin n) : w.weight (inverseDistance j ^ 3 * kernelVector i) ≤ 1 := by
    exact (w.mul_le _ _).trans (by simpa [hv] using hu j 3)
  have hsum (j : Fin n) :
      w.weight (∑ k, displacement j k * kernelVector k) ≤ 6 := by
    refine (w.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun k _ ↦
        (w.mul_le _ _).trans (by simpa [hv] using hd j k)
      _ = _ := by simp; norm_num
  have hsecond (j : Fin n) :
      w.weight ((MvPolynomial.C 3 : Poly n) * inverseDistance j^5 * displacement j i *
        (∑ k, displacement j k * kernelVector k)) ≤ 36 := by
    have h₁ : w.weight ((MvPolynomial.C 3 : Poly n) * inverseDistance j ^ 5) ≤ 3 := by
      apply (w.mul_le _ _).trans
      rw [h₃]
      linarith [hu j 5]
    have h₂ : w.weight ((MvPolynomial.C 3 : Poly n) * inverseDistance j ^ 5 *
        displacement j i) ≤ 6 := by
      exact (w.mul_le _ _).trans (by
        have h := mul_le_mul h₁ (hd j i) (w.nonnegative _) (by norm_num : (0 : ℝ) ≤ 3)
        linarith)
    exact (w.mul_le _ _).trans (by
      have h := mul_le_mul h₂ (hsum j) (w.nonnegative _) (by norm_num : (0 : ℝ) ≤ 6)
      linarith)
  change w.weight (kernelEquation i) ≤ 37 * n
  unfold kernelEquation
  refine (w.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin n, (37 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      refine (w.mul_le _ _).trans ?_
      rw [hq, one_mul]
      exact (w.sub_le _ _).trans (by linarith [hfirst j, hsecond j])
    _ = _ := by simp [mul_comm]

theorem mass_testPolynomial {n : ℕ} (t : Tests n) :
    intPolynomialMass (testPolynomial t) ≤ 37*((n : ℝ)+1) := by
  rcases t with (j | j) | ((i | i) | ⟨⟩)
  · change intPolynomialMass (inverseDistance j) ≤ _
    rw [show intPolynomialMass (inverseDistance j) = 1 from intPolynomialMass_X _]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · change intPolynomialMass (distanceEquation j) ≤ _
    linarith [mass_dist j, Nat.cast_nonneg (α := ℝ) n]
  · change intPolynomialMass (forceEquation i) ≤ _
    linarith [mass_force (n := n) i, Nat.cast_nonneg (α := ℝ) n]
  · change intPolynomialMass (kernelEquation i) ≤ _
    linarith [mass_kernel (n := n) i]
  · change intPolynomialMass (kernelNonzero (n := n)) ≤ _
    let w := intPolynomialWeight (Variables n)
    have h : w.weight (kernelNonzero (n := n)) ≤ 3 := by
      unfold kernelNonzero
      refine (w.sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (w.pow_le _ _).trans (by rw [show w.weight (kernelVector i) = 1 from intPolynomialMass_X _]; simp)
        _ = _ := by simp
    change intPolynomialMass (kernelNonzero (n := n)) ≤ 3 at h
    linarith [h, Nat.cast_nonneg (α := ℝ) n]

theorem mass_maxwellResidual (n : ℕ) :
    intPolynomialMass (maxwellResidual n) ≤ ((2*n+7 : ℕ) : ℝ) * (38*((n : ℝ)+1))^2 := by
  classical
  have hr : Function.Injective (regroupVariables (n := n)) := by
    intro x y heq
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      simp_all [regroupVariables]
  unfold maxwellResidual
  rw [intPolynomialMass_rename _ hr]
  let w := intPolynomialWeight (Variables n ⊕ Tests n)
  have hterm (j : Tests n) :
      w.weight (residual strictlyPositive testPolynomial j) ≤ 38*((n : ℝ)+1) := by
    have htest := mass_testPolynomial j
    have hrename : w.weight (MvPolynomial.rename Sum.inl (testPolynomial j)) ≤ 37*((n : ℝ)+1) := by
      change intPolynomialMass (MvPolynomial.rename Sum.inl (testPolynomial j)) ≤ _
      rw [intPolynomialMass_rename _ Sum.inl_injective]
      exact htest
    unfold MaxwellCriticalValues.residual
    split
    · have hX : w.weight ((MvPolynomial.X (.inr j) : MvPolynomial (Variables n ⊕ Tests n) ℤ)^2) ≤ 1 :=
        (w.pow_le _ _).trans (by rw [show w.weight (MvPolynomial.X (.inr j)) = 1 from intPolynomialMass_X _]; simp)
      refine (w.sub_le _ _).trans ?_
      rw [w.one]
      have hmul := (w.mul_le (MvPolynomial.rename Sum.inl (testPolynomial j)) _).trans
        (mul_le_mul hrename hX (w.nonnegative _) (by positivity))
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith [hrename, Nat.cast_nonneg (α := ℝ) n]
  change w.weight (residualSum strictlyPositive testPolynomial) ≤ _
  unfold residualSum
  refine (w.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Tests n, (38*((n : ℝ)+1))^2 := by
      apply Finset.sum_le_sum
      intro j _
      exact (w.pow_le _ _).trans (pow_le_pow_left₀ (w.nonnegative _) (hterm j) _)
    _ = _ := by push_cast; simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, test_count]; push_cast; ring


end MaxwellAlgebraic

/-! Simultaneous coefficient and parameter-degree estimates for the
matrix used in elimination. -/

open scoped BigOperators Matrix

namespace MaxwellCriticalValues

structure CoefficientDegree (R : Type*) [CommRing R] where
  bounded : ℕ → R → Prop
  mono : ∀ {d e r}, d ≤ e → bounded d r → bounded e r
  zero : bounded 0 0
  one : bounded 0 1
  neg : ∀ {d r}, bounded d r → bounded d (-r)
  add : ∀ {d r s}, bounded d r → bounded d s → bounded d (r+s)
  mul : ∀ {d e r s}, bounded d r → bounded e s → bounded (d+e) (r*s)

namespace CoefficientDegree

variable {R : Type*} [CommRing R]

theorem sum (g : CoefficientDegree R) {J : Type*} (s : Finset J) (f : J → R)
    {d : ℕ} (h : ∀ j ∈ s, g.bounded d (f j)) : g.bounded d (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using g.mono (Nat.zero_le d) g.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact g.add (h j (Finset.mem_insert_self _ _)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem prod (g : CoefficientDegree R) {J : Type*} (s : Finset J) (f : J → R)
    {d : ℕ} (h : ∀ j ∈ s, g.bounded d (f j)) : g.bounded (s.card*d) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, Nat.zero_mul] using g.one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact g.mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

def polynomial (g : CoefficientDegree R) : CoefficientDegree (Polynomial R) where
  bounded d p := ∀ n, g.bounded d (p.coeff n)
  mono h hp n := g.mono h (hp n)
  zero n := by simpa only [Polynomial.coeff_zero] using g.zero
  one n := by
    rw [Polynomial.coeff_one]
    split <;> first | exact g.one | exact g.zero
  neg h n := by rw [Polynomial.coeff_neg]; exact g.neg (h n)
  add hp hq n := by rw [Polynomial.coeff_add]; exact g.add (hp n) (hq n)
  mul hp hq n := by
    rw [Polynomial.coeff_mul]
    exact g.sum _ _ (fun jk _ ↦ g.mul (hp jk.1) (hq jk.2))

theorem polynomial_C (g : CoefficientDegree R) {d : ℕ} {a : R} (ha : g.bounded d a) :
    (polynomial g).bounded d (Polynomial.C a) := by
  intro n
  rw [Polynomial.coeff_C]
  split
  · exact ha
  · exact g.mono (Nat.zero_le _) g.zero

theorem polynomial_X (g : CoefficientDegree R) :
    (polynomial g).bounded 0 (Polynomial.X : Polynomial R) := by
  intro n
  rw [Polynomial.coeff_X]
  split <;> first | exact g.one | exact g.zero

def totalDegree (ρ : Type*) : CoefficientDegree (MvPolynomial ρ ℤ) where
  bounded d p := p.totalDegree ≤ d
  mono h hp := hp.trans h
  zero := by simp
  one := by simp
  neg h := by simpa only [MvPolynomial.totalDegree_neg] using h
  add hp hq := (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  mul hp hq := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

end CoefficientDegree

section BoundedMatrix

variable {R ι J L : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype L]

/-- Every entry of the critical-value matrix obeys the bounds propagated
through the monomial reductions. -/
theorem exists_bounded_power_matrix {N : ℕ} (hN : 0 < N)
    (coef : ι → J → R) (exp : ι → J → ι → ℕ)
    (hdeg : ∀ i j, (∑ k, exp i j k) < N)
    (valueCoef : L → R) (valueExp : L → ι → ℕ)
    (Bound : ℕ → R → Prop)
    (hmono : ∀ {d e r}, d ≤ e → Bound d r → Bound e r)
    (hzero : Bound 0 0) (hone : Bound 0 1)
    (hstep : ∀ i d (b : J → R), (∀ j, Bound d (b j)) →
      Bound (d + 1) (∑ j, coef i j * b j))
    (D : ℕ) (hD : ∀ (α : ι → Fin N) j, (∑ i, (valueExp j i + (α i).val)) ≤ D)
    (OutputBound : R → Prop)
    (hrow : ∀ b : L → R, (∀ j, Bound D (b j)) →
      OutputBound (∑ j, valueCoef j * b j)) :
    ∃ M : Matrix (ι → Fin N) (ι → Fin N) R,
      (∀ α β, OutputBound (M α β)) ∧
      ∀ (φ : R →+* ℝ) (x : ι → ℝ),
        SatisfiesPowerRelations φ x N coef exp →
        let value := ∑ j, φ (valueCoef j) * monomialValue x (valueExp j)
        (Matrix.scalar (ι → Fin N) value - M.map φ).det = 0 := by
  classical
  have hex (α : ι → Fin N) (j : L) :=
    exists_power_reduction_with_bound (S := ℝ) N hN coef exp hdeg Bound hmono hzero hone
      hstep (fun i ↦ valueExp j i + (α i).val)
  choose c hcb hc using hex
  let M : Matrix (ι → Fin N) (ι → Fin N) R :=
    fun α β ↦ ∑ j, valueCoef j * c α j β
  refine ⟨M, fun α β ↦ hrow _ (fun j ↦ hmono (hD α j) (hcb α j β)), fun φ x hx ↦ ?_⟩
  let v : (ι → Fin N) → ℝ := fun α ↦ monomialValue x (fun i ↦ (α i).val)
  have hv : v ≠ 0 := by
    intro hv₀
    have h := congrFun hv₀ (fun _ ↦ (⟨0,hN⟩ : Fin N))
    simp [v, monomialValue] at h
  let t : ℝ := ∑ j, φ (valueCoef j) * monomialValue x (valueExp j)
  change (Matrix.scalar (ι → Fin N) t - M.map φ).det = 0
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨v,hv,?_⟩
  have hm : M.map φ *ᵥ v = t • v := by
    ext α
    change (∑ β, φ (∑ j, valueCoef j * c α j β) * v β) = t * v α
    calc
      _ = ∑ j, φ (valueCoef j) * (∑ β, φ (c α j β) * v β) := by
        simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = t * v α := by
        simp only [v, ← hc _ _ φ x hx, monomialValue_add, t, Finset.sum_mul, mul_assoc]
  rw [Matrix.sub_mulVec, hm, Matrix.scalar_apply, Matrix.diagonal_const_mulVec, sub_self]

open CoefficientWeight in
theorem exists_degree_and_weight_bounded_power_matrix
    (w : CoefficientWeight R) (g : CoefficientDegree R) {N : ℕ} (hN : 0 < N)
    (coef : ι → J → R) (exp : ι → J → ι → ℕ)
    (hdeg : ∀ i j, (∑ k, exp i j k) < N)
    (valueCoef : L → R) (valueExp : L → ι → ℕ)
    {A V : ℝ} (hA : 1 ≤ A)
    (hweight : ∀ i, ∑ j, w.weight (coef i j) ≤ A)
    (hvalue : ∑ j, w.weight (valueCoef j) ≤ V)
    (D E r : ℕ)
    (hg : ∀ i j, g.bounded D (coef i j))
    (hvg : ∀ j, g.bounded E (valueCoef j))
    (hr : ∀ (α : ι → Fin N) j, (∑ i, (valueExp j i + (α i).val)) ≤ r) :
    ∃ M : Matrix (ι → Fin N) (ι → Fin N) R,
      (∀ α β, w.weight (M α β) ≤ V*A^r ∧ g.bounded (E+r*D) (M α β)) ∧
      ∀ (φ : R →+* ℝ) (x : ι → ℝ),
        SatisfiesPowerRelations φ x N coef exp →
        let value := ∑ j, φ (valueCoef j) * monomialValue x (valueExp j)
        (Matrix.scalar (ι → Fin N) value - M.map φ).det = 0 := by
  refine exists_bounded_power_matrix hN coef exp hdeg valueCoef valueExp
    (fun d q ↦ w.weight q ≤ A^d ∧ g.bounded (d*D) q) ?_ ?_ ?_ ?_ r hr
    (fun q ↦ w.weight q ≤ V*A^r ∧ g.bounded (E+r*D) q) ?_
  · intro d e q hde h
    exact ⟨h.1.trans (pow_le_pow_right₀ hA hde), g.mono (Nat.mul_le_mul_right _ hde) h.2⟩
  · exact ⟨by simp [w.zero], by simpa only [Nat.zero_mul] using g.zero⟩
  · exact ⟨by simp [w.one], by simpa only [Nat.zero_mul] using g.one⟩
  · intro i d b hb
    constructor
    · calc
        _ ≤ ∑ j, w.weight (coef i j * b j) := w.sum_le _ _
        _ ≤ ∑ j, w.weight (coef i j) * A^d := Finset.sum_le_sum fun j _ ↦
          (w.mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb j).1 (w.nonnegative _))
        _ = (∑ j, w.weight (coef i j)) * A^d := (Finset.sum_mul ..).symm
        _ ≤ A^(d+1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (hweight i) (pow_nonneg (by linarith) _)
    · apply g.sum _ _
      intro j _
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact g.mul (hg i j) (hb j).2
  · intro b hb
    constructor
    · calc
        _ ≤ ∑ j, w.weight (valueCoef j * b j) := w.sum_le _ _
        _ ≤ ∑ j, w.weight (valueCoef j) * A^r := Finset.sum_le_sum fun j _ ↦
          (w.mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb j).1 (w.nonnegative _))
        _ = (∑ j, w.weight (valueCoef j)) * A^r := (Finset.sum_mul ..).symm
        _ ≤ V*A^r := mul_le_mul_of_nonneg_right hvalue (pow_nonneg (by linarith) _)
    · exact g.sum _ _ (fun j _ ↦ g.mul (hvg j) (hb j).2)

end BoundedMatrix

section BoundedDeterminant

open CoefficientWeight

variable {β R : Type*} [Fintype β] [DecidableEq β] [CommRing R]

private theorem weight_polynomial_map_C (w : CoefficientWeight R) (p : Polynomial R) :
    (polynomialWeight (polynomialWeight w)).weight (p.map Polynomial.C) =
      (polynomialWeight w).weight p := by
  rw [polynomialWeight_eq, polynomialWeight_eq, Polynomial.support_map_of_injective _ Polynomial.C_injective]
  simp only [Polynomial.coeff_map, polynomialWeight_C]

private theorem signed_weight (w : CoefficientWeight R) (u : ℤˣ) (a : R) :
    w.weight (u • a) ≤ w.weight a := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, w.neg]
      using (le_rfl : w.weight a ≤ w.weight a)

private theorem signed_degree (g : CoefficientDegree R) (u : ℤˣ) {d a} (ha : g.bounded d a) :
    g.bounded d (u • a) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using ha
  · simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] using g.neg ha

theorem criticalDeterminant_coefficient_budget (w : CoefficientWeight R) (g : CoefficientDegree R)
    (M : Matrix β β (Polynomial R)) {D : ℕ} {W : ℝ}
    (hW : ∀ i j, (polynomialWeight w).weight (M i j) ≤ W)
    (hD : ∀ i j, (CoefficientDegree.polynomial g).bounded D (M i j)) :
    let a := (criticalDeterminant M).reverse
    (polynomialWeight w).weight (a.coeff 0) ≤
      (Nat.factorial (Fintype.card β) : ℝ) * (1+W) ^ Fintype.card β ∧
    ∀ j, g.bounded (Fintype.card β * D) ((a.coeff 0).coeff j) := by
  classical
  let B : Matrix β β (Polynomial (Polynomial R)) :=
    Matrix.scalar β (Polynomial.C Polynomial.X) -
      M.map (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R))
  let w₂ := polynomialWeight (polynomialWeight w)
  let g₂ := CoefficientDegree.polynomial (CoefficientDegree.polynomial g)
  have ws (i j : β) : w₂.weight ((Matrix.scalar β (Polynomial.C Polynomial.X)) i j) ≤ 1 := by
    rw [Matrix.scalar_apply]
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, w₂, polynomialWeight_C, polynomialWeight_X, le_rfl]
    · rw [Matrix.diagonal_apply_ne _ h, w₂.zero]
      norm_num
  have ds (i j : β) : g₂.bounded D ((Matrix.scalar β (Polynomial.C Polynomial.X)) i j) := by
    rw [Matrix.scalar_apply]
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact g₂.mono (Nat.zero_le _) ((CoefficientDegree.polynomial g).polynomial_C (g.polynomial_X))
    · rw [Matrix.diagonal_apply_ne _ h]
      exact g₂.mono (Nat.zero_le _) g₂.zero
  have hw (i j : β) : w₂.weight (B i j) ≤ 1+W := by
    refine (w₂.sub_le _ _).trans (add_le_add (ws i j) ?_)
    rw [Matrix.map_apply]
    exact (weight_polynomial_map_C w (M i j)).le.trans (hW i j)
  have hd (i j : β) : g₂.bounded D (B i j) := by
    rw [show B i j = _ - _ from rfl, sub_eq_add_neg]
    apply g₂.add (ds i j)
    apply g₂.neg
    intro k
    change g.polynomial.bounded D (((M i j).map Polynomial.C).coeff k)
    rw [Polynomial.coeff_map]
    exact g.polynomial_C (hD i j k)
  change (polynomialWeight w).weight (B.det.reverse.coeff 0) ≤ _ ∧
    ∀ j, g.bounded _ ((B.det.reverse.coeff 0).coeff j)
  rw [Polynomial.coeff_zero_reverse]
  constructor
  · calc
      _ ≤ w₂.weight B.det := polynomialWeight_coefficient_le _ _ _
      _ ≤ _ := determinant_weight_le B w₂.weight w₂.nonnegative
        (fun b ↦ w₂.sum_le _ b) (fun b ↦ w₂.prod_le _ b)
        (fun σ q ↦ signed_weight w₂ (Equiv.Perm.sign σ) q) hw
  · have hb : g₂.bounded (Fintype.card β * D) B.det := by
      rw [Matrix.det_apply]
      apply g₂.sum _ _
      intro σ _
      apply signed_degree
      simpa only [Finset.card_univ] using
        g₂.prod (Finset.univ : Finset β) (fun i ↦ B (σ i) i) (fun i _ ↦ hd (σ i) i)
    exact hb B.det.natDegree

end BoundedDeterminant



end MaxwellCriticalValues

/-! Quantitative estimates for the determinant of an integer input
polynomial in parameter and witness variables. -/

open scoped BigOperators

namespace MaxwellCriticalValues

open CoefficientWeight

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

theorem intPolynomialMass_natCast (a : ℕ) :
    intPolynomialMass (a : MvPolynomial ρ ℤ) = (a : ℝ) := by
  rw [← map_natCast MvPolynomial.C a, intPolynomialMass_C]
  simp

private theorem coefficientTerm_weight (f : InputPolynomial ρ ι) (m : f.support) :
    intPolynomialMass (coefficientTerm f m) ≤ |((f.coeff m.val : ℤ) : ℝ)| := by
  let w := intPolynomialWeight ρ
  have hx (i : ρ) : w.weight ((MvPolynomial.X i)^m.val (.inl i)) ≤ 1 := by
    refine (w.pow_le _ _).trans ?_
    rw [show w.weight (MvPolynomial.X i) = 1 from intPolynomialMass_X i, one_pow]
  have hp : w.weight (∏ i : ρ, (MvPolynomial.X i)^m.val (.inl i)) ≤ 1 := by
    refine (w.prod_le _ _).trans ?_
    simpa using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : ρ ↦ (1 : ℝ))
      (fun i _ ↦ w.nonnegative _) (fun i _ ↦ hx i)
  apply (w.mul_le _ _).trans
  rw [show w.weight (MvPolynomial.C (f.coeff m.val)) = _ from intPolynomialMass_C _]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (abs_nonneg _)

private theorem coefficientTerm_degree (f : InputPolynomial ρ ι) (m : f.support) :
    (coefficientTerm f m).totalDegree ≤ f.totalDegree := by
  classical
  have h := MvPolynomial.le_totalDegree m.property
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type] at h
  have h' : (∑ i : ρ, m.val (.inl i)) ≤ f.totalDegree := (Nat.le_add_right _ _).trans h
  unfold coefficientTerm
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ ?_).trans h')
  simpa [MvPolynomial.totalDegree_X] using
    (MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial ρ ℤ) (m.val (.inl i)))

private theorem natCast_degree (n : ℕ) :
    (n : MvPolynomial ρ ℤ).totalDegree = 0 := by
  rw [← map_natCast MvPolynomial.C n, MvPolynomial.totalDegree_C]

theorem exists_input_critical_value_polynomial_bounded (f : InputPolynomial ρ ι)
    (D : ℕ) (hD : f.totalDegree ≤ D) (d : ℕ) (hd : D < 2*d-1) :
    let m := Fintype.card ι
    let N := 2*d-1
    let b := N^m
    let r := 2*d+m*N
    let A : ℝ := 1+(D : ℝ)*intPolynomialMass f
    let V : ℝ := (2*d : ℕ)*intPolynomialMass f + m
    ∃ a : Polynomial (Polynomial (ParameterRing ρ)), a.coeff 0 ≠ 0 ∧
      (polynomialWeight (intPolynomialWeight ρ)).weight (a.coeff 0) ≤
        (b.factorial : ℝ) * (1+V*A^r)^b ∧
      (∀ j, ((a.coeff 0).coeff j).totalDegree ≤ b*(D+r*D)) ∧
      ∀ p ε, 0 < ε → ∀ z,
        IsLocalMin (fun w ↦ (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p w / ε +
          powerEnergy d w) z →
        let value := (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p z / ε +
          powerEnergy d z
        a.eval₂ (Polynomial.eval₂RingHom (parameterEvaluation p) value) ε = 0 := by
  classical
  dsimp only
  let w := intPolynomialWeight ρ
  let g := CoefficientDegree.totalDegree ρ
  let wU := polynomialWeight w
  let A := 1 + (D : ℝ) * intPolynomialMass f
  let V := (↑(2*d : ℕ) : ℝ) * intPolynomialMass f + (Fintype.card ι : ℝ)
  let N := 2*d-1
  let r := 2*d + Fintype.card ι * N
  have hdpos : 0 < d := by omega
  have hN : 0 < N := by dsimp [N]; omega
  have hA : 1 ≤ A := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) ((intPolynomialWeight _).nonnegative f))
  have hge (i : ι) (m : f.support) :
      (∑ k, derivativeExponent (witnessExponent m) i k) < N :=
    ((derivativeExponent_sum_le (witnessExponent m) i).trans
      ((witnessExponent_sum_le m).trans hD)).trans_lt hd
  have hmass : (∑ m : f.support, |((f.coeff m.val : ℤ) : ℝ)|) = intPolynomialMass f := by
    change (∑ m : f.support, |((f.coeff m.val : ℤ) : ℝ)|) =
      ∑ m ∈ f.support, |((f.coeff m : ℤ) : ℝ)|
    exact Finset.sum_coe_sort f.support (fun m ↦ |((f.coeff m : ℤ) : ℝ)|)
  have hmw (i : ι) (m : f.support) :
      wU.weight (relationCoefficient f i m) ≤ |((f.coeff m.val : ℤ) : ℝ)| * D := by
    unfold relationCoefficient
    rw [wU.neg]
    refine (wU.mul_le _ _).trans ?_
    rw [show wU.weight Polynomial.X = 1 from polynomialWeight_X w, one_mul,
      show wU.weight (Polynomial.C _) = w.weight _ from polynomialWeight_C w _]
    refine (w.mul_le _ _).trans ?_
    have hi : witnessExponent m i ≤ D := by
      exact (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (witnessExponent m j))
        (Finset.mem_univ i)).trans ((witnessExponent_sum_le m).trans hD)
    rw [show w.weight (witnessExponent m i : ParameterRing ρ) = _ from intPolynomialMass_natCast _]
    exact mul_le_mul (coefficientTerm_weight f m) (by exact_mod_cast hi)
      (Nat.cast_nonneg _) (abs_nonneg _)
  have hw (i : ι) : (∑ m, wU.weight (relationCoefficient f i m)) ≤ A := by
    calc
      _ ≤ ∑ m : f.support, |((f.coeff m.val : ℤ) : ℝ)| * D :=
        Finset.sum_le_sum (fun m _ ↦ hmw i m)
      _ = intPolynomialMass f * D := by rw [← Finset.sum_mul, hmass]
      _ ≤ A := by dsimp [A]; linarith
  have hG (i : ι) (m : f.support) :
      (CoefficientDegree.polynomial g).bounded D (relationCoefficient f i m) := by
    unfold relationCoefficient
    apply (CoefficientDegree.polynomial g).neg
    rw [← Nat.zero_add D]
    apply (CoefficientDegree.polynomial g).mul g.polynomial_X
    apply g.polynomial_C
    rw [← Nat.add_zero D]
    apply g.mul ((coefficientTerm_degree f m).trans hD)
    exact (natCast_degree _).le
  have hV : (∑ j, wU.weight (objectiveCoefficient f d j)) ≤ V := by
    rw [Fintype.sum_sum_type]
    apply add_le_add
    · calc
        _ ≤ ∑ m : f.support, (↑(2*d : ℕ) : ℝ) * |((f.coeff m.val : ℤ) : ℝ)| := by
          apply Finset.sum_le_sum
          intro m _
          change wU.weight (Polynomial.X * Polynomial.C ((↑(2*d : ℕ) :
            ParameterRing ρ) * coefficientTerm f m)) ≤ _
          refine (wU.mul_le _ _).trans ?_
          rw [show wU.weight Polynomial.X = 1 from polynomialWeight_X w, one_mul,
            show wU.weight (Polynomial.C _) = w.weight _ from polynomialWeight_C w _]
          refine (w.mul_le _ _).trans ?_
          rw [show w.weight ((2*d : ℕ) : ParameterRing ρ) = _ from intPolynomialMass_natCast _]
          exact mul_le_mul_of_nonneg_left (coefficientTerm_weight f m) (Nat.cast_nonneg _)
        _ = _ := by rw [← Finset.mul_sum, hmass]
    · simp [objectiveCoefficient, wU.one]
  have hVG (j : f.support ⊕ ι) :
      (CoefficientDegree.polynomial g).bounded D (objectiveCoefficient f d j) := by
    rcases j with m | i
    · unfold objectiveCoefficient
      rw [← Nat.zero_add D]
      apply (CoefficientDegree.polynomial g).mul g.polynomial_X
      apply g.polynomial_C
      rw [← Nat.zero_add D]
      exact g.mul (natCast_degree _).le ((coefficientTerm_degree f m).trans hD)
    · exact (CoefficientDegree.polynomial g).mono (Nat.zero_le _) (CoefficientDegree.polynomial g).one
  have hre (α : ι → Fin N) (j : f.support ⊕ ι) :
      (∑ i, (objectiveExponent f d j i + (α i).val)) ≤ r := by
    rw [Finset.sum_add_distrib]
    apply Nat.add_le_add
    · rcases j with m | i
      · exact (witnessExponent_sum_le m).trans (hD.trans (by omega))
      · simp [objectiveExponent]
    · calc
        _ ≤ ∑ _i : ι, N := Finset.sum_le_sum (fun i _ ↦ (α i).isLt.le)
        _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨M, hM, hMv⟩ := exists_degree_and_weight_bounded_power_matrix wU
    (CoefficientDegree.polynomial g) hN (relationCoefficient f)
    (fun i m ↦ derivativeExponent (witnessExponent m) i) hge
    (objectiveCoefficient f d) (objectiveExponent f d) hA hw hV D D r hG hVG hre
  have hH := criticalDeterminant_ne_zero M (parameterEvaluation (0 : ρ → ℝ))
  have hB := criticalDeterminant_coefficient_budget w g M
    (fun i j ↦ (hM i j).1) (fun i j ↦ (hM i j).2)
  rw [Fintype.card_fun, Fintype.card_fin] at hB
  refine ⟨(criticalDeterminant M).reverse, (reverse_critical_polynomial (S := ℝ) hH).1,
    hB.1, hB.2, fun p ε hε z hmin ↦ ?_⟩
  let v : ℝ := (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p z / ε + powerEnergy d z
  change (criticalDeterminant M).reverse.eval₂
    (Polynomial.eval₂RingHom (parameterEvaluation p) v) ε = 0
  apply ((reverse_critical_polynomial hH).2 _ _ hε.ne').2
  rw [eval₂_criticalDeterminant]
  have hh := hMv (Polynomial.eval₂RingHom (parameterEvaluation p) ε⁻¹) z
    (purePowerRelations_of_local_minimum f d hdpos p z ε hmin)
  dsimp only at hh
  rw [eval_objective] at hh
  have hev : ε⁻¹ * (↑(2*d : ℕ) : ℝ) * polynomialWithParameters f p z + powerEnergy d z = v := by
    simp only [v, div_eq_mul_inv]
    ring
  simpa only [hev] using hh


end MaxwellCriticalValues

/-! Apply the bounded critical polynomial to the graph x ↦ 1/P(x). -/

open Set Filter MaxwellIntegerTransfer
open scoped BigOperators Topology

namespace MaxwellCriticalValues

open CoefficientWeight

noncomputable def criticalValueMassBound (m D : ℕ) (H : ℝ) : ℝ :=
  let d := D+1
  let N := 2*d-1
  let b := N^m
  let r := 2*d+m*N
  (b.factorial : ℝ) * (1 + ((↑(2*d : ℕ) : ℝ)*H+m) * (1+(D : ℝ)*H)^r)^b

def criticalValueDegreeBound (m D : ℕ) : ℕ :=
  let d := D+1
  let N := 2*d-1
  let b := N^m
  let r := 2*d+m*N
  b * (D+r*D)

section Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def graphInclusion (i : ι) : Empty ⊕ (ι ⊕ Unit) := .inr (.inl i)

noncomputable def reciprocalResidual (P : MvPolynomial ι ℤ) :
    InputPolynomial Empty (ι ⊕ Unit) :=
  (MvPolynomial.rename graphInclusion P * MvPolynomial.X (.inr (.inr ())) - 1)^2

theorem reciprocalResidual_degree (P : MvPolynomial ι ℤ) :
    (reciprocalResidual P).totalDegree ≤ 2*(P.totalDegree+1) := by
  unfold reciprocalResidual
  refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 ?_)
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (MvPolynomial.totalDegree_rename_le _ _) ?_)
  simp

theorem reciprocalResidual_weight (P : MvPolynomial ι ℤ) :
    intPolynomialMass (reciprocalResidual P) ≤ (intPolynomialMass P+1)^2 := by
  let w := intPolynomialWeight (Empty ⊕ (ι ⊕ Unit))
  have hr : w.weight (MvPolynomial.rename graphInclusion P) = intPolynomialMass P :=
    intPolynomialMass_rename _ (by intro i j h; simpa [graphInclusion] using h) P
  have hx : w.weight (MvPolynomial.X (.inr (.inr ()))) = 1 := intPolynomialMass_X _
  have h := (w.mul_le (MvPolynomial.rename graphInclusion P) (MvPolynomial.X (.inr (.inr ())))).trans
    (by rw [hr,hx,mul_one])
  let q := MvPolynomial.rename graphInclusion P * MvPolynomial.X (.inr (.inr ()))
  change w.weight ((q-1)^2) ≤ _
  refine (w.pow_le _ _).trans (pow_le_pow_left₀ (w.nonnegative _) ?_ _)
  exact (w.sub_le _ _).trans (by rw [w.one]; exact add_le_add_left h _)

private def pack (x : (ι → ℝ) × ℝ) : ι ⊕ Unit → ℝ :=
  Sum.elim x.1 fun _ ↦ x.2

private def unpack (x : ι ⊕ Unit → ℝ) : (ι → ℝ) × ℝ :=
  (fun i ↦ x (.inl i), x (.inr ()))

private theorem unpack_continuous : Continuous (unpack (ι := ι)) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i ↦ continuous_apply (Sum.inl i : ι ⊕ Unit)
  · exact continuous_apply (Sum.inr () : ι ⊕ Unit)

private theorem eval_reciprocalResidual (P : MvPolynomial ι ℤ) (z : ι ⊕ Unit → ℝ) :
    polynomialWithParameters (reciprocalResidual P) (0 : Empty → ℝ) z =
      (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (unpack z).1 P * (unpack z).2 - 1)^2 := by
  simp [reciprocalResidual, polynomialWithParameters, MvPolynomial.eval₂_rename,
    graphInclusion, unpack, Function.comp_def]

private noncomputable def removeEmptyParameters : ParameterRing Empty ≃+* ℤ :=
  MvPolynomial.isEmptyRingEquiv ℤ Empty

private theorem parameterEvaluation_empty (q : ParameterRing Empty) :
    parameterEvaluation (0 : Empty → ℝ) q = (removeEmptyParameters q : ℝ) := by
  rw [← removeEmptyParameters.symm_apply_apply q]
  simp [removeEmptyParameters, parameterEvaluation]

private theorem mass_removeEmptyParameters (q : ParameterRing Empty) :
    |(removeEmptyParameters q : ℝ)| = intPolynomialMass q := by
  have hh : q = MvPolynomial.C (removeEmptyParameters q) := by
    conv_lhs => rw [← removeEmptyParameters.symm_apply_apply q]
    simp [removeEmptyParameters]
  conv_rhs => rw [hh]
  exact (intPolynomialMass_C _).symm

theorem radius_of_integer_polynomial (P : MvPolynomial ι ℤ) {p : ι → ℝ}
    (hp : MvPolynomial.eval₂Hom (Int.castRingHom ℝ) p P ≠ 0) :
    let f (z : ι → ℝ) := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) z P
    let D := 2*(P.totalDegree+1)
    let H := (intPolynomialMass P+1)^2
    ∃ z : (ι → ℝ) × ℝ, z.1 ∈ connectedComponentIn {x | f x ≠ 0} p ∧
      f z.1 * z.2 = 1 ∧ ‖z‖ ≤ 1 + criticalValueMassBound (Fintype.card ι+1) D H := by
  classical
  dsimp only
  let D := 2*(P.totalDegree+1)
  let d := D+1
  let m := Fintype.card (ι ⊕ Unit)
  let H := (intPolynomialMass P+1)^2
  let f (z : ι → ℝ) := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) z P
  have hf : Continuous f := continuous_parameterEvaluation P
  have hd : 0 < d := by omega
  have hK : 0 < (↑(2*d : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*d by omega)
  obtain ⟨a, ha, hW, _, hpoly⟩ := exists_input_critical_value_polynomial_bounded (reciprocalResidual P)
    D (reciprocalResidual_degree P) d (by dsimp [d]; omega)
  let φ := parameterEvaluation (0 : Empty → ℝ)
  let A (ε : ℝ) := valueSpecialization a φ ((↑(2*d : ℕ) : ℝ)*ε)
  have hφ : Function.Injective φ := by
    intro x y he
    change parameterEvaluation (0 : Empty → ℝ) x = parameterEvaluation _ y at he
    have hh : (removeEmptyParameters x : ℝ) = (removeEmptyParameters y : ℝ) := by
      simpa only [parameterEvaluation_empty] using he
    exact removeEmptyParameters.injective (by exact_mod_cast hh)
  have hA₀ : A 0 ≠ 0 := by
    simpa [A] using valueSpecialization_zero_ne_zero a φ hφ ha
  have hA : Continuous (fun t : ℝ × ℝ ↦ (A t.1).eval t.2) :=
    (continuous_eval_valueSpecialization a φ).comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hcrit (ε : ℝ) (hε : 0 < ε) (z : (ι → ℝ) × ℝ)
      (hz : IsLocalMin (fun w : (ι → ℝ) × ℝ ↦ (f w.1 * w.2-1)^2/ε + pairPowerEnergy d w) z) :
      (A ε).eval ((f z.1 * z.2-1)^2/ε + pairPowerEnergy d z) = 0 := by
    have hunpack : unpack (pack z) = z := by cases z; rfl
    have hz' : IsLocalMin (fun w : (ι ⊕ Unit) → ℝ ↦
        (f (unpack w).1 * (unpack w).2-1)^2/ε + pairPowerEnergy d (unpack w)) (pack z) := by
      have hh := hz
      rw [← hunpack] at hh
      exact hh.comp_continuous unpack_continuous.continuousAt
    have hpack (w : ι ⊕ Unit → ℝ) : pack (unpack w) = w := by
      funext i
      rcases i with i | ⟨⟩ <;> rfl
    have he (w : ι ⊕ Unit → ℝ) :
        (↑(2*d : ℕ) : ℝ) * polynomialWithParameters (reciprocalResidual P) (0 : Empty → ℝ) w /
            ((↑(2*d : ℕ) : ℝ)*ε) + powerEnergy d w =
          (f (unpack w).1 * (unpack w).2-1)^2 / ε + pairPowerEnergy d (unpack w) := by
      rw [eval_reciprocalResidual]
      change _ = _ + powerEnergy d (pack (unpack w))
      rw [hpack]
      rw [mul_div_mul_left _ _ hK.ne']
    have hmin : IsLocalMin (fun w ↦ (↑(2*d : ℕ) : ℝ) *
        polynomialWithParameters (reciprocalResidual P) (0 : Empty → ℝ) w /
          ((↑(2*d : ℕ) : ℝ)*ε) + powerEnergy d w) (pack z) := by
      simp only [he]
      exact hz'
    have hh := hpoly (0 : Empty → ℝ) _ (mul_pos hK hε) (pack z) hmin
    dsimp only at hh
    rw [he, hunpack] at hh
    rw [show A ε = valueSpecialization a φ ((↑(2*d : ℕ) : ℝ)*ε) from rfl, eval_valueSpecialization]
    exact hh
  obtain ⟨z, hz, hzGraph, hnorm⟩ := exists_reciprocal_component_point_at_power_cauchy_radius
    hd hf hp hA hA₀ hcrit
  let q := (a.coeff 0).map removeEmptyParameters.toRingHom
  have hq : A 0 = q.map (Int.castRingHom ℝ) := by
    simp only [A, mul_zero, valueSpecialization_zero, q, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro x
    exact parameterEvaluation_empty x
  let W := (polynomialWeight (intPolynomialWeight Empty)).weight (a.coeff 0)
  have hW₀ : 0 ≤ W := (polynomialWeight (intPolynomialWeight Empty)).nonnegative _
  have hcoeff (j : ℕ) : |(q.coeff j : ℝ)| ≤ W := by
    rw [Polynomial.coeff_map]
    change |(removeEmptyParameters ((a.coeff 0).coeff j) : ℝ)| ≤ W
    rw [mass_removeEmptyParameters]
    exact polynomialWeight_coefficient_le _ _ _
  have hbound := cauchyBound_of_integer_coeff_bounds q (H := ⟨W,hW₀⟩)
    (fun j ↦ by exact_mod_cast hcoeff j)
  have hbound' : ((A 0).cauchyBound : ℝ) ≤ W+1 := by
    rw [hq]
    exact_mod_cast hbound
  have hbudget : W ≤ criticalValueMassBound (Fintype.card ι+1) D H := by
    have hR := reciprocalResidual_weight P
    change intPolynomialMass (reciprocalResidual P) ≤ H at hR
    rw [← show m = Fintype.card ι + 1 from by simp [m]]
    apply hW.trans
    change (↑((2*d-1)^m).factorial : ℝ) *
        (1 + ((↑(2*d : ℕ) : ℝ)*intPolynomialMass (reciprocalResidual P) + ↑m) *
          (1 + (D : ℝ)*intPolynomialMass (reciprocalResidual P))^(2*d + m*(2*d-1)))^((2*d-1)^m) ≤
      (↑((2*d-1)^m).factorial : ℝ) *
        (1 + ((↑(2*d : ℕ) : ℝ)*H + ↑m) *
          (1 + (D : ℝ)*H)^(2*d + m*(2*d-1)))^((2*d-1)^m)
    have hnonneg : 0 ≤ intPolynomialMass (reciprocalResidual P) := (intPolynomialWeight _).nonnegative _
    gcongr
  exact ⟨z, hz, hzGraph, hnorm.trans (hbound'.trans (by linarith))⟩

end Graph


end MaxwellCriticalValues

/-! Arithmetic estimates for the double-exponential height. -/

open MaxwellIntegerTransfer
open scoped BigOperators

namespace MaxwellCriticalValues

private theorem twoPow_le_doubleExp (u : ℕ) : 2^u ≤ doubleExp u :=
  (Nat.lt_two_pow_self (n := 2^u)).le

private theorem doubleExp_pow_twoPow (u v : ℕ) :
    doubleExp u ^ (2^v) = doubleExp (u+v) := by
  simp only [doubleExp, ← pow_mul, ← pow_add]

private theorem doubleExp_mul_le (u v : ℕ) : doubleExp u * doubleExp v ≤ doubleExp (max u v+1) := by
  calc
    _ ≤ doubleExp (max u v) * doubleExp (max u v) :=
      Nat.mul_le_mul (doubleExp_mono (le_max_left _ _)) (doubleExp_mono (le_max_right _ _))
    _ = _ := by rw [← pow_two]; exact doubleExp_pow_twoPow _ 1

private theorem doubleExp_real_mul_le (u v : ℕ) :
    (doubleExp u : ℝ) * (doubleExp v : ℝ) ≤ (doubleExp (max u v+1) : ℝ) := by
  exact_mod_cast doubleExp_mul_le u v

private theorem doubleExp_real_pow_le {u v r : ℕ} (hr : r ≤ 2^v) :
    (doubleExp u : ℝ)^r ≤ (doubleExp (u+v) : ℝ) := by
  have hn : doubleExp u ^ r ≤ doubleExp u ^ (2^v) :=
    Nat.pow_le_pow_right (by have := two_le_doubleExp u; omega) hr
  rw [doubleExp_pow_twoPow] at hn
  exact_mod_cast hn

private theorem one_add_le_doubleExp_succ {a : ℝ} {u : ℕ} (h : a ≤ (doubleExp u : ℝ)) :
    1+a ≤ (doubleExp (u+1) : ℝ) := by
  have h2 : (2 : ℝ) ≤ (doubleExp u : ℝ) := by exact_mod_cast two_le_doubleExp u
  have he : (doubleExp (u+1) : ℝ) = (doubleExp u : ℝ)^2 := by
    exact_mod_cast (doubleExp_pow_twoPow u 1).symm
  rw [he]
  nlinarith only [h, h2, (mul_nonneg (show 0 ≤ (doubleExp u : ℝ)-2 by linarith)
    (show 0 ≤ (doubleExp u : ℝ)+1 by linarith))]

theorem criticalValueMassBound_le_doubleExp {m D u : ℕ} {H : ℝ}
    (hH₀ : 0 ≤ H) (hH : H ≤ (doubleExp u : ℝ))
    (hm : m ≤ 2^u) (hD : D ≤ 2^u) (hK : 2*(D+1) ≤ 2^u)
    (hb : (2*(D+1)-1)^m ≤ 2^u) (hr : 2*(D+1)+m*(2*(D+1)-1) ≤ 2^u) :
    criticalValueMassBound m D H ≤ (doubleExp (3*u+5) : ℝ) := by
  let T : ℝ := doubleExp u
  let K := 2*(D+1)
  let N := K-1
  let b := N^m
  let r := K+m*N
  let A := 1+(D : ℝ)*H
  let V := (K : ℝ)*H+(m : ℝ)
  have hT : 2 ≤ T := by change (2 : ℝ) ≤ (doubleExp u : ℝ); exact_mod_cast two_le_doubleExp u
  have hTwoT : (2^u : ℕ) ≤ doubleExp u := twoPow_le_doubleExp u
  have hdT : (D : ℝ) ≤ T := by change (D : ℝ) ≤ (doubleExp u : ℝ); exact_mod_cast hD.trans hTwoT
  have hmT : (m : ℝ) ≤ T := by change (m : ℝ) ≤ (doubleExp u : ℝ); exact_mod_cast hm.trans hTwoT
  have hkT : (K : ℝ) ≤ T := by change (K : ℝ) ≤ (doubleExp u : ℝ); exact_mod_cast hK.trans hTwoT
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hH₀)
  have hA₀ : 0 ≤ A := by linarith
  have hV₀ : 0 ≤ V := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hH₀) (Nat.cast_nonneg _)
  have hT₂ : T*T ≤ (doubleExp (u+1) : ℝ) := by
    simpa [T] using doubleExp_real_mul_le u u
  have hA : A ≤ (doubleExp (u+2) : ℝ) := by
    apply one_add_le_doubleExp_succ
    exact (mul_le_mul hdT hH hH₀ (by linarith)).trans hT₂
  have hV : V ≤ (doubleExp (u+2) : ℝ) := by
    have hh : T*T+T ≤ T^4 := by
      have hTT : T ≤ T*T := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ T by linarith) (show 0 ≤ T by linarith)
      calc
        _ ≤ T*T+T*T := add_le_add le_rfl hTT
        _ = 2*(T*T) := by ring
        _ ≤ (T*T)*(T*T) := mul_le_mul_of_nonneg_right (hT.trans hTT) (by positivity)
        _ = _ := by ring
    calc
      V ≤ T*T+T := add_le_add (mul_le_mul hkT hH hH₀ (by linarith)) hmT
      _ ≤ T^4 := hh
      _ = _ := by change (doubleExp u : ℝ)^4 = _; exact_mod_cast doubleExp_pow_twoPow u 2
  have hAP : A^r ≤ (doubleExp (2*u+2) : ℝ) := by
    exact (pow_le_pow_left₀ hA₀ hA _).trans
      (by simpa only [show u+2+u = 2*u+2 by omega] using (doubleExp_real_pow_le (u := u+2) hr))
  have hVA : V*A^r ≤ (doubleExp (2*u+3) : ℝ) := by
    have hu : max (u+2) (2*u+2) = 2*u+2 := max_eq_right (by omega)
    exact (mul_le_mul hV hAP (pow_nonneg hA₀ _) (by positivity)).trans
      (by simpa only [hu] using doubleExp_real_mul_le (u+2) (2*u+2))
  have hb₀ : (b : ℝ) ≤ T := by
    change (b : ℝ) ≤ (doubleExp u : ℝ)
    have hb' : b ≤ 2^u := hb
    exact_mod_cast hb'.trans hTwoT
  have hfact : (b.factorial : ℝ) ≤ (doubleExp (2*u) : ℝ) := by
    have hh (n : ℕ) : n.factorial ≤ n^n := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
    calc
      _ ≤ (b : ℝ)^b := by exact_mod_cast hh b
      _ ≤ T^b := pow_le_pow_left₀ (Nat.cast_nonneg _) hb₀ _
      _ ≤ _ := by
        rw [two_mul]
        exact doubleExp_real_pow_le (u := u) (v := u) (r := b) hb
  have hlarge : (1+V*A^r)^b ≤ (doubleExp (3*u+4) : ℝ) := by
    have hbnd := one_add_le_doubleExp_succ hVA
    exact (pow_le_pow_left₀ (by positivity) hbnd _).trans
      (by simpa only [show 2*u+3+1+u = 3*u+4 by omega] using
        doubleExp_real_pow_le (u := 2*u+4) hb)
  change (b.factorial : ℝ) * (1+V*A^r)^b ≤ _
  exact (mul_le_mul hfact hlarge (by positivity) (by positivity)).trans
    (by simpa only [max_eq_right (show 2*u ≤ 3*u+4 by omega)] using
      doubleExp_real_mul_le (2*u) (3*u+4))

theorem criticalValueDegreeBound_le {m D u : ℕ}
    (hD : D ≤ 2^u) (hb : (2*(D+1)-1)^m ≤ 2^u)
    (hr : 2*(D+1)+m*(2*(D+1)-1) ≤ 2^u) :
    criticalValueDegreeBound m D ≤ 2^(3*u+1) := by
  let b := (2*(D+1)-1)^m
  let r := 2*(D+1) + m*(2*(D+1)-1)
  let T : ℕ := 2^u
  change b*(D+r*D) ≤ _
  have hT : 1 ≤ T := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ T*(T+T*T) := Nat.mul_le_mul hb (Nat.add_le_add hD (Nat.mul_le_mul hr hD))
    _ ≤ T*(T*T+T*T) := Nat.mul_le_mul_left _ (Nat.add_le_add_right
      ((by simpa only [Nat.one_mul] using Nat.mul_le_mul_right T hT) : T ≤ T*T) _)
    _ = _ := by
      rw [show 3*u+1 = u+u+u+1 by omega, pow_add, pow_add, pow_add]
      change T*(T*T+T*T) = T*T*T*2
      ring


end MaxwellCriticalValues

/-! Transfer from a bounded polynomial barrier to integer charges, with
equilibrium numbers and Hessian nondegeneracy preserved by similarity. -/

open Set Filter
open scoped BigOperators Topology InnerProductSpace

namespace MaxwellAlgebraic

private def scaleConfiguration {n : ℕ} (r : ℝ) (p : Configuration n) : Configuration n :=
  (fun j ↦ r * p.1 j, fun j ↦ r • p.2 j)

private theorem kernel_scale {r : ℝ} (hr : 0 < r) (y : Space) :
    kernel (r • y) = (r⁻¹ ^ 2) • kernel y := by
  simp only [kernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le, smul_smul]
  congr 1
  rw [mul_pow, mul_inv, inv_pow]
  calc
    _ = ((r^3)⁻¹*r) * (‖y‖^3)⁻¹ := by ring
    _ = _ := by congr 1; field_simp [hr.ne'] <;> ring

private theorem scale_force {n : ℕ} {r : ℝ} (hr : 0 < r) (p : Configuration n) (x : Space) :
    force (scaleConfiguration r p).1 (scaleConfiguration r p).2 (r • x) =
      r⁻¹ • force p.1 p.2 x := by
  unfold force
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [scaleConfiguration, ← smul_sub, kernel_scale hr, smul_smul]
  congr 1
  field_simp [hr.ne']
  <;> ring

private theorem scale_fiber_iff {n : ℕ} {r : ℝ} (hr : 0 < r) (p : Configuration n) (x : Space) :
    r • x ∈ equilibriumFiber (scaleConfiguration r p) ↔ x ∈ equilibriumFiber p := by
  rw [mem_fiber_iff, mem_fiber_iff]
  change ((∀ i, r • x ≠ r • p.2 i) ∧
    force (scaleConfiguration r p).1 (scaleConfiguration r p).2 (r • x) = 0) ↔
      (∀ i, x ≠ p.2 i) ∧ force p.1 p.2 x = 0
  rw [scale_force hr]
  simp [smul_right_injective Space hr.ne', smul_eq_zero, hr.ne']

private theorem encard_scale_fiber {n : ℕ} {r : ℝ} (hr : 0 < r) (p : Configuration n) :
    (equilibriumFiber (scaleConfiguration r p)).encard = (equilibriumFiber p).encard := by
  have heq : equilibriumFiber (scaleConfiguration r p) =
      (fun x : Space ↦ r • x) '' equilibriumFiber p := by
    ext y
    constructor
    · intro hy
      use r⁻¹ • y
      have hy' : r • (r⁻¹ • y) = y := by simp [smul_smul, hr.ne']
      refine ⟨(scale_fiber_iff hr _ _).1 ?_, hy'⟩
      rwa [hy']
    · rintro ⟨x, hx, rfl⟩
      exact (scale_fiber_iff hr _ _).2 hx
  rw [heq, (smul_right_injective Space hr.ne' : Function.Injective (fun x : Space ↦ r • x)).encard_image]

private theorem hessian_iff_force_injective {n : ℕ} (p : Configuration n) {x : Space}
    (hx : x ∉ range p.2) :
    HasNondegenerateHessianAt (potential p.1 p.2) x ↔
      Function.Injective (fderiv ℝ (force p.1 p.2) x) := by
  constructor
  · intro hn
    exact (injective_iff_map_eq_zero _).2 (fun v hv ↦ by
      by_contra hv'
      obtain ⟨w, hw⟩ := hn v hv'
      rw [hessian_force p.1 p.2 hx, hv, neg_zero, inner_zero_left] at hw
      exact hw rfl)
  · intro hi v hv
    let w := fderiv ℝ (force p.1 p.2) x v
    have hw : w ≠ 0 := fun hzero ↦ hv ((injective_iff_map_eq_zero _).1 hi v hzero)
    refine ⟨w, ?_⟩
    rw [hessian_force p.1 p.2 hx]
    change ⟪-w, w⟫_ℝ ≠ 0
    simpa [inner_neg_left] using hw

private theorem regular_scale {n : ℕ} {r : ℝ} (hr : 0 < r)
    {p : Configuration n} (hp : RegularConfiguration p) :
    RegularConfiguration (scaleConfiguration r p) := by
  have hscale : Function.Injective (fun x : Space ↦ r • x) := smul_right_injective Space hr.ne'
  refine ⟨hscale.comp hp.1, fun j ↦ mul_ne_zero hr.ne' (hp.2.1 j), ?_, ?_⟩
  · change (∑ j, r * p.1 j) ≠ 0
    rw [← Finset.mul_sum]
    exact mul_ne_zero hr.ne' hp.2.2.1
  · intro y hy
    let x := r⁻¹ • y
    have hy' : r • x = y := by simp [x, smul_smul, hr.ne']
    have hx : x ∈ equilibriumFiber p := (scale_fiber_iff hr _ _).1 (hy' ▸ hy)
    apply (hessian_iff_force_injective _ hy.1).2
    have hD := (forceDerivative p.1 p.2 ((mem_fiber_iff.mp hx).1))
    have hjoint := (jointForce_contDiffAt (z := (p,x)) ((mem_fiber_iff.mp hx).1))
    have hdiff : DifferentiableAt ℝ (force p.1 p.2) x :=
      ((hjoint.fun_comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero)
    have hsrc := (hessian_iff_force_injective p hx.1).1 (hp.2.2.2 x hx)
    have hscaleInv (w : Space) : r • (r⁻¹ • w) = w := by simp [smul_smul, hr.ne']
    have heq : force (scaleConfiguration r p).1 (scaleConfiguration r p).2 =
        fun w ↦ r⁻¹ • force p.1 p.2 (r⁻¹ • w) := by
      funext w
      have h := scale_force hr p (r⁻¹ • w)
      rwa [hscaleInv] at h
    have hcomp := hdiff.hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul (r⁻¹))
    have hscaled := (hcomp.const_smul (r⁻¹)).fderiv
    have hscaled' : fderiv ℝ (fun w : Space ↦ r⁻¹ • force p.1 p.2 (r⁻¹ • w)) y =
        r⁻¹ • (fderiv ℝ (force p.1 p.2) x).comp (r⁻¹ • ContinuousLinearMap.id ℝ Space) := hscaled
    rw [heq, hscaled']
    change Function.Injective (fun v : Space ↦ r⁻¹ • (fderiv ℝ (force p.1 p.2) x (r⁻¹ • v)))
    exact (smul_right_injective Space (inv_ne_zero hr.ne')).comp
      (hsrc.comp (smul_right_injective Space (inv_ne_zero hr.ne')))

private theorem fiber_eq_nondegenerate_of_regular {n : ℕ} {p : Configuration n}
    (hp : RegularConfiguration p) : nondegenerateFiber p = equilibriumFiber p := by
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hp.2.2.2 x hx⟩⟩

private theorem real_eval_continuous {ι : Type*} (P : MvPolynomial ι ℝ) :
    Continuous (fun p ↦ MvPolynomial.eval p P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using
      (continuous_const : Continuous (fun _ : ι → ℝ ↦ c))
  | add f g hf hg =>
    simp only [map_add]
    exact continuous_add.comp (hf.prodMk hg)
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact continuous_mul.comp (hf.prodMk (continuous_apply i))

private theorem graph_point_mem_component {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) {x : ι → ℝ} (hx : f x ≠ 0)
    {z : (ι → ℝ) × ℝ} (hz : z.1 ∈ connectedComponentIn {y | f y ≠ 0} x)
    (hzGraph : f z.1 * z.2 = 1) :
    z ∈ connectedComponentIn (MaxwellIntegerTransfer.reciprocalGraph f) (x,(f x)⁻¹) := by
  let C := connectedComponentIn {y | f y ≠ 0} x
  let g (y : ι → ℝ) := (y,(f y)⁻¹)
  have hc : ∀ y ∈ C, f y ≠ 0 := fun _ hy ↦ connectedComponentIn_subset _ _ hy
  have hg : ContinuousOn g C := continuous_id.continuousOn.prodMk
    (continuousOn_inv₀.comp hf.continuousOn fun y hy ↦ hc y hy)
  have hpre : IsPreconnected (g '' C) := isPreconnected_connectedComponentIn.image _ hg
  have hsub : g '' C ⊆ MaxwellIntegerTransfer.reciprocalGraph f := by
    rintro _ ⟨y, hy, rfl⟩
    exact mul_inv_cancel₀ (hc y hy)
  have hxg : g x ∈ g '' C := mem_image_of_mem _ (mem_connectedComponentIn hx)
  have hz' : g z.1 = z := by
    apply Prod.ext
    · rfl
    · exact inv_eq_of_mul_eq_one_right hzGraph
  apply hpre.subset_connectedComponentIn hxg hsub
  exact ⟨z.1, hz, hz'⟩

open MaxwellIntegerTransfer

/-- The arithmetic and geometric data needed from quantitative elimination. -/
def BoundedBarrier (n u : ℕ) : Prop :=
  ∃ P : MvPolynomial (Parameters n) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 2^u ∧
    coefficientMass P ≤ (doubleExp u : ℝ) ∧
    (∀ p, MvPolynomial.eval p P ≠ 0 → RegularConfiguration (configurationFromParameters p)) ∧
    ∀ p, MvPolynomial.eval p P ≠ 0 →
      ∃ z : (Parameters n → ℝ) × ℝ,
        z.1 ∈ connectedComponentIn {y | MvPolynomial.eval y P ≠ 0} p ∧
        MvPolynomial.eval z.1 P * z.2 = 1 ∧ ‖z‖ ≤ (doubleExp u : ℝ)

theorem integer_transfer_from_bounded_barrier {n u : ℕ}
    (hbar : BoundedBarrier n u) (p₀ : Configuration n) (k : ℕ)
    (hk : (k : ℕ∞) ≤ (nondegenerateFiber p₀).encard) :
    ∃ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
      RegularConfiguration ((fun j ↦ (q j : ℝ)),
        (fun j ↦ WithLp.toLp 2 (fun i ↦ (a j i : ℝ)))) ∧
      (∀ j, (q j).natAbs ≤ doubleExp (2*u+4)) ∧
      (∀ j i, (a j i).natAbs ≤ doubleExp (2*u+4)) ∧
      (k : ℕ∞) ≤ (nondegenerateFiber ((fun j ↦ (q j : ℝ)),
        (fun j ↦ WithLp.toLp 2 (fun i ↦ (a j i : ℝ))))).encard := by
  obtain ⟨P, hP, hdegree, hmass, hregular, hradius⟩ := hbar
  let ev (p : Parameters n → ℝ) := MvPolynomial.eval p P
  let U : Set (Parameters n → ℝ) := {p | ev p ≠ 0}
  have hcont : Continuous ev := real_eval_continuous P
  have hsmall := eventually_encard_ge_of_nondegenerate p₀ k hk
  have hstart : configurationFromParameters (parameterValues p₀.1 p₀.2) = p₀ :=
    configurationFromParameters_parameterValues p₀
  have hnear : {p | (k : ℕ∞) ≤ (equilibriumFiber (configurationFromParameters p)).encard}
      ∈ 𝓝 (parameterValues p₀.1 p₀.2) := by
    have hc := (configurationFromParameters_continuous n).continuousAt
      (x := parameterValues p₀.1 p₀.2)
    rw [ContinuousAt, hstart] at hc
    exact hc hsmall
  have hdense : Dense U := dense_nonzero_eval P hP
  obtain ⟨p, hp, hpnear⟩ := hdense.inter_nhds_nonempty hnear
  have hp0 : ev p ≠ 0 := hp
  obtain ⟨w, hw, hwg, hwb⟩ := hradius p hp0
  have hgraph := graph_point_mem_component hcont hp0 hw hwg
  have hR : 1 ≤ (doubleExp u : ℝ) := by
    exact_mod_cast (show 1 ≤ doubleExp u from (by omega : 1 ≤ 2).trans (two_le_doubleExp _))
  obtain ⟨z, hz, hzB⟩ := exists_integer_gridPoint_of_singly_exponential_degree P hp0 u
    hR le_rfl ⟨w, hgraph, hwb⟩ hdegree hmass
  let N := doubleExp (2*u+2) ^ 2
  let pg := gridPoint N z
  let C := connectedComponentIn U p
  have hpC : p ∈ C := mem_connectedComponentIn hp
  have hzC : pg ∈ C := hz
  have hpG : RegularConfiguration (configurationFromParameters pg) :=
    hregular _ (connectedComponentIn_subset _ _ hzC)
  have hcount : (k : ℕ∞) ≤ (equilibriumFiber (configurationFromParameters pg)).encard := by
    let D := configurationFromParameters '' C
    have hD : IsPreconnected D := isPreconnected_connectedComponentIn.image _
      (configurationFromParameters_continuous n).continuousOn
    have hDR : ∀ y ∈ D, RegularConfiguration y := by
      rintro _ ⟨v,hv,rfl⟩
      exact hregular v (connectedComponentIn_subset _ _ hv)
    have heq := equilibria_encard_eq_on_regular_component hD hDR
      (mem_image_of_mem _ hpC) (mem_image_of_mem _ hzC)
    exact hpnear.trans_eq heq.symm
  let q (j : Fin n) : ℤ := z (.inl j)
  let a (j : Fin n) (i : Fin 3) : ℤ := z (.inr (j,i))
  let pI : Configuration n :=
    (fun j ↦ (q j : ℝ), fun j ↦ WithLp.toLp 2 (fun i ↦ (a j i : ℝ)))
  have hN : 0 < N := pow_pos ((by omega : 0 < 2).trans_le (two_le_doubleExp _)) _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hscaled : scaleConfiguration (N : ℝ) (configurationFromParameters pg) = pI := by
    apply Prod.ext
    · funext j
      change (N : ℝ) * ((z (.inl j) : ℤ) / (N : ℝ)) = (z (.inl j) : ℤ)
      field_simp
    · funext j
      ext i
      change (N : ℝ) * ((z (.inr (j,i)) : ℤ) / (N : ℝ)) = (z (.inr (j,i)) : ℤ)
      field_simp
  have hregI := hscaled ▸ regular_scale hNr hpG
  have hcI := (encard_scale_fiber hNr (configurationFromParameters pg))
  rw [hscaled, ← fiber_eq_nondegenerate_of_regular hregI] at hcI
  exact ⟨q, a, hregI, fun j ↦ hzB (.inl j), fun j i ↦ hzB (.inr (j,i)),
    hcount.trans_eq hcI.symm⟩


end MaxwellAlgebraic

/-! Complete the discriminant with the elementary bad-configuration factors. -/

open Set Filter MaxwellCriticalValues MaxwellIntegerTransfer CoefficientWeight
open scoped BigOperators Topology

namespace MaxwellAlgebraic

private def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij ↦ ij.1 < ij.2

private noncomputable def chargePoly {n : ℕ} (j : Fin n) : ParameterRing (Parameters n) :=
  MvPolynomial.X (.inl j)

private noncomputable def coordinateGap {n : ℕ} (ij : Fin n × Fin n) : ParameterRing (Parameters n) :=
  MvPolynomial.X (.inr (ij.1, 0)) - MvPolynomial.X (.inr (ij.2, 0))

noncomputable def barrier {n : ℕ} (c : ParameterRing (Parameters n)) : ParameterRing (Parameters n) :=
  c * (∑ j, chargePoly j) * (∏ j, chargePoly j) * (∏ ij ∈ pairs n, coordinateGap ij)

theorem barrier_nonzero {n : ℕ} (hn : 0 < n) {c : ParameterRing (Parameters n)} (hc : c ≠ 0) :
    barrier c ≠ 0 := by
  have hnet : (∑ j : Fin n, chargePoly j) ≠ 0 := by
    intro h
    have hh := congrArg (parameterEvaluation (fun _ : Parameters n ↦ 1)) h
    simp [chargePoly, parameterEvaluation, (Nat.cast_ne_zero.mpr hn.ne')] at hh
  have hcharge : (∏ j : Fin n, chargePoly j) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.2 (fun j _ ↦ MvPolynomial.X_ne_zero _)
  have hsites : (∏ ij ∈ pairs n, coordinateGap ij) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro ij hij hh
    have he := MvPolynomial.X_injective (sub_eq_zero.mp hh)
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
    have hEq : ij.1 = ij.2 := by injection he with h; exact congrArg Prod.fst h
    exact (ne_of_lt hlt) hEq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hnet) hcharge) hsites

theorem regular_of_barrier {n : ℕ} {c : ParameterRing (Parameters n)}
    (hbad : ∀ p, (∃ z, polynomialWithParameters (maxwellResidual n) p z = 0) →
      parameterEvaluation p c = 0)
    {p : Parameters n → ℝ} (hp : parameterEvaluation p (barrier c) ≠ 0) :
    RegularConfiguration (configurationFromParameters p) := by
  simp only [barrier, map_mul, map_sum, map_prod] at hp
  obtain ⟨hp', ha⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hp'', hq⟩ := mul_ne_zero_iff.mp hp'
  obtain ⟨hc, hn⟩ := mul_ne_zero_iff.mp hp''
  have hq' (j : Fin n) : p (.inl j) ≠ 0 := by
    simpa [chargePoly, parameterEvaluation] using Finset.prod_ne_zero_iff.1 hq j (Finset.mem_univ _)
  have hg (i j : Fin n) (hij : i < j) : p (.inr (i,0)) ≠ p (.inr (j,0)) := by
    have hm : (i,j) ∈ pairs n := Finset.mem_filter.2 ⟨Finset.mem_univ _,hij⟩
    have hh := Finset.prod_ne_zero_iff.1 ha (i,j) hm
    simpa [coordinateGap, parameterEvaluation, sub_ne_zero] using hh
  refine ⟨?_, hq', ?_, ?_⟩
  · intro i j hij
    have he : p (.inr (i,0)) = p (.inr (j,0)) :=
      congrArg (fun x : Space ↦ x 0) hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hg i j hlt he).elim
    · exact heq
    · exact (hg j i hgt he.symm).elim
  · simpa [chargePoly, parameterEvaluation, configurationFromParameters] using hn
  · intro x hx
    by_contra hdeg
    exact hc (hbad p ((exists_maxwellResidual_zero_iff p).2 ⟨x,hx,hdeg⟩))

theorem barrier_degree {n : ℕ} (c : ParameterRing (Parameters n)) :
    (barrier c).totalDegree ≤ c.totalDegree+1+n+n*n := by
  have hcharge (j : Fin n) : (chargePoly j).totalDegree = 1 := MvPolynomial.totalDegree_X _
  have hcoords (ij : Fin n × Fin n) : (coordinateGap ij).totalDegree ≤ 1 := by
    unfold coordinateGap
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have hnet : (∑ j : Fin n, chargePoly j).totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (hcharge j).le
  have hprod : (∏ j : Fin n, chargePoly j).totalDegree ≤ n := by
    calc
      _ ≤ ∑ j : Fin n, (chargePoly j).totalDegree :=
        MvPolynomial.totalDegree_finsetProd Finset.univ chargePoly
      _ = _ := by simp [hcharge]
  have hpairs : (pairs n).card ≤ n*n := by
    simpa [pairs, Fintype.card_prod] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n)))
      (fun ij : Fin n × Fin n ↦ ij.1 < ij.2)
  have hsites : (∏ ij ∈ pairs n, coordinateGap ij).totalDegree ≤ n*n := by
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    exact ((Finset.sum_le_sum fun ij _ ↦ hcoords ij).trans (by simpa using hpairs))
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left hnet _)) hprod)) hsites)

theorem barrier_mass {n : ℕ} (c : ParameterRing (Parameters n)) :
    intPolynomialMass (barrier c) ≤ intPolynomialMass c * n * 2^(n*n) := by
  classical
  let w := intPolynomialWeight (Parameters n)
  have hcharge (j : Fin n) : w.weight (chargePoly j) = 1 := intPolynomialMass_X _
  have hgap (ij : Fin n × Fin n) : w.weight (coordinateGap ij) ≤ 2 := by
    unfold coordinateGap
    refine (w.sub_le _ _).trans ?_
    rw [show w.weight (MvPolynomial.X (.inr (ij.1,0))) = 1 from intPolynomialMass_X _,
      show w.weight (MvPolynomial.X (.inr (ij.2,0))) = 1 from intPolynomialMass_X _]
    norm_num
  have hnet : w.weight (∑ j, chargePoly j) ≤ n := by
    simpa only [hcharge, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      using w.sum_le (Finset.univ : Finset (Fin n)) chargePoly
  have hprod : w.weight (∏ j, chargePoly j) ≤ 1 := by
    simpa [hcharge] using w.prod_le (Finset.univ : Finset (Fin n)) chargePoly
  have hpairs : (pairs n).card ≤ n*n := by
    simpa [pairs, Fintype.card_prod] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n)))
      (fun ij : Fin n × Fin n ↦ ij.1 < ij.2)
  have hsites : w.weight (∏ ij ∈ pairs n, coordinateGap ij) ≤ 2^(n*n) := by
    calc
      _ ≤ ∏ ij ∈ pairs n, w.weight (coordinateGap ij) := w.prod_le _ _
      _ ≤ ∏ _ij ∈ pairs n, (2 : ℝ) :=
        Finset.prod_le_prod (fun _ _ ↦ w.nonnegative _) (fun ij _ ↦ hgap ij)
      _ ≤ _ := by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ (by norm_num) hpairs
  have hbase := (w.mul_le c (∑ j, chargePoly j)).trans
    (mul_le_mul_of_nonneg_left hnet (w.nonnegative _))
  have hnext := (w.mul_le (c*(∑ j, chargePoly j)) (∏ j, chargePoly j)).trans
    (mul_le_mul hbase hprod (w.nonnegative _) (mul_nonneg (w.nonnegative _) (Nat.cast_nonneg _)))
  change w.weight (barrier c) ≤ w.weight c * n * 2^(n*n)
  unfold barrier
  exact (w.mul_le _ _).trans (by
    simpa only [mul_one] using mul_le_mul hnext hsites (w.nonnegative _)
      (mul_nonneg (mul_nonneg (w.nonnegative _) (Nat.cast_nonneg _)) zero_le_one))


end MaxwellAlgebraic

/-! Explicit exponents for the two applications of elimination. -/

open Set Filter MaxwellCriticalValues MaxwellIntegerTransfer CoefficientWeight
open scoped BigOperators Topology

namespace MaxwellAlgebraic

private theorem nat_le_twoPow (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self (n := n)).le

private theorem nat_le_square {n : ℕ} (hn : 0 < n) : n ≤ n^2 := by
  have h := Nat.mul_le_mul_right n (show 1 ≤ n from hn)
  change 1*n ≤ n*n at h
  rw [one_mul] at h
  simpa only [pow_two] using h

private theorem real_cast_barrier_mass {ι : Type*} (P : MvPolynomial ι ℤ) :
    coefficientMass (MvPolynomial.map (Int.castRingHom ℝ) P) = intPolynomialMass P := by
  have hcast : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  change (∑ e ∈ (MvPolynomial.map _ P).support,
    |(MvPolynomial.map (Int.castRingHom ℝ) P).coeff e|) =
      ∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|
  rw [MvPolynomial.support_map_of_injective _ hcast]
  simp only [MvPolynomial.coeff_map, Int.coe_castRingHom]

private theorem real_cast_barrier_degree {ι : Type*} (P : MvPolynomial ι ℤ) :
    (MvPolynomial.map (Int.castRingHom ℝ) P).totalDegree = P.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ Int.cast_injective]

private theorem first_application_parameters {n : ℕ} (hn : 0 < n) :
    let m := 3*n+13
    let u := 128*n
    m ≤ 2^u ∧ 22 ≤ 2^u ∧ 46 ≤ 2^u ∧ 45^m ≤ 2^u ∧ 46+m*45 ≤ 2^u ∧
      intPolynomialMass (maxwellResidual n) ≤ (doubleExp u : ℝ) := by
  dsimp only
  have h128 : 10+n ≤ 128*n := by omega
  have hm : 3*n+13 ≤ 16*n := by omega
  have hr : 46 + (3*n+13)*45 ≤ 766*n := by omega
  have hk : 766*n ≤ 2^(128*n) := calc
    _ ≤ 2^10 * 2^n := Nat.mul_le_mul (by decide) (nat_le_twoPow n)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) h128
  have hb : 45^(3*n+13) ≤ 2^(128*n) := by
    calc
      _ ≤ ((2:ℕ)^6)^(16*n) :=
        (Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) hm)
      _ = 2^(96*n) := by rw [← pow_mul]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨(by omega : 3*n+13 ≤ 766*n).trans hk,
    (by omega : 22 ≤ 766*n).trans hk, (by omega : 46 ≤ 766*n).trans hk,
    hb, hr.trans hk, ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hreal : ((2*n+7 : ℕ) : ℝ) * (38*((n : ℝ)+1))^2 ≤ 51984 * (n : ℝ)^3 := by
    push_cast
    calc
      _ ≤ (9*(n : ℝ)) * (76*(n : ℝ))^2 := by
        apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity : 0 ≤ 38*((n : ℝ)+1))
          (by linarith : 38*((n : ℝ)+1) ≤ 76*n) _)
        · positivity
        · positivity
      _ = _ := by ring
  have hbits : 51984*n^3 ≤ 2^(128*n) := by
    calc
      _ ≤ 2^16*(2^n)^3 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (nat_le_twoPow n) _)
      _ = 2^(16+3*n) := by rw [← pow_mul, ← pow_add, Nat.mul_comm n]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact (mass_maxwellResidual n).trans (hreal.trans (by
    exact_mod_cast hbits.trans (twoPow_le_doubleExp _)))

private theorem bounded_discriminant {n : ℕ} (hn : 0 < n) :
    ∃ c : ParameterRing (Parameters n), c ≠ 0 ∧ c.totalDegree ≤ 2^(384*n+1) ∧
      intPolynomialMass c ≤ (doubleExp (384*n+5) : ℝ) ∧
      ∀ p, (∃ z, polynomialWithParameters (maxwellResidual n) p z = 0) →
        parameterEvaluation p c = 0 := by
  classical
  let f := maxwellResidual n
  let m := Fintype.card (ResidualWitnesses n)
  have he : m = 3*n+13 := maxwellResidual_witness_count n
  obtain ⟨hm,hD,hK,hb,hr,hH⟩ := first_application_parameters hn
  obtain ⟨a, ha, hW, hG, hcrit⟩ := exists_input_critical_value_polynomial_bounded f 22
    (maxwellResidual_degree n) 23 (by decide)
  have hW' : (polynomialWeight (intPolynomialWeight (Parameters n))).weight (a.coeff 0)
      ≤ (doubleExp (384*n+5) : ℝ) := by
    apply hW.trans
    have hh := criticalValueMassBound_le_doubleExp (m := 3*n+13) (D := 22)
      ((intPolynomialWeight _).nonnegative f) hH hm hD hK hb hr
    change criticalValueMassBound (3*n+13) 22 (intPolynomialMass f) ≤ _ at hh
    rw [← he, show 3*(128*n)+5 = 384*n+5 by omega] at hh
    exact hh
  have hG' (j : ℕ) : ((a.coeff 0).coeff j).totalDegree ≤ 2^(384*n+1) := by
    apply (hG j).trans
    have hh := criticalValueDegreeBound_le (m := 3*n+13) (D := 22) hD hb hr
    simpa only [criticalValueDegreeBound, ← he, show 3*(128*n)+1 = 384*n+1 by omega] using hh
  let F (z : (Parameters n → ℝ) × (ResidualWitnesses n → ℝ)) :=
    46 * polynomialWithParameters f z.1 z.2
  let A (y : (Parameters n → ℝ) × ℝ) := valueSpecialization a (parameterEvaluation y.1) y.2
  have hF : Continuous F := continuous_const.mul (continuous_polynomialWithParameters _)
  have hF₀ : ∀ p z, 0 ≤ F (p,z) :=
    fun p z ↦ mul_nonneg (by norm_num) (maxwellResidual_nonnegative p z)
  have hthin : interior {p | ∃ z, F (p,z) = 0} = ∅ := by
    simpa [F, f] using maxwellResidual_projection_has_empty_interior hn
  have hA (B : ℝ) : Continuous (fun y ↦ (A y).eval B) := by
    simp only [A, eval_valueSpecialization]
    apply continuous_eval₂_family _ continuous_snd
    intro q
    exact continuous_eval₂_family (fun c ↦ (continuous_parameterEvaluation c).comp continuous_fst)
      continuous_const q
  have hcrit' (p : Parameters n → ℝ) (ε : ℝ) (hε : 0 < ε) (z : ResidualWitnesses n → ℝ)
      (hz : ∀ w, F (p,z) / ε + powerEnergy 23 z ≤ F (p,w) / ε + powerEnergy 23 w) :
      (A (p,ε)).eval (F (p,z) / ε + powerEnergy 23 z) = 0 := by
    change (valueSpecialization a (parameterEvaluation p) ε).eval _ = 0
    rw [eval_valueSpecialization]
    exact hcrit p ε hε z (Filter.Eventually.of_forall hz)
  let c := (a.coeff 0).leadingCoeff
  refine ⟨c, Polynomial.leadingCoeff_ne_zero.2 ha, hG' _, ?_, ?_⟩
  · exact (polynomialWeight_coefficient_le _ _ _).trans hW'
  · rintro p ⟨z,hz⟩
    have hz' : F (p,z) = 0 := by simp [F, f, hz]
    have hzero := critical_polynomial_eq_zero_of_thin_projection hF hF₀
      (powerEnergy_continuous 23) (powerEnergy_nonnegative 23)
      (isCompact_powerEnergy_sublevel (by decide : 0 < 23)) hA hcrit' hthin hz'
    change parameterEvaluation p ((a.coeff 0).coeff (a.coeff 0).natDegree) = 0
    have he : valueSpecialization a (parameterEvaluation p) 0 = 0 := hzero
    simp only [← valueSpecialization_zero_coeff, he, Polynomial.coeff_zero]

private theorem second_application_parameters {n D : ℕ} (hn : 0 < n) (hD : D ≤ 2^(512*n)) :
    let m := 4*n+1
    let L := 2*(D+1)
    let K := 2*(L+1)
    let u := 3000*n^2
    m ≤ 2^u ∧ L ≤ 2^u ∧ K ≤ 2^u ∧ (K-1)^m ≤ 2^u ∧ K+m*(K-1) ≤ 2^u := by
  dsimp only
  let m := 4*n+1
  let L := 2*(D+1)
  let K := 2*(L+1)
  let u := 3000*n^2
  have hm : m ≤ 5*n := by dsimp [m]; omega
  have hK : K ≤ 2^(512*n+4) := by
    have ht : 1 ≤ 2^(512*n) := Nat.one_le_pow _ _ (by decide)
    rw [pow_add]
    change 2*(2*(D+1)+1) ≤ 2^(512*n)*16
    omega
  have hj : 512*n+4+4*n ≤ u := by
    have hh := nat_le_square hn
    dsimp [u]
    omega
  have hm1 : m+1 ≤ 2^(4*n) := by
    calc
      _ ≤ 8*n := by dsimp [m]; omega
      _ ≤ 2^3 * 2^n := Nat.mul_le_mul (by decide) (nat_le_twoPow n)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hR : K+m*(K-1) ≤ 2^u := by
    calc
      _ ≤ K+m*K := Nat.add_le_add le_rfl (Nat.mul_le_mul_left m (Nat.sub_le _ _))
      _ = (m+1)*K := by ring
      _ ≤ 2^(4*n)*2^(512*n+4) := Nat.mul_le_mul hm1 hK
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hK' : K ≤ 2^u := hK.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hL : L ≤ 2^u := (by dsimp [K]; omega : L ≤ K).trans hK'
  have hb : (K-1)^m ≤ 2^u := by
    calc
      _ ≤ (2^(512*n+4))^(5*n) :=
        (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans hK) _).trans
          (Nat.pow_le_pow_right (by positivity) hm)
      _ = 2^((512*n+4)*(5*n)) := (pow_mul (2 : ℕ) (512*n+4) (5*n)).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp [u]
        have hh := nat_le_square hn
        nlinarith
  exact ⟨(Nat.le_succ m).trans (hm1.trans (Nat.pow_le_pow_right (by decide) (by omega))),
    hL, hK', hb, hR⟩

theorem maxwell_bounded_barrier {n : ℕ} (hn : 0 < n) :
    BoundedBarrier n (10000*n^2) := by
  classical
  obtain ⟨c, hc, hcd, hcw, hcBad⟩ := bounded_discriminant hn
  let Q := barrier c
  let P := MvPolynomial.map (Int.castRingHom ℝ) Q
  have hQ : Q ≠ 0 := barrier_nonzero hn hc
  have hQdegree : Q.totalDegree ≤ 2^(512*n) := by
    have hextra : 1+n+n*n ≤ 2^(384*n+1) := by
      calc
        _ ≤ 4*(n*n) := by nlinarith
        _ ≤ 2^2*2^(2*n) := by
          refine Nat.mul_le_mul (by decide) ?_
          rw [two_mul, pow_add]
          exact Nat.mul_le_mul (nat_le_twoPow n) (nat_le_twoPow n)
        _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (barrier_degree c).trans
    calc
      _ = c.totalDegree+(1+n+n*n) := by omega
      _ ≤ 2^(384*n+1)+2^(384*n+1) := Nat.add_le_add hcd hextra
      _ ≤ _ := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hnB : (n : ℝ) ≤ (doubleExp (384*n+5) : ℝ) := by
    exact_mod_cast (nat_le_twoPow n).trans ((Nat.pow_le_pow_right (by decide)
      (by omega : n ≤ 384*n+5)).trans (twoPow_le_doubleExp _))
  have hpowB : (2 : ℝ)^(n*n) ≤ (doubleExp (384*n+6) : ℝ) := by
    have hh : n*n ≤ 2^(2*n) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul (nat_le_twoPow n) (nat_le_twoPow n)
    have hhp : (2 : ℕ)^(n*n) ≤ doubleExp (384*n+6) :=
      (Nat.pow_le_pow_right (by decide) hh).trans (doubleExp_mono (by omega))
    exact_mod_cast hhp
  have hQmass : intPolynomialMass Q ≤ (doubleExp (512*n) : ℝ) := by
    refine (barrier_mass c).trans ?_
    have hpair : intPolynomialMass c * n ≤ (doubleExp (384*n+6) : ℝ) :=
      (mul_le_mul hcw hnB (Nat.cast_nonneg _) (by positivity)).trans
        (by simpa using doubleExp_real_mul_le (384*n+5) (384*n+5))
    exact ((mul_le_mul hpair hpowB (by positivity) (by positivity)).trans
      (by simpa using doubleExp_real_mul_le (384*n+6) (384*n+6))).trans
      (by exact_mod_cast doubleExp_mono (show 384*n+7 ≤ 512*n by omega))
  have hnQ : Q.totalDegree ≤ 2^(10000*n^2) := by
    apply hQdegree.trans
    have hh := nat_le_square hn
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmQ : intPolynomialMass Q ≤ (doubleExp (10000*n^2) : ℝ) := by
    apply hQmass.trans
    have hh := nat_le_square hn
    exact_mod_cast doubleExp_mono (show 512*n ≤ 10000*n^2 by omega)
  have hP : P ≠ 0 := by
    intro h
    apply hQ
    apply MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    simpa [P] using h
  have hEval (p : Parameters n → ℝ) :
      MvPolynomial.eval p P = parameterEvaluation p Q := by
    exact (MvPolynomial.eval₂_eq_eval_map (Int.castRingHom ℝ) p Q).symm
  refine ⟨P, hP,
    (real_cast_barrier_degree Q).trans_le hnQ, (real_cast_barrier_mass Q).trans_le hmQ, ?_, ?_⟩
  · intro p hp
    exact regular_of_barrier hcBad (by rwa [← hEval])
  · intro p hp
    obtain ⟨z,hz,hzP,hzB⟩ := radius_of_integer_polynomial Q
      (p := p) (by change parameterEvaluation p Q ≠ 0; rwa [← hEval])
    rw [(parameter_witness_count n).1] at hzB
    obtain ⟨hm,hD,hK,hb,hr⟩ := second_application_parameters hn hQdegree
    have hH₀ : 0 ≤ (intPolynomialMass Q+1)^2 := sq_nonneg _
    have hH : (intPolynomialMass Q+1)^2 ≤ (doubleExp (3000*n^2) : ℝ) := by
      have hh := one_add_le_doubleExp_succ hQmass
      have hconv : (doubleExp (512*n+1) : ℝ)^2 = (doubleExp (512*n+2) : ℝ) := by
        exact_mod_cast doubleExp_pow_twoPow (512*n+1) 1
      calc
        _ ≤ (doubleExp (512*n+1) : ℝ)^2 := pow_le_pow_left₀
          (add_nonneg (show 0 ≤ intPolynomialMass Q from (intPolynomialWeight _).nonnegative Q) zero_le_one)
          (by simpa [add_comm] using hh) _
        _ = _ := hconv
        _ ≤ _ := by
          have hh := nat_le_square hn
          exact_mod_cast doubleExp_mono (show 512*n+2 ≤ 3000*n^2 by omega)
    have hrad := criticalValueMassBound_le_doubleExp hH₀ hH hm hD hK hb hr
    have hfinal : ‖z‖ ≤ (doubleExp (10000*n^2) : ℝ) := by
      apply hzB.trans ((one_add_le_doubleExp_succ hrad).trans ?_)
      have hh : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
      exact_mod_cast doubleExp_mono (show 3*(3000*n^2)+5+1 ≤ 10000*n^2 by omega)
    refine ⟨z, ?_, ?_, hfinal⟩
    · simpa only [hEval, parameterEvaluation] using hz
    · simpa only [hEval, parameterEvaluation] using hzP

/-- Bounded integer representatives in exactly the form required by H1. -/
theorem integer_height_for_maxwell :
    ∃ B e : ℕ, ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      Function.Injective b → (∀ j, p j ≠ 0) →
      ∀ k : ℕ, (k : ℕ∞) ≤ (nondegenerateFiber ((fun j ↦ (p j : ℝ)),
        (fun j ↦ WithLp.toLp 2 (fun i ↦ (b j i : ℝ))))).encard →
      ∃ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
        Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
        (∀ x ∈ equilibria (fun j ↦ (q j : ℝ)) (fun j ↦ WithLp.toLp 2 (fun i ↦ (a j i : ℝ))),
          HasNondegenerateHessianAt
            (potential (fun j ↦ (q j : ℝ)) (fun j ↦ WithLp.toLp 2 (fun i ↦ (a j i : ℝ)))) x) ∧
        (∀ j, (q j).natAbs ≤ 2 ^ (2 ^ (B*n^e))) ∧
        (∀ j i, (a j i).natAbs ≤ 2 ^ (2 ^ (B*n^e))) ∧
        (k : ℕ∞) ≤ (nondegenerateFiber ((fun j ↦ (q j : ℝ)),
          (fun j ↦ WithLp.toLp 2 (fun i ↦ (a j i : ℝ))))).encard := by
  refine ⟨20004, 2, fun n hn p b _ _ k hk ↦ ?_⟩
  obtain ⟨q,a,hR,hq,ha,hk'⟩ := integer_transfer_from_bounded_barrier
    (maxwell_bounded_barrier hn) _ k hk
  have hI : Function.Injective a := by
    intro i j hij
    exact hR.1 (by simp [hij])
  have hq' (j : Fin n) : q j ≠ 0 := by
    have h : (q j : ℝ) ≠ 0 := hR.2.1 j
    exact_mod_cast h
  have hnet : (∑ j, q j) ≠ 0 := by
    have h : (∑ j, (q j : ℝ)) ≠ 0 := hR.2.2.1
    exact_mod_cast h
  have hsize := doubleExp_mono (show 2*(10000*n^2)+4 ≤ 20004*n^2 by
    have h : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
    omega)
  exact ⟨q,a,hI,hq',hnet,hR.2.2.2,fun j ↦ (hq j).trans hsize,
    fun j i ↦ (ha j i).trans hsize,hk'⟩



end MaxwellAlgebraic
theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2.H1 :=
  MaxwellAlgebraic.integer_height_for_maxwell

