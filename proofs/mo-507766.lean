import OMAStatements.S_mo_507766

-- Problem: Is there a quantitative Mautner phenomenon?
-- Upstream: formal-conjectures statements/mo-507766.lean:0 (declaration OMA.S_mo_507766.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace OMA.Mautner

open OMA.S_mo_507766

/-! ### Reduction of the weak-* pseudodistance to finitely many test functions -/

section Weak

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

lemma continuous_integral (f : X →ᵇ ℝ) :
    Continuous (fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) := by
  rw [continuous_iff_continuousAt]
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) f

lemma inseparable_of_integral {μ ν : ProbabilityMeasure X}
    (h : ∀ f : X →ᵇ ℝ, ∫ x, f x ∂(μ : Measure X) = ∫ x, f x ∂(ν : Measure X)) :
    Inseparable μ ν := by
  have key : ∀ {a b : ProbabilityMeasure X},
      (∀ f : X →ᵇ ℝ, ∫ x, f x ∂(a : Measure X) = ∫ x, f x ∂(b : Measure X)) → a ⤳ b := by
    intro a b hab
    have : Tendsto (fun _ : Unit => a) (pure ()) (𝓝 b) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
      intro f
      rw [hab f]
      exact tendsto_const_nhds
    rw [specializes_iff_pure]
    simpa [Tendsto] using this
  exact (key h).antisymm (key fun f => (h f).symm)

lemma dist_control [CompactSpace X] [T2Space X] (d : WeakDistance X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (φ : X → EuclideanSpace ℝ (Fin n)) (η : ℝ), Continuous φ ∧ 0 < η ∧
      ∀ μ ν : ProbabilityMeasure X,
        ‖∫ x, φ x ∂(μ : Measure X) - ∫ x, φ x ∂(ν : Measure X)‖ < η → d.dist μ ν < δ := by
  classical
  let K : Set (ProbabilityMeasure X × ProbabilityMeasure X) := {p | δ ≤ d.dist p.1 p.2}
  have hK : IsCompact K := (isClosed_le continuous_const d.continuous_dist).isCompact
  let I : (X →ᵇ ℝ) → ProbabilityMeasure X × ProbabilityMeasure X → ℝ := fun f p =>
    ∫ x, f x ∂(p.1 : Measure X) - ∫ x, f x ∂(p.2 : Measure X)
  have hI : ∀ f, Continuous (I f) := fun f =>
    ((continuous_integral f).comp continuous_fst).sub ((continuous_integral f).comp continuous_snd)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun f => {p | I f p ≠ 0})
    (fun f => isOpen_ne_fun (hI f) continuous_const) (by
      intro p hp
      by_contra hcon
      simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_not] at hcon
      have h1 : Inseparable p.1 p.2 := inseparable_of_integral fun f => sub_eq_zero.1 (hcon f)
      have h2 : Inseparable (p.1, p.1) (p.1, p.2) := (Inseparable.refl p.1).prod h1
      have h3 := (h2.map d.continuous_dist).eq
      simp only [d.self] at h3
      have : δ ≤ d.dist p.1 p.2 := hp
      linarith)
  let e := t.equivFin
  let n := t.card
  let g : Fin n → (X →ᵇ ℝ) := fun i => (e.symm i : X →ᵇ ℝ)
  let S : ProbabilityMeasure X × ProbabilityMeasure X → ℝ := fun p => ∑ i, |I (g i) p|
  have hS : Continuous S := by
    refine continuous_finsetSum _ fun i _ => (hI _).abs
  have hSpos : ∀ p ∈ K, 0 < S p := by
    intro p hp
    obtain ⟨f, hf⟩ := mem_iUnion.1 (ht hp)
    obtain ⟨hft, hf0⟩ := mem_iUnion.1 hf
    have h1 : g (e ⟨f, hft⟩) = f := by simp [g]
    have h2 : |I (g (e ⟨f, hft⟩)) p| ≤ S p :=
      Finset.single_le_sum (f := fun i => |I (g i) p|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
    rw [h1] at h2
    exact lt_of_lt_of_le (abs_pos.2 hf0) h2
  obtain ⟨m, hm, hmS⟩ : ∃ m > 0, ∀ p ∈ K, m ≤ S p := by
    rcases K.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, by simp [hE]⟩
    · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hS.continuousOn
      exact ⟨S p, hSpos p hp, fun q hq => hmin hq⟩
  let φ : X → EuclideanSpace ℝ (Fin n) := fun x => WithLp.toLp 2 (fun i => g i x)
  have hφ : Continuous φ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (g i).continuous)
  have hint : ∀ μ : ProbabilityMeasure X, Integrable φ (μ : Measure X) := by
    intro μ
    rw [← integrableOn_univ]
    exact hφ.continuousOn.integrableOn_compact isCompact_univ
  have hcoord : ∀ (μ : ProbabilityMeasure X) (i : Fin n),
      (∫ x, φ x ∂(μ : Measure X)) i = ∫ x, g i x ∂(μ : Measure X) := by
    intro μ i
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hint μ)
    simpa [φ] using this.symm
  refine ⟨n, φ, m / (n + 1), hφ, by positivity, ?_⟩
  intro μ ν h
  by_contra hcon
  have hK' : (μ, ν) ∈ K := not_lt.1 hcon
  have h1 := hmS _ hK'
  have h2 : ∀ i, |I (g i) (μ, ν)| ≤ m / (n + 1) := by
    intro i
    have h3 := PiLp.norm_apply_le (∫ x, φ x ∂(μ : Measure X) - ∫ x, φ x ∂(ν : Measure X)) i
    rw [PiLp.sub_apply, hcoord, hcoord, Real.norm_eq_abs] at h3
    exact h3.trans h.le
  have h4 : S (μ, ν) ≤ n * (m / (n + 1)) := by
    calc S (μ, ν) ≤ ∑ _i : Fin n, m / (n + 1) := Finset.sum_le_sum fun i _ => h2 i
      _ = n * (m / (n + 1)) := by simp
  have h5 : n * (m / (n + 1)) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

lemma dist_bounded [CompactSpace X] [T2Space X] (d : WeakDistance X) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : ProbabilityMeasure X, d.dist μ ν ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image d.continuous_dist).bddAbove
  refine ⟨max C 1, by positivity, fun μ ν => ?_⟩
  exact (hC ⟨(μ, ν), mem_univ _, rfl⟩).trans (le_max_left _ _)

end Weak

/-! ### The flow, the unipotent group and time averages -/

section Flow

lemma continuous_flow (c : ℝ) : Continuous (flow c) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [flow] <;> fun_prop

lemma continuous_unipotent : Continuous unipotent := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unipotent] <;> fun_prop

lemma flow_zero (c : ℝ) : flow c 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flow]

lemma unipotent_zero : unipotent 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent]

lemma flow_add (c s t : ℝ) : flow c (s + t) = flow c s * flow c t := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [flow, Matrix.mul_apply, Fin.sum_univ_two, mul_add, ← Real.exp_add, add_comm]

lemma flow_nsmul (c t : ℝ) (n : ℕ) : flow c (n * t) = flow c t ^ n := by
  induction n with
  | zero => simp [flow_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, ← flow_add]
    congr 1
    push_cast
    ring

lemma flow_unipotent (c t v : ℝ) :
    flow c t * unipotent v = unipotent (Real.exp (2 * (c * t)) * v) * flow c t := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [flow, unipotent, Matrix.mul_apply, Fin.sum_univ_two]
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

end Flow

section Average

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

noncomputable def avg (c T : ℝ) (φ : X → E) (x : X) : E :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, φ (flow c t • x)

lemma continuous_orbit (c : ℝ) {φ : X → E} (hφ : Continuous φ) (x : X) :
    Continuous (fun t : ℝ => φ (flow c t • x)) :=
  hφ.comp ((continuous_flow c).smul continuous_const)

lemma integral_orbitAverage (c T : ℝ) (hT : 0 < T) {φ : X → E} (hφ : Continuous φ) (x : X) :
    ∫ y, φ y ∂(orbitAverage c T hT x : Measure X) = avg c T φ x := by
  have hm : Measurable (fun t : ℝ => flow c t • x) :=
    ((continuous_flow c).smul continuous_const).measurable
  have h1 : (orbitAverage c T hT x : Measure X) =
      (cond volume (Ioc 0 T)).map (fun t : ℝ => flow c t • x) := rfl
  rw [h1, integral_map hm.aemeasurable
    (hφ.stronglyMeasurable.aestronglyMeasurable), ProbabilityTheory.cond,
    integral_smul_measure, avg, intervalIntegral.integral_of_le hT.le]
  congr 1
  simp [ENNReal.toReal_ofReal hT.le]

lemma measurable_avg (c T : ℝ) {φ : X → E} (hφ : Continuous φ) :
    Measurable (avg c T φ) := by
  have h1 : Continuous (fun p : X × ℝ => φ (flow c p.2 • p.1)) :=
    hφ.comp (((continuous_flow c).comp continuous_snd).smul continuous_fst)
  have h2 : StronglyMeasurable (fun p : X × ℝ => φ (flow c p.2 • p.1)) :=
    h1.measurable.stronglyMeasurable
  have h3 : ∀ a b : ℝ, StronglyMeasurable (fun x : X =>
      ∫ t in Ioc a b, φ (flow c t • x)) := fun a b => h2.integral_prod_right'
  unfold avg intervalIntegral
  exact (((h3 0 T).sub (h3 T 0)).const_smul _).measurable

lemma norm_avg_le (c : ℝ) {T M : ℝ} (hT : 0 < T) {φ : X → E} (hM : ∀ x, ‖φ x‖ ≤ M) (x : X) :
    ‖avg c T φ x‖ ≤ M := by
  have h1 : ‖∫ t in (0 : ℝ)..T, φ (flow c t • x)‖ ≤ M * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hM _
  rw [sub_zero, abs_of_pos hT] at h1
  rw [avg, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT, inv_mul_le_iff₀ hT]
  linarith

lemma avg_flow (c T s : ℝ) (φ : X → E) (x : X) :
    avg c T φ (flow c s • x) = T⁻¹ • ∫ t in s..(s + T), φ (flow c t • x) := by
  unfold avg
  congr 1
  have : ∀ t : ℝ, φ (flow c t • flow c s • x) = φ (flow c (t + s) • x) := by
    intro t
    rw [smul_smul, flow_add]
  simp only [this]
  rw [intervalIntegral.integral_comp_add_right (fun t => φ (flow c t • x)) s]
  simp [add_comm]

lemma avg_double (c : ℝ) {T : ℝ} (hT : 0 < T) {φ : X → E} (hφ : Continuous φ) (x : X) :
    avg c (2 * T) φ (flow c (-T) • x) =
      (1 / 2 : ℝ) • (avg c T φ x + avg c T φ (flow c (-T) • x)) := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun t => φ (flow c t • x)) volume a b :=
    fun a b => (continuous_orbit c hφ x).intervalIntegrable a b
  rw [avg_flow, avg_flow]
  have h1 : -T + 2 * T = T := by ring
  have h2 : -T + T = 0 := by ring
  rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals (hI (-T) 0) (hI 0 T)]
  unfold avg
  rw [mul_inv, add_comm (∫ t in (-T)..0, φ (flow c t • x)), ← smul_add, smul_smul]
  norm_num

/-- Uniform continuity in the unipotent direction, with a linear modulus. -/
lemma unipotent_modulus [CompactSpace X] {φ : X → E} (hφ : Continuous φ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w : ℝ) (y : X), ‖φ (unipotent w • y) - φ y‖ ≤ τ + K * |w| := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖φ y‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_univ.image hφ.norm).bddAbove
    exact ⟨M, fun y => hM ⟨y, mem_univ _, rfl⟩⟩
  let F : ℝ × X → ℝ := fun p => ‖φ (unipotent p.1 • p.2) - φ p.2‖
  have hF : Continuous F :=
    ((hφ.comp ((continuous_unipotent.comp continuous_fst).smul continuous_snd)).sub
      (hφ.comp continuous_snd)).norm
  have hU : IsOpen {p | F p < τ} := isOpen_lt hF continuous_const
  obtain ⟨u, v, hu, hv, h0, h1, huv⟩ := generalized_tube_lemma (s := {(0 : ℝ)}) isCompact_singleton
    (t := (univ : Set X)) isCompact_univ hU (by
      rintro ⟨w, y⟩ ⟨hw, -⟩
      have hw : w = 0 := hw
      subst hw
      simpa [F, unipotent_zero] using hτ)
  obtain ⟨θ, hθ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0 rfl)
  have hM0 : ∀ y : X, 0 ≤ M := fun y => (norm_nonneg _).trans (hM y)
  refine ⟨2 * |M| / θ + 1, by positivity, fun w y => ?_⟩
  by_cases hw : |w| < θ
  · have h2 : (w, y) ∈ {p | F p < τ} :=
      huv ⟨hball (by simpa [Real.dist_eq] using hw), h1 (mem_univ _)⟩
    have h3 : F (w, y) < τ := h2
    have h4 : 0 ≤ (2 * |M| / θ + 1) * |w| := by positivity
    simp only [F] at h3
    linarith
  · have h2 : ‖φ (unipotent w • y) - φ y‖ ≤ 2 * |M| := by
      have := norm_sub_le (φ (unipotent w • y)) (φ y)
      have h5 := hM (unipotent w • y)
      have h6 := hM y
      have h7 := le_abs_self M
      linarith
    have h3 : 2 * |M| ≤ 2 * |M| / θ * |w| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
      exact mul_le_mul_of_nonneg_left (not_lt.1 hw) (by positivity)
    have h4 : 0 ≤ |w| := abs_nonneg _
    nlinarith

lemma avg_shear [CompactSpace X] {c : ℝ} (hc : 0 < c) {φ : X → E} (hφ : Continuous φ)
    {τ : ℝ} (hτ : 0 < τ) (R : ℝ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ ≤ T → ∀ v : ℝ, |v| ≤ R → ∀ x : X,
      ‖avg c T φ (flow c (-T) • unipotent v • x) - avg c T φ (flow c (-T) • x)‖ ≤ τ := by
  obtain ⟨K, hK, hKb⟩ := unipotent_modulus hφ (half_pos hτ)
  refine ⟨K * |R| / (c * τ) + 1, by positivity, ?_⟩
  intro T hT v hv x
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hR : 0 ≤ R := (abs_nonneg v).trans hv
  rw [avg_flow, avg_flow, ← smul_sub]
  have h2 : -T + T = 0 := by ring
  rw [h2, ← intervalIntegral.integral_sub ((continuous_orbit c hφ _).intervalIntegrable _ _)
    ((continuous_orbit c hφ _).intervalIntegrable _ _)]
  have hpt : ∀ t : ℝ, ‖φ (flow c t • unipotent v • x) - φ (flow c t • x)‖ ≤
      τ / 2 + K * R * Real.exp (2 * c * t) := by
    intro t
    rw [smul_smul, flow_unipotent, ← smul_smul]
    refine (hKb _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h3 : Real.exp (2 * (c * t)) = Real.exp (2 * c * t) := by ring_nf
    rw [h3]
    have h4 : Real.exp (2 * c * t) * |v| ≤ Real.exp (2 * c * t) * R :=
      mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left h4 hK.le]
  have hexp : ∫ t in (-T)..0, Real.exp (2 * c * t) ≤ 1 / (2 * c) := by
    have h5 : ∀ t ∈ uIcc (-T) 0, HasDerivAt (fun t => Real.exp (2 * c * t) / (2 * c))
        (Real.exp (2 * c * t)) t := by
      intro t _
      have h6 : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * c)
      have h7 := (h6.exp).div_const (2 * c)
      exact h7.congr_deriv (mul_div_cancel_right₀ _ (by positivity))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h5
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (2 * c * t)).intervalIntegrable _ _)]
    have h8 : 0 < Real.exp (2 * c * -T) / (2 * c) := by positivity
    simp only [mul_zero, Real.exp_zero]
    linarith
  have hint : ‖∫ t in (-T)..0, (φ (flow c t • unipotent v • x) - φ (flow c t • x))‖ ≤
      ∫ t in (-T)..0, (τ / 2 + K * R * Real.exp (2 * c * t)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t _ => hpt t) ?_
    exact (by fun_prop : Continuous fun t : ℝ =>
      τ / 2 + K * R * Real.exp (2 * c * t)).intervalIntegrable _ _
  have hval : ∫ t in (-T)..0, (τ / 2 + K * R * Real.exp (2 * c * t)) ≤
      T * (τ / 2) + K * R * (1 / (2 * c)) := by
    rw [intervalIntegral.integral_add (by simp)
      ((by fun_prop : Continuous fun t : ℝ => K * R * Real.exp (2 * c * t)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    have h9 : 0 ≤ K * R := by positivity
    have h10 := mul_le_mul_of_nonneg_left hexp h9
    simp only [smul_eq_mul, sub_neg_eq_add, zero_add]
    linarith
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT0, inv_mul_le_iff₀ hT0]
  refine (hint.trans hval).trans ?_
  have h11 : K * R / (c * τ) ≤ T := by
    rw [abs_of_nonneg hR] at hT
    linarith
  rw [div_le_iff₀ (by positivity)] at h11
  have h12 : K * R * (1 / (2 * c)) ≤ T * (τ / 2) := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

end Average

/-! ### Almost invariance under long products and the energy estimate -/

section Invariance

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

lemma measurable_smul_elt (g : G) : Measurable (fun x : X => g • x) :=
  (continuous_const_smul g).measurable

lemma almostInvariant_pow {ell : G → ℝ} {μ : ProbabilityMeasure X} {ε : ℝ}
    (h : AlmostInvariant ell μ ε) {g : G} (hg : g ∈ PBall ell) {f : X → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) (n : ℕ) :
    |(∫ x, f (g ^ n • x) ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤ n * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h g hg (fun x => f (g ^ n • x)) (hf.comp (measurable_smul_elt _)) (fun x => hf1 _)
    have h2 : ∀ x : X, g ^ n • g • x = g ^ (n + 1) • x := by
      intro x
      rw [smul_smul, pow_succ]
    simp only [h2] at h1
    have h3 := abs_sub_le (∫ x, f (g ^ (n + 1) • x) ∂(μ : Measure X))
      (∫ x, f (g ^ n • x) ∂(μ : Measure X)) (∫ x, f x ∂(μ : Measure X))
    push_cast
    linarith

lemma flow_small {ell : G → ℝ} (hell : Continuous ell) (hell₁ : ell 1 = 0) (c : ℝ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| ≤ t₀ → flow c t ∈ PBall ell := by
  have h1 : Continuous (fun t => ell (flow c t)) := hell.comp (continuous_flow c)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ell (flow c t) < 1 := by
    apply h1.continuousAt.eventually_lt continuousAt_const
    simp [flow_zero, hell₁]
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨r / 2, by positivity, fun t ht => ⟨by simp [flow], (hr' ?_).le⟩⟩
  rw [Real.dist_eq, sub_zero]
  linarith

lemma almostInvariant_flow {ell : G → ℝ} {μ : ProbabilityMeasure X} {ε : ℝ}
    (h : AlmostInvariant ell μ ε) {c t₀ : ℝ} (ht₀ : 0 < t₀)
    (hsmall : ∀ t : ℝ, |t| ≤ t₀ → flow c t ∈ PBall ell) {n : ℕ} {T : ℝ} (hT : |T| ≤ n * t₀)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 < B) (hfB : ∀ x, |f x| ≤ B) :
    |(∫ x, f (flow c T • x) ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤ B * (n * ε) := by
  have h1 : ∃ g ∈ PBall ell, flow c T = g ^ n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : T = 0 := by simpa using hT
      exact ⟨flow c 0, hsmall 0 (by simpa using ht₀.le), by simp [this, flow_zero]⟩
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨flow c (T / n), hsmall _ ?_, ?_⟩
      · rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
        linarith
      · rw [← flow_nsmul]
        congr 1
        field_simp
  obtain ⟨g, hg, hgT⟩ := h1
  have h2 := almostInvariant_pow h hg (f := fun x => f x / B) (hf.div_const B)
    (fun x => by rw [abs_div, abs_of_pos hB, div_le_one hB]; exact hfB x) n
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hB, div_le_iff₀ hB] at h2
  rw [hgT]
  linarith

lemma almostInvariant_scaled {ell : G → ℝ} {μ : ProbabilityMeasure X} {ε : ℝ}
    (h : AlmostInvariant ell μ ε) {g : G} (hg : g ∈ PBall ell)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 < B) (hfB : ∀ x, |f x| ≤ B) :
    |(∫ x, f (g • x) ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤ B * ε := by
  have h2 := h g hg (fun x => f x / B) (hf.div_const B)
    (fun x => by rw [abs_div, abs_of_pos hB, div_le_one hB]; exact hfB x)
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hB, div_le_iff₀ hB] at h2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

noncomputable def energy (μ : ProbabilityMeasure X) (c : ℝ) (φ : X → E) (T : ℝ) : ℝ :=
  ∫ x, ‖avg c T φ x‖ ^ 2 ∂(μ : Measure X)

lemma integrable_of_bdd (μ : ProbabilityMeasure X) {f : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ x, |f x| ≤ B) : Integrable f (μ : Measure X) :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hfB x)

lemma sq_norm_bound {E : Type*} [NormedAddCommGroup E] {a : E} {M : ℝ} (h : ‖a‖ ≤ M) :
    |‖a‖ ^ 2| ≤ M ^ 2 := by
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma defect_le {ell : G → ℝ} {μ : ProbabilityMeasure X} {ε : ℝ}
    (h : AlmostInvariant ell μ ε) {c t₀ : ℝ} (ht₀ : 0 < t₀)
    (hsmall : ∀ t : ℝ, |t| ≤ t₀ → flow c t ∈ PBall ell) {n : ℕ} {T : ℝ} (hT0 : 0 < T)
    (hT : T ≤ n * t₀) {φ : X → E} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ x, ‖φ x‖ ≤ M) :
    ∫ x, ‖avg c T φ x - avg c T φ (flow c (-T) • x)‖ ^ 2 ∂(μ : Measure X) ≤
      4 * (energy μ c φ T - energy μ c φ (2 * T)) + 6 * (M ^ 2 * (n * ε)) := by
  have hT' : |(-T)| ≤ n * t₀ := by rwa [abs_neg, abs_of_pos hT0]
  have hm : ∀ S : ℝ, Measurable (fun x => ‖avg c S φ x‖ ^ 2) := fun S =>
    (measurable_avg c S hφ).norm.pow_const 2
  have hb : ∀ S : ℝ, 0 < S → ∀ x, |‖avg c S φ x‖ ^ 2| ≤ M ^ 2 := fun S hS x =>
    sq_norm_bound (norm_avg_le c hS hM x)
  have h2T : 0 < 2 * T := by positivity
  have hs := measurable_smul_elt (X := X) (flow c (-T))
  have i1 : Integrable (fun x => ‖avg c T φ x‖ ^ 2) (μ : Measure X) :=
    integrable_of_bdd μ (hm T) (hb T hT0)
  have i2 : Integrable (fun x => ‖avg c T φ (flow c (-T) • x)‖ ^ 2) (μ : Measure X) :=
    integrable_of_bdd μ ((hm T).comp hs) (fun x => hb T hT0 _)
  have i3 : Integrable (fun x => ‖avg c (2 * T) φ (flow c (-T) • x)‖ ^ 2) (μ : Measure X) :=
    integrable_of_bdd μ ((hm (2 * T)).comp hs) (fun x => hb (2 * T) h2T _)
  have hpt : ∀ x : X, ‖avg c T φ x - avg c T φ (flow c (-T) • x)‖ ^ 2 =
      2 * ‖avg c T φ x‖ ^ 2 + 2 * ‖avg c T φ (flow c (-T) • x)‖ ^ 2 -
        4 * ‖avg c (2 * T) φ (flow c (-T) • x)‖ ^ 2 := by
    intro x
    rw [avg_double c hT0 hφ, norm_smul]
    have := parallelogram_law_with_norm ℝ (avg c T φ x) (avg c T φ (flow c (-T) • x))
    rw [mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  simp only [hpt]
  have i12 : Integrable (fun x => 2 * ‖avg c T φ x‖ ^ 2 +
      2 * ‖avg c T φ (flow c (-T) • x)‖ ^ 2) (μ : Measure X) :=
    (i1.const_mul 2).add (i2.const_mul 2)
  rw [integral_sub i12 (i3.const_mul 4),
    integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul]
  have e1 := abs_le.1 (almostInvariant_flow h ht₀ hsmall hT' (hm T)
    (by positivity : 0 < M ^ 2) (hb T hT0))
  have e2 := abs_le.1 (almostInvariant_flow h ht₀ hsmall hT' (hm (2 * T))
    (by positivity : 0 < M ^ 2) (hb (2 * T) h2T))
  unfold energy
  linarith [e1.2, e2.1]

lemma unipotent_mem {ell : G → ℝ} {v : ℝ} (hv : v ∈ VBall ell) : unipotent v ∈ PBall ell :=
  ⟨by simp [unipotent], hv⟩

lemma shift_le {ell : G → ℝ} {μ : ProbabilityMeasure X} {ε : ℝ} (hε : 0 ≤ ε)
    (h : AlmostInvariant ell μ ε) {c t₀ : ℝ} (ht₀ : 0 < t₀)
    (hsmall : ∀ t : ℝ, |t| ≤ t₀ → flow c t ∈ PBall ell) {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    (hT0 : 0 < T) (hT : T ≤ n * t₀) {φ : X → E} (hφ : Continuous φ) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ x, ‖φ x‖ ≤ M) {v : ℝ} (hv : v ∈ VBall ell) {τ : ℝ}
    (hτ : ∀ x : X,
      ‖avg c T φ (flow c (-T) • unipotent v • x) - avg c T φ (flow c (-T) • x)‖ ≤ τ) :
    ∫ x, ‖avg c T φ (unipotent v • x) - avg c T φ x‖ ^ 2 ∂(μ : Measure X) ≤
      24 * (energy μ c φ T - energy μ c φ (2 * T)) + 48 * (M ^ 2 * (n * ε)) + 3 * τ ^ 2 := by
  let b : X → E := fun x => avg c T φ x - avg c T φ (flow c (-T) • x)
  have hA := measurable_avg c T hφ
  have hbm : Measurable b := hA.sub (hA.comp (measurable_smul_elt _))
  have hbn : ∀ x, ‖b x‖ ≤ 2 * M := fun x => by
    have h1 := norm_sub_le (avg c T φ x) (avg c T φ (flow c (-T) • x))
    have h2 := norm_avg_le c hT0 hM x
    have h3 := norm_avg_le c hT0 hM (flow c (-T) • x)
    change ‖avg c T φ x - avg c T φ (flow c (-T) • x)‖ ≤ 2 * M
    linarith
  have hb2m : Measurable (fun x => ‖b x‖ ^ 2) := hbm.norm.pow_const 2
  have hb2 : ∀ x, |‖b x‖ ^ 2| ≤ (2 * M) ^ 2 := fun x => sq_norm_bound (hbn x)
  have hu := measurable_smul_elt (X := X) (unipotent v)
  have i1 : Integrable (fun x => ‖b x‖ ^ 2) (μ : Measure X) := integrable_of_bdd μ hb2m hb2
  have i2 : Integrable (fun x => ‖b (unipotent v • x)‖ ^ 2) (μ : Measure X) :=
    integrable_of_bdd μ (hb2m.comp hu) (fun x => hb2 _)
  have hτ0 : 0 ≤ τ := by
    obtain ⟨x⟩ : Nonempty X := by
      have : (μ : Measure X) ≠ 0 := IsProbabilityMeasure.ne_zero _
      exact (nonempty_of_isProbabilityMeasure (μ : Measure X))
    exact (norm_nonneg _).trans (hτ x)
  have hpt : ∀ x : X, ‖avg c T φ (unipotent v • x) - avg c T φ x‖ ^ 2 ≤
      3 * ‖b (unipotent v • x)‖ ^ 2 + 3 * ‖b x‖ ^ 2 + 3 * τ ^ 2 := by
    intro x
    have h1 : avg c T φ (unipotent v • x) - avg c T φ x = b (unipotent v • x) +
        (avg c T φ (flow c (-T) • unipotent v • x) - avg c T φ (flow c (-T) • x)) - b x := by
      simp only [b]
      abel
    have h2 : ‖avg c T φ (unipotent v • x) - avg c T φ x‖ ≤
        ‖b (unipotent v • x)‖ + τ + ‖b x‖ := by
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      have := norm_add_le (b (unipotent v • x))
        (avg c T φ (flow c (-T) • unipotent v • x) - avg c T φ (flow c (-T) • x))
      linarith [hτ x]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖b (unipotent v • x)‖ - τ), sq_nonneg (‖b (unipotent v • x)‖ - ‖b x‖),
      sq_nonneg (τ - ‖b x‖)]
  have hle : ∫ x, ‖avg c T φ (unipotent v • x) - avg c T φ x‖ ^ 2 ∂(μ : Measure X) ≤
      ∫ x, (3 * ‖b (unipotent v • x)‖ ^ 2 + 3 * ‖b x‖ ^ 2 + 3 * τ ^ 2) ∂(μ : Measure X) := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (((i2.const_mul 3).add (i1.const_mul 3)).add (integrable_const _))
      (Eventually.of_forall hpt)
  have i12 : Integrable (fun x => 3 * ‖b (unipotent v • x)‖ ^ 2 + 3 * ‖b x‖ ^ 2)
      (μ : Measure X) := (i2.const_mul 3).add (i1.const_mul 3)
  rw [integral_add i12 (integrable_const _),
    integral_add (i2.const_mul 3) (i1.const_mul 3), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hle
  have e1 := (abs_le.1 (almostInvariant_scaled h (unipotent_mem hv) hb2m
    (by positivity : 0 < (2 * M) ^ 2) hb2)).2
  have e2 := defect_le h ht₀ hsmall hT0 hT hφ hM0 hM
  have e3 : ∫ x, ‖b x‖ ^ 2 ∂(μ : Measure X) ≤
      4 * (energy μ c φ T - energy μ c φ (2 * T)) + 6 * (M ^ 2 * (n * ε)) := e2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e4 : M ^ 2 * ε ≤ M ^ 2 * (n * ε) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  nlinarith

/-- Among the dyadic times below `2 ^ K * T₀` there is one with a small energy drop. -/
lemma exists_small_drop (μ : ProbabilityMeasure X) (c : ℝ) {φ : X → E} {M : ℝ}
    (hM0 : 0 < M) (hM : ∀ x, ‖φ x‖ ≤ M) {T₀ : ℝ} (hT₀ : 0 < T₀) {K : ℕ} (hK : 0 < K) :
    ∃ k < K, energy μ c φ (2 ^ k * T₀) - energy μ c φ (2 * (2 ^ k * T₀)) ≤ M ^ 2 / K := by
  by_contra hcon
  push Not at hcon
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∑ k ∈ Finset.range K,
      (energy μ c φ (2 ^ k * T₀) - energy μ c φ (2 ^ (k + 1) * T₀)) =
      energy μ c φ (2 ^ 0 * T₀) - energy μ c φ (2 ^ K * T₀) :=
    Finset.sum_range_sub' (fun k => energy μ c φ (2 ^ k * T₀)) K
  have h2 : ∑ _k ∈ Finset.range K, M ^ 2 / K < ∑ k ∈ Finset.range K,
      (energy μ c φ (2 ^ k * T₀) - energy μ c φ (2 ^ (k + 1) * T₀)) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hK.ne')
    intro k hk
    have h3 := hcon k (Finset.mem_range.1 hk)
    have h4 : (2 : ℝ) ^ (k + 1) * T₀ = 2 * (2 ^ k * T₀) := by ring
    rwa [h4]
  rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hK'.ne'] at h2
  have h5 : energy μ c φ (2 ^ 0 * T₀) ≤ M ^ 2 := by
    have h6 : ∀ x, ‖avg c (2 ^ 0 * T₀) φ x‖ ^ 2 ≤ M ^ 2 := fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_avg_le c (by positivity) hM x) 2
    have h7 := integral_mono_of_nonneg (μ := (μ : Measure X))
      (Eventually.of_forall fun x => (by positivity : 0 ≤ ‖avg c (2 ^ 0 * T₀) φ x‖ ^ 2))
      (integrable_const (M ^ 2)) (Eventually.of_forall h6)
    simpa [energy] using h7
  have h8 : 0 ≤ energy μ c φ (2 ^ K * T₀) := integral_nonneg fun x => by positivity
  linarith

end Invariance

/-! ### Assembly -/

section Assembly

lemma fubini_markov {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (m : Measure ℝ) [IsProbabilityMeasure m] {V : Set ℝ} (hV : ∀ᵐ v ∂m, v ∈ V)
    {B : Set (X × ℝ)} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v ∈ V, μ {x | (x, v) ∈ B} ≤ ENNReal.ofReal (δ * δ)) :
    ∃ S : Set X, MeasurableSet S ∧ ENNReal.ofReal (1 - δ) ≤ μ S ∧
      ∀ x ∈ S, m {v | (x, v) ∈ B} ≤ ENNReal.ofReal δ := by
  have hmeas : Measurable (fun x => m (Prod.mk x ⁻¹' B)) := measurable_measure_prodMk_left hB
  have h1 : ∫⁻ x, m (Prod.mk x ⁻¹' B) ∂μ ≤ ENNReal.ofReal (δ * δ) := by
    rw [← Measure.prod_apply hB, Measure.prod_apply_symm hB]
    calc ∫⁻ v, μ ((fun x => (x, v)) ⁻¹' B) ∂m ≤ ∫⁻ _v, ENNReal.ofReal (δ * δ) ∂m :=
          lintegral_mono_ae (hV.mono fun v hv => h v hv)
      _ = ENNReal.ofReal (δ * δ) := by simp
  let D : Set X := {x | ENNReal.ofReal δ ≤ m (Prod.mk x ⁻¹' B)}
  have hD : MeasurableSet D := measurableSet_le measurable_const hmeas
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have h2 : μ D ≤ ENNReal.ofReal δ := by
    have h3 := (mul_meas_ge_le_lintegral hmeas (ENNReal.ofReal δ) (μ := μ)).trans h1
    rw [ENNReal.ofReal_mul hδ.le] at h3
    exact (ENNReal.mul_le_mul_iff_right hδ0 ENNReal.ofReal_ne_top).1 h3
  refine ⟨Dᶜ, hD.compl, ?_, fun x hx => le_of_lt (lt_of_not_ge fun h' => hx h')⟩
  rw [prob_compl_eq_one_sub hD, ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left h2 1

lemma vball_facts {ell : G → ℝ} (hell : Continuous ell) (hell₁ : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) :
    MeasurableSet (VBall ell) ∧ (∃ R : ℝ, ∀ v ∈ VBall ell, |v| ≤ R) ∧
      IsProbabilityMeasure (cond volume (VBall ell)) := by
  have hcl : IsClosed (VBall ell) :=
    isClosed_le (hell.comp continuous_unipotent) continuous_const
  have hR : ∃ R : ℝ, ∀ v ∈ VBall ell, |v| ≤ R := by
    have hcont : Continuous (fun g : G => |g 0 1|) := by
      have h0 : Continuous (fun g : G => (g : Matrix (Fin 2) (Fin 2) ℝ)) := continuous_subtype_val
      exact (h0.matrix_elem 0 1).abs
    obtain ⟨R, hR⟩ := (hball.image hcont).bddAbove
    refine ⟨R, fun v hv => ?_⟩
    have := hR ⟨unipotent v, hv, rfl⟩
    simpa [unipotent] using this
  refine ⟨hcl.measurableSet, hR, ?_⟩
  obtain ⟨R, hR⟩ := hR
  apply cond_isProbabilityMeasure_of_finite
  · have hmem : VBall ell ∈ 𝓝 (0 : ℝ) := by
      have h1 : Continuous (fun u => ell (unipotent u)) := hell.comp continuous_unipotent
      have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), ell (unipotent u) < 1 := by
        apply h1.continuousAt.eventually_lt continuousAt_const
        simp [unipotent_zero, hell₁]
      exact h2.mono fun u hu => hu.le
    exact (Measure.measure_pos_of_mem_nhds volume hmem).ne'
  · have hsub : VBall ell ⊆ Icc (-R) R := fun v hv => abs_le.1 (hR v hv)
    exact ((measure_mono hsub).trans_lt (by simp [Real.volume_Icc])).ne

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] [CompactSpace X] [T2Space X]

lemma uniform_mautner {ell : G → ℝ} (hell : Continuous ell) (hell₁ : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) {c : ℝ} (hc : 0 < c) (d : WeakDistance X)
    {δ : ℝ} (hδ : 0 < δ) {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ μ : ProbabilityMeasure X,
      AlmostInvariant ell μ ε → ∃ (T : ℝ) (hT : 0 < T), T₁ ≤ T ∧
        QuantitativeMautner ell c d μ (1 - δ) T δ hT := by
  obtain ⟨hVm, ⟨R, hR⟩, hVp⟩ := vball_facts hell hell₁ hball
  obtain ⟨q, φ, η, hφ, hη, hd⟩ := dist_control d hδ
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 < M ∧ ∀ y, ‖φ y‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_univ.image hφ.norm).bddAbove
    exact ⟨max M 1, by positivity, fun y => (hM ⟨y, mem_univ _, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨t₀, ht₀, hsmall⟩ := flow_small hell hell₁ c
  obtain ⟨T₂, hT₂, hshear⟩ := avg_shear hc hφ (τ := η * δ / 3) (by positivity) R
  let T₀ := max T₁ T₂
  have hT₀ : 0 < T₀ := lt_max_of_lt_left hT₁
  let Q := η ^ 2 * δ ^ 2
  have hQ : 0 < Q := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (72 * M ^ 2 / Q)
  have hK0' : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hK0'
  obtain ⟨n, hn⟩ := exists_nat_gt (2 ^ K * T₀ / t₀)
  have hn0' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn0 : 1 ≤ n := by exact_mod_cast hn0'
  refine ⟨Q / (144 * M ^ 2 * n), by positivity, ?_⟩
  intro ε hε0 hε μ hμ
  obtain ⟨k, hk, hdrop⟩ := exists_small_drop μ c hM0 hM hT₀ hK0
  let T := 2 ^ k * T₀
  have hT : 0 < T := by positivity
  have hT0T : T₀ ≤ T := le_mul_of_one_le_left hT₀.le (one_le_pow₀ one_le_two)
  have hTn : T ≤ n * t₀ := by
    rw [div_lt_iff₀ ht₀] at hn
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ one_le_two hk.le
    exact (mul_le_mul_of_nonneg_right h1 hT₀.le).trans hn.le
  refine ⟨T, hT, (le_max_left _ _).trans hT0T, ?_⟩
  let D : X × ℝ → ℝ := fun p => ‖avg c T φ (unipotent p.2 • p.1) - avg c T φ p.1‖ ^ 2
  have hA := measurable_avg c T hφ
  have hDm : Measurable D := by
    have h1 : Measurable (fun p : X × ℝ => unipotent p.2 • p.1) :=
      ((continuous_unipotent.comp continuous_snd).smul continuous_fst).measurable
    exact ((hA.comp h1).sub (hA.comp measurable_fst)).norm.pow_const 2
  let B : Set (X × ℝ) := {p | η ^ 2 ≤ D p}
  have hBm : MeasurableSet B := measurableSet_le measurable_const hDm
  have hslice : ∀ v ∈ VBall ell, (μ : Measure X) {x | (x, v) ∈ B} ≤ ENNReal.ofReal (δ * δ) := by
    intro v hv
    have h1 := shift_le hε0 hμ ht₀ hsmall hn0 hT hTn hφ hM0 hM hv
      (hshear T ((le_max_right _ _).trans hT0T) v (hR v hv))
    have h2 : 24 * (energy μ c φ T - energy μ c φ (2 * T)) ≤ Q / 3 := by
      have h3 : M ^ 2 / K ≤ Q / 72 := by
        rw [div_lt_iff₀ hQ] at hK
        rw [div_le_iff₀ hK0']
        linarith
      have h4 : energy μ c φ T - energy μ c φ (2 * T) ≤ M ^ 2 / K := hdrop
      linarith
    have h5 : 48 * (M ^ 2 * (n * ε)) ≤ Q / 3 := by
      rw [le_div_iff₀ (by positivity)] at hε
      linarith
    have h6 : 3 * (η * δ / 3) ^ 2 = Q / 3 := by simp only [Q]; ring
    have h7 : ∫ x, D (x, v) ∂(μ : Measure X) ≤ Q := by
      change ∫ x, ‖avg c T φ (unipotent v • x) - avg c T φ x‖ ^ 2 ∂(μ : Measure X) ≤ Q
      linarith
    have hDv : Measurable (fun x => D (x, v)) := hDm.comp measurable_prodMk_right
    have hDb : ∀ x, |D (x, v)| ≤ (2 * M) ^ 2 := fun x => by
      apply sq_norm_bound
      have h8 := norm_sub_le (avg c T φ (unipotent v • x)) (avg c T φ x)
      have h9 := norm_avg_le c hT hM x
      have h10 := norm_avg_le c hT hM (unipotent v • x)
      linarith
    have h11 := mul_meas_ge_le_integral_of_nonneg (μ := (μ : Measure X))
      (Eventually.of_forall fun x => (by positivity : 0 ≤ D (x, v)))
      (integrable_of_bdd μ hDv hDb) (η ^ 2)
    have h12 : (μ : Measure X).real {x | η ^ 2 ≤ D (x, v)} ≤ δ * δ := by
      have h13 := h11.trans h7
      have h14 : η ^ 2 * (μ : Measure X).real {x | η ^ 2 ≤ D (x, v)} ≤ η ^ 2 * (δ * δ) := by
        refine h13.trans (le_of_eq ?_)
        simp only [Q]
        ring
      exact le_of_mul_le_mul_left h14 (by positivity)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h12
  have hae : ∀ᵐ v ∂(cond volume (VBall ell)), v ∈ VBall ell := ae_cond_mem hVm
  obtain ⟨S, hS, hSμ, hSx⟩ := fubini_markov (μ : Measure X) (cond volume (VBall ell)) hae hBm hδ
    hslice
  refine ⟨S, hS, hSμ, fun x hx => ?_⟩
  let W : Set ℝ := {v | (x, v) ∈ B}
  have hW : MeasurableSet W := measurable_prodMk_left hBm
  refine ⟨VBall ell \ W, hVm.diff hW, diff_subset, ?_, ?_⟩
  · have h1 : cond volume (VBall ell) (VBall ell \ W) = cond volume (VBall ell) Wᶜ := by
      apply measure_congr
      filter_upwards [hae] with v hv
      exact propext ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
    rw [h1, prob_compl_eq_one_sub hW, ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (hSx x hx) 1
  · intro v hv
    refine (hd _ _ ?_).le
    rw [integral_orbitAverage c T hT hφ, integral_orbitAverage c T hT hφ, norm_sub_rev]
    have h1 : ¬ η ^ 2 ≤ ‖avg c T φ (unipotent v • x) - avg c T φ x‖ ^ 2 := hv.2
    exact lt_of_pow_lt_pow_left₀ 2 hη.le (not_le.1 h1)

lemma trivial_mautner {ell : G → ℝ} (hell : Continuous ell) (hell₁ : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) (c : ℝ) (d : WeakDistance X) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure X,
      QuantitativeMautner ell c d μ (1 / 2) 1 C one_pos := by
  obtain ⟨hVm, -, hVp⟩ := vball_facts hell hell₁ hball
  obtain ⟨C, hC, hCb⟩ := dist_bounded d
  refine ⟨C, hC, fun μ => ⟨univ, MeasurableSet.univ, ?_, fun x _ =>
    ⟨VBall ell, hVm, Subset.rfl, ?_, fun v _ => hCb _ _⟩⟩⟩
  · rw [measure_univ]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  · have h1 : cond volume (VBall ell) (VBall ell) = 1 := by
      rw [← prob_compl_eq_zero_iff hVm]
      exact ae_cond_mem hVm
    rw [h1]
    exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- The parameters at level `n` : the error is at most `1 / n`, the time at least `n`. -/
def Good (ell : G → ℝ) (c : ℝ) (d : WeakDistance X) (μ : ProbabilityMeasure X) (ε : ℝ)
    (n : ℕ) : Prop :=
  ∃ (p T e : ℝ) (hT : 0 < T), 0 < p ∧ p < 1 ∧ 0 < e ∧ 1 - 1 / ((n : ℝ) + 1) ≤ p ∧
    (n : ℝ) ≤ T ∧ n * e ≤ 1 ∧
    (AlmostInvariant ell μ ε → QuantitativeMautner ell c d μ p T e hT)

lemma good_zero {ell : G → ℝ} (hell : Continuous ell) (hell₁ : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) (c : ℝ) (d : WeakDistance X)
    (μ : ProbabilityMeasure X) (ε : ℝ) : Good ell c d μ ε 0 := by
  obtain ⟨C, hC, h⟩ := trivial_mautner hell hell₁ hball c d
  exact ⟨1 / 2, 1, C, one_pos, by norm_num, by norm_num, hC, by norm_num, by norm_num, by simp,
    fun _ => h μ⟩

lemma good_level {ell : G → ℝ} (hell : Continuous ell) (hell₁ : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) {c : ℝ} (hc : 0 < c) (d : WeakDistance X) (n : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ μ : ProbabilityMeasure X,
      Good ell c d μ ε n := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hδ1 : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one hn]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  obtain ⟨ε₀, hε₀, h⟩ := uniform_mautner hell hell₁ hball hc d hδ hn
  refine ⟨ε₀, hε₀, fun ε h0 h1 μ => ?_⟩
  have hp : 1 - 1 / ((n : ℝ) + 1) ≤ 1 - 1 / ((n : ℝ) + 2) := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have he : (n : ℝ) * (1 / ((n : ℝ) + 2)) ≤ 1 := by
    rw [mul_one_div, div_le_one hn]
    linarith
  by_cases hμ : AlmostInvariant ell μ ε
  · obtain ⟨T, hT, hTn, hQ⟩ := h ε h0 h1 μ hμ
    exact ⟨1 - 1 / ((n : ℝ) + 2), T, 1 / ((n : ℝ) + 2), hT, by linarith, by linarith, hδ, hp,
      by linarith, he, fun _ => hQ⟩
  · exact ⟨1 - 1 / ((n : ℝ) + 2), (n : ℝ) + 2, 1 / ((n : ℝ) + 2), hn, by linarith, by linarith, hδ,
      hp, by linarith, he, fun h' => absurd h' hμ⟩

end Assembly

end OMA.Mautner

open OMA.Mautner OMA.S_mo_507766 in
theorem OMA.solution : type_of% @OMA.S_mo_507766.main := by
  intro X _ _ _ _ _ _ _ ell hell hell₁ hball c hc d μ
  classical
  let P : Error → ℕ → Prop := fun ε n => Good ell c d (μ ε) ε.val n
  have hP0 : ∀ ε, P ε 0 := fun ε => good_zero hell hell₁ hball c d (μ ε) ε.val
  let N : Error → ℕ := fun ε => Nat.findGreatest (P ε) ⌊1 / ε.val⌋₊
  have hN : ∀ ε, P ε (N ε) := fun ε => Nat.findGreatest_spec (Nat.zero_le _) (hP0 ε)
  have hNt : Tendsto N (comap Subtype.val (𝓝[>] (0 : ℝ))) atTop := by
    rw [tendsto_atTop]
    intro n
    obtain ⟨ε₀, hε₀, h⟩ := good_level hell hell₁ hball hc d n
    have hpos : (0 : ℝ) < min ε₀ (1 / ((n : ℝ) + 1)) := lt_min hε₀ (by positivity)
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min ε₀ (1 / ((n : ℝ) + 1)) :=
      nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    refine (h1.comap Subtype.val).mono fun ε hε => ?_
    have hε0 : 0 < ε.val := ε.2.1
    apply Nat.le_findGreatest
    · apply Nat.le_floor
      have h2 : ε.val ≤ 1 / ((n : ℝ) + 1) := (hε.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ (by positivity)] at h2
      rw [le_div_iff₀ hε0]
      nlinarith
    · exact h ε.val hε0.le (hε.trans_le (min_le_left _ _)).le (μ ε)
  have hNt' : Tendsto (fun ε => (N ε : ℝ)) (comap Subtype.val (𝓝[>] (0 : ℝ))) atTop :=
    tendsto_natCast_atTop_atTop.comp hNt
  choose p T e hT hp0 hp1 he0 hpN hTN heN hQ using hN
  refine ⟨p, T, e, hT, fun ε => ⟨hp0 ε, hp1 ε, he0 ε⟩, ?_, ?_, ?_, hQ⟩
  · have h1 : Tendsto (fun ε => 1 - 1 / ((N ε : ℝ) + 1))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hNt
      simpa using h2.const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hpN fun ε => (hp1 ε).le
  · exact tendsto_atTop_mono hTN hNt'
  · have h1 : Tendsto (fun ε => 1 / (N ε : ℝ)) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
      exact hNt'.inv_tendsto_atTop.congr fun ε => by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun ε => (he0 ε).le) ?_
    filter_upwards [hNt'.eventually_gt_atTop 0] with ε hε
    rw [le_div_iff₀ hε]
    linarith [heN ε]
