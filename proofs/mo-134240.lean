import OMAStatements.S_mo_134240

/-!
Proof for MathOverflow 134240. Take the renormalizing functions `β_n(s) = s / (1 + s/(n+1))`
(they vanish at 0, have derivative `(1 + s/(n+1))⁻²` and satisfy `|β_n'(s)| (1 + s) ≤ n + 1`).
For a test function `ψ`, the renormalized identity for `β_n` is a sum of three integrals of
`f ∂ψ`, `Q(f,f) ψ` and `f₀ ψ(0)` divided by powers of `1 + f/(n+1)`. These integrands are
dominated by the untruncated ones, which are integrable because `f`, `f₀`, `Q⁺(f,f)` and
`Q⁻(f,f)` are locally integrable and `ψ`, `∂ₜψ + v · ∇ₓψ` are continuous with compact support.
Dominated convergence as `n → ∞` gives the distributional identity.
-/

namespace MO134240
open MeasureTheory Filter Topology OMA.S_mo_134240
open scoped ContDiff

/-- `∫ F / (1 + f/(n+1))^k`. -/
noncomputable def trunc {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f F : X → ℝ) (k n : ℕ) : ℝ :=
  ∫ x, F x / (1 + f x * (1 / ((n:ℝ)+1))) ^ k ∂μ

lemma one_le_den (s : ℝ) (hs : 0 ≤ s) (k n : ℕ) : 1 ≤ (1 + s * (1 / ((n:ℝ)+1))) ^ k :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

lemma integrable_trunc_term {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f F : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable F μ) (k n : ℕ) :
    Integrable (fun x => F x / (1 + f x * (1 / ((n:ℝ)+1))) ^ k) μ := by
  refine hi.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
  · apply AEStronglyMeasurable.div₀ hi.aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  · have h := one_le_den (f x) (hn x) k n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one h)]
    exact div_le_self (abs_nonneg _) h

theorem limitTrunc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f F : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable F μ) (k : ℕ) :
    Tendsto (trunc μ f F k) atTop (𝓝 (∫ x, F x ∂μ)) := by
  unfold trunc
  apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖) _ hi.norm
  · intro n
    apply Eventually.of_forall
    intro x
    have h := one_le_den (f x) (hn x) k n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one h)]
    exact div_le_self (abs_nonneg _) h
  · apply Eventually.of_forall
    intro x
    have h := (tendsto_const_nhds (x := f x)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have l := ((tendsto_const_nhds (x := (1:ℝ))).add h).pow k
    simpa [Pi.div_def, Pi.pow_def, Pi.add_def, Pi.mul_def] using
      (tendsto_const_nhds (x := F x)).div l (by simp)
  · intro n
    apply AEStronglyMeasurable.div₀ hi.aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    fun_prop

/-- The renormalizing functions `β_n(s) = s / (1 + s/(n+1))`. -/
noncomputable def βn (n : ℕ) (s : ℝ) : ℝ := s / (1 + s * (1 / ((n:ℝ)+1)))

lemma hasDerivAt_βn (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (βn n) (1 / (1 + s * (1 / ((n:ℝ)+1))) ^ 2) s := by
  have hc : 0 < 1 / ((n:ℝ)+1) := by positivity
  have hd : 1 + s * (1 / ((n:ℝ)+1)) ≠ 0 := by positivity
  have h := (hasDerivAt_id' s).div
    (((hasDerivAt_id' s).mul_const (1 / ((n:ℝ)+1))).const_add 1) hd
  unfold βn
  exact h.congr_deriv (by ring)

lemma deriv_βn (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    deriv (βn n) s = 1 / (1 + s * (1 / ((n:ℝ)+1))) ^ 2 :=
  (hasDerivAt_βn n s hs).deriv

lemma isRenormalizer_βn (n : ℕ) : IsRenormalizer (βn n) := by
  refine ⟨by simp [βn], fun s hs => (hasDerivAt_βn n s hs).differentiableAt, ?_, (n:ℝ) + 1, ?_⟩
  · have : Set.EqOn (deriv (βn n)) (fun s => 1 / (1 + s * (1 / ((n:ℝ)+1))) ^ 2) (Set.Ici 0) :=
      fun s hs => deriv_βn n s hs
    refine ContinuousOn.congr ?_ this
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro s hs
    have : 0 < 1 + s * (1 / ((n:ℝ)+1)) := by
      have := Set.mem_Ici.mp hs; positivity
    positivity
  · intro s hs
    rw [deriv_βn n s hs]
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hpos : 0 < 1 + s * (1 / ((n:ℝ)+1)) := by positivity
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have e : 1 + s * (1 / ((n:ℝ)+1)) = ((n:ℝ) + 1 + s) / ((n:ℝ) + 1) := by field_simp
    rw [e, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg s, mul_nonneg hs (le_of_lt hn)]

/-- A locally integrable function on the closed half-space times a continuous compactly
supported function is integrable on it. -/
lemma integrableOn_mul {N : ℕ} {g c : Phase N → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici (0:ℝ) ×ˢ Set.univ)) (hc : Continuous c)
    (hcs : HasCompactSupport c) :
    IntegrableOn (fun z => g z * c z) (Set.Ici (0:ℝ) ×ˢ Set.univ) := by
  have hH : IsClosed (Set.Ici (0:ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
    isClosed_Ici.prod isClosed_univ
  have hK : IsCompact (tsupport c ∩ (Set.Ici (0:ℝ) ×ˢ Set.univ)) := hcs.inter_right hH
  have h1 : IntegrableOn g (tsupport c ∩ (Set.Ici (0:ℝ) ×ˢ Set.univ)) :=
    hg.integrableOn_compact_subset Set.inter_subset_right hK
  have h2 := h1.mul_continuousOn hc.continuousOn hK
  refine h2.of_forall_diff_eq_zero hH.measurableSet ?_
  intro z hz
  have : z ∉ tsupport c := fun h => hz.2 ⟨h, hz.1⟩
  simp [image_eq_zero_of_notMem_tsupport this]

lemma continuous_transport {N : ℕ} {ψ : Phase N → ℝ} (hψ : IsTest ψ) :
    Continuous (transport ψ) := by
  have h := hψ.1.continuous_fderiv (by simp)
  unfold transport
  exact h.clm_apply (by fun_prop)

lemma hasCompactSupport_transport {N : ℕ} {ψ : Phase N → ℝ} (hψ : IsTest ψ) :
    HasCompactSupport (transport ψ) := by
  apply hψ.2.fderiv (𝕜 := ℝ) |>.mono
  intro z hz h
  apply hz
  simp [transport, h]

lemma continuous_initial {N : ℕ} {ψ : Phase N → ℝ} (hψ : IsTest ψ) :
    Continuous (fun y : Vec N × Vec N => ψ (0, y)) :=
  hψ.1.continuous.comp (by fun_prop)

lemma hasCompactSupport_initial {N : ℕ} {ψ : Phase N → ℝ} (hψ : IsTest ψ) :
    HasCompactSupport (fun y : Vec N × Vec N => ψ (0, y)) := by
  have hK : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.image continuous_snd
  refine HasCompactSupport.intro hK ?_
  intro y hy
  by_contra h
  exact hy ⟨(0, y), subset_tsupport _ h, rfl⟩

theorem solution : ∀ (N : ℕ) (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ)
    (f₀ : Vec N × Vec N → ℝ),
    (∀ u e, 0 ≤ B u e) → Measurable f → (∀ z, 0 ≤ f z) → Measurable f₀ → (∀ y, 0 ≤ f₀ y) →
    LocallyIntegrableOn f (Set.Ici (0:ℝ) ×ˢ Set.univ) → LocallyIntegrable f₀ →
    (∀ᵐ z ∂(volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)),
      Integrable (gainIntegrand B f z) (collMeasure N) ∧
        Integrable (lossIntegrand B f z) (collMeasure N)) →
    LocallyIntegrableOn (gain B f) (Set.Ici (0:ℝ) ×ˢ Set.univ) →
    LocallyIntegrableOn (loss B f) (Set.Ici (0:ℝ) ×ˢ Set.univ) →
    IsRenormalizedSolution B f f₀ → IsWeakSolution B f f₀ := by
  intro N B f f₀ _ hf hfn hf₀ hf₀n hfl hf₀l _ hgain hloss hren ψ hψ
  set μH : Measure (Phase N) := volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ) with hμH
  have hsub : Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N)) ⊆ Set.Ici (0:ℝ) ×ˢ Set.univ :=
    Set.prod_mono Set.Ioi_subset_Ici_self le_rfl
  have hQ : LocallyIntegrableOn (Q B f) (Set.Ici (0:ℝ) ×ˢ Set.univ) := hgain.sub hloss
  -- the three tested terms are integrable
  have i1 : Integrable (fun z => f z * transport ψ z) μH :=
    (integrableOn_mul hfl (continuous_transport hψ) (hasCompactSupport_transport hψ)).mono_set hsub
  have i2 : Integrable (fun z => Q B f z * ψ z) μH :=
    (integrableOn_mul hQ hψ.1.continuous hψ.2).mono_set hsub
  have i3 : Integrable (fun y => f₀ y * ψ (0, y)) volume := by
    have := hf₀l.integrable_smul_right_of_hasCompactSupport (E := ℝ) (𝕜 := ℝ)
      (g := fun y : Vec N × Vec N => ψ (0, y)) (continuous_initial hψ) (hasCompactSupport_initial hψ)
    simpa [smul_eq_mul] using this
  -- the renormalized identity for β_n is a sum of three truncated integrals
  have key : ∀ n : ℕ, trunc μH f (fun z => f z * transport ψ z) 1 n
      + trunc μH f (fun z => Q B f z * ψ z) 2 n
      + trunc volume f₀ (fun y => f₀ y * ψ (0, y)) 1 n = 0 := by
    intro n
    have h := hren (βn n) (isRenormalizer_βn n) ψ hψ
    have e1 : (fun z => βn n (f z) * transport ψ z + deriv (βn n) (f z) * Q B f z * ψ z)
        = fun z => f z * transport ψ z / (1 + f z * (1 / ((n:ℝ)+1))) ^ 1
          + Q B f z * ψ z / (1 + f z * (1 / ((n:ℝ)+1))) ^ 2 := by
      funext z
      rw [deriv_βn n (f z) (hfn z), βn]
      ring
    have e2 : (fun y => βn n (f₀ y) * ψ (0, y))
        = fun y => f₀ y * ψ (0, y) / (1 + f₀ y * (1 / ((n:ℝ)+1))) ^ 1 := by
      funext y; rw [βn]; ring
    rw [e1, e2, integral_add (integrable_trunc_term hf hfn i1 1 n)
      (integrable_trunc_term hf hfn i2 2 n)] at h
    simpa [trunc] using h
  have lim := ((limitTrunc hf hfn i1 1).add (limitTrunc hf hfn i2 2)).add
    (limitTrunc hf₀ hf₀n i3 1)
  have h0 : (∫ z, f z * transport ψ z ∂μH) + (∫ z, Q B f z * ψ z ∂μH)
      + ∫ y, f₀ y * ψ (0, y) = 0 :=
    tendsto_nhds_unique lim (by simpa only [key, Pi.add_apply] using
      (show Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds))
  rw [integral_add i1 i2]
  exact h0

end MO134240

theorem OMA.solution : type_of% @OMA.S_mo_134240.main := MO134240.solution
