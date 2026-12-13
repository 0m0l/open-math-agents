import OMAStatements.S_mo_117420
import Mathlib
open Set Complex

lemma no_loop (H : ℝ × ℝ → ℂ) (hc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hne : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, H p ≠ 0)
    (h0 : ∀ s ∈ Icc (0:ℝ) 1, H (0, s) = Complex.exp (2 * Real.pi * s * Complex.I))
    (h1 : ∀ s ∈ Icc (0:ℝ) 1, H (1, s) = 1)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, H (t, 0) = 1 ∧ H (t, 1) = 1) : False := by
  set c : ℝ → ℝ := fun x => max 0 (min x 1) with hcdef
  have hcc : Continuous c := by fun_prop
  have hcm : ∀ x, c x ∈ Icc (0:ℝ) 1 := fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcid : ∀ x ∈ Icc (0:ℝ) 1, c x = x := fun x hx => by
    simp only [hcdef]; rw [min_eq_left hx.2, max_eq_right hx.1]
  set G : ℝ × ℝ → ℂ := fun p => H (c p.1, c p.2) with hG
  have hGc : Continuous G := by
    have : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := hc
    rw [← continuousOn_univ]
    refine this.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (c p.1, c p.2)).continuousOn ?_
    intro p _; exact ⟨hcm _, hcm _⟩
  have hGne : ∀ p, G p ≠ 0 := fun p => hne _ ⟨hcm _, hcm _⟩
  have hG0 : ∀ t, G (t, 0) = 1 := fun t => by
    have := (h2 (c t) (hcm t)).1; simpa [hG, hcdef] using this
  have hG1 : ∀ t, G (t, 1) = 1 := fun t => by
    have := (h2 (c t) (hcm t)).2; simpa [hG, hcdef] using this
  -- predicate
  let P : ℝ → Prop := fun t => ∃ L : ℝ → ℂ, Continuous L ∧ (∀ s, Complex.exp (L s) = G (t, s)) ∧ L 1 = L 0
  have hloc : ∀ t, ∀ᶠ t' in nhds t, ∀ s, ‖G (t', s) / G (t, s) - 1‖ < 1 / 2 := by
    intro t
    have hK : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
    have := hK.eventually_forall_of_forall_eventually (x₀ := t) (P := fun t' s => ‖G (t', s) / G (t, s) - 1‖ < 1 / 2) ?_
    · filter_upwards [this] with t' ht' s
      have hs : c s ∈ Icc (0:ℝ) 1 := hcm s
      have := ht' (c s) hs
      -- G (t', s) = G (t', c s)
      have e : ∀ u, G (u, s) = G (u, c s) := fun u => by
        simp only [hG]; rw [hcid (c s) (hcm s)]
      rw [e t', e t]; exact this
    · intro s _
      have hcont : Continuous fun p : ℝ × ℝ => ‖G (p.1, p.2) / G (t, p.2) - 1‖ := by
        have : ∀ p : ℝ × ℝ, G (t, p.2) ≠ 0 := fun p => hGne _
        have h3 : Continuous fun p : ℝ × ℝ => G (t, p.2) := hGc.comp (by fun_prop)
        exact (((hGc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2))).div h3 this).sub continuous_const).norm
      have hat : ContinuousAt (fun p : ℝ × ℝ => ‖G (p.1, p.2) / G (t, p.2) - 1‖) (t, s) := hcont.continuousAt
      have : ‖G (t, s) / G (t, s) - 1‖ < 1 / 2 := by
        rw [div_self (hGne _)]; simp
      exact hat.eventually (gt_mem_nhds this)
  have key : ∀ t t' : ℝ, (∀ s, ‖G (t', s) / G (t, s) - 1‖ < 1) → P t → P t' := by
    rintro t t' hr ⟨L, hLc, hLe, hL1⟩
    have hR : ∀ s, G (t', s) / G (t, s) ∈ slitPlane := by
      intro s
      have h := hr s
      rw [Complex.mem_slitPlane_iff]; left
      have h2 : |(G (t', s) / G (t, s) - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h
      have := (abs_lt.1 h2).1
      simp at this; linarith
    refine ⟨fun s => L s + Complex.log (G (t', s) / G (t, s)), ?_, ?_, ?_⟩
    · have h3 : Continuous fun s => G (t, s) := hGc.comp (by fun_prop)
      have h4 : Continuous fun s => G (t', s) := hGc.comp (by fun_prop)
      refine hLc.add (continuous_iff_continuousAt.2 fun s => ?_)
      exact ContinuousAt.clog ((h4.div h3 fun s => hGne _).continuousAt) (hR s)
    · intro s
      rw [Complex.exp_add, hLe, Complex.exp_log (div_ne_zero (hGne _) (hGne _))]
      field_simp [hGne (t, s)]
    · simp only [hG0, hG1, div_one, Complex.log_one, add_zero]; exact hL1
  have hiff : ∀ t, ∀ᶠ t' in nhds t, P t' = P t := by
    intro t
    filter_upwards [hloc t] with t' h
    apply propext
    constructor
    · intro hp
      refine key t' t (fun s => ?_) hp
      have hr := h s
      have hne1 : G (t', s) / G (t, s) ≠ 0 := div_ne_zero (hGne _) (hGne _)
      have hn : (1:ℝ) / 2 < ‖G (t', s) / G (t, s)‖ := by
        have key2 : ∀ r : ℂ, ‖r - 1‖ < 1 / 2 → (1:ℝ) / 2 < ‖r‖ := fun r hr => by
          have := norm_sub_norm_le (1:ℂ) r
          rw [norm_sub_rev] at this
          simp only [norm_one] at this
          linarith
        exact key2 _ hr
      have e : G (t, s) / G (t', s) - 1 = -(G (t', s) / G (t, s) - 1) / (G (t', s) / G (t, s)) := by
        field_simp [hGne (t, s), hGne (t', s)]
        ring
      rw [e, norm_div, norm_neg, div_lt_one (by linarith)]
      linarith
    · exact key t t' (fun s => lt_trans (h s) (by norm_num))
  have hconst : P 0 = P 1 := by
    have : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 hiff
    exact this.apply_eq_of_preconnectedSpace 0 1
  have hP1 : P 1 := by
    refine ⟨fun _ => 0, continuous_const, fun s => ?_, rfl⟩
    have : G (1, s) = 1 := by
      simp only [hG]
      rw [hcid 1 ⟨zero_le_one, le_rfl⟩]
      exact h1 _ (hcm s)
    simp [this]
  have hP0 : P 0 := by rw [hconst]; exact hP1
  obtain ⟨L, hLc, hLe, hL1⟩ := hP0
  have hG0s : ∀ s, G (0, s) = Complex.exp (2 * Real.pi * c s * Complex.I) := fun s => by
    simp only [hG]
    rw [hcid 0 ⟨le_rfl, zero_le_one⟩]
    exact h0 _ (hcm s)
  have hint : ∀ s, ∃ n : ℤ, L s = 2 * Real.pi * c s * Complex.I + n * (2 * Real.pi * Complex.I) := fun s => by
    have := hLe s
    rw [hG0s] at this
    exact Complex.exp_eq_exp_iff_exists_int.1 this
  set g : ℝ → ℝ := fun s => ((L s - 2 * Real.pi * c s * Complex.I) / (2 * Real.pi * Complex.I)).re with hg
  have hgc : Continuous g := by
    simp only [hg]
    exact Complex.continuous_re.comp ((hLc.sub (by fun_prop)).div_const _)
  have hgint : ∀ s, g s ∈ Set.range ((↑) : ℤ → ℝ) := fun s => by
    obtain ⟨n, hn⟩ := hint s
    refine ⟨n, ?_⟩
    simp only [hg]
    have hpi : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (L s - 2 * Real.pi * c s * Complex.I) / (2 * Real.pi * Complex.I) = n := by
      rw [hn]; field_simp; ring
    rw [this]; simp
  have hc0 : c 0 = 0 := hcid 0 ⟨le_rfl, zero_le_one⟩
  have hc1 : c 1 = 1 := hcid 1 ⟨zero_le_one, le_rfl⟩
  have hpi : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hg1 : g 1 = g 0 - 1 := by
    simp only [hg, hc0, hc1]
    rw [hL1]
    have : (L 0 - 2 * Real.pi * (1:ℝ) * Complex.I) / (2 * Real.pi * Complex.I) = (L 0 - 2 * Real.pi * (0:ℝ) * Complex.I) / (2 * Real.pi * Complex.I) - 1 := by
      field_simp; push_cast; ring
    rw [this]; simp
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hgc.continuousOn
    (show g 0 - 1 / 2 ∈ Icc (g 1) (g 0) from ⟨by linarith, by linarith⟩)
  obtain ⟨m, hm⟩ := hgint s
  obtain ⟨k, hk⟩ := hgint 0
  have h5 : ((2 * m - 2 * k : ℤ) : ℝ) = -1 := by
    push_cast; linarith
  have h6 : (2 * m - 2 * k : ℤ) = -1 := by exact_mod_cast h5
  omega

lemma circ_action : OMA.S_mo_117420.IsCircleAction {z : ℂ | z ≠ 0} (fun t z => Complex.exp (t * Complex.I) * z) := by
  refine ⟨fun z _ => by simp, fun s t z _ => ?_, fun z _ => ?_, fun t z hz => ?_, ?_⟩
  · simp only [Complex.ofReal_add, add_mul, Complex.exp_add]; ring
  · have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by push_cast; ring
    simp [this]
  · simpa using hz
  · apply ContDiff.contDiffOn
    have h1 : ContDiff ℝ ⊤ (fun q : ℝ × ℂ => (q.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ⊤ (fun q : ℝ × ℂ => Complex.exp ((q.1 : ℂ) * Complex.I)) :=
      ((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ).comp (h1.mul contDiff_const)
    exact h2.mul contDiff_snd

lemma ham : OMA.S_mo_117420.IsHamiltonianProper {z : ℂ | z ≠ 0} (fun z => (z.re * z.re + z.im * z.im)⁻¹)
    (fun t z => Complex.exp (t * Complex.I) * z) (fun z => -(1/2) * Real.log (z.re * z.re + z.im * z.im)) := by
  have hn : ∀ z : ℂ, z ≠ 0 → z.re * z.re + z.im * z.im ≠ 0 := fun z hz h0 => by
    apply hz
    have e1 : z.re * z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    have e2 : z.im * z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    exact Complex.ext (mul_self_eq_zero.1 e1) (mul_self_eq_zero.1 e2)
  have hpos : ∀ z : ℂ, z ≠ 0 → 0 < z.re * z.re + z.im * z.im := fun z hz =>
    lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (hn z hz).symm
  have hq : ContDiff ℝ ⊤ (fun z : ℂ => z.re * z.re + z.im * z.im) :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine ⟨?_, ?_, ?_⟩
  · exact contDiffOn_const.mul (hq.contDiffOn.log (fun z hz => hn z hz))
  · intro z hz v
    have hz' : z ≠ 0 := hz
    have hd : deriv (fun t : ℝ => Complex.exp (t * Complex.I) * z) 0 = Complex.I * z := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const Complex.I)
      have h2 := (h1.cexp.mul_const z)
      rw [h2.deriv]; simp
    rw [hd]
    have hA := ((Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))).add
      ((Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z)))
    have hB := (hA.log (hn z hz')).const_mul (-(1/2) : ℝ)
    have hfd : fderiv ℝ (fun z : ℂ => -(1/2) * Real.log (z.re * z.re + z.im * z.im)) z =
        (-(1/2) : ℝ) • ((z.re * z.re + z.im * z.im)⁻¹ • (z.re • Complex.reCLM + z.re • Complex.reCLM + (z.im • Complex.imCLM + z.im • Complex.imCLM))) := hB.fderiv
    rw [hfd]
    have := hn z hz'
    simp
    field_simp
    ring
  · intro K hK
    set E : Set ℝ := (fun m : ℝ => Real.exp (-2 * m)) '' K with hE
    have hEc : IsCompact E := hK.image (by fun_prop)
    have hS : {z : ℂ | z ∈ {z : ℂ | z ≠ 0} ∧ -(1/2) * Real.log (z.re * z.re + z.im * z.im) ∈ K} =
        (fun z : ℂ => z.re * z.re + z.im * z.im) ⁻¹' E := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hE, Set.mem_image]
      constructor
      · rintro ⟨hz, hK'⟩
        refine ⟨_, hK', ?_⟩
        have : -2 * (-(1/2) * Real.log (z.re * z.re + z.im * z.im)) = Real.log (z.re * z.re + z.im * z.im) := by ring
        rw [this, Real.exp_log (hpos z hz)]
      · rintro ⟨m, hm, hqm⟩
        have hz : z ≠ 0 := by
          intro h0
          rw [h0] at hqm
          simp at hqm
        refine ⟨hz, ?_⟩
        have : Real.log (z.re * z.re + z.im * z.im) = -2 * m := by
          rw [← hqm, Real.log_exp]
        rw [this]
        convert hm using 1; ring
    rw [hS]
    refine Metric.isCompact_of_isClosed_isBounded (hEc.isClosed.preimage (by fun_prop)) ?_
    obtain ⟨C, hC⟩ := hEc.bddAbove
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt C, fun z hz => ?_⟩
    have hz' : z.re * z.re + z.im * z.im ≤ C := hC hz
    rw [mem_closedBall_zero_iff]
    apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm, Complex.normSq_apply]; exact hz'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117420.main) := by
  intro h
  have hn : ∀ z : ℂ, z ≠ 0 → z.re * z.re + z.im * z.im ≠ 0 := fun z hz h0 => by
    apply hz
    have e1 : z.re * z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    have e2 : z.im * z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    exact Complex.ext (mul_self_eq_zero.1 e1) (mul_self_eq_zero.1 e2)
  have hpos : ∀ z : ℂ, z ≠ 0 → 0 < z.re * z.re + z.im * z.im := fun z hz =>
    lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (hn z hz).symm
  have hf : ContDiffOn ℝ ⊤ (fun z : ℂ => (z.re * z.re + z.im * z.im)⁻¹) {z : ℂ | z ≠ 0} := by
    apply ContDiffOn.inv
    · apply ContDiff.contDiffOn
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    · exact fun z hz => hn z hz
  have := h {z : ℂ | z ≠ 0} isOpen_ne _ hf (fun z hz => inv_pos.2 (hpos z hz)) _ circ_action _ ham 1 (by simp)
  obtain ⟨H, hc, hm, h0, h1, h2⟩ := this
  refine no_loop H hc (fun p hp => hm hp) (fun s hs => ?_) (fun s hs => h1 s hs) h2
  rw [h0 s hs]
  simp only [mul_one]
  push_cast; ring_nf
