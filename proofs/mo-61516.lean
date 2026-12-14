import OMAStatements.S_mo_61516

open OMA.S_mo_61516 Bundle Filter Topology

namespace Mo61516

/-! ## Basic bookkeeping for the bundle core `O m` -/

/-- the fibre value of a point of the total space, as a real number -/
def val {m : ℤ} (p : (O m).TotalSpace) : ℝ := p.2

lemma trans_self (m : ℤ) (i : Bool) (x : OnePoint ℝ) : trans m i i x = 1 := by
  cases i <;> rfl

lemma trans_ft (m : ℤ) (t : ℝ) : trans m false true (t : OnePoint ℝ) = t ^ m := rfl

lemma trans_tf (m : ℤ) (t : ℝ) : trans m true false (t : OnePoint ℝ) = t ^ (-m) := rfl

lemma indexAt_coe (m : ℤ) (t : ℝ) : (O m).indexAt (t : OnePoint ℝ) = true := rfl

lemma indexAt_infty (m : ℤ) : (O m).indexAt OnePoint.infty = false := rfl

lemma localTriv_snd (m : ℤ) (i : Bool) (p : (O m).TotalSpace) :
    ((O m).localTriv i p).2 = trans m ((O m).indexAt p.proj) i p.proj * val p := rfl

lemma localTriv_fst (m : ℤ) (i : Bool) (p : (O m).TotalSpace) :
    ((O m).localTriv i p).1 = p.proj := rfl

lemma isOpen_chart (i : Bool) : IsOpen (chart i) := by
  cases i <;> exact isOpen_compl_singleton

lemma coe_mem_chart_true (t : ℝ) : ((t : ℝ) : OnePoint ℝ) ∈ chart true := by
  simp [chart]

lemma infty_mem_chart_false : (OnePoint.infty : OnePoint ℝ) ∈ chart false := by
  simp [chart]

lemma coe_mem_chart_false {t : ℝ} (ht : t ≠ 0) : ((t : ℝ) : OnePoint ℝ) ∈ chart false := by
  simp [chart, ht]

lemma ne_zero_of_mem_chart_false {t : ℝ} (h : ((t : ℝ) : OnePoint ℝ) ∈ chart false) : t ≠ 0 := by
  simpa [chart] using h

/-! ## Affine coordinates -/

/-- the coordinate t on the chart `true` -/
noncomputable def tc (x : OnePoint ℝ) : ℝ := x.elim 0 id

/-- the coordinate s = 1/t on the chart `false` -/
noncomputable def sc (x : OnePoint ℝ) : ℝ := x.elim 0 (fun t => t⁻¹)

lemma continuousOn_tc : ContinuousOn tc (chart true) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  induction x using OnePoint.rec with
  | infty => simp [chart] at hx
  | coe t =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

lemma continuousOn_sc : ContinuousOn sc (chart false) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    have h1 : Tendsto (fun s : ℝ => s⁻¹) (coclosedCompact ℝ) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    exact h1
  | coe t =>
    have ht : t ≠ 0 := ne_zero_of_mem_chart_false hx
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_inv₀ ht

/-- the inverse of the chart `false`: s ↦ the point with coordinate s -/
noncomputable def qs (s : ℝ) : OnePoint ℝ := if s = 0 then OnePoint.infty else ((s⁻¹ : ℝ) : OnePoint ℝ)

lemma qs_mem (s : ℝ) : qs s ∈ chart false := by
  by_cases hs : s = 0
  · simp [qs, hs, chart]
  · simp [qs, hs, chart]

lemma continuous_qs : Continuous qs := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    show Tendsto qs (𝓝 0) (𝓝 (qs 0))
    have h0 : qs 0 = OnePoint.infty := by simp [qs]
    rw [h0, ← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
    constructor
    · have h1 : Tendsto (fun s : ℝ => s⁻¹) (𝓝[≠] 0) (coclosedCompact ℝ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      have h2 : Tendsto ((↑) : ℝ → OnePoint ℝ) (coclosedCompact ℝ) (𝓝 OnePoint.infty) := by
        rw [OnePoint.nhds_infty_eq]
        exact tendsto_map.mono_right le_sup_left
      apply (h2.comp h1).congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : u ≠ 0 := hu
      simp [qs, hu']
    · rw [tendsto_pure_left]
      intro S hS
      simpa [qs] using mem_of_mem_nhds hS
  · have h1 : ContinuousAt (fun s : ℝ => ((s⁻¹ : ℝ) : OnePoint ℝ)) s :=
      (OnePoint.continuous_coe.continuousAt).comp (continuousAt_inv₀ hs)
    apply h1.congr
    filter_upwards [isOpen_ne.mem_nhds hs] with u hu
    have hu' : u ≠ 0 := hu
    simp [qs, hu']

/-! ## A continuous nonvanishing real function has constant sign -/

lemma sign_const {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) (a b : ℝ) :
    0 < f a * f b := by
  by_contra hneg
  have hle : f a * f b ≤ 0 := le_of_not_gt hneg
  have hmem : (0 : ℝ) ∈ Set.uIcc (f a) (f b) := by
    rw [Set.mem_uIcc]
    rcases mul_nonpos_iff.mp hle with h | h
    · right; exact ⟨h.2, h.1⟩
    · left; exact ⟨h.1, h.2⟩
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hf.continuousOn hmem
  exact h0 c hc

/-! ## For odd m, O(m) has no nowhere-vanishing continuous section -/

lemma no_section (m : ℤ) (hm : Odd m) (σ : OnePoint ℝ → (O m).TotalSpace)
    (hσ : Continuous σ) (hproj : ∀ x, (σ x).proj = x) (hnz : ∀ x, val (σ x) ≠ 0) : False := by
  -- chart `true` value along the finite points
  set G1 : ℝ → ℝ := fun t => ((O m).localTriv true (σ (t : OnePoint ℝ))).2 with hG1
  set G0 : ℝ → ℝ := fun s => ((O m).localTriv false (σ (qs s))).2 with hG0
  have hG1c : Continuous G1 := by
    have h : ContinuousOn ((O m).localTriv true) ((O m).localTriv true).source :=
      ((O m).localTriv true).continuousOn
    have h2 : Continuous (fun t : ℝ => (O m).localTriv true (σ (t : OnePoint ℝ))) := by
      refine h.comp_continuous (hσ.comp OnePoint.continuous_coe) ?_
      intro t
      show (σ (t : OnePoint ℝ)).proj ∈ chart true
      rw [hproj]
      exact coe_mem_chart_true t
    exact continuous_snd.comp h2
  have hG0c : Continuous G0 := by
    have h : ContinuousOn ((O m).localTriv false) ((O m).localTriv false).source :=
      ((O m).localTriv false).continuousOn
    have h2 : Continuous (fun s : ℝ => (O m).localTriv false (σ (qs s))) := by
      refine h.comp_continuous (hσ.comp continuous_qs) ?_
      intro s
      show (σ (qs s)).proj ∈ chart false
      rw [hproj]
      exact qs_mem s
    exact continuous_snd.comp h2
  have hG1v : ∀ t : ℝ, G1 t = val (σ (t : OnePoint ℝ)) := by
    intro t
    rw [hG1]
    simp only
    rw [localTriv_snd, hproj, indexAt_coe, trans_self, one_mul]
  have hG0v : ∀ s : ℝ, s ≠ 0 → G0 s = (s⁻¹) ^ (-m) * val (σ (((s⁻¹ : ℝ)) : OnePoint ℝ)) := by
    intro s hs
    have hq : qs s = ((s⁻¹ : ℝ) : OnePoint ℝ) := by simp [qs, hs]
    rw [hG0]
    simp only
    rw [localTriv_snd, hproj, hq, indexAt_coe, trans_tf]
  have hG0inf : G0 0 = val (σ OnePoint.infty) := by
    have hq : qs 0 = OnePoint.infty := by simp [qs]
    rw [hG0]
    simp only
    rw [localTriv_snd, hproj, hq, indexAt_infty, trans_self, one_mul]
  have hG1nz : ∀ t, G1 t ≠ 0 := by
    intro t
    rw [hG1v]
    exact hnz _
  have hG0nz : ∀ s, G0 s ≠ 0 := by
    intro s
    by_cases hs : s = 0
    · subst hs
      rw [hG0inf]
      exact hnz _
    · rw [hG0v s hs]
      exact mul_ne_zero (zpow_ne_zero _ (inv_ne_zero hs)) (hnz _)
  have h1 := sign_const hG1c hG1nz 1 (-1)
  have h0 := sign_const hG0c hG0nz 1 (-1)
  rw [hG1v, hG1v] at h1
  rw [hG0v 1 one_ne_zero, hG0v (-1) (by norm_num)] at h0
  have hodd : Odd (-m) := hm.neg
  have e1 : ((1 : ℝ)⁻¹) ^ (-m) = 1 := by simp
  have e2 : ((-1 : ℝ)⁻¹) ^ (-m) = -1 := by
    rw [inv_neg, inv_one]
    exact hodd.neg_one_zpow
  have e3 : ((-1 : ℝ)⁻¹) = -1 := by norm_num
  rw [e1, e2, e3, inv_one] at h0
  nlinarith

/-! ## Continuity into and out of the total space, read in the two charts -/

lemma cont_out {Y : Type*} [TopologicalSpace Y] (m : ℤ) (f : (O m).TotalSpace → Y)
    (g : Bool → OnePoint ℝ × ℝ → Y) (hg : ∀ i, ContinuousOn (g i) (chart i ×ˢ Set.univ))
    (hf : ∀ i (p : (O m).TotalSpace), p.proj ∈ chart i → f p = g i ((O m).localTriv i p)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  have hp : p.proj ∈ chart ((O m).indexAt p.proj) := (O m).mem_baseSet_at p.proj
  set i := (O m).indexAt p.proj
  have hopen : IsOpen ((O m).localTriv i).source := ((O m).localTriv i).open_source
  have hmem : p ∈ ((O m).localTriv i).source := hp
  have h1 : ContinuousAt ((O m).localTriv i) p :=
    ((O m).localTriv i).continuousOn.continuousAt (hopen.mem_nhds hmem)
  have h2 : ContinuousAt (g i) ((O m).localTriv i p) := by
    apply (hg i).continuousAt
    apply ((isOpen_chart i).prod isOpen_univ).mem_nhds
    exact ⟨hp, Set.mem_univ _⟩
  have h3 : ContinuousAt (g i ∘ (O m).localTriv i) p := h2.comp h1
  apply h3.congr
  filter_upwards [hopen.mem_nhds hmem] with q hq
  exact (hf i q hq).symm

lemma cont_in {X : Type*} [TopologicalSpace X] (m : ℤ) (f : X → (O m).TotalSpace)
    (hproj : Continuous (fun x => (f x).proj))
    (h : ∀ i, ContinuousOn (fun x => ((O m).localTriv i (f x)).2) {x | (f x).proj ∈ chart i}) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx : (f x).proj ∈ chart ((O m).indexAt (f x).proj) := (O m).mem_baseSet_at _
  set i := (O m).indexAt (f x).proj
  have hopen : IsOpen {y | (f y).proj ∈ chart i} := (isOpen_chart i).preimage hproj
  apply ((O m).localTriv i).continuousAt_of_comp_left hproj.continuousAt hx
  have he : ((O m).localTriv i ∘ f) = fun y => ((f y).proj, ((O m).localTriv i (f y)).2) := by
    funext y
    rfl
  rw [he]
  exact hproj.continuousAt.prodMk ((h i).continuousAt (hopen.mem_nhds hx))

/-! ## Algebraic identities -/

lemma base_id {t : ℝ} (ht : t ≠ 0) (k : ℤ) :
    (1 + (t⁻¹) ^ 2) ^ k * t ^ (k + k) = (1 + t ^ 2) ^ k := by
  have h1 : t ^ (k + k) = (t ^ 2) ^ k := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [h1, ← mul_zpow]
  congr 1
  rw [add_mul, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ht)]
  ring

lemma cont_pw (k : ℤ) : Continuous (fun u : ℝ => (1 + u ^ 2) ^ k) :=
  (continuous_const.add (continuous_pow 2)).zpow₀ k
    (fun u => Or.inl (ne_of_gt (show (0 : ℝ) < 1 + u ^ 2 by positivity)))

lemma pw_pos (k : ℤ) (u : ℝ) : 0 < (1 + u ^ 2) ^ k := by positivity

/-! ## A generic construction of an isomorphism with the trivial bundle -/

lemma trivial_core (m : ℤ) (ρ : OnePoint ℝ → ℝ) (c : Bool → OnePoint ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (c i) (chart i))
    (hρc : ∀ i x, x ∈ chart i → ρ x = c i x * trans m ((O m).indexAt x) i x)
    (hρ : ∀ x, ρ x ≠ 0) : IsTrivial m := by
  have hcnz : ∀ i x, x ∈ chart i → c i x ≠ 0 := by
    intro i x hx h0
    apply hρ x
    rw [hρc i x hx, h0, zero_mul]
  have htnz : ∀ i x, x ∈ chart i → trans m ((O m).indexAt x) i x ≠ 0 := by
    intro i x hx h0
    apply hρ x
    rw [hρc i x hx, h0, mul_zero]
  let e : (O m).TotalSpace ≃ OnePoint ℝ × ℝ :=
    { toFun := fun p => (p.proj, ρ p.proj * val p)
      invFun := fun q => ⟨q.1, q.2 / ρ q.1⟩
      left_inv := by
        intro p
        show (⟨p.proj, ρ p.proj * val p / ρ p.proj⟩ : (O m).TotalSpace) = p
        have h : ρ p.proj * val p / ρ p.proj = val p := by field_simp [hρ p.proj]
        rw [h]
        rfl
      right_inv := by
        rintro ⟨x, w⟩
        show (x, ρ x * (w / ρ x)) = (x, w)
        congr 1
        field_simp [hρ x] }
  have hcont : Continuous e := by
    apply cont_out m e (fun i y => (y.1, c i y.1 * y.2))
    · intro i
      exact continuousOn_fst.prodMk (((hc i).comp continuousOn_fst (fun y hy => hy.1)).mul
        continuousOn_snd)
    · intro i p hp
      show (p.proj, ρ p.proj * val p) =
        (((O m).localTriv i p).1, c i ((O m).localTriv i p).1 * ((O m).localTriv i p).2)
      rw [localTriv_fst, localTriv_snd, hρc i p.proj hp]
      congr 1
      ring
  have hcont' : Continuous e.symm := by
    apply cont_in m e.symm continuous_fst
    intro i
    have h1 : ContinuousOn (fun q : OnePoint ℝ × ℝ => q.2 / c i q.1) {q | q.1 ∈ chart i} :=
      continuousOn_snd.div ((hc i).comp continuousOn_fst (fun y hy => hy))
        (fun y hy => hcnz i y.1 hy)
    apply h1.congr
    intro q hq
    show trans m ((O m).indexAt q.1) i q.1 * (q.2 / ρ q.1) = q.2 / c i q.1
    have hq' : q.1 ∈ chart i := hq
    rw [hρc i q.1 hq']
    field_simp [hcnz i q.1 hq', htnz i q.1 hq']
  refine ⟨⟨e, hcont, hcont'⟩, fun p => rfl, fun x => ?_⟩
  show IsLinearMap ℝ (fun v : ℝ => ρ x * v)
  exact ⟨fun a b => mul_add _ _ _, fun a b => by simp only [smul_eq_mul]; ring⟩

/-! ## A generic construction of an isomorphism with the Möbius bundle -/

lemma mob_core (m : ℤ) (E : OnePoint ℝ → (Fin 2 → ℝ)) (hE : ∀ x : OnePoint ℝ, (x, E x) ∈ Mob)
    (F : Bool → OnePoint ℝ → (Fin 2 → ℝ)) (hF : ∀ i, ContinuousOn (F i) (chart i))
    (hEF : ∀ i x, x ∈ chart i → E x = trans m ((O m).indexAt x) i x • F i x)
    (coef : OnePoint ℝ × (Fin 2 → ℝ) → ℝ)
    (hcoef1 : ∀ q ∈ Mob, coef q • E q.1 = q.2) (hcoef2 : ∀ x (v : ℝ), coef (x, v • E x) = v)
    (L : Bool → OnePoint ℝ × (Fin 2 → ℝ) → ℝ)
    (hL : ∀ i, ContinuousOn (L i) (chart i ×ˢ Set.univ))
    (hLeq : ∀ i, ∀ q ∈ Mob, q.1 ∈ chart i →
      trans m ((O m).indexAt q.1) i q.1 * coef q = L i q) : IsMobius m := by
  have hmem : ∀ x (v : ℝ), (x, v • E x) ∈ Mob := fun x v => Submodule.smul_mem _ v (hE x)
  let e : (O m).TotalSpace ≃ Mob :=
    { toFun := fun p => ⟨(p.proj, val p • E p.proj), hmem _ _⟩
      invFun := fun q => ⟨q.1.1, coef q.1⟩
      left_inv := by
        intro p
        show (⟨p.proj, coef (p.proj, val p • E p.proj)⟩ : (O m).TotalSpace) = p
        rw [hcoef2]
        rfl
      right_inv := by
        rintro ⟨⟨x, w⟩, hq⟩
        apply Subtype.ext
        show (x, coef (x, w) • E x) = (x, w)
        rw [hcoef1 (x, w) hq] }
  have hcont : Continuous e := by
    apply Continuous.subtype_mk
    apply cont_out m (fun p => (p.proj, val p • E p.proj)) (fun i y => (y.1, y.2 • F i y.1))
    · intro i
      exact continuousOn_fst.prodMk (continuousOn_snd.smul
        ((hF i).comp continuousOn_fst (fun y hy => hy.1)))
    · intro i p hp
      show (p.proj, val p • E p.proj) =
        (((O m).localTriv i p).1, ((O m).localTriv i p).2 • F i ((O m).localTriv i p).1)
      rw [localTriv_fst, localTriv_snd, hEF i p.proj hp, smul_smul, mul_comm]
  have hcont' : Continuous e.symm := by
    apply cont_in m e.symm (continuous_fst.comp continuous_subtype_val)
    intro i
    have h1 : ContinuousOn (fun q : Mob => L i q.1) {q | q.1.1 ∈ chart i} :=
      (hL i).comp continuous_subtype_val.continuousOn (fun q hq => ⟨hq, Set.mem_univ _⟩)
    apply h1.congr
    intro q hq
    show trans m ((O m).indexAt q.1.1) i q.1.1 * coef q.1 = L i q.1
    exact hLeq i q.1 q.2 hq
  refine ⟨⟨e, hcont, hcont'⟩, fun p => rfl, fun x => ?_⟩
  show IsLinearMap ℝ (fun v : ℝ => v • E x)
  exact ⟨fun a b => add_smul a b (E x), fun a b => smul_assoc a b (E x)⟩

/-! ## Even degree: the trivialisation -/

/-- the rescaling used to trivialise O(2k) -/
noncomputable def rho (k : ℤ) (x : OnePoint ℝ) : ℝ := x.elim 1 (fun t => (1 + t ^ 2) ^ (-k))

/-- the same rescaling, read in the two charts -/
noncomputable def cw (k : ℤ) : Bool → OnePoint ℝ → ℝ
  | true, x => (1 + tc x ^ 2) ^ k
  | false, x => (1 + sc x ^ 2) ^ k

lemma continuousOn_cw (k : ℤ) (i : Bool) : ContinuousOn (cw k i) (chart i) := by
  cases i
  · exact (cont_pw k).comp_continuousOn continuousOn_sc
  · exact (cont_pw k).comp_continuousOn continuousOn_tc

lemma trivial_of_even (m : ℤ) (hm : Even m) : IsTrivial m := by
  obtain ⟨k, rfl⟩ := hm
  apply trivial_core (k + k) (rho k) (cw (-k)) (continuousOn_cw (-k))
  · intro i x hx
    cases i
    · induction x using OnePoint.rec with
      | infty =>
        rw [indexAt_infty, trans_self]
        simp [rho, cw, sc]
      | coe t =>
        have ht : t ≠ 0 := ne_zero_of_mem_chart_false hx
        rw [indexAt_coe, trans_tf]
        have h := base_id ht (-k)
        simp only [rho, cw, sc, OnePoint.elim_some]
        rw [neg_add, h]
    · induction x using OnePoint.rec with
      | infty => simp [chart] at hx
      | coe t =>
        rw [indexAt_coe, trans_self]
        simp [rho, cw, tc]
  · intro x
    induction x using OnePoint.rec with
    | infty => simp [rho]
    | coe t =>
      simp only [rho, OnePoint.elim_some]
      exact ne_of_gt (pw_pos _ _)

/-! ## Odd degree: the isomorphism with the Möbius bundle -/

lemma mem_Mob_infty (w : Fin 2 → ℝ) :
    ((OnePoint.infty, w) ∈ Mob) ↔ ∃ μ : ℝ, μ • ![(1 : ℝ), 0] = w := by
  simp [Mob, Projectivization.submodule_mk, Submodule.mem_span_singleton]

lemma mem_Mob_coe (t : ℝ) (w : Fin 2 → ℝ) :
    (((t : OnePoint ℝ), w) ∈ Mob) ↔ ∃ μ : ℝ, μ • ![t, 1] = w := by
  simp [Mob, Projectivization.submodule_mk, Submodule.mem_span_singleton]

lemma key_odd {t : ℝ} (ht : t ≠ 0) (j : ℤ) :
    t ^ (-(2 * j + 1)) * (1 + (t⁻¹) ^ 2) ^ (-(j + 1)) = t * (1 + t ^ 2) ^ (-(j + 1)) := by
  have h := base_id ht (-(j + 1))
  have h2 : t ^ (-(2 * j + 1)) = t * t ^ (-(j + 1) + -(j + 1)) := by
    rw [← zpow_one_add₀ ht]
    congr 1
    ring
  rw [h2, ← h]
  ring

lemma key_odd' {t : ℝ} (ht : t ≠ 0) (j : ℤ) :
    t ^ (-(2 * j + 1)) * (1 + t ^ 2) ^ (j + 1) = t * (1 + (t⁻¹) ^ 2) ^ (j + 1) := by
  rw [← base_id ht (j + 1)]
  have h2 : t ^ (-(2 * j + 1)) * t ^ (j + 1 + (j + 1)) = t := by
    rw [← zpow_add₀ ht]
    have : -(2 * j + 1) + (j + 1 + (j + 1)) = 1 := by ring
    rw [this, zpow_one]
  calc t ^ (-(2 * j + 1)) * ((1 + (t⁻¹) ^ 2) ^ (j + 1) * t ^ (j + 1 + (j + 1)))
      = (t ^ (-(2 * j + 1)) * t ^ (j + 1 + (j + 1))) * (1 + (t⁻¹) ^ 2) ^ (j + 1) := by ring
    _ = t * (1 + (t⁻¹) ^ 2) ^ (j + 1) := by rw [h2]

/-- the section of the Möbius bundle corresponding to the local frame -/
noncomputable def Ew (K : ℤ) (x : OnePoint ℝ) : Fin 2 → ℝ :=
  x.elim ![1, 0] (fun t => (1 + t ^ 2) ^ (-K) • ![t, 1])

/-- the same, read in the two charts -/
noncomputable def Fw (K : ℤ) : Bool → OnePoint ℝ → (Fin 2 → ℝ)
  | true, x => (1 + tc x ^ 2) ^ (-K) • ![tc x, 1]
  | false, x => (1 + sc x ^ 2) ^ (-K) • ![1, sc x]

/-- coordinate of a point of the Möbius bundle in the chart around its base point -/
noncomputable def coefw (K : ℤ) (q : OnePoint ℝ × (Fin 2 → ℝ)) : ℝ :=
  q.1.elim (q.2 0) (fun t => (1 + t ^ 2) ^ K * q.2 1)

/-- the coordinates in the two charts -/
noncomputable def Lw (K : ℤ) : Bool → OnePoint ℝ × (Fin 2 → ℝ) → ℝ
  | true, q => (1 + tc q.1 ^ 2) ^ K * q.2 1
  | false, q => (1 + sc q.1 ^ 2) ^ K * q.2 0

lemma continuousOn_vec {f : OnePoint ℝ → ℝ} {S : Set (OnePoint ℝ)} (hf : ContinuousOn f S)
    (a : ℝ) : ContinuousOn (fun x => ![f x, a]) S ∧ ContinuousOn (fun x => ![a, f x]) S := by
  constructor
  · refine continuousOn_pi.2 (fun j => ?_)
    fin_cases j
    · simpa using hf
    · simpa using continuousOn_const
  · refine continuousOn_pi.2 (fun j => ?_)
    fin_cases j
    · simpa using continuousOn_const
    · simpa using hf

lemma mobius_of_odd (m : ℤ) (hm : Odd m) : IsMobius m := by
  obtain ⟨j, rfl⟩ := hm
  apply mob_core (2 * j + 1) (Ew (j + 1)) _ (Fw (j + 1)) _ _ (coefw (j + 1)) _ _ (Lw (j + 1))
  · intro i
    cases i
    · exact ((cont_pw _).comp_continuousOn (continuousOn_sc.comp continuousOn_fst
        (fun y hy => hy.1))).mul ((continuous_apply 0).comp continuous_snd).continuousOn
    · exact ((cont_pw _).comp_continuousOn (continuousOn_tc.comp continuousOn_fst
        (fun y hy => hy.1))).mul ((continuous_apply 1).comp continuous_snd).continuousOn
  · rintro i ⟨x, w⟩ hq hx
    simp only at hx
    cases i
    · induction x using OnePoint.rec with
      | infty =>
        show trans (2 * j + 1) ((O (2 * j + 1)).indexAt OnePoint.infty) false OnePoint.infty *
          coefw (j + 1) (OnePoint.infty, w) = Lw (j + 1) false (OnePoint.infty, w)
        rw [indexAt_infty, trans_self]
        simp [coefw, Lw, sc]
      | coe t =>
        have ht : t ≠ 0 := ne_zero_of_mem_chart_false hx
        obtain ⟨μ, rfl⟩ := (mem_Mob_coe t w).1 hq
        show trans (2 * j + 1) ((O (2 * j + 1)).indexAt (t : OnePoint ℝ)) false (t : OnePoint ℝ) *
          coefw (j + 1) ((t : OnePoint ℝ), μ • ![t, 1]) = Lw (j + 1) false ((t : OnePoint ℝ), μ • ![t, 1])
        rw [indexAt_coe, trans_tf]
        simp only [coefw, Lw, sc, OnePoint.elim_some, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        have h := key_odd' ht j
        calc t ^ (-(2 * j + 1)) * ((1 + t ^ 2) ^ (j + 1) * μ)
            = (t ^ (-(2 * j + 1)) * (1 + t ^ 2) ^ (j + 1)) * μ := by ring
          _ = (t * (1 + (t⁻¹) ^ 2) ^ (j + 1)) * μ := by rw [h]
          _ = (1 + (t⁻¹) ^ 2) ^ (j + 1) * (μ * t) := by ring
    · induction x using OnePoint.rec with
      | infty => simp [chart] at hx
      | coe t =>
        show trans (2 * j + 1) ((O (2 * j + 1)).indexAt (t : OnePoint ℝ)) true (t : OnePoint ℝ) *
          coefw (j + 1) ((t : OnePoint ℝ), w) = Lw (j + 1) true ((t : OnePoint ℝ), w)
        rw [indexAt_coe, trans_self]
        simp [coefw, Lw, tc]
  · intro x
    induction x using OnePoint.rec with
    | infty => exact (mem_Mob_infty _).2 ⟨1, by simp [Ew]⟩
    | coe t => exact (mem_Mob_coe t _).2 ⟨(1 + t ^ 2) ^ (-(j + 1)), by simp [Ew]⟩
  · intro i
    cases i
    · exact ((cont_pw _).comp_continuousOn continuousOn_sc).smul
        (continuousOn_vec continuousOn_sc 1).2
    · exact ((cont_pw _).comp_continuousOn continuousOn_tc).smul
        (continuousOn_vec continuousOn_tc 1).1
  · intro i x hx
    cases i
    · induction x using OnePoint.rec with
      | infty =>
        rw [indexAt_infty, trans_self]
        simp [Ew, Fw, sc]
      | coe t =>
        have ht : t ≠ 0 := ne_zero_of_mem_chart_false hx
        rw [indexAt_coe, trans_tf]
        have h := key_odd ht j
        funext idx
        fin_cases idx
        · simp only [Ew, Fw, sc, OnePoint.elim_some, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Fin.zero_eta, mul_one]
          rw [h]
          ring
        · simp only [Ew, Fw, sc, OnePoint.elim_some, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one, mul_one]
          calc (1 + t ^ 2) ^ (-(j + 1))
              = (t * (1 + t ^ 2) ^ (-(j + 1))) * t⁻¹ := by field_simp
            _ = (t ^ (-(2 * j + 1)) * (1 + (t⁻¹) ^ 2) ^ (-(j + 1))) * t⁻¹ := by rw [h]
            _ = t ^ (-(2 * j + 1)) * ((1 + (t⁻¹) ^ 2) ^ (-(j + 1)) * t⁻¹) := by ring
    · induction x using OnePoint.rec with
      | infty => simp [chart] at hx
      | coe t =>
        rw [indexAt_coe, trans_self]
        simp [Ew, Fw, tc]
  · rintro ⟨x, w⟩ hq
    induction x using OnePoint.rec with
    | infty =>
      obtain ⟨μ, rfl⟩ := (mem_Mob_infty w).1 hq
      funext idx
      fin_cases idx <;> simp [coefw, Ew]
    | coe t =>
      obtain ⟨μ, rfl⟩ := (mem_Mob_coe t w).1 hq
      have hp : (1 + t ^ 2) ^ (j + 1) * (1 + t ^ 2) ^ (-(j + 1)) = 1 := by
        rw [zpow_neg, mul_inv_cancel₀ (ne_of_gt (pw_pos _ _))]
      funext idx
      fin_cases idx
      · simp only [coefw, Ew, OnePoint.elim_some, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, mul_one]
        calc (1 + t ^ 2) ^ (j + 1) * μ * ((1 + t ^ 2) ^ (-(j + 1)) * t)
            = ((1 + t ^ 2) ^ (j + 1) * (1 + t ^ 2) ^ (-(j + 1))) * (μ * t) := by ring
          _ = μ * t := by rw [hp, one_mul]
      · simp only [coefw, Ew, OnePoint.elim_some, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one, mul_one]
        calc (1 + t ^ 2) ^ (j + 1) * μ * (1 + t ^ 2) ^ (-(j + 1))
            = ((1 + t ^ 2) ^ (j + 1) * (1 + t ^ 2) ^ (-(j + 1))) * μ := by ring
          _ = μ := by rw [hp, one_mul]
  · intro x v
    induction x using OnePoint.rec with
    | infty => simp [coefw, Ew]
    | coe t =>
      have hp : (1 + t ^ 2) ^ (j + 1) * (1 + t ^ 2) ^ (-(j + 1)) = 1 := by
        rw [zpow_neg, mul_inv_cancel₀ (ne_of_gt (pw_pos _ _))]
      simp only [coefw, Ew, OnePoint.elim_some, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
      calc (1 + t ^ 2) ^ (j + 1) * (v * (1 + t ^ 2) ^ (-(j + 1)))
          = ((1 + t ^ 2) ^ (j + 1) * (1 + t ^ 2) ^ (-(j + 1))) * v := by ring
        _ = v := by rw [hp, one_mul]

/-! ## Transport of nonvanishing sections along isomorphisms -/

lemma triv_symm (m : ℤ) (Φ : (O m).TotalSpace ≃ₜ OnePoint ℝ × ℝ) (hΦ1 : ∀ p, (Φ p).1 = p.proj)
    (hΦ2 : ∀ x : OnePoint ℝ, IsLinearMap ℝ (fun v : ℝ => (Φ ⟨x, v⟩).2)) (x : OnePoint ℝ) :
    (Φ.symm (x, 1)).proj = x ∧ val (Φ.symm (x, 1)) ≠ 0 := by
  have hp : (Φ.symm (x, 1)).proj = x := by
    have h := hΦ1 (Φ.symm (x, 1))
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  refine ⟨hp, fun h0 => ?_⟩
  have h1 : Φ (Φ.symm (x, 1)) = (x, 1) := Φ.apply_symm_apply _
  generalize hq : Φ.symm (x, 1) = q at hp h0 h1
  obtain ⟨y, v⟩ := q
  have hy : y = x := hp
  subst hy
  have hv : v = 0 := h0
  subst hv
  have hz : (Φ ⟨y, 0⟩).2 = 0 := (hΦ2 y).map_zero
  rw [h1] at hz
  exact one_ne_zero hz

lemma mob_fwd (m : ℤ) (Φ : (O m).TotalSpace ≃ₜ Mob) (hΦ1 : ∀ p, (Φ p).1.1 = p.proj)
    (hΦ2 : ∀ x : OnePoint ℝ, IsLinearMap ℝ (fun v : ℝ => (Φ ⟨x, v⟩).1.2))
    (p : (O m).TotalSpace) (hp : val p ≠ 0) : (Φ p).1.2 ≠ 0 := by
  intro h0
  obtain ⟨x, v⟩ := p
  have hz : (Φ ⟨x, 0⟩).1.2 = 0 := (hΦ2 x).map_zero
  have hx1 : (Φ ⟨x, v⟩).1.1 = x := hΦ1 _
  have hx0 : (Φ ⟨x, 0⟩).1.1 = x := hΦ1 _
  have heq : Φ ⟨x, v⟩ = Φ ⟨x, 0⟩ :=
    Subtype.ext (Prod.ext (hx1.trans hx0.symm) (h0.trans hz.symm))
  exact hp (congrArg val (Φ.injective heq))

lemma mob_bwd (m : ℤ) (Φ : (O m).TotalSpace ≃ₜ Mob) (hΦ1 : ∀ p, (Φ p).1.1 = p.proj)
    (hΦ2 : ∀ x : OnePoint ℝ, IsLinearMap ℝ (fun v : ℝ => (Φ ⟨x, v⟩).1.2))
    (r : Mob) (hr : r.1.2 ≠ 0) : (Φ.symm r).proj = r.1.1 ∧ val (Φ.symm r) ≠ 0 := by
  have hp : (Φ.symm r).proj = r.1.1 := by
    have h := hΦ1 (Φ.symm r)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  refine ⟨hp, fun h0 => ?_⟩
  have h1 : Φ (Φ.symm r) = r := Φ.apply_symm_apply _
  generalize hq : Φ.symm r = q at hp h0 h1
  obtain ⟨y, v⟩ := q
  have hv : v = 0 := h0
  subst hv
  have hz : (Φ ⟨y, 0⟩).1.2 = 0 := (hΦ2 y).map_zero
  rw [h1] at hz
  exact hr hz

lemma not_trivial_of_odd (m : ℤ) (hm : Odd m) : ¬ IsTrivial m := by
  rintro ⟨Φ, hΦ1, hΦ2⟩
  exact no_section m hm (fun x => Φ.symm (x, 1))
    (Φ.symm.continuous.comp (continuous_id.prodMk continuous_const))
    (fun x => (triv_symm m Φ hΦ1 hΦ2 x).1) (fun x => (triv_symm m Φ hΦ1 hΦ2 x).2)

lemma not_mobius_of_even (m : ℤ) (hm : Even m) : ¬ IsMobius m := by
  rintro ⟨Φ, hΦ1, hΦ2⟩
  obtain ⟨T, hT1, hT2⟩ := trivial_of_even m hm
  have hodd : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := mobius_of_odd (-1) hodd
  have hnz : ∀ x, (Φ (T.symm (x, 1))).1.2 ≠ 0 := fun x =>
    mob_fwd m Φ hΦ1 hΦ2 _ (triv_symm m T hT1 hT2 x).2
  have hpr : ∀ x, (Φ (T.symm (x, 1))).1.1 = x := fun x => by
    rw [hΦ1]
    exact (triv_symm m T hT1 hT2 x).1
  apply no_section (-1) hodd (fun x => Ψ.symm (Φ (T.symm (x, 1))))
    (Ψ.symm.continuous.comp (Φ.continuous.comp
      (T.symm.continuous.comp (continuous_id.prodMk continuous_const))))
  · intro x
    rw [(mob_bwd (-1) Ψ hΨ1 hΨ2 _ (hnz x)).1]
    exact hpr x
  · intro x
    exact (mob_bwd (-1) Ψ hΨ1 hΨ2 _ (hnz x)).2

end Mo61516

theorem OMA.solution : type_of% @OMA.S_mo_61516.main := by
  intro m
  refine ⟨⟨fun h => ?_, fun h => Mo61516.trivial_of_even m h⟩,
    ⟨fun h => ?_, fun h => Mo61516.mobius_of_odd m h⟩⟩
  · by_contra hne
    exact Mo61516.not_trivial_of_odd m (Int.not_even_iff_odd.mp hne) h
  · by_contra hno
    exact Mo61516.not_mobius_of_even m (Int.not_odd_iff_even.mp hno) h
