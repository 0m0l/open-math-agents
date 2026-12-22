import OMAStatements.S_mo_252391

/-
Crux. For every M : Type u with TopologicalSpace M, ChartedSpace ℂ M,
T2Space M, and IsManifold realModel ∞ M, for every metric : SurfaceMetric M
and p : M, there exist f : Equiv.Perm M and
F : Equiv.Perm (TangentBundle realModel M) with f p ≠ p.
Both f and f.symm are smooth of order ∞ in realModel, and both F and
F.symm are smooth of order ∞ in realModel.tangent. For every q : M there
exists L_q : TangentSpace realModel q ≃ₗ[ℝ] TangentSpace realModel (f q)
such that for every v w : TangentSpace realModel q,
  F ⟨q, v⟩ = ⟨f q, L_q v⟩
  metric.inner (f q) (L_q v) (L_q w) = metric.inner q v w.

A radial twist gives f, and a smooth orthonormal frame gives F.
Python checked 12000 steps for composition, radius, inverse, support,
frame coordinates, and inner products.
-/

open OMA.S_mo_252391
open Set Bundle Function
open scoped Manifold ContDiff Topology

noncomputable section

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold realModel ∞ M]

-- Rotating by a function of radius gives an explicit inverse.
private def angle (c x : ℂ) (r : ℝ) : ℝ :=
  Real.pi * Real.smoothTransition (2 - 2 * Complex.normSq (x - c) / r ^ 2)

private def twist (c : ℂ) (r t : ℝ) (x : ℂ) : ℂ :=
  c + (x - c) * Complex.exp ((↑(t * angle c x r) : ℂ) * Complex.I)

private theorem twist_norm (c x : ℂ) (r t : ℝ) : ‖twist c r t x - c‖ = ‖x - c‖ := by
  rw [twist, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem twist_angle (c x : ℂ) (r t : ℝ) :
    angle c (twist c r t x) r = angle c x r := by
  simp only [angle, Complex.normSq_eq_norm_sq, twist_norm]

private theorem twist_comp (c x : ℂ) (r s t : ℝ) :
    twist c r s (twist c r t x) = twist c r (t + s) x := by
  change c + (twist c r t x - c) * Complex.exp ((↑(s * angle c (twist c r t x) r) : ℂ) *
    Complex.I) = c + (x - c) * Complex.exp ((↑((t + s) * angle c x r) : ℂ) * Complex.I)
  rw [twist_angle]
  simp only [twist, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

private theorem twist_zero (c x : ℂ) (r : ℝ) : twist c r 0 x = x := by
  simp [twist]

private def twistPerm (c : ℂ) (r t : ℝ) : Equiv.Perm ℂ where
  toFun := twist c r t
  invFun := twist c r (-t)
  left_inv x := by rw [twist_comp, add_neg_cancel, twist_zero]
  right_inv x := by rw [twist_comp, neg_add_cancel, twist_zero]

private theorem twist_fixed (c x : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (hx : r ≤ ‖x - c‖) : twist c r t x = x := by
  have hsq : r ^ 2 ≤ ‖x - c‖ ^ 2 := by gcongr
  have hb : 2 - 2 * Complex.normSq (x - c) / r ^ 2 ≤ 0 := by
    rw [Complex.normSq_eq_norm_sq, sub_nonpos, le_div_iff₀ (by positivity)]
    linarith
  simp [twist, angle, Real.smoothTransition.zero_of_nonpos hb]

private theorem twist_move (c x : ℂ) {r : ℝ} (hr : 0 < r)
    (hx : ‖x-c‖ ≤ r / 2) (hn : x ≠ c) : twist c r 1 x ≠ x := by
  have hsq : ‖x - c‖ ^ 2 ≤ (r / 2) ^ 2 := by gcongr
  have hb : 1 ≤ 2 - 2 * Complex.normSq (x - c) / r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith
  intro h
  have he : c + (x - c) * (-1) = x := by
    simpa [twist, angle, Real.smoothTransition.one_of_one_le hb, Complex.exp_pi_mul_I]
      using h
  apply hn
  linear_combination (-1 / 2 : ℂ) * he

private theorem twist_smooth (c : ℂ) (r t : ℝ) : ContDiff ℝ ∞ (twist c r t) := by
  have hc : ContDiff ℝ ∞ (fun x : ℂ => x - c) := contDiff_id.sub contDiff_const
  have hre : ContDiff ℝ ∞ (fun x : ℂ => (x - c).re) := Complex.reCLM.contDiff.comp hc
  have him : ContDiff ℝ ∞ (fun x : ℂ => (x - c).im) := Complex.imCLM.contDiff.comp hc
  have hn : ContDiff ℝ ∞ (fun x : ℂ => Complex.normSq (x - c)) := by
    simpa only [Complex.normSq_apply, pow_two] using
      (hre.mul hre).add (him.mul him)
  have ha : ContDiff ℝ ∞ (fun x => angle c x r) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul hn).div_const _)))
  have hb : ContDiff ℝ ∞ (fun x => (↑(t * angle c x r) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ha)).mul contDiff_const
  have he : ContDiff ℝ ∞ Complex.exp := ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ)
  have hmul : ContDiff ℝ ∞
      (fun x => (x - c) * Complex.exp ((↑(t * angle c x r) : ℂ) * Complex.I)) :=
    hc.mul (he.comp hb)
  exact contDiff_const.add hmul

private theorem chart_move [T2Space M] (p : M) :
    ∃ (f : Equiv.Perm M) (K : Set M),
      IsClosed K ∧ K ⊆ (chartAt ℂ p).source ∧
      (∀ x, f x ∈ (chartAt ℂ p).source ↔ x ∈ (chartAt ℂ p).source) ∧
      (∀ x ∉ K, f x = x) ∧
      ContMDiff realModel realModel ∞ f ∧ ContMDiff realModel realModel ∞ f.symm ∧
      f p ≠ p := by
  classical
  let e := chartAt ℂ p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let c := e p + (↑(r / 2) : ℂ)
  have hc : dist c (e p) = r / 2 := by
    rw [dist_eq_norm, show c - e p = (↑(r / 2) : ℂ) by simp [c], Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  let D := Metric.closedBall c r
  have hD : D ⊆ e.target :=
    (Metric.closedBall_subset_ball' (by rw [hc]; dsimp [r]; linarith)).trans hεsub
  have hpres (t : ℝ) (z : ℂ) : twist c r t z ∈ D ↔ z ∈ D := by
    simp only [D, Metric.mem_closedBall, dist_eq_norm, twist_norm]
  have hfix (t : ℝ) (z : ℂ) (hz : z ∉ D) : twist c r t z = z := by
    apply twist_fixed c z hr
    exact le_of_lt (lt_of_not_ge (by simpa [D, Metric.mem_closedBall, dist_eq_norm] using hz))
  have htarget (t : ℝ) (z : ℂ) : twist c r t z ∈ e.target ↔ z ∈ e.target := by
    by_cases hz : z ∈ D
    · exact iff_of_true (hD ((hpres t z).2 hz)) (hD hz)
    · rw [hfix t z hz]
  let K : Set M := e.symm '' D
  have hKe : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hD hz)
  have hK : IsClosed K :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hD)).isClosed
  let q (t : ℝ) : Equiv.Perm e.source :=
    e.toPartialEquiv.toEquiv.symm.permCongrHom
      ((twistPerm c r t).subtypePerm (htarget t))
  let f (t : ℝ) : Equiv.Perm M := Equiv.Perm.ofSubtype (q t)
  have hf_eq (t : ℝ) (x : M) (hx : x ∈ e.source) :
      f t x = e.symm (twist c r t (e x)) := by
    rw [Equiv.Perm.ofSubtype_apply_of_mem (q t) hx]
    rfl
  have hf_inv (t : ℝ) : (f t)⁻¹ = f (-t) := by
    change (Equiv.Perm.ofSubtype (q t))⁻¹ = Equiv.Perm.ofSubtype (q (-t))
    rw [← map_inv]
    congr 1
    dsimp only [q]
    rw [← map_inv]
    congr 1
    ext z
    rfl
  have hf_fixed (t : ℝ) (x : M) (hx : x ∉ K) : f t x = x := by
    by_cases hs : x ∈ e.source
    · have hnot : e x ∉ D := fun hz => hx ⟨e x, hz, e.left_inv hs⟩
      rw [hf_eq t x hs, hfix t _ hnot, e.left_inv hs]
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem (q t) hs
  have hf_smooth (t : ℝ) : ContMDiff realModel realModel ∞ (f t) := by
    have htw : ContMDiff realModel realModel ∞ (twist c r t) :=
      (twist_smooth c r t).contMDiff
    have hmap : MapsTo (twist c r t ∘ e) e.source e.target :=
      fun x hx => (htarget t _).2 (e.map_source hx)
    have hs : ContMDiffOn realModel realModel ∞ (f t) e.source := by
      apply ((contMDiffOn_chart_symm (I := realModel) (x := p)).comp
        (htw.comp_contMDiffOn (contMDiffOn_chart (I := realModel) (x := p))) hmap).congr
      exact hf_eq t
    intro x
    by_cases hx : x ∈ e.source
    · exact hs.contMDiffAt (e.open_source.mem_nhds hx)
    · have hxK : x ∈ Kᶜ := fun hk => hx (hKe hk)
      apply ContMDiffAt.congr_of_eventuallyEq (f := id) contMDiffAt_id
      exact Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) (hf_fixed t)
  have hf_move : f 1 p ≠ p := by
    intro h
    have hpt : twist c r 1 (e p) = e p := by
      have ht := (htarget 1 (e p)).2 (e.map_source hp)
      rw [hf_eq 1 p hp] at h
      simpa only [e.right_inv ht] using congrArg e h
    apply twist_move c (e p) hr _ _ hpt
    · rw [← dist_eq_norm, dist_comm, hc]
    · intro hpc
      have hz : dist c (e p) = 0 := by rw [← hpc, dist_self]
      rw [hc] at hz
      linarith
  refine ⟨f 1, K, hK, hKe, Equiv.Perm.ofSubtype_apply_mem_iff_mem (q 1),
    hf_fixed 1, hf_smooth 1, ?_, hf_move⟩
  change ContMDiff realModel realModel ∞ ((f 1)⁻¹ : Equiv.Perm M)
  rw [hf_inv]
  exact hf_smooth (-1)

-- Triangular factorization of the metric in a tangent trivialization.
private def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

private theorem complex_decomp (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  apply Complex.ext <;> simp [Complex.smul_re, Complex.smul_im]

private theorem gram_formula (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ)
    (hB : B Complex.I 1 = B 1 Complex.I) (z w : ℂ) :
    B z w = B 1 1 * z.re * w.re + B 1 Complex.I * (z.re * w.im + z.im * w.re) +
      B Complex.I Complex.I * z.im * w.im := by
  calc
    B z w = B (z.re • (1 : ℂ) + z.im • Complex.I)
      (w.re • (1 : ℂ) + w.im • Complex.I) :=
        congrArg₂ (fun v u => B v u) (complex_decomp z) (complex_decomp w)
    _ = _ :=
      by simp only [map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hB]
         ring

private theorem gram_pos (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ)
    (hB : B Complex.I 1 = B 1 Complex.I)
    (h : ∀ z : ℂ, z ≠ 0 → 0 < B z z) :
    0 < B Complex.I Complex.I - (B 1 Complex.I) ^ 2 / B 1 1 := by
  let z : ℂ := ⟨-(B 1 Complex.I) / B 1 1, 1⟩
  have hn : z ≠ 0 := by
    intro hz
    have := congrArg Complex.im hz
    norm_num [z] at this
  have hp := h z hn
  rwa [gram_formula B hB, show B 1 1 * z.re * z.re +
      B 1 Complex.I * (z.re * z.im + z.im * z.re) + B Complex.I Complex.I * z.im * z.im =
      B Complex.I Complex.I - (B 1 Complex.I) ^ 2 / B 1 1 by
    change _ * (_ / _) * (_ / _) + _ * ((_ / _) * 1 + 1 * (_ / _)) + _ * 1 * 1 = _
    field_simp [(h 1 one_ne_zero).ne']
    <;> ring] at hp

private def triangular (a b d : ℝ) (z : ℂ) : ℂ :=
  ⟨a * z.re + b * z.im, d * z.im⟩

private def triangularInv (a b d : ℝ) (z : ℂ) : ℂ :=
  ⟨(z.re - b * (z.im / d)) / a, z.im / d⟩

private def triangularEquiv (a b d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) : ℂ ≃ₗ[ℝ] ℂ where
  toFun := triangular a b d
  invFun := triangularInv a b d
  left_inv z := by
    apply Complex.ext <;> simp [triangular, triangularInv] <;>
      field_simp [ha, hd] <;> ring
  right_inv z := by
    apply Complex.ext <;> simp [triangular, triangularInv] <;>
      field_simp [ha, hd] <;> ring
  map_add' z w := by
    apply Complex.ext <;> simp [triangular] <;> ring
  map_smul' c z := by
    apply Complex.ext <;> simp [triangular, Complex.smul_re, Complex.smul_im] <;> ring

private theorem triangular_gram (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ)
    (hB : B Complex.I 1 = B 1 Complex.I)
    (a b d : ℝ) (ha : a ^ 2 = B 1 1) (hb : a * b = B 1 Complex.I)
    (hd : b ^ 2 + d ^ 2 = B Complex.I Complex.I) (z w : ℂ) :
    B z w = dot (triangular a b d z) (triangular a b d w) := by
  rw [gram_formula B hB, ← ha, ← hb, ← hd]
  unfold dot triangular
  ring

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold realModel ∞ M]

private abbrev TS (M : Type u) [TopologicalSpace M] [ChartedSpace ℂ M] :=
  (TangentSpace realModel : M → Type)

private abbrev TB (M : Type u) [TopologicalSpace M] [ChartedSpace ℂ M] :=
  TangentBundle realModel M

private theorem smooth_const_section (e : Trivialization ℂ (π ℂ (TS M)))
    [MemTrivializationAtlas e] (v : ℂ) :
    ContMDiffOn realModel realModel.tangent ∞
      (fun p => (⟨p, e.symmL ℝ p v⟩ : TB M)) e.baseSet := by
  apply (e.contMDiffOn_iff ?_).2
  · refine ⟨contMDiffOn_id, (contMDiffOn_const (c := v)).congr ?_⟩
    intro p hp
    rw [e.symmL_apply hp, e.apply_mk_symm hp]
  · intro p hp
    exact e.mem_source.mpr hp

private def localGram (metric : SurfaceMetric M)
    (e : Trivialization ℂ (π ℂ (TS M))) [e.IsLinear ℝ] (p : M) :
    ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => metric.inner p (e.symmL ℝ p v) (e.symmL ℝ p w))
    (by intros; simp only [map_add, ContinuousLinearMap.add_apply])
    (by intros; simp only [map_smul, RingHom.id_apply, ContinuousLinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul, RingHom.id_apply])

private theorem localGram_smooth (metric : SurfaceMetric M)
    (e : Trivialization ℂ (π ℂ (TS M))) [MemTrivializationAtlas e]
    (v w : ℂ) : ContMDiffOn realModel 𝓘(ℝ) ∞ (fun p => localGram metric e p v w) e.baseSet := by
  letI : RiemannianBundle (TS M) := ⟨metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle realModel ∞ ℂ (TS M) := inferInstance
  change ContMDiffOn realModel 𝓘(ℝ) ∞
    (fun p => @inner ℝ _ _ (e.symmL ℝ p v) (e.symmL ℝ p w)) e.baseSet
  exact (smooth_const_section e v).inner_bundle (smooth_const_section e w)

private structure SmoothMetricFrame (metric : SurfaceMetric M) (U : Set M) where
  forward : TB M → ℂ
  backward : M × ℂ → TB M
  smooth_forward : ContMDiffOn realModel.tangent realModel ∞ forward {z | z.proj ∈ U}
  smooth_backward : ContMDiffOn (realModel.prod realModel) realModel.tangent ∞
    backward (U ×ˢ univ)
  coord (p : M) (hp : p ∈ U) : TS M p ≃ₗ[ℝ] ℂ
  forward_apply (p : M) (hp : p ∈ U) (v : TS M p) : forward ⟨p, v⟩ = coord p hp v
  backward_apply (p : M) (hp : p ∈ U) (v : ℂ) : backward (p, v) = ⟨p, (coord p hp).symm v⟩
  gram (p : M) (hp : p ∈ U) (v w : TS M p) :
    metric.inner p v w = dot (coord p hp v) (coord p hp w)

private theorem triangular_smooth {U : Set M} {a b d : M → ℝ}
    (ha : ContMDiffOn realModel 𝓘(ℝ) ∞ a U) (hb : ContMDiffOn realModel 𝓘(ℝ) ∞ b U)
    (hd : ContMDiffOn realModel 𝓘(ℝ) ∞ d U) :
    ContMDiffOn (realModel.prod realModel) realModel ∞
      (fun z : M × ℂ => triangular (a z.1) (b z.1) (d z.1) z.2) (U ×ˢ univ) := by
  have hfst : MapsTo (Prod.fst : M × ℂ → M) (U ×ˢ univ) U := fun _ hx => hx.1
  have hre : ContMDiffOn (realModel.prod realModel) 𝓘(ℝ) ∞
      (fun z : M × ℂ => z.2.re) (U ×ˢ univ) :=
    Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_snd
  have him : ContMDiffOn (realModel.prod realModel) 𝓘(ℝ) ∞
      (fun z : M × ℂ => z.2.im) (U ×ˢ univ) :=
    Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_snd
  have h₁ := ((ha.comp contMDiffOn_fst hfst).mul hre).add ((hb.comp contMDiffOn_fst hfst).mul him)
  have h₂ := (hd.comp contMDiffOn_fst hfst).mul him
  exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp_contMDiffOn (h₁.prodMk_space h₂)

private theorem triangularInv_smooth {U : Set M} {a b d : M → ℝ}
    (ha : ContMDiffOn realModel 𝓘(ℝ) ∞ a U) (hb : ContMDiffOn realModel 𝓘(ℝ) ∞ b U)
    (hd : ContMDiffOn realModel 𝓘(ℝ) ∞ d U)
    (ha' : ∀ x ∈ U, a x ≠ 0) (hd' : ∀ x ∈ U, d x ≠ 0) :
    ContMDiffOn (realModel.prod realModel) realModel ∞
      (fun z : M × ℂ => triangularInv (a z.1) (b z.1) (d z.1) z.2) (U ×ˢ univ) := by
  have hfst : MapsTo (Prod.fst : M × ℂ → M) (U ×ˢ univ) U := fun _ hx => hx.1
  have hre : ContMDiffOn (realModel.prod realModel) 𝓘(ℝ) ∞
      (fun z : M × ℂ => z.2.re) (U ×ˢ univ) :=
    Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_snd
  have him : ContMDiffOn (realModel.prod realModel) 𝓘(ℝ) ∞
      (fun z : M × ℂ => z.2.im) (U ×ˢ univ) :=
    Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_snd
  have h₂ := him.div₀ (hd.comp contMDiffOn_fst hfst) fun x hx => hd' x.1 hx.1
  have h₁ := (hre.sub ((hb.comp contMDiffOn_fst hfst).mul h₂)).div₀
    (ha.comp contMDiffOn_fst hfst) fun x hx => ha' x.1 hx.1
  exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp_contMDiffOn (h₁.prodMk_space h₂)

private theorem smooth_sqrt {U : Set M} {f : M → ℝ}
    (hf : ContMDiffOn realModel 𝓘(ℝ) ∞ f U) (hp : ∀ x ∈ U, 0 < f x) :
    ContMDiffOn realModel 𝓘(ℝ) ∞ (fun x => Real.sqrt (f x)) U :=
  fun x hx => ((Real.contDiffAt_sqrt (hp x hx).ne').contMDiffAt).comp_contMDiffWithinAt x (hf x hx)

private def smoothMetricFrame (metric : SurfaceMetric M)
    (e : Trivialization ℂ (π ℂ (TS M))) [MemTrivializationAtlas e] :
    SmoothMetricFrame metric e.baseSet := by
  let B := localGram metric e
  let A (p : M) := B p 1 1
  let C (p : M) := B p 1 Complex.I
  let D (p : M) := B p Complex.I Complex.I
  let a (p : M) := Real.sqrt (A p)
  let b (p : M) := C p / a p
  let d (p : M) := Real.sqrt (D p - b p ^ 2)
  have hsymm (p : M) : B p Complex.I 1 = B p 1 Complex.I :=
    metric.symm p _ _
  have hpos (p : M) (hp : p ∈ e.baseSet) (z : ℂ) (hz : z ≠ 0) : 0 < B p z z := by
    apply metric.pos
    rw [e.symmL_apply hp, ← e.linearEquivAt_symm_apply (R := ℝ) p hp]
    intro hz'
    apply hz
    apply (e.linearEquivAt ℝ p hp).symm.injective
    rw [map_zero]
    exact hz'
  have hA (p : M) (hp : p ∈ e.baseSet) : 0 < A p := hpos p hp 1 one_ne_zero
  have ha (p : M) (hp : p ∈ e.baseSet) : 0 < a p := Real.sqrt_pos.2 (hA p hp)
  have ha2 (p : M) (hp : p ∈ e.baseSet) : a p ^ 2 = A p := Real.sq_sqrt (hA p hp).le
  have hab (p : M) (hp : p ∈ e.baseSet) : a p * b p = C p := by
    dsimp only [b]
    field_simp [(ha p hp).ne']
  have hD (p : M) (hp : p ∈ e.baseSet) : 0 < D p - b p ^ 2 := by
    change 0 < D p - (C p / a p) ^ 2
    rw [div_pow, ha2 p hp]
    exact gram_pos (B p) (hsymm p) (fun z hz => hpos p hp z hz)
  have hd (p : M) (hp : p ∈ e.baseSet) : 0 < d p := Real.sqrt_pos.2 (hD p hp)
  have hd2 (p : M) (hp : p ∈ e.baseSet) : b p ^ 2 + d p ^ 2 = D p := by
    change b p ^ 2 + Real.sqrt (D p - b p ^ 2) ^ 2 = D p
    rw [Real.sq_sqrt (hD p hp).le]
    ring
  have has : ContMDiffOn realModel 𝓘(ℝ) ∞ a e.baseSet :=
    smooth_sqrt (localGram_smooth metric e 1 1) hA
  have hbs : ContMDiffOn realModel 𝓘(ℝ) ∞ b e.baseSet :=
    (localGram_smooth metric e 1 Complex.I).div₀ has fun p hp => (ha p hp).ne'
  have hds : ContMDiffOn realModel 𝓘(ℝ) ∞ d e.baseSet :=
    smooth_sqrt ((localGram_smooth metric e Complex.I Complex.I).sub (hbs.pow 2)) hD
  let L (p : M) (hp : p ∈ e.baseSet) :=
    (e.linearEquivAt ℝ p hp).trans (triangularEquiv (a p) (b p) (d p) (ha p hp).ne' (hd p hp).ne')
  refine {
    forward := fun z => triangular (a (e z).1) (b (e z).1) (d (e z).1) (e z).2
    backward := fun z => e.toOpenPartialHomeomorph.symm
      (z.1, triangularInv (a z.1) (b z.1) (d z.1) z.2)
    smooth_forward := ?_
    smooth_backward := ?_
    coord := L
    forward_apply := ?_
    backward_apply := ?_
    gram := ?_ }
  · have he : ContMDiffOn realModel.tangent (realModel.prod realModel) ∞
        (e : TB M → M × ℂ) {z | z.proj ∈ e.baseSet} :=
      (e.contMDiffOn (IB := realModel) (n := ∞)).mono (fun _ hz => e.mem_source.2 hz)
    refine (triangular_smooth has hbs hds).comp he ?_
    intro z hz
    change e z ∈ e.baseSet ×ˢ (univ : Set ℂ)
    exact ⟨by rw [e.coe_fst' hz]; exact hz, mem_univ _⟩
  · apply (e.contMDiffOn_symm (IB := realModel) (n := ∞)).comp
    · exact contMDiffOn_fst.prodMk (triangularInv_smooth has hbs hds
        (fun p hp => (ha p hp).ne') (fun p hp => (hd p hp).ne'))
    · intro z hz
      rw [e.target_eq]
      exact ⟨hz.1, mem_univ _⟩
  · intro p hp v
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ p hp]
    rfl
  · intro p hp v
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) p hp]
    rfl
  · intro p hp v w
    have hundo (z : TS M p) : e.symmL ℝ p (e.linearEquivAt ℝ p hp z) = z := by
      rw [e.symmL_apply hp, ← e.linearEquivAt_symm_apply (R := ℝ) p hp, LinearEquiv.symm_apply_apply]
    have hh := triangular_gram (B p) (hsymm p) (a p) (b p) (d p)
      (ha2 p hp) (hab p hp) (hd2 p hp) (e.linearEquivAt ℝ p hp v) (e.linearEquivAt ℝ p hp w)
    change metric.inner p v w =
      dot (triangular (a p) (b p) (d p) (e.linearEquivAt ℝ p hp v))
        (triangular (a p) (b p) (d p) (e.linearEquivAt ℝ p hp w))
    simpa only [B, localGram, LinearMap.mk₂_apply, hundo] using hh

private abbrev SurfacePerm (M : Type u) [TopologicalSpace M] [ChartedSpace ℂ M] :=
  Equiv.Perm M × Equiv.Perm (TangentBundle realModel M)

private structure IsOrthogonal (metric : SurfaceMetric M) (a : SurfacePerm M) : Prop where
  smooth_base : ContMDiff realModel realModel ∞ a.1
  smooth_total : ContMDiff realModel.tangent realModel.tangent ∞ a.2
  exists_fiber (p : M) :
    ∃ e : TangentSpace realModel p ≃ₗ[ℝ] TangentSpace realModel (a.1 p),
      (∀ v, a.2 ⟨p, v⟩ = ⟨a.1 p, e v⟩) ∧
      ∀ v w, metric.inner (a.1 p) (e v) (e w) = metric.inner p v w

private theorem isOrthogonal_one (metric : SurfaceMetric M) :
    IsOrthogonal metric 1 :=
  ⟨contMDiff_id, contMDiff_id, fun _ => ⟨LinearEquiv.refl ℝ _, fun _ => rfl, fun _ _ => rfl⟩⟩

private theorem isOrthogonal_mul {metric : SurfaceMetric M} {a b : SurfacePerm M}
    (ha : IsOrthogonal metric a) (hb : IsOrthogonal metric b) :
    IsOrthogonal metric (a * b) := by
  refine ⟨ha.smooth_base.comp hb.smooth_base, ha.smooth_total.comp hb.smooth_total, ?_⟩
  intro p
  obtain ⟨e, he, he'⟩ := hb.exists_fiber p
  obtain ⟨f, hf, hf'⟩ := ha.exists_fiber (b.1 p)
  refine ⟨e.trans f, ?_, ?_⟩
  · intro v
    change a.2 (b.2 ⟨p, v⟩) = ⟨a.1 (b.1 p), f (e v)⟩
    rw [he, hf]
  · intro v w
    exact (hf' (e v) (e w)).trans (he' v w)

private def orthogonalSubgroup (metric : SurfaceMetric M) : Subgroup (SurfacePerm M) where
  carrier := {a | IsOrthogonal metric a ∧ IsOrthogonal metric a⁻¹}
  one_mem' := ⟨isOrthogonal_one metric, isOrthogonal_one metric⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨isOrthogonal_mul ha hb, mul_inv_rev a b ▸ isOrthogonal_mul hb' ha'⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', inv_inv a ▸ ha⟩

private def orthogonalAction (metric : SurfaceMetric M) :
    OrthogonalTangentAction M metric (orthogonalSubgroup metric × Multiplicative ℤ) where
  base := (MonoidHom.fst _ _).comp ((orthogonalSubgroup metric).subtype.comp (MonoidHom.fst _ _))
  total := (MonoidHom.snd _ _).comp ((orthogonalSubgroup metric).subtype.comp (MonoidHom.fst _ _))
  fiber a p := (a.1.property.1.exists_fiber p).choose
  total_apply a z := (a.1.property.1.exists_fiber z.1).choose_spec.1 z.2
  smooth_base a := a.1.property.1.smooth_base
  smooth_total a := a.1.property.1.smooth_total
  preserves_inner a p := (a.1.property.1.exists_fiber p).choose_spec.2

-- Conjugate the product permutation by the orthonormal frame and extend it by identity.
private def frameEquiv {metric : SurfaceMetric M} {U : Set M}
    (frame : SmoothMetricFrame metric U) :
    {z : TB M // z.proj ∈ U} ≃ U × ℂ where
  toFun z := (⟨z.1.proj, z.2⟩, frame.coord z.1.proj z.2 z.1.2)
  invFun z := ⟨⟨z.1.1, (frame.coord z.1.1 z.1.2).symm z.2⟩, z.1.2⟩
  left_inv := by rintro ⟨⟨p, v⟩, hp⟩; simp
  right_inv := by rintro ⟨⟨p, hp⟩, v⟩; simp

private def liftPerm {metric : SurfaceMetric M} {U : Set M}
    (frame : SmoothMetricFrame metric U) (f : Equiv.Perm M)
    (hf : ∀ x, f x ∈ U ↔ x ∈ U) : Equiv.Perm (TB M) := by
  classical
  exact Equiv.Perm.ofSubtype ((frameEquiv frame).symm.permCongrHom
    (Equiv.prodCongr (f.subtypePerm hf) (Equiv.refl ℂ)))

private theorem liftPerm_apply {metric : SurfaceMetric M} {U : Set M}
    (frame : SmoothMetricFrame metric U) (f : Equiv.Perm M)
    (hf : ∀ x, f x ∈ U ↔ x ∈ U) (z : TB M) (hz : z.proj ∈ U) :
    liftPerm frame f hf z = frame.backward (f z.proj, frame.forward z) := by
  classical
  rcases z with ⟨p, v⟩
  change p ∈ U at hz
  have hz' : (⟨p, v⟩ : TB M).proj ∈ U := hz
  unfold liftPerm
  rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun z : TB M => z.proj ∈ U)
    (a := (⟨p, v⟩ : TB M)) _ hz']
  change _ = frame.backward (f p, frame.forward ⟨p, v⟩)
  rw [frame.forward_apply p hz, frame.backward_apply (f p) ((hf p).2 hz)]
  rfl

private theorem liftPerm_fixed_outside {metric : SurfaceMetric M} {U : Set M}
    (frame : SmoothMetricFrame metric U) (f : Equiv.Perm M)
    (hf : ∀ x, f x ∈ U ↔ x ∈ U) (z : TB M) (hz : z.proj ∉ U) :
    liftPerm frame f hf z = z := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hz

private theorem liftPerm_fixed {metric : SurfaceMetric M} {U : Set M}
    (frame : SmoothMetricFrame metric U) (f : Equiv.Perm M)
    (hf : ∀ x, f x ∈ U ↔ x ∈ U) (z : TB M) (hz : f z.proj = z.proj) :
    liftPerm frame f hf z = z := by
  by_cases hx : z.proj ∈ U
  · rw [liftPerm_apply frame f hf z hx, hz]
    rcases z with ⟨p, v⟩
    rw [frame.forward_apply p hx, frame.backward_apply p hx, LinearEquiv.symm_apply_apply]
  · exact liftPerm_fixed_outside frame f hf z hx

private theorem symm_preserves_set {U : Set M} (f : Equiv.Perm M)
    (hf : ∀ x, f x ∈ U ↔ x ∈ U) (x : M) : f.symm x ∈ U ↔ x ∈ U := by
  simpa only [Equiv.apply_symm_apply] using (hf (f.symm x)).symm

private theorem liftPerm_inv {metric : SurfaceMetric M} {U : Set M}
    (frame : SmoothMetricFrame metric U) (f : Equiv.Perm M) (hf : ∀ x, f x ∈ U ↔ x ∈ U) :
    (liftPerm frame f hf)⁻¹ = liftPerm frame f.symm (symm_preserves_set f hf) := by
  classical
  unfold liftPerm
  rw [← map_inv, ← map_inv]
  rfl

private theorem orthogonal_lift {metric : SurfaceMetric M} {U K : Set M}
    (frame : SmoothMetricFrame metric U) (f : Equiv.Perm M)
    (hf : ∀ x, f x ∈ U ↔ x ∈ U) (hfs : ContMDiff realModel realModel ∞ f)
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (hfix : ∀ x ∉ K, f x = x) :
    IsOrthogonal metric (f, liftPerm frame f hf) := by
  let P : TB M → M := fun z => z.proj
  have hP : ContMDiff realModel.tangent realModel ∞ P := contMDiff_proj (TS M)
  have hTU : IsOpen (P ⁻¹' U) := hU.preimage hP.continuous
  have hTK : IsClosed (P ⁻¹' K) := hK.preimage hP.continuous
  have hfsU : ContMDiffOn realModel.tangent realModel.tangent ∞
      (liftPerm frame f hf) (P ⁻¹' U) := by
    have hs : ContMDiffOn realModel.tangent (realModel.prod realModel) ∞
        (fun z : TB M => (f z.proj, frame.forward z)) (P ⁻¹' U) :=
      ((hfs.comp hP).contMDiffOn).prodMk frame.smooth_forward
    have hm : MapsTo (fun z : TB M => (f z.proj, frame.forward z))
        (P ⁻¹' U) (U ×ˢ univ) := fun z hz => ⟨(hf z.proj).2 hz, trivial⟩
    exact (frame.smooth_backward.comp hs hm).congr (fun z hz => liftPerm_apply frame f hf z hz)
  refine ⟨hfs, ?_, ?_⟩
  · intro z
    by_cases hz : z.proj ∈ U
    · exact hfsU.contMDiffAt (hTU.mem_nhds hz)
    · have hzK : z ∈ (P ⁻¹' K)ᶜ := fun hzK => hz (hKU hzK)
      apply ContMDiffAt.congr_of_eventuallyEq (f := id) contMDiffAt_id
      exact Filter.eventually_of_mem (hTK.isOpen_compl.mem_nhds hzK)
        (fun w hw => liftPerm_fixed frame f hf w (hfix w.proj hw))
  · intro p
    change ∃ e : TS M p ≃ₗ[ℝ] TS M (f p),
      (∀ v, liftPerm frame f hf ⟨p, v⟩ = ⟨f p,e v⟩) ∧
      ∀ v w, metric.inner (f p) (e v) (e w) = metric.inner p v w
    by_cases hp : p ∈ U
    · have hp' := (hf p).2 hp
      let e := (frame.coord p hp).trans (frame.coord (f p) hp').symm
      refine ⟨e, ?_, ?_⟩
      · intro v
        rw [liftPerm_apply frame f hf ⟨p, v⟩ hp]
        change frame.backward (f p, frame.forward ⟨p, v⟩) = _
        rw [frame.forward_apply p hp, frame.backward_apply (f p) hp']
        rfl
      · intro v w
        rw [frame.gram (f p) hp', frame.gram p hp]
        simp [e]
    · have hfp := hfix p (fun hpK => hp (hKU hpK))
      refine ⟨LinearEquiv.refl ℝ ℂ, ?_, ?_⟩
      · intro v
        rw [liftPerm_fixed_outside frame f hf ⟨p, v⟩ hp]
        change (⟨p, v⟩ : TB M) = ⟨f p,v⟩
        rw [hfp]
      · intro v w
        change metric.inner (f p) v w = metric.inner p v w
        rw [hfp]

private theorem localOrthogonal [T2Space M] (metric : SurfaceMetric M) (p : M) :
    ∃ a : SurfacePerm M, IsOrthogonal metric a ∧ IsOrthogonal metric a⁻¹ ∧ a.1 p ≠ p := by
  obtain ⟨f, K, hK, hKU, hf, hfix, hfs, hfi, hmove⟩ := chart_move p
  let e := trivializationAt ℂ (TS M) p
  have he : e.baseSet = (chartAt ℂ p).source := rfl
  rw [← he] at hKU hf
  let frame := smoothMetricFrame metric e
  let F := liftPerm frame f hf
  refine ⟨(f, F), orthogonal_lift frame f hf hfs e.open_baseSet hK hKU hfix, ?_, hmove⟩
  have hfix' (x : M) (hx : x ∉ K) : f.symm x = x := by
    calc
      f.symm x = f.symm (f x) := congrArg f.symm (hfix x hx).symm
      _ = x := f.symm_apply_apply x
  change IsOrthogonal metric (f.symm, F⁻¹)
  rw [show F⁻¹ = liftPerm frame f.symm (symm_preserves_set f hf) from liftPerm_inv frame f hf]
  exact orthogonal_lift frame f.symm (symm_preserves_set f hf) hfi e.open_baseSet hK hKU hfix'

theorem OMA.solution : type_of% @OMA.S_mo_252391.main := by
  intro M _ _ _ _ _ _ _ _ g hg genus metric
  refine ⟨orthogonalSubgroup metric × Multiplicative ℤ, inferInstance, inferInstance,
    orthogonalAction metric, ?_⟩
  intro p
  obtain ⟨a, ha, ha', hp⟩ := localOrthogonal metric p
  exact ⟨(⟨a, ha, ha'⟩, 1), hp⟩
