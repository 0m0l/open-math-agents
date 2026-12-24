import OMAStatements.S_mo_135713

/-
Crux: For every L : PeriodPair, if L.g₂ and L.g₃ are algebraic over ℚ,
then for every n : ℕ with 0 < n and every t : ℂ with t ∉ L.lattice and
(n : ℂ) * t ∈ L.lattice, L.weierstrassP t is algebraic over ℚ.
This is the algebraicity of the x-coordinates of torsion on the uniformized curve.
-/

open OMA.S_mo_135713
open Filter
open scoped Topology Nat nonZeroDivisors

noncomputable section

private lemma mero_identity {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    {x : ℂ} (h : f =ᶠ[𝓝[≠] x] g) (t : ℂ) :
    f =ᶠ[𝓝[≠] t] g := by
  have hm : MeromorphicOn (fun z ↦ f z - g z) Set.univ :=
    fun z _ ↦ (hf z).sub (hg z)
  have hx : meromorphicOrderAt (fun z ↦ f z - g z) x = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (h.mono fun z hz ↦ sub_eq_zero.mpr hz)
  have ht : meromorphicOrderAt (fun z ↦ f z - g z) t = ⊤ := by
    by_contra hn
    exact (hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ t) (Set.mem_univ x) hn) hx
  exact (meromorphicOrderAt_eq_top_iff.mp ht).mono fun z hz ↦ sub_eq_zero.mp hz

private lemma lattice_off_eventually (L : PeriodPair) (z : ℂ) :
    ∀ᶠ x in 𝓝[≠] z, x ∉ L.lattice := by
  have h : ∀ᶠ x in 𝓝 z, x ∈ ((L.lattice : Set ℂ) \ {z})ᶜ :=
    L.compl_lattice_sdiff_singleton_mem_nhds z
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hne
  exact fun hL ↦ hx ⟨hL, hne⟩

private lemma wp_hasDerivAt (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  rw [← L.deriv_weierstrassP]
  exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

private lemma wp_second (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hmero₁ : Meromorphic (deriv L.derivWeierstrassP) :=
    L.meromorphic_derivWeierstrassP.deriv
  have hmero₂ : Meromorphic (fun z ↦ 6 * L.weierstrassP z ^ 2 - L.g₂ / 2) := by
    fun_prop
  have horder : meromorphicOrderAt L.derivWeierstrassP 0 = (-3 : WithTop ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv (by norm_num) (L.order_weierstrassP 0 (by simp))
  have hne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), L.derivWeierstrassP w ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (L.meromorphic_derivWeierstrassP 0)).mp
      (by simp [horder])
  suffices hlocal : deriv L.derivWeierstrassP =ᶠ[𝓝[≠] (0 : ℂ)]
      fun w ↦ 6 * L.weierstrassP w ^ 2 - L.g₂ / 2 by
    apply Filter.EventuallyEq.eq_of_nhds
    have hcont : ContinuousAt (fun w ↦ 6 * L.weierstrassP w ^ 2 - L.g₂ / 2) z := by
      have := L.analyticOnNhd_weierstrassP z hz
      fun_prop
    exact (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (L.analyticOnNhd_derivWeierstrassP z hz).deriv.continuousAt
      hcont).1
        (mero_identity hmero₁ hmero₂ hlocal z)
  filter_upwards [hne, lattice_off_eventually L 0] with w hw hwL
  have hrel : (fun x ↦ L.derivWeierstrassP x ^ 2) =ᶠ[𝓝 w]
      fun x ↦ 4 * L.weierstrassP x ^ 3 - L.g₂ * L.weierstrassP x - L.g₃ := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hwL] with x hx
    exact L.derivWeierstrassP_sq x hx
  have hy := (L.analyticOnNhd_derivWeierstrassP w hwL).differentiableAt.hasDerivAt
  have hx := wp_hasDerivAt L hwL
  have he := ((hy.pow 2).congr_of_eventuallyEq hrel.symm).unique
    ((((hx.pow 3).const_mul 4).sub (hx.const_mul L.g₂)).sub_const L.g₃)
  have hu : L.derivWeierstrassP w *
      (deriv L.derivWeierstrassP w - (6 * L.weierstrassP w ^ 2 - L.g₂ / 2)) = 0 := by
    linear_combination he / 2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hw)

private lemma shifted_sum_four (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    6 * L.sumInvPow z 4 = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  rw [← L.deriv_derivWeierstrassPExcept_self z,
    L.derivWeierstrassPExcept_of_notMem _ hz]
  exact wp_second L hz

private lemma wp_third (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (deriv L.derivWeierstrassP) z = 12 * L.weierstrassP z * L.derivWeierstrassP z := by
  have h : deriv L.derivWeierstrassP =ᶠ[𝓝 z]
      fun w ↦ 6 * L.weierstrassP w ^ 2 - L.g₂ / 2 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact wp_second L hw
  rw [h.deriv_eq]
  calc
    _ = _ := ((((wp_hasDerivAt L hz).pow 2).const_mul 6).sub_const (L.g₂ / 2)).deriv
    _ = _ := by ring

private lemma shifted_sum_six (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    120 * L.sumInvPow z 6 = 120 * L.weierstrassP z ^ 3 -
      18 * L.g₂ * L.weierstrassP z - 12 * L.g₃ := by
  have h : deriv (deriv L.derivWeierstrassP) =ᶠ[𝓝 z]
      fun w ↦ 12 * L.weierstrassP w * L.derivWeierstrassP w := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact wp_third L hw
  have h120 := L.iteratedDeriv_derivWeierstrassPExcept_self z (n := 3)
  rw [L.derivWeierstrassPExcept_of_notMem _ hz] at h120
  norm_num [iteratedDeriv_succ] at h120
  rw [← h120, h.deriv_eq]
  calc
    _ = _ := (((wp_hasDerivAt L hz).const_mul 12).mul
      (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt).deriv
    _ = _ := by
      rw [wp_second L hz]
      linear_combination 12 * L.derivWeierstrassP_sq z hz

private lemma punctured_ne_zero : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 :=
  self_mem_nhdsWithin

private lemma tendsto_scaled {f F : ℂ → ℂ} {k : ℤ}
    (hF : AnalyticAt ℂ F 0)
    (h : f =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ k * F z) :
    Tendsto (fun z ↦ z ^ (-k) * f z) (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) := by
  apply (hF.continuousAt.continuousWithinAt : Tendsto F (𝓝[≠] (0 : ℂ)) _).congr'
  filter_upwards [h, punctured_ne_zero] with z hz hne
  rw [hz, ← mul_assoc, ← zpow_add₀ hne]
  simp

private lemma tendsto_scaled_deriv {f F : ℂ → ℂ} {k : ℤ}
    (hF : AnalyticAt ℂ F 0)
    (h : f =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ k * F z) :
    Tendsto (fun z ↦ z ^ (1 - k) * deriv f z) (𝓝[≠] (0 : ℂ)) (𝓝 ((k : ℂ) * F 0)) := by
  have hx : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  have hk : Tendsto (fun _ : ℂ ↦ (k : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 (k : ℂ)) :=
    tendsto_const_nhds
  have hlim := (hk.mul hF.continuousAt.continuousWithinAt).add
    (hx.mul hF.deriv.continuousAt.continuousWithinAt)
  have hlim' : Tendsto (fun z ↦ (k : ℂ) * F z + z * deriv F z)
      (𝓝[≠] (0 : ℂ)) (𝓝 ((k : ℂ) * F 0)) := by
    simpa using hlim
  apply hlim'.congr'
  filter_upwards [h.nhdsNE_deriv, punctured_ne_zero,
    hF.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz hne hFa
  symm
  rw [hz, deriv_fun_mul (by fun_prop (disch := exact Or.inl hne)) hFa.differentiableAt,
    deriv_zpow, mul_add]
  have h₁ : z ^ (1 - k) * z ^ k = z := by rw [← zpow_add₀ hne]; simp
  have h₂ : z ^ (1 - k) * z ^ (k - 1) = 1 := by
    rw [← zpow_add₀ hne, show 1 - k + (k - 1) = 0 by omega, zpow_zero]
  calc
    _ = (k : ℂ) * (z ^ (1 - k) * z ^ (k - 1)) * F z +
        (z ^ (1 - k) * z ^ k) * deriv F z := by ring
    _ = _ := by rw [h₁, h₂, mul_one]

private def PoleCoeff (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = c ∧
    f =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (-2 : ℤ) * F z

private lemma PoleCoeff.tendsto {f : ℂ → ℂ} {c : ℂ} (h : PoleCoeff f c) :
    Tendsto (fun z ↦ z ^ 2 * f z) (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
  obtain ⟨F, ha, hF, he⟩ := h
  simpa [hF] using tendsto_scaled ha he

private lemma PoleCoeff.tendsto_deriv {f : ℂ → ℂ} {c : ℂ} (h : PoleCoeff f c) :
    Tendsto (fun z ↦ z ^ 3 * deriv f z) (𝓝[≠] (0 : ℂ)) (𝓝 (-2 * c)) := by
  obtain ⟨F, ha, hF, he⟩ := h
  simpa [hF, show 1 - (-2 : ℤ) = 3 by norm_num] using tendsto_scaled_deriv ha he

private lemma PoleCoeff.of_limit {f : ℂ → ℂ} {c : ℂ} (hm : MeromorphicAt f 0)
    (h : Tendsto (fun z ↦ z ^ 2 * f z) (𝓝[≠] (0 : ℂ)) (𝓝 c)) : PoleCoeff f c := by
  let u : ℂ → ℂ := fun z ↦ z ^ 2 * f z
  have hu : MeromorphicAt u 0 := by
    dsimp [u]
    fun_prop
  have ho : 0 ≤ meromorphicOrderAt u 0 :=
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg hu).mp ⟨c, h⟩
  obtain ⟨U, hUa, hU⟩ := (hu.meromorphicOrderAt_nonneg_iff).mp ho
  have hU0 : U 0 = c := tendsto_nhds_unique hUa.continuousAt.continuousWithinAt (h.congr' hU)
  refine ⟨U, hUa, hU0, ?_⟩
  filter_upwards [hU, punctured_ne_zero] with z hz hne
  change z ^ 2 * f z = U z at hz
  rw [← hz, zpow_neg, zpow_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ hne)]

private lemma pole_solution_unique {f g : ℂ → ℂ} {r A B : ℂ} (hr : r ≠ 0)
    (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0)
    (hF : PoleCoeff f (r ^ 2)⁻¹) (hG : PoleCoeff g (r ^ 2)⁻¹)
    (hfode : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      deriv f z ^ 2 = r ^ 2 * (4 * f z ^ 3 - A * f z - B))
    (hgode : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      deriv g z ^ 2 = r ^ 2 * (4 * g z ^ 3 - A * g z - B)) :
    f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
  let d : ℂ → ℂ := fun z ↦ f z - g z
  let c : ℂ := (r ^ 2)⁻¹
  have hd : MeromorphicAt d 0 := hf.sub hg
  by_contra hne
  have hord : meromorphicOrderAt d 0 ≠ ⊤ := by
    intro htop
    exact hne ((meromorphicOrderAt_eq_top_iff.mp htop).mono fun z hz ↦ sub_eq_zero.mp hz)
  lift meromorphicOrderAt d 0 to ℤ using hord with k hk
  obtain ⟨D, hDa, hD0, hDe⟩ := (meromorphicOrderAt_eq_int_iff hd).mp hk.symm
  have hDe' : d =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ k * D z := by
    filter_upwards [hDe] with z hz
    simpa [sub_zero, smul_eq_mul] using hz
  have hdl := tendsto_scaled hDa hDe'
  have hddl := tendsto_scaled_deriv hDa hDe'
  have hfl : Tendsto (fun z ↦ z ^ 2 * f z) (𝓝[≠] (0 : ℂ)) (𝓝 c) := hF.tendsto
  have hgl : Tendsto (fun z ↦ z ^ 2 * g z) (𝓝[≠] (0 : ℂ)) (𝓝 c) := hG.tendsto
  have hfd := hF.tendsto_deriv
  have hgd := hG.tendsto_deriv
  have hzlim : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlim₁ := hddl.mul (hfd.add hgd)
  have hlim₂ := hdl.mul
    ((tendsto_const_nhds (x := r ^ 2)).mul
      (((tendsto_const_nhds (x := (4 : ℂ))).mul
        (((hfl.pow 2).add (hfl.mul hgl)).add (hgl.pow 2))).sub
        ((tendsto_const_nhds (x := A)).mul (hzlim.pow 4))))
  have heq : (fun z ↦ z ^ (1 - k) * deriv d z *
      (z ^ 3 * deriv f z + z ^ 3 * deriv g z)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z ↦ z ^ (-k) * d z *
        (r ^ 2 * (4 * ((z ^ 2 * f z) ^ 2 + (z ^ 2 * f z) * (z ^ 2 * g z) +
          (z ^ 2 * g z) ^ 2) - A * z ^ 4)) := by
    filter_upwards [hfode, hgode, hf.eventually_analyticAt, hg.eventually_analyticAt,
      punctured_ne_zero] with z hz₁ hz₂ hfa hga hz
    have hder : deriv d z = deriv f z - deriv g z :=
      deriv_fun_sub hfa.differentiableAt hga.differentiableAt
    have hpow : z ^ (1 - k) = z * z ^ (-k) := by
      rw [sub_eq_add_neg, zpow_add₀ hz, zpow_one]
    rw [hder, hpow]
    dsimp [d]
    linear_combination z ^ (-k) * z ^ 4 * (hz₁ - hz₂)
  have he : (k : ℂ) * D 0 * (-2 * c + -2 * c) =
      D 0 * (r ^ 2 * (4 * (c ^ 2 + c * c + c ^ 2) - A * 0 ^ 4)) :=
    tendsto_nhds_unique (hlim₁.congr' heq) hlim₂
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ hr)
  have hrc : r ^ 2 * c = 1 := mul_inv_cancel₀ (pow_ne_zero _ hr)
  have hmult : ((k : ℂ) + 3) * (D 0 * c) = 0 := by
    linear_combination -he / 4 - 3 * D 0 * c * hrc
  have hk' : k = -3 := by
    have he' : (k : ℂ) = -3 := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hmult).resolve_right (mul_ne_zero hD0 hc))
    exact_mod_cast he'
  have hc₀ : Tendsto (fun z ↦ z ^ 3 * d z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hh := hzlim.mul (hfl.sub hgl)
    apply (show Tendsto (fun z ↦ z * (z ^ 2 * f z - z ^ 2 * g z))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) by simpa using hh).congr'
    exact Eventually.of_forall fun z ↦ by dsimp [d]; ring
  have hcD : Tendsto (fun z ↦ z ^ 3 * d z) (𝓝[≠] (0 : ℂ)) (𝓝 (D 0)) := by
    simpa [hk'] using hdl
  exact hD0 (tendsto_nhds_unique hcD hc₀)

private def scaledWp (L : PeriodPair) (r : ℂ) (z : ℂ) : ℂ :=
  L.weierstrassP (r * z)

private def scaledWp' (L : PeriodPair) (r : ℂ) (z : ℂ) : ℂ :=
  L.derivWeierstrassP (r * z)

private lemma scale_punctured {r : ℂ} (hr : r ≠ 0) (t : ℂ) :
    Tendsto (r * ·) (𝓝[≠] t) (𝓝[≠] (r * t)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (show ContinuousAt (r * ·) t by fun_prop).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun h ↦ hz ((mul_left_cancel₀ hr h : z = t))

private lemma scaledWp_meromorphic (L : PeriodPair) (r : ℂ) :
    Meromorphic (scaledWp L r) := by
  intro z
  exact (L.meromorphic_weierstrassP _).comp_analyticAt (g := (r * ·)) (by fun_prop)

private lemma scaledWp'_meromorphic (L : PeriodPair) (r : ℂ) :
    Meromorphic (scaledWp' L r) := by
  intro z
  exact (L.meromorphic_derivWeierstrassP _).comp_analyticAt (g := (r * ·)) (by fun_prop)

private lemma scaledWp_pole (L : PeriodPair) {r : ℂ} (hr : r ≠ 0) :
    PoleCoeff (scaledWp L r) (r ^ 2)⁻¹ := by
  let F : ℂ → ℂ := fun z ↦ (r ^ 2)⁻¹ + z ^ 2 * L.weierstrassPExcept 0 (r * z)
  have hA : AnalyticAt ℂ (L.weierstrassPExcept 0) (r * 0) := by
    simpa using L.analyticAt_weierstrassPExcept 0
  have hF : AnalyticAt ℂ F 0 := by
    have ha := hA.comp (f := (r * ·)) (show AnalyticAt ℂ (r * ·) 0 by fun_prop)
    dsimp [F]
    fun_prop
  refine ⟨F, hF, by simp [F], ?_⟩
  filter_upwards [punctured_ne_zero] with z hz
  have he := L.weierstrassPExcept_add (0 : L.lattice) (r * z)
  simp only [Submodule.coe_zero, sub_zero] at he
  rw [scaledWp, ← he, zpow_neg, zpow_ofNat]
  dsimp [F]
  field_simp
  ring

private lemma scaledWp_derivatives (L : PeriodPair) {r z : ℂ} (hz : r * z ∉ L.lattice) :
    HasDerivAt (scaledWp L r) (r * scaledWp' L r z) z ∧
    HasDerivAt (scaledWp' L r) (r * (6 * scaledWp L r z ^ 2 - L.g₂ / 2)) z := by
  have hc : HasDerivAt (r * ·) r z := by
    simpa using (hasDerivAt_id z).const_mul r
  have hy := (L.analyticOnNhd_derivWeierstrassP _ hz).differentiableAt.hasDerivAt
  rw [wp_second L hz] at hy
  constructor
  · rw [mul_comm r]
    exact (wp_hasDerivAt L hz).comp z hc
  · rw [mul_comm r]
    exact hy.comp z hc

private lemma scaledWp_off (L : PeriodPair) {r : ℂ} (hr : r ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), r * z ∉ L.lattice := by
  have h := lattice_off_eventually L (r * 0)
  exact (scale_punctured hr 0).eventually h

private lemma scaledWp_equation (L : PeriodPair) {r : ℂ} (hr : r ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      deriv (scaledWp L r) z ^ 2 =
        r ^ 2 * (4 * scaledWp L r z ^ 3 - L.g₂ * scaledWp L r z - L.g₃) := by
  filter_upwards [scaledWp_off L hr] with z hz
  rw [(scaledWp_derivatives L hz).1.deriv, mul_pow]
  congr 1
  exact L.derivWeierstrassP_sq _ hz

private lemma scaledWp'_limit (L : PeriodPair) {r : ℂ} (hr : r ≠ 0) :
    Tendsto (fun z ↦ z ^ 3 * scaledWp' L r z) (𝓝[≠] (0 : ℂ))
      (𝓝 (-2 * (r ^ 2)⁻¹ / r)) := by
  have hd := (scaledWp_pole L hr).tendsto_deriv
  have h := hd.div_const r
  apply h.congr'
  filter_upwards [scaledWp_off L hr] with z hz
  rw [(scaledWp_derivatives L hz).1.deriv]
  field_simp

private lemma chord_cubic {A B x u y m X : ℂ}
    (hy : y ^ 2 = 4 * x ^ 3 - A * x - B)
    (hs : 6 * x ^ 2 - A / 2 - 2 * m * y = 2 * (x - u) * (x - X))
    (hX : X = m ^ 2 - x - u) :
    (-y + 2 * m * (x - X)) ^ 2 = 4 * X ^ 3 - A * X - B := by
  linear_combination hy + 2 * (x - X) * hs - 4 * (x - X) ^ 2 * hX

private lemma chord_secant_tangents {A B x u y v m X : ℂ}
    (hx : y ^ 2 = 4 * x ^ 3 - A * x - B)
    (hu : v ^ 2 = 4 * u ^ 3 - A * u - B)
    (hd : x ≠ u) (hm : y - v = 2 * m * (x - u))
    (hX : X = m ^ 2 - x - u) :
    6 * x ^ 2 - A / 2 - 2 * m * y = 2 * (x - u) * (x - X) ∧
    6 * u ^ 2 - A / 2 - 2 * m * v = -2 * (x - u) * (u - X) := by
  have h₀ : (x - u) * (m * (y + v) - (2 * (x ^ 2 + x * u + u ^ 2) - A / 2)) = 0 := by
    linear_combination (hx - hu - (y + v) * hm) / 2
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr hd))
  constructor
  · linear_combination -h₁ - m * hm + 2 * (x - u) * hX
  · linear_combination -h₁ + m * hm - 2 * (x - u) * hX

private lemma wp_secant (L : PeriodPair) {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : r ≠ s) (hplus : r + s ≠ 0) :
    scaledWp L (r + s) =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦
      ((scaledWp' L r z - scaledWp' L s z) / (2 * (scaledWp L r z - scaledWp L s z))) ^ 2 -
        scaledWp L r z - scaledWp L s z := by
  let f := scaledWp L r
  let g := scaledWp L s
  let y := scaledWp' L r
  let v := scaledWp' L s
  let m : ℂ → ℂ := fun z ↦ (y z - v z) / (2 * (f z - g z))
  let w : ℂ → ℂ := fun z ↦ m z ^ 2 - f z - g z
  let a : ℂ := (r ^ 2)⁻¹
  let b : ℂ := (s ^ 2)⁻¹
  have hf : Meromorphic f := scaledWp_meromorphic L r
  have hg : Meromorphic g := scaledWp_meromorphic L s
  have hy : Meromorphic y := scaledWp'_meromorphic L r
  have hv : Meromorphic v := scaledWp'_meromorphic L s
  have hm : Meromorphic m := by
    dsimp only [m]
    fun_prop
  have hw : Meromorphic w := by
    dsimp only [w]
    fun_prop
  have hfl := (scaledWp_pole L hr).tendsto
  have hgl := (scaledWp_pole L hs).tendsto
  have hab : a - b ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have he := inv_injective h
    have hz : (r - s) * (r + s) = 0 := by linear_combination he
    exact (mul_ne_zero (sub_ne_zero.mpr hrs) hplus) hz
  have hden := (tendsto_const_nhds (x := (2 : ℂ))).mul (hfl.sub hgl)
  have hden₀ : 2 * (a - b) ≠ 0 := mul_ne_zero (by norm_num) hab
  have hfg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ g z := by
    filter_upwards [hden.eventually_ne hden₀] with z hz
    intro he
    apply hz
    change 2 * (z ^ 2 * f z - z ^ 2 * g z) = 0
    simp [he]
  have hml : Tendsto (fun z ↦ z * m z) (𝓝[≠] (0 : ℂ))
      (𝓝 ((-2 * a / r - -2 * b / s) / (2 * (a - b)))) := by
    apply (((scaledWp'_limit L hr).sub (scaledWp'_limit L hs)).div hden hden₀).congr'
    filter_upwards [punctured_ne_zero, hfg] with z hz hfgz
    change (z ^ 3 * y z - z ^ 3 * v z) / (2 * (z ^ 2 * f z - z ^ 2 * g z)) = z * m z
    have he : z ^ 2 * f z - z ^ 2 * g z = z ^ 2 * (f z - g z) := by ring
    rw [he]
    dsimp only [m]
    field_simp [sub_ne_zero.mpr hfgz]
  have hval : ((-2 * a / r - -2 * b / s) / (2 * (a - b))) ^ 2 - a - b =
      ((r + s) ^ 2)⁻¹ := by
    have hval' : (-2 * a / r - -2 * b / s) / (2 * (a - b)) =
        -(r ^ 2 + r * s + s ^ 2) / (r * s * (r + s)) := by
      apply (div_eq_iff hden₀).mpr
      dsimp only [a, b]
      field_simp [hr, hs, hplus]
      ring
    rw [hval']
    dsimp only [a, b]
    field_simp [hr, hs, hplus]
    ring
  have hwl : Tendsto (fun z ↦ z ^ 2 * w z) (𝓝[≠] (0 : ℂ)) (𝓝 (((r + s) ^ 2)⁻¹)) := by
    rw [← hval]
    apply (((hml.pow 2).sub hfl).sub hgl).congr'
    exact Eventually.of_forall fun z ↦ by dsimp only [w]; ring
  change scaledWp L (r + s) =ᶠ[𝓝[≠] (0 : ℂ)] w
  apply pole_solution_unique hplus (scaledWp_meromorphic L _ 0) (hw 0)
    (scaledWp_pole L hplus) (PoleCoeff.of_limit (hw 0) hwl) (scaledWp_equation L hplus)
  filter_upwards [scaledWp_off L hr, scaledWp_off L hs, hfg] with z hzr hzs hd
  have hfd := scaledWp_derivatives L hzr
  have hgd := scaledWp_derivatives L hzs
  have hfC : y z ^ 2 = 4 * f z ^ 3 - L.g₂ * f z - L.g₃ :=
    L.derivWeierstrassP_sq _ hzr
  have hgC : v z ^ 2 = 4 * g z ^ 3 - L.g₂ * g z - L.g₃ :=
    L.derivWeierstrassP_sq _ hzs
  have hd₀ : 2 * (f z - g z) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd)
  have hmv : y z - v z = 2 * m z * (f z - g z) := by
    have h := (div_mul_cancel₀ (y z - v z) hd₀).symm
    change y z - v z = m z * (2 * (f z - g z)) at h
    linear_combination h
  have hc := chord_secant_tangents hfC hgC hd hmv (show w z = _ by rfl)
  have hmd : HasDerivAt m (r * (f z - w z) + s * (g z - w z)) z := by
    have hh := (hfd.2.sub hgd.2).fun_div ((hfd.1.sub hgd.1).const_mul 2) hd₀
    have he : r * (f z - w z) + s * (g z - w z) =
        ((r * (6 * f z ^ 2 - L.g₂ / 2) - s * (6 * g z ^ 2 - L.g₂ / 2)) *
          (2 * (f z - g z)) - (y z - v z) * (2 * (r * y z - s * v z))) /
          (2 * (f z - g z)) ^ 2 := by
      apply (eq_div_iff (pow_ne_zero 2 hd₀)).mpr
      linear_combination -(2 * (f z - g z)) * r * hc.1 +
        (2 * (f z - g z)) * s * hc.2 + 2 * (r * y z - s * v z) * hmv
    rw [he]
    simpa only [m, f, g, y, v, Pi.sub_apply] using hh
  have hwd : HasDerivAt w ((r + s) * (-y z + 2 * m z * (f z - w z))) z := by
    have hh := ((hmd.pow 2).sub hfd.1).sub hgd.1
    have he : (r + s) * (-y z + 2 * m z * (f z - w z)) =
        2 * m z * (r * (f z - w z) + s * (g z - w z)) - r * y z - s * v z := by
      linear_combination -s * hmv
    rw [he]
    simpa only [w, f, g, y, v, Pi.sub_def, Pi.pow_def, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 by decide, pow_one] using hh
  rw [hwd.deriv, mul_pow]
  congr 1
  exact chord_cubic hfC hc.1 rfl

private lemma wp_tangent (L : PeriodPair) :
    scaledWp L 2 =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦
      ((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) / (2 * L.derivWeierstrassP z)) ^ 2 -
        2 * L.weierstrassP z := by
  let f := L.weierstrassP
  let y := L.derivWeierstrassP
  let m : ℂ → ℂ := fun z ↦ (6 * f z ^ 2 - L.g₂ / 2) / (2 * y z)
  let w : ℂ → ℂ := fun z ↦ m z ^ 2 - 2 * f z
  have hm : Meromorphic m := by
    dsimp only [m, f, y]
    fun_prop
  have hw : Meromorphic w := by
    dsimp only [w, f]
    fun_prop
  have hfl : Tendsto (fun z ↦ z ^ 2 * f z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa [scaledWp, f] using (scaledWp_pole L (r := 1) one_ne_zero).tendsto
  have hyl : Tendsto (fun z ↦ z ^ 3 * y z) (𝓝[≠] (0 : ℂ)) (𝓝 (-2)) := by
    simpa [scaledWp', y] using scaledWp'_limit L (r := 1) one_ne_zero
  have htwo : Tendsto (fun _ : ℂ ↦ (2 : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 2) := tendsto_const_nhds
  have hden := htwo.mul hyl
  have hden₀ : (2 : ℂ) * -2 ≠ 0 := by norm_num
  have hy : ∀ᶠ z in 𝓝[≠] (0 : ℂ), y z ≠ 0 := by
    filter_upwards [hden.eventually_ne hden₀] with z hz
    intro h
    exact hz (by simp [h])
  have hzlim : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  have hnum := ((tendsto_const_nhds (x := (6 : ℂ))).mul (hfl.pow 2)).sub
    ((tendsto_const_nhds (x := L.g₂ / 2)).mul (hzlim.pow 4))
  have hlim : Tendsto (fun z ↦ z * m z) (𝓝[≠] (0 : ℂ)) (𝓝 (-(3 : ℂ) / 2)) := by
    have hlim' : Tendsto (fun z ↦ (6 * (z ^ 2 * f z) ^ 2 - L.g₂ / 2 * z ^ 4) /
        (2 * (z ^ 3 * y z))) (𝓝[≠] (0 : ℂ)) (𝓝 (-(3 : ℂ) / 2)) := by
      convert hnum.div hden hden₀ using 1
      congr 1
      ring
    apply hlim'.congr'
    filter_upwards [punctured_ne_zero, hy] with z hz hyz
    dsimp only [m]
    field_simp
  have hwl : Tendsto (fun z ↦ z ^ 2 * w z) (𝓝[≠] (0 : ℂ)) (𝓝 ((2 : ℂ) ^ 2)⁻¹) := by
    have hh : (-(3 : ℂ) / 2) ^ 2 - 2 * 1 = ((2 : ℂ) ^ 2)⁻¹ := by ring
    rw [← hh]
    apply ((hlim.pow 2).sub (htwo.mul hfl)).congr'
    exact Eventually.of_forall fun z ↦ by dsimp only [w]; ring
  change scaledWp L 2 =ᶠ[𝓝[≠] (0 : ℂ)] w
  apply pole_solution_unique (by norm_num : (2 : ℂ) ≠ 0) (scaledWp_meromorphic L _ 0) (hw 0)
    (scaledWp_pole L (by norm_num)) (PoleCoeff.of_limit (hw 0) hwl)
    (scaledWp_equation L (by norm_num))
  filter_upwards [lattice_off_eventually L 0, hy] with z hz hyz
  have hfC : y z ^ 2 = 4 * f z ^ 3 - L.g₂ * f z - L.g₃ := L.derivWeierstrassP_sq _ hz
  have hfd := wp_hasDerivAt L hz
  have hyd := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  rw [wp_second L hz] at hyd
  have hdenz : (2 : ℂ) * y z ≠ 0 := mul_ne_zero (by norm_num) hyz
  have hmz : 6 * f z ^ 2 - L.g₂ / 2 = m z * (2 * y z) :=
    (div_mul_cancel₀ _ hdenz).symm
  have hmd : HasDerivAt m (2 * (f z - w z)) z := by
    have hh := (((hfd.pow 2).const_mul 6).sub_const (L.g₂ / 2)).fun_div
      (hyd.const_mul 2) hdenz
    have he : 2 * (f z - w z) =
        ((6 * (2 * f z * y z) - 0) * (2 * y z) -
          (6 * f z ^ 2 - L.g₂ / 2) * (2 * (6 * f z ^ 2 - L.g₂ / 2))) /
          (2 * y z) ^ 2 := by
      apply (eq_div_iff (pow_ne_zero 2 hdenz)).mpr
      dsimp only [w]
      linear_combination (2 * (6 * f z ^ 2 - L.g₂ / 2) + 4 * m z * y z) * hmz
    rw [he]
    simpa only [m, f, y, Pi.pow_apply, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 by decide, pow_one, sub_zero] using hh
  have hwd : HasDerivAt w (2 * (-y z + 2 * m z * (f z - w z))) z := by
    have hh := (hmd.pow 2).sub (hfd.const_mul 2)
    have he : 2 * (-y z + 2 * m z * (f z - w z)) =
        2 * m z * (2 * (f z - w z)) - 2 * y z := by ring
    rw [he]
    simpa only [w, f, y, Pi.sub_def, Pi.pow_def, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 by decide, pow_one] using hh
  rw [hwd.deriv, mul_pow]
  congr 1
  apply chord_cubic hfC (u := f z)
  · linear_combination hmz
  · dsimp only [w]
    ring

private def wpCubic (L : PeriodPair) (x : ℂ) : ℂ := 4 * x ^ 3 - L.g₂ * x - L.g₃

private lemma wp_duplication (L : PeriodPair) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), wpCubic L (L.weierstrassP z) ≠ 0 ∧
      scaledWp L 2 z =
        (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) ^ 2 / (4 * wpCubic L (L.weierstrassP z)) -
          2 * L.weierstrassP z := by
  have hyl := scaledWp'_limit L (r := 1) one_ne_zero
  have hlim := hyl.eventually_ne
    (show -2 * ((1 : ℂ) ^ 2)⁻¹ / 1 ≠ 0 by norm_num)
  filter_upwards [wp_tangent L, lattice_off_eventually L 0, hlim] with z hz hzL hy
  have hy' : L.derivWeierstrassP z ≠ 0 := fun h ↦ hy (by simp [scaledWp', h])
  have hsq : L.derivWeierstrassP z ^ 2 = wpCubic L (L.weierstrassP z) :=
    L.derivWeierstrassP_sq z hzL
  refine ⟨hsq ▸ pow_ne_zero 2 hy', ?_⟩
  rw [hz, div_pow, mul_pow, hsq]
  norm_num

private lemma wp_multiplication_step (L : PeriodPair) (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      scaledWp L n z - L.weierstrassP z ≠ 0 ∧
      scaledWp L (↑n + 1) z =
        -2 * (scaledWp L n z + L.weierstrassP z) +
          (wpCubic L (scaledWp L n z) + wpCubic L (L.weierstrassP z)) /
            (2 * (scaledWp L n z - L.weierstrassP z) ^ 2) - scaledWp L (↑n - 1) z := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h₁ : (n : ℂ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
  have h₂ : (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by linarith)
  have h₃ : (n : ℂ) ≠ -1 := by
    exact_mod_cast (show (n : ℝ) ≠ -1 by linarith)
  have h₄ : (n : ℂ) + -1 ≠ 0 := by simpa only [sub_eq_add_neg] using sub_ne_zero.mpr h₁
  have hp := wp_secant L h₀ one_ne_zero h₁ h₂
  have hm := wp_secant L h₀ (by norm_num : (-1 : ℂ) ≠ 0) h₃ h₄
  have hlim := ((scaledWp_pole L h₀).tendsto.sub
    (scaledWp_pole L (r := 1) one_ne_zero).tendsto)
  have hs : ((n : ℂ) ^ 2)⁻¹ - ((1 : ℂ) ^ 2)⁻¹ ≠ 0 := by
    intro he
    have he' := inv_injective (sub_eq_zero.mp he)
    have hu : ((n : ℂ) - 1) * ((n : ℂ) + 1) = 0 := by linear_combination he'
    exact mul_ne_zero (sub_ne_zero.mpr h₁) h₂ hu
  filter_upwards [hp, hm, scaledWp_off L h₀, lattice_off_eventually L 0,
    hlim.eventually_ne hs] with z hpz hmz hzL hz hne
  let u := scaledWp L n z
  let x := L.weierstrassP z
  let v := scaledWp' L n z
  let y := L.derivWeierstrassP z
  have hd : u - x ≠ 0 := by
    intro he
    change z ^ 2 * u - z ^ 2 * (L.weierstrassP (1 * z)) ≠ 0 at hne
    exact hne (by rw [one_mul, ← mul_sub, show L.weierstrassP z = x by rfl, he, mul_zero])
  refine ⟨hd, ?_⟩
  have hplus : scaledWp L (↑n + 1) z = ((v - y) / (2 * (u - x))) ^ 2 - u - x := by
    simpa only [u, x, v, y, scaledWp, scaledWp', one_mul] using hpz
  have hminus : scaledWp L (↑n - 1) z = ((v + y) / (2 * (u - x))) ^ 2 - u - x := by
    simpa [u, x, v, y, scaledWp, scaledWp', sub_eq_add_neg, L.weierstrassP_neg,
      L.derivWeierstrassP_neg] using hmz
  have hv : v ^ 2 = wpCubic L u := L.derivWeierstrassP_sq _ hzL
  have hy : y ^ 2 = wpCubic L x := L.derivWeierstrassP_sq _ hz
  change scaledWp L (↑n + 1) z =
    -2 * (u + x) + (wpCubic L u + wpCubic L x) / (2 * (u - x) ^ 2) -
      scaledWp L (↑n - 1) z
  rw [hplus, hminus, ← hv, ← hy]
  field_simp
  ring

private abbrev AlgNums := algebraicClosure ℚ ℂ

private def RationalWp (L : PeriodPair) (f : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial AlgNums,
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      Polynomial.aeval (L.weierstrassP z) q ≠ 0 ∧
      f z = Polynomial.aeval (L.weierstrassP z) p / Polynomial.aeval (L.weierstrassP z) q

private lemma RationalWp.const (L : PeriodPair) (c : ℂ) (hc : IsAlgebraic ℚ c) :
    RationalWp L (fun _ ↦ c) := by
  let a : AlgNums := ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  exact ⟨Polynomial.C a, 1, Eventually.of_forall fun z ↦ by simp [a]⟩

private lemma RationalWp.wp (L : PeriodPair) : RationalWp L L.weierstrassP :=
  ⟨Polynomial.X, 1, Eventually.of_forall fun z ↦ by simp⟩

private lemma RationalWp.congr {L : PeriodPair} {f g : ℂ → ℂ} (hf : RationalWp L f)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : RationalWp L g := by
  obtain ⟨p, q, hp⟩ := hf
  refine ⟨p, q, ?_⟩
  filter_upwards [hp, he] with z hz hez
  exact ⟨hz.1, hez.symm.trans hz.2⟩

private lemma RationalWp.mul {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : RationalWp L f) (hg : RationalWp L g) : RationalWp L (fun z ↦ f z * g z) := by
  obtain ⟨p, q, hf⟩ := hf
  obtain ⟨r, s, hg⟩ := hg
  refine ⟨p * r, q * s, ?_⟩
  filter_upwards [hf, hg] with z hz hw
  simp only [map_mul]
  exact ⟨mul_ne_zero hz.1 hw.1, by rw [hz.2, hw.2, div_mul_div_comm]⟩

private lemma RationalWp.add {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : RationalWp L f) (hg : RationalWp L g) : RationalWp L (fun z ↦ f z + g z) := by
  obtain ⟨p, q, hf⟩ := hf
  obtain ⟨r, s, hg⟩ := hg
  refine ⟨p * s + r * q, q * s, ?_⟩
  filter_upwards [hf, hg] with z hz hw
  simp only [map_mul, map_add]
  exact ⟨mul_ne_zero hz.1 hw.1, by rw [hz.2, hw.2, div_add_div _ _ hz.1 hw.1]; ring⟩

private lemma RationalWp.neg {L : PeriodPair} {f : ℂ → ℂ}
    (hf : RationalWp L f) : RationalWp L (fun z ↦ -f z) := by
  obtain ⟨p, q, hf⟩ := hf
  refine ⟨-p, q, ?_⟩
  filter_upwards [hf] with z hz
  exact ⟨hz.1, by rw [map_neg, neg_div, hz.2]⟩

private lemma RationalWp.sub {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : RationalWp L f) (hg : RationalWp L g) : RationalWp L (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma RationalWp.inv {L : PeriodPair} {f : ℂ → ℂ} (hf : RationalWp L f)
    (hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0) : RationalWp L (fun z ↦ (f z)⁻¹) := by
  obtain ⟨p, q, hf⟩ := hf
  refine ⟨q, p, ?_⟩
  filter_upwards [hf, hne] with z hz hw
  exact ⟨fun he ↦ hw (by rw [hz.2, he, zero_div]), by rw [hz.2, inv_div]⟩

private lemma RationalWp.div {L : PeriodPair} {f g : ℂ → ℂ}
    (hf : RationalWp L f) (hg : RationalWp L g)
    (hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0) :
    RationalWp L (fun z ↦ f z / g z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

private lemma RationalWp.pow {L : PeriodPair} {f : ℂ → ℂ} (hf : RationalWp L f) (n : ℕ) :
    RationalWp L (fun z ↦ f z ^ n) := by
  obtain ⟨p, q, hf⟩ := hf
  refine ⟨p ^ n, q ^ n, ?_⟩
  filter_upwards [hf] with z hz
  exact ⟨by rw [map_pow]; exact pow_ne_zero n hz.1, by rw [hz.2, map_pow, map_pow, div_pow]⟩

private lemma alg_nat (n : ℕ) : IsAlgebraic ℚ (n : ℂ) := by
  simpa using (isAlgebraic_algebraMap (A := ℂ) (n : ℚ))

private lemma RationalWp.cubic {L : PeriodPair} {f : ℂ → ℂ} (hf : RationalWp L f)
    (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃) :
    RationalWp L (fun z ↦ wpCubic L (f z)) :=
  (((RationalWp.const L 4 (alg_nat 4)).mul (hf.pow 3)).sub
    ((RationalWp.const L L.g₂ h₂).mul hf)).sub (RationalWp.const L L.g₃ h₃)

private lemma rational_wp_multiple (L : PeriodPair)
    (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃) (n : ℕ) (hn : 0 < n) :
    RationalWp L (scaledWp L n) := by
  let x := L.weierstrassP
  have hx : RationalWp L x := RationalWp.wp L
  have hconst (m : ℕ) : RationalWp L (fun _ ↦ (m : ℂ)) :=
    RationalWp.const L m (alg_nat m)
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · omega
    · exact hx.congr (Eventually.of_forall fun z ↦ by simp [x, scaledWp])
    · have hhalf : IsAlgebraic ℚ (L.g₂ / 2) := by
        apply mem_algebraicClosure_iff.mp
        exact AlgNums.div_mem (mem_algebraicClosure_iff.mpr h₂)
          (mem_algebraicClosure_iff.mpr (alg_nat 2))
      have hnum := (((hconst 6).mul (hx.pow 2)).sub
        (RationalWp.const L (L.g₂ / 2) hhalf)).pow 2
      have hden := (hconst 4).mul (hx.cubic h₂ h₃)
      have he := wp_duplication L
      have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 4 * wpCubic L (x z) ≠ 0 :=
        he.mono fun _ hz ↦ mul_ne_zero (by norm_num) hz.1
      exact ((hnum.div hden hne).sub ((hconst 2).mul hx)).congr
        (he.mono fun _ hz ↦ hz.2.symm)
    · let m : ℕ := n + 2
      have hm : 2 ≤ m := by omega
      let f := scaledWp L m
      let g := scaledWp L (m - 1 : ℕ)
      have hf : RationalWp L f := ih m (by omega) (by omega)
      have hg : RationalWp L g := ih (m - 1) (by omega) (by omega)
      have he := wp_multiplication_step L m hm
      have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 2 * (f z - x z) ^ 2 ≠ 0 :=
        he.mono fun _ hz ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 hz.1)
      have hnum := (hf.cubic h₂ h₃).add (hx.cubic h₂ h₃)
      have hden := (hconst 2).mul ((hf.sub hx).pow 2)
      have h := ((((hconst 2).neg.mul (hf.add hx)).add (hnum.div hden hne)).sub hg)
      apply h.congr
      filter_upwards [he] with z hz
      have ha : (↑(m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hb : (↑(m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      change _ = scaledWp L (↑(m + 1 : ℕ)) z
      simpa only [f, g, x, hb, ha, Nat.cast_ofNat] using hz.2.symm

private lemma mero_aeval_wp (L : PeriodPair) (p : Polynomial AlgNums) :
    Meromorphic (fun z ↦ Polynomial.aeval (L.weierstrassP z) p) := by
  intro z
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum]
  rw [show (fun w ↦ ∑ i ∈ p.support,
      (algebraMap AlgNums ℂ) (p.coeff i) * L.weierstrassP w ^ i) =
      ∑ i ∈ p.support, (fun w ↦
        (algebraMap AlgNums ℂ) (p.coeff i) * L.weierstrassP w ^ i) by
    ext w
    simp [Finset.sum_apply]]
  exact MeromorphicAt.sum (fun i _ ↦
    (MeromorphicAt.const _ _).mul ((L.meromorphic_weierstrassP z).pow i))

private lemma torsion_wp_algebraic (L : PeriodPair)
    (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃)
    (n : ℕ) (hn : 0 < n) (t : ℂ) (ht : t ∉ L.lattice)
    (hperiod : (n : ℂ) * t ∈ L.lattice) :
    IsAlgebraic ℚ (L.weierstrassP t) := by
  obtain ⟨p, q, hq⟩ := rational_wp_multiple L h₂ h₃ n hn
  have hq' : q ≠ 0 := by
    intro hzero
    subst q
    obtain ⟨_, hz, _⟩ := hq.exists
    exact hz (map_zero _)
  by_contra halg
  have htq : Polynomial.aeval (L.weierstrassP t) q ≠ 0 := by
    intro he
    have halg' : IsAlgebraic AlgNums (L.weierstrassP t) := ⟨q, hq', he⟩
    exact (show Transcendental ℚ (L.weierstrassP t) from halg).algebraicClosure halg'
  let f : ℂ → ℂ := fun z ↦ Polynomial.aeval (L.weierstrassP z) p /
      Polynomial.aeval (L.weierstrassP z) q
  have hf : Meromorphic f := fun z ↦ (mero_aeval_wp L p z).div (mero_aeval_wp L q z)
  have he : scaledWp L n =ᶠ[𝓝[≠] t] f :=
    mero_identity (scaledWp_meromorphic L n) hf (hq.mono fun _ hz ↦ hz.2) t
  have hcont (p : Polynomial AlgNums) :
      ContinuousAt (fun z ↦ Polynomial.aeval (L.weierstrassP z) p) t :=
    (p.continuous_eval₂ (algebraMap AlgNums ℂ)).continuousAt.comp
      (L.analyticOnNhd_weierstrassP t ht).continuousAt
  have hfcont : ContinuousAt f t := (hcont p).div (hcont q) htq
  have horder : meromorphicOrderAt (scaledWp L n) t = (-2 : WithTop ℤ) := by
    have hnd (w : ℂ) : HasDerivAt ((n : ℂ) * ·) (n : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (n : ℂ)
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    change meromorphicOrderAt (L.weierstrassP ∘ ((n : ℂ) * ·)) t = _
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop),
      L.order_weierstrassP _ hperiod]
    rwa [(hnd t).deriv]
  have hnonneg := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (scaledWp_meromorphic L n t)).mp
    ⟨f t, hfcont.continuousWithinAt.congr' he.symm⟩
  rw [horder] at hnonneg
  have hneg : (-2 : WithTop ℤ) < 0 := by
    change (((-2 : ℤ) : WithTop ℤ)) < ((0 : ℤ) : WithTop ℤ)
    exact WithTop.coe_lt_coe.mpr (by decide)
  exact (not_le_of_gt hneg) hnonneg

private lemma shifted_sum_algebraic (L : PeriodPair)
    (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃)
    {n : ℕ} (hn : 0 < n) {t : ℂ} (ht : t = 0 ∨ t ∉ L.lattice)
    (hnt : (n : ℂ) * t ∈ L.lattice) (k : ℕ) (hk : k = 4 ∨ k = 6) :
    L.sumInvPow t k ∈ AlgNums := by
  have h₂' := mem_algebraicClosure_iff.mpr h₂
  have h₃' := mem_algebraicClosure_iff.mpr h₃
  have hc (r : ℕ) : (r : ℂ) ∈ AlgNums := mem_algebraicClosure_iff.mpr (alg_nat r)
  rcases ht with rfl | ht
  · rw [PeriodPair.sumInvPow_zero]
    rcases hk with rfl | rfl
    · have he : L.G 4 = L.g₂ / 60 := by unfold PeriodPair.g₂; ring
      rw [he]
      exact AlgNums.div_mem h₂' (hc 60)
    · have he : L.G 6 = L.g₃ / 140 := by unfold PeriodPair.g₃; ring
      rw [he]
      exact AlgNums.div_mem h₃' (hc 140)
  · have hp := mem_algebraicClosure_iff.mpr (torsion_wp_algebraic L h₂ h₃ n hn t ht hnt)
    rcases hk with rfl | rfl
    · have he : L.sumInvPow t 4 = (6 * L.weierstrassP t ^ 2 - L.g₂ / 2) / 6 := by
        rw [← shifted_sum_four L ht]
        ring
      rw [he]
      exact AlgNums.div_mem
        (AlgNums.sub_mem (AlgNums.mul_mem (hc 6) (AlgNums.pow_mem hp 2))
          (AlgNums.div_mem h₂' (hc 2))) (hc 6)
    · rw [show L.sumInvPow t 6 = (120 * L.weierstrassP t ^ 3 -
          18 * L.g₂ * L.weierstrassP t - 12 * L.g₃) / 120 by
        rw [← shifted_sum_six L ht]
        ring]
      exact AlgNums.div_mem
        (AlgNums.sub_mem (AlgNums.sub_mem
          (AlgNums.mul_mem (hc 120) (AlgNums.pow_mem hp 3))
          (AlgNums.mul_mem (AlgNums.mul_mem (hc 18) h₂') hp))
          (AlgNums.mul_mem (hc 12) h₃')) (hc 120)

private lemma unpuncture (S : Set ℂ) (k : ℕ) (hk : k ≠ 0) :
    (∑' z : {z : S // (z : ℂ) ≠ 0}, ((z : ℂ) ^ k)⁻¹) =
      ∑' z : S, ((z : ℂ) ^ k)⁻¹ := by
  refine tsum_subtype_eq_of_support_subset (s := {z : S | (z : ℂ) ≠ 0})
    (f := fun z : S ↦ ((z : ℂ) ^ k)⁻¹) ?_
  intro z hz
  change (z : ℂ) ≠ 0
  intro hz'
  apply hz
  simp [hz', hk]

private lemma superlattice_discriminant (L : PeriodPair)
    (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃)
    (M : Submodule ℤ ℂ) (hLM : L.lattice ≤ M)
    (hfin : Finite (M ⧸ L.lattice.comap M.subtype))
    (n : ℕ) (hn : 0 < n) (hnM : ∀ x ∈ M, (n : ℂ) * x ∈ L.lattice) :
    IsAlgebraic ℚ (latticeDiscriminant (M : Set ℂ)) := by
  classical
  let H := L.lattice.comap M.subtype
  let Q := M ⧸ H
  let : Fintype Q := Fintype.ofFinite Q
  let i : L.lattice → M := fun x ↦ ⟨x, hLM x.property⟩
  let s : Q → M := fun q ↦ if q = 0 then 0 else q.out
  have hs (q : Q) : H.mkQ (s q) = q := by
    by_cases hq : q = 0
    · subst q; simp [s]
    · simp [s, hq, Submodule.Quotient.mk_out]
  have hzero (x : M) : H.mkQ x = 0 ↔ x ∈ H := Submodule.Quotient.mk_eq_zero H
  have hi (l : L.lattice) : H.mkQ (i l) = 0 := (hzero _).mpr l.property
  let e : Q × L.lattice ≃ M := Equiv.ofBijective (fun p ↦ s p.1 + i p.2) (by
    constructor
    · rintro ⟨q, l⟩ ⟨q', l'⟩ (he : s q + i l = s q' + i l')
      have hqq : q = q' := by
        simpa only [map_add, hs, hi, add_zero] using congrArg H.mkQ he
      subst q'
      have hii : i l = i l' := add_left_cancel he
      have hll : l = l' := Subtype.ext (congrArg (fun m : M ↦ (m : ℂ)) hii)
      rw [hll]
    · intro x
      have hx : x - s (H.mkQ x) ∈ H :=
        (hzero _).mp (by rw [map_sub, hs, sub_self])
      exact ⟨(H.mkQ x, ⟨(x - s (H.mkQ x) : M), hx⟩), by
        change s (H.mkQ x) + (x - s (H.mkQ x)) = x
        abel⟩)
  have hsum (k : ℕ) (hk : k = 4 ∨ k = 6) :
      (∑' z : M, ((z : ℂ) ^ k)⁻¹) ∈ AlgNums := by
    let f : Q × L.lattice → ℂ := fun p ↦ ((p.2 - (-(s p.1 : ℂ))) ^ k)⁻¹
    have hnorm (q : Q) : Summable (fun l : L.lattice ↦ ‖f (q, l)‖) := by
      have h := ZLattice.summable_norm_sub_zpow L.lattice (-(k : ℤ))
        (by rcases hk with rfl | rfl <;> norm_num) (-(s q : ℂ))
      simpa only [f, zpow_neg, zpow_natCast, norm_inv, norm_pow] using h
    have hf : Summable f := Summable.of_norm
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
        ⟨hnorm, summable_of_hasFiniteSupport (Set.toFinite _)⟩)
    rw [← e.tsum_eq]
    change (∑' p : Q × L.lattice, (((s p.1 : ℂ) + p.2) ^ k)⁻¹) ∈ AlgNums
    have he : (fun p : Q × L.lattice ↦ (((s p.1 : ℂ) + p.2) ^ k)⁻¹) = f := by
      ext p
      simp [f, add_comm]
    rw [he, hf.tsum_prod, tsum_fintype]
    apply AlgNums.sum_mem
    intro q _
    change L.sumInvPow (-(s q : ℂ)) k ∈ AlgNums
    refine shifted_sum_algebraic L h₂ h₃ hn ?_ ?_ k hk
    · by_cases hq : q = 0
      · left; simp [s, hq]
      · right
        intro hq'
        have hs' : s q ∈ H := by
          change (s q : ℂ) ∈ L.lattice
          simpa using L.lattice.neg_mem hq'
        exact hq ((hs q).symm.trans ((hzero _).mpr hs'))
    · rw [mul_neg]
      exact L.lattice.neg_mem (hnM _ (s q).property)
  simp only [latticeDiscriminant, unpuncture _ 4 (by decide), unpuncture _ 6 (by decide)]
  apply mem_algebraicClosure_iff.mp
  exact AlgNums.sub_mem
    (AlgNums.pow_mem (AlgNums.mul_mem (mem_algebraicClosure_iff.mpr (alg_nat 60))
      (hsum 4 (Or.inl rfl))) 3)
    (AlgNums.mul_mem (mem_algebraicClosure_iff.mpr (alg_nat 27))
      (AlgNums.pow_mem (AlgNums.mul_mem (mem_algebraicClosure_iff.mpr (alg_nat 140))
        (hsum 6 (Or.inr rfl))) 2))

private def rescalePeriods (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    apply LinearIndependent.pair_iff.mp L.indep a b
    apply (mul_eq_zero.mp ?_).resolve_left hc
    rw [mul_add, mul_smul_comm, mul_smul_comm]
    exact hab

private lemma rescale_lattice (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    (rescalePeriods L c hc).lattice = L.lattice.map (LinearMap.mulLeft ℤ c) := by
  rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
  rfl

private lemma rescale_G (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (k : ℕ) :
    (rescalePeriods L c hc).G k = (c ^ k)⁻¹ * L.G k := by
  let N := (rescalePeriods L c hc).lattice
  let e : L.lattice ≃ N := Equiv.ofBijective
    (fun x ↦ ⟨c * x, by
      rw [show N = _ from rescale_lattice L c hc]
      exact Submodule.mem_map.mpr ⟨x, x.property, rfl⟩⟩) (by
    constructor
    · intro x y h
      apply Subtype.ext
      exact mul_left_cancel₀ hc (congrArg (fun z : N ↦ (z : ℂ)) h)
    · intro y
      have hy : (y : ℂ) ∈ L.lattice.map (LinearMap.mulLeft ℤ c) :=
        (rescale_lattice L c hc).le y.property
      obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩)
  unfold PeriodPair.G
  rw [← e.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro x
  change ((c * (x : ℂ)) ^ k)⁻¹ = _
  rw [mul_pow, mul_inv]

private lemma rescale_algebraic (L : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (hca : IsAlgebraic ℚ c) (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃) :
    IsAlgebraic ℚ (rescalePeriods L c hc).g₂ ∧ IsAlgebraic ℚ (rescalePeriods L c hc).g₃ := by
  have hc' := mem_algebraicClosure_iff.mpr hca
  constructor
  · have he : (rescalePeriods L c hc).g₂ = (c ^ 4)⁻¹ * L.g₂ := by
      unfold PeriodPair.g₂
      rw [rescale_G]
      ring
    rw [he]
    exact mem_algebraicClosure_iff.mp (AlgNums.mul_mem
      (AlgNums.inv_mem (AlgNums.pow_mem hc' 4)) (mem_algebraicClosure_iff.mpr h₂))
  · have he : (rescalePeriods L c hc).g₃ = (c ^ 6)⁻¹ * L.g₃ := by
      unfold PeriodPair.g₃
      rw [rescale_G]
      ring
    rw [he]
    exact mem_algebraicClosure_iff.mp (AlgNums.mul_mem
      (AlgNums.inv_mem (AlgNums.pow_mem hc' 6)) (mem_algebraicClosure_iff.mpr h₃))

private lemma rationalPeriods_eq (L : PeriodPair) :
    rationalPeriods L = Submodule.span ℚ {L.ω₁, L.ω₂} := by
  exact Submodule.span_span_of_tower ℤ ℚ _

private lemma rational_period_clear (L : PeriodPair) {x : ℂ} (hx : x ∈ rationalPeriods L) :
    ∃ n : ℕ, 0 < n ∧ (n : ℂ) * x ∈ L.lattice := by
  rw [rationalPeriods_eq, Submodule.mem_span_pair] at hx
  obtain ⟨a, b, rfl⟩ := hx
  have hcast (r : ℚ) : (r.den : ℂ) * (r : ℂ) = (r.num : ℂ) := by
    rw [Rat.cast_def]
    field_simp [show (r.den : ℂ) ≠ 0 by exact_mod_cast r.den_ne_zero]
  refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, PeriodPair.mem_lattice.mpr ?_⟩
  refine ⟨(b.den : ℤ) * a.num, (a.den : ℤ) * b.num, ?_⟩
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Algebra.smul_def]
  change (b.den : ℂ) * a.num * L.ω₁ + (a.den : ℂ) * b.num * L.ω₂ =
    (a.den : ℂ) * b.den * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂)
  linear_combination - (b.den : ℂ) * L.ω₁ * hcast a -
    (a.den : ℂ) * L.ω₂ * hcast b

private lemma finite_clear (M : Submodule ℤ ℂ) (s : Finset ℂ)
    (h : ∀ x ∈ s, ∃ n : ℕ, 0 < n ∧ (n : ℂ) * x ∈ M) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, (n : ℂ) * x ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert x s hxs ih =>
    obtain ⟨a, ha, hax⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨b, hb, hbs⟩ := ih fun z hz ↦ h z (Finset.mem_insert_of_mem hz)
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with he | hy
    · subst y
      simpa only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, ← mul_assoc,
        mul_comm (b : ℂ) (a : ℂ)] using M.smul_mem (b : ℤ) hax
    · simpa only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, ← mul_assoc] using
        M.smul_mem (a : ℤ) (hbs y hy)

theorem OMA.solution : type_of% @OMA.S_mo_135713.main := by
  classical
  intro L h₂ h₃ _ K _ _ _ hdim ι hCM ω hω hωne a ha
  let F : K →ₗ[ℚ] ℂ := (LinearMap.mulLeft ℚ ω).comp ι.toRatAlgHom.toLinearMap
  have hF (x : K) : F x = ω * ι x := rfl
  have hFle : LinearMap.range F ≤ rationalPeriods L := by
    rintro z ⟨x, rfl⟩
    have hx : ι x ∈ Set.range ι := ⟨x, rfl⟩
    rw [hCM] at hx
    rw [hF, mul_comm]
    exact hx ω hω
  have hFsur : LinearMap.range F = rationalPeriods L := by
    have hrange : Set.range (![L.ω₁, L.ω₂] : Fin 2 → ℂ) = {L.ω₁, L.ω₂} :=
      Matrix.range_cons_cons_empty _ _ _
    let b := Module.Basis.span (L.indep.restrict_scalars' ℚ)
    have hb : rationalPeriods L =
        Submodule.span ℚ (Set.range (![L.ω₁, L.ω₂] : Fin 2 → ℂ)) := by
      rw [hrange, rationalPeriods_eq]
    have : FiniteDimensional ℚ (rationalPeriods L) := by
      rw [hb]
      exact Module.Finite.of_basis b
    apply Submodule.eq_of_le_of_finrank_le hFle
    rw [LinearMap.finrank_range_of_inj (f := F)
        (fun x y he ↦ ι.injective (mul_left_cancel₀ hωne he)), hdim, hb]
    simp [Module.finrank_eq_card_basis b]
  let I : Submodule ℤ K := a.coeToSubmodule.restrictScalars ℤ
  let M : Submodule ℤ ℂ := I.map (F.restrictScalars ℤ)
  have hMF : (M : Set ℂ) = (fun x : K ↦ ω * ι x) '' (a : Set K) := rfl
  have hMfg : M.FG :=
    (Submodule.FG.restrictScalars (a.fg_of_isNoetherianRing le_rfl)).map _
  have hMle (z : ℂ) (hz : z ∈ M) : z ∈ rationalPeriods L := by
    obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hz
    exact hFle ⟨x, rfl⟩
  obtain ⟨y, hy, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr ha)
  have ha_clear (x : K) : ∃ n : ℕ, 0 < n ∧ n • x ∈ I := by
    have hxy : IsAlgebraic ℤ (x / y) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
        (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x / y))
    obtain ⟨d, hd, hInt⟩ := hxy.exists_integral_multiple
    let t : NumberField.RingOfIntegers K := ⟨d • (x / y), hInt⟩
    have htx : t • y = d • x := by
      change (d • (x / y)) * y = d • x
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_assoc, div_mul_cancel₀ _ hyne]
    have hdx : d • x ∈ I := htx ▸ a.coeToSubmodule.smul_mem t hy
    refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
    have he : ((d.natAbs : ℤ) • x) ∈ I := by
      rcases le_total 0 d with h | h
      · simpa only [Int.natAbs_of_nonneg h] using hdx
      · rw [Int.ofNat_natAbs_of_nonpos h, neg_smul]
        exact I.neg_mem hdx
    simpa only [natCast_zsmul] using he
  have hclear (z : ℂ) (hz : z ∈ rationalPeriods L) :
      ∃ n : ℕ, 0 < n ∧ (n : ℂ) * z ∈ M := by
    rw [← hFsur] at hz
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨n, hn, hx⟩ := ha_clear x
    refine ⟨n, hn, Submodule.mem_map.mpr ⟨n • x, hx, ?_⟩⟩
    change F (n • x) = _
    rw [map_nsmul, nsmul_eq_mul]
  obtain ⟨d, hd, hdM⟩ := finite_clear M {L.ω₁, L.ω₂} (fun z hz ↦
    hclear z (Submodule.subset_span (by
      change z ∈ Submodule.span ℤ {L.ω₁, L.ω₂}
      exact Submodule.subset_span (by simpa using hz))))
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let N := rescalePeriods L (d : ℂ) hdne
  have hN : N.lattice = L.lattice.map (LinearMap.mulLeft ℤ (d : ℂ)) :=
    rescale_lattice L _ _
  have hNM : N.lattice ≤ M := by
    rw [hN, Submodule.map_le_iff_le_comap, PeriodPair.lattice, Submodule.span_le]
    intro z hz
    exact hdM z (by simpa using hz)
  let H := N.lattice.comap M.subtype
  let Q := M ⧸ H
  have hfin : Finite Q := by
    have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hMfg
    apply Module.finite_of_fg_torsion Q
    intro q
    obtain ⟨z, rfl⟩ := H.mkQ_surjective q
    obtain ⟨m, hm, hz⟩ := rational_period_clear L (hMle z z.property)
    have hmd : (m * d : ℕ) ≠ 0 := (Nat.mul_pos hm hd).ne'
    refine ⟨⟨(m * d : ℕ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hmd)⟩, ?_⟩
    change (↑(m * d : ℕ) : ℤ) • H.mkQ z = 0
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero H).mpr
    change ((↑(m * d : ℕ) : ℤ) • (z : ℂ)) ∈ N.lattice
    rw [hN]
    refine Submodule.mem_map.mpr ⟨(m : ℂ) * z, hz, ?_⟩
    change (d : ℂ) * ((m : ℂ) * (z : ℂ)) = (↑(m * d : ℕ) : ℤ) • (z : ℂ)
    rw [natCast_zsmul, nsmul_eq_mul, Nat.cast_mul]
    ring
  let n := Nat.card Q
  have hn : 0 < n := Nat.card_pos
  have hnN (z : ℂ) (hz : z ∈ M) : (n : ℂ) * z ∈ N.lattice := by
    let x : M := ⟨z, hz⟩
    have hq : n • H.mkQ x = 0 := card_nsmul_eq_zero'
    rw [← map_nsmul] at hq
    have hx := (Submodule.Quotient.mk_eq_zero H).mp hq
    change (n • z : ℂ) ∈ N.lattice at hx
    simpa only [nsmul_eq_mul] using hx
  obtain ⟨hN₂, hN₃⟩ := rescale_algebraic L _ hdne (alg_nat d) h₂ h₃
  rw [← hMF]
  exact superlattice_discriminant N hN₂ hN₃ M hNM hfin n hn hnN
