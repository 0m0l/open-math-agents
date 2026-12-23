import OMAStatements.S_mo_144878

/- Crux. For every complex Banach space X, every analytic C₀-semigroup T
on X, every complex submodule D of X, and every pair A, B : D →ₗ[ℂ] X,
assume A is the generator of T on D and B is graph compact relative to A.
There exist real σ₀ > 0, K > 0, and 0 < q < 1 such that for every z : ℂ
with Re z ≥ σ₀, every real 0 < e ≤ 1, and every k : ℕ, writing
R = (z - A)⁻¹ and L = B T(e) R, we have ‖L^k‖ ≤ K q^k and
‖R² L^k + ∑ j < k, R L^j (L R) L^(k-1-j)‖ ≤ K q^k / ‖z‖².
The second expression is the negative complex derivative of R L^k.
Graph compactness controls the square of L uniformly in e. The derivative
estimate supplies the integrable Fourier transform of the first time moment. -/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace OMA.S_mo_144878

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

private theorem eventually_norm_lt_on_compact {ι : Type*} {l : Filter ι}
    {L : ι → X →L[𝕜] X} {K : Set X} (hK : IsCompact K)
    {M : ℝ} (hM : ∀ᶠ i in l, ‖L i‖ ≤ M) (hM₀ : 0 ≤ M)
    (hL : ∀ x ∈ K, Tendsto (fun i => L i x) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, ‖L i x‖ < ε := by
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨J, hJK, hJ, hcover⟩ := hK.finite_cover_balls hδ
  have hev : ∀ᶠ i in l, ∀ y ∈ J, ‖L i y‖ < ε / 2 := by
    apply (Filter.eventually_all_finite hJ).2
    intro y hy
    exact Metric.tendsto_nhds.mp (hL y (hJK hy)) (ε / 2) (half_pos hε) |>.mono
      (fun _ h => by simpa [dist_zero_right] using h)
  filter_upwards [hM, hev] with i hi hJsmall x hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨hyJ, hxy⟩ := mem_iUnion.mp hy
  have hxy' : ‖x - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hxy
  have hbound : ‖L i (x - y)‖ < ε / 2 := by
    calc
      ‖L i (x - y)‖ ≤ ‖L i‖ * ‖x - y‖ := (L i).le_opNorm _
      _ ≤ M * δ := mul_le_mul hi hxy'.le (norm_nonneg _) hM₀
      _ < (M + 1) * δ := by gcongr; linarith
      _ = ε / 2 := by dsimp [δ]; field_simp
  rw [← sub_add_cancel x y, map_add]
  exact (norm_add_le _ _).trans_lt (by linarith [hJsmall y hyJ])

private theorem compact_sq_tendsto {ι : Type*} {l : Filter ι}
    {L : ι → X →L[𝕜] X} {K : Set X} (hK : IsCompact K)
    {M : ℝ} (hM : ∀ᶠ i in l, ‖L i‖ ≤ M) (hM₀ : 0 ≤ M)
    (hL : ∀ x ∈ K, Tendsto (fun i => L i x) l (𝓝 0))
    (himage : ∀ᶠ i in l, ∀ x, ‖x‖ = 1 → L i x ∈ K) :
    Tendsto (fun i => L i ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_norm_lt_on_compact hK hM hM₀ hL (half_pos hε), himage]
    with i hi hKi
  rw [dist_zero_right]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le ?_) (by linarith)
  intro x hx
  rw [pow_two, ContinuousLinearMap.mul_apply]
  exact (hi _ (hKi x hx)).le

private theorem graph_bound {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X}
    (hB : GraphCompact A B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : D, ‖B x‖ ≤ M * (‖(x : X)‖ + ‖A x‖) := by
  obtain ⟨C, hC⟩ := hB.isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · let r := ‖(x : X)‖ + ‖A x‖
    have hr : 0 < r := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (by exact_mod_cast hx)) (norm_nonneg _)
    let y : D := ((r⁻¹ : ℝ) : 𝕜) • x
    have hy : ‖(y : X)‖ + ‖A y‖ ≤ 1 := by
      change ‖((r⁻¹ : ℝ) : 𝕜) • (x : X)‖ + ‖A (((r⁻¹ : ℝ) : 𝕜) • x)‖ ≤ 1
      rw [map_smul, norm_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.mpr hr.le), ← mul_add]
      change r⁻¹ * r ≤ 1
      simp [hr.ne']
    have hCy := hC (B y) (subset_closure ⟨y, hy, rfl⟩)
    have heq : ‖B y‖ = r⁻¹ * ‖B x‖ := by
      dsimp [y]
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [heq, inv_mul_eq_div] at hCy
    exact (div_le_iff₀ hr).1 (hCy.trans (le_max_left _ _))

private theorem semigroup_apply_deriv {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) {t : ℝ} (ht : 0 < t) (x : X) :
    HasDerivAt (fun u => T u x) (deriv T t x) t := by
  have hdiff : DifferentiableAt ℝ T t :=
    (hT.2.2.2.1 t ht).differentiableAt (Ioi_mem_nhds ht)
  exact ((ContinuousLinearMap.apply 𝕜 X x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    hdiff.hasDerivAt

private theorem semigroup_mem_domain {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    {t : ℝ} (ht : 0 < t) (x : X) :
    ∃ hx : T t x ∈ D, A ⟨T t x, hx⟩ = deriv T t x := by
  apply (hA _ _).mp
  have hs : HasDerivAt (fun u => T u x) (deriv T t x) (0 + t) := by
    simpa using semigroup_apply_deriv hT ht x
  exact (hs.comp_add_const 0 t).hasDerivWithinAt.congr_of_mem (fun u hu => by
    change T u (T t x) = T (u + t) x
    rw [hT.2.1 u t hu ht.le, ContinuousLinearMap.comp_apply]) (mem_Ici.mpr le_rfl)

private theorem semigroup_deriv_translate {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (x : X) :
    deriv T (a + b) x = deriv T a (T b x) := by
  have h : HasDerivAt (fun u => T u x) (deriv T a (T b x)) (a + b) := by
    have hshift : HasDerivAt (fun u => T u (T b x)) (deriv T a (T b x)) (a + b - b) := by
      simpa using semigroup_apply_deriv hT ha (T b x)
    refine (hshift.comp_sub_const (a + b) b).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show b < a + b by linarith)] with u hu
    change T u x = T (u - b) (T b x)
    have hu' : 0 ≤ u - b := sub_nonneg.mpr hu.le
    rw [← ContinuousLinearMap.comp_apply, ← hT.2.1 _ _ hu' hb, sub_add_cancel]
  exact (semigroup_apply_deriv hT (by linarith) x).unique h

private theorem semigroup_continuous_deriv {T : ℝ → X →L[𝕜] X} (hT : IsAnalyticC0 T) :
    ContinuousOn (deriv T) (Ioi 0) := by
  intro t ht
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hf : ContinuousAt (fun u => (deriv T a).comp (T (u - a))) t := by
    have hc : ContinuousAt T (t - a) :=
      (hT.2.2.2.1.continuousOn (t - a) (sub_pos.mpr hat)).continuousAt
        (Ioi_mem_nhds (sub_pos.mpr hat))
    have hshift : ContinuousAt (fun u : ℝ => u - a) t :=
      (continuous_id.sub continuous_const).continuousAt
    have hc' : ContinuousAt (fun u : ℝ => T (u - a)) t :=
      hc.comp_of_eq hshift rfl
    exact continuousAt_const.clm_comp hc'
  apply (hf.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hat] with u hu
  ext x
  have he := semigroup_deriv_translate hT ha (sub_nonneg.mpr hu.le) x
  rw [show a + (u - a) = u by ring] at he
  exact he.symm

private theorem semigroup_domain_dense {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A) :
    Dense (D : Set X) := by
  intro x
  have hlim : Tendsto (fun t => T t x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hc := hT.2.2.1 x 0 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    have he := (hc.mono Ioi_subset_Ici_self).tendsto
    simpa [hT.1] using he
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  exact subset_closure (semigroup_mem_domain hT hA ht x).choose

private theorem semigroup_domain_orbit_deriv {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (x : D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => T u (x : X)) (T t (A x)) t := by
  have h0 := (hA (x : X) (A x)).mpr ⟨x.property, rfl⟩
  have hr := ((T t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h0
  have hd : HasDerivWithinAt (fun u => T (t + u) (x : X)) (T t (A x)) (Ici 0) 0 := by
    apply hr.congr_of_mem (fun u hu => ?_) (mem_Ici.mpr le_rfl)
    change T (t + u) (x : X) = T t (T u (x : X))
    rw [hT.2.1 _ _ ht.le hu, ContinuousLinearMap.comp_apply]
  have hs : HasDerivAt (fun u => T u (x : X)) (deriv T t (x : X)) (t + 0) := by
    simpa using semigroup_apply_deriv hT ht (x : X)
  have hd' := (hs.comp_const_add t 0).hasDerivWithinAt (s := Ici 0)
  rw [← hd.derivWithin (uniqueDiffWithinAt_Ici 0), hd'.derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact semigroup_apply_deriv hT ht _

private theorem semigroup_domain_invariant {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (x : D) {t : ℝ} (ht : 0 ≤ t) :
    ∃ hx : T t (x : X) ∈ D, A ⟨T t (x : X), hx⟩ = T t (A x) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simpa [hT.1] using (show ∃ hx : (x : X) ∈ D, A ⟨(x : X), hx⟩ = A x from
      ⟨x.property, rfl⟩)
  · obtain ⟨hx, hAx⟩ := semigroup_mem_domain hT hA ht' (x : X)
    exact ⟨hx, hAx.trans ((semigroup_apply_deriv hT ht' (x : X)).unique
      (semigroup_domain_orbit_deriv hT hA x ht'))⟩

private theorem semigroup_locally_bounded [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) (a : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 a, ‖T t‖ ≤ M := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun t : Icc (0 : ℝ) a => T t) fun x => by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
      ((hT.2.2.1 x).norm.mono (Icc_subset_Ici_self : Icc (0 : ℝ) a ⊆ Ici 0))
    exact ⟨C, fun t => hC ⟨t, t.property, rfl⟩⟩
  exact ⟨max C 1, le_max_right _ _, fun t ht => (hC ⟨t, ht⟩).trans (le_max_left _ _)⟩

private theorem graph_compact_scaled {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X}
    (hB : GraphCompact A B) {c : ℝ} (hc : 0 < c) :
    ∃ K : Set X, IsCompact K ∧ ∀ y : D, ‖(y : X)‖ + ‖A y‖ ≤ c → B y ∈ K := by
  refine ⟨(fun x : X => (c : 𝕜) • x) '' closure
    (B '' {x : D | ‖(x : X)‖ + ‖A x‖ ≤ 1}), hB.image (continuous_const.smul continuous_id), ?_⟩
  intro y hy
  let z : D := ((c⁻¹ : ℝ) : 𝕜) • y
  have hz : ‖(z : X)‖ + ‖A z‖ ≤ 1 := by
    change ‖((c⁻¹ : ℝ) : 𝕜) • (y : X)‖ + ‖A (((c⁻¹ : ℝ) : 𝕜) • y)‖ ≤ 1
    rw [map_smul, norm_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hc.le), ← mul_add]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hc.le)).trans (by simp [hc.ne'])
  refine ⟨B z, subset_closure ⟨z, hz, rfl⟩, ?_⟩
  dsimp [z]
  rw [map_smul, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc.ne', RCLike.ofReal_one, one_smul]

private theorem graph_compact_sq {ι : Type*} {l : Filter ι} {D : Submodule 𝕜 X}
    {A B : D →ₗ[𝕜] X} (hB : GraphCompact A B) {R : ι → X → D}
    {L : ι → X →L[𝕜] X} (hLR : ∀ i x, L i x = B (R i x)) {c : ℝ} (hc : 0 < c)
    (hR : ∀ᶠ i in l, ∀ x, ‖(R i x : X)‖ + ‖A (R i x)‖ ≤ c * ‖x‖)
    (hL : ∀ x, Tendsto (fun i => L i x) l (𝓝 0)) :
    Tendsto (fun i => L i ^ 2) l (𝓝 0) := by
  obtain ⟨K, hK, hKR⟩ := graph_compact_scaled hB hc
  obtain ⟨M, hM, hMB⟩ := graph_bound hB
  refine compact_sq_tendsto hK ?_ (mul_nonneg hM hc.le) (fun x _ => hL x) ?_
  · filter_upwards [hR] with i hi
    refine (L i).opNorm_le_bound (mul_nonneg hM hc.le) fun x => ?_
    rw [hLR, mul_assoc]
    exact (hMB _).trans (mul_le_mul_of_nonneg_left (hi x) hM)
  · filter_upwards [hR] with i hi x hx
    rw [hLR]
    apply hKR
    simpa [hx] using hi x

private theorem generator_graph_iff {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A) (x y : X) :
    (x, y) ∈ (⟨D, A⟩ : X →ₗ.[𝕜] X).graph ↔ ∀ t > 0, deriv T t x = T t y := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z, rfl, rfl⟩ t ht
    exact (semigroup_apply_deriv hT ht (z : X)).unique (semigroup_domain_orbit_deriv hT hA z ht)
  · intro h
    have hc := hT.2.2.1 x 0 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    have hd : DifferentiableOn ℝ (fun t => T t x) (Ioi 0) :=
      fun t ht => (semigroup_apply_deriv hT ht x).differentiableAt.differentiableWithinAt
    have hl : Tendsto (fun t => deriv (fun s => T s x) t) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      have hcy := hT.2.2.1 y 0 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
      have hlim : Tendsto (fun t => T t y) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
        simpa [hT.1] using (hcy.mono Ioi_subset_Ici_self).tendsto
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      rw [(semigroup_apply_deriv hT ht x).deriv, h t ht]
    obtain ⟨hx, hy⟩ := (hA x y).mp (hasDerivWithinAt_Ici_of_tendsto_deriv hd
      (hc.mono Ioi_subset_Ici_self) self_mem_nhdsWithin hl)
    exact ⟨⟨x, hx⟩, rfl, hy⟩

private theorem generator_graph_closed {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A) :
    IsClosed ((⟨D, A⟩ : X →ₗ.[𝕜] X).graph : Set (X × X)) := by
  have heq : ((⟨D, A⟩ : X →ₗ.[𝕜] X).graph : Set (X × X)) =
      ⋂ t : Ioi (0 : ℝ), {p : X × X | deriv T t p.1 = T t p.2} := by
    ext ⟨x, y⟩
    rw [SetLike.mem_coe, generator_graph_iff hT hA, mem_iInter]
    exact ⟨fun h t => h t t.property, fun h t ht => h ⟨t, ht⟩⟩
  rw [heq]
  exact isClosed_iInter fun t => isClosed_eq ((deriv T t).continuous.comp continuous_fst)
    ((T t).continuous.comp continuous_snd)

private def graphDomainMap {D : Submodule 𝕜 X} (A : D →ₗ[𝕜] X) :
    (⟨D, A⟩ : X →ₗ.[𝕜] X).graph →ₗ[𝕜] D :=
  ((LinearMap.fst 𝕜 X X).comp (⟨D, A⟩ : X →ₗ.[𝕜] X).graph.subtype).codRestrict D fun p => by
    obtain ⟨y, hy, _⟩ := (LinearPMap.mem_graph_iff _).mp p.property
    change (p : X × X).1 ∈ D
    rw [← hy]
    exact y.property

private theorem graphDomainMap_apply_snd {D : Submodule 𝕜 X} (A : D →ₗ[𝕜] X)
    (p : (⟨D, A⟩ : X →ₗ.[𝕜] X).graph) : A (graphDomainMap A p) = (p : X × X).2 := by
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).mp p.property
  have heq : graphDomainMap A p = y := Subtype.ext hy.symm
  rwa [heq]

private noncomputable def graphPerturbation {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X}
    (hB : GraphCompact A B) : (⟨D, A⟩ : X →ₗ.[𝕜] X).graph →L[𝕜] X :=
  (B.comp (graphDomainMap A)).mkContinuous (2 * (graph_bound hB).choose) fun p => by
    obtain ⟨hM, hMB⟩ := (graph_bound hB).choose_spec
    change ‖B (graphDomainMap A p)‖ ≤ 2 * (graph_bound hB).choose * ‖p‖
    have h := hMB (graphDomainMap A p)
    rw [graphDomainMap_apply_snd] at h
    change ‖B (graphDomainMap A p)‖ ≤
      (graph_bound hB).choose * (‖(p : X × X).1‖ + ‖(p : X × X).2‖) at h
    refine h.trans ?_
    rw [mul_comm 2, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hM

private theorem geometric_even_odd {F : Type*} [NormedRing F] [NormOneClass F]
    {L : F} {q M : ℝ} (hL : ‖L ^ 2‖ ≤ q) (hM : ‖L‖ ≤ M) :
    ∀ n : ℕ, ‖L ^ (2 * n)‖ ≤ q ^ n ∧ ‖L ^ (2 * n + 1)‖ ≤ q ^ n * M := by
  have hq : 0 ≤ q := (norm_nonneg _).trans hL
  intro n
  have heven : ‖L ^ (2 * n)‖ ≤ q ^ n := by
    rw [pow_mul]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hL _)
  exact ⟨heven, by
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul heven hM (norm_nonneg _) (pow_nonneg hq _))⟩

private noncomputable def timePerturbation {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) {t : ℝ} (ht : 0 < t) : X →L[𝕜] X :=
  (graphPerturbation hB).comp <| ((T t).prod (deriv T t)).codRestrict _ fun x => by
    obtain ⟨hx, hAx⟩ := semigroup_mem_domain hT hA ht x
    exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨T t x, hx⟩, rfl, hAx⟩

private theorem timePerturbation_apply {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) {t : ℝ} (ht : 0 < t) (x : X) (hx : T t x ∈ D) :
    timePerturbation hT hA hB ht x = B ⟨T t x, hx⟩ := rfl

open Classical in
private theorem continuousOn_graph_apply {G : Submodule 𝕜 (X × X)}
    {ι : Type*} [TopologicalSpace ι] {I : Set ι} {f g : ι → X}
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (h : ∀ i ∈ I, (f i, g i) ∈ G)
    (C : G →L[𝕜] X) :
    ContinuousOn (fun i => if hi : i ∈ I then C ⟨(f i, g i), h i hi⟩ else 0) I := by
  classical
  rw [continuousOn_iff_continuous_restrict]
  have hl : Continuous (fun i : I => (⟨(f i, g i), h i i.property⟩ : G)) :=
    ((hf.prodMk hg).restrict).subtype_mk _
  simpa only [restrict_def, Subtype.property, ↓reduceDIte, Function.comp_def] using
    C.continuous.comp hl

private theorem dysonKernel_eq_timePerturbation {T F : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) {t s : ℝ} (hs : s < t) (x : X) :
    dysonKernel T B F t x s = F s (timePerturbation hT hA hB (sub_pos.mpr hs) x) := by
  classical
  have hx := (semigroup_mem_domain hT hA (sub_pos.mpr hs) x).choose
  rw [dysonKernel, dif_pos hx, timePerturbation_apply _ _ _ _ _ hx]

private theorem dysonKernel_continuousOn {T F : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B)
    (hF : ∀ y, ContinuousOn (fun s => F s y) (Ici 0))
    (hFb : ∀ a, ∃ M : ℝ, ∀ s ∈ Icc 0 a, ‖F s‖ ≤ M)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (x : X) :
    ContinuousOn (dysonKernel T B F t x) (Icc 0 u) := by
  classical
  have hm : MapsTo (fun s : ℝ => t - s) (Icc 0 u) (Ioi 0) :=
    fun s hs => sub_pos.mpr (lt_of_le_of_lt hs.2 hut)
  have hshift : ContinuousOn (fun s : ℝ => t - s) (Icc 0 u) :=
    (continuous_const.sub continuous_id).continuousOn
  have hct : ContinuousOn (fun s => T (t - s) x) (Icc 0 u) :=
    ((hT.2.2.1 x).mono Ioi_subset_Ici_self).comp hshift hm
  have hcd : ContinuousOn (fun s => deriv T (t - s) x) (Icc 0 u) :=
    (((ContinuousLinearMap.apply 𝕜 X x).continuous).comp_continuousOn
      (semigroup_continuous_deriv hT)).comp hshift hm
  have hg : ∀ s ∈ Icc 0 u, (T (t - s) x, deriv T (t - s) x) ∈
      (⟨D, A⟩ : X →ₗ.[𝕜] X).graph := by
    intro s hs
    obtain ⟨hx, hAx⟩ := semigroup_mem_domain hT hA (hm hs) x
    exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨_, hx⟩, rfl, hAx⟩
  let g := fun s : ℝ => if hs : s ∈ Icc 0 u then graphPerturbation hB ⟨_, hg s hs⟩ else 0
  have hgc : ContinuousOn g (Icc 0 u) := by
    refine (continuousOn_graph_apply hct hcd hg (graphPerturbation hB)).congr ?_
    intro r hr
    simp only [g, dif_pos hr]
  refine ContinuousOn.congr (f := fun s => F s (g s)) ?_ ?_
  · intro s hs
    obtain ⟨M, hM⟩ := hFb u
    have hdiff : Tendsto (fun r => F r (g r - g s)) (𝓝[Icc 0 u] s) (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun r => max M 0 * ‖g r - g s‖)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact ((F r).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hM r hr).trans (le_max_left _ _)) (norm_nonneg _))
      · have hv := ((hgc s hs).tendsto.sub_const (g s)).norm.const_mul (max M 0)
        simpa using hv
    have hconst := ((hF (g s)).mono Icc_subset_Ici_self s hs).tendsto
    have hadd := hdiff.add hconst
    change Tendsto (fun r => F r (g r)) _ _
    simpa only [map_sub, sub_add_cancel, zero_add] using hadd
  · intro s hs
    have hst := lt_of_le_of_lt hs.2 hut
    rw [dysonKernel_eq_timePerturbation hT hA hB hst x]
    simp only [g, dif_pos hs]
    rfl

private theorem semigroup_orbit_prod_deriv {T F : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hF : IsAnalyticC0 F)
    (hFA : HasGenerator F D (A + B)) {t s : ℝ} (hs : 0 < s) (hst : s < t) (x : X) :
    HasDerivAt (fun r => F r (T (t - r) x)) (dysonKernel T B F t x s) s := by
  classical
  obtain ⟨hx, hAx⟩ := semigroup_mem_domain hT hA (sub_pos.mpr hst) x
  let y : D := ⟨T (t - s) x, hx⟩
  have hdF : DifferentiableAt ℝ F s :=
    (hF.2.2.2.1 s hs).differentiableAt (Ioi_mem_nhds hs)
  let R := (ContinuousLinearMap.restrictScalarsIsometry 𝕜 X X ℝ ℝ).toContinuousLinearMap
  have hleft := R.hasFDerivAt.comp_hasDerivAt s hdF.hasDerivAt
  have hright := (semigroup_apply_deriv hT (sub_pos.mpr hst) x).comp_const_sub t s
  have hf := hleft.clm_apply hright
  have hFy : deriv F s (y : X) = F s ((A + B) y) :=
    (semigroup_apply_deriv hF hs (y : X)).unique (semigroup_domain_orbit_deriv hF hFA y hs)
  change HasDerivAt (fun r => F r (T (t - r) x))
    (deriv F s (T (t - s) x) + F s (-(deriv T (t - s) x))) s at hf
  rw [show T (t - s) x = (y : X) by rfl, hFy, ← hAx, map_neg, LinearMap.add_apply, map_add,
    add_assoc, add_comm (F s (B y)), ← add_assoc, add_neg_cancel, zero_add] at hf
  rwa [dysonKernel, dif_pos hx]

private theorem semigroup_nsmul {T : ℝ → X →L[𝕜] X} (hT : IsAnalyticC0 T)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : T ((n : ℝ) * s) = T s ^ n := by
  induction n with
  | zero => simpa [ContinuousLinearMap.one_def] using hT.1
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hT.2.1 _ _ (mul_nonneg (Nat.cast_nonneg _) hs) hs,
      ih, pow_succ]
    rfl

private theorem semigroup_exp_bound [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) :
    ∃ M ω : ℝ, 1 ≤ M ∧ 0 ≤ ω ∧ ∀ t ≥ 0, ‖T t‖ ≤ M * Real.exp (ω * t) := by
  obtain ⟨M, hM, hMT⟩ := semigroup_locally_bounded hT 1
  refine ⟨M, Real.log M, hM, Real.log_nonneg hM, fun t ht => ?_⟩
  let n := ⌊t⌋₊ + 1
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have htn : t ≤ n := by exact (Nat.lt_floor_add_one t).le.trans_eq (by simp [n])
  have hnt : (n : ℝ) ≤ t + 1 := by
    simpa [n] using Nat.floor_le ht
  let s := t / n
  have hs : 0 ≤ s := div_nonneg ht hn.le
  have hs1 : s ≤ 1 := (div_le_iff₀ hn).2 (by simpa using htn)
  have heq : (n : ℝ) * s = t := by
    dsimp [s]
    field_simp
  have hTp (m : ℕ) : ‖T s ^ m‖ ≤ M ^ m := by
    induction m with
    | zero => simpa [ContinuousLinearMap.one_def] using (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := X))
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul ih (hMT s ⟨hs, hs1⟩) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM) _))
  calc
    ‖T t‖ = ‖T s ^ n‖ := by rw [← semigroup_nsmul hT hs, heq]
    _ ≤ M ^ n := hTp n
    _ = Real.exp ((n : ℝ) * Real.log M) := by
      rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hM)]
    _ ≤ Real.exp ((t + 1) * Real.log M) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnt (Real.log_nonneg hM))
    _ = M * Real.exp (Real.log M * t) := by
      rw [add_mul, one_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hM), mul_comm t, mul_comm]

private theorem semigroup_deriv_exp_bound [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) {M ω : ℝ} (hM : 1 ≤ M) (hω : 0 ≤ ω)
    (hTn : ∀ t ≥ 0, ‖T t‖ ≤ M * Real.exp (ω * t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, ‖deriv T t‖ ≤ C * (1 + t⁻¹) * Real.exp (ω * t) := by
  obtain ⟨C, hC⟩ := hT.2.2.2.2
  have hC₀ : 0 ≤ C := (mul_nonneg zero_le_one (norm_nonneg _)).trans (hC 1 ⟨zero_lt_one, le_rfl⟩)
  refine ⟨C * M, mul_nonneg hC₀ (zero_le_one.trans hM), fun t ht => ?_⟩
  by_cases ht1 : t ≤ 1
  · have hh : ‖deriv T t‖ ≤ C / t :=
      (le_div_iff₀ ht).2 (by simpa [mul_comm] using hC t ⟨ht, ht1⟩)
    apply hh.trans
    rw [div_eq_mul_inv]
    have h₁ : t⁻¹ ≤ M * (1 + t⁻¹) := by
      calc
        t⁻¹ ≤ 1 + t⁻¹ := by linarith
        _ ≤ M * (1 + t⁻¹) := by nlinarith [inv_nonneg.mpr ht.le]
    have h₂ : 1 ≤ Real.exp (ω * t) := Real.one_le_exp (mul_nonneg hω ht.le)
    calc
      C * t⁻¹ ≤ C * (M * (1 + t⁻¹)) := mul_le_mul_of_nonneg_left h₁ hC₀
      _ ≤ C * M * (1 + t⁻¹) * Real.exp (ω * t) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) h₂
  · have ht1' : 0 ≤ t - 1 := by linarith
    have hd : deriv T t = (deriv T 1).comp (T (t - 1)) := by
      ext x
      have he := semigroup_deriv_translate hT zero_lt_one ht1' x
      simpa only [show 1 + (t - 1) = t by ring, ContinuousLinearMap.comp_apply] using he
    have hC' : ‖deriv T 1‖ ≤ C := by simpa using hC 1 ⟨zero_lt_one, le_rfl⟩
    have hfac : Real.exp (ω * (t - 1)) ≤ Real.exp (ω * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hω)
    calc
      ‖deriv T t‖ ≤ ‖deriv T 1‖ * ‖T (t - 1)‖ := by
        rw [hd]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * (M * Real.exp (ω * (t - 1))) :=
        mul_le_mul hC' (hTn _ ht1') (norm_nonneg _) hC₀
      _ ≤ C * M * (1 + t⁻¹) * Real.exp (ω * t) := by
        rw [← mul_assoc C M]
        have hCM : 0 ≤ C * M := mul_nonneg hC₀ (zero_le_one.trans hM)
        have hR : 1 ≤ 1 + t⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr ht.le)
        exact mul_le_mul (le_mul_of_one_le_right hCM hR) hfac (by positivity) (by positivity)

private theorem tendsto_clm_apply_of_bound {ι : Type*} {l : Filter ι}
    {F : ι → X →L[𝕜] X} {g : ι → X} {y z : X} {M : ℝ}
    (hF : Tendsto (fun i => F i y) l (𝓝 z)) (hg : Tendsto g l (𝓝 y))
    (hM : ∀ᶠ i in l, ‖F i‖ ≤ M) :
    Tendsto (fun i => F i (g i)) l (𝓝 z) := by
  have hdiff : Tendsto (fun i => F i (g i - y)) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => M * ‖g i - y‖)
    · exact hM.mono fun i hi => ((F i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    · simpa using (hg.sub_const y).norm.const_mul M
  simpa only [map_sub, sub_add_cancel, zero_add] using hdiff.add hF

private theorem variation_of_constants [CompleteSpace X] {T F : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (hF : IsAnalyticC0 F)
    (hFA : HasGenerator F D (A + B)) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    HasStrongIntegral (dysonKernel T B F t x) t (F t x - T t x) := by
  refine ⟨fun he => ?_, fun ht' => ?_⟩
  · simp [he, hF.1, hT.1]
  have hFb := semigroup_locally_bounded hF
  have hint : ∀ u ∈ Ico 0 t, IntervalIntegrable (dysonKernel T B F t x) volume 0 u := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.1]
    exact dysonKernel_continuousOn hT hA hB hF.2.2.1
      (fun a => by obtain ⟨M, _, hM⟩ := hFb a; exact ⟨M, hM⟩) hu.1 hu.2 x
  refine ⟨hint, ?_⟩
  have heq (u : ℝ) (hu : u ∈ Ico 0 t) :
      (∫ s in 0..u, dysonKernel T B F t x s) = F u (T (t - u) x) - T t x := by
    have hcont : ContinuousOn (fun s => F s (T (t - s) x)) (Icc 0 u) := by
      intro s hs
      obtain ⟨M, _, hM⟩ := hFb u
      have hg : ContinuousOn (fun r => T (t - r) x) (Icc 0 u) :=
        (hT.2.2.1 x).comp ((continuous_const.sub continuous_id).continuousOn)
          (fun r hr => sub_nonneg.mpr (hr.2.trans hu.2.le))
      exact tendsto_clm_apply_of_bound
        (((hF.2.2.1 (T (t - s) x)).mono Icc_subset_Ici_self s hs).tendsto)
        ((hg s hs).tendsto) (by filter_upwards [self_mem_nhdsWithin] with r hr using hM r hr)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont
      (fun s hs => semigroup_orbit_prod_deriv hT hA hF hFA hs.1 (hs.2.trans hu.2) x) (hint u hu)
    simpa [hF.1] using hi
  have hh : Tendsto (fun u : ℝ => t - u) (𝓝[<] t) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hu : Tendsto (fun u : ℝ => u) (𝓝[<] t) (𝓝 t) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := t)).sub hu
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_nonneg.mpr (mem_Iio.mp hu).le
  have hg : Tendsto (fun u => T (t - u) x) (𝓝[<] t) (𝓝 x) := by
    simpa [Function.comp_def, hT.1] using ((hT.2.2.1 x) 0 (mem_Ici.mpr le_rfl)).tendsto.comp hh
  have hf : Tendsto (fun u => F u x) (𝓝[<] t) (𝓝 (F t x)) :=
    (((hF.2.2.2.1 t ht').differentiableAt (Ioi_mem_nhds ht')).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨M, _, hM⟩ := hFb t
  have hbound : ∀ᶠ u in 𝓝[<] t, ‖F u‖ ≤ M := by
    filter_upwards [Ioo_mem_nhdsLT ht'] with u hu using hM u ⟨hu.1.le, hu.2.le⟩
  apply ((tendsto_clm_apply_of_bound hf hg hbound).sub_const (T t x)).congr'
  filter_upwards [Ioo_mem_nhdsLT ht'] with u hu using (heq u ⟨hu.1.le, hu.2⟩).symm

private theorem orbit_integrable [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) (x : X) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => T r x) volume a b :=
  ((hT.2.2.1 x).mono (by rw [uIcc_of_le hab]; exact fun _ h => ha.trans h.1)).intervalIntegrable

private theorem orbit_primitive_mem_graph [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    ((∫ s in 0..r, T s x), T r x - x) ∈ (⟨D, A⟩ : X →ₗ.[𝕜] X).graph := by
  rw [generator_graph_iff hT hA]
  intro a ha
  rw [← (deriv T a).intervalIntegral_comp_comm (orbit_integrable hT x le_rfl hr)]
  have hfun : ContinuousOn (fun s => T (a + s) x) (Icc 0 r) :=
    (hT.2.2.1 x).comp (continuous_const.add continuous_id).continuousOn
      (fun s hs => add_nonneg ha.le hs.1)
  have hint : IntervalIntegrable (fun s => deriv T a (T s x)) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact (deriv T a).continuous.comp_continuousOn ((hT.2.2.1 x).mono Icc_subset_Ici_self)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hfun
    (fun s hs => by
      rw [← semigroup_deriv_translate hT ha hs.1.le]
      exact (semigroup_apply_deriv hT (add_pos_of_pos_of_nonneg ha hs.1.le) x).comp_const_add a s)
    hint
  simpa [hT.2.1 a r ha.le hr] using heq

open Classical in
private noncomputable def perturbationPrimitive [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (r : ℝ) (x : X) : X :=
  if hr : 0 ≤ r then graphPerturbation hB ⟨_, orbit_primitive_mem_graph hT hA x hr⟩ else 0

private theorem perturbationPrimitive_zero [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (x : X) :
    perturbationPrimitive hT hA hB 0 x = 0 := by
  rw [perturbationPrimitive, dif_pos le_rfl]
  have he : (⟨_, orbit_primitive_mem_graph hT hA x le_rfl⟩ :
      (⟨D, A⟩ : X →ₗ.[𝕜] X).graph) = 0 := by
    apply Subtype.ext
    simp [hT.1]
  rw [he, map_zero]

private theorem perturbationPrimitive_continuous_zero [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (x : X) :
    Tendsto (fun r => perturbationPrimitive hT hA hB r x) (𝓝[≥] 0) (𝓝 0) := by
  have hh : ContinuousOn (fun r : ℝ => ∫ s in 0..r, T s x) (Icc 0 1) := by
    have hI : IntegrableOn (fun r => T r x) (Icc (0 : ℝ) 1) :=
      ((hT.2.2.1 x).mono Icc_subset_Ici_self).integrableOn_Icc
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hI ⊢
    exact intervalIntegral.continuousOn_primitive_interval hI
  have hct : ContinuousOn (fun r => T r x - x) (Icc 0 1) :=
    ((hT.2.2.1 x).mono Icc_subset_Ici_self).sub continuousOn_const
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ((∫ s in 0..r, T s x), T r x - x) ∈
      (⟨D, A⟩ : X →ₗ.[𝕜] X).graph :=
    fun r hr => orbit_primitive_mem_graph hT hA x hr.1
  have hc : ContinuousOn (fun r => perturbationPrimitive hT hA hB r x) (Icc 0 1) := by
    refine (continuousOn_graph_apply hh hct hmem (graphPerturbation hB)).congr ?_
    intro r hr
    simp only [perturbationPrimitive, dif_pos hr, dif_pos hr.1]
  have hlim := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [perturbationPrimitive_zero] at hlim
  apply hlim.mono_left
  apply nhdsWithin_le_of_mem
  exact Icc_mem_nhdsGE zero_lt_one

open Classical in
private noncomputable def positiveTimePerturbation {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (r : ℝ) : X →L[𝕜] X :=
  if hr : 0 < r then timePerturbation hT hA hB hr else 0

private theorem perturbationPrimitive_sub [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (x : X)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, positiveTimePerturbation hT hA hB r x) =
    perturbationPrimitive hT hA hB b x - perturbationPrimitive hT hA hB a x := by
  classical
  let G := (⟨D, A⟩ : X →ₗ.[𝕜] X).graph
  letI : CompleteSpace G := (generator_graph_closed hT hA).isComplete.completeSpace_coe
  have hmem (r : ℝ) (hr : r ∈ uIcc a b) : (T r x, deriv T r x) ∈ G := by
    rw [uIcc_of_le hab] at hr
    obtain ⟨hx, hAx⟩ := semigroup_mem_domain hT hA (ha.trans_le hr.1) x
    exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨_, hx⟩, rfl, hAx⟩
  let f (r : ℝ) : G := if hr : r ∈ (uIcc a b) then ⟨_, hmem r hr⟩ else 0
  have hTo : ContinuousOn (fun r => T r x) (uIcc a b) :=
    (hT.2.2.1 x).mono (by rw [uIcc_of_le hab]; exact fun _ hr => ha.le.trans hr.1)
  have hDo : ContinuousOn (fun r => deriv T r x) (uIcc a b) :=
    ((ContinuousLinearMap.apply 𝕜 X x).continuous.comp_continuousOn
      (semigroup_continuous_deriv hT)).mono
      (by rw [uIcc_of_le hab]; exact fun _ hr => ha.trans_le hr.1)
  have hfc : ContinuousOn f (uIcc a b) := by
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun r : (uIcc a b) => (⟨_, hmem r r.property⟩ : G)) :=
      ((hTo.prodMk hDo).restrict).subtype_mk _
    convert hc using 1
    funext r
    simp only [restrict_def, f, dif_pos r.property]
  have hf := hfc.intervalIntegrable (μ := volume)
  have hf' : IntervalIntegrable (fun r => G.subtypeL (f r)) volume a b :=
    ⟨G.subtypeL.integrable_comp hf.1, G.subtypeL.integrable_comp hf.2⟩
  let P (r : ℝ) (hr : 0 ≤ r) : G := ⟨_, orbit_primitive_mem_graph hT hA x hr⟩
  have hv : (∫ r in a..b, f r) = P b (ha.le.trans hab) - P a ha.le := by
    apply Subtype.ext
    change G.subtypeL (∫ r in a..b, f r) = G.subtypeL (P b (ha.le.trans hab) - P a ha.le)
    rw [← G.subtypeL.intervalIntegral_comp_comm hf]
    apply Prod.ext
    · change ContinuousLinearMap.fst 𝕜 X X (∫ r in a..b, G.subtypeL (f r)) = _
      rw [← (ContinuousLinearMap.fst 𝕜 X X).intervalIntegral_comp_comm hf']
      have he := intervalIntegral.integral_add_adjacent_intervals (orbit_integrable hT x le_rfl ha.le)
        (orbit_integrable hT x ha.le hab)
      change (∫ r in a..b, (f r : X × X).1) = (∫ r in 0..b, T r x) - ∫ r in 0..a, T r x
      rw [show (∫ r in a..b, (f r : X × X).1) = ∫ r in a..b, T r x from
        intervalIntegral.integral_congr (fun r hr => by simp [f, hr])]
      exact eq_sub_of_add_eq (by simpa [add_comm] using he)
    · change ContinuousLinearMap.snd 𝕜 X X (∫ r in a..b, G.subtypeL (f r)) = _
      rw [← (ContinuousLinearMap.snd 𝕜 X X).intervalIntegral_comp_comm hf']
      change (∫ r in a..b, (f r : X × X).2) = (T b x - x) - (T a x - x)
      rw [show (∫ r in a..b, (f r : X × X).2) = ∫ r in a..b, deriv T r x from
        intervalIntegral.integral_congr (fun r hr => by simp [f, hr])]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (by simpa [uIcc_of_le hab] using hTo)
        (fun r hr => semigroup_apply_deriv hT (ha.trans hr.1) x) hDo.intervalIntegrable]
      abel
  calc
    _ = ∫ r in a..b, graphPerturbation hB (f r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hrp : 0 < r := ha.trans_le ((uIcc_of_le hab) ▸ hr).1
      simp only [positiveTimePerturbation, dif_pos hrp, f, dif_pos hr]
      rfl
    _ = _ := by
      rw [(graphPerturbation hB).intervalIntegral_comp_comm hf, hv, map_sub]
      simp only [perturbationPrimitive, dif_pos ha.le, dif_pos (ha.le.trans hab), P]

private theorem positiveTimePerturbation_bound [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc 0 t, ‖positiveTimePerturbation hT hA hB r‖ ≤ C / r := by
  obtain ⟨M, ω, hM, hω, hTn⟩ := semigroup_exp_bound hT
  obtain ⟨K, hK, hd⟩ := semigroup_deriv_exp_bound hT hM hω hTn
  obtain ⟨P, hP, hp⟩ := graph_bound hB
  let E := Real.exp (ω * t)
  let C := P * (t * M + K * (t + 1)) * E
  have hC : 0 ≤ C := by dsimp [C, E]; positivity
  refine ⟨C, hC, fun r hr => ?_⟩
  rw [positiveTimePerturbation, dif_pos hr.1]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC hr.1.le) fun x => ?_
  obtain ⟨hx, hAx⟩ := semigroup_mem_domain hT hA hr.1 x
  rw [timePerturbation_apply hT hA hB hr.1 x hx]
  apply (hp ⟨_, hx⟩).trans
  rw [hAx]
  have hE : Real.exp (ω * r) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hω)
  have hTr : r * ‖T r‖ ≤ t * M * E := by
    calc
      _ ≤ r * (M * Real.exp (ω * r)) := mul_le_mul_of_nonneg_left (hTn r hr.1.le) hr.1.le
      _ ≤ t * (M * E) := by
        exact mul_le_mul hr.2 (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity) ht
      _ = _ := by ring
  have hDr : r * ‖deriv T r‖ ≤ K * (t + 1) * E := by
    calc
      _ ≤ r * (K * (1 + r⁻¹) * Real.exp (ω * r)) := mul_le_mul_of_nonneg_left (hd r hr.1) hr.1.le
      _ = K * (r * (1 + r⁻¹)) * Real.exp (ω * r) := by ring
      _ = K * (r + 1) * Real.exp (ω * r) := by rw [mul_add, mul_one, mul_inv_cancel₀ hr.1.ne']
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left hr.2 1) hK)
        hE (by positivity) (by positivity)
  have hOp : r * (‖T r‖ + ‖deriv T r‖) ≤ (t * M + K * (t + 1)) * E := by
    rw [mul_add, add_mul]
    exact add_le_add hTr hDr
  have hBnd := (le_div_iff₀ hr.1).mpr
    (show (‖T r‖ + ‖deriv T r‖) * r ≤ (t * M + K * (t + 1)) * E by
      simpa only [mul_comm _ r] using hOp)
  calc
    P * (‖T r x‖ + ‖deriv T r x‖) ≤ P * ((‖T r‖ + ‖deriv T r‖) * ‖x‖) := by
      rw [add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add ((T r).le_opNorm x) ((deriv T r).le_opNorm x)) hP
    _ ≤ P * (((t * M + K * (t + 1)) * E / r) * ‖x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBnd (norm_nonneg x)) hP
    _ = _ := by dsimp [C]; ring

private theorem dysonKernel_improper_bounded [CompleteSpace X] {T F : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B)
    (hF : ∀ y, ContinuousOn (fun s => F s y) (Ici 0))
    (hFb : ∀ a, ∃ M : ℝ, ∀ s ∈ Icc 0 a, ‖F s‖ ≤ M)
    {t : ℝ} (ht : 0 < t) {K : ℝ} (hK : 0 ≤ K)
    (hHolder : ∀ s ∈ Ioo 0 t, ‖F s - F t‖ ≤ K * Real.sqrt (t - s)) :
    ∃ M ≥ 0, ∀ x : X, ∃ y : X, ‖y‖ ≤ M * ‖x‖ ∧
      HasStrongIntegral (dysonKernel T B F t x) t y := by
  obtain ⟨C, hC, hCr⟩ := positiveTimePerturbation_bound hT hA hB ht.le
  let m (s : ℝ) := (t-s) ^ (-1/2 : ℝ)
  have hmajorant : IntegrableOn m (Ioo 0 t) := by
    have hpow : IntervalIntegrable (fun r : ℝ => r ^ (-1 / 2 : ℝ)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hh := hpow.comp_sub_left t (by simp)
    rw [sub_self, sub_zero] at hh
    exact hh.symm.1.mono_set Ioo_subset_Ioc_self
  let J := ∫ s in Ioo 0 t, m s
  have hJ : 0 ≤ J := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro s hs
    exact Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
  obtain ⟨N, hN, hNT⟩ := semigroup_locally_bounded hT t
  let P := ‖F t‖ * (‖graphPerturbation hB‖ * (N * t + (N + 1)))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨K * C * J + P, by positivity, fun x => ?_⟩
  let g := dysonKernel T B (fun r => F r - F t) t x
  have hc (u : ℝ) (hu : u ∈ Ico 0 t) : ContinuousOn g (Icc 0 u) := by
    apply dysonKernel_continuousOn hT hA hB
      (fun y => by
        change ContinuousOn ((fun s => F s y) - fun _ => F t y) (Ici 0)
        exact (hF y).sub continuousOn_const) _ hu.1 hu.2
    intro a
    obtain ⟨M, hM⟩ := hFb a
    exact ⟨M + ‖F t‖, fun s hs => (norm_sub_le _ _).trans (add_le_add_left (hM s hs) _)⟩
  have hco : ContinuousOn g (Ioo 0 t) := by
    intro s hs
    let u := (s + t) / 2
    have hsu : s < u := by dsimp [u]; linarith [hs.2]
    have hut : u < t := by dsimp [u]; linarith [hs.2]
    exact ((hc u ⟨hs.1.le.trans hsu.le, hut⟩ s ⟨hs.1.le, hsu.le⟩).continuousAt
      (Icc_mem_nhds hs.1 hsu)).continuousWithinAt
  have hnorm : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖g s‖ ≤ (K * C * ‖x‖) * m s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hst : t - s > 0 := sub_pos.mpr hs.2
    have hb := hCr (t - s) ⟨hst, by linarith [hs.1]⟩
    calc
      ‖g s‖ = ‖(F s - F t) (positiveTimePerturbation hT hA hB (t - s) x)‖ := by
        dsimp only [g]
        rw [dysonKernel_eq_timePerturbation hT hA hB hs.2 x, positiveTimePerturbation, dif_pos hst]
      _ ≤ ‖F s - F t‖ * (‖positiveTimePerturbation hT hA hB (t - s)‖ * ‖x‖) :=
        ((F s - F t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((positiveTimePerturbation hT hA hB _).le_opNorm x) (norm_nonneg _))
      _ ≤ (K * Real.sqrt (t - s)) * (C / (t - s) * ‖x‖) := by
        have hL := hHolder s hs
        gcongr
      _ = (K * C * ‖x‖) * ((t-s) ^ (1 / 2 : ℝ) / (t-s)) := by
        rw [Real.sqrt_eq_rpow]
        ring
      _ = _ := by unfold m; rw [← Real.rpow_sub_one hst.ne']; norm_num
  have hmaj := hmajorant.const_mul (K * C * ‖x‖)
  have hg : IntervalIntegrable g volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hmaj.mono' (hco.aestronglyMeasurable measurableSet_Ioo) hnorm
  have hPx : ‖F t (perturbationPrimitive hT hA hB t x)‖ ≤ P * ‖x‖ := by
    rw [perturbationPrimitive, dif_pos ht.le]
    have hi : ‖∫ s in 0..t, T s x‖ ≤ (N * t) * ‖x‖ := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (C := N * ‖x‖) (f := fun s => T s x) (by
          intro s hs
          rw [uIoc_of_le ht.le] at hs
          exact ((T s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hNT s ⟨hs.1.le, hs.2⟩) (norm_nonneg _)))
      simpa only [sub_zero, abs_of_pos ht, mul_right_comm N] using hh
    have htx : ‖T t x - x‖ ≤ (N+1) * ‖x‖ := (norm_sub_le _ _).trans (by
      rw [add_mul, one_mul]
      exact add_le_add ( ((T t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hNT t ⟨ht.le, le_rfl⟩) (norm_nonneg _))) le_rfl)
    apply ((F t).le_opNorm _).trans
    rw [show P * ‖x‖ = ‖F t‖ * (‖graphPerturbation hB‖ * ((N*t + (N+1)) * ‖x‖)) by dsimp [P]; ring]
    gcongr
    apply (graphPerturbation hB).le_opNorm_of_le
    change max ‖∫ s in 0..t, T s x‖ ‖T t x - x‖ ≤ _
    rw [add_mul, max_le_iff]
    constructor <;> linarith [mul_nonneg (show 0 ≤ N*t by positivity) (norm_nonneg x),
      mul_nonneg (show 0 ≤ N+1 by positivity) (norm_nonneg x)]
  refine ⟨(∫ s in 0..t, g s) + F t (perturbationPrimitive hT hA hB t x), ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    calc
      _ ≤ ‖∫ s in Ioo 0 t, g s‖ + ‖F t (perturbationPrimitive hT hA hB t x)‖ := norm_add_le _ _
      _ ≤ (∫ s in Ioo 0 t, (K * C * ‖x‖) * m s) + P * ‖x‖ :=
        add_le_add (norm_integral_le_of_norm_le hmaj hnorm) hPx
      _ = _ := by rw [integral_const_mul]; change (K * C * ‖x‖) * J + P * ‖x‖ = _; ring
  have hconst (u : ℝ) (hu : u ∈ Ico 0 t) :
      (∫ s in 0..u, dysonKernel T B (fun _ => F t) t x s) =
        F t (perturbationPrimitive hT hA hB t x - perturbationPrimitive hT hA hB (t - u) x) := by
    let f := fun r => positiveTimePerturbation hT hA hB r x
    have hi : IntervalIntegrable f volume (t - u) t := by
      apply ContinuousOn.intervalIntegrable
      have hm (r : ℝ) (hr : r ∈ uIcc (t - u) t) : 0 < r :=
        (sub_pos.mpr hu.2).trans_le ((uIcc_of_le (sub_le_self t hu.1) ▸ hr).1)
      have hmem (r : ℝ) (hr : r ∈ uIcc (t - u) t) :
          (T r x, deriv T r x) ∈ (⟨D, A⟩ : X →ₗ.[𝕜] X).graph := by
        obtain ⟨hx, hAx⟩ := semigroup_mem_domain hT hA (hm r hr) x
        exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨_, hx⟩, rfl, hAx⟩
      refine (continuousOn_graph_apply ((hT.2.2.1 x).mono (fun r hr => (hm r hr).le))
        (((ContinuousLinearMap.apply 𝕜 X x).continuous.comp_continuousOn
          (semigroup_continuous_deriv hT)).mono hm) hmem (graphPerturbation hB)).congr ?_
      intro r hr
      simp only [f, positiveTimePerturbation, dif_pos hr, dif_pos (hm r hr)]
      rfl
    calc
      _ = ∫ s in 0..u, F t (f (t - s)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hst := lt_of_le_of_lt ((uIcc_of_le hu.1) ▸ hs).2 hu.2
        dsimp only [f]
        rw [dysonKernel_eq_timePerturbation hT hA hB hst x, positiveTimePerturbation,
          dif_pos (sub_pos.mpr hst)]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun r => F t (f r)) t, sub_zero,
          (F t).intervalIntegral_comp_comm hi,
          perturbationPrimitive_sub hT hA hB x (sub_pos.mpr hu.2) (sub_le_self t hu.1)]
  have hI (u : ℝ) (hu : u ∈ Ico 0 t) : IntervalIntegrable (dysonKernel T B F t x) volume 0 u :=
    (dysonKernel_continuousOn hT hA hB hF hFb hu.1 hu.2 x).intervalIntegrable_of_Icc hu.1
  refine ⟨fun he => (ht.ne' he).elim, fun _ => ⟨hI, ?_⟩⟩
  have hsplit (u : ℝ) (hu : u ∈ Ico 0 t) :
      (∫ s in 0..u, dysonKernel T B F t x s) = (∫ s in 0..u, g s) +
        F t (perturbationPrimitive hT hA hB t x - perturbationPrimitive hT hA hB (t - u) x) := by
    rw [← hconst u hu, ← intervalIntegral.integral_add
      ((hc u hu).intervalIntegrable_of_Icc hu.1)
      ((dysonKernel_continuousOn hT hA hB (fun _ => continuousOn_const)
        (fun _ => ⟨‖F t‖, fun _ _ => le_rfl⟩) hu.1 hu.2 x).intervalIntegrable_of_Icc hu.1)]
    apply intervalIntegral.integral_congr
    intro s hs
    have hst := lt_of_le_of_lt ((uIcc_of_le hu.1) ▸ hs).2 hu.2
    simp only [g, dysonKernel_eq_timePerturbation hT hA hB hst x,
      ContinuousLinearMap.sub_apply, sub_add_cancel]
  have hh : Tendsto (fun u : ℝ => t - u) (𝓝[<] t) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hu : Tendsto (fun u : ℝ => u) (𝓝[<] t) (𝓝 t) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := t)).sub hu
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_nonneg.mpr (mem_Iio.mp hu).le
  have hp := (perturbationPrimitive_continuous_zero hT hA hB x).comp hh
  have hcont := (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc t right_mem_uIcc).tendsto
  have he : 𝓝[<] t ≤ 𝓝[uIcc 0 t] t := nhdsWithin_le_of_mem
    (by rw [uIcc_of_le ht.le]; exact Icc_mem_nhdsLT ht)
  let p := perturbationPrimitive hT hA hB t x
  have hsub : Tendsto (fun u => p - perturbationPrimitive hT hA hB (t - u) x) (𝓝[<] t) (𝓝 p) := by
    simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := p)).sub hp
  have hmap := ((F t).continuous.tendsto p).comp hsub
  have hlim := (hcont.mono_left he).add hmap
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu using (hsplit u ⟨hu.1.le, hu.2⟩).symm

private theorem integrableOn_of_exp_bound {f : ℝ → X} {C η : ℝ} (hη : 0 < η)
    (hf : ContinuousOn f (Ioi 0)) (h : ∀ s > 0, ‖f s‖ ≤ C * Real.exp (-η * s)) :
    IntegrableOn f (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hη) 0).const_mul C).mono'
    (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using h s hs

private theorem tendsto_zero_of_exp_bound {f : ℝ → X} {C η : ℝ} (hη : 0 < η)
    (h : ∀ s > 0, ‖f s‖ ≤ C * Real.exp (-η * s)) : Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun s => C * Real.exp (-η * s))
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs using h s hs
  · have hh : Tendsto (fun s : ℝ => -η * s) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hη)
    simpa using (Real.tendsto_exp_atBot.comp hh).const_mul C

private theorem weightedOrbit_bound {T : ℝ → X →L[𝕜] X}
    {w : ℝ → 𝕜} {σ ω M : ℝ} (hw : ∀ s ≥ 0, ‖w s‖ ≤ Real.exp (-σ * s))
    (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s)) {s : ℝ} (hs : 0 ≤ s) (x : X) :
    ‖w s • T s x‖ ≤ (M * ‖x‖) * Real.exp (-(σ - ω) * s) := by
  rw [norm_smul]
  calc
    _ ≤ Real.exp (-σ * s) * (M * Real.exp (ω * s) * ‖x‖) :=
      mul_le_mul (hw s hs) (((T s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hTn s hs) (norm_nonneg _)))
        (norm_nonneg _) (Real.exp_nonneg _)
    _ = (M * ‖x‖) * (Real.exp (-σ * s) * Real.exp (ω * s)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2 <;> ring

private theorem weightedOrbit_integrable {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) {w : ℝ → 𝕜} (hwc : Continuous w) {σ ω M : ℝ}
    (hσω : ω < σ) (hw : ∀ s ≥ 0, ‖w s‖ ≤ Real.exp (-σ * s))
    (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s)) (x : X) :
    IntegrableOn (fun s => w s • T s x) (Ioi 0) :=
  integrableOn_of_exp_bound (sub_pos.mpr hσω)
    (hwc.continuousOn.smul ((hT.2.2.1 x).mono Ioi_subset_Ici_self))
    (fun s hs => weightedOrbit_bound hw hTn hs.le x)

private noncomputable def laplaceOrbit (T : ℝ → X →L[𝕜] X) (w : ℝ → 𝕜) (x : X) : X :=
  ∫ s in Ioi (0 : ℝ), w s • T s x

private theorem laplaceOrbit_mem_graph [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    {w : ℝ → 𝕜} {z : 𝕜} (h0 : w 0 = 1) (hwd : ∀ s, HasDerivAt w (-z * w s) s)
    {σ ω M : ℝ} (hσω : ω < σ) (hw : ∀ s ≥ 0, ‖w s‖ ≤ Real.exp (-σ * s))
    (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s)) (x : X) :
    (laplaceOrbit T w x, z • laplaceOrbit T w x - x) ∈
      (⟨D, A⟩ : X →ₗ.[𝕜] X).graph := by
  rw [generator_graph_iff hT hA]
  intro a ha
  let f : ℝ → X := fun s => w s • T s x
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hwd s).continuousAt
  have hf : IntegrableOn f (Ioi 0) := weightedOrbit_integrable hT hwc hσω hw hTn x
  have hfl : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_exp_bound (sub_pos.mpr hσω)
      (fun s hs => weightedOrbit_bound hw hTn hs.le x)
  let g : ℝ → X := fun s => w s • T (a + s) x
  let g' : ℝ → X := fun s => (-z) • T a (f s) + deriv T a (f s)
  have hder (s : ℝ) (hs : s ∈ Ici 0) : HasDerivAt g (g' s) s := by
    have hs₀ : 0 ≤ s := hs
    have h := (hwd s).smul ((semigroup_apply_deriv hT (add_pos_of_pos_of_nonneg ha hs₀) x).comp_const_add a s)
    change HasDerivAt g (w s • deriv T (a + s) x + (-z * w s) • T (a + s) x) s at h
    simpa only [g', f, hT.2.1 a s ha.le hs₀, ContinuousLinearMap.comp_apply,
      semigroup_deriv_translate hT ha hs₀, map_smul, mul_smul, add_comm] using h
  have hg1 : IntegrableOn (fun s => (-z) • T a (f s)) (Ioi 0) :=
    Integrable.smul (-z) ((T a).integrable_comp hf)
  have hg2 : IntegrableOn (fun s => deriv T a (f s)) (Ioi 0) := (deriv T a).integrable_comp hf
  have hgi : IntegrableOn g' (Ioi 0) := hg1.add hg2
  have hgl : Tendsto g atTop (𝓝 0) := by
    have he : Tendsto (fun s => T a (f s)) atTop (𝓝 (T a 0)) :=
      (T a).continuous.continuousAt.tendsto.comp hfl
    rw [map_zero] at he
    refine he.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
    simp only [g, f, hT.2.1 a s ha.le hs, ContinuousLinearMap.comp_apply, map_smul]
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hder hgi hgl
  change (∫ s in Ioi (0 : ℝ), (-z) • T a (f s) + deriv T a (f s)) = 0 - g 0 at he
  rw [integral_add hg1 hg2,
    integral_smul, (T a).integral_comp_comm hf, (deriv T a).integral_comp_comm hf] at he
  change (-z) • T a (laplaceOrbit T w x) + deriv T a (laplaceOrbit T w x) = _ at he
  have hg0 : g 0 = T a x := by simp [g, h0]
  rw [hg0, zero_sub, neg_smul] at he
  rw [map_sub, map_smul]
  calc
    _ = z • T a (laplaceOrbit T w x) + (-(z • T a (laplaceOrbit T w x)) +
        deriv T a (laplaceOrbit T w x)) := by abel
    _ = _ := by rw [he, sub_eq_add_neg]

private theorem laplaceOrbit_left_inverse [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    {w : ℝ → 𝕜} {z : 𝕜} (h0 : w 0 = 1) (hwd : ∀ s, HasDerivAt w (-z * w s) s)
    {σ ω M : ℝ} (hσω : ω < σ) (hw : ∀ s ≥ 0, ‖w s‖ ≤ Real.exp (-σ * s))
    (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s)) (x : D) :
    laplaceOrbit T w (z • (x : X) - A x) = x := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hwd s).continuousAt
  let f (s : ℝ) := w s • T s (x : X)
  let y := z • (x : X) - A x
  have hcont : ContinuousWithinAt f (Ici 0) 0 :=
    hwc.continuousAt.continuousWithinAt.smul ((hT.2.2.1 (x : X)) _ (mem_Ici.mpr le_rfl))
  have hder (s : ℝ) (hs : s ∈ Ioi 0) : HasDerivAt f (-(w s • T s y)) s := by
    have h := (hwd s).smul (semigroup_domain_orbit_deriv hT hA x hs)
    change HasDerivAt f (w s • T s (A x) + (-z * w s) • T s (x : X)) s at h
    convert h using 1
    rw [show y = z • (x : X) - A x by rfl, map_sub, map_smul, smul_sub, neg_sub,
      neg_mul, neg_smul, mul_smul, smul_comm (w s) z, sub_eq_add_neg]
  have hi := (weightedOrbit_integrable hT hwc hσω hw hTn y).neg
  have hl : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_exp_bound (sub_pos.mpr hσω)
      (fun s hs => weightedOrbit_bound hw hTn hs.le (x : X))
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hi hl
  rw [integral_neg] at he
  change -laplaceOrbit T w y = _ at he
  simpa only [f, h0, hT.1, one_smul, ContinuousLinearMap.id_apply, zero_sub, neg_inj] using he

private noncomputable def laplaceOperator [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) {w : ℝ → 𝕜} (hwc : Continuous w) {σ ω M : ℝ}
    (hσω : ω < σ) (hw : ∀ s ≥ 0, ‖w s‖ ≤ Real.exp (-σ * s))
    (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s)) : X →L[𝕜] X := by
  let I := weightedOrbit_integrable hT hwc hσω hw hTn
  let L : X →ₗ[𝕜] X :=
    { toFun := laplaceOrbit T w
      map_add' := fun x y => by
        simp only [laplaceOrbit, map_add, smul_add, integral_add (I x) (I y)]
      map_smul' := fun c x => by
        simp only [laplaceOrbit, RingHom.id_apply, map_smul, smul_comm (w _) c, integral_smul] }
  refine L.mkContinuous (M / (σ - ω)) fun x => ?_
  have hη : 0 < σ - ω := sub_pos.mpr hσω
  calc
    ‖L x‖ ≤ ∫ s in Ioi (0 : ℝ), (M * ‖x‖) * Real.exp (-(σ - ω) * s) :=
      norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hη) _).const_mul _)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            exact weightedOrbit_bound hw hTn (mem_Ioi.mp hs).le x)
    _ = (M / (σ - ω)) * ‖x‖ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hη)]
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
      ring

private theorem dense_tendsto_zero_of_bound {ι : Type*} {l : Filter ι}
    {D : Set X} (hD : Dense D) {L : ι → X →L[𝕜] X} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ᶠ i in l, ‖L i‖ ≤ M) (hL : ∀ x ∈ D, Tendsto (fun i => L i x) l (𝓝 0)) :
    ∀ x, Tendsto (fun i => L i x) l (𝓝 0) := by
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp (hD x) δ hδ
  have hdist : ‖x - y‖ < δ := by simpa [dist_eq_norm] using hyx
  have hLy := Metric.tendsto_nhds.mp (hL y hy) (ε / 2) (half_pos hε)
  filter_upwards [hLy, hM] with i hi hiM
  rw [dist_zero_right] at hi ⊢
  have hh : ‖L i (x - y)‖ < ε / 2 := by
    calc
      _ ≤ M * δ := ((L i).le_opNorm _).trans (mul_le_mul hiM hdist.le (norm_nonneg _) hM₀)
      _ < (M + 1) * δ := by nlinarith
      _ = _ := by dsimp [δ]; field_simp
  rw [← sub_add_cancel x y, map_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

private noncomputable def liftResolvent {D : Submodule 𝕜 X} {A : D →ₗ[𝕜] X}
    (z : 𝕜) (R : X →L[𝕜] X)
    (hR : ∀ x, (R x, z • R x - x) ∈ (⟨D, A⟩ : X →ₗ.[𝕜] X).graph) :
    X →L[𝕜] (⟨D, A⟩ : X →ₗ.[𝕜] X).graph :=
  (R.prod (z • R - ContinuousLinearMap.id 𝕜 X)).codRestrict _ hR

private theorem resolventPerturbation_sq {ι : Type*} {l : Filter ι}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hD : Dense (D : Set X)) (hB : GraphCompact A B)
    {z : ι → 𝕜} {R : ι → X →L[𝕜] X}
    (hR : ∀ i x, (R i x, z i • R i x - x) ∈ (⟨D, A⟩ : X →ₗ.[𝕜] X).graph)
    (hleft : ∀ i (x : D), R i (z i • (x : X) - A x) = x)
    (hlim : Tendsto R l (𝓝 0)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ i in l, ‖z i‖ * ‖R i‖ ≤ C)
    {H : ι → X →L[𝕜] X} {N : ℝ} (hN : 0 < N) (hH : ∀ᶠ i in l, ‖H i‖ ≤ N)
    (hcompact : ∀ x, ∃ K : Set X, IsCompact K ∧ ∀ᶠ i in l, H i x ∈ K) :
    (∃ M > 0, ∀ᶠ i in l,
      ‖((graphPerturbation hB).comp (liftResolvent (z i) (R i) (hR i))) * H i‖ ≤ M) ∧
    Tendsto (fun i => (((graphPerturbation hB).comp (liftResolvent (z i) (R i) (hR i))) *
      H i) ^ 2) l (𝓝 0) := by
  let L (i : ι) := (graphPerturbation hB).comp (liftResolvent (z i) (R i) (hR i))
  let P (i : ι) (x : X) := graphDomainMap A (liftResolvent (z i) (R i) (hR i) x)
  have hp (i : ι) (x : X) : (P i x : X) = R i x := rfl
  have hpA (i : ι) (x : X) : A (P i x) = z i • R i x - x :=
    graphDomainMap_apply_snd A _
  have hsmall : ∀ᶠ i in l, ‖R i‖ ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hlim 1 zero_lt_one] with i hi
    simpa [dist_zero_right] using hi.le
  have hpbound : ∀ᶠ i in l, ∀ x, ‖(P i x : X)‖ + ‖A (P i x)‖ ≤ (C + 2) * ‖x‖ := by
    filter_upwards [hb, hsmall] with i hi hismall x
    rw [hp, hpA]
    have hRi : ‖R i x‖ ≤ ‖x‖ := ((R i).le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right hismall (norm_nonneg x))
    have hzi : ‖z i • R i x‖ ≤ C * ‖x‖ := by
      rw [norm_smul]
      calc
        _ ≤ ‖z i‖ * (‖R i‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((R i).le_opNorm _) (norm_nonneg _)
        _ ≤ _ := by rw [← mul_assoc]; gcongr
    have hs := norm_sub_le (z i • R i x) x
    nlinarith
  obtain ⟨M, hM, hMB⟩ := graph_bound hB
  have hLb : ∀ᶠ i in l, ‖L i‖ ≤ M * (C + 2) := by
    filter_upwards [hpbound] with i hi
    refine (L i).opNorm_le_bound (by positivity) fun x => ?_
    change ‖B (P i x)‖ ≤ _
    rw [mul_assoc]
    exact (hMB _).trans (mul_le_mul_of_nonneg_left (hi x) hM)
  have hL : ∀ x, Tendsto (fun i => L i x) l (𝓝 0) := by
    apply dense_tendsto_zero_of_bound hD (by positivity) hLb
    intro x hx
    let y : D := ⟨x, hx⟩
    have hy (i : ι) : A (P i x) = R i (A y) := by
      have hh := hleft i y
      rw [map_sub, map_smul, sub_eq_iff_eq_add] at hh
      change z i • R i x = x + R i (A y) at hh
      rw [hpA, hh, add_comm x, add_sub_cancel_right]
    have hRapp (v : X) : Tendsto (fun i => R i v) l (𝓝 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, map_zero] using
        (ContinuousLinearMap.apply 𝕜 X v).continuous.continuousAt.tendsto.comp hlim
    apply squeeze_zero_norm' (a := fun i => M * (‖R i x‖ + ‖R i (A y)‖))
    · exact Eventually.of_forall fun i => by
        change ‖B (P i x)‖ ≤ _
        simpa only [hp, hy] using hMB (P i x)
    · simpa using ((hRapp x).norm.add (hRapp (A y)).norm).const_mul M
  refine ⟨⟨M * (C + 2) * N + 1, by positivity, ?_⟩, ?_⟩
  · filter_upwards [hLb, hH] with i hi hiH
    change ‖L i * H i‖ ≤ _
    exact ((norm_mul_le _ _).trans (mul_le_mul hi hiH (norm_nonneg _) (by positivity))).trans
      (le_add_of_nonneg_right zero_le_one)
  refine graph_compact_sq hB (R := fun i x => P i (H i x)) (L := fun i => L i * H i)
    (fun _ _ => rfl) (c := (C + 2) * N) (by positivity) ?_ ?_
  · filter_upwards [hpbound, hH] with i hi hiH x
    rw [mul_assoc]
    exact (hi (H i x)).trans (mul_le_mul_of_nonneg_left
      (((H i).le_opNorm x).trans (mul_le_mul_of_nonneg_right hiH (norm_nonneg _))) (by positivity))
  · intro x
    obtain ⟨K, hK, hHK⟩ := hcompact x
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hHK, eventually_norm_lt_on_compact hK hLb (by positivity)
      (fun y _ => hL y) hε] with i hi hii
    simpa only [dist_zero_right, ContinuousLinearMap.mul_apply] using hii (H i x) hi


private theorem laplaceOrbit_split [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    (hT : IsAnalyticC0 T) {w : ℝ → 𝕜} (hwc : Continuous w)
    (hwm : ∀ a b, w (a + b) = w a * w b) {σ ω M : ℝ}
    (hσω : ω < σ) (hw : ∀ s ≥ 0, ‖w s‖ ≤ Real.exp (-σ * s))
    (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s)) {a : ℝ} (ha : 0 ≤ a) (x : X) :
    laplaceOrbit T w x = (∫ s in 0..a, w s • T s x) + w a • T a (laplaceOrbit T w x) := by
  let f (s : ℝ) := w s • T s x
  have hf : IntegrableOn f (Ioi 0) := weightedOrbit_integrable hT hwc hσω hw hTn x
  have hfa : IntegrableOn f (Ioi a) := hf.mono_set (Ioi_subset_Ioi ha)
  have hlo := intervalIntegral.integral_interval_add_Ioi hf hfa
  change (∫ s in Ioi (0 : ℝ), f s) = (∫ s in 0..a, f s) + w a • T a (laplaceOrbit T w x)
  rw [← hlo]
  congr 1
  have hL := intervalIntegral_tendsto_integral_Ioi a hfa tendsto_id
  have hF : Tendsto (fun u : ℝ => u - a) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b + a)] with u hu
    exact le_sub_iff_add_le.mpr hu
  have hR := intervalIntegral_tendsto_integral_Ioi 0 hf hF
  have hRa := ((T a).continuous.tendsto _).comp hR
  have hh := (continuous_const_smul (w a)).continuousAt.tendsto.comp hRa
  apply tendsto_nhds_unique hL
  apply hh.congr'
  filter_upwards [Ici_mem_atTop a] with u hu
  have hu' : 0 ≤ u - a := sub_nonneg.mpr hu
  have hin : IntervalIntegrable f volume 0 (u - a) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu']
    exact hwc.continuousOn.smul ((hT.2.2.1 x).mono Icc_subset_Ici_self)
  change w a • T a (∫ s in 0..u-a, f s) = ∫ s in a..u, f s
  rw [← (T a).intervalIntegral_comp_comm hin, ← intervalIntegral.integral_smul]
  have hshift := intervalIntegral.integral_comp_add_right (f := f) (a := 0) (b := u-a) a
  rw [zero_add, sub_add_cancel] at hshift
  rw [← hshift]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs0 := ((uIcc_of_le hu') ▸ hs).1
  change w a • T a (f s) = f (s + a)
  rw [add_comm s a]
  simp only [f, hwm, mul_smul, hT.2.1 a s ha hs0, ContinuousLinearMap.comp_apply, map_smul]

private theorem laplaceOrbit_decay [CompleteSpace X] {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    {ω M L C : ℝ} (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s))
    (hL : 0 ≤ L) (hLT : ∀ s ∈ Icc 0 1, ‖T s‖ ≤ L)
    (hC : 0 ≤ C) (hCT : ∀ s ∈ Ioc 0 1, s * ‖deriv T s‖ ≤ C)
    {z : 𝕜} {σ : ℝ} (hσ : 0 ≤ σ) (hσω : ω < σ) (hz : 2*C+1 ≤ ‖z‖)
    {w : ℝ → 𝕜} (h0 : w 0 = 1) (hwd : ∀ s, HasDerivAt w (-z * w s) s)
    (hwm : ∀ a b, w (a + b) = w a * w b)
    (hw : ∀ s ≥ 0, ‖w s‖ ≤ Real.exp (-σ * s)) (x : X) :
    ‖laplaceOrbit T w x‖ ≤ (2 * L * (2*C+2) / ‖z‖) * ‖x‖ := by
  let R := laplaceOrbit T w x
  let a := (2 * C + 1) / ‖z‖
  have hz₀ : 0 < ‖z‖ := by linarith
  have ha : 0 < a := div_pos (by positivity) hz₀
  have ha1 : a ≤ 1 := (div_le_iff₀ hz₀).mpr (by simpa using hz)
  have hwa (s : ℝ) (hs : 0 ≤ s) : ‖w s‖ ≤ 1 :=
    (hw s hs).trans (Real.exp_le_one_iff.mpr (by nlinarith))
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hwd s).continuousAt
  have hsplit := laplaceOrbit_split hT hwc hwm hσω hw hTn ha.le x
  have hgraph := (generator_graph_iff hT hA R (z • R - x)).mp
    (laplaceOrbit_mem_graph hT hA h0 hwd hσω hw hTn x) a ha
  have heq : z • T a R = deriv T a R + T a x := by
    rw [map_sub, map_smul] at hgraph
    rw [hgraph, sub_add_cancel]
  have hD : ‖deriv T a‖ ≤ ‖z‖ / 2 := by
    have h := hCT a ⟨ha, ha1⟩
    change ((2 * C + 1) / ‖z‖) * ‖deriv T a‖ ≤ C at h
    rw [div_mul_eq_mul_div] at h
    have hd := (div_le_iff₀ hz₀).mp h
    have hd' : ‖deriv T a‖ ≤ (C * ‖z‖) / (2 * C + 1) :=
      (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hd)
    apply hd'.trans
    apply (div_le_iff₀ (by positivity : 0 < 2 * C + 1)).mpr
    nlinarith
  have hTr (s : ℝ) (hs : s ∈ Icc 0 1) : ‖T s x‖ ≤ L * ‖x‖ :=
    ((T s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hLT s hs) (norm_nonneg _))
  have htail : ‖w a • T a R‖ ≤ ‖R‖ / 2 + L * ‖x‖ / ‖z‖ := by
    have hn : ‖z‖ * ‖T a R‖ ≤ (‖z‖ / 2) * ‖R‖ + L * ‖x‖ := by
      rw [← norm_smul, heq]
      apply (norm_add_le _ _).trans
      exact add_le_add (((deriv T a).le_opNorm R).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))
        (hTr a ⟨ha.le, ha1⟩)
    rw [norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hwa a ha.le)).trans
    calc
      ‖T a R‖ ≤ ((‖z‖ / 2) * ‖R‖ + L * ‖x‖) / ‖z‖ :=
        (le_div_iff₀ hz₀).mpr (by simpa [mul_comm ‖T a R‖] using hn)
      _ = _ := by field_simp [hz₀.ne']
  have hhead : ‖∫ s in 0..a, w s • T s x‖ ≤ L * ‖x‖ * a := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := a) (C := L * ‖x‖) (f := fun s => w s • T s x) (by
        intro s hs
        rw [uIoc_of_le ha.le] at hs
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hwa s hs.1.le)).trans
          (hTr s ⟨hs.1.le, hs.2.trans ha1⟩))
    simpa [abs_of_nonneg ha.le] using hi
  have htotal : ‖R‖ ≤ L * ‖x‖ * a + (‖R‖ / 2 + L * ‖x‖ / ‖z‖) := by
    change ‖laplaceOrbit T w x‖ ≤ _
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hhead htail)
  change ‖R‖ ≤ _
  have he : 2 * (L * ‖x‖ * a + L * ‖x‖ / ‖z‖) = (2 * L * (2*C+2) / ‖z‖) * ‖x‖ := by
    dsimp [a]
    ring
  rw [← he]
  linarith

section ComplexResolvent

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

private noncomputable def laplaceWeight (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z * t)

private theorem laplaceWeight_zero (z : ℂ) : laplaceWeight z 0 = 1 := by
  simp [laplaceWeight]

private theorem laplaceWeight_add (z : ℂ) (s t : ℝ) :
    laplaceWeight z (s + t) = laplaceWeight z s * laplaceWeight z t := by
  simp [laplaceWeight, mul_add, Complex.exp_add]

private theorem laplaceWeight_norm (z : ℂ) (t : ℝ) :
    ‖laplaceWeight z t‖ = Real.exp (-z.re * t) := by
  simp [laplaceWeight, Complex.norm_exp, Complex.mul_re]

private theorem laplaceWeight_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (laplaceWeight z) (-z * laplaceWeight z t) t := by
  have h : HasDerivAt (fun r : ℝ => (-z) * (r : ℂ)) (-z) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
  change HasDerivAt (fun r : ℝ => Complex.exp (-z * r)) (-z * Complex.exp (-z * t)) t
  rw [mul_comm (-z)]
  exact h.cexp

private theorem laplaceWeight_continuous (z : ℂ) : Continuous (laplaceWeight z) :=
  continuous_iff_continuousAt.mpr fun t => (laplaceWeight_deriv z t).continuousAt

private noncomputable def laplaceTransform [NormedSpace ℝ Y] (f : ℝ → Y) (z : ℂ) : Y :=
  ∫ t in Ioi (0 : ℝ), laplaceWeight z t • f t

private theorem weightedTransform_integrable {f : ℝ → Y} (hf : ContinuousOn f (Ioi 0))
    {M ω : ℝ} (hbound : ∀ t > 0, ‖f t‖ ≤ M * Real.exp (ω * t))
    {z : ℂ} (hz : ω < z.re) :
    IntegrableOn (fun t => laplaceWeight z t • f t) (Ioi 0) := by
  refine integrableOn_of_exp_bound (C := M) (sub_pos.mpr hz)
    ((laplaceWeight_continuous z).continuousOn.smul hf) fun t ht => ?_
  calc
    ‖laplaceWeight z t • f t‖ ≤ Real.exp (-z.re * t) * (M * Real.exp (ω * t)) := by
      rw [norm_smul, laplaceWeight_norm]
      gcongr
      exact hbound t ht
    _ = M * Real.exp (-(z.re - ω) * t) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

private theorem laplaceTransform_apply {T : ℝ → Y →L[ℂ] Y} {z : ℂ}
    (hI : IntegrableOn (fun t => laplaceWeight z t • T t) (Ioi 0)) (x : Y) :
    laplaceTransform T z x = laplaceOrbit T (laplaceWeight z) x :=
  ((ContinuousLinearMap.apply ℂ Y x).integral_comp_comm hI).symm

private theorem complex_resolvent_graph {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    {M ω : ℝ} (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s))
    {z : ℂ} (hz : ω < z.re) (x : Y) :
    (laplaceTransform T z x, z • laplaceTransform T z x - x) ∈
      (⟨D, A⟩ : Y →ₗ.[ℂ] Y).graph := by
  have hI := weightedTransform_integrable hT.2.2.2.1.continuousOn
    (fun s hs => hTn s hs.le) hz
  have he : laplaceTransform T z x = laplaceOrbit T (laplaceWeight z) x := by
    exact ((ContinuousLinearMap.apply ℂ Y x).integral_comp_comm hI).symm
  rw [he]
  exact laplaceOrbit_mem_graph hT hA (laplaceWeight_zero z) (laplaceWeight_deriv z) hz
    (fun s _ => (laplaceWeight_norm z s).le) hTn x

private theorem complex_resolvent_left {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    {M ω : ℝ} (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s))
    {z : ℂ} (hz : ω < z.re) (x : D) :
    laplaceTransform T z (z • (x : Y) - A x) = x := by
  have hI := weightedTransform_integrable hT.2.2.2.1.continuousOn
    (fun s hs => hTn s hs.le) hz
  rw [laplaceTransform_apply hI]
  exact laplaceOrbit_left_inverse hT hA (laplaceWeight_zero z) (laplaceWeight_deriv z) hz
    (fun s _ => (laplaceWeight_norm z s).le) hTn x

private theorem complex_resolvent_decay {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    {M ω N C : ℝ} (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s))
    (hN : 0 ≤ N) (hNT : ∀ s ∈ Icc 0 1, ‖T s‖ ≤ N)
    (hC : 0 ≤ C) (hCT : ∀ s ∈ Ioc 0 1, s * ‖deriv T s‖ ≤ C)
    {z : ℂ} (hz₀ : 0 ≤ z.re) (hz : ω < z.re) (hzc : 2 * C + 1 ≤ ‖z‖) :
    ‖laplaceTransform T z‖ ≤ 2 * N * (2 * C + 2) / ‖z‖ := by
  have hI := weightedTransform_integrable hT.2.2.2.1.continuousOn
    (fun s hs => hTn s hs.le) hz
  refine (laplaceTransform T z).opNorm_le_bound (by positivity) fun x => ?_
  rw [laplaceTransform_apply hI]
  exact laplaceOrbit_decay hT hA hTn hN hNT hC hCT hz₀ hz hzc (laplaceWeight_zero z)
    (laplaceWeight_deriv z) (laplaceWeight_add z) (fun s _ => (laplaceWeight_norm z s).le) x

private theorem complex_resolvent_commute {T : ℝ → Y →L[ℂ] Y} (hT : IsAnalyticC0 T)
    {M ω : ℝ} (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s))
    {z : ℂ} (hz : ω < z.re) {e : ℝ} (he : 0 ≤ e) :
    Commute (T e) (laplaceTransform T z) := by
  have hI := weightedTransform_integrable hT.2.2.2.1.continuousOn
    (fun s hs => hTn s hs.le) hz
  ext x
  simp only [ContinuousLinearMap.mul_apply, laplaceTransform_apply hI, laplaceOrbit]
  have hx : IntegrableOn (fun t => laplaceWeight z t • T t x) (Ioi 0) :=
    (ContinuousLinearMap.apply ℂ Y x).integrable_comp hI
  rw [← (T e).integral_comp_comm hx]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hte : 0 ≤ t := (mem_Ioi.mp ht).le
  change T e (laplaceWeight z t • T t x) = laplaceWeight z t • T t (T e x)
  rw [map_smul, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← hT.2.1 e t he hte, ← hT.2.1 t e hte he, add_comm e t]

private theorem regularized_resolvent_eq {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) {M ω : ℝ} (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s))
    {z : ℂ} (hz : ω < z.re) {e : ℝ} (he : 0 < e) :
    timePerturbation hT hA hB he * laplaceTransform T z =
      ((graphPerturbation hB).comp (liftResolvent z (laplaceTransform T z)
        (complex_resolvent_graph hT hA hTn hz))) * T e := by
  ext x
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply]
  let R := laplaceTransform T z
  obtain ⟨hx, _⟩ := semigroup_mem_domain hT hA he (R x)
  rw [timePerturbation_apply hT hA hB he (R x) hx]
  change B ⟨_, hx⟩ = B (graphDomainMap A (liftResolvent z R
    (complex_resolvent_graph hT hA hTn hz) (T e x)))
  congr 1
  apply Subtype.ext
  exact DFunLike.congr_fun (complex_resolvent_commute hT hTn hz he.le).eq x

private theorem regularized_resolvent_bounds {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) {M ω : ℝ} (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s)) :
    ∃ σ > max ω 0, ∃ C > 0, ∃ N > 0, ∀ z : ℂ, σ ≤ z.re →
      ‖laplaceTransform T z‖ ≤ C / ‖z‖ ∧
      ∀ e ∈ Ioc (0 : ℝ) 1, ∀ he : 0 < e,
        ‖timePerturbation hT hA hB he * laplaceTransform T z‖ ≤ N ∧
        ‖(timePerturbation hT hA hB he * laplaceTransform T z) ^ 2‖ ≤ (1 / 4 : ℝ) := by
  obtain ⟨N, hN, hNT⟩ := semigroup_locally_bounded hT 1
  obtain ⟨K, hKT⟩ := hT.2.2.2.2
  let K₀ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  have hK₀T : ∀ s ∈ Ioc (0 : ℝ) 1, s * ‖deriv T s‖ ≤ K₀ :=
    fun s hs => (hKT s hs).trans (le_max_left _ _)
  let σ₀ := max ω (2 * K₀ + 1) + 1
  have hσ₀ : max ω 0 < σ₀ := by
    dsimp [σ₀]
    have h₁ := le_max_left ω (2 * K₀ + 1)
    have h₂ := le_max_right ω (2 * K₀ + 1)
    rw [max_lt_iff]
    constructor <;> linarith
  let C := 2 * N * (2 * K₀ + 2)
  have hC : 0 < C := by dsimp [C]; positivity
  let J := {z : ℂ // σ₀ ≤ z.re} × Ioc (0 : ℝ) 1
  let getZ : J → ℂ := fun i => i.1
  let ρ : J → ℝ := fun i => (getZ i).re
  let l := comap ρ atTop
  let R : J → Y →L[ℂ] Y := fun i => laplaceTransform T (getZ i)
  have hρ : Tendsto ρ l atTop := tendsto_comap
  have hω (i : J) : ω < ρ i := (le_max_left ω 0 |>.trans_lt hσ₀).trans_le i.1.property
  have hpos (i : J) : 0 < ‖getZ i‖ :=
    (le_max_right ω 0 |>.trans_lt hσ₀).trans_le
      (i.1.property.trans (Complex.re_le_norm _))
  have hb (i : J) : ‖R i‖ ≤ C / ‖getZ i‖ := by
    apply complex_resolvent_decay hT hA hTn (by positivity) hNT hK₀ hK₀T
      ((le_max_right ω 0 |>.trans_lt hσ₀).le.trans i.1.property) (hω i)
    exact (le_max_right ω (2 * K₀ + 1)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (i.1.property.trans (Complex.re_le_norm _)))
  have hb' : ∀ᶠ i in l, ‖getZ i‖ * ‖R i‖ ≤ C := Eventually.of_forall fun i =>
    by simpa only [mul_comm ‖getZ i‖] using (le_div_iff₀ (hpos i)).mp (hb i)
  have hlim : Tendsto R l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => C / ρ i)
    · exact Eventually.of_forall fun i => (hb i).trans (by
        have hi : 0 < ρ i := (le_max_right ω 0 |>.trans_lt hσ₀).trans_le i.1.property
        exact div_le_div_of_nonneg_left hC.le hi (Complex.re_le_norm (getZ i)))
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hρ).const_mul C
  let H : J → Y →L[ℂ] Y := fun i => T i.2
  have hH : ∀ᶠ i in l, ‖H i‖ ≤ N :=
    Eventually.of_forall fun i => hNT i.2 ⟨i.2.property.1.le, i.2.property.2⟩
  have hHK (x : Y) : ∃ L : Set Y, IsCompact L ∧ ∀ᶠ i in l, H i x ∈ L :=
    ⟨(fun e => T e x) '' Icc 0 1,
      isCompact_Icc.image_of_continuousOn ((hT.2.2.1 x).mono Icc_subset_Ici_self),
      Eventually.of_forall fun i => ⟨i.2, ⟨i.2.property.1.le, i.2.property.2⟩, rfl⟩⟩
  have hR (i : J) := complex_resolvent_graph hT hA hTn (hω i)
  have hleft (i : J) := complex_resolvent_left hT hA hTn (hω i)
  obtain ⟨⟨P, hP, hnorm⟩, hsq⟩ := resolventPerturbation_sq
    (semigroup_domain_dense hT hA) hB (R := R) hR hleft hlim hC.le hb' (by positivity) hH hHK
  have hs := Metric.tendsto_nhds.mp hsq (1 / 4) (by norm_num)
  obtain ⟨b, hb₀⟩ := eventually_atTop.mp (eventually_comap.mp (hnorm.and hs))
  refine ⟨max b σ₀, hσ₀.trans_le (le_max_right _ _), C, hC, P, hP, ?_⟩
  intro z hz
  have hz₁ : σ₀ ≤ z.re := (le_max_right b σ₀).trans hz
  have hr : ‖laplaceTransform T z‖ ≤ C / ‖z‖ := by
    let i : J := (⟨z, hz₁⟩, ⟨1, by norm_num, le_rfl⟩)
    exact hb i
  refine ⟨hr, fun e he hp => ?_⟩
  let i : J := (⟨z, hz₁⟩, ⟨e, he⟩)
  obtain ⟨hi, his⟩ := hb₀ z.re ((le_max_left b σ₀).trans hz) i rfl
  have heq := regularized_resolvent_eq hT hA hB hTn (hω i) hp
  change timePerturbation hT hA hB hp * laplaceTransform T z = _ at heq
  rw [heq]
  exact ⟨hi, (by simpa only [dist_zero_right] using his.le)⟩

end ComplexResolvent

private theorem weighted_product_bound {F : Type*} [NormedRing F]
    (a : ℝ) (ha : 0 ≤ a) (P Q L J : F) :
    ‖P * L‖ + a * ‖Q * L + P * J‖ ≤
      (‖P‖ + a * ‖Q‖) * (‖L‖ + a * ‖J‖) := by
  have h₁ := norm_mul_le P L
  have h₂ := (norm_add_le (Q * L) (P * J)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have h₃ := mul_le_mul_of_nonneg_left h₂ ha
  have h₄ : 0 ≤ (a * ‖Q‖) * (a * ‖J‖) := by positivity
  nlinarith

private theorem geometric_moment_bound (C N : ℝ) (hC : 0 < C) (hN : 0 < N) :
    ∃ K > 0, ∀ {F : Type*} [NormedRing F] (b : ℝ), 0 < b →
      ∀ (R L : F), ‖R‖ ≤ C / b → ‖L‖ ≤ N → ‖L ^ 2‖ ≤ (1 / 4 : ℝ) →
      ∀ (P Q : ℕ → F), P 0 = R → Q 0 = R ^ 2 →
      (∀ k, P (k + 1) = P k * L) →
      (∀ k, Q (k + 1) = Q k * L + P k * (L * R)) →
      ∀ k : ℕ, ‖Q k‖ ≤ K * (3 / 4 : ℝ) ^ k / b ^ 2 := by
  let δ := (8 * (N + 1)^2 * (C + 1))⁻¹
  let V := C + δ * C^2
  let m := N + δ * (N * C)
  let K₀ := 2 * V * (m + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨K₀ / δ, div_pos hK₀ hδ, ?_⟩
  intro F _ b hb R L hR hL hL₂ P Q hP₀ hQ₀ hP hQ
  let a := δ * b
  let W (k : ℕ) := ‖P k‖ + a * ‖Q k‖
  have ha : 0 < a := mul_pos hδ hb
  have hW₀ : W 0 ≤ V / b := by
    dsimp only [W]
    rw [hP₀, hQ₀]
    have hR₂ : ‖R ^ 2‖ ≤ (C / b)^2 :=
      by
        rw [pow_two R, pow_two (C / b)]
        exact (norm_mul_le _ _).trans (mul_le_mul hR hR (norm_nonneg _) (by positivity))
    calc
      _ ≤ C / b + a * (C / b)^2 := add_le_add hR (mul_le_mul_of_nonneg_left hR₂ ha.le)
      _ = _ := by dsimp [a, V]; field_simp <;> ring
  have hLR : ‖L * R‖ ≤ N * (C / b) :=
    (norm_mul_le _ _).trans (mul_le_mul hL hR (norm_nonneg _) hN.le)
  have hW₁ : W 1 ≤ W 0 * m := by
    dsimp only [W]
    rw [hP 0, hQ 0]
    apply (weighted_product_bound a ha.le _ _ _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ N + a * (N * (C / b)) := add_le_add hL (mul_le_mul_of_nonneg_left hLR ha.le)
      _ = m := by dsimp [a, m]; field_simp <;> ring
  have hstep (k : ℕ) : W (k + 2) ≤ W k * (1 / 2 : ℝ) := by
    have hp : P (k + 2) = P k * L ^ 2 := by rw [show k + 2 = k + 1 + 1 by omega, hP, hP, pow_two, mul_assoc]
    have hq : Q (k + 2) = Q k * L ^ 2 + P k * (L * R * L + L ^ 2 * R) := by
      rw [show k + 2 = k + 1 + 1 by omega, hQ, hQ, hP]
      noncomm_ring
    have hJ₁ : ‖L * R * L‖ ≤ N * (C / b) * N :=
      (norm_mul_le _ _).trans (mul_le_mul hLR hL (norm_nonneg _) (by positivity))
    have hJ₂ : ‖L ^ 2 * R‖ ≤ N ^ 2 * (C / b) :=
      (norm_mul_le _ _).trans (mul_le_mul
        (by rw [pow_two L, pow_two N]; exact (norm_mul_le _ _).trans (mul_le_mul hL hL (norm_nonneg _) hN.le))
        hR (norm_nonneg _) (by positivity))
    have hJ : a * ‖L * R * L + L ^ 2 * R‖ ≤ 1 / 4 := by
      calc
        _ ≤ a * (N * (C / b) * N + N ^ 2 * (C / b)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hJ₁ hJ₂)) ha.le
        _ = 2 * δ * (N^2 * C) := by dsimp [a]; field_simp <;> ring
        _ ≤ _ := by
          dsimp [δ]
          have hden : 0 < 8 * (N + 1)^2 * (C + 1) := by positivity
          have hprod : N^2 * C ≤ (N + 1)^2 * (C + 1) := by gcongr <;> linarith
          field_simp [hden.ne']
          linarith
    dsimp only [W]
    rw [hp, hq]
    exact (weighted_product_bound a ha.le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hbase : V ≤ K₀ := by
    dsimp [K₀]
    nlinarith
  have hbase' : V * m ≤ K₀ * (3 / 4 : ℝ) := by
    dsimp [K₀]
    nlinarith
  have hW : ∀ k, W k ≤ K₀ * (3 / 4 : ℝ) ^ k / b := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
        simpa using hW₀.trans (div_le_div_of_nonneg_right hbase hb.le)
    | one =>
        calc
          W 1 ≤ (V / b) * m := hW₁.trans (mul_le_mul_of_nonneg_right hW₀ hm)
          _ = V * m / b := by ring
          _ ≤ _ := by simpa using div_le_div_of_nonneg_right hbase' hb.le
    | more k ih _ =>
        calc
          W (k + 2) ≤ W k * (1 / 2 : ℝ) := hstep k
          _ ≤ (K₀ * (3 / 4 : ℝ) ^ k / b) * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
          _ ≤ (K₀ * (3 / 4 : ℝ) ^ k / b) * (3 / 4 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = _ := by rw [pow_add]; ring
  intro k
  have h := (le_add_of_nonneg_left (norm_nonneg (P k))).trans (hW k)
  calc
    ‖Q k‖ ≤ (K₀ * (3 / 4 : ℝ)^k / b) / a :=
      (le_div_iff₀ ha).mpr (by simpa [mul_comm ‖Q k‖] using h)
    _ = _ := by dsimp [a]; field_simp <;> ring

section PositiveConvolution

variable {E : Type*} [NormedRing E] [NormedSpace ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]

private noncomputable def causalProduct (f g : ℝ → E) : ℝ → E :=
  posConvolution f g (ContinuousLinearMap.mul ℝ E)

private theorem causalProduct_of_pos (f g : ℝ → E) {t : ℝ} (ht : 0 < t) :
    causalProduct f g t = ∫ s in Ioo 0 t, f s * g (t - s) := by
  rw [causalProduct, posConvolution, indicator_of_mem (mem_Ioi.mpr ht),
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  rfl

private theorem causalProduct_at_zero (f g : ℝ → E) : causalProduct f g 0 = 0 := by
  simp [causalProduct, posConvolution]

private theorem causalProduct_scaled (f g : ℝ → E) {t : ℝ} (ht : 0 < t) :
    causalProduct f g t = t • ∫ s in Ioo (0 : ℝ) 1, f (t * s) * g (t * (1 - s)) := by
  rw [causalProduct, posConvolution, indicator_of_mem (mem_Ioi.mpr ht)]
  have h := intervalIntegral.smul_integral_comp_mul_left (f := fun s => f s * g (t - s))
    (a := 0) (b := 1) t
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h
  simp_rw [mul_sub, mul_one]
  exact h.symm

private theorem causalProduct_bound {f g : ℝ → E} {a M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : ∀ s ∈ Ioc 0 a, ‖f s‖ ≤ M) (hg : ∀ s ∈ Ioc 0 a, ‖g s‖ ≤ N) :
    ∀ t ∈ Ioc 0 a, ‖causalProduct f g t‖ ≤ t * (M * N) := by
  intro t ht
  rw [causalProduct, posConvolution, indicator_of_mem (mem_Ioi.mpr ht.1)]
  rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hAE : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t), ‖f s * g (t - s)‖ ≤ M * N := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (norm_mul_le _ _).trans (mul_le_mul (hf s ⟨hs.1, hs.2.le.trans ht.2⟩)
      (hg (t-s) ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩)
      (norm_nonneg _) hM)
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
    ⟨by simp [Measure.restrict_apply_univ]⟩
  apply (norm_integral_le_of_norm_le (integrable_const (M * N)) hAE).trans
  rw [integral_const]
  simp [Measure.restrict_apply_univ, Real.volume_Ioo, max_eq_left ht.1.le, mul_comm]

private theorem causalProduct_continuousOn [CompleteSpace E] {f g : ℝ → E}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hfB : ∀ a > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 a, ‖f s‖ ≤ M)
    (hgB : ∀ a > 0, ∃ N ≥ 0, ∀ s ∈ Ioc 0 a, ‖g s‖ ≤ N) :
    ContinuousOn (causalProduct f g) (Ioi 0) := by
  intro t ht
  have ht₀ : 0 < t := ht
  let F (r s : ℝ) := f (r * s) * g (r * (1 - s))
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  obtain ⟨M, hM, hMf⟩ := hfB (t + 1) (by positivity)
  obtain ⟨N, hN, hNg⟩ := hgB (t + 1) (by positivity)
  have hU : ∀ᶠ r in 𝓝 t, r ∈ Ioo 0 (t + 1) := Ioo_mem_nhds ht₀ (lt_add_one t)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, Measure.restrict_apply_univ]⟩
  have hi : Tendsto (fun r => ∫ s, F r s ∂μ) (𝓝 t) (𝓝 (∫ s, F t s ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M * N)
    · filter_upwards [hU] with r hr
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
      refine (hf.comp (continuous_const.mul continuous_id).continuousOn ?_).mul
        (hg.comp (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn ?_)
      · exact fun s hs => mul_pos hr.1 hs.1
      · exact fun s hs => mul_pos hr.1 (sub_pos.mpr hs.2)
    · filter_upwards [hU] with r hr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      have h₁ : r * s ∈ Ioc 0 (t + 1) := ⟨mul_pos hr.1 hs.1,
        (mul_le_of_le_one_right hr.1.le hs.2.le).trans hr.2.le⟩
      have h₂ : r * (1 - s) ∈ Ioc 0 (t + 1) := ⟨mul_pos hr.1 (sub_pos.mpr hs.2),
        (mul_le_of_le_one_right hr.1.le (sub_le_self 1 hs.1.le)).trans hr.2.le⟩
      exact (norm_mul_le _ _).trans (mul_le_mul (hMf _ h₁) (hNg _ h₂) (norm_nonneg _) hM)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      have h₁ : ContinuousAt f (t * s) :=
        (hf _ (mul_pos ht₀ hs.1)).continuousAt (Ioi_mem_nhds (mul_pos ht₀ hs.1))
      have h₂ : ContinuousAt g (t * (1-s)) :=
        (hg _ (mul_pos ht₀ (sub_pos.mpr hs.2))).continuousAt (Ioi_mem_nhds (mul_pos ht₀ (sub_pos.mpr hs.2)))
      have hc₁ : ContinuousAt (fun r : ℝ => r * s) t := by fun_prop
      have hc₂ : ContinuousAt (fun r : ℝ => r * (1 - s)) t := by fun_prop
      exact (h₁.tendsto.comp hc₁.tendsto).mul (h₂.tendsto.comp hc₂.tendsto)
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, causalProduct_scaled f g ht₀]
  apply (tendsto_id.smul hi).congr'
  filter_upwards [hU] with r hr
  exact (causalProduct_scaled f g hr.1).symm

end PositiveConvolution

section ConvolutionTransform

variable {E : Type*} [NormedRing E] [realSpace : NormedSpace ℝ E]
  [IsScalarTower ℝ E E] [realComm : SMulCommClass ℝ E E] [CompleteSpace E]

private def PosLocBounded (f : ℝ → E) : Prop :=
  ∀ a > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 a, ‖f s‖ ≤ M

private theorem causalIntegrand_integrable {f g : ℝ → E}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hfb : PosLocBounded f) (hgb : PosLocBounded g) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => f s * g (t - s)) (Ioo 0 t) := by
  obtain ⟨M, hM, hMf⟩ := hfb t ht
  obtain ⟨N, hN, hNg⟩ := hgb t ht
  have hc : ContinuousOn (fun s => f s * g (t - s)) (Ioo 0 t) :=
    (hf.mono fun s hs => hs.1).mul
      (hg.comp (continuous_const.sub continuous_id).continuousOn fun s hs => sub_pos.mpr hs.2)
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
    ⟨by simp [Measure.restrict_apply_univ]⟩
  apply (integrable_const (M * N)).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (norm_mul_le _ _).trans (mul_le_mul (hMf s ⟨hs.1, hs.2.le⟩)
    (hNg (t-s) ⟨sub_pos.mpr hs.2, sub_le_self _ hs.1.le⟩) (norm_nonneg _) hM)

private noncomputable def timeMoment (f : ℝ → E) : ℝ → E := fun t => t • f t

private theorem timeMoment_local {f : ℝ → E} (hf : PosLocBounded f) :
    PosLocBounded (timeMoment f) := by
  intro a ha
  obtain ⟨M, hM, hMf⟩ := hf a ha
  refine ⟨a * M, by positivity, fun s hs => ?_⟩
  rw [timeMoment, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
  exact mul_le_mul hs.2 (hMf s hs) (norm_nonneg _) ha.le

private theorem timeMoment_causalProduct {f g : ℝ → E} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) (hfb : PosLocBounded f) (hgb : PosLocBounded g)
    {t : ℝ} (ht : 0 < t) :
    timeMoment (causalProduct f g) t =
      causalProduct (timeMoment f) g t + causalProduct f (timeMoment g) t := by
  rw [timeMoment, causalProduct_of_pos f g ht, causalProduct_of_pos _ _ ht,
    causalProduct_of_pos _ _ ht, ← integral_smul, ← integral_add]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro s _
    simp only [timeMoment, smul_mul_assoc, mul_smul_comm, ← add_smul, add_sub_cancel]
  · exact causalIntegrand_integrable (continuous_id.continuousOn.smul hf) hg (timeMoment_local hfb) hgb ht
  · exact causalIntegrand_integrable hf (continuous_id.continuousOn.smul hg) hfb (timeMoment_local hgb) ht

variable [NormedAlgebra ℂ E] [IsScalarTower ℝ ℂ E]

private theorem laplaceWeight_causalProduct (f g : ℝ → E) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    laplaceWeight z t • causalProduct f g t =
      causalProduct (fun s => laplaceWeight z s • f s) (fun s => laplaceWeight z s • g s) t := by
  rw [causalProduct_of_pos f g ht, causalProduct_of_pos _ _ ht, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  change laplaceWeight z t • (f s * g (t - s)) =
    (laplaceWeight z s • f s) * (laplaceWeight z (t - s) • g (t - s))
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← laplaceWeight_add, add_sub_cancel]

private theorem laplace_causalProduct {f g : ℝ → E} {z : ℂ}
    (hf : IntegrableOn (fun t => laplaceWeight z t • f t) (Ioi 0))
    (hg : IntegrableOn (fun t => laplaceWeight z t • g t) (Ioi 0)) :
    IntegrableOn (fun t => laplaceWeight z t • causalProduct f g t) (Ioi 0) ∧
      laplaceTransform (causalProduct f g) z = laplaceTransform f z * laplaceTransform g z := by
  have hI : Integrable (causalProduct (fun s => laplaceWeight z s • f s)
      (fun s => laplaceWeight z s • g s)) :=
    integrable_posConvolution hf hg (ContinuousLinearMap.mul ℝ E)
  have he t (ht : t ∈ Ioi (0 : ℝ)) := laplaceWeight_causalProduct f g z (mem_Ioi.mp ht)
  refine ⟨hI.integrableOn.congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi, ?_⟩
  unfold laplaceTransform
  calc
    _ = ∫ t in Ioi (0 : ℝ), causalProduct (fun s => laplaceWeight z s • f s)
        (fun s => laplaceWeight z s • g s) t := setIntegral_congr_fun measurableSet_Ioi he
    _ = ∫ t in Ioi (0 : ℝ), ∫ s in 0..t,
        (laplaceWeight z s • f s) * (laplaceWeight z (t - s) • g (t - s)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      rw [causalProduct, posConvolution, indicator_of_mem ht]
      rfl
    _ = _ := integral_posConvolution hf hg (ContinuousLinearMap.mul ℝ E)

private theorem laplace_mul_left {f : ℝ → E} {z : ℂ} (C : E)
    (hf : IntegrableOn (fun t => laplaceWeight z t • f t) (Ioi 0)) :
    IntegrableOn (fun t => laplaceWeight z t • (C * f t)) (Ioi 0) ∧
      laplaceTransform (fun t => C * f t) z = C * laplaceTransform f z := by
  have h := (ContinuousLinearMap.mul ℝ E C).integrable_comp hf
  refine ⟨h.congr (Eventually.of_forall fun t => ?_), ?_⟩
  change C * (laplaceWeight z t • f t) = laplaceWeight z t • (C * f t)
  exact mul_smul_comm (laplaceWeight z t) C (f t)
  simpa only [laplaceTransform, ContinuousLinearMap.mul_apply', mul_smul_comm] using
    (ContinuousLinearMap.mul ℂ E C).integral_comp_comm hf

private noncomputable def boundedDyson (T : ℝ → E) (C : E) : ℕ → ℝ → E
  | 0 => T
  | k + 1 => causalProduct (boundedDyson T C k) (fun t => C * T t)

private theorem boundedDyson_local {T : ℝ → E} {C : E}
    (hT : ContinuousOn T (Ioi 0)) (hTb : PosLocBounded T) (k : ℕ) :
    ContinuousOn (boundedDyson T C k) (Ioi 0) ∧ PosLocBounded (boundedDyson T C k) := by
  have hCB : PosLocBounded (fun t => C * T t) := by
    intro a ha
    obtain ⟨M, hM, hMT⟩ := hTb a ha
    exact ⟨‖C‖ * M, by positivity, fun s hs => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hMT s hs) (norm_nonneg _))⟩
  induction k with
  | zero => exact ⟨hT, hTb⟩
  | succ k ih =>
      refine ⟨causalProduct_continuousOn ih.1 (continuousOn_const.mul hT) ih.2 hCB, ?_⟩
      intro a ha
      obtain ⟨M, hM, hM'⟩ := ih.2 a ha
      obtain ⟨N, hN, hN'⟩ := hCB a ha
      refine ⟨a * (M * N), by positivity, fun t ht => ?_⟩
      exact (causalProduct_bound hM hN hM' hN' t ht).trans
        (mul_le_mul_of_nonneg_right ht.2 (by positivity))

private theorem boundedDyson_transform {T : ℝ → E} {z : ℂ} (C : E)
    (hT : IntegrableOn (fun t => laplaceWeight z t • T t) (Ioi 0)) (k : ℕ) :
    IntegrableOn (fun t => laplaceWeight z t • boundedDyson T C k t) (Ioi 0) ∧
      laplaceTransform (boundedDyson T C k) z =
        laplaceTransform T z * (C * laplaceTransform T z)^k := by
  induction k with
  | zero => simpa [boundedDyson] using hT
  | succ k ih =>
      have hC := laplace_mul_left C hT
      obtain ⟨hI, hE⟩ := laplace_causalProduct ih.1 hC.1
      refine ⟨hI, ?_⟩
      change laplaceTransform (causalProduct _ _) z = _
      rw [hE, ih.2, hC.2, pow_succ, mul_assoc]

private theorem boundedDyson_moment_step {T : ℝ → E} {z : ℂ} (C : E)
    (hTc : ContinuousOn T (Ioi 0)) (hTb : PosLocBounded T)
    (hT : IntegrableOn (fun t => laplaceWeight z t • T t) (Ioi 0))
    (hT₁ : IntegrableOn (fun t => laplaceWeight z t • timeMoment T t) (Ioi 0)) (k : ℕ)
    (hk : IntegrableOn (fun t => laplaceWeight z t • timeMoment (boundedDyson T C k) t) (Ioi 0)) :
    IntegrableOn (fun t => laplaceWeight z t • timeMoment (boundedDyson T C (k + 1)) t) (Ioi 0) ∧
      laplaceTransform (timeMoment (boundedDyson T C (k + 1))) z =
        laplaceTransform (timeMoment (boundedDyson T C k)) z * (C * laplaceTransform T z) +
        laplaceTransform (boundedDyson T C k) z * (C * laplaceTransform (timeMoment T) z) := by
  let G (t : ℝ) := C * T t
  let F := boundedDyson T C k
  have hG : ContinuousOn G (Ioi 0) := continuousOn_const.mul hTc
  have hGb : PosLocBounded G := by
    intro a ha
    obtain ⟨M, hM, hMf⟩ := hTb a ha
    exact ⟨‖C‖ * M, by positivity, fun t ht => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hMf t ht) (norm_nonneg _))⟩
  obtain ⟨hFc, hFb⟩ := boundedDyson_local (C := C) hTc hTb k
  have hG₁ (t : ℝ) : timeMoment G t = C * timeMoment T t := by
    unfold timeMoment G
    symm
    exact @mul_smul_comm ℝ E _ realSpace.toModule.toSMul realComm t C (T t)
  have hGz := laplace_mul_left C hT
  have hG₁z := laplace_mul_left C hT₁
  have hi : IntegrableOn (fun t => laplaceWeight z t • timeMoment G t) (Ioi 0) := by
    simpa only [hG₁] using hG₁z.1
  obtain ⟨hI, he⟩ := laplace_causalProduct hk hGz.1
  obtain ⟨hI', he'⟩ := laplace_causalProduct (boundedDyson_transform C hT k).1 hi
  have hEq t (ht : t ∈ Ioi (0 : ℝ)) :
      laplaceWeight z t • timeMoment (boundedDyson T C (k + 1)) t =
        laplaceWeight z t • causalProduct (timeMoment F) G t +
        laplaceWeight z t • causalProduct F (timeMoment G) t := by
    change laplaceWeight z t • timeMoment (causalProduct F G) t = _
    rw [timeMoment_causalProduct hFc hG hFb hGb ht, smul_add]
  refine ⟨(hI.add hI').congr_fun (fun t ht => (hEq t ht).symm) measurableSet_Ioi, ?_⟩
  have hE₁ : laplaceTransform (timeMoment G) z = C * laplaceTransform (timeMoment T) z := by
    simpa only [laplaceTransform, hG₁] using hG₁z.2
  calc
    _ = ∫ t in Ioi (0 : ℝ), laplaceWeight z t • causalProduct (timeMoment F) G t +
        laplaceWeight z t • causalProduct F (timeMoment G) t :=
      setIntegral_congr_fun measurableSet_Ioi hEq
    _ = laplaceTransform (causalProduct (timeMoment F) G) z +
        laplaceTransform (causalProduct F (timeMoment G)) z := integral_add hI hI'
    _ = _ := by rw [he, he', hGz.2, hE₁]

end ConvolutionTransform

private theorem semigroup_laplace_moment {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y}
    (hT : IsAnalyticC0 T) {z : ℂ}
    (hint : IntegrableOn (fun t => laplaceWeight z t • T t) (Ioi 0)) :
    IntegrableOn (fun t => laplaceWeight z t • timeMoment T t) (Ioi 0) ∧
      laplaceTransform (timeMoment T) z = (laplaceTransform T z)^2 := by
  obtain ⟨hI, he⟩ := laplace_causalProduct hint hint
  have hEq t (ht : t ∈ Ioi (0 : ℝ)) : causalProduct T T t = timeMoment T t := by
    rw [causalProduct_of_pos T T ht, timeMoment]
    calc
      _ = ∫ _ in Ioo (0 : ℝ) t, T t := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        change (T s).comp (T (t - s)) = T t
        rw [← hT.2.1 _ _ hs.1.le (sub_nonneg.mpr hs.2.le), add_sub_cancel]
      _ = _ := by simp [integral_const, Measure.restrict_apply_univ, Real.volume_Ioo, (mem_Ioi.mp ht).le]
  refine ⟨hI.congr_fun (fun t ht => by dsimp only; rw [hEq t ht]) measurableSet_Ioi, ?_⟩
  rw [pow_two, ← he]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hEq t ht])


private theorem regularizedDyson_moment_decay {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) {M ω : ℝ} (hTn : ∀ s ≥ 0, ‖T s‖ ≤ M * Real.exp (ω * s)) :
    ∃ σ > max ω 0, ∃ K > 0, ∀ z : ℂ, σ ≤ z.re →
      ∀ e ∈ Ioc (0 : ℝ) 1, ∀ he : 0 < e, ∀ k : ℕ,
        let F := boundedDyson T (timePerturbation hT hA hB he) k
        IntegrableOn (fun t => laplaceWeight z t • timeMoment F t) (Ioi 0) ∧
        ‖laplaceTransform (timeMoment F) z‖ ≤ K * (3/4 : ℝ)^k / ‖z‖^2 := by
  obtain ⟨σ, hσ, C, hC, N, hN, hb⟩ := regularized_resolvent_bounds hT hA hB hTn
  obtain ⟨K, hK, hK'⟩ := geometric_moment_bound C N hC hN
  refine ⟨σ, hσ, K, hK, fun z hz e he hpos k => ?_⟩
  let V := timePerturbation hT hA hB hpos
  let R := laplaceTransform T z
  let P (j : ℕ) := laplaceTransform (boundedDyson T V j) z
  let Q (j : ℕ) := laplaceTransform (timeMoment (boundedDyson T V j)) z
  have hTb : PosLocBounded T := by
    intro a _
    obtain ⟨L, hL, hLt⟩ := semigroup_locally_bounded hT a
    exact ⟨L, by positivity, fun t ht => hLt t ⟨ht.1.le, ht.2⟩⟩
  have hω : ω < z.re := (le_max_left ω 0 |>.trans_lt hσ).trans_le hz
  have hzn : 0 < ‖z‖ :=
    (le_max_right ω 0 |>.trans_lt hσ).trans_le (hz.trans (Complex.re_le_norm _))
  have hTc := hT.2.2.2.1.continuousOn
  have hTz := weightedTransform_integrable hTc (fun s hs => hTn s hs.le) hω
  obtain ⟨hT₁, hT₁eq⟩ := semigroup_laplace_moment hT hTz
  have hI : ∀ j, IntegrableOn (fun t => laplaceWeight z t • timeMoment (boundedDyson T V j) t) (Ioi 0) := by
    intro j
    induction j with
    | zero => exact hT₁
    | succ j ih => exact (boundedDyson_moment_step V hTc hTb hTz hT₁ j ih).1
  have hP (j : ℕ) : P (j + 1) = P j * (V * R) := by
    dsimp [P, R]
    rw [(boundedDyson_transform V hTz (j + 1)).2, (boundedDyson_transform V hTz j).2,
      pow_succ, mul_assoc]
  have hQ (j : ℕ) : Q (j + 1) = Q j * (V * R) + P j * ((V * R) * R) := by
    dsimp [P, Q, R]
    rw [(boundedDyson_moment_step V hTc hTb hTz hT₁ j (hI j)).2, hT₁eq, pow_two, mul_assoc V]
  have hR := (hb z hz).1
  obtain ⟨hV, hV₂⟩ := (hb z hz).2 e he hpos
  exact ⟨hI k, hK' ‖z‖ hzn R (V * R) hR hV hV₂ P Q rfl hT₁eq hP hQ k⟩


open scoped FourierTransform RealInnerProductSpace

private noncomputable def verticalPoint (σ w : ℝ) : ℂ :=
  (σ : ℂ) + (↑(2 * Real.pi * w) : ℂ) * Complex.I

private theorem verticalPoint_re (σ w : ℝ) : (verticalPoint σ w).re = σ := by
  simp [verticalPoint, Complex.mul_re]

private theorem vertical_majorant {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun w => (‖verticalPoint σ w‖^2)⁻¹) ∧
    (∫ w, (‖verticalPoint σ w‖^2)⁻¹) = 1 / (2 * σ) := by
  let a := 2 * Real.pi / σ
  let g (w : ℝ) := (1 + w ^ 2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hEq (w : ℝ) : (‖verticalPoint σ w‖^2)⁻¹ = (σ^2)⁻¹ * g (a*w) := by
    have hsq : ‖verticalPoint σ w‖^2 = σ^2 + (2 * Real.pi * w)^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [verticalPoint, Complex.mul_re, Complex.mul_im, pow_two]
    have he : σ^2 + (2 * Real.pi * w)^2 = σ^2 * (1 + (a * w)^2) := by
      dsimp [a]
      field_simp [hσ.ne'] <;> ring
    rw [hsq, he, mul_inv]
  simp_rw [hEq]
  constructor
  · exact ((integrable_comp_mul_left_iff g ha.ne').mpr integrable_inv_one_add_sq).const_mul _
  · rw [integral_const_mul, Measure.integral_comp_mul_left]
    change (σ ^ 2)⁻¹ * (|a⁻¹| * (∫ w, (1 + w^2)⁻¹)) = _
    rw [integral_univ_inv_one_add_sq, abs_of_nonneg (inv_nonneg.mpr ha.le)]
    dsimp [a]
    field_simp [hσ.ne', Real.pi_ne_zero] <;> ring

private theorem fourier_eq_laplace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ℝ → Y) (σ w : ℝ) :
    𝓕 (indicator (Ioi (0 : ℝ)) (fun t => laplaceWeight (σ : ℂ) t • f t)) w =
      laplaceTransform f (verticalPoint σ w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, laplaceTransform, ← integral_indicator measurableSet_Ioi]
  congr 1 with t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem ht, laplaceWeight, smul_smul, ← Complex.exp_add]
    congr 3
    simp only [verticalPoint, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  · simp [indicator_of_notMem ht]

private theorem laplace_inversion_bound {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {f : ℝ → Y} (hf : ContinuousOn f (Ioi 0))
    {σ : ℝ} (hσ : 0 < σ) {K : ℝ} (hK : 0 ≤ K)
    (hi : IntegrableOn (fun t => laplaceWeight (σ : ℂ) t • f t) (Ioi 0))
    (hb : ∀ w : ℝ, ‖laplaceTransform f (verticalPoint σ w)‖ ≤ K / ‖verticalPoint σ w‖^2)
    {t : ℝ} (ht : 0 < t) : ‖laplaceWeight (σ : ℂ) t • f t‖ ≤ K / (2 * σ) := by
  let g := indicator (Ioi (0 : ℝ)) (fun t => laplaceWeight (σ : ℂ) t • f t)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have hgc : ContinuousAt g t := by
    have hcont : ContinuousAt (fun s => laplaceWeight (σ : ℂ) s • f s) t :=
      (laplaceWeight_continuous (σ : ℂ)).continuousAt.smul ((hf t ht).continuousAt (Ioi_mem_nhds ht))
    apply hcont.congr
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (indicator_of_mem hs (fun r : ℝ => laplaceWeight (σ : ℂ) r • f r)).symm
  have hcf : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hnorm (w : ℝ) : ‖𝓕 g w‖ ≤ K * (‖verticalPoint σ w‖^2)⁻¹ := by
    rw [fourier_eq_laplace f σ w, ← div_eq_mul_inv]
    exact hb w
  obtain ⟨hI, hIeq⟩ := vertical_majorant hσ
  have hmajorant := hI.const_mul K
  have hgf : Integrable (𝓕 g) :=
    hmajorant.mono' hcf.aestronglyMeasurable (Eventually.of_forall hnorm)
  have heq := hg.fourierInv_fourier_eq hgf hgc
  change 𝓕⁻ (𝓕 g) t = g t at heq
  rw [Real.fourierInv_eq] at heq
  rw [← indicator_of_mem (mem_Ioi.mpr ht) (fun t => laplaceWeight (σ : ℂ) t • f t)]
  change ‖g t‖ ≤ _
  rw [← heq]
  calc
    _ ≤ ∫ w, K * (‖verticalPoint σ w‖^2)⁻¹ := by
      apply norm_integral_le_of_norm_le hmajorant
      filter_upwards with w
      simpa only [Circle.norm_smul] using hnorm w
    _ = _ := by simp [integral_const_mul, hIeq, div_eq_mul_inv]

private theorem regularizedDyson_geometric {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) :
    ∃ σ > 0, ∃ K > 0, ∀ e ∈ Ioc (0 : ℝ) 1, ∀ he : 0 < e, ∀ k : ℕ, ∀ t > 0,
      ‖boundedDyson T (timePerturbation hT hA hB he) k t‖ ≤
        K * Real.exp (σ * t) * (3/4 : ℝ)^k := by
  obtain ⟨M, ω, _, _, hTn⟩ := semigroup_exp_bound hT
  obtain ⟨σ, hσ, K, hK, hD⟩ := regularizedDyson_moment_decay hT hA hB hTn
  have hσ₀ : 0 < σ := (le_max_right ω 0).trans_lt hσ
  refine ⟨σ, hσ₀, K * Real.exp 1, by positivity, ?_⟩
  intro e he hp k t ht
  let F := boundedDyson T (timePerturbation hT hA hB hp) k
  let τ := σ + 1 / t
  have hτ : σ ≤ τ := le_add_of_nonneg_right (by positivity)
  have hτ₀ : 0 < τ := hσ₀.trans_le hτ
  have hTb : PosLocBounded T := by
    intro a _
    obtain ⟨L, hL, hLt⟩ := semigroup_locally_bounded hT a
    exact ⟨L, by positivity, fun s hs => hLt s ⟨hs.1.le, hs.2⟩⟩
  have hFc := (boundedDyson_local (C := timePerturbation hT hA hB hp)
    hT.2.2.2.1.continuousOn hTb k).1
  have hhi : IntegrableOn (fun s => laplaceWeight (τ : ℂ) s • timeMoment F s) (Ioi 0) :=
    (hD (τ : ℂ) (by simpa using hτ) e he hp k).1
  have hh := laplace_inversion_bound (f := timeMoment F) (continuous_id.continuousOn.smul hFc)
    hτ₀ (K := K * (3/4 : ℝ)^k) (by positivity) hhi
    (fun w => (hD (verticalPoint τ w) (by rw [verticalPoint_re]; exact hτ) e he hp k).2) ht
  rw [norm_smul, laplaceWeight_norm, Complex.ofReal_re, timeMoment, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at hh
  have hprod : 1 ≤ 2 * τ * t := by
    have heq : τ * t = σ*t + 1 := by dsimp [τ]; field_simp [ht.ne']
    nlinarith
  have hk : 0 ≤ K * (3 / 4 : ℝ)^k := by positivity
  have h := (le_div_iff₀ (by positivity : 0 < 2 * τ)).mp hh
  have h' : Real.exp (-τ * t) * ‖F t‖ ≤ K * (3 / 4 : ℝ)^k := by
    calc
      _ ≤ (Real.exp (-τ * t) * ‖F t‖) * (2 * τ * t) :=
        le_mul_of_one_le_right (by positivity) hprod
      _ = (Real.exp (-τ * t) * (t * ‖F t‖)) * (2 * τ) := by ring
      _ ≤ _ := h
  calc
    ‖F t‖ = Real.exp (τ*t) * (Real.exp (-τ*t) * ‖F t‖) := by
      rw [← mul_assoc, ← Real.exp_add, show τ*t + -τ*t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (τ*t) * (K * (3 / 4 : ℝ)^k) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by
      rw [show τ * t = σ * t + 1 by dsimp [τ]; field_simp [ht.ne'], Real.exp_add]
      ring


private theorem exists_strongLimit_of_dense [CompleteSpace X] {ι : Type*} {l : Filter ι}
    [NeBot l] {D : Submodule 𝕜 X} (hD : Dense (D : Set X))
    {F : ι → X →L[𝕜] X} {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ᶠ i in l, ‖F i‖ ≤ M)
    (hlim : ∀ x : D, ∃ y, Tendsto (fun i => F i (x : X)) l (𝓝 y)) :
    ∃ L : X →L[𝕜] X, ‖L‖ ≤ M ∧ ∀ x, Tendsto (fun i => F i x) l (𝓝 (L x)) := by
  choose f hf using hlim
  let g : D →ₗ[𝕜] X :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (hf (x + y))
        (by simpa only [Submodule.coe_add, map_add] using (hf x).add (hf y))
      map_smul' := fun c x => tendsto_nhds_unique (hf (c • x))
        (by simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using
          (hf x).const_smul c) }
  have hg (x : D) : ‖g x‖ ≤ M * ‖x‖ := by
    apply le_of_tendsto (hf x).norm
    exact hM.mono fun i hi => ((F i).le_opNorm (x : X)).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  let G := g.mkContinuous M hg
  let L := G.extend D.subtypeL
  have he (x : D) : L x = G x :=
    G.extend_eq (e := D.subtypeL) (denseRange_subtype_val.mpr hD) isometry_subtype_coe.isUniformInducing x
  have hL : ‖L‖ ≤ M := by
    refine L.opNorm_le_bound hM₀ fun x => ?_
    have hc : IsClosed {y : X | ‖L y‖ ≤ M * ‖y‖} :=
      isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
    refine (hc.closure_subset_iff.mpr ?_) (hD x)
    intro y hy
    change ‖L (⟨y, hy⟩ : D)‖ ≤ M * ‖y‖
    rw [he]
    exact hg ⟨y, hy⟩
  refine ⟨L, hL, fun x => ?_⟩
  have hzero := dense_tendsto_zero_of_bound hD (L := fun i => F i - L)
    (M := M + M) (add_nonneg hM₀ hM₀)
    (hM.mono fun i hi => (norm_sub_le _ _).trans (add_le_add hi hL))
    (fun y hy => by
      have hh := (hf ⟨y, hy⟩).sub_const (L y)
      rw [show f ⟨y, hy⟩ = L y from (he ⟨y, hy⟩).symm, sub_self] at hh
      exact hh) x
  simpa only [ContinuousLinearMap.sub_apply, sub_add_cancel, zero_add] using hzero.add_const (L x)

private theorem timePerturbation_mul_semigroup {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) {e r : ℝ}
    (he : 0 < e) (hr : 0 ≤ r) :
    timePerturbation hT hA hB he * T r =
      timePerturbation hT hA hB (show 0 < e + r by positivity) := by
  ext x
  have hx := (semigroup_mem_domain hT hA (show 0 < e + r by positivity) x).choose
  have hx' : T e (T r x) ∈ D := by
    rw [← ContinuousLinearMap.comp_apply, ← hT.2.1 _ _ he.le hr]
    exact hx
  change timePerturbation hT hA hB he (T r x) = _
  rw [timePerturbation_apply hT hA hB he (T r x) hx',
    timePerturbation_apply hT hA hB _ x hx]
  congr 1
  apply Subtype.ext
  exact congrArg (fun L : X →L[𝕜] X => L x) (hT.2.1 _ _ he.le hr).symm

private noncomputable def domainPerturbationOrbit {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (x : D) (r : ℝ) : X :=
  if hr : 0 ≤ r then
    graphPerturbation hB ⟨(T r (x : X), T r (A x)),
      by obtain ⟨hx, hAx⟩ := semigroup_domain_invariant hT hA x hr
         exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨_, hx⟩, rfl, hAx⟩⟩
  else 0

private theorem domainPerturbationOrbit_continuousOn {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (x : D) :
    ContinuousOn (domainPerturbationOrbit hT hA hB x) (Ici 0) := by
  unfold domainPerturbationOrbit
  exact continuousOn_graph_apply (hT.2.2.1 _) (hT.2.2.1 _) _ _

private theorem domainPerturbationOrbit_apply {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (x : D) {r : ℝ} (hr : 0 < r) :
    domainPerturbationOrbit hT hA hB x r = timePerturbation hT hA hB hr x := by
  obtain ⟨hx, hAx⟩ := semigroup_domain_invariant hT hA x hr.le
  rw [timePerturbation_apply hT hA hB hr (x : X) hx, domainPerturbationOrbit, dif_pos hr.le]
  rfl

private noncomputable def dysonStepSize (n : ℕ) : ℝ := (1 + (n : ℝ))⁻¹

private theorem dysonStepSize_pos (n : ℕ) : 0 < dysonStepSize n := by
  unfold dysonStepSize
  positivity

private theorem dysonStepSize_le (n : ℕ) : dysonStepSize n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg n))

private theorem dysonStepSize_tendsto : Tendsto dysonStepSize atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) hh
  exact tendsto_inv_atTop_zero.comp h

private noncomputable def approximatingDyson {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) (n k : ℕ) :=
  boundedDyson T (timePerturbation hT hA hB (dysonStepSize_pos n)) k

private theorem approximatingDyson_exists_limit {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (hbound : ∀ n k : ℕ, ∀ t > 0,
      ‖approximatingDyson hT hA hB n k t‖ ≤ K * Real.exp (σ * t) * (3/4 : ℝ)^k) :
    ∃ S : ℕ → ℝ → Y →L[ℂ] Y,
      (∀ t, S 0 t = T t) ∧ (∀ k, S (k+1) 0 = 0) ∧
      (∀ k t, 0 < t → ‖S k t‖ ≤ K * Real.exp (σ * t) * (3/4 : ℝ)^k) ∧
      (∀ k t, 0 ≤ t → ∀ x,
        Tendsto (fun n => approximatingDyson hT hA hB n k t x) atTop (𝓝 (S k t x))) ∧
      (∀ k t, 0 < t → ∀ x : D, S (k+1) t x =
        ∫ s in Ioo 0 t, S k s (domainPerturbationOrbit hT hA hB x (t - s))) := by
  let F := approximatingDyson hT hA hB
  let G (k : ℕ) (t : ℝ) : ℝ := K * Real.exp (σ * t) * (3/4 : ℝ)^k
  have hG₀ (k : ℕ) (t : ℝ) : 0 ≤ G k t := by dsimp [G]; positivity
  have hTb : PosLocBounded T := by
    intro a _
    obtain ⟨L, hL, hLt⟩ := semigroup_locally_bounded hT a
    exact ⟨L, by positivity, fun s hs => hLt s ⟨hs.1.le, hs.2⟩⟩
  have hTc := hT.2.2.2.1.continuousOn
  have hC (n : ℕ) : ContinuousOn (fun r => timePerturbation hT hA hB (dysonStepSize_pos n) * T r)
      (Ioi 0) := continuousOn_const.mul hTc
  have hCb (n : ℕ) : PosLocBounded (fun r => timePerturbation hT hA hB (dysonStepSize_pos n) * T r) := by
    intro a ha
    obtain ⟨M, hM, hM'⟩ := hTb a ha
    exact ⟨_, mul_nonneg (norm_nonneg _) hM, fun r hr =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM' r hr) (norm_nonneg _))⟩
  have hlocal (n k : ℕ) : ContinuousOn (F n k) (Ioi 0) ∧ PosLocBounded (F n k) :=
    boundedDyson_local hTc hTb k
  have hzero (n k : ℕ) : F n (k+1) 0 = 0 := by
    change causalProduct (F n k) (fun r => timePerturbation hT hA hB (dysonStepSize_pos n) * T r) 0 = 0
    exact causalProduct_at_zero _ _
  have hstep {k : ℕ} {P : ℝ → Y →L[ℂ] Y}
      (hP : ∀ t, 0 < t → ∀ x, Tendsto (fun n => F n k t x) atTop (𝓝 (P t x)))
      {t : ℝ} (ht : 0 < t) (x : D) :
      Tendsto (fun n => F n (k+1) t x) atTop
        (𝓝 (∫ s in Ioo 0 t, P s (domainPerturbationOrbit hT hA hB x (t - s)))) := by
    let g := domainPerturbationOrbit hT hA hB x
    have hgc := domainPerturbationOrbit_continuousOn hT hA hB x
    obtain ⟨N, hN⟩ := isCompact_Icc.bddAbove_image
      ((hgc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (t+1) ⊆ Ici 0)).norm)
    let J (n : ℕ) (s : ℝ) := F n k s (g (dysonStepSize n + (t-s)))
    have hJn (n : ℕ) : (∫ s in Ioo 0 t, J n s) = F n (k+1) t x := by
      let C := timePerturbation hT hA hB (dysonStepSize_pos n)
      change _ = (causalProduct (F n k) (fun r => C * T r) t) x
      let Jc (s : ℝ) := F n k s * (C * T (t - s))
      have hJc : Integrable Jc (volume.restrict (Ioo 0 t)) :=
        causalIntegrand_integrable (hlocal n k).1 (hC n) (hlocal n k).2 (hCb n) ht
      rw [causalProduct_of_pos _ _ ht]
      change _ = (ContinuousLinearMap.apply ℂ Y (x : Y)) (∫ s in Ioo 0 t, Jc s)
      rw [← ContinuousLinearMap.integral_comp_comm _ hJc]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      change F n k s (g (dysonStepSize n + (t-s))) = F n k s ((C * T (t-s)) x)
      dsimp only [g, C]
      rw [domainPerturbationOrbit_apply hT hA hB x (by have := dysonStepSize_pos n; linarith [hs.2])]
      rw [timePerturbation_mul_semigroup hT hA hB (dysonStepSize_pos n) (sub_nonneg.mpr hs.2.le)]
    simp_rw [← hJn]
    haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
      ⟨by simp [Measure.restrict_apply_univ]⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => G k t * max N 0)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      (integrable_const _) ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
      exact ((hlocal n k).1.mono fun s hs => hs.1).clm_apply
        (hgc.comp (by fun_prop) fun s hs => by
          have := dysonStepSize_pos n
          exact mem_Ici.mpr (by linarith [hs.2]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsG : G k s ≤ G k t := by
        unfold G
        gcongr
        exact hs.2.le
      have harg : dysonStepSize n + (t - s) ∈ Icc (0 : ℝ) (t+1) :=
        ⟨by have := dysonStepSize_pos n; linarith [hs.2],
          by linarith [dysonStepSize_le n, hs.1]⟩
      exact ((F n k s).le_opNorm _).trans (mul_le_mul
        ((hbound n k s hs.1).trans hsG)
        ((hN ⟨_, harg, rfl⟩).trans (le_max_left N 0)) (norm_nonneg _) (hG₀ k t))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hgt : Tendsto (fun n => g (dysonStepSize n + (t-s))) atTop (𝓝 (g (t-s))) := by
        have hr := sub_pos.mpr hs.2
        exact ((hgc (t-s) hr.le).continuousAt (Ici_mem_nhds hr)).tendsto.comp
          (by simpa only [zero_add] using dysonStepSize_tendsto.add_const (t-s))
      exact tendsto_clm_apply_of_bound (hP s hs.1 _) hgt
        (Eventually.of_forall fun n => hbound n k s hs.1)
  have hlim : ∀ k : ℕ, ∃ P : ℝ → Y →L[ℂ] Y, ∀ t > 0,
      ‖P t‖ ≤ G k t ∧ ∀ x, Tendsto (fun n => F n k t x) atTop (𝓝 (P t x)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨T, fun t ht => ⟨hbound 0 0 t ht, fun x => tendsto_const_nhds⟩⟩
    | succ k ih =>
      obtain ⟨P, hP⟩ := ih
      have hE (t : ℝ) (ht : 0 < t) : ∃ V : Y →L[ℂ] Y,
          ‖V‖ ≤ G (k+1) t ∧ ∀ x, Tendsto (fun n => F n (k+1) t x) atTop (𝓝 (V x)) :=
        exists_strongLimit_of_dense (semigroup_domain_dense hT hA) (hG₀ _ _)
          (Eventually.of_forall fun n => hbound n (k+1) t ht)
          (fun x => ⟨_, hstep (fun s hs => (hP s hs).2) ht x⟩)
      exact ⟨fun t => if ht : 0 < t then (hE t ht).choose else 0, fun t ht => by
        simpa only [dif_pos ht] using (hE t ht).choose_spec⟩
  choose P hP using hlim
  let S (k : ℕ) (t : ℝ) : Y →L[ℂ] Y :=
    match k with
    | 0 => T t
    | j+1 => if 0 < t then P (j+1) t else 0
  have hS (k : ℕ) (t : ℝ) (ht : 0 < t) :
      ‖S k t‖ ≤ G k t ∧ ∀ x, Tendsto (fun n => F n k t x) atTop (𝓝 (S k t x)) := by
    cases k with
    | zero => exact ⟨hbound 0 0 t ht, fun _ => tendsto_const_nhds⟩
    | succ k => simpa only [S, if_pos ht] using hP (k+1) t ht
  refine ⟨S, fun _ => rfl, fun _ => by simp [S], fun k t ht => (hS k t ht).1, ?_, ?_⟩
  · intro k t ht x
    rcases ht.eq_or_lt with rfl | ht
    · cases k with
      | zero => exact tendsto_const_nhds
      | succ k =>
        change Tendsto (fun n => F n (k+1) 0 x) atTop (𝓝 (S (k+1) 0 x))
        simpa only [S, lt_irrefl, if_false, hzero, ContinuousLinearMap.zero_apply] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Y)) atTop (𝓝 0))
    · exact (hS k t ht).2 x
  · intro k t ht x
    exact tendsto_nhds_unique ((hS (k+1) t ht).2 x)
      (hstep (fun s hs => (hS k s hs).2) ht x)

private noncomputable def inversePhase (w t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * w * t : ℝ) : ℂ))

private theorem norm_inversePhase (w t : ℝ) : ‖inversePhase w t‖ = 1 := by
  rw [inversePhase, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem inversePhase_diff (w s t : ℝ) :
    ‖inversePhase w s - inversePhase w t‖ ≤
      Real.sqrt (4 * Real.pi) * Real.sqrt |w| * Real.sqrt |s-t| := by
  have h₁ : ‖inversePhase w s - inversePhase w t‖ ≤ 2 := by
    simpa only [norm_inversePhase, one_add_one_eq_two] using
      norm_sub_le (inversePhase w s) (inversePhase w t)
  have he : inversePhase w s - inversePhase w t =
      inversePhase w t * (Complex.exp (Complex.I * ((2 * Real.pi * w * (s-t) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, inversePhase, inversePhase, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h₂ : ‖inversePhase w s - inversePhase w t‖ ≤ 2 * Real.pi * |w| * |s - t| := by
    rw [he, norm_mul, norm_inversePhase, one_mul]
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num),
      abs_of_pos Real.pi_pos] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * w * (s - t)))
  have hh := mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hh]

private theorem vertical_sqrt_majorant {σ : ℝ} (hσ : 1 ≤ σ) (K w : ℝ) (hK : 0 ≤ K) :
    Real.sqrt |w| * (K / ‖verticalPoint σ w‖^2) ≤
      K * (1 + ‖w‖^2) ^ (-3 / 4 : ℝ) := by
  have hs : 1 + ‖w‖^2 ≤ ‖verticalPoint σ w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [verticalPoint, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, sub_zero, Real.norm_eq_abs]
    have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hw := mul_le_mul_of_nonneg_right hp (sq_nonneg w)
    have hpw : w * w ≤ (2 * Real.pi * w) * (2 * Real.pi * w) := by
      calc
        _ ≤ 2 * Real.pi * (w * w) := by simpa only [pow_two, one_mul] using hw
        _ ≤ (2 * Real.pi) * (2 * Real.pi * (w * w)) :=
          le_mul_of_one_le_left (mul_nonneg (by positivity) (mul_self_nonneg w)) hp
        _ = _ := by ring
    rw [sq_abs]
    nlinarith only [hpw, hσ, sq_nonneg (σ - 1)]
  have hpow : (1 + ‖w‖^2) ^ (1/4 : ℝ) ≥ Real.sqrt |w| := by
    rw [Real.sqrt_eq_rpow]
    calc
      |w| ^ (1/2 : ℝ) = (w^2) ^ (1/4 : ℝ) := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg w)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (by rw [Real.norm_eq_abs, sq_abs]; linarith) (by norm_num)
  have hbase : 0 < 1 + ‖w‖ ^ 2 := by positivity
  calc
    _ = K * (Real.sqrt |w| / ‖verticalPoint σ w‖^2) := by ring
    _ ≤ K * ((1 + ‖w‖^2) ^ (1/4 : ℝ) / (1 + ‖w‖^2)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) hpow hbase hs) hK
    _ = _ := by rw [← Real.rpow_sub_one hbase.ne']; norm_num

private theorem laplace_inversion_holder {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {f : ℝ → Y} (hf : ContinuousOn f (Ioi 0))
    {σ : ℝ} (hσ : 1 ≤ σ) {K : ℝ} (hK : 0 ≤ K)
    (hi : IntegrableOn (fun t => laplaceWeight (σ : ℂ) t • f t) (Ioi 0))
    (hb : ∀ w : ℝ, ‖laplaceTransform f (verticalPoint σ w)‖ ≤ K / ‖verticalPoint σ w‖^2)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖laplaceWeight (σ : ℂ) s • f s - laplaceWeight (σ : ℂ) t • f t‖ ≤
      (Real.sqrt (4 * Real.pi) * K * ∫ w : ℝ, (1 + ‖w‖^2) ^ (-3/4 : ℝ)) *
        Real.sqrt |s - t| := by
  let g := indicator (Ioi (0 : ℝ)) (fun t => laplaceWeight (σ : ℂ) t • f t)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have hgc (r : ℝ) (hr : 0 < r) : ContinuousAt g r := by
    have hcont : ContinuousAt (fun r => laplaceWeight (σ : ℂ) r • f r) r :=
      (laplaceWeight_continuous (σ : ℂ)).continuousAt.smul
        ((hf r hr).continuousAt (Ioi_mem_nhds hr))
    apply hcont.congr
    filter_upwards [Ioi_mem_nhds hr] with v hv
    exact (indicator_of_mem hv (fun r : ℝ => laplaceWeight (σ : ℂ) r • f r)).symm
  have hcf : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hnorm (w : ℝ) : ‖𝓕 g w‖ ≤ K / ‖verticalPoint σ w‖^2 :=
    (fourier_eq_laplace f σ w).symm ▸ hb w
  have hI := (vertical_majorant (zero_lt_one.trans_le hσ)).1.const_mul K
  have hgf : Integrable (𝓕 g) := hI.mono' hcf.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [← div_eq_mul_inv]; exact hnorm w)
  have hiF (r : ℝ) : Integrable (fun w => inversePhase w r • 𝓕 g w) := by
    refine hgf.mono ?_ (Eventually.of_forall fun w => ?_)
    · exact (show Continuous (fun w => inversePhase w r • 𝓕 g w) from
        (show Continuous (fun w => inversePhase w r) by unfold inversePhase; fun_prop).smul hcf).aestronglyMeasurable
    · rw [norm_smul, norm_inversePhase, one_mul]
  have hformula (r : ℝ) (hr : 0 < r) :
      laplaceWeight (σ : ℂ) r • f r = ∫ w, inversePhase w r • 𝓕 g w := by
    have he := hg.fourierInv_fourier_eq hgf (hgc r hr)
    change 𝓕⁻ (𝓕 g) r = g r at he
    rw [Real.fourierInv_eq'] at he
    rw [← indicator_of_mem (mem_Ioi.mpr hr) (fun r => laplaceWeight (σ : ℂ) r • f r)]
    change g r = _
    rw [← he]
    congr 1 with w
    simp only [inversePhase, Real.inner_apply, mul_comm Complex.I]
    congr 4
    ring
  rw [hformula s hs, hformula t ht, ← integral_sub (hiF s) (hiF t)]
  let C := Real.sqrt (4 * Real.pi) * Real.sqrt |s-t|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  let m (w : ℝ) : ℝ := (1 + ‖w‖^2) ^ (-3/4 : ℝ)
  have hm : Integrable m := by
    have h : (Module.finrank ℝ ℝ : ℝ) < (3/2 : ℝ) := by simp; norm_num
    simpa only [m, show -(3/2 : ℝ)/2 = -3/4 by norm_num] using
      (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)
  calc
    _ ≤ ∫ w, (C * K) * m w := by
      apply norm_integral_le_of_norm_le (hm.const_mul _)
      filter_upwards with w
      rw [← sub_smul, norm_smul]
      calc
        _ ≤ (Real.sqrt (4 * Real.pi) * Real.sqrt |w| * Real.sqrt |s-t|) *
            (K / ‖verticalPoint σ w‖^2) :=
          mul_le_mul (inversePhase_diff w s t) (hnorm w) (norm_nonneg _) (by positivity)
        _ = C * (Real.sqrt |w| * (K / ‖verticalPoint σ w‖^2)) := by dsimp [C]; ring
        _ ≤ C * (K * m w) :=
          mul_le_mul_of_nonneg_left (vertical_sqrt_majorant hσ K w hK) hC
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; simp only [C, m]; ring

private theorem approximatingDyson_holder {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) (k : ℕ) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    ∃ L ≥ 0, ∀ n : ℕ, ∀ s ∈ Icc b a, ∀ t ∈ Icc b a,
      ‖approximatingDyson hT hA hB n k s - approximatingDyson hT hA hB n k t‖ ≤
        L * Real.sqrt |s-t| := by
  obtain ⟨M, ω, _, _, hTn⟩ := semigroup_exp_bound hT
  obtain ⟨σ₀, hσ₀, K, hK, hD⟩ := regularizedDyson_moment_decay hT hA hB hTn
  obtain ⟨ν, hν, N, hN, hG⟩ := regularizedDyson_geometric hT hA hB
  let σ := max σ₀ 1
  have hσ : 1 ≤ σ := le_max_right ..
  let q := (3 / 4 : ℝ)^k
  let H := Real.sqrt (4 * Real.pi) * (K*q) *
    ∫ w : ℝ, (1 + ‖w‖^2) ^ (-3/4 : ℝ)
  have hH : 0 ≤ H := by
    dsimp [H, q]
    exact mul_nonneg (by positivity) (integral_nonneg (by intro w; positivity))
  let P := N * Real.exp (ν * a) * q
  have hP : 0 ≤ P := by dsimp [P, q]; positivity
  let c (r : ℝ) := r * Real.exp (-σ * r)
  have hc : ContDiffOn ℝ 1 c (Icc b a) := by unfold c; fun_prop
  obtain ⟨J, hJ⟩ := hc.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  let d := b * Real.exp (-σ*a)
  have hd : 0 < d := by dsimp [d]; positivity
  have hTb : PosLocBounded T := by
    intro u _
    obtain ⟨L, hL, hLt⟩ := semigroup_locally_bounded hT u
    exact ⟨L, by positivity, fun s hs => hLt s ⟨hs.1.le, hs.2⟩⟩
  refine ⟨(H + (J : ℝ) * Real.sqrt (a-b) * P)/d, by positivity, ?_⟩
  intro n s hs t ht
  let F := approximatingDyson hT hA hB n k
  let e := dysonStepSize n
  have he : e ∈ Ioc 0 1 := ⟨dysonStepSize_pos n, dysonStepSize_le n⟩
  have hFc : ContinuousOn F (Ioi 0) :=
    (boundedDyson_local hT.2.2.2.1.continuousOn hTb k).1
  have hhi : IntegrableOn (fun r => laplaceWeight (σ : ℂ) r • timeMoment F r) (Ioi 0) :=
    (hD (σ : ℂ) (show σ₀ ≤ σ from le_max_left σ₀ 1) e he he.1 k).1
  have hh := laplace_inversion_holder (f := timeMoment F) (continuous_id.continuousOn.smul hFc)
    hσ (K := K*q) (by dsimp [q]; positivity) hhi
    (fun w => (hD (verticalPoint σ w) (by rw [verticalPoint_re]; exact le_max_left ..) e he he.1 k).2)
    (hb.trans_le hs.1) (hb.trans_le ht.1)
  have heq (r : ℝ) : laplaceWeight (σ : ℂ) r • timeMoment F r = c r • F r := by
    rw [laplaceWeight, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    change (Real.exp (-σ*r) : ℂ) • (r • F r) = _
    rw [show (Real.exp (-σ*r) : ℂ) • (r • F r) = Real.exp (-σ*r) • (r • F r) from
      IsScalarTower.algebraMap_smul ℂ (Real.exp (-σ*r)) (r • F r), smul_smul]
    exact congrArg (fun x : ℝ => x • F r) (mul_comm _ _)
  have hHp : ‖c s • F s - c t • F t‖ ≤ H * Real.sqrt |s-t| := by
    rw [← heq, ← heq]
    exact hh
  have hPs : ‖F s‖ ≤ P := by
    refine (hG e he he.1 k s (hb.trans_le hs.1)).trans ?_
    dsimp [P, q]
    gcongr
    exact hs.2
  have hcd : d ≤ c t := by
    have hσ' : 0 ≤ σ := (by norm_num : (0 : ℝ) ≤ 1).trans hσ
    exact mul_le_mul ht.1 (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hσ')))
      (Real.exp_pos _).le (hb.le.trans ht.1)
  have hcs : |c t - c s| ≤ (J : ℝ) * |s-t| := by
    simpa only [Real.dist_eq, abs_sub_comm] using hJ.dist_le_mul t ht s hs
  have hst : |s-t| ≤ a-b := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hst' : |s-t| ≤ Real.sqrt (a-b) * Real.sqrt |s-t| := by
    calc
      _ = Real.sqrt |s-t| * Real.sqrt |s-t| := (Real.mul_self_sqrt (abs_nonneg _)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hst) (by positivity)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀' hd).mpr
  calc
    d * ‖F s - F t‖ ≤ c t * ‖F s - F t‖ := mul_le_mul_of_nonneg_right hcd (norm_nonneg _)
    _ = ‖c t • (F s - F t)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hd.trans_le hcd)]
    _ = ‖(c s • F s - c t • F t) + (c t - c s) • F s‖ := by
      congr 1
      module
    _ ≤ H * Real.sqrt |s-t| + ((J : ℝ) * |s-t|) * P := by
      refine (norm_add_le _ _).trans (add_le_add hHp ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hcs hPs (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      calc
        _ ≤ H * Real.sqrt |s-t| + ((J : ℝ) * (Real.sqrt (a-b) * Real.sqrt |s-t|)) * P := by
          gcongr
        _ = _ := by ring

private theorem strongLimit_holder {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) (S : ℕ → ℝ → Y →L[ℂ] Y)
    (hS : ∀ k t, 0 ≤ t → ∀ x, Tendsto (fun n => approximatingDyson hT hA hB n k t x)
      atTop (𝓝 (S k t x))) (k : ℕ) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    ∃ L ≥ 0, ∀ s ∈ Icc b a, ∀ t ∈ Icc b a,
      ‖S k s - S k t‖ ≤ L * Real.sqrt |s-t| := by
  obtain ⟨L, hL, h⟩ := approximatingDyson_holder hT hA hB k hb hab
  refine ⟨L, hL, fun s hs t ht => ContinuousLinearMap.opNorm_le_bound _
    (by positivity) (fun x => ?_)⟩
  apply le_of_tendsto ((hS k s (hb.le.trans hs.1) x).sub (hS k t (hb.le.trans ht.1) x)).norm
  filter_upwards with n
  exact ((approximatingDyson hT hA hB n k s - approximatingDyson hT hA hB n k t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (h n s hs t ht) (norm_nonneg _))

private theorem strongLimit_continuousOn_pos {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) (S : ℕ → ℝ → Y →L[ℂ] Y)
    (hS : ∀ k t, 0 ≤ t → ∀ x, Tendsto (fun n => approximatingDyson hT hA hB n k t x)
      atTop (𝓝 (S k t x))) (k : ℕ) : ContinuousOn (S k) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  obtain ⟨L, hL, h⟩ := strongLimit_holder hT hA hB S hS k (half_pos ht)
    (show t/2 ≤ t+1 by linarith)
  apply ContinuousAt.continuousWithinAt
  change Tendsto (S k) (𝓝 t) (𝓝 (S k t))
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' (a := fun s => L * Real.sqrt |s-t|)
  · filter_upwards [Icc_mem_nhds (show t/2 < t by linarith) (show t < t+1 by linarith)] with s hs
    exact h s hs t ⟨by linarith, by linarith⟩
  · have h0 : Tendsto (fun s : ℝ => L * Real.sqrt |s-t|) (𝓝 t)
        (𝓝 (L * Real.sqrt |t-t|)) := (show Continuous (fun s : ℝ => L * Real.sqrt |s-t|) by
          fun_prop).continuousAt
    simpa using h0

private theorem strongLimit_endpoint_holder {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) (S : ℕ → ℝ → Y →L[ℂ] Y)
    (hS : ∀ k t, 0 ≤ t → ∀ x, Tendsto (fun n => approximatingDyson hT hA hB n k t x)
      atTop (𝓝 (S k t x))) (k : ℕ)
    (hSb : ∀ a > 0, ∃ M ≥ 0, ∀ s ∈ Ioc 0 a, ‖S k s‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ∃ K ≥ 0, ∀ s ∈ Ioo 0 t, ‖S k s - S k t‖ ≤ K * Real.sqrt (t-s) := by
  obtain ⟨L, hL, h⟩ := strongLimit_holder hT hA hB S hS k (a := t) (half_pos ht) (by linarith)
  obtain ⟨M, hM, hb⟩ := hSb t ht
  let K := L + 2 * M / Real.sqrt (t/2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun s hs => ?_⟩
  by_cases hst : t/2 ≤ s
  · calc
      _ ≤ L * Real.sqrt |s-t| := h s ⟨hst, hs.2.le⟩ t ⟨by linarith, le_rfl⟩
      _ ≤ _ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2.le), neg_sub]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have ht' := Real.sqrt_pos.2 (half_pos ht)
    have hs' : Real.sqrt (t/2) ≤ Real.sqrt (t-s) := Real.sqrt_le_sqrt (by linarith)
    calc
      _ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hb s ⟨hs.1, hs.2.le⟩, hb t ⟨ht, le_rfl⟩])
      _ = (2 * M / Real.sqrt (t/2)) * Real.sqrt (t/2) := by field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hL) hs' (by positivity) hK

private theorem strongLimit_continuousOn {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) (S : ℕ → ℝ → Y →L[ℂ] Y)
    (hS₀ : ∀ t, S 0 t = T t) (hSzero : ∀ k, S (k+1) 0 = 0)
    (hSc : ∀ k, ContinuousOn (S k) (Ioi 0))
    (hSb : ∀ k a, ∃ M ≥ 0, ∀ s ∈ Icc 0 a, ‖S k s‖ ≤ M)
    (hSI : ∀ k t, 0 < t → ∀ x : D, S (k+1) t x =
        ∫ s in Ioo 0 t, S k s (domainPerturbationOrbit hT hA hB x (t - s)))
    (k : ℕ) (x : Y) : ContinuousOn (fun t => S k t x) (Ici 0) := by
  cases k with
  | zero => simpa only [hS₀] using hT.2.2.1 x
  | succ k =>
    have hpos x : ContinuousOn (fun t => S (k+1) t x) (Ioi 0) :=
      (hSc (k+1)).clm_apply continuousOn_const
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht
    · change Tendsto (fun t => S (k+1) t x) (𝓝[≥] (0 : ℝ)) (𝓝 (S (k+1) 0 x))
      rw [hSzero, ContinuousLinearMap.zero_apply]
      obtain ⟨M, hM, hMb⟩ := hSb (k+1) 1
      obtain ⟨L, hL, hLb⟩ := hSb k 1
      have he : Icc (0 : ℝ) 1 ∈ 𝓝[≥] 0 :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))
      refine dense_tendsto_zero_of_bound (semigroup_domain_dense hT hA) hM
        (Filter.Eventually.mono he fun t ht => hMb t ht) (fun y hy => ?_) x
      let z : D := ⟨y, hy⟩
      let f := domainPerturbationOrbit hT hA hB z
      obtain ⟨N, hN⟩ := isCompact_Icc.bddAbove_image
        (((domainPerturbationOrbit_continuousOn hT hA hB z).mono
          (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)).norm)
      apply squeeze_zero_norm' (a := fun t => (L * max N 0) * t)
      · filter_upwards [he] with t ht
        rcases ht.1.eq_or_lt with rfl | ht'
        · simp [hSzero]
        rw [hSI k t ht' z]
        have hx := norm_setIntegral_le_of_norm_le_const (μ := volume)
          (s := Ioo 0 t) (C := L * max N 0) (by simp [Real.volume_Ioo])
          (f := fun s => S k s (f (t-s))) (by
            intro s hs
            exact ((S k s).le_opNorm _).trans (mul_le_mul
              (hLb s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
              ((hN ⟨t-s, ⟨sub_nonneg.mpr hs.2.le, (sub_le_self _ hs.1.le).trans ht.2⟩, rfl⟩).trans
                (le_max_left _ _)) (norm_nonneg _) hL))
        simpa [Real.volume_Ioo, ENNReal.toReal_ofReal, ht'.le] using hx
      · have hcont : Continuous (fun t : ℝ => (L * max N 0) * t) := by fun_prop
        simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact ((hpos x t ht).continuousAt (Ioi_mem_nhds ht)).continuousWithinAt

private theorem domain_kernel_integrable {T F : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B) {t : ℝ} (ht : 0 < t) (x : D)
    (hF : ∀ y, ContinuousOn (fun s => F s y) (Ici 0))
    (hFb : ∀ a, ∃ M : ℝ, ∀ s ∈ Icc 0 a, ‖F s‖ ≤ M) :
    HasStrongIntegral (dysonKernel T B F t x) t
      (∫ s in Ioo (0 : ℝ) t, F s (domainPerturbationOrbit hT hA hB x (t-s))) := by
  let g (s : ℝ) := F s (domainPerturbationOrbit hT hA hB x (t-s))
  have hgc : ContinuousOn g (Icc 0 t) := by
    intro s hs
    obtain ⟨M, hM⟩ := hFb t
    have hy : ContinuousOn (fun s => domainPerturbationOrbit hT hA hB x (t-s)) (Icc 0 t) :=
      (domainPerturbationOrbit_continuousOn hT hA hB x).comp
        (continuous_const.sub continuous_id).continuousOn
        (fun s hs => sub_nonneg.mpr hs.2)
    exact tendsto_clm_apply_of_bound
      (((hF _).mono Icc_subset_Ici_self s hs).tendsto) (hy s hs).tendsto
      (by filter_upwards [self_mem_nhdsWithin] with r hr using hM r hr)
  have hg : IntervalIntegrable g volume 0 t := hgc.intervalIntegrable_of_Icc ht.le
  have he (s : ℝ) (hs : s < t) : dysonKernel T B F t x s = g s := by
    change dysonKernel T B F t x s = F s (domainPerturbationOrbit hT hA hB x (t-s))
    rw [dysonKernel_eq_timePerturbation hT hA hB hs,
      ← domainPerturbationOrbit_apply hT hA hB x (sub_pos.mpr hs)]
  have hi (u : ℝ) (hu : u ∈ Ico 0 t) :
      (∫ s in 0..u, dysonKernel T B F t x s) = ∫ s in 0..u, g s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu.1] at hs
    exact he s (hs.2.trans_lt hu.2)
  refine ⟨fun contra => (ht.ne' contra).elim, fun _ => ⟨?_, ?_⟩⟩
  · intro u hu
    exact (dysonKernel_continuousOn hT hA hB hF hFb hu.1 hu.2 x).intervalIntegrable_of_Icc hu.1
  · have hlim := (intervalIntegral.continuousOn_primitive_interval' hg
        left_mem_uIcc t right_mem_uIcc).tendsto
    have hle : 𝓝[<] t ≤ 𝓝[uIcc 0 t] t :=
      nhdsWithin_le_of_mem (by rw [uIcc_of_le ht.le]; exact Icc_mem_nhdsLT ht)
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] at hlim
    apply (hlim.mono_left hle).congr'
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu using (hi u ⟨hu.1.le, hu.2⟩).symm

private theorem laplaceTransform_unique {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {f g : ℝ → Y}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) (σ : ℝ)
    (hfi : IntegrableOn (fun t => laplaceWeight (σ : ℂ) t • f t) (Ioi 0))
    (hgi : IntegrableOn (fun t => laplaceWeight (σ : ℂ) t • g t) (Ioi 0))
    (hi : ∀ w : ℝ,
      IntegrableOn (fun t => laplaceWeight (verticalPoint σ w) t • f t) (Ioi 0) ∧
      IntegrableOn (fun t => laplaceWeight (verticalPoint σ w) t • g t) (Ioi 0))
    (he : ∀ w, laplaceTransform f (verticalPoint σ w) =
      laplaceTransform g (verticalPoint σ w)) {t : ℝ} (ht : 0 < t) : f t = g t := by
  let d (r : ℝ) := f r - g r
  let p := (Ioi (0 : ℝ)).indicator (fun r => laplaceWeight (σ : ℂ) r • d r)
  have hp : Integrable p :=
    (integrable_indicator_iff measurableSet_Ioi).2 (by
      simp only [d, smul_sub]
      exact Integrable.sub hfi hgi)
  have hfp : 𝓕 p = 0 := by
    ext w
    change 𝓕 p w = 0
    change 𝓕 ((Ioi (0 : ℝ)).indicator (fun r => laplaceWeight (σ : ℂ) r • d r)) w = 0
    rw [fourier_eq_laplace d σ w, laplaceTransform]
    simp only [d, smul_sub]
    rw [integral_sub (hi w).1 (hi w).2]
    exact sub_eq_zero.mpr (he w)
  have hpc : ContinuousAt p t := by
    have h : ContinuousAt (fun r => laplaceWeight (σ : ℂ) r • d r) t :=
      (laplaceWeight_continuous (σ : ℂ)).continuousAt.smul
        (((hf.sub hg) t ht).continuousAt (Ioi_mem_nhds ht))
    apply h.congr
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (indicator_of_mem hs (fun r : ℝ => laplaceWeight (σ : ℂ) r • d r)).symm
  have hinv := hp.fourierInv_fourier_eq (show Integrable (𝓕 p) by rw [hfp]; exact integrable_zero ℝ Y volume) hpc
  change 𝓕⁻ (𝓕 p) t = p t at hinv
  rw [hfp, Real.fourierInv_eq] at hinv
  have hzero : laplaceWeight (σ : ℂ) t • d t = 0 := by
    simpa only [Pi.zero_apply, smul_zero, integral_zero, p, indicator_of_mem (mem_Ioi.mpr ht)] using hinv.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _))

private theorem dysonKernel_improper_operator [CompleteSpace X] {T F : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (hT : IsAnalyticC0 T)
    (hA : HasGenerator T D A) (hB : GraphCompact A B)
    (hF : ∀ y, ContinuousOn (fun s => F s y) (Ici 0))
    (hFb : ∀ a, ∃ M : ℝ, ∀ s ∈ Icc 0 a, ‖F s‖ ≤ M)
    {t : ℝ} (ht : 0 < t) {K : ℝ} (hK : 0 ≤ K)
    (hHolder : ∀ s ∈ Ioo 0 t, ‖F s - F t‖ ≤ K * Real.sqrt (t - s)) :
    ∃ Q : X →L[𝕜] X, ∀ x, HasStrongIntegral (dysonKernel T B F t x) t (Q x) := by
  obtain ⟨M, hM, hex⟩ := dysonKernel_improper_bounded hT hA hB hF hFb ht hK hHolder
  choose q hq using hex
  let J (x : X) (u : ℝ) := ∫ s in 0..u, dysonKernel T B F t x s
  have hlim (x : X) : Tendsto (J x) (𝓝[<] t) (𝓝 (q x)) := ((hq x).2.2 ht).2
  have hadd (x y : X) (u : ℝ) (hu : u ∈ Ico 0 t) : J (x+y) u = J x u + J y u := by
    unfold J
    rw [← intervalIntegral.integral_add (((hq x).2.2 ht).1 u hu) (((hq y).2.2 ht).1 u hu)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu.1] at hs
    simp only [dysonKernel_eq_timePerturbation hT hA hB (hs.2.trans_lt hu.2), map_add]
  have hsmul (c : 𝕜) (x : X) (u : ℝ) (hu : u ∈ Ico 0 t) : J (c • x) u = c • J x u := by
    unfold J
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu.1] at hs
    simp only [Pi.smul_apply, dysonKernel_eq_timePerturbation hT hA hB (hs.2.trans_lt hu.2), map_smul]
  let L : X →ₗ[𝕜] X :=
    { toFun := q
      map_add' := fun x y => tendsto_nhds_unique (hlim (x+y)) (((hlim x).add (hlim y)).congr' (by
        filter_upwards [Ioo_mem_nhdsLT ht] with u hu using (hadd x y u ⟨hu.1.le, hu.2⟩).symm))
      map_smul' := fun c x => tendsto_nhds_unique (hlim (c • x)) (((hlim x).const_smul c).congr' (by
        filter_upwards [Ioo_mem_nhdsLT ht] with u hu using (hsmul c x u ⟨hu.1.le, hu.2⟩).symm)) }
  exact ⟨L.mkContinuous M (fun x => (hq x).1), fun x => (hq x).2⟩

private theorem strongLimit_dysonKernel {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) (S : ℕ → ℝ → Y →L[ℂ] Y)
    (hS₀ : ∀ t, S 0 t = T t) (hSzero : ∀ k, S (k+1) 0 = 0)
    (hSb : ∀ k a, ∃ M ≥ 0, ∀ s ∈ Icc 0 a, ‖S k s‖ ≤ M)
    (hS : ∀ k t, 0 ≤ t → ∀ x, Tendsto (fun n => approximatingDyson hT hA hB n k t x)
      atTop (𝓝 (S k t x)))
    (hSI : ∀ k t, 0 < t → ∀ x : D, S (k+1) t x =
        ∫ s in Ioo 0 t, S k s (domainPerturbationOrbit hT hA hB x (t-s))) :
    ∀ k t, 0 ≤ t → ∀ x, HasStrongIntegral (dysonKernel T B (S k) t x) t (S (k+1) t x) := by
  intro k t ht x
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨fun _ => by simp [hSzero], fun h => (lt_irrefl _ h).elim⟩
  have hFc := strongLimit_continuousOn hT hA hB S hS₀ hSzero
    (strongLimit_continuousOn_pos hT hA hB S hS) hSb hSI k
  have hFb (a : ℝ) : ∃ M : ℝ, ∀ s ∈ Icc 0 a, ‖S k s‖ ≤ M := by
    obtain ⟨M, _, hM⟩ := hSb k a
    exact ⟨M, hM⟩
  obtain ⟨K, hK, hHolder⟩ := strongLimit_endpoint_holder hT hA hB S hS k
    (fun a _ => by
      obtain ⟨M, hM, hb⟩ := hSb k a
      exact ⟨M, hM, fun s hs => hb s ⟨hs.1.le, hs.2⟩⟩) ht
  obtain ⟨Q, hQ⟩ := dysonKernel_improper_operator hT hA hB hFc hFb ht hK hHolder
  have he : (D : Set Y) ⊆ {y | Q y = S (k+1) t y} := by
    intro y hy
    let z : D := ⟨y, hy⟩
    have hd := domain_kernel_integrable hT hA hB ht z hFc hFb
    rw [← hSI k t ht z] at hd
    exact tendsto_nhds_unique (((hQ y).2 ht).2) ((hd.2 ht).2)
  have hc := closure_minimal he (isClosed_eq Q.continuous (S (k+1) t).continuous)
  rw [(semigroup_domain_dense hT hA).closure_eq] at hc
  have hx : Q x = S (k+1) t x := hc (mem_univ x)
  exact hx ▸ hQ x

private theorem laplaceTransform_tendsto {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {f : ℕ → ℝ → Y} {g : ℝ → Y}
    (hf : ∀ n, ContinuousOn (f n) (Ioi 0)) {M ω : ℝ}
    (hb : ∀ n t, 0 < t → ‖f n t‖ ≤ M * Real.exp (ω * t))
    {z : ℂ} (hz : ω < z.re)
    (hl : ∀ t > 0, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => laplaceTransform (f n) z) atTop (𝓝 (laplaceTransform g z)) := by
  unfold laplaceTransform
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => M * Real.exp (-(z.re - ω) * t))
  · exact Eventually.of_forall fun n =>
      ((laplaceWeight_continuous z).continuousOn.smul (hf n)).aestronglyMeasurable measurableSet_Ioi
  · apply Eventually.of_forall
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    calc
      ‖laplaceWeight z t • f n t‖ ≤ Real.exp (-z.re * t) * (M * Real.exp (ω * t)) := by
        rw [norm_smul, laplaceWeight_norm]
        exact mul_le_mul_of_nonneg_left (hb n t ht) (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr hz)) 0).const_mul M
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hl t ht).const_smul _

private theorem square_contraction_powers {F : Type*} [NormedRing F]
    (L : F) (hL : ‖L ^ 2‖ ≤ (1/4 : ℝ)) : Tendsto (fun k : ℕ => L^k) atTop (𝓝 0) := by
  have h (k : ℕ) : ‖L^k‖ ≤ max ‖(1 : F)‖ (2 * ‖L‖) * (1/2 : ℝ)^k := by
    induction k using Nat.twoStepInduction with
    | zero => simpa using (le_max_left ‖(1 : F)‖ (2 * ‖L‖))
    | one =>
      rw [pow_one, pow_one]
      linarith [le_max_right ‖(1 : F)‖ (2 * ‖L‖)]
    | more n ih _ =>
      rw [pow_add L n 2, pow_add (1/2 : ℝ) n 2, ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (by norm_num; exact hL)
        (norm_nonneg _) (by positivity))
  apply squeeze_zero_norm' (Eventually.of_forall h)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)).const_mul (max ‖(1 : F)‖ (2 * ‖L‖))

private theorem strongLimit_transform {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) {M ω : ℝ} (hTn : ∀ t ≥ 0, ‖T t‖ ≤ M * Real.exp (ω*t))
    (S : ℕ → ℝ → Y →L[ℂ] Y) (hSc : ∀ k, ContinuousOn (S k) (Ioi 0))
    (hS : ∀ k t, 0 ≤ t → ∀ x, Tendsto (fun n => approximatingDyson hT hA hB n k t x)
      atTop (𝓝 (S k t x))) {σ K : ℝ}
    (hb : ∀ n k : ℕ, ∀ t > 0,
      ‖approximatingDyson hT hA hB n k t‖ ≤ K * Real.exp (σ*t) * (3/4 : ℝ)^k)
    (hSb : ∀ k : ℕ, ∀ t > 0, ‖S k t‖ ≤ K * Real.exp (σ*t) * (3/4 : ℝ)^k)
    {z : ℂ} (hz : ω < z.re) (hzσ : σ < z.re) {N : ℝ}
    (hreg : ∀ e ∈ Ioc (0 : ℝ) 1, ∀ he : 0 < e,
       ‖timePerturbation hT hA hB he * laplaceTransform T z‖ ≤ N ∧
       ‖(timePerturbation hT hA hB he * laplaceTransform T z) ^ 2‖ ≤ (1/4 : ℝ)) :
    let R := laplaceTransform T z
    let L := (graphPerturbation hB).comp (liftResolvent z R
      (complex_resolvent_graph hT hA hTn hz))
    ‖L^2‖ ≤ (1/4 : ℝ) ∧ ∀ k, laplaceTransform (S k) z = R * L^k := by
  let R := laplaceTransform T z
  let L := (graphPerturbation hB).comp (liftResolvent z R (complex_resolvent_graph hT hA hTn hz))
  let C (n : ℕ) := timePerturbation hT hA hB (dysonStepSize_pos n)
  let E (n : ℕ) := C n * R
  have hE (n : ℕ) : ‖E n‖ ≤ N ∧ ‖(E n)^2‖ ≤ (1/4 : ℝ) :=
    hreg _ ⟨dysonStepSize_pos n, dysonStepSize_le n⟩ (dysonStepSize_pos n)
  have hEl (x : Y) : Tendsto (fun n => E n x) atTop (𝓝 (L x)) := by
    have h := ((hT.2.2.1 x) 0 (mem_Ici.mpr le_rfl)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨dysonStepSize_tendsto,
        Eventually.of_forall fun n => (dysonStepSize_pos n).le⟩)
    rw [hT.1, ContinuousLinearMap.id_apply] at h
    have hl := (L.continuous.tendsto x).comp h
    convert hl using 1
    funext n
    exact DFunLike.congr_fun (regularized_resolvent_eq hT hA hB hTn hz (dysonStepSize_pos n)) x
  have hp (k : ℕ) (x : Y) : Tendsto (fun n => (E n ^ k) x) atTop (𝓝 ((L^k) x)) := by
    induction k with
    | zero => simpa using tendsto_const_nhds
    | succ k ih =>
      simp only [pow_succ', ContinuousLinearMap.mul_apply]
      exact tendsto_clm_apply_of_bound (hEl _) ih (Eventually.of_forall fun n => (hE n).1)
  change ‖L ^ 2‖ ≤ _ ∧ _
  refine ⟨(L^2).opNorm_le_bound (by norm_num) (fun x => ?_), fun k => ?_⟩
  · exact le_of_tendsto_of_tendsto' (hp 2 x).norm tendsto_const_nhds
      (fun n => (((E n)^2).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hE n).2 (norm_nonneg x)))
  · ext x
    have hTz := weightedTransform_integrable hT.2.2.2.1.continuousOn (fun t ht => hTn t ht.le) hz
    have hSz := weightedTransform_integrable (hSc k)
      (M := K * (3/4 : ℝ)^k) (fun t ht => by simpa only [mul_right_comm K] using hSb k t ht) hzσ
    rw [laplaceTransform_apply hSz]
    change laplaceTransform (fun t => S k t x) z = R ((L^k) x)
    have hTc := hT.2.2.2.1.continuousOn
    have hTb : PosLocBounded T := by
      intro a _
      obtain ⟨P, hPa, hP⟩ := semigroup_locally_bounded hT a
      exact ⟨P, by positivity, fun t ht => hP t ⟨ht.1.le, ht.2⟩⟩
    have hl := laplaceTransform_tendsto
      (fun n => ((boundedDyson_local (C := C n) hTc hTb k).1).clm_apply continuousOn_const)
      (M := K * (3/4 : ℝ)^k * ‖x‖)
      (fun n t ht => by
        change ‖approximatingDyson hT hA hB n k t x‖ ≤ _
        calc
          _ ≤ (K * Real.exp (σ*t) * (3/4 : ℝ)^k) * ‖x‖ :=
            ((approximatingDyson hT hA hB n k t).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hb n k t ht) (norm_nonneg x))
          _ = _ := by ring)
      hzσ (fun t ht => hS k t ht.le x)
    refine tendsto_nhds_unique hl (((R.continuous.tendsto ((L^k) x)).comp (hp k x)).congr' ?_)
    apply Eventually.of_forall
    intro n
    obtain ⟨hni, hne⟩ := boundedDyson_transform (C n) hTz k
    change (R * E n ^ k) x = laplaceTransform (fun t => boundedDyson T (C n) k t x) z
    rw [← hne, laplaceTransform_apply hni]
    rfl

private theorem strongLimit_sum {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T U : ℝ → Y →L[ℂ] Y} {D : Submodule ℂ Y}
    {A B : D →ₗ[ℂ] Y} (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (hB : GraphCompact A B) (hU : IsAnalyticC0 U) (hAU : HasGenerator U D (A + B))
    (S : ℕ → ℝ → Y →L[ℂ] Y) (hS₀ : ∀ t, S 0 t = T t) (hSzero : ∀ k, S (k+1) 0 = 0)
    (hSc : ∀ k, ContinuousOn (S k) (Ioi 0))
    (hS : ∀ k t, 0 ≤ t → ∀ x, Tendsto (fun n => approximatingDyson hT hA hB n k t x)
      atTop (𝓝 (S k t x))) {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (hb : ∀ n k : ℕ, ∀ t > 0,
      ‖approximatingDyson hT hA hB n k t‖ ≤ K * Real.exp (σ*t) * (3/4 : ℝ)^k)
    (hSb : ∀ k : ℕ, ∀ t > 0, ‖S k t‖ ≤ K * Real.exp (σ*t) * (3/4 : ℝ)^k) :
    ∀ t ≥ 0, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, S k t) atTop (𝓝 (U t)) := by
  let q : ℝ := 3/4
  have hq : Summable (fun k : ℕ => q^k) := summable_geometric_of_lt_one (by norm_num [q]) (by norm_num [q])
  let J := ∑' k : ℕ, q^k
  have hJ : ∀ n : ℕ, ∑ k ∈ Finset.range n, q^k ≤ J :=
    fun n => hq.sum_le_tsum _ (fun k _ => by positivity)
  let P (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range n, S k t
  let F (t : ℝ) := ∑' k, S k t
  have hsum (t : ℝ) (ht : 0 < t) : Tendsto (fun n => P n t) atTop (𝓝 (F t)) :=
    ((hq.mul_left (K * Real.exp (σ*t))).of_norm_bounded (fun k => hSb k t ht)).hasSum.tendsto_sum_nat
  have hPb (n : ℕ) (t : ℝ) (ht : 0 < t) : ‖P n t‖ ≤ (K * J) * Real.exp (σ*t) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, (K * Real.exp (σ*t)) * q^k := norm_sum_le_of_le _ (fun k _ => hSb k t ht)
      _ ≤ _ := by rw [← Finset.mul_sum, mul_right_comm K]; gcongr; exact hJ n
  have hFb (t : ℝ) (ht : 0 < t) : ‖F t‖ ≤ (K * J) * Real.exp (σ*t) :=
    le_of_tendsto_of_tendsto' (hsum t ht).norm tendsto_const_nhds (fun n => hPb n t ht)
  have hFc : ContinuousOn F (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hlocal : ContinuousOn F (Ioo (0 : ℝ) (t+1)) := by
      apply continuousOn_tsum (fun n => (hSc n).mono fun _ hs => hs.1)
        (hq.mul_left (K * Real.exp (σ*(t+1))))
      intro n s hs
      exact (hSb n s hs.1).trans (by dsimp [q]; gcongr; exact hs.2.le)
    exact ((hlocal t ⟨ht', by linarith⟩).continuousAt (Ioo_mem_nhds ht' (by linarith))).continuousWithinAt
  obtain ⟨M, ω, _, _, hTn⟩ := semigroup_exp_bound hT
  obtain ⟨MU, ωU, _, _, hUn⟩ := semigroup_exp_bound hU
  obtain ⟨ρ, hρ, C, hC, N, hN, hreg⟩ := regularized_resolvent_bounds hT hA hB hTn
  let τ := max ρ (max σ ωU) + 1
  have hτσ : σ < τ := by dsimp [τ]; linarith [le_max_left σ ωU, le_max_right ρ (max σ ωU)]
  have hτU : ωU < τ := by dsimp [τ]; linarith [le_max_right σ ωU, le_max_right ρ (max σ ωU)]
  have hτρ : ρ ≤ τ := by dsimp [τ]; linarith [le_max_left ρ (max σ ωU)]
  have hτT : ω < τ := ((le_max_left ω 0).trans_lt hρ).trans_le hτρ
  have hI (z : ℂ) (hz : z.re = τ) :
      IntegrableOn (fun t => laplaceWeight z t • F t) (Ioi 0) ∧
      IntegrableOn (fun t => laplaceWeight z t • U t) (Ioi 0) :=
    ⟨weightedTransform_integrable hFc hFb (hz ▸ hτσ),
      weightedTransform_integrable hU.2.2.2.1.continuousOn (fun t ht => hUn t ht.le) (hz ▸ hτU)⟩
  have he (z : ℂ) (hz : z.re = τ) : laplaceTransform F z = laplaceTransform U z := by
    have hzT : ω < z.re := by rwa [hz]
    let R := laplaceTransform T z
    let RU := laplaceTransform U z
    let G := liftResolvent z R (complex_resolvent_graph hT hA hTn hzT)
    let L := (graphPerturbation hB).comp G
    obtain ⟨hL, hSL⟩ := strongLimit_transform hT hA hB hTn S hSc hS hb hSb hzT
      (by rwa [hz]) (hreg z (by rwa [hz])).2
    change ‖L^2‖ ≤ _ at hL
    change ∀ k, laplaceTransform (S k) z = R * L^k at hSL
    have hR : RU * (1 - L) = R := by
      ext x
      let y : D := graphDomainMap A (G x)
      have hAy : A y = z • R x - x := graphDomainMap_apply_snd A (G x)
      have hBy : B y = L x := rfl
      have hy : (y : Y) = R x := rfl
      have hi := complex_resolvent_left hU hAU hUn (z := z) (by rwa [hz]) y
      rw [LinearMap.add_apply, hAy, hBy, hy] at hi
      change RU (z • R x - (z • R x - x + L x)) = R x at hi
      rw [show z • R x - (z • R x - x + L x) = x - L x by abel] at hi
      simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply] using hi
    have hPt (n : ℕ) : laplaceTransform (P n) z = RU * (1 - L^n) := by
      have hInt (k : ℕ) := weightedTransform_integrable (hSc k)
        (M := K * q^k) (fun t ht => by simpa only [mul_right_comm K] using hSb k t ht)
        (z := z) (by rwa [hz])
      change (∫ t in Ioi (0 : ℝ), laplaceWeight z t • ∑ k ∈ Finset.range n, S k t) = _
      simp_rw [Finset.smul_sum]
      rw [integral_finset_sum _ (fun k _ => hInt k)]
      change ∑ k ∈ Finset.range n, laplaceTransform (S k) z = _
      simp_rw [hSL, ← hR, mul_assoc, ← Finset.mul_sum, mul_neg_geom_sum]
    have hl := laplaceTransform_tendsto
      (fun n => continuousOn_finsetSum _ fun k _ => hSc k)
      hPb (z := z) (by rwa [hz]) hsum
    have hlim := tendsto_const_nhds (x := RU) |>.mul
      ((tendsto_const_nhds (x := (1 : Y →L[ℂ] Y))).sub (square_contraction_powers L hL))
    change Tendsto (fun n => laplaceTransform (P n) z) atTop (𝓝 (laplaceTransform F z)) at hl
    simp_rw [hPt] at hl
    exact tendsto_nhds_unique hl (by simpa using hlim)
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · have he0 : ∀ n : ℕ, P (n+1) 0 = T 0 := by
      intro n
      induction n with
      | zero => simp [P, hS₀]
      | succ n ih =>
        change P (n+1+1) 0 = T 0
        rw [show P (n+1+1) 0 = P (n+1) 0 + S (n+1) 0 from Finset.sum_range_succ _ _,
          ih, hSzero, add_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change U 0 = P (m+1) 0
    rw [he0, hT.1, hU.1]
  · have heq : F t = U t :=
      laplaceTransform_unique hFc hU.2.2.2.1.continuousOn τ (hI _ (by simp)).1 (hI _ (by simp)).2
        (fun w => hI _ (verticalPoint_re _ _)) (fun w => he _ (verticalPoint_re _ _)) ht
    rw [← heq]
    exact hsum t ht

private theorem complex_dyson_series {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y]
    (T U : ℝ → Y →L[ℂ] Y) (D : Submodule ℂ Y) (A B : D →ₗ[ℂ] Y)
    (hT : IsAnalyticC0 T) (hA : HasGenerator T D A) (hB : GraphCompact A B)
    (hU : IsAnalyticC0 U) (hAU : HasGenerator U D (A + B)) :
    ∃ S : ℕ → ℝ → Y →L[ℂ] Y,
      (∀ t ≥ 0, S 0 t = T t) ∧
      (∀ k t, 0 ≤ t → ∀ x,
        HasStrongIntegral (dysonKernel T B (S k) t x) t (S (k + 1) t x)) ∧
      (∀ t ≥ 0, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, S k t) atTop (𝓝 (U t))) := by
  obtain ⟨σ, hσ, K, hK, h⟩ := regularizedDyson_geometric hT hA hB
  have hb (n k : ℕ) (t : ℝ) (ht : 0 < t) :
      ‖approximatingDyson hT hA hB n k t‖ ≤ K * Real.exp (σ*t) * (3/4 : ℝ)^k :=
    h _ ⟨dysonStepSize_pos n, dysonStepSize_le n⟩ (dysonStepSize_pos n) k t ht
  obtain ⟨S, hS₀, hSzero, hSpos, hS, hSI⟩ := approximatingDyson_exists_limit hT hA hB hσ hK hb
  have hSb (k : ℕ) (a : ℝ) : ∃ M ≥ 0, ∀ s ∈ Icc 0 a, ‖S k s‖ ≤ M := by
    let M := K * Real.exp (σ*a) * (3/4 : ℝ)^k
    refine ⟨max M ‖T 0‖, (norm_nonneg _).trans (le_max_right _ _), fun s hs => ?_⟩
    rcases hs.1.eq_or_lt with rfl | hs'
    · cases k with
      | zero => rw [hS₀]; exact le_max_right _ _
      | succ k => rw [hSzero, norm_zero]; positivity
    · apply (hSpos k s hs').trans
      apply le_trans _ (le_max_left M _)
      dsimp [M]
      gcongr
      exact hs.2
  exact ⟨S, fun t _ => hS₀ t, strongLimit_dysonKernel hT hA hB S hS₀ hSzero hSb hS hSI,
    strongLimit_sum hT hA hB hU hAU S hS₀ hSzero (strongLimit_continuousOn_pos hT hA hB S hS)
      hS hσ hK hb hSpos⟩


section Complexification

noncomputable section

-- Complex scalars act by precomposition with multiplication on ℂ.
private abbrev Complexified (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℂ →L[ℝ] X

private noncomputable def complexArg (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ z

private theorem complexArg_apply (z w : ℂ) : complexArg z w = z*w := rfl

local instance complexifiedModule : Module ℂ (Complexified X) where
  smul z f := f.comp (complexArg z)
  one_smul f := by ext w; change f (1*w) = f w; rw [one_mul]
  mul_smul z w f := by ext v; change f ((z*w)*v) = f (w*(z*v)); congr 1; ring
  smul_zero z := by ext w; rfl
  smul_add z f g := by ext w; rfl
  zero_smul f := by ext w; change f (0*w) = 0; rw [zero_mul, map_zero]
  add_smul z w f := by ext v; change f ((z+w)*v) = f (z*v) + f (w*v); rw [add_mul, map_add]

local instance complexifiedNormedSpace : NormedSpace ℂ (Complexified X) where
  norm_smul_le z f := by
    change ‖f.comp (complexArg z)‖ ≤ ‖z‖ * ‖f‖
    refine (f.opNorm_comp_le _).trans ?_
    rw [mul_comm ‖z‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (complexArg z).opNorm_le_bound (norm_nonneg _) (fun w => by rw [complexArg_apply, norm_mul])

local instance complexifiedScalarTower : IsScalarTower ℝ ℂ (Complexified X) :=
  ⟨fun r z f => by
    ext w
    change f ((r • z)*w) = r • f (z*w)
    rw [smul_mul_assoc, map_smul]⟩

local instance complexifiedScalarComm : SMulCommClass ℂ ℝ (Complexified X) :=
  ⟨fun z r f => by ext w; rfl⟩

local instance complexifiedScalarComm' : SMulCommClass ℝ ℂ (Complexified X) :=
  ⟨fun r z f => by ext w; rfl⟩

local instance complexifiedEndRealSpace : NormedSpace ℝ (Complexified X →L[ℂ] Complexified X) :=
  ContinuousLinearMap.toNormedSpace

local instance complexifiedEndRealModule : Module ℝ (Complexified X →L[ℂ] Complexified X) :=
  (complexifiedEndRealSpace (X := X)).toModule

local instance complexifiedEndRealContinuousSMul :
    ContinuousSMul ℝ (Complexified X →L[ℂ] Complexified X) :=
  @IsBoundedSMul.continuousSMul ℝ _ _ _ _ _ _
    (@NormedSpace.toIsBoundedSMul ℝ _ _ _ (complexifiedEndRealSpace (X := X)))

private theorem complexified_real_eq :
    ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (E := ℂ) (F := X) =
      (NormedSpace.complexToReal : NormedSpace ℝ (Complexified X)) := by
  apply NormedSpace.ext
  funext r f
  ext z
  change r • f z = f ((r : ℂ) * z)
  rw [← Complex.real_smul, map_smul]

private noncomputable def complexifiedRe : X →L[ℝ] Complexified X :=
  ContinuousLinearMap.smulRightL ℝ ℂ X Complex.reCLM

private noncomputable def complexifiedIm : X →L[ℝ] Complexified X :=
  ContinuousLinearMap.smulRightL ℝ ℂ X Complex.imCLM

private theorem complexifiedRe_apply (x : X) (z : ℂ) :
    complexifiedRe x z = z.re • x := rfl

private theorem complexifiedIm_apply (x : X) (z : ℂ) :
    complexifiedIm x z = z.im • x := rfl

private theorem complexified_reconstruct (f : Complexified X) :
    complexifiedRe (f 1) + complexifiedIm (f Complex.I) = f := by
  ext z
  simp only [add_apply, complexifiedRe_apply, complexifiedIm_apply]
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

private noncomputable def complexifiedLift (F : X →L[𝕜] X) :
    Complexified X →L[ℂ] Complexified X :=
  LinearMap.mkContinuous
    { toFun := fun f => (F.restrictScalars ℝ).comp f
      map_add' := fun f g => by ext z; change F (f z + g z) = F (f z) + F (g z); rw [map_add]
      map_smul' := fun z f => by ext w; rfl }
    ‖F‖ (fun f => by
      change ‖(F.restrictScalars ℝ).comp f‖ ≤ _
      simpa using (F.restrictScalars ℝ).opNorm_comp_le f)

private theorem complexifiedLift_apply (F : X →L[𝕜] X) (f : Complexified X) (z : ℂ) :
    complexifiedLift F f z = F (f z) := rfl

private theorem norm_complexifiedLift_le (F : X →L[𝕜] X) : ‖complexifiedLift F‖ ≤ ‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖(F.restrictScalars ℝ).comp f‖ ≤ _
  simpa using (F.restrictScalars ℝ).opNorm_comp_le f

private noncomputable def complexifiedLiftL : (X →L[𝕜] X) →L[ℝ] (Complexified X →L[ℂ] Complexified X) :=
  LinearMap.mkContinuous
    { toFun := complexifiedLift
      map_add' := fun F G => by ext f z; rfl
      map_smul' := fun r F => by ext f z; rfl }
    1 (fun F => by change ‖complexifiedLift F‖ ≤ 1 * ‖F‖; simpa only [one_mul] using norm_complexifiedLift_le F)

private def complexifiedDomain (D : Submodule 𝕜 X) : Submodule ℂ (Complexified X) where
  carrier := {f | ∀ z : ℂ, f z ∈ D}
  zero_mem' := fun _ => D.zero_mem
  add_mem' hf hg := fun z => D.add_mem (hf z) (hg z)
  smul_mem' z _ hf := fun w => hf (z*w)

private noncomputable def complexifiedGenerator {D : Submodule 𝕜 X} (A : D →ₗ[𝕜] X) :
    complexifiedDomain D →ₗ[ℂ] Complexified X where
  toFun f := LinearMap.toContinuousLinearMap
    ((A.restrictScalars ℝ).comp ((f : Complexified X).toLinearMap.codRestrict
      (D.restrictScalars ℝ) f.property))
  map_add' f g := by
    ext z
    change A (⟨(f : Complexified X) z, f.property z⟩ + ⟨(g : Complexified X) z, g.property z⟩) =
      A ⟨(f : Complexified X) z, f.property z⟩ + A ⟨(g : Complexified X) z, g.property z⟩
    exact map_add A _ _
  map_smul' z f := by ext w; rfl

private theorem complexifiedGenerator_apply {D : Submodule 𝕜 X} (A : D →ₗ[𝕜] X)
    (f : complexifiedDomain D) (z : ℂ) :
    complexifiedGenerator A f z = A ⟨(f : Complexified X) z, f.property z⟩ := rfl

private theorem complexifiedGenerator_add {D : Submodule 𝕜 X} (A B : D →ₗ[𝕜] X) :
    complexifiedGenerator (A + B) = complexifiedGenerator A + complexifiedGenerator B := by
  ext f z
  rfl

private theorem complexified_analytic {T : ℝ → X →L[𝕜] X} (hT : IsAnalyticC0 T) :
    IsAnalyticC0 (fun t => complexifiedLift (T t)) := by
  have hd (t : ℝ) (ht : 0 < t) : HasFDerivAt (fun r => complexifiedLift (T r))
      ((complexifiedLiftL (𝕜 := 𝕜) (X := X)).comp (fderiv ℝ T t)) t := by
    let L := complexifiedLiftL (𝕜 := 𝕜) (X := X)
    have hT' : HasFDerivAt T (fderiv ℝ T t) t :=
      (hT.2.2.2.1.differentiableAt (Ioi_mem_nhds ht)).hasFDerivAt
    exact @HasFDerivAt.comp ℝ _ ℝ _ _ (X →L[𝕜] X) _ _
      (Complexified X →L[ℂ] Complexified X) _ (complexifiedEndRealSpace (X := X))
      T (fderiv ℝ T t) t (⇑L) L (L.hasFDerivAt (x := T t)) hT'
  refine ⟨?_, ?_, ?_, fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  · change complexifiedLift (T 0) = _
    rw [hT.1]
    ext f z
    rfl
  · intro s t hs ht
    change complexifiedLift (T (s + t)) = (complexifiedLift (T s)).comp (complexifiedLift (T t))
    rw [hT.2.1 s t hs ht]
    ext f z
    rfl
  · intro f
    have he (t : ℝ) : complexifiedLift (T t) f =
        complexifiedRe (T t (f 1)) + complexifiedIm (T t (f Complex.I)) :=
      (complexified_reconstruct (complexifiedLift (T t) f)).symm
    simp_rw [he]
    exact ((complexifiedRe.continuous.comp_continuousOn (hT.2.2.1 (f 1))).add
      (complexifiedIm.continuous.comp_continuousOn (hT.2.2.1 (f Complex.I))))
  · obtain ⟨C, hC⟩ := hT.2.2.2.2
    refine ⟨C, fun t ht => ?_⟩
    rw [deriv, (hd t ht.1).fderiv]
    exact (mul_le_mul_of_nonneg_left (norm_complexifiedLift_le (deriv T t)) ht.1.le).trans (hC t ht)

private theorem complexified_analytic_canonical {T : ℝ → X →L[𝕜] X} (hT : IsAnalyticC0 T) :
    @IsAnalyticC0 ℂ (Complexified X) _ _ _ NormedSpace.complexToReal
      (IsScalarTower.restrictScalars ℝ ℂ (Complexified X)) (fun t => complexifiedLift (T t)) := by
  let P (realSpace : NormedSpace ℝ (Complexified X)) : Prop :=
    ∀ h : @IsScalarTower ℝ ℂ (Complexified X) _ _
      realSpace.toModule.toDistribMulAction.toMulAction.toSMul,
      @IsAnalyticC0 ℂ (Complexified X) _ _ _ realSpace h (fun t => complexifiedLift (T t))
  have h : P (ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (E := ℂ) (F := X)) :=
    fun _ => complexified_analytic hT
  exact (Eq.mp (congrArg P complexified_real_eq) h) (IsScalarTower.restrictScalars ℝ ℂ (Complexified X))

private theorem complexified_hasGenerator {T : ℝ → X →L[𝕜] X} {D : Submodule 𝕜 X}
    {A : D →ₗ[𝕜] X} (hA : HasGenerator T D A) :
    HasGenerator (fun t => complexifiedLift (T t)) (complexifiedDomain D)
      (complexifiedGenerator A) := by
  intro f g
  constructor
  · intro hd
    have he (z : ℂ) : ∃ hz : f z ∈ D, A ⟨f z, hz⟩ = g z := (hA _ _).mp
      ((ContinuousLinearMap.apply ℝ X z).hasFDerivAt.comp_hasDerivWithinAt 0 hd)
    refine ⟨fun z => (he z).choose, ?_⟩
    ext z
    exact (he z).choose_spec
  · rintro ⟨hf, rfl⟩
    have he (z : ℂ) : HasDerivWithinAt (fun t => T t (f z))
        (A ⟨f z, hf z⟩) (Ici 0) 0 := (hA _ _).mpr ⟨hf z, rfl⟩
    have h₁ := (complexifiedRe (X := X)).hasFDerivAt.comp_hasDerivWithinAt 0 (he 1)
    have h₂ := (complexifiedIm (X := X)).hasFDerivAt.comp_hasDerivWithinAt 0 (he Complex.I)
    have h := h₁.add h₂
    change HasDerivWithinAt (fun t => complexifiedRe (T t (f 1)) + complexifiedIm (T t (f Complex.I)))
      (complexifiedRe (A ⟨f 1, hf 1⟩) + complexifiedIm (A ⟨f Complex.I, hf Complex.I⟩)) (Ici 0) 0 at h
    have hfun (t : ℝ) : complexifiedRe (T t (f 1)) + complexifiedIm (T t (f Complex.I)) =
        complexifiedLift (T t) f := complexified_reconstruct (complexifiedLift (T t) f)
    simp_rw [hfun] at h
    exact (complexified_reconstruct (complexifiedGenerator A ⟨f, hf⟩)) ▸ h

private theorem complexified_graphCompact {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X}
    (hB : GraphCompact A B) :
    GraphCompact (complexifiedGenerator A) (complexifiedGenerator B) := by
  let K := closure (B '' {x : D | ‖(x : X)‖ + ‖A x‖ ≤ 1})
  let reconstruct : X × X → Complexified X := fun p => complexifiedRe p.1 + complexifiedIm p.2
  have hc : Continuous reconstruct := (complexifiedRe.continuous.comp continuous_fst).add
    (complexifiedIm.continuous.comp continuous_snd)
  apply IsCompact.of_isClosed_subset ((hB.prod hB).image hc) isClosed_closure
  apply closure_minimal _ ((hB.prod hB).image hc).isClosed
  rintro _ ⟨f, hf, rfl⟩
  have hmem (z : ℂ) (hz : ‖z‖ = 1) : complexifiedGenerator B f z ∈ K := by
    refine subset_closure ⟨⟨(f : Complexified X) z, f.property z⟩, ?_, rfl⟩
    have hfz := (f : Complexified X).le_opNorm z
    have hAz := (complexifiedGenerator A f).le_opNorm z
    rw [hz, mul_one] at hfz hAz
    change ‖(f : Complexified X) z‖ + ‖complexifiedGenerator A f z‖ ≤ 1
    exact (add_le_add hfz hAz).trans hf
  exact ⟨(complexifiedGenerator B f 1, complexifiedGenerator B f Complex.I),
    ⟨hmem 1 (by simp), hmem Complex.I (by simp)⟩,
    complexified_reconstruct (complexifiedGenerator B f)⟩

private noncomputable def complexifiedProjectOne (F : Complexified X →L[ℂ] Complexified X) :
    X →L[ℝ] X :=
  (ContinuousLinearMap.apply ℝ X (1 : ℂ)).comp ((F.restrictScalars ℝ).comp complexifiedRe)

private noncomputable def complexifiedProject :
    (Complexified X →L[ℂ] Complexified X) →L[ℝ] (X →L[ℝ] X) :=
  LinearMap.mkContinuous
    { toFun := complexifiedProjectOne
      map_add' := fun F G => by ext x; rfl
      map_smul' := fun r F => by ext x; rfl }
    (‖ContinuousLinearMap.apply ℝ X (1 : ℂ)‖ * ‖complexifiedRe (X := X)‖)
    (fun F => by
      change ‖complexifiedProjectOne F‖ ≤ _
      unfold complexifiedProjectOne
      calc
        _ ≤ ‖ContinuousLinearMap.apply ℝ X (1 : ℂ)‖ * ‖(F.restrictScalars ℝ).comp complexifiedRe‖ :=
          (ContinuousLinearMap.apply ℝ X (1 : ℂ)).opNorm_comp_le _
        _ ≤ ‖ContinuousLinearMap.apply ℝ X (1 : ℂ)‖ * (‖F‖ * ‖complexifiedRe (X := X)‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg (ContinuousLinearMap.apply ℝ X (1 : ℂ)))
          simpa using (F.restrictScalars ℝ).opNorm_comp_le (complexifiedRe (X := X))
        _ = _ := by ring)

private theorem complexifiedProject_apply (F : Complexified X →L[ℂ] Complexified X) (x : X) :
    complexifiedProject F x = F (complexifiedRe x) 1 := rfl

private theorem complexifiedProject_lift (F : X →L[𝕜] X) :
    complexifiedProject (complexifiedLift F) = F.restrictScalars ℝ := by
  ext x
  change complexifiedProject (complexifiedLift F) x = F x
  rw [complexifiedProject_apply, complexifiedLift_apply, complexifiedRe_apply, Complex.one_re, one_smul]

private theorem strongIntegral_map [CompleteSpace X] {f : ℝ → Complexified X}
    {t : ℝ} {y : Complexified X} (h : HasStrongIntegral f t y) :
    HasStrongIntegral (fun s => f s 1) t (y 1) := by
  let P := ContinuousLinearMap.apply ℝ X (1 : ℂ)
  refine ⟨fun ht => by rw [h.1 ht]; rfl, fun ht => ?_⟩
  obtain ⟨hI, hlim⟩ := h.2 ht
  refine ⟨fun u hu => ⟨P.integrable_comp (hI u hu).1, P.integrable_comp (hI u hu).2⟩, ?_⟩
  refine ((P.continuous.tendsto y).comp hlim).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  exact (P.intervalIntegral_comp_comm (hI u ⟨hu.1.le, hu.2⟩)).symm

private theorem strongIntegral_congr_left [CompleteSpace X] {f g : ℝ → X}
    {t : ℝ} {y : X} (hfg : ∀ s ∈ Ico 0 t, f s = g s)
    (h : HasStrongIntegral f t y) : HasStrongIntegral g t y := by
  refine ⟨h.1, fun ht => ?_⟩
  obtain ⟨hI, hlim⟩ := h.2 ht
  have he (u : ℝ) (hu : u ∈ Ico 0 t) (s : ℝ) (hs : s ∈ uIcc 0 u) : f s = g s := by
    rw [uIcc_of_le hu.1] at hs
    exact hfg s ⟨hs.1, hs.2.trans_lt hu.2⟩
  refine ⟨fun u hu => (intervalIntegrable_congr (fun s hs => he u hu s (uIoc_subset_uIcc hs))).mp (hI u hu), ?_⟩
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  exact intervalIntegral.integral_congr (he u ⟨hu.1.le, hu.2⟩)

private theorem complexified_kernel_eval {T : ℝ → X →L[𝕜] X}
    {D : Submodule 𝕜 X} {B : D →ₗ[𝕜] X} (F : ℝ → Complexified X →L[ℂ] Complexified X)
    {t s : ℝ} (x : X) (hx : T (t-s) x ∈ D) :
    dysonKernel (fun r => complexifiedLift (T r)) (complexifiedGenerator B) F t (complexifiedRe x) s 1 =
      complexifiedProject (F s) (B ⟨T (t-s) x, hx⟩) := by
  have he (z : ℂ) : complexifiedLift (T (t-s)) (complexifiedRe x) z = z.re • T (t-s) x := by
    rw [complexifiedLift_apply, complexifiedRe_apply]
    exact ((T (t-s)).restrictScalars ℝ).map_smul z.re x
  have hf : complexifiedLift (T (t-s)) (complexifiedRe x) ∈ complexifiedDomain D := by
    intro z
    rw [he]
    exact (D.restrictScalars ℝ).smul_mem z.re hx
  rw [dysonKernel, dif_pos hf, complexifiedProject_apply]
  congr 2
  ext z
  rw [complexifiedGenerator_apply, complexifiedRe_apply]
  have hco : (⟨_, hf z⟩ : D) = z.re • (⟨T (t-s) x, hx⟩ : D) := Subtype.ext (he z)
  rw [hco]
  exact (B.restrictScalars ℝ).map_smul z.re _

private theorem transfer_complex_series [CompleteSpace X] (T U : ℝ → X →L[𝕜] X)
    (D : Submodule 𝕜 X) (A B : D →ₗ[𝕜] X)
    (hT : IsAnalyticC0 T) (hA : HasGenerator T D A)
    (S : ℕ → ℝ → Complexified X →L[ℂ] Complexified X)
    (hS₀ : ∀ t ≥ 0, S 0 t = complexifiedLift (T t))
    (hSI : ∀ k t, 0 ≤ t → ∀ x,
      HasStrongIntegral (dysonKernel (fun r => complexifiedLift (T r))
        (complexifiedGenerator B) (S k) t x) t (S (k+1) t x))
    (hSsum : ∀ t ≥ 0, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, S k t)
      atTop (𝓝 (complexifiedLift (U t)))) :
    ∃ R : ℕ → ℝ → X →L[𝕜] X,
      (∀ t ≥ 0, R 0 t = T t) ∧
      (∀ k t, 0 ≤ t → ∀ x,
        HasStrongIntegral (dysonKernel T B (R k) t x) t (R (k + 1) t x)) ∧
      (∀ t ≥ 0, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, R k t) atTop (𝓝 (U t))) := by
  let P (k : ℕ) (t : ℝ) : X →L[ℝ] X := complexifiedProject (S k t)
  let J (k : ℕ) (t : ℝ) (x : X) (s : ℝ) : X :=
    dysonKernel (fun r => complexifiedLift (T r)) (complexifiedGenerator B) (S k) t
      (complexifiedRe x) s 1
  have hP (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : X) : HasStrongIntegral (J k t x) t (P (k+1) t x) :=
    strongIntegral_map (hSI k t ht (complexifiedRe x))
  have hP₀ (t) (ht : 0 ≤ t) : P 0 t = (T t).restrictScalars ℝ := by
    unfold P
    rw [hS₀ t ht, complexifiedProject_lift]
  -- The recursion preserves linearity over the original scalar field.
  have hscalar (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (c : 𝕜) (x : X) :
      P k t (c • x) = c • P k t x := by
    induction k generalizing t x with
    | zero =>
      rw [hP₀ t ht]
      exact (T t).map_smul c x
    | succ k ih =>
      rcases ht.eq_or_lt with rfl | ht
      · rw [(hP k 0 le_rfl _).1 rfl, (hP k 0 le_rfl x).1 rfl, smul_zero]
      · let G (x : X) (u : ℝ) := ∫ s in 0..u, J k t x s
        have hl (x : X) : Tendsto (G x) (𝓝[<] t) (𝓝 (P (k+1) t x)) := ((hP k t ht.le x).2 ht).2
        refine tendsto_nhds_unique (hl (c • x)) (((hl x).const_smul c).congr' ?_)
        filter_upwards [Ioo_mem_nhdsLT ht] with u hu
        change c • (∫ s in 0..u, J k t x s) = ∫ s in 0..u, J k t (c • x) s
        rw [← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hu.1.le] at hs
        have hst : s < t := hs.2.trans_lt hu.2
        obtain ⟨hx, _⟩ := semigroup_mem_domain hT hA (sub_pos.mpr hst) x
        have hcx : T (t-s) (c • x) ∈ D := by rw [map_smul]; exact D.smul_mem c hx
        simp only [J, complexified_kernel_eval _ _ hx, complexified_kernel_eval _ _ hcx]
        change c • P k s (B ⟨T (t-s) x, hx⟩) = P k s (B ⟨T (t-s) (c • x), hcx⟩)
        have hco : (⟨T (t-s) (c • x), hcx⟩ : D) = c • (⟨T (t-s) x, hx⟩ : D) :=
          Subtype.ext ((T (t-s)).map_smul c x)
        rw [hco, map_smul, ih s hs.1]
  let R (k : ℕ) (t : ℝ) : X →L[𝕜] X :=
    if ht : 0 ≤ t then
      LinearMap.mkContinuous
        { toFun := P k t, map_add' := (P k t).map_add, map_smul' := hscalar k t ht }
        ‖P k t‖ ((P k t).le_opNorm)
    else 0
  have hR (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : X) : R k t x = P k t x := by
    simp only [R, dif_pos ht]
    rfl
  refine ⟨R, fun t ht => ?_, fun k t ht x => ?_, fun t ht => ?_⟩
  · ext x
    rw [hR 0 t ht x, hP₀ t ht]
    rfl
  · rw [hR (k+1) t ht x]
    apply strongIntegral_congr_left (h := hP k t ht x)
    intro s hs
    obtain ⟨hx, _⟩ := semigroup_mem_domain hT hA (sub_pos.mpr hs.2) x
    change dysonKernel (fun r => complexifiedLift (T r)) (complexifiedGenerator B) (S k) t
      (complexifiedRe x) s 1 = _
    rw [complexified_kernel_eval _ _ hx, dysonKernel, dif_pos hx, hR k s hs.1]
  · let Q : (X →L[𝕜] X) →ₗᵢ[ℝ] (X →L[ℝ] X) :=
      ContinuousLinearMap.restrictScalarsIsometry 𝕜 X X ℝ ℝ
    apply Q.isometry.tendsto_nhds_iff.mpr
    have hl := (complexifiedProject.continuous.tendsto (complexifiedLift (U t))).comp (hSsum t ht)
    rw [complexifiedProject_lift] at hl
    apply hl.congr'
    apply Eventually.of_forall
    intro n
    change complexifiedProject (∑ k ∈ Finset.range n, S k t) = Q (∑ k ∈ Finset.range n, R k t)
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    ext x
    exact (hR k t ht x).symm

private theorem dyson_series [CompleteSpace X] (T U : ℝ → X →L[𝕜] X)
    (D : Submodule 𝕜 X) (A B : D →ₗ[𝕜] X)
    (hT : IsAnalyticC0 T) (hA : HasGenerator T D A) (hB : GraphCompact A B)
    (hU : IsAnalyticC0 U) (hAU : HasGenerator U D (A+B)) :
    ∃ S : ℕ → ℝ → X →L[𝕜] X,
      (∀ t ≥ 0, S 0 t = T t) ∧
      (∀ k t, 0 ≤ t → ∀ x,
        HasStrongIntegral (dysonKernel T B (S k) t x) t (S (k + 1) t x)) ∧
      (∀ t ≥ 0, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, S k t) atTop (𝓝 (U t))) := by
  have hA' := complexified_hasGenerator hA
  have hAU' := complexified_hasGenerator hAU
  rw [complexifiedGenerator_add] at hAU'
  have transport (V : ℝ → Complexified X →L[ℂ] Complexified X)
      (C : complexifiedDomain D →ₗ[ℂ] Complexified X)
      (h : HasGenerator V (complexifiedDomain D) C) :
      @HasGenerator ℂ (Complexified X) _ _ _ NormedSpace.complexToReal V (complexifiedDomain D) C :=
    Eq.mp (congrArg (fun realSpace => @HasGenerator ℂ (Complexified X) _ _ _ realSpace
      V (complexifiedDomain D) C) complexified_real_eq) h
  obtain ⟨S, hS₀, hSI, hSsum⟩ := complex_dyson_series _ _ _ _ _
    (complexified_analytic_canonical hT) (transport _ _ hA') (complexified_graphCompact hB)
    (complexified_analytic_canonical hU) (transport _ _ hAU')
  refine transfer_complex_series T U D A B hT hA S hS₀ (fun k t ht x => ?_) hSsum
  exact Eq.mpr (congrArg (fun realSpace => @HasStrongIntegral (Complexified X) _ realSpace
    (dysonKernel (fun r => complexifiedLift (T r)) (complexifiedGenerator B) (S k) t x)
    t (S (k + 1) t x)) complexified_real_eq) (hSI k t ht x)

end

end Complexification

end OMA.S_mo_144878

theorem OMA.solution : type_of% @OMA.S_mo_144878.main := by
  exact @OMA.S_mo_144878.dyson_series
