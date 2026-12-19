import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R3

/-! A tetrahedral finite difference of unweighted distance potentials.
The exact norm remainder provides the smooth limit at zero. The normal
implicit function theorem then preserves any finite marked sample. -/

open Filter Function Set InnerProductSpace
open scoped BigOperators ContDiff Gradient Topology

namespace TetrahedralDistance

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def tetra : Fin 4 → E :=
  ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]

private noncomputable def linearTerm (v u : E) : ℝ := -2 * ⟪v, u⟫_ℝ

private noncomputable def remainder (t : ℝ) (v u : E) : ℝ :=
  (‖u‖ ^ 2 -
    ((linearTerm v u + t * ‖u‖ ^ 2) / (‖v - t • u‖ + ‖v‖)) ^ 2) / (2 * ‖v‖)

private theorem norm_expansion (t : ℝ) {v : E} (hv : v ≠ 0) (u : E) :
    ‖v - t • u‖ = ‖v‖ + t * (linearTerm v u / (2 * ‖v‖)) +
      t ^ 2 * remainder t v u := by
  let r := ‖v‖
  let s := ‖v - t • u‖
  let l := linearTerm v u
  let c := ‖u‖ ^ 2
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsr : s + r ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hv)).ne'
  have hsquare : s ^ 2 = r ^ 2 + t * (l + t * c) := by
    change ‖v - t • u‖ ^ 2 = ‖v‖ ^ 2 + t * (linearTerm v u + t * ‖u‖ ^ 2)
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    unfold linearTerm
    ring
  have hdifference : s - r = t * ((l + t * c) / (s + r)) := by
    rw [← mul_div_assoc, eq_div_iff hsr]
    calc
      (s - r) * (s + r) = s ^ 2 - r ^ 2 := by ring
      _ = t * (l + t * c) := by rw [hsquare]; ring
  change s = r + t * (l / (2 * r)) +
    t ^ 2 * ((c - ((l + t * c) / (s + r)) ^ 2) / (2 * r))
  have hrelation : 2 * r * (s - r) = t * l + t ^ 2 * c - (s - r) ^ 2 := by
    nlinarith only [hsquare]
  have hscaled : (s - r) ^ 2 = t ^ 2 * ((l + t * c) / (s + r)) ^ 2 := by
    rw [hdifference, mul_pow]
  rw [hscaled] at hrelation
  have hdiv : s - r =
      (t * l + t ^ 2 * c - t ^ 2 * ((l + t * c) / (s + r)) ^ 2) / (2 * r) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hr), mul_comm]
    exact hrelation
  calc
    s = r + (s - r) := by ring
    _ = _ := by rw [hdiv]; ring

private theorem sum_tetra_inner (v : E) : ∑ j : Fin 4, ⟪v, tetra j⟫_ℝ = 0 := by
  simp [tetra, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem sum_tetra_inner_sq (v : E) :
    ∑ j : Fin 4, ⟪v, tetra j⟫_ℝ ^ 2 = 4 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [tetra, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem tetra_norm_sq (j : Fin 4) : ‖tetra j‖ ^ 2 = (3 : ℝ) := by
  fin_cases j <;> norm_num [EuclideanSpace.real_norm_sq_eq, tetra, Fin.sum_univ_succ]

private theorem tetra_injective : Injective tetra := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have h0 := congrArg (fun x : E => x 0) h
    have h1 := congrArg (fun x : E => x 1) h
    norm_num [tetra] at h0 <;> norm_num [tetra] at h1

private noncomputable def clusterRemainder (t s : ℝ) (v : E) : ℝ :=
  ∑ j : Fin 4, remainder t v (s • tetra j)

private theorem cluster_expansion (t s : ℝ) {v : E} (hv : v ≠ 0) :
    ∑ j : Fin 4, ‖v - t • (s • tetra j)‖ = 4 * ‖v‖ + t ^ 2 * clusterRemainder t s v := by
  simp_rw [norm_expansion t hv, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlinear : ∑ j : Fin 4, linearTerm v (s • tetra j) / (2 * ‖v‖) = 0 := by
    simp_rw [linearTerm, real_inner_smul_right, ← mul_assoc, ← Finset.sum_div,
      ← Finset.mul_sum, sum_tetra_inner]
    simp
  rw [hlinear]
  simp [clusterRemainder]

private theorem cluster_at_zero (s : ℝ) {v : E} (hv : v ≠ 0) :
    clusterRemainder 0 s v = 4 * s ^ 2 / ‖v‖ := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [clusterRemainder, remainder, zero_smul, sub_zero, zero_mul, add_zero, linearTerm,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tetra_norm_sq, real_inner_smul_right]
  simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, div_pow]
  have hi : ∑ j : Fin 4, (-2 : ℝ) ^ 2 * (s ^ 2 * ⟪v, tetra j⟫_ℝ ^ 2) /
      (‖v‖ + ‖v‖) ^ 2 =
      (-2 : ℝ) ^ 2 * (s ^ 2 * (4 * ‖v‖ ^ 2)) / (‖v‖ + ‖v‖) ^ 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, sum_tetra_inner_sq]
  simp only [mul_pow]
  rw [hi]
  simp
  field_simp [hnorm]
  ring

private noncomputable def chargeSign (q : ℝ) : ℝ := if 0 < q then 1 else -1

private theorem chargeSign_mul_abs {q : ℝ} (hq : q ≠ 0) :
    chargeSign q * |q| = q := by
  by_cases hp : 0 < q
  · simp [chargeSign, hp, abs_of_pos hp]
  · have hn : q < 0 := lt_of_le_of_ne (le_of_not_gt hp) hq
    simp [chargeSign, hp, abs_of_neg hn]

private noncomputable def bridge {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (z : ℝ × E) : ℝ :=
  ∑ i, chargeSign (q i) *
    (clusterRemainder z.1 (Real.sqrt |q i|) (z.2 - a i) -
      z.1 ^ 2 * clusterRemainder (z.1 ^ 2) (Real.sqrt |q i|) (z.2 - a i))

private theorem bridge_at_zero {n : ℕ} {q : Fin n → ℝ} {a : Fin n → E}
    (hq : ∀ i, q i ≠ 0) (x : E) (hx : x ∉ range a) :
    bridge q a (0,x) = 4 * (∑ i, q i / dist x (a i)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : x - a i ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨i, h.symm⟩)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero, dist_eq_norm,
    cluster_at_zero _ hi, Real.sq_sqrt (abs_nonneg _)]
  calc
    _ = 4 * (chargeSign (q i) * |q i| / ‖x - a i‖) := by ring
    _ = _ := by rw [chargeSign_mul_abs (hq i)]

private noncomputable def actualInner {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (t : ℝ) (i : Fin n) (j : Fin 4) : E :=
  a i + (t ^ 2) • (Real.sqrt |q i| • tetra j)

private noncomputable def actualOuter {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (t : ℝ) (i : Fin n) (j : Fin 4) : E :=
  a i + t • (Real.sqrt |q i| • tetra j)

private theorem bridge_exact {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (t : ℝ) (x : E) (hx : x ∉ range a) :
    t ^ 2 * bridge q a (t,x) = ∑ i, chargeSign (q i) *
      ((∑ j, dist x (actualOuter q a t i j)) - ∑ j, dist x (actualInner q a t i j)) := by
  unfold bridge
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : x - a i ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨i, h.symm⟩)
  simp only [actualOuter, actualInner, dist_eq_norm, ← sub_sub]
  rw [cluster_expansion _ _ hi, cluster_expansion _ _ hi]
  ring

private theorem contDiffAt_remainder {s : ℝ × E} {t : ℝ × E → ℝ} {v : ℝ × E → E}
    (ht : ContDiffAt ℝ 2 t s) (hv : ContDiffAt ℝ 2 v s) (u : E)
    (h₁ : v s ≠ 0) (h₂ : v s - t s • u ≠ 0) :
    ContDiffAt ℝ 2 (fun p => remainder (t p) (v p) u) s := by
  have hn : ContDiffAt ℝ 2 (fun p => ‖v p‖) s := hv.norm ℝ h₁
  have hd : ContDiffAt ℝ 2 (fun p => ‖v p - t p • u‖) s :=
    (hv.sub (ht.smul contDiffAt_const)).norm ℝ h₂
  have hpos : 0 < ‖v s‖ := norm_pos_iff.mpr h₁
  have hdenom : ‖v s - t s • u‖ + ‖v s‖ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (norm_nonneg _) hpos).ne'
  unfold remainder linearTerm
  apply ContDiffAt.div
  · apply ContDiffAt.sub contDiffAt_const
    apply ContDiffAt.pow
    refine (ContDiffAt.add ?_ (ht.mul contDiffAt_const)).div (hd.add hn) hdenom
    exact contDiffAt_const.mul (hv.inner ℝ contDiffAt_const)
  · exact contDiffAt_const.mul hn
  · exact (mul_pos (by norm_num) hpos).ne'

private theorem bridge_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (x : E) (hx : x ∉ range a) :
    ContDiffAt ℝ 2 (bridge q a) (0,x) := by
  unfold bridge
  apply ContDiffAt.sum
  intro i _
  have hi : x - a i ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨i, h.symm⟩)
  have hfun : ContDiffAt ℝ 2 (fun p : ℝ × E => p.2 - a i) (0,x) :=
    contDiffAt_snd.sub contDiffAt_const
  have ht : ContDiffAt ℝ 2 (Prod.fst : ℝ × E → ℝ) (0,x) := contDiffAt_fst
  have ht₂ : ContDiffAt ℝ 2 (fun p : ℝ × E => p.1 ^ 2) (0,x) := ht.pow _
  refine contDiffAt_const.mul (ContDiffAt.sub ?_ (ht₂.mul ?_))
  · unfold clusterRemainder
    apply ContDiffAt.sum
    intro j _
    exact contDiffAt_remainder ht hfun _ hi (by simpa using hi)
  · unfold clusterRemainder
    apply ContDiffAt.sum
    intro j _
    exact contDiffAt_remainder ht₂ hfun _ hi (by simpa using hi)

private def RegularHessian (f : E → ℝ) (x : E) : Prop :=
  ∀ v ≠ 0, ∃ w, iteratedFDeriv ℝ 2 f x ![v,w] ≠ 0

private noncomputable def dualInverse : StrongDual ℝ E →L[ℝ] E :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem hessian_via_gradient {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x)
    (v w : E) :
    iteratedFDeriv ℝ 2 f x ![v,w] = ⟪fderiv ℝ (∇ f) x v, w⟫_ℝ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hg := dualInverse.hasFDerivAt.comp x hd.hasFDerivAt
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ f) x v w = _
  change _ = ⟪fderiv ℝ (dualInverse ∘ fderiv ℝ f) x v, w⟫_ℝ
  rw [hg.fderiv, ContinuousLinearMap.comp_apply]
  exact (toDual_symm_apply (𝕜 := ℝ)).symm

private theorem regularHessian_iff {f : E → ℝ} {x : E} (hs : ContDiffAt ℝ 2 f x) :
    RegularHessian f x ↔ (fderiv ℝ (∇ f) x).IsInvertible := by
  let L := fderiv ℝ (∇ f) x
  constructor
  · intro h
    have hker : ∀ v : E, L v = 0 → v = 0 := by
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      rw [hessian_via_gradient hs, show fderiv ℝ (∇ f) x v = 0 from hv,
        inner_zero_left] at hw
      exact hw rfl
    have hi : Injective L := (injective_iff_map_eq_zero L).mpr hker
    have hj : Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) hi
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hj), rfl⟩
  · rintro ⟨e, he⟩ v hv
    have hinj : Injective L := by
      change Injective (fderiv ℝ (∇ f) x)
      rw [← he]
      exact e.injective
    have hp : L v ≠ 0 := fun h => hv (hinj (h.trans L.map_zero.symm))
    refine ⟨L v, ?_⟩
    rw [hessian_via_gradient hs]
    exact inner_self_ne_zero.mpr hp

private noncomputable def spatialGradient (V : ℝ × E → ℝ) (p : ℝ × E) : E :=
  ∇ (fun y => V (p.1,y)) p.2

private theorem spatialGradient_contDiff {V : ℝ × E → ℝ} {z : ℝ × E}
    (h : ContDiffAt ℝ 2 V z) : ContDiffAt ℝ 1 (spatialGradient V) z := by
  have hf : ContDiffAt ℝ 2
      (Function.uncurry (fun p : ℝ × E => fun y : E => V (p.1,y))) (z,z.2) := by
    exact h.comp (z,z.2) (by fun_prop)
  have hd := hf.fderiv (g := fun p : ℝ × E => p.2) contDiffAt_snd
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  exact dualInverse.contDiff.contDiffAt.comp z hd

private theorem spatialGradient_partial {V : ℝ × E → ℝ} {z : ℝ × E}
    (h : DifferentiableAt ℝ (spatialGradient V) z) :
    (fderiv ℝ (spatialGradient V) z) ∘L
      ContinuousLinearMap.inr ℝ ℝ E = fderiv ℝ (∇ (fun y => V (z.1,y))) z.2 := by
  have hp : HasFDerivAt (fun y : E => (z.1,y)) (ContinuousLinearMap.inr ℝ ℝ E) z.2 := by
    simpa [ContinuousLinearMap.inr] using
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact (h.hasFDerivAt.comp z.2 hp).fderiv.symm

private theorem persist {V : ℝ × E → ℝ} {x : E}
    (hs : ContDiffAt ℝ 2 V (0,x))
    (hcrit : ∇ (fun y => V (0,y)) x = 0)
    (hnd : RegularHessian (fun y => V (0,y)) x) :
    ∃ r : ℝ → E, Tendsto r (𝓝 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∇ (fun y => V (t,y)) (r t) = 0 ∧
        RegularHessian (fun y => V (t,y)) (r t) := by
  let F := spatialGradient V
  let P (p : ℝ × E) := (fderiv ℝ F p) ∘L ContinuousLinearMap.inr ℝ ℝ E
  have hF : ContDiffAt ℝ 1 F (0,x) := spatialGradient_contDiff hs
  have hP : (P (0,x)).IsInvertible := by
    change (fderiv ℝ F (0,x) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible
    rw [spatialGradient_partial (hF.differentiableAt one_ne_zero)]
    exact (regularHessian_iff (hs.comp x (by fun_prop))).mp hnd
  let r := hF.implicitFunction one_ne_zero hP
  have hrt : Tendsto r (𝓝 0) (𝓝 x) := by
    have hr := (hF.contDiffAt_implicitFunction one_ne_zero hP).continuousAt
    change Tendsto r (𝓝 0) (𝓝 (r 0)) at hr
    rwa [show r 0 = x from hF.implicitFunction_apply_self one_ne_zero hP] at hr
  have hz : Tendsto (fun t => (t,r t)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds hrt
  refine ⟨r, hrt, ?_⟩
  have hcont : ContinuousAt P (0,x) := by
    have hD : ContinuousAt (fderiv ℝ F) (0,x) :=
      (hF.fderiv_right (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
    exact hD.clm_comp continuousAt_const
  have hPcopy := hP
  obtain ⟨w,hw⟩ := hPcopy
  have hPJ : ∀ᶠ t in 𝓝 (0 : ℝ), P (t,r t) ∈
      Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) :=
    (hcont.tendsto.comp hz).eventually (hw ▸ w.nhds)
  filter_upwards [hF.eventually_apply_implicitFunction one_ne_zero hP,
    hz.eventually (hs.eventually (by norm_num)), hPJ] with t ht htV hti
  refine ⟨ht.trans hcrit, ?_⟩
  have hFt : ContDiffAt ℝ 1 F (t,r t) := spatialGradient_contDiff htV
  have hi : (fderiv ℝ (∇ (fun y => V (t,y))) (r t)).IsInvertible := by
    rw [← spatialGradient_partial (hFt.differentiableAt one_ne_zero)]
    exact hti
  exact (regularHessian_iff (htV.comp (r t) (by fun_prop))).mpr hi

private theorem scalar_critical {f g : E → ℝ} {x : E} (s : ℝ)
    (hfg : g =ᶠ[𝓝 x] fun y => s * f y) (hf : ContDiffAt ℝ 2 f x)
    (hcrit : ∇ f x = 0) (hnd : RegularHessian f x) (hs : s ≠ 0) :
    ∇ g x = 0 ∧ RegularHessian g x := by
  have hD : fderiv ℝ f x = 0 := by
    rw [← toDual_gradient, hcrit, map_zero]
  constructor
  · rw [hfg.gradient_eq, gradient,
      fderiv_const_mul (hf.differentiableAt (by norm_num)) s, hD, smul_zero, map_zero]
  · intro v hv
    obtain ⟨w, hw⟩ := hnd v hv
    refine ⟨w, ?_⟩
    have htwo :
        iteratedFDeriv ℝ 2 g x = s • iteratedFDeriv ℝ 2 f x := by
      calc
        _ = iteratedFDeriv ℝ 2 (fun y => s * f y) x :=
          (hfg.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds
        _ = _ := by
          simpa only [smul_eq_mul] using
            (iteratedFDeriv_const_smul_apply' (i := 2) (a := s) hf)
    rw [htwo]
    change s * iteratedFDeriv ℝ 2 f x ![v,w] ≠ 0
    exact mul_ne_zero hs hw

private theorem near_sites {n : ℕ} (a : Fin n → E) {x : E} (hx : x ∉ range a) :
    ∀ᶠ y in 𝓝 x, y ∉ range a := by
  exact (Set.finite_range a).isClosed.isOpen_compl.mem_nhds hx

private theorem base_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∉ range a) : ContDiffAt ℝ 2 (fun y => ∑ i, q i / dist y (a i)) x := by
  apply ContDiffAt.sum
  intro i _
  have hi : x - a i ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨i, h.symm⟩)
  simp_rw [dist_eq_norm]
  exact contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).norm ℝ hi)
    (norm_ne_zero_iff.mpr hi)

private noncomputable def place {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (outer : Bool) (t : ℝ) (k : Fin n × Fin 4) : E :=
  if outer then actualOuter q a t k.1 k.2 else actualInner q a t k.1 k.2

private theorem place_tendsto {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (o : Bool) (k : Fin n × Fin 4) : Tendsto (fun t => place q a o t k) (𝓝 0) (𝓝 (a k.1)) := by
  have hc : ContinuousAt (fun t => place q a o t k) 0 := by
    cases o <;> simp only [place, Bool.false_eq_true, if_false, if_true,
      actualInner, actualOuter] <;> fun_prop
  have h0 : place q a o 0 k = a k.1 := by cases o <;> simp [place, actualInner, actualOuter]
  simpa only [h0] using hc.tendsto

private theorem place_distinct_cluster {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (hq : ∀ i, q i ≠ 0) {t : ℝ} (ht : 0 < t) (hsmall : t < 1)
    (i : Fin n) (j k : Fin 4) (o p : Bool)
    (heq : place q a o t (i,j) = place q a p t (i,k)) :
    o = p ∧ j = k := by
  have ha : 0 < Real.sqrt |q i| := Real.sqrt_pos_of_pos (abs_pos.mpr (hq i))
  have hdiff : t ^ 2 ≠ t := by nlinarith
  have habs : (t ^ 2) ^ 2 ≠ t ^ 2 := by
    rw [ne_eq, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (sq_nonneg t), abs_of_pos ht]
    exact hdiff
  have hc {r s : ℝ} (g : r • (Real.sqrt |q i| • tetra j) =
      s • (Real.sqrt |q i| • tetra k)) : r ^ 2 = s ^ 2 := by
    have hh := congrArg (fun v : E => ‖v‖ ^ 2) g
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tetra_norm_sq] at hh
    exact mul_right_cancel₀ (by positivity : (Real.sqrt |q i|) ^ 2 * 3 ≠ 0)
      (by simpa only [mul_assoc] using hh)
  cases o <;> cases p <;>
    simp only [place, Bool.false_eq_true, if_false, if_true, actualInner, actualOuter,
      add_right_inj] at heq
  · exact ⟨rfl, tetra_injective ((smul_right_injective E ha.ne')
      ((smul_right_injective E (pow_ne_zero _ ht.ne')) heq))⟩
  · exfalso
    exact habs (hc heq)
  · exfalso
    exact habs (hc heq).symm
  · exact ⟨rfl, tetra_injective ((smul_right_injective E ha.ne')
      ((smul_right_injective E ht.ne') heq))⟩

private noncomputable def signedPlace {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (o : Bool) (t : ℝ) (k : Fin n × Fin 4) : E :=
  place q a (if 0 < q k.1 then o else !o) t k

private theorem signedPlace_tendsto {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (o : Bool) (k : Fin n × Fin 4) :
    Tendsto (fun t => signedPlace q a o t k) (𝓝 0) (𝓝 (a k.1)) :=
  place_tendsto q a _ k

private theorem separated {f g : ℝ → E} {x y : E}
    (hf : Tendsto f (𝓝 0) (𝓝 x)) (hg : Tendsto g (𝓝 0) (𝓝 y)) (h : x ≠ y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ g t := by
  have ho : IsOpen {p : E × E | p.1 ≠ p.2} := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  exact (hf.prodMk_nhds hg).eventually (ho.mem_nhds h)

private theorem signed_sums {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (t : ℝ) (x : E) (hx : x ∉ range a) :
    (∑ k : Fin n × Fin 4, dist x (signedPlace q a true t k)) -
      (∑ k : Fin n × Fin 4, dist x (signedPlace q a false t k)) =
      t ^ 2 * bridge q a (t,x) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib,
    bridge_exact q a t x hx]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : 0 < q i <;> simp [signedPlace, place, chargeSign, hp]

private theorem bridge_mark {n : ℕ} {q : Fin n → ℝ} {a : Fin n → E}
    (hq : ∀ i, q i ≠ 0) {x : E} (hx : x ∉ range a)
    (hc : ∇ (fun y => ∑ i, q i / dist y (a i)) x = 0)
    (hr : RegularHessian (fun y => ∑ i, q i / dist y (a i)) x) :
    ∃ r : ℝ → E, Tendsto r (𝓝 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (fun y => bridge q a (t,y)) (r t) ∧
        ∇ (fun y => bridge q a (t,y)) (r t) = 0 ∧
        RegularHessian (fun y => bridge q a (t,y)) (r t) := by
  have hin : (fun y => bridge q a (0,y)) =ᶠ[𝓝 x] fun y =>
      4 * (∑ i, q i / dist y (a i)) :=
    (near_sites a hx).mono (bridge_at_zero hq)
  have hcrit := scalar_critical 4 hin (base_smooth q a hx) hc hr (by norm_num)
  have h := bridge_smooth q a x hx
  obtain ⟨r, hr, hpersist⟩ := persist h hcrit.1 hcrit.2
  refine ⟨r,hr,?_⟩
  have hnear := (tendsto_id.prodMk_nhds hr).eventually (h.eventually (by norm_num))
  filter_upwards [hnear, hpersist] with t ht he
  exact ⟨ht.comp (r t) (by fun_prop),he⟩

theorem transfer {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Injective a) (hq : ∀ i, q i ≠ 0) (S : Finset E)
    (hS : ∀ x ∈ S, x ∉ range a ∧
      ∇ (fun y => ∑ i, q i / dist y (a i)) x = 0 ∧
      RegularHessian (fun y => ∑ i, q i / dist y (a i)) x) :
    ∃ (b c : Fin (4*n) → E) (T : Finset E),
      Injective (Sum.elim b c) ∧ S.card ≤ T.card ∧
      let V := fun x => (∑ i, dist x (b i)) - ∑ i, dist x (c i)
      ∀ x ∈ T, x ∉ range (Sum.elim b c) ∧ ∇ V x = 0 ∧ RegularHessian V x := by
  classical
  let e : Fin (4*n) ≃ Fin n × Fin 4 := (finCongr (Nat.mul_comm 4 n)).trans finProdFinEquiv.symm
  let J := Bool × (Fin n × Fin 4)
  let sites (t : ℝ) (j : J) := signedPlace q a j.1 t j.2
  have hs : ∀ j : J, Tendsto (fun t => sites t j) (𝓝 0) (𝓝 (a j.2.1)) :=
    fun j => signedPlace_tendsto q a j.1 j.2
  have hmarked : ∀ v : ↥S, ∃ r : ℝ → E, Tendsto r (𝓝 0) (𝓝 (v : E)) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (fun y => bridge q a (t,y)) (r t) ∧
        ∇ (fun y => bridge q a (t,y)) (r t) = 0 ∧
        RegularHessian (fun y => bridge q a (t,y)) (r t) := by
    intro v
    have hv := hS v v.property
    exact bridge_mark hq hv.1 hv.2.1 hv.2.2
  choose r hrt hr using hmarked
  have hmark : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v : ↥S,
      ContDiffAt ℝ 2 (fun y => bridge q a (t,y)) (r v t) ∧
        ∇ (fun y => bridge q a (t,y)) (r v t) = 0 ∧
        RegularHessian (fun y => bridge q a (t,y)) (r v t) :=
    Filter.eventually_all.mpr hr
  have hinj : ∀ᶠ t in 𝓝 (0 : ℝ), Injective (fun v : ↥S => r v t) := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v w : ↥S, r v t = r w t → v = w
    apply Filter.eventually_all.mpr
    intro v
    apply Filter.eventually_all.mpr
    intro w
    by_cases h : v = w
    · exact Filter.Eventually.of_forall (fun _ _ => h)
    · exact (separated (hrt v) (hrt w) (fun h' => h (Subtype.ext h'))).mono
        (fun _ hne he => (hne he).elim)
  have havoidOld : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v : ↥S, r v t ∉ range a :=
    Filter.eventually_all.mpr (fun v => (hrt v).eventually (near_sites a (hS v v.property).1))
  have havoidNew : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (v : ↥S) (j : J), r v t ≠ sites t j :=
    Filter.eventually_all.mpr (fun v => Filter.eventually_all.mpr fun j =>
      separated (hrt v) (hs j) (fun h => (hS v v.property).1 ⟨j.2.1,h.symm⟩))
  have hbetween : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (i j : J), i.2.1 ≠ j.2.1 → sites t i ≠ sites t j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases he : i.2.1 = j.2.1
    · exact Filter.Eventually.of_forall (fun _ h => (h he).elim)
    · exact (separated (hs i) (hs j) (fun h => he (ha h))).mono (fun _ h _ => h)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := eventually_lt_nhds (by norm_num)
  have hnbr : ∀ᶠ t in 𝓝[Set.Ioi 0] (0 : ℝ),
      (∀ v : ↥S, ContDiffAt ℝ 2 (fun y => bridge q a (t,y)) (r v t) ∧
        ∇ (fun y => bridge q a (t,y)) (r v t) = 0 ∧
        RegularHessian (fun y => bridge q a (t,y)) (r v t)) ∧
      Injective (fun v : ↥S => r v t) ∧ (∀ v : ↥S, r v t ∉ range a) ∧
      (∀ (v : ↥S) (j : J), r v t ≠ sites t j) ∧
      (∀ i j : J, i.2.1 ≠ j.2.1 → sites t i ≠ sites t j) ∧ 0 < t ∧ t < 1 := by
    filter_upwards [hmark.filter_mono nhdsWithin_le_nhds, hinj.filter_mono nhdsWithin_le_nhds,
      havoidOld.filter_mono nhdsWithin_le_nhds, havoidNew.filter_mono nhdsWithin_le_nhds,
      hbetween.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hsmall.filter_mono nhdsWithin_le_nhds] with t ht hi ho hn hb hp hu
    exact ⟨ht,hi,ho,hn,hb,hp,hu⟩
  obtain ⟨t, hrt, hrtinj, htold, htnew, htbetween, ht, ht₁⟩ := hnbr.exists
  have hsites : Injective (sites t) := by
    rintro ⟨o,i,j⟩ ⟨p,k,l⟩ h
    have hbase : i = k := by_contra fun hn => htbetween _ _ hn h
    subst k
    let b₁ := if 0 < q i then o else !o
    let b₂ := if 0 < q i then p else !p
    have hh : place q a b₁ t (i,j) = place q a b₂ t (i,l) := h
    obtain ⟨hb, hl⟩ := place_distinct_cluster q a hq ht ht₁ i j l b₁ b₂ hh
    subst l
    have hop : o = p := by
      by_cases hqi : 0 < q i <;> simpa [b₁,b₂,hqi] using hb
    rw [hop]
  let b := fun k : Fin (4*n) => sites t (true,e k)
  let c := fun k : Fin (4*n) => sites t (false,e k)
  let tag := Sum.elim (fun k : Fin (4*n) => (true,e k)) (fun k : Fin (4*n) => (false,e k))
  have tagInj : Injective tag := by
    intro u v huv
    cases u <;> cases v
    · apply congrArg Sum.inl
      exact e.injective (congrArg Prod.snd huv)
    · simp [tag] at huv
    · simp [tag] at huv
    · apply congrArg Sum.inr
      exact e.injective (congrArg Prod.snd huv)
  have htag : Sum.elim b c = sites t ∘ tag := by
    funext k
    cases k <;> rfl
  let T := S.attach.image (fun v => r v t)
  refine ⟨b,c,T, htag ▸ hsites.comp tagInj, ?_, ?_⟩
  · simp [T, Finset.card_image_of_injective _ hrtinj]
  · dsimp only
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    have hV : (fun x => (∑ i, dist x (b i)) - ∑ i, dist x (c i)) =ᶠ[𝓝 (r v t)]
        fun y => t ^ 2 * bridge q a (t,y) := by
      filter_upwards [near_sites a (htold v)] with y hy
      change (∑ k, dist y (signedPlace q a true t (e k))) -
        (∑ k, dist y (signedPlace q a false t (e k))) = _
      rw [e.sum_comp (fun k : Fin n × Fin 4 => dist y (signedPlace q a true t k)),
        e.sum_comp (fun k : Fin n × Fin 4 => dist y (signedPlace q a false t k))]
      exact signed_sums q a t y hy
    refine ⟨?_, scalar_critical _ hV (hrt v).1 (hrt v).2.1 (hrt v).2.2
      (pow_ne_zero _ ht.ne')⟩
    rintro ⟨k, hk⟩
    exact htnew v (tag k) (by simpa only [htag, comp_apply] using hk.symm)

end TetrahedralDistance

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R3.H1 := by
  intro n _ q a ha hq S hS
  let qR : Fin n → ℝ := fun i => q i
  let aR : Fin n → EuclideanSpace ℝ (Fin 3) :=
    fun i => WithLp.toLp 2 (fun j => (a i j : ℝ))
  have haR : Injective aR := by
    intro i j hij
    apply ha
    funext k
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) hij
    change (a i k : ℝ) = (a j k : ℝ) at h
    exact_mod_cast h
  have hqR : ∀ i, qR i ≠ 0 := fun i h => hq i (Int.cast_eq_zero.mp h)
  exact TetrahedralDistance.transfer qR aR haR hqR S (fun x hx =>
    let hm := hS x hx
    ⟨hm.1.1, hm.1.2, hm.2⟩)
