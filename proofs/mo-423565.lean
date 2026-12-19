import OMAStatements.S_mo_423565
import Mathlib

open scoped Manifold ContDiff Topology
open Set Filter

namespace OMA_Helpers

section Action

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G]
  [MulAction G ℝ] [smoothSMul : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G ℝ]

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
lemma smooth_orbit (x : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun g : G => g • x) :=
  contMDiff_id.smul contMDiff_const

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
include smoothSMul in
lemma smooth_act (g : G) : ContDiff ℝ ∞ (fun x : ℝ => g • x) :=
  (contMDiff_const.smul (I := 𝓘(ℝ, E)) contMDiff_id).contDiff

noncomputable def fields : E →ₗ[ℝ] (ℝ → ℝ) where
  toFun v x := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun g : G => g • x) 1 v
  map_add' u v := funext fun _ => map_add _ u v
  map_smul' c v := funext fun _ => map_smul _ c v

omit [LieGroup 𝓘(ℝ, E) ∞ G] smoothSMul in
lemma fields_apply (v : E) (x : ℝ) :
    fields (E := E) (G := G) v x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun g : G => g • x) 1 v := rfl

include smoothSMul in
lemma conjugate_field (g : G) (v : E) :
    ∃ w : E, ∀ x : ℝ, fields (E := E) (G := G) w x =
      deriv (fun y : ℝ => g • y) (g⁻¹ • x) * fields (E := E) (G := G) v (g⁻¹ • x) := by
  let c : G → G := fun a => g * a * g⁻¹
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hc1 : c 1 = 1 := by simp [c]
  refine ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c 1 v, fun x => ?_⟩
  have ha := (smooth_orbit (E := E) (G := G) x).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hb := (smooth_orbit (E := E) (G := G) (g⁻¹ • x)).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd := (smooth_act (E := E) g).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h₁ := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) (1 : G)
    (ha (c 1)) (hc.mdifferentiable (by simp) 1)
  have h₂ := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) (1 : G)
    ((hd ((1 : G) • (g⁻¹ • x))).mdifferentiableAt) (hb 1)
  have he : (fun a : G => a • x) ∘ c =
      (fun z : ℝ => g • z) ∘ (fun a : G => a • (g⁻¹ • x)) := by
    funext a
    simp [c, mul_smul]
  rw [he, h₂] at h₁
  rw [hc1, one_smul, mfderiv_eq_fderiv] at h₁
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) h₁
  have hv' := hv.symm
  change fields (E := E) (G := G) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c 1 v) x =
    fderiv ℝ (fun y : ℝ => g • y) (g⁻¹ • x) (fields (E := E) (G := G) v (g⁻¹ • x)) at hv'
  rwa [fderiv_eq_deriv_mul] at hv'

include smoothSMul in
lemma orbit_chart_deriv (g : G) (z : E) (hz : z ∈ (chartAt E g).target) (x : ℝ) :
    fderiv ℝ (fun t : E => (chartAt E g).symm t • x) z =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun a : G => a • x) ((chartAt E g).symm z)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E g).symm z) := by
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E g).symm z :=
    (contMDiffOn_chart_symm z hz).contMDiffAt ((chartAt E g).open_target.mem_nhds hz)
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp z
    ((smooth_orbit (E := E) (G := G) x).mdifferentiable (by simp) _)
    (hchart.mdifferentiableAt (by simp))

include smoothSMul in
lemma continuous_field (v : E) : Continuous (fields (E := E) (G := G) v) := by
  let e := chartAt E (1 : G)
  let z := e 1
  have hz : z ∈ e.target := e.map_source (mem_chart_source E (1 : G))
  have he : e.symm z = 1 := e.left_inv (mem_chart_source E (1 : G))
  let F : E × ℝ → ℝ := fun p => e.symm p.1 • p.2
  have hcoord : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e 1) = ContinuousLinearMap.id ℝ E := by
    have hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm z :=
      (contMDiffOn_chart_symm z hz).contMDiffAt (e.open_target.mem_nhds hz)
    have hh' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e 1 :=
      (contMDiffOn_chart 1 (mem_chart_source E (1 : G))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source E (1 : G)))
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
      (1 : G) (hh.mdifferentiableAt (by simp)) (hh'.mdifferentiableAt (by simp))
    have heq : (e.symm ∘ e) =ᶠ[𝓝 (1 : G)] id := by
      filter_upwards [e.open_source.mem_nhds (mem_chart_source E (1 : G))] with a ha
      exact e.left_inv ha
    exact hcomp.symm.trans ((heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))).trans mfderiv_id)
  let u : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e 1 v
  have hu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z u = v := by
    exact congrArg (fun L : E →L[ℝ] E => L v) hcoord
  have hF (x : ℝ) : ContDiffAt ℝ ∞ F (z, x) := by
    apply ContMDiffAt.contDiffAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm z :=
      (contMDiffOn_chart_symm z hz).contMDiffAt (e.open_target.mem_nhds hz)
    exact (hchart.comp (z, x) contMDiffAt_fst).smul contMDiffAt_snd
  have hx (x : ℝ) : fields (E := E) (G := G) v x = fderiv ℝ F (z, x) (u, 0) := by
    have h := (hF x).differentiableAt (by simp)
    let L : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
    have hi : HasFDerivAt (fun t : E => (t, x)) L z := by
      exact (hasFDerivAt_id z).prodMk (hasFDerivAt_const x z)
    have hchain := (h.hasFDerivAt.comp z hi).fderiv
    change fderiv ℝ (fun t : E => e.symm t • x) z = (fderiv ℝ F (z, x)).comp L at hchain
    rw [orbit_chart_deriv (G := G) (1 : G) z hz x, he] at hchain
    have hvalue := congrArg (fun D : E →L[ℝ] ℝ => D u) hchain
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun a : G => a • x) 1
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z u) = _ at hvalue
    rw [hu] at hvalue
    exact hvalue
  rw [show fields (E := E) (G := G) v = fun x => fderiv ℝ F (z, x) (u, 0) from funext hx]
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := ((hF x).fderiv_right (m := 0) (by simp)).continuousAt
  exact (h.comp (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const

include smoothSMul in
lemma exists_nonzero_field [SecondCountableTopology G]
    (hs : Function.Surjective (fun a : G => a • (0 : ℝ))) :
    ∃ (v : E) (x : ℝ), fields (E := E) (G := G) v x ≠ 0 := by
  by_contra! h
  have hd (g : G) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun a : G => a • (0 : ℝ)) g = 0 := by
    let r : G → G := fun a => a * g⁻¹
    let x : ℝ := g • 0
    have hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ r := contMDiff_id.mul contMDiff_const
    have he : (fun a : G => a • (0 : ℝ)) = (fun a : G => a • x) ∘ r := by
      funext a
      simp [r, x, mul_smul]
    rw [he, mfderiv_comp g
      ((smooth_orbit (E := E) (G := G) x).mdifferentiable (by simp) _)
      (hr.mdifferentiable (by simp) g)]
    have hr1 : r g = 1 := by simp [r]
    rw [hr1]
    ext v
    exact h _ _
  let U (x : ℝ) : Set G := {a | a • (0 : ℝ) = x}
  have hU (x : ℝ) : IsOpen (U x) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    let e := chartAt E g
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp e.open_target (e g)
      (e.map_source (mem_chart_source E g))
    let F : E → ℝ := fun z => e.symm z • (0 : ℝ)
    have hdiff (z : E) (hz : z ∈ Metric.ball (e g) ε) : DifferentiableAt ℝ F z := by
      apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
      apply ContMDiffAt.contDiffAt
      exact ((smooth_orbit (E := E) (G := G) 0).contMDiffAt.comp z
        ((contMDiffOn_chart_symm z (hb hz)).contMDiffAt (e.open_target.mem_nhds (hb hz))))
    have hz0 : e g ∈ Metric.ball (e g) ε := Metric.mem_ball_self hε
    have hf (z : E) (hz : z ∈ Metric.ball (e g) ε) : F z = F (e g) := by
      refine (convex_ball (e g) ε).is_const_of_fderivWithin_eq_zero
        (fun y hy => (hdiff y hy).differentiableWithinAt) (fun y hy => ?_) hz hz0
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, orbit_chart_deriv g y (hb hy) 0, hd]
      exact ContinuousLinearMap.zero_comp _
    filter_upwards [e.open_source.mem_nhds (mem_chart_source E g),
      (e.continuousAt (mem_chart_source E g)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds hz0)] with a ha hab
    have heq := hf (e a) hab
    dsimp [F] at heq
    rwa [e.left_inv ha, e.left_inv (mem_chart_source E g), hg] at heq
  have hp : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun a hi hj => hij (hi.symm.trans hj)
  have hc : Countable ℝ :=
    hp.countable_of_isOpen_disjoint hU (fun x => hs x)
  exact not_countable hc

noncomputable def affineFormula (c b : ℝ) (hc : c ≠ 0) : ℝ ≃ᵃ[ℝ] ℝ := by
  let f : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap b (c + b)
  have hf (x : ℝ) : f x = c * x + b := by
    simp [f, AffineMap.lineMap_apply, smul_eq_mul, mul_comm]
  apply AffineEquiv.ofBijective (φ := f)
  constructor
  · intro x y he
    rw [hf, hf] at he
    exact mul_left_cancel₀ hc (by linarith)
  · intro y
    refine ⟨(y - b) / c, ?_⟩
    rw [hf, mul_comm c, div_mul_cancel₀ _ hc]
    ring

lemma affineFormula_apply (c b : ℝ) (hc : c ≠ 0) (x : ℝ) :
    affineFormula c b hc x = c * x + b := by
  change (AffineMap.lineMap b (c + b)) x = c * x + b
  simp [AffineMap.lineMap_apply, smul_eq_mul, mul_comm]

omit [TopologicalSpace G] in
lemma affine_lift (c b : ℝ) (hc : c ≠ 0)
    (h : Set.range (fun f : ℝ ≃ᵃ[ℝ] ℝ => f.toEquiv) ⊆
      Set.range (MulAction.toPermHom G ℝ)) :
    ∃ a : G, ∀ x : ℝ, a • x = c * x + b := by
  obtain ⟨a, ha⟩ := h (Set.mem_range_self (affineFormula c b hc))
  refine ⟨a, fun x => ?_⟩
  have hx := congrArg (fun e : Equiv.Perm ℝ => e x) ha
  exact hx.trans (affineFormula_apply c b hc x)

include smoothSMul in
lemma affine_invariant
    (h : Set.range (fun f : ℝ ≃ᵃ[ℝ] ℝ => f.toEquiv) ⊆
      Set.range (MulAction.toPermHom G ℝ)) {c b : ℝ} (hc : c ≠ 0)
    {f : ℝ → ℝ} (hf : f ∈ (fields (E := E) (G := G)).range) :
    (fun x => f (c * x + b)) ∈ (fields (E := E) (G := G)).range := by
  obtain ⟨a, ha⟩ := affine_lift c b hc h
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨w, hw⟩ := conjugate_field a⁻¹ v
  have ha' (x : ℝ) : a⁻¹ • x = c⁻¹ * (x - b) := by
    have he := ha (a⁻¹ • x)
    rw [smul_inv_smul] at he
    field_simp
    linarith
  have hda (x : ℝ) : deriv (fun y : ℝ => a⁻¹ • y) x = c⁻¹ := by
    rw [show (fun y : ℝ => a⁻¹ • y) = (fun y => c⁻¹ * (y - b)) from funext ha']
    exact (((hasDerivAt_id x).sub_const b).const_mul c⁻¹).deriv.trans (by simp)
  refine ⟨c • w, funext fun x => ?_⟩
  rw [map_smul]
  change c * fields (E := E) (G := G) w x = _
  rw [hw, inv_inv, hda, ha, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

end Action

section PolynomialFields

open Polynomial

lemma constant_mem {V : Submodule ℝ (ℝ → ℝ)}
    (hclosed : IsClosed (V : Set (ℝ → ℝ)))
    (haff : ∀ {f : ℝ → ℝ}, f ∈ V → ∀ {c b : ℝ}, c ≠ 0 → (fun x => f (c * x + b)) ∈ V)
    {f : ℝ → ℝ} (hf : f ∈ V) (b : ℝ) (hb : ContinuousAt f b) :
    (fun _ : ℝ => f b) ∈ V := by
  apply hclosed.mem_of_tendsto
    (f := fun c : ℝ => fun x : ℝ => f (c * x + b)) (b := 𝓝[≠] (0 : ℝ))
  · rw [tendsto_pi_nhds]
    intro x
    have hc : ContinuousAt (fun c : ℝ => c * x + b) 0 := by fun_prop
    have ht : Tendsto (fun c : ℝ => c * x + b) (𝓝 (0 : ℝ)) (𝓝 b) := by
      change Tendsto _ _ (𝓝 ((0 : ℝ) * x + b)) at hc
      simpa using hc
    exact (hb.tendsto.comp ht).mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
    exact haff hf ht

lemma pointwise_deriv_mem {V : Submodule ℝ (ℝ → ℝ)}
    (hclosed : IsClosed (V : Set (ℝ → ℝ)))
    {F : ℝ → ℝ → ℝ} (hF : ∀ a, F a ∈ V) {a : ℝ} {D : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt (fun t => F t x) (D x) a) : D ∈ V := by
  apply hclosed.mem_of_tendsto (f := fun t => (t - a)⁻¹ • (F t - F a))
    (b := 𝓝[≠] a)
  · rw [tendsto_pi_nhds]
    intro x
    simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, slope_fun_def_field, div_eq_mul_inv,
      mul_comm] using (hD x).tendsto_slope
  · exact Eventually.of_forall fun t => V.smul_mem _ (V.sub_mem (hF t) (hF a))

lemma smooth_iterate_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hd : ContDiff ℝ ((∞ : ℕ∞ω) + 1) (iteratedDeriv n f) := by simpa using ih
    exact hd.deriv'

lemma monomial_mem {V : Submodule ℝ (ℝ → ℝ)}
    (hclosed : IsClosed (V : Set (ℝ → ℝ)))
    (haff : ∀ {f : ℝ → ℝ}, f ∈ V → ∀ {c b : ℝ}, c ≠ 0 → (fun x => f (c * x + b)) ∈ V)
    {f : ℝ → ℝ} (hf : f ∈ V) (hs : ContDiff ℝ ∞ f) (b : ℝ) (n : ℕ)
    (hn : iteratedDeriv n f b ≠ 0) : (fun x => x ^ n) ∈ V := by
  have H (k : ℕ) (a : ℝ) : (fun x : ℝ => x ^ k * iteratedDeriv k f (a * x + b)) ∈ V := by
    induction k generalizing a with
    | zero =>
      simp only [pow_zero, one_mul, iteratedDeriv_zero]
      by_cases ha : a = 0
      · simpa [ha] using constant_mem hclosed haff hf b hs.continuous.continuousAt
      · exact haff hf ha
    | succ k ih =>
      apply pointwise_deriv_mem hclosed ih
      intro x
      have h := (smooth_iterate_deriv hs k).differentiable (by simp) (a * x + b)
      have hlin := ((hasDerivAt_id a).mul_const x).add_const b
      have hchain := (h.hasDerivAt.comp a hlin).const_mul (x ^ k)
      simpa [iteratedDeriv_succ, pow_succ, mul_assoc, mul_comm, mul_left_comm, Function.comp_def]
        using hchain
  have hh := V.smul_mem (iteratedDeriv n f b)⁻¹ (H n 0)
  convert hh using 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, zero_mul, zero_add]
  rw [← mul_left_comm, inv_mul_cancel₀ hn, mul_one]

lemma powers_independent (m : ℕ) :
    LinearIndependent ℝ (fun i : Fin m => (fun x : ℝ => x ^ (i : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he : (∑ j : Fin m, C (c j) * X ^ (j : ℕ)) = (0 : ℝ[X]) := by
    apply Polynomial.zero_of_eval_zero
    intro x
    have hx := congrArg (fun f : ℝ → ℝ => f x) hc
    simpa [Finset.sum_apply, eval_finsetSum] using hx
  have hi := congrArg (fun p : ℝ[X] => p.coeff (i : ℕ)) he
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using hi

lemma exists_primitive (p : ℝ[X]) : ∃ q : ℝ[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by simp [hP, hQ]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / ((n : ℝ) + 1)), ?_⟩
    rw [derivative_monomial]
    simp [show (n : ℝ) + 1 ≠ 0 by positivity]

lemma polynomial_of_iterated_zero (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : iteratedDeriv n f = 0) : ∃ p : ℝ[X], ∀ x : ℝ, p.eval x = f x := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_zero] at hz
    exact ⟨0, by simp [hz]⟩
  | succ n ih =>
    rw [iteratedDeriv_succ'] at hz
    have hd' : ContDiff ℝ ((∞ : ℕ∞ω) + 1) f := by simpa using hf
    obtain ⟨p, hp⟩ := ih hd'.deriv' hz
    obtain ⟨q, hq⟩ := exists_primitive p
    have hd (x : ℝ) : HasDerivAt (fun x => f x - q.eval x) 0 x := by
      have hh := ((hf.differentiable (by simp) x).hasDerivAt).sub (q.hasDerivAt x)
      rwa [hq, hp, sub_self] at hh
    have hc (x : ℝ) := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) x 0
    exact ⟨q + C (f 0 - q.eval 0), fun x => by
      rw [eval_add, eval_C]
      linarith [hc x]⟩

lemma polynomial_of_mem {V : Submodule ℝ (ℝ → ℝ)} [FiniteDimensional ℝ V]
    (haff : ∀ {f : ℝ → ℝ}, f ∈ V → ∀ {c b : ℝ}, c ≠ 0 → (fun x => f (c * x + b)) ∈ V)
    {f : ℝ → ℝ} (hf : f ∈ V) (hs : ContDiff ℝ ∞ f) :
    ∃ p : ℝ[X], ∀ x : ℝ, p.eval x = f x := by
  let m := Module.finrank ℝ V
  apply polynomial_of_iterated_zero m hs
  by_contra hn
  have hh (k : ℕ) (hk : k ≤ m) : iteratedDeriv k f ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    have hz (t : ℕ) : iteratedDeriv (k + t) f = 0 := by
      induction t with
      | zero => simpa
      | succ t ih => rw [← Nat.add_assoc, iteratedDeriv_succ, ih, deriv_zero]
    exact hn (hj ▸ hz j)
  have hm (i : Fin (m + 1)) : (fun x : ℝ => x ^ (i : ℕ)) ∈ V := by
    have hne := hh i (Nat.le_of_lt_succ i.isLt)
    obtain ⟨b, hb⟩ : ∃ b, iteratedDeriv (i : ℕ) f b ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    exact monomial_mem V.closed_of_finiteDimensional haff hf hs b i hb
  let w (i : Fin (m + 1)) : V := ⟨_, hm i⟩
  have hw : LinearIndependent ℝ w :=
    (powers_independent (m + 1)).of_comp V.subtype
  have hcard := hw.fintype_card_le_finrank
  simp [m] at hcard

end PolynomialFields

section GlobalAction

open Polynomial Asymptotics

lemma degree_le_one_of_inverse {f h : ℝ → ℝ} (hf : Continuous f)
    (hh : Differentiable ℝ h) (hinv : Function.LeftInverse f h)
    (p : ℝ[X]) (hp : ∀ x : ℝ, deriv h x * p.eval x = 1) :
    p.natDegree ≤ 1 := by
  by_contra! hdeg
  have hp0 (x : ℝ) : p.eval x ≠ 0 := by
    intro he
    simpa [he] using hp x
  have hne : p ≠ 0 := by
    intro he
    exact hp0 0 (by simp [he])
  have hd : (X ^ 2 : ℝ[X]).degree ≤ p.degree := by
    rw [degree_X_pow, degree_eq_natDegree hne]
    exact WithBot.coe_le_coe.mpr (show 2 ≤ p.natDegree from hdeg)
  obtain ⟨C, hC⟩ := (isBigO_atTop_of_degree_le (X ^ 2) p hd).bound
  obtain ⟨b, hb⟩ := eventually_atTop.mp hC
  let B := max b (1 : ℝ)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (x : ℝ) (hx : B ≤ x) : |x| ^ 2 ≤ C * |p.eval x| := by
    simpa [Real.norm_eq_abs, abs_pow] using hb x ((le_max_left b 1).trans hx)
  let H : ℝ → ℝ := fun t => h t⁻¹
  let H' : ℝ → ℝ := fun t => deriv h t⁻¹ * (-(t ^ 2)⁻¹)
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt H (H' t) t :=
    (hh t⁻¹).hasDerivAt.comp t (hasDerivAt_inv ht.ne')
  have hest (t : ℝ) (ht : 0 < t) (ht' : t ≤ B⁻¹) : ‖H' t‖ ≤ C := by
    have hmul : |deriv h t⁻¹| * |p.eval t⁻¹| = 1 := by
      rw [← abs_mul, hp, abs_one]
    calc
      ‖H' t‖ = |deriv h t⁻¹| * |t⁻¹| ^ 2 := by
        simp [H', Real.norm_eq_abs, inv_pow]
      _ ≤ |deriv h t⁻¹| * (C * |p.eval t⁻¹|) :=
        mul_le_mul_of_nonneg_left (hbound _ ((le_inv_comm₀ hB ht).mpr ht')) (abs_nonneg _)
      _ = C := by rw [mul_left_comm, hmul, mul_one]
  let M := |h B| + |C| * B⁻¹
  have htail (x : ℝ) (hx : B ≤ x) : |h x| ≤ M := by
    have hx0 : 0 < x := hB.trans_le hx
    have hi : x⁻¹ ≤ B⁻¹ := inv_anti₀ hB hx
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := x⁻¹) (b := B⁻¹) (f := H) (f' := H')
      (fun t ht => (hder t ((inv_pos.mpr hx0).trans_le ht.1)).hasDerivWithinAt)
      (fun t ht => hest t ((inv_pos.mpr hx0).trans_le ht.1) ht.2.le)
      B⁻¹ ⟨hi, le_rfl⟩
    have hdist : |h B - h x| ≤ C * (B⁻¹ - x⁻¹) := by
      simpa [H, Real.norm_eq_abs] using hmv
    have hmul : C * (B⁻¹ - x⁻¹) ≤ |C| * B⁻¹ := by
      gcongr
      · exact le_abs_self C
      · exact sub_le_self _ (inv_pos.mpr hx0).le
    calc
      |h x| = |h B - (h B - h x)| := by rw [sub_sub_cancel]
      _ ≤ |h B| + |h B - h x| := abs_sub _ _
      _ ≤ M := by
        exact add_le_add_right (hdist.trans hmul) _
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -M) (b := M)).bddAbove_image hf.continuousOn
  let x := max B (L + 1)
  have hx : h x ∈ Icc (-M) M := abs_le.mp (htail x (le_max_left _ _))
  have hle : x ≤ L := by
    have hfx : f (h x) ∈ f '' Icc (-M) M := ⟨h x, hx, rfl⟩
    simpa [hinv x] using hL hfx
  linarith [le_max_right B (L + 1)]

lemma affine_of_polynomial_push {f h : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (hfh : Function.LeftInverse f h)
    (hhf : Function.LeftInverse h f)
    (p : ℝ[X]) (hp : ∀ x : ℝ, p.eval x = deriv f (h x)) :
    ∃ c b : ℝ, c ≠ 0 ∧ ∀ x : ℝ, f x = c * x + b := by
  have hd (x : ℝ) : deriv h x * p.eval x = 1 := by
    have hchain := ((hf (h x)).hasDerivAt.comp x (hh x).hasDerivAt).deriv
    have heq : f ∘ h = id := funext hfh
    rw [heq, deriv_id, ← hp, mul_comm] at hchain
    exact hchain.symm
  have hne (x : ℝ) : p.eval x ≠ 0 := by
    intro he
    simpa [he] using hd x
  obtain ⟨c, b, he⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (degree_le_one_of_inverse hf.continuous hh hfh p hd)
  have hc : c = 0 := by
    by_contra h
    apply hne (-b / c)
    rw [he, eval_add, eval_mul, eval_C, eval_C, eval_X, mul_comm c, div_mul_cancel₀ _ h]
    ring
  have hb (x : ℝ) : deriv f x = b := by
    have heval := hp (f x)
    simpa [he, hc, hhf x] using heval.symm
  have hconst (x : ℝ) : HasDerivAt (fun y => f y - b * y) 0 x := by
    change HasDerivAt (f - fun y => b * y) 0 x
    simpa [hb x] using (hf x).hasDerivAt.sub ((hasDerivAt_id x).const_mul b)
  refine ⟨b, f 0, fun h => hne 0 (by simp [he, hc, h]), fun x => ?_⟩
  have hx := is_const_of_deriv_eq_zero (fun y => (hconst y).differentiableAt)
    (fun y => (hconst y).deriv) x 0
  linarith

end GlobalAction

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423565.main) := by
  classical
  rintro ⟨n, G, hG, htop, hcharts, hact, ht2, hcount, _, hlie, hsmooth, _, hproper⟩
  let E := Fin n → ℝ
  let V := (fields (E := E) (G := G)).range
  have hsub := hproper.subset
  have haff {f : ℝ → ℝ} (hf : f ∈ V) {c b : ℝ} (hc : c ≠ 0) :
      (fun x => f (c * x + b)) ∈ V := affine_invariant hsub hc hf
  have hsurj : Function.Surjective (fun a : G => a • (0 : ℝ)) := by
    intro x
    obtain ⟨a, ha⟩ := affine_lift 1 x one_ne_zero hsub
    exact ⟨a, by simpa using ha 0⟩
  obtain ⟨v, x, hx⟩ := exists_nonzero_field (E := E) (G := G) hsurj
  have hconst := constant_mem V.closed_of_finiteDimensional haff
    (LinearMap.mem_range_self (fields (E := E) (G := G)) v) x
    (continuous_field (G := G) v).continuousAt
  have h1 : (fun _ : ℝ => (1 : ℝ)) ∈ V := by
    have hh := V.smul_mem ((fields (E := E) (G := G) v x)⁻¹) hconst
    simpa [Pi.smul_def, smul_eq_mul, inv_mul_cancel₀ hx] using hh
  apply hproper.not_ge
  rintro _ ⟨g, rfl⟩
  let f : ℝ → ℝ := fun y => g • y
  let h : ℝ → ℝ := fun y => g⁻¹ • y
  have hf : ContDiff ℝ ∞ f := smooth_act (E := E) g
  have hg : ContDiff ℝ ∞ h := smooth_act (E := E) g⁻¹
  have hfh : Function.LeftInverse f h := smul_inv_smul g
  have hhf : Function.LeftInverse h f := inv_smul_smul g
  obtain ⟨u, hu⟩ := h1
  obtain ⟨w, hw⟩ := conjugate_field g u
  have hp : (fun y => deriv f (h y)) ∈ V := by
    refine ⟨w, funext fun y => ?_⟩
    rw [hw, show fields (E := E) (G := G) u (g⁻¹ • y) = 1 from congrFun hu _, mul_one]
  have hderiv : ContDiff ℝ ((∞ : ℕ∞ω) + 1) f := by simpa using hf
  obtain ⟨p, hp⟩ := polynomial_of_mem haff hp (hderiv.deriv'.comp hg)
  obtain ⟨c, b, hc, he⟩ := affine_of_polynomial_push (hf.differentiable (by simp))
    (hg.differentiable (by simp)) hfh hhf p hp
  refine ⟨affineFormula c b hc, ?_⟩
  ext y
  exact (affineFormula_apply c b hc y).trans (he y).symm
