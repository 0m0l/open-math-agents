import OMAStatements.S_mo_491639
import Mathlib

namespace OMA_H_S
open OMA.S_mo_491639 Metric Set
open scoped Topology InnerProductSpace

noncomputable def C (n : ℕ) : Cn n →L[ℝ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := conjVec
      map_add' := fun a b => by ext j; simp [conjVec]
      map_smul' := fun c a => by ext j; simp [conjVec] }

variable {n : ℕ}

lemma C_eq (z : Cn n) : conjVec z = C n z := rfl
lemma C_apply (z : Cn n) (j) : C n z j = starRingEnd ℂ (z j) := rfl
lemma C_C (z : Cn n) : C n (C n z) = z := by ext j; simp [C_apply]
lemma C_smul (c : ℂ) (z : Cn n) : C n (c • z) = starRingEnd ℂ c • C n z := by
  ext j; simp [C_apply]
lemma C_norm (z : Cn n) : ‖C n z‖ = ‖z‖ := by
  simp [EuclideanSpace.norm_eq, C_apply]
lemma cdot_eq (a b : Cn n) : cdot a b = ⟪C n a, b⟫_ℂ := by
  simp [cdot, PiLp.inner_apply, C_apply, mul_comm]
lemma F_eq (z w ζ : Cn n) : cdot (z - ζ) (w - conjVec ζ) = ⟪C n z - C n ζ, w - C n ζ⟫_ℂ := by
  rw [cdot_eq, map_sub, C_eq]
lemma mem_ball1 (z : Cn n) : z ∈ unitBall n ↔ ‖z‖ < 1 := by simp [unitBall]

lemma re_ge (x y : Cn n) : -(‖x‖ * ‖y‖) ≤ (⟪x, y⟫_ℂ).re ∧ (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ := by
  have := (Complex.abs_re_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)
  exact abs_le.1 this

lemma re_self (x : Cn n) : (⟪x, x⟫_ℂ).re = ‖x‖^2 := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa using this

lemma far (x y a : Cn n) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (ha : 3 ≤ ‖a‖) :
    0 < (⟪x - a, y - a⟫_ℂ).re := by
  simp only [inner_sub_left, inner_sub_right, Complex.sub_re, re_self]
  have h1 := (re_ge x y).1
  have h2 := (re_ge x a).2
  have h3 := (re_ge a y).2
  have h4 : ‖x‖ * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have h5 : ‖x‖ * ‖a‖ ≤ ‖a‖ := by nlinarith [norm_nonneg a]
  have h6 : ‖a‖ * ‖y‖ ≤ ‖a‖ := by nlinarith [norm_nonneg a]
  nlinarith

lemma U_open : IsOpen (domainU n) := by
  have hS : IsCompact (closedBall (0 : Cn n) 3 \ ball 0 1) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have hF : Continuous (fun x : (Cn n × Cn n) × Cn n =>
      (⟪C n x.1.1 - C n x.2, x.1.2 - C n x.2⟫_ℂ).re) := by fun_prop
  have : domainU n = (unitBall n ×ˢ unitBall n) ∩
      {p | ∀ ζ ∈ closedBall (0 : Cn n) 3 \ ball 0 1,
        0 < (⟪C n p.1 - C n ζ, p.2 - C n ζ⟫_ℂ).re} := by
    ext p
    simp only [domainU, mem_setOf_eq, mem_inter_iff, mem_prod, F_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun ζ hζ => h3 ζ hζ.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun ζ hζ => ?_⟩
      by_cases h : ζ ∈ closedBall (0 : Cn n) 3
      · exact h3 ζ ⟨h, hζ⟩
      · rw [mem_closedBall_zero_iff, not_le] at h
        exact far _ _ _ (by rw [C_norm]; exact (mem_ball1 _).1 h1) ((mem_ball1 _).1 h2)
          (by rw [C_norm]; exact h.le)
  rw [this]
  refine (isOpen_ball.prod isOpen_ball).inter ?_
  rw [isOpen_iff_mem_nhds]
  intro p hp
  refine hS.eventually_forall_of_forall_eventually (fun ζ hζ => ?_)
  exact (isOpen_lt continuous_const hF).mem_nhds (hp ζ hζ)

lemma lie {X A B Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : A ≃ₗᵢ[ℝ] B) (f : X → A) (x : X) (hf : DifferentiableAt ℝ f x) (i : Y →L[ℝ] X)
    (h : (fderiv ℝ f x).comp i = 0) : (fderiv ℝ (L ∘ f) x).comp i = 0 := by
  have := (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp x hf.hasFDerivAt
  have e : fderiv ℝ (L ∘ f) x
      = L.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ f x) := this.fderiv
  rw [e, ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_zero]

lemma step {E Z G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G]
    (F : E × Z → G) (W : Set (E × Z)) (hW : IsOpen W) (p : E) (hF : ContDiffOn ℝ ⊤ F W)
    (h0 : ∀ ζ, (p, ζ) ∈ W → F (p, ζ) = 0)
    (h1 : ∀ ζ, (p, ζ) ∈ W → (fderiv ℝ F (p, ζ)).comp (.inl ℝ E Z) = 0) (k : ℕ) :
    let Ψ := fun x : E × Z => iteratedFDeriv ℝ k (fun ζ => F (x.1, ζ)) x.2
    ContDiffOn ℝ ⊤ Ψ W ∧ (∀ ζ, (p, ζ) ∈ W → Ψ (p, ζ) = 0) ∧
      (∀ ζ, (p, ζ) ∈ W → (fderiv ℝ Ψ (p, ζ)).comp (.inl ℝ E Z) = 0) := by
  induction k with
  | zero =>
    intro Ψ
    let L := (continuousMultilinearCurryFin0 ℝ Z G).symm
    have e : Ψ = L ∘ F := by
      funext x
      simp only [Ψ, iteratedFDeriv_zero_eq_comp]
      rfl
    rw [e]
    refine ⟨L.toContinuousLinearEquiv.contDiff.comp_contDiffOn hF, ?_, ?_⟩
    · intro ζ h; simp [h0 ζ h]
    · intro ζ h
      exact lie L F _ ((hF.contDiffAt (hW.mem_nhds h)).differentiableAt (by simp)) _ (h1 ζ h)
  | succ k ih =>
    intro Ψ
    obtain ⟨hc, z0, z1⟩ := ih
    set Φ := fun x : E × Z => iteratedFDeriv ℝ k (fun ζ => F (x.1, ζ)) x.2 with hΦ
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Z) G).symm
    let D : E × Z → (Z →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Z) G) :=
      fun x => (fderiv ℝ Φ x).comp (.inr ℝ E Z)
    have hd : ∀ x ∈ W, DifferentiableAt ℝ Φ x := fun x hx =>
      (hc.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have e : EqOn Ψ (L ∘ D) W := by
      intro x hx
      have h2 : HasFDerivAt (fun ζ => Φ (x.1, ζ)) (D x) x.2 :=
        by
          have a : HasFDerivAt Φ (fderiv ℝ Φ x) (x.1, x.2) := (hd x hx).hasFDerivAt
          exact a.comp x.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2)
      simp only [Ψ, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      show L (fderiv ℝ (fun ζ => Φ (x.1, ζ)) x.2) = L (D x)
      rw [h2.fderiv]
    have hDc : ContDiffOn ℝ ⊤ D W :=
      (hc.fderiv_of_isOpen hW (by simp)).clm_comp contDiffOn_const
    have hO : IsOpen {ζ : Z | (p, ζ) ∈ W} := hW.preimage (by fun_prop)
    have D0 : ∀ ζ, (p, ζ) ∈ W → D (p, ζ) = 0 := by
      intro ζ h
      have h2 : HasFDerivAt (fun ζ => Φ (p, ζ)) (D (p, ζ)) ζ :=
        (hd _ h).hasFDerivAt.comp ζ (hasFDerivAt_prodMk_right (𝕜 := ℝ) p ζ)
      have h3 : HasFDerivAt (fun ζ => Φ (p, ζ))
          (0 : Z →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Z) G) ζ :=
        (hasFDerivAt_const 0 ζ).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hO.mem_nhds h) (fun y hy => z0 y hy))
      exact h2.unique h3
    refine ⟨(L.toContinuousLinearEquiv.contDiff.comp_contDiffOn hDc).congr (fun x hx => e hx), ?_, ?_⟩
    · intro ζ h
      rw [e h, Function.comp_apply, D0 ζ h]; exact L.toContinuousLinearEquiv.map_zero
    · intro ζ h
      have ev : Ψ =ᶠ[𝓝 (p, ζ)] (L ∘ D) := Filter.eventuallyEq_of_mem (hW.mem_nhds h) e
      rw [ev.fderiv_eq]
      refine lie L D _ ((hDc.contDiffAt (hW.mem_nhds h)).differentiableAt (by simp)) (.inl ℝ E Z) ?_
      have key : (fderiv ℝ D (p, ζ)).comp (.inl ℝ E Z) = 0 := by
        have hcat : ContDiffAt ℝ ⊤ Φ (p, ζ) := hc.contDiffAt (hW.mem_nhds h)
        have hdd : DifferentiableAt ℝ (fderiv ℝ Φ) (p, ζ) :=
          (hcat.fderiv_right (m := ⊤) (by simp)).differentiableAt (by simp)
        have hsym : IsSymmSndFDerivAt ℝ Φ (p, ζ) := hcat.isSymmSndFDerivAt (by simp)
        have hD := hdd.hasFDerivAt.clm_comp
          (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E Z) (p, ζ))
        rw [show D = fun y => (fderiv ℝ Φ y).comp (ContinuousLinearMap.inr ℝ E Z) from rfl,
          hD.fderiv]
        refine ContinuousLinearMap.ext (fun a => ContinuousLinearMap.ext (fun v => ?_))
        simp only [ContinuousLinearMap.comp_zero, zero_add]
        show fderiv ℝ (fderiv ℝ Φ) (p, ζ) (a, 0) (0, v) = 0
        rw [hsym.eq]
        have b1 := hdd.hasFDerivAt.clm_apply (hasFDerivAt_const ((a, 0) : E × Z) (p, ζ))
        have h4 := b1.comp ζ (hasFDerivAt_prodMk_right (𝕜 := ℝ) p ζ)
        have h5 : HasFDerivAt (fun y => fderiv ℝ Φ (p, y) (a, 0))
            (0 : Z →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Z) G) ζ := by
          refine (hasFDerivAt_const 0 ζ).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hO.mem_nhds h) (fun y hy => ?_))
          have := congrArg (fun T => T a) (z1 y hy)
          simpa using this
        have := congrArg (fun T => T v) (h4.unique h5)
        simpa using this
      exact key

lemma quad {E Z G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ψ : E × Z → G) (W : Set (E × Z)) (hW : IsOpen W) (p : E) (r : ℝ) (hr : 0 ≤ r)
    (K : Set Z) (hK : IsCompact K) (hsub : closedBall p r ×ˢ K ⊆ W)
    (hF : ContDiffOn ℝ ⊤ Ψ W)
    (h0 : ∀ ζ, (p, ζ) ∈ W → Ψ (p, ζ) = 0)
    (h1 : ∀ ζ, (p, ζ) ∈ W → (fderiv ℝ Ψ (p, ζ)).comp (.inl ℝ E Z) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ closedBall p r, ∀ ζ ∈ K, ‖Ψ (q, ζ)‖ ≤ M * ‖q - p‖^2 := by
  have hd1 : ContDiffOn ℝ ⊤ (fderiv ℝ Ψ) W := hF.fderiv_of_isOpen hW (by simp)
  have hd2 : ContDiffOn ℝ ⊤ (fderiv ℝ (fderiv ℝ Ψ)) W := hd1.fderiv_of_isOpen hW (by simp)
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ Ψ) x‖) (closedBall p r ×ˢ K) :=
    ContinuousOn.norm (E := (E × Z →L[ℝ] E × Z →L[ℝ] G)) (hd2.continuousOn.mono hsub)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p r).prod hK).exists_bound_of_continuousOn hcont
  refine ⟨max M 0 * ‖ContinuousLinearMap.inl ℝ E Z‖^2, by positivity, fun q hq ζ hζ => ?_⟩
  set i := ContinuousLinearMap.inl ℝ E Z with hi
  have hp : p ∈ closedBall p r := mem_closedBall_self hr
  have hmem : ∀ y ∈ closedBall p r, (y, ζ) ∈ W := fun y hy => hsub ⟨hy, hζ⟩
  set t := ‖q - p‖ with ht
  have htr : closedBall p t ⊆ closedBall p r :=
    closedBall_subset_closedBall (by rw [ht, ← dist_eq_norm]; exact hq)
  have hqt : q ∈ closedBall p t := by simp [ht, dist_eq_norm]
  have hpt : p ∈ closedBall p t := mem_closedBall_self (norm_nonneg _)
  have B1 : ∀ y ∈ closedBall p t, ‖(fderiv ℝ Ψ (y, ζ)).comp i‖ ≤ max M 0 * ‖i‖^2 * t := by
    intro y hy
    have hder : ∀ x ∈ closedBall p t, HasFDerivWithinAt (fun x => (fderiv ℝ Ψ (x, ζ)).comp i)
        (((ContinuousLinearMap.compL ℝ E (E × Z) G).flip i).comp
          ((fderiv ℝ (fderiv ℝ Ψ) (x, ζ)).comp i)) (closedBall p t) x := by
      intro x hx
      have hdd : DifferentiableAt ℝ (fderiv ℝ Ψ) (x, ζ) :=
        (hd1.contDiffAt (hW.mem_nhds (hmem x (htr hx)))).differentiableAt (by simp)
      exact (((ContinuousLinearMap.compL ℝ E (E × Z) G).flip i).hasFDerivAt.comp x
        (hdd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x ζ))).hasFDerivWithinAt
    have := (convex_closedBall p t).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (C := max M 0 * ‖i‖^2) hder (fun x hx => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun a => ?_)
        show ‖(fderiv ℝ (fderiv ℝ Ψ) (x, ζ) (i a)).comp i‖ ≤ _
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h2 : ‖fderiv ℝ (fderiv ℝ Ψ) (x, ζ) (i a)‖ ≤ max M 0 * (‖i‖ * ‖a‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            (((Real.le_norm_self _).trans (hM (x, ζ) ⟨htr hx, hζ⟩)).trans (le_max_left _ _)) (i.le_opNorm a)
            (norm_nonneg _) (le_max_right _ _))
        refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg i)).trans (le_of_eq (by ring))) hpt hy
    rw [h1 ζ (hmem p hp), sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy) (by positivity))
  have := (convex_closedBall p t).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => Ψ (x, ζ)) (f' := fun x => (fderiv ℝ Ψ (x, ζ)).comp i)
    (C := max M 0 * ‖i‖^2 * t) (fun x hx =>
      (((hF.contDiffAt (hW.mem_nhds (hmem x (htr hx)))).differentiableAt
        (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x ζ)).hasFDerivWithinAt) B1 hpt hqt
  rw [h0 ζ (hmem p hp), sub_zero, ← ht] at this
  exact this.trans (le_of_eq (by ring))

lemma part2 (K : Set (Cn n)) (hK : IsCompact K) (hKb : K ⊆ (unitBall n)ᶜ)
    (s : ℕ) (T : (Cn n → ℂ) → ℂ) (hT : IsOrderSCurrentOn n K s T) (j : Fin n)
    (p : Cn n × Cn n) (hp : p ∈ domainU n) :
    ∃ A : (Cn n × Cn n) →L[ℂ] ℂ,
      HasFDerivAt (fun q : Cn n × Cn n => T (fun ζ => kernelCoeff j q.1 q.2 ζ)) A p ∧
      ∀ h, A h = T (fun ζ => fderiv ℂ (fun q : Cn n × Cn n => kernelCoeff j q.1 q.2 ζ) p h) := by
  let E := Cn n × Cn n
  let Gf : E × Cn n → ℂ := fun x => kernelCoeff j x.1.1 x.1.2 x.2
  let den : E × Cn n → ℂ := fun x => cdot (x.1.1 - x.2) (x.1.2 - conjVec x.2)
  have hcoord : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → Cn n),
      ContDiff ℝ ⊤ f → ∀ i, ContDiff ℝ ⊤ (fun x => f x i) := by
    intro X _ _ f hf i
    exact ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) i).restrictScalars ℝ).contDiff.comp hf
  have hconj : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℂ),
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ (fun x => starRingEnd ℂ (f x)) := by
    intro X _ _ f hf
    exact Complex.conjCLE.contDiff.comp hf
  have hden : ContDiff ℝ ⊤ den := by
    simp only [den, cdot, conjVec, PiLp.sub_apply]
    refine ContDiff.sum (fun i _ => ?_)
    exact ((hcoord (fun x : (Cn n × Cn n) × Cn n => x.1.1) (by fun_prop) i).sub
      (hcoord (fun x : (Cn n × Cn n) × Cn n => x.2) (by fun_prop) i)).mul
      ((hcoord (fun x : (Cn n × Cn n) × Cn n => x.1.2) (by fun_prop) i).sub
      (hconj _ (hcoord (fun x : (Cn n × Cn n) × Cn n => x.2) (by fun_prop) i)))
  let W0 : Set (E × Cn n) := {x | den x ≠ 0}
  have hW0 : IsOpen W0 := isOpen_ne.preimage hden.continuous
  have hG : ContDiffOn ℝ ⊤ Gf W0 := by
    have hnum : ContDiff ℝ ⊤ (fun x : (Cn n × Cn n) × Cn n => x.1.2 j - starRingEnd ℂ (x.2 j)) :=
      (hcoord (fun x : (Cn n × Cn n) × Cn n => x.1.2) (by fun_prop) j).sub
        (hconj _ (hcoord (fun x : (Cn n × Cn n) × Cn n => x.2) (by fun_prop) j))
    have := hnum.contDiffOn.mul (s := W0)
      ((hden.pow n).contDiffOn.inv (fun x hx => show den x ^ n ≠ 0 from pow_ne_zero _ hx))
    exact this.congr (fun x _ => div_eq_mul_inv _ _)
  have hne : ∀ q ∈ domainU n, ∀ ζ ∈ K, (q, ζ) ∈ W0 := by
    intro q hq ζ hζ h
    have := hq.2.2 ζ (hKb hζ)
    change cdot (q.1 - ζ) (q.2 - conjVec ζ) = 0 at h
    rw [h] at this
    simp at this
  have hPc : Continuous (fun x : E × Cn n => ((p, x.2) : E × Cn n)) := by fun_prop
  let W : Set (E × Cn n) := W0 ∩ (fun x => (p, x.2)) ⁻¹' W0
  have hW : IsOpen W := hW0.inter (hW0.preimage hPc)
  let i := ContinuousLinearMap.inl ℝ E (Cn n)
  let L : Cn n → (E →L[ℝ] ℂ) := fun ζ => (fderiv ℝ Gf (p, ζ)).comp i
  let H : E × Cn n → ℂ := fun x => Gf x - Gf (p, x.2) - L x.2 (x.1 - p)
  have hGd : ∀ x ∈ W0, DifferentiableAt ℝ Gf x := fun x hx =>
    (hG.contDiffAt (hW0.mem_nhds hx)).differentiableAt (by simp)
  have hmap : ContDiffOn ℝ ⊤ (fun x : E × Cn n => ((p, x.2) : E × Cn n)) W :=
    (contDiff_const.prodMk contDiff_snd).contDiffOn
  have hL : ContDiffOn ℝ ⊤ (fun x : E × Cn n => L x.2) W :=
    ((hG.fderiv_of_isOpen hW0 (m := ⊤) (by simp)).comp hmap (fun x hx => hx.2)).clm_comp
      contDiffOn_const
  have hH : ContDiffOn ℝ ⊤ H W :=
    ((hG.mono inter_subset_left).sub (hG.comp hmap (fun x hx => hx.2))).sub
      (hL.clm_apply (contDiff_fst.sub contDiff_const).contDiffOn)
  have H0 : ∀ ζ, (p, ζ) ∈ W → H (p, ζ) = 0 := by
    intro ζ _; simp [H]
  have H1 : ∀ ζ, (p, ζ) ∈ W → (fderiv ℝ H (p, ζ)).comp (.inl ℝ E (Cn n)) = 0 := by
    intro ζ h
    have d1 : HasFDerivAt (fun q => H (q, ζ)) ((fderiv ℝ H (p, ζ)).comp i) p :=
      ((hH.contDiffAt (hW.mem_nhds h)).differentiableAt
        (by simp)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p ζ)
    have d2 : HasFDerivAt (fun q => H (q, ζ)) (L ζ - L ζ) p := by
      have a : HasFDerivAt (fun q => Gf (q, ζ)) (L ζ) p :=
        by
          have b : HasFDerivAt Gf (fderiv ℝ Gf (p, ζ)) (p, ζ) := (hGd _ h.1).hasFDerivAt
          exact b.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p ζ)
      exact (a.sub_const (Gf (p, ζ))).sub ((L ζ).hasFDerivAt.comp p
        ((hasFDerivAt_id p).sub_const p))
    rw [sub_self] at d2
    exact d1.unique d2
  have hmemU : ∀ᶠ q in 𝓝 p, q ∈ domainU n := U_open.mem_nhds hp
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 hmemU
  have hsub : closedBall p r ×ˢ K ⊆ W := by
    rintro ⟨q, ζ⟩ ⟨hq, hζ⟩
    exact ⟨hne q (hrU hq) ζ hζ, hne p hp ζ hζ⟩
  let V : Set (Cn n) := {ζ | ∀ q ∈ closedBall p r, (q, ζ) ∈ W}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro ζ hζ
    refine (isCompact_closedBall p r).eventually_forall_of_forall_eventually (fun q hq => ?_)
    have : Continuous (fun z : Cn n × E => ((z.2, z.1) : E × Cn n)) := by fun_prop
    exact (hW.preimage this).mem_nhds (hζ q hq)
  have hKV : K ⊆ V := fun ζ hζ q hq => hsub ⟨hq, hζ⟩
  have hpr : p ∈ closedBall p r := mem_closedBall_self hr.le
  have sG : ∀ q ∈ closedBall p r, ContDiffOn ℝ ⊤ (fun ζ => Gf (q, ζ)) V := fun q hq =>
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun ζ hζ => (hζ q hq).1)
  have sL : ∀ h : E, ContDiffOn ℝ ⊤ (fun ζ => L ζ h) V := by
    intro h
    have : ContDiffOn ℝ ⊤ (fun ζ => L ζ) V :=
      hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun ζ hζ => hζ p hpr)
    exact this.clm_apply contDiffOn_const
  have hLC : ∀ ζ ∈ V, ∀ h, L ζ h =
      fderiv ℂ (fun q : E => kernelCoeff j q.1 q.2 ζ) p h := by
    intro ζ hζ h
    have hd : DifferentiableAt ℂ (fun q : E => kernelCoeff j q.1 q.2 ζ) p := by
      have c : ∀ (f : E → Cn n), Differentiable ℂ f → ∀ i, Differentiable ℂ (fun x => f x i) :=
        fun f hf i => (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) i).differentiable.comp hf
      have dd : Differentiable ℂ (fun q : E => cdot (q.1 - ζ) (q.2 - conjVec ζ)) := by
        simp only [cdot, PiLp.sub_apply]
        refine Differentiable.fun_sum (fun i _ => ?_)
        exact ((c (fun q : E => q.1) differentiable_fst i).sub_const _).mul
          ((c (fun q : E => q.2) differentiable_snd i).sub_const _)
      have d0 : den (p, ζ) ≠ 0 := (hζ p hpr).1
      have d1 : DifferentiableAt ℂ (fun q : E => (cdot (q.1 - ζ) (q.2 - conjVec ζ) ^ n)⁻¹) p :=
        DifferentiableAt.fun_inv (DifferentiableAt.fun_pow (dd p) n) (pow_ne_zero _ d0)
      have d2 := ((c (fun q : E => q.2) differentiable_snd j).sub_const
        (starRingEnd ℂ (ζ j)) p).mul d1
      simp only [kernelCoeff, div_eq_mul_inv]
      exact d2
    have a : HasFDerivAt (fun q => Gf (q, ζ)) (L ζ) p :=
      by
        have b : HasFDerivAt Gf (fderiv ℝ Gf (p, ζ)) (p, ζ) := (hGd _ (hζ p hpr).1).hasFDerivAt
        exact b.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p ζ)
    have b : HasFDerivAt (fun q => Gf (q, ζ))
        ((fderiv ℂ (fun q : E => kernelCoeff j q.1 q.2 ζ) p).restrictScalars ℝ) p :=
      hd.hasFDerivAt.restrictScalars ℝ
    rw [a.unique b]; rfl
  obtain ⟨hadd, hsmul, Ct, hCt, hbound⟩ := hT
  let A : E →ₗ[ℂ] ℂ :=
    { toFun := fun h => T (fun ζ => L ζ h)
      map_add' := by
        intro a b
        have : (fun ζ => L ζ (a + b)) = (fun ζ => L ζ a) + (fun ζ => L ζ b) := by
          funext ζ; simp
        rw [this]
        exact hadd V hV hKV _ _ (sL a) (sL b)
      map_smul' := by
        intro c h
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← hsmul V hV hKV c _ (sL h)]
        have key : ∀ ζ, L ζ (c • h) - c * L ζ h = 0 ∨ ζ ∉ V := by
          intro ζ
          by_cases hζ : ζ ∈ V
          · left; rw [hLC ζ hζ, hLC ζ hζ]; simp
          · exact Or.inr hζ
        have e : EqOn (fun ζ => L ζ (c • h)) (fun ζ => c * L ζ h) V := fun ζ hζ =>
          sub_eq_zero.1 ((key ζ).resolve_right (not_not.2 hζ))
        have z : T ((fun ζ => L ζ (c • h)) + (fun ζ => (-1) * (c * L ζ h))) = 0 := by
          have s2 : ContDiffOn ℝ ⊤ (fun ζ => (-1) * (c * L ζ h)) V :=
            contDiffOn_const.mul (contDiffOn_const.mul (sL h))
          have hb := hbound V hV hKV _ ((sL (c • h)).add s2) 0 (fun k _ ζ hζ => by
            have ev : (fun ζ => L ζ (c • h) + (-1) * (c * L ζ h))
                =ᶠ[𝓝 ζ] (0 : Cn n → ℂ) :=
              Filter.eventuallyEq_of_mem (hV.mem_nhds (hKV hζ)) (fun y hy => by
                have := e hy
                simp only at this
                simp [this])
            rw [(ev.iteratedFDeriv ℝ k).eq_of_nhds]
            simp)
          rw [mul_zero] at hb
          exact norm_le_zero_iff.1 hb
        have s1 : ContDiffOn ℝ ⊤ (fun ζ => c * L ζ h) V := contDiffOn_const.mul (sL h)
        rw [hadd V hV hKV _ _ (sL (c • h)) (contDiffOn_const.mul s1), hsmul V hV hKV _ _ s1] at z
        linear_combination z }
  refine ⟨A.toContinuousLinearMap, ?_, fun h => ?_⟩
  swap
  · change T (fun ζ => L ζ h) = _
    have s1 := sL h
    have s2 : ContDiffOn ℝ ⊤
        (fun ζ => fderiv ℂ (fun q : E => kernelCoeff j q.1 q.2 ζ) p h) V :=
      s1.congr (fun ζ hζ => (hLC ζ hζ h).symm)
    have s3 : ContDiffOn ℝ ⊤
        (fun ζ => (-1) * fderiv ℂ (fun q : E => kernelCoeff j q.1 q.2 ζ) p h) V :=
      contDiffOn_const.mul s2
    have hb := hbound V hV hKV _ (s1.add s3) 0 (fun k _ ζ hζ => by
      have ev : (fun ζ => L ζ h +
          (-1) * fderiv ℂ (fun q : E => kernelCoeff j q.1 q.2 ζ) p h)
          =ᶠ[𝓝 ζ] (0 : Cn n → ℂ) :=
        Filter.eventuallyEq_of_mem (hV.mem_nhds (hKV hζ)) (fun y hy => by
          simp [hLC y hy])
      rw [(ev.iteratedFDeriv ℝ k).eq_of_nhds]
      simp)
    rw [mul_zero] at hb
    have z := norm_le_zero_iff.1 hb
    change T ((fun ζ => L ζ h) +
      (fun ζ => (-1) * fderiv ℂ (fun q : E => kernelCoeff j q.1 q.2 ζ) p h)) = 0 at z
    rw [hadd V hV hKV _ _ s1 s3, hsmul V hV hKV _ _ s2] at z
    linear_combination z
  have Mk : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ closedBall p r, ∀ ζ ∈ K,
      ‖iteratedFDeriv ℝ k (fun ζ => H (q, ζ)) ζ‖ ≤ M * ‖q - p‖^2 := by
    intro k
    obtain ⟨a, b, c⟩ := step H W hW p hH H0 H1 k
    exact quad _ W hW p r hr.le K hK hsub a b c
  choose M hM0 hM using Mk
  set S := ∑ k ∈ Finset.range (s+1), M k with hS
  have main : ∀ q ∈ closedBall p r,
      ‖T (fun ζ => Gf (q, ζ)) - T (fun ζ => Gf (p, ζ)) - A (q - p)‖ ≤ Ct * S * ‖q - p‖^2 := by
    intro q hq
    have s1 := sG q hq
    have s2 : ContDiffOn ℝ ⊤ (fun ζ => (-1) * Gf (p, ζ)) V := contDiffOn_const.mul (sG p hpr)
    have s3 : ContDiffOn ℝ ⊤ (fun ζ => (-1) * L ζ (q - p)) V :=
      contDiffOn_const.mul (sL (q - p))
    have e : (fun ζ => H (q, ζ)) = ((fun ζ => Gf (q, ζ)) + (fun ζ => (-1) * Gf (p, ζ)))
        + (fun ζ => (-1) * L ζ (q - p)) := by
      funext ζ; simp [H]; ring
    have sH : ContDiffOn ℝ ⊤ (fun ζ => H (q, ζ)) V := by rw [e]; exact (s1.add s2).add s3
    have hb := hbound V hV hKV _ sH (S * ‖q - p‖^2) (fun k hk ζ hζ => by
      refine (hM k q hq ζ hζ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact Finset.single_le_sum (fun k _ => hM0 k) (Finset.mem_range.2 (by omega)))
    have eT : T (fun ζ => H (q, ζ))
        = T (fun ζ => Gf (q, ζ)) - T (fun ζ => Gf (p, ζ)) - A (q - p) := by
      have h1 := hadd V hV hKV _ _ (s1.add s2) s3
      have h2 := hadd V hV hKV _ _ s1 s2
      have h3 := hsmul V hV hKV (-1) _ (sG p hpr)
      have h4 := hsmul V hV hKV (-1) _ (sL (q - p))
      rw [e]
      refine h1.trans ((congrArg₂ (· + ·) (h2.trans (congrArg _ h3)) h4).trans ?_)
      change _ = _ - _ - T (fun ζ => L ζ (q - p))
      ring
    rw [eT] at hb
    exact hb.trans (le_of_eq (by ring))
  refine HasFDerivAt.of_isLittleO ?_
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun q => ‖q - p‖^2) ?_
    (Asymptotics.isLittleO_pow_sub_sub p one_lt_two)
  refine Asymptotics.IsBigO.of_bound (Ct * S) ?_
  filter_upwards [closedBall_mem_nhds p hr] with q hq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact main q hq

lemma part3 (K : Set (Cn n)) (hK : IsCompact K) (μ : MeasureTheory.Measure (Cn n))
    (g : Cn n → ℂ) (hg : MeasureTheory.IntegrableOn g K μ) :
    IsOrderSCurrentOn n K 0 (fun φ => ∫ ζ in K, φ ζ * g ζ ∂μ) := by
  have hi : ∀ (V : Set (Cn n)), K ⊆ V → ∀ φ : Cn n → ℂ, ContDiffOn ℝ ⊤ φ V →
      MeasureTheory.IntegrableOn (fun ζ => φ ζ * g ζ) K μ := by
    intro V hKV φ hφ
    exact hg.continuousOn_mul (hφ.continuousOn.mono hKV) hK
  refine ⟨?_, ?_, ?_⟩
  · intro V _ hKV a b ha hb
    simp only [Pi.add_apply, add_mul]
    exact MeasureTheory.integral_add (hi V hKV a ha) (hi V hKV b hb)
  · intro V _ _ c φ _
    simp only [mul_assoc]
    exact MeasureTheory.integral_const_mul _ _
  · rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · refine ⟨0, le_rfl, fun V _ _ φ _ M _ => ?_⟩
      simp [h]
    · refine ⟨∫ ζ in K, ‖g ζ‖ ∂μ, MeasureTheory.integral_nonneg (fun _ => norm_nonneg _),
        fun V _ hKV φ hφ M hM => ?_⟩
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.norm_integral_le_of_norm_le (hg.norm.mul_const M) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem hK.measurableSet] with ζ hζ
      have := hM 0 le_rfl ζ hζ
      rw [norm_iteratedFDeriv_zero] at this
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

lemma seg (z w : Cn n) (hp : (z, w) ∈ domainU n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (((1+t)/2 : ℝ) • z + ((1-t)/2 : ℝ) • C n w,
      ((1+t)/2 : ℝ) • w + ((1-t)/2 : ℝ) • C n z) ∈ domainU n := by
  obtain ⟨hz, hw, h⟩ := hp
  have ha : (0:ℝ) ≤ (1+t)/2 := by linarith [ht.1]
  have hb : (0:ℝ) ≤ (1-t)/2 := by linarith [ht.2]
  have hab : (1+t)/2 + (1-t)/2 = (1:ℝ) := by ring
  have hCw : C n w ∈ unitBall n := by rw [mem_ball1, C_norm, ← mem_ball1]; exact hw
  have hCz : C n z ∈ unitBall n := by rw [mem_ball1, C_norm, ← mem_ball1]; exact hz
  refine ⟨convex_ball (0 : Cn n) 1 hz hCw ha hb hab, convex_ball (0 : Cn n) 1 hw hCz ha hb hab,
    fun ζ hζ => ?_⟩
  have h0 := h ζ hζ
  simp only [F_eq] at h0 ⊢
  set A := C n z - C n ζ with hA
  set B := w - C n ζ with hB
  set α : ℝ := (1+t)/2 with hα
  set β : ℝ := (1-t)/2 with hβ
  have e1 : C n (α • z + β • C n w) - C n ζ = α • A + β • B := by
    rw [map_add, map_smul, map_smul, C_C, hA, hB]
    have : C n ζ = α • C n ζ + β • C n ζ := by rw [← add_smul, hab, one_smul]
    conv_lhs => arg 2; rw [this]
    module
  have e2 : α • w + β • C n z - C n ζ = β • A + α • B := by
    rw [hA, hB]
    have : C n ζ = α • C n ζ + β • C n ζ := by rw [← add_smul, hab, one_smul]
    conv_lhs => arg 2; rw [this]
    module
  rw [e1, e2]
  have hA0 : A ≠ 0 := by
    intro e; rw [e] at h0; simp at h0
  have hApos : 0 < ‖A‖^2 := by positivity
  have hsw : (⟪B, A⟫_ℂ).re = (⟪A, B⟫_ℂ).re := by
    rw [← inner_conj_symm B A, Complex.conj_re]
  have ex : (⟪α • A + β • B, β • A + α • B⟫_ℂ).re
      = α*β*(‖A‖^2 + ‖B‖^2) + (α^2+β^2) * (⟪A, B⟫_ℂ).re := by
    simp only [← Complex.coe_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, re_self, hsw]
    ring
  rw [ex]
  have hαpos : 0 < α := by rw [hα]; linarith [ht.1]
  have : 0 < α^2 + β^2 := by positivity
  have := mul_pos this h0
  have : 0 ≤ α*β*(‖A‖^2 + ‖B‖^2) := mul_nonneg (mul_nonneg ha hb) (by positivity)
  linarith

end OMA_H_S

open OMA.S_mo_491639 OMA_H_S Metric Set
open scoped Topology InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_491639.main := by
  intro n
  have hz0 : ∀ z ∈ unitBall n, (z, (0 : Cn n)) ∈ domainU n := by
    intro z hz
    refine ⟨hz, by simp [mem_ball1], fun ζ hζ => ?_⟩
    rw [mem_ball1, not_lt] at hζ
    rw [mem_ball1] at hz
    rw [F_eq, zero_sub, inner_neg_right, inner_sub_left, Complex.neg_re, Complex.sub_re, re_self,
      C_norm]
    have := (re_ge (C n z) (C n ζ)).2
    rw [C_norm, C_norm] at this
    nlinarith
  have hdiag : ∀ z ∈ unitBall n, (z, conjVec z) ∈ domainU n := by
    intro z hz
    refine ⟨hz, by rw [C_eq, mem_ball1, C_norm, ← mem_ball1]; exact hz, fun ζ hζ => ?_⟩
    rw [F_eq, C_eq, re_self]
    have : C n z - C n ζ ≠ 0 := by
      intro e
      have := congrArg (C n) (sub_eq_zero.1 e)
      rw [C_C, C_C] at this
      exact hζ (this ▸ hz)
    positivity
  refine ⟨⟨U_open, hdiag, hz0, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro w hw
    refine ⟨by simp [mem_ball1], hw, fun ζ hζ => ?_⟩
    rw [mem_ball1, not_lt] at hζ
    rw [mem_ball1] at hw
    rw [F_eq, map_zero, zero_sub, inner_neg_left, inner_sub_right, Complex.neg_re, Complex.sub_re,
      re_self, C_norm]
    have := (re_ge (C n ζ) w).2
    rw [C_norm] at this
    nlinarith
  · intro z a ha b hb s t hs ht hst
    refine ⟨ha.1, convex_ball (0 : Cn n) 1 ha.2.1 hb.2.1 hs ht hst, fun ζ hζ => ?_⟩
    have h1 := ha.2.2 ζ hζ
    have h2 := hb.2.2 ζ hζ
    simp only [F_eq] at h1 h2 ⊢
    have e : s • a + t • b - C n ζ = s • (a - C n ζ) + t • (b - C n ζ) := by
      have : C n ζ = s • C n ζ + t • C n ζ := by rw [← add_smul, hst, one_smul]
      conv_lhs => arg 2; rw [this]
      module
    rw [e]
    simp only [← Complex.coe_smul, inner_add_right, inner_smul_right, Complex.add_re,
      Complex.re_ofReal_mul]
    exact convex_Ioi (0:ℝ) h1 h2 hs ht hst
  · intro w a ha b hb s t hs ht hst
    refine ⟨convex_ball (0 : Cn n) 1 ha.1 hb.1 hs ht hst, ha.2.1, fun ζ hζ => ?_⟩
    have h1 := ha.2.2 ζ hζ
    have h2 := hb.2.2 ζ hζ
    simp only [F_eq] at h1 h2 ⊢
    have e : C n (s • a + t • b) - C n ζ = s • (C n a - C n ζ) + t • (C n b - C n ζ) := by
      rw [map_add, map_smul, map_smul]
      have : C n ζ = s • C n ζ + t • C n ζ := by rw [← add_smul, hst, one_smul]
      conv_lhs => arg 2; rw [this]
      module
    rw [e]
    simp only [← Complex.coe_smul, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      Complex.add_re, Complex.re_ofReal_mul]
    exact convex_Ioi (0:ℝ) h1 h2 hs ht hst
  · intro p hp ζ hζ h
    have := hp.2.2 ζ hζ
    rw [h] at this
    simp at this
  · intro K hK hKb s T hT j
    refine ⟨fun p hp => ?_, fun p hp h => ?_⟩
    · obtain ⟨A, hA, _⟩ := part2 K hK hKb s T hT j p hp
      exact hA.differentiableAt.differentiableWithinAt
    · obtain ⟨A, hA, e⟩ := part2 K hK hKb s T hT j p hp
      rw [hA.fderiv]; exact e h
  · intro K hK hKb μ g hg j
    have hT := part3 K hK μ g hg
    refine ⟨fun p hp => ?_, fun p hp h => ?_⟩
    · obtain ⟨A, hA, _⟩ := part2 K hK hKb 0 _ hT j p hp
      exact hA.differentiableAt.differentiableWithinAt
    · obtain ⟨A, hA, e⟩ := part2 K hK hKb 0 _ hT j p hp
      rw [hA.fderiv]; exact e h
  · intro f hf
    have hfd : ∀ q ∈ domainU n, DifferentiableAt ℂ f q := fun q hq =>
      hf.differentiableAt (U_open.mem_nhds hq)
    have hR : ∀ z ∈ unitBall n, HasFDerivAt (𝕜 := ℝ) (fun z' => f (z', conjVec z'))
        (((fderiv ℂ f (z, C n z)).restrictScalars ℝ).comp
          ((ContinuousLinearMap.id ℝ (Cn n)).prod (C n))) z := by
      intro z hz
      exact ((hfd _ (hdiag z hz)).hasFDerivAt.restrictScalars ℝ).comp z
        ((hasFDerivAt_id z).prodMk (C n).hasFDerivAt)
    have wir : ∀ z ∈ unitBall n, ∀ k : Fin n,
        dbarPartial (fun z' => f (z', conjVec z')) k z = dWPartial f k (z, conjVec z) := by
      intro z hz k
      have e1 : C n (unitVec n k) = unitVec n k := by
        ext i; simp [C_apply, unitVec, Pi.single_apply, apply_ite (starRingEnd ℂ)]
      have e2 : C n (Complex.I • unitVec n k) = -(Complex.I • unitVec n k) := by
        rw [C_smul, e1, Complex.conj_I, neg_smul]
      unfold dbarPartial dWPartial
      rw [(hR z hz).fderiv, C_eq]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars', e1, e2]
      set D := fderiv ℂ f (z, C n z)
      set e := unitVec n k
      have a1 : ((e, e) : Cn n × Cn n) = (e, 0) + (0, e) := by simp
      have a2 : ((Complex.I • e, -(Complex.I • e)) : Cn n × Cn n)
          = Complex.I • (e, 0) - Complex.I • (0, e) := by simp
      rw [a1, a2, map_add, map_sub, map_smul, map_smul]
      simp only [smul_eq_mul]
      linear_combination (2⁻¹ * (D (e, 0) - D (0, e))) * Complex.I_mul_I
    refine ⟨wir, fun h0 => ?_⟩
    let u : Cn n → ℂ := fun z => f (z, conjVec z)
    have hu : ∀ z ∈ unitBall n, DifferentiableAt ℂ u z := by
      intro z hz
      set D := fderiv ℂ f (z, C n z) with hD
      have hk : ∀ k : Fin n, D (0, unitVec n k) = 0 := by
        intro k
        have := (wir z hz k).symm.trans (h0 z hz k)
        exact this
      have hw : ∀ v : Cn n, D (0, v) = 0 := by
        intro v
        have : (D.comp (ContinuousLinearMap.inr ℂ (Cn n) (Cn n))).toLinearMap = 0 := by
          refine (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext (fun k => ?_)
          have eb : (EuclideanSpace.basisFun (Fin n) ℂ).toBasis k = unitVec n k := by
            rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl
          rw [eb]
          exact hk k
        exact LinearMap.congr_fun this v
      have := hasFDerivAt_of_restrictScalars ℝ (𝕜' := ℂ) (hR z hz)
        (f' := D.comp (ContinuousLinearMap.inl ℂ (Cn n) (Cn n))) (by
          refine ContinuousLinearMap.ext (fun v => ?_)
          show D (v, 0) = D (v, C n v)
          have : ((v, C n v) : Cn n × Cn n) = (v, 0) + (0, C n v) := by simp
          rw [this, map_add, hw, add_zero])
      exact this.differentiableAt
    have key : ∀ p ∈ domainU n, f p = u p.1 := by
      rintro ⟨z, w⟩ hp
      set x : Cn n := (2⁻¹ : ℂ) • (z + C n w) with hx
      set y : Cn n := (2 * Complex.I)⁻¹ • (z - C n w) with hy
      let φ : ℂ → Cn n × Cn n := fun l => (x + l • y, C n x + l • C n y)
      let O : Set ℂ := φ ⁻¹' domainU n ∩ (fun l => x + l • y) ⁻¹' unitBall n
      have hO : IsOpen O := (U_open.preimage (by fun_prop)).inter (isOpen_ball.preimage (by fun_prop))
      have ecomb : ∀ t : ℝ, φ (t * Complex.I)
          = (((1+t)/2 : ℝ) • z + ((1-t)/2 : ℝ) • C n w,
            ((1+t)/2 : ℝ) • w + ((1-t)/2 : ℝ) • C n z) := by
        intro t
        have cx : C n x = (2⁻¹ : ℂ) • (C n z + w) := by
          rw [hx, C_smul, map_add, C_C, map_inv₀, map_ofNat]
        have cy : C n y = (Complex.I * 2⁻¹) • (C n z - w) := by
          rw [hy, C_smul, map_sub, C_C]
          congr 1
          rw [map_inv₀, map_mul, map_ofNat, Complex.conj_I, mul_neg, inv_neg, mul_inv,
            Complex.inv_I]
          ring
        have s1 : (t * Complex.I) * (2 * Complex.I)⁻¹ = (t:ℂ) * 2⁻¹ := by
          rw [mul_inv, Complex.inv_I]
          linear_combination (-(t:ℂ) * 2⁻¹) * Complex.I_mul_I
        have s2 : (t * Complex.I) * (Complex.I * 2⁻¹) = -((t:ℂ) * 2⁻¹) := by
          linear_combination ((t:ℂ) * 2⁻¹) * Complex.I_mul_I
        refine Prod.ext ?_ ?_
        · show x + ((t:ℂ) * Complex.I) • y = _
          rw [hy, smul_smul, s1, hx]
          simp only [← Complex.coe_smul]
          push_cast
          module
        · show C n x + ((t:ℂ) * Complex.I) • C n y = _
          rw [cy, smul_smul, s2, cx]
          simp only [← Complex.coe_smul]
          push_cast
          module
      let S : Set ℂ := (fun t : ℝ => (t:ℂ) * Complex.I) '' Icc 0 1
      have hScomp : IsCompact S := isCompact_Icc.image (by fun_prop)
      have hSconv : Convex ℝ S := by
        have : S = (LinearMap.toSpanSingleton ℝ ℂ Complex.I) '' Icc 0 1 := by
          refine image_congr (fun t _ => ?_)
          simp [LinearMap.toSpanSingleton_apply, Complex.real_smul]
        rw [this]
        exact (convex_Icc _ _).linear_image _
      have hSO : S ⊆ O := by
        rintro _ ⟨t, ht, rfl⟩
        have m : φ (t * Complex.I) ∈ domainU n := by
          rw [ecomb]; exact seg z w hp t ht
        exact ⟨m, m.1⟩
      obtain ⟨δ, hδ, hsub⟩ := hScomp.exists_thickening_subset_open hO hSO
      let h : ℂ → ℂ := fun l => f (φ l) - u (x + l • y)
      have hh : DifferentiableOn ℂ h (thickening δ S) := by
        intro l hl
        have m := hsub hl
        have d1 : DifferentiableAt ℂ φ l := by fun_prop
        have d2 : DifferentiableAt ℂ (fun l : ℂ => x + l • y) l := by fun_prop
        exact (((hfd _ m.1).comp l d1).sub ((hu _ m.2).comp l d2)).differentiableWithinAt
      have h0S : (0:ℂ) ∈ S := ⟨0, by simp, by simp⟩
      have h0T : (0:ℂ) ∈ thickening δ S := self_subset_thickening hδ S h0S
      have hreal : ∀ t : ℝ, x + (t:ℂ) • y ∈ unitBall n → h t = 0 := by
        intro t _
        have : φ t = (x + (t:ℂ) • y, conjVec (x + (t:ℂ) • y)) := by
          simp only [φ, C_eq, map_add, C_smul, Complex.conj_ofReal]
        simp only [h, u, this, sub_self]
      have hfreq : ∃ᶠ l in 𝓝[≠] (0:ℂ), h l = 0 := by
        have tend : Filter.Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            simpa using ht
        refine tend.frequently (Filter.Eventually.frequently ?_)
        have : ∀ᶠ t : ℝ in 𝓝 0, x + (t:ℂ) • y ∈ unitBall n := by
          have c : Continuous (fun t : ℝ => x + (t:ℂ) • y) := by fun_prop
          refine (isOpen_ball.preimage c).mem_nhds ?_
          have := (hSO h0S).2
          simpa [unitBall] using this
        filter_upwards [nhdsWithin_le_nhds this] with t ht
        exact hreal t ht
      have := (hh.analyticOnNhd isOpen_thickening).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (hSconv.thickening δ).isPreconnected h0T hfreq
      have hI : ((1:ℝ):ℂ) * Complex.I ∈ thickening δ S :=
        self_subset_thickening hδ S ⟨1, by simp, rfl⟩
      have e := this hI
      have e1 : φ (((1:ℝ):ℂ) * Complex.I) = (z, w) := by
        rw [ecomb]; norm_num
      have e2 : x + (((1:ℝ):ℂ) * Complex.I) • y = z := congrArg Prod.fst e1
      simp only [h, Pi.zero_apply, e1, e2, sub_eq_zero] at e
      exact e
    refine ⟨fun p hp k => ?_, fun p hp => ?_, fun z hz => (hu z hz).differentiableWithinAt⟩
    · have ev : f =ᶠ[𝓝 p] (u ∘ Prod.fst) :=
        Filter.eventuallyEq_of_mem (U_open.mem_nhds hp) key
      unfold dWPartial
      rw [ev.fderiv_eq, ((hu p.1 hp.1).hasFDerivAt.comp p hasFDerivAt_fst).fderiv]
      simp
    · rw [key p hp, key _ (hz0 p.1 hp.1)]
