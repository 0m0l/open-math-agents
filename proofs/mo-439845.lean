import OMAStatements.S_mo_439845
import Mathlib

-- Problem: Approximating PL homeomorphism by diffeomorphisms in Euclidean space
-- Upstream: formal-conjectures statements/mo-439845.lean:0 (declaration OMA.S_mo_439845.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)

open Set Metric MeasureTheory Function
open scoped Topology ContDiff Convolution

namespace PLS

section topo



theorem cut {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (N : Set V) (w : V) (hN : ∀ x ∈ N, ∀ t : ℝ, 0 ≤ t → x + t • w ∈ N) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ N, ψ x = 1) ∧
      (∀ x, ψ x ≠ 0 → ∃ z ∈ N, dist x z < θ) ∧ (∀ x (t : ℝ), 0 ≤ t → ψ x ≤ ψ (x + t • w)) := by
  borelize V
  let μ : Measure V := Measure.addHaar
  let φ : ContDiffBump (0 : V) := ⟨θ / 4, θ / 2, by positivity, by linarith⟩
  let O : Set V := thickening (θ / 2) N
  have hO : IsOpen O := isOpen_thickening
  let F : V → ℝ := O.indicator (fun _ => 1)
  have hFm : Measurable F := measurable_const.indicator hO.measurableSet
  have hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := by
    intro x
    by_cases hx : x ∈ O <;> simp [F, hx]
  have hFl : LocallyIntegrable F μ := by
    apply (locallyIntegrable_const (1 : ℝ)).mono hFm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hF01 x).1]; simpa using (hF01 x).2
  let k : V → ℝ := φ.normed μ
  have hk0 : ∀ x, 0 ≤ k x := fun x => φ.nonneg_normed x
  have hkc : Continuous k := φ.continuous_normed
  have hks : HasCompactSupport k := φ.hasCompactSupport_normed
  have hki : ∫ x, k x ∂μ = 1 := φ.integral_normed
  have hkI : Integrable k μ := hkc.integrable_of_hasCompactSupport hks
  have hksupp : ∀ x, k x ≠ 0 → ‖x‖ < θ / 2 := by
    intro x hx
    have : x ∈ support k := hx
    rw [φ.support_normed_eq] at this
    simpa [φ] using this
  have hIx : ∀ x, Integrable (fun t => k t * F (x - t)) μ := by
    intro x
    refine hkI.mono ((hkc.measurable.mul (hFm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, Real.norm_of_nonneg (hF01 _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hF01 _).2
  let ψ : V → ℝ := fun x => ∫ t, k t * F (x - t) ∂μ
  have hψ : ψ = k ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] F := by
    ext x; simp [ψ, convolution]
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hψ]
    exact hks.contDiff_convolution_left _ φ.contDiff_normed hFl
  · intro x
    constructor
    · exact integral_nonneg fun t => mul_nonneg (hk0 t) (hF01 _).1
    · calc ψ x ≤ ∫ t, k t ∂μ := integral_mono (hIx x) hkI
            (fun t => mul_le_of_le_one_right (hk0 t) (hF01 _).2)
        _ = 1 := hki
  · intro x hx
    rw [← hki]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : k t = 0
    · simp [ht]
    · have : x - t ∈ O := by
        refine mem_thickening_iff.2 ⟨x, hx, ?_⟩
        rw [dist_eq_norm]; simpa using hksupp t ht
      simp [F, this]
  · intro x hx
    by_contra hcon
    push Not at hcon
    apply hx
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : k t = 0
    · simp [ht]
    · have : x - t ∉ O := by
        intro hO'
        obtain ⟨z, hz, hz'⟩ := mem_thickening_iff.1 hO'
        have h1 := hcon z hz
        have h2 := hksupp t ht
        have : dist x z ≤ dist x (x - t) + dist (x - t) z := dist_triangle _ _ _
        have h3 : dist x (x - t) = ‖t‖ := by rw [dist_eq_norm]; simp
        linarith
      simp [F, this]
  · intro x t ht
    refine integral_mono (hIx x) (hIx _) fun u => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hk0 u)
    by_cases hx : x - u ∈ O
    · have : x + t • w - u ∈ O := by
        obtain ⟨z, hz, hz'⟩ := mem_thickening_iff.1 hx
        refine mem_thickening_iff.2 ⟨z + t • w, hN z hz t ht, ?_⟩
        rw [dist_eq_norm] at hz' ⊢
        convert hz' using 2; abel
      simp [F, hx, this]
    · simpa [F, hx] using (hF01 (x + t • w - u)).1




theorem shear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (w : V) (μ : V → ℝ) (hμ : ContDiff ℝ ∞ μ) (M : ℝ) (hb : ∀ x, |μ x| ≤ M)
    (hd : ∀ x, -1 < fderiv ℝ μ x w) :
    ∃ e : V ≃ₜ V, (∀ x, e x = x + μ x • w) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x, Injective (fderiv ℝ e x)) ∧ (∀ x, Injective (fderiv ℝ e.symm x)) ∧
      (∀ x (a : ℝ), μ x ≤ a + μ (x + a • w) → 0 ≤ a) := by
  have hdiff : Differentiable ℝ μ := hμ.differentiable (by simp)
  have hline : ∀ x (t : ℝ), HasDerivAt (fun t : ℝ => t + μ (x + t • w))
      (1 + fderiv ℝ μ (x + t • w) w) t := by
    intro x t
    have h1 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    exact (hasDerivAt_id t).add ((hdiff _).hasFDerivAt.comp_hasDerivAt t h1)
  have hmono : ∀ x, StrictMono (fun t : ℝ => t + μ (x + t • w)) := by
    intro x
    apply strictMono_of_deriv_pos
    intro t
    rw [(hline x t).deriv]
    linarith [hd (x + t • w)]
  let e₀ : V → V := fun x => x + μ x • w
  have hinj : Injective e₀ := by
    intro x y hxy
    have hxy' : x + μ x • w = y + μ y • w := hxy
    have hy : y = x + (μ x - μ y) • w := by
      rw [sub_smul]
      have : y = x + μ x • w - μ y • w := by rw [hxy']; abel
      exact this.trans (by abel)
    have : μ x - μ y = 0 := by
      apply (hmono x).injective
      simp only [zero_smul, add_zero, zero_add]
      rw [← hy]; ring
    rw [hy, this]; simp
  have hsurj : Surjective e₀ := by
    intro y
    have hc : Continuous (fun t : ℝ => t + μ (y + t • w)) := by
      have := hμ.continuous
      fun_prop
    have h1 : (fun t : ℝ => t + μ (y + t • w)) (-|M| - 1) ≤ 0 := by
      have := abs_le.1 (hb (y + (-|M| - 1) • w))
      have := le_abs_self M
      simp only; linarith
    have h2 : 0 ≤ (fun t : ℝ => t + μ (y + t • w)) (|M| + 1) := by
      have := abs_le.1 (hb (y + (|M| + 1) • w))
      have := le_abs_self M
      simp only; linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith [abs_nonneg M] : -|M| - 1 ≤ |M| + 1)
      hc.continuousOn ⟨h1, h2⟩
    refine ⟨y + t • w, ?_⟩
    simp only at ht
    change y + t • w + μ (y + t • w) • w = y
    rw [add_assoc, ← add_smul, ht]; simp
  have hsm : ContDiff ℝ ∞ e₀ := contDiff_id.add (hμ.smul contDiff_const)
  have hder : ∀ x, HasFDerivAt e₀ (ContinuousLinearMap.id ℝ V + (fderiv ℝ μ x).smulRight w) x := by
    intro x
    exact (hasFDerivAt_id x).add ((hdiff x).hasFDerivAt.smul_const w)
  have hderinj : ∀ x, Injective (ContinuousLinearMap.id ℝ V + (fderiv ℝ μ x).smulRight w) := by
    intro x
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : v + fderiv ℝ μ x v • w = 0 := by simpa using hv
    have h1 : v = (-(fderiv ℝ μ x v)) • w := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv'
    set c := fderiv ℝ μ x v with hc
    have h2 : c = -c * fderiv ℝ μ x w := by
      conv_lhs => rw [hc, h1]
      simp
    have h3 : c * (1 + fderiv ℝ μ x w) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · rw [h1, h]; simp
    · linarith [hd x]
  let D : V → V ≃L[ℝ] V := fun x =>
    (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.id ℝ V + (fderiv ℝ μ x).smulRight w).toLinearMap
      (hderinj x)).toContinuousLinearEquiv
  have hD : ∀ x, ((D x : V ≃L[ℝ] V) : V →L[ℝ] V) = ContinuousLinearMap.id ℝ V + (fderiv ℝ μ x).smulRight w := by
    intro x; ext v; rfl
  have hD' : ∀ x, HasFDerivAt e₀ (D x : V →L[ℝ] V) x := by
    intro x; rw [hD]; exact hder x
  have hstrict : ∀ x, HasStrictFDerivAt e₀ (D x : V →L[ℝ] V) x := fun x =>
    (hsm.contDiffAt).hasStrictFDerivAt' (hD' x) (by simp)
  have hopen : IsOpenMap e₀ := isOpenMap_of_hasStrictFDerivAt_equiv hstrict
  let e : V ≃ₜ V := (Equiv.ofBijective e₀ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hsm.continuous hopen
  have he : ∀ x, e x = e₀ x := fun x => rfl
  have hesymm : ContDiff ℝ ∞ e.symm := e.contDiff_symm (f₀' := D) hD' hsm
  refine ⟨e, fun x => rfl, hsm, hesymm, ?_, ?_, ?_⟩
  · intro x
    have : fderiv ℝ e x = D x := (hD' x).fderiv
    rw [this]; exact (D x).injective
  · intro x
    have h1 : HasFDerivAt e (D (e.symm x) : V →L[ℝ] V) (e.symm x) := hD' _
    have h2 : HasFDerivAt e.symm ((D (e.symm x)).symm : V →L[ℝ] V) x := by
      exact e.toOpenPartialHomeomorph.hasFDerivAt_symm (by simp) h1
    rw [h2.fderiv]; exact (D _).symm.injective
  · intro x a h
    by_contra hcon
    push Not at hcon
    have := hmono x hcon
    simp only [zero_smul, add_zero, zero_add] at this
    linarith


theorem dmu {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : V) (ψ κ : V → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hκ : ContDiff ℝ ∞ κ) (h01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hm : ∀ x (t : ℝ), 0 ≤ t → ψ x ≤ ψ (x + t • w)) (hκ0 : ∀ x, 0 ≤ κ x) {M τ : ℝ} (hM : 0 ≤ M)
    (hκM : ∀ x, -M ≤ fderiv ℝ κ x w) (hτ : 0 ≤ τ) (hτM : τ * M < 1) (x : V) :
    -1 < fderiv ℝ (fun x => τ * (ψ x * κ x)) x w := by
  have dψ : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
  have dκ : DifferentiableAt ℝ κ x := hκ.differentiable (by simp) x
  have h0 : 0 ≤ fderiv ℝ ψ x w := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
    have h2 : HasDerivAt (fun t : ℝ => ψ (x + t • w)) (fderiv ℝ ψ x w) 0 := by
      have h3 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0:ℝ) • w) := by simpa using dψ.hasFDerivAt
      exact h3.comp_hasDerivAt (0:ℝ) h1
    have hmono : Monotone (fun t : ℝ => ψ (x + t • w)) := by
      intro s t hst
      have := hm (x + s • w) (t - s) (by linarith)
      have h4 : x + s • w + (t - s) • w = x + t • w := by rw [sub_smul]; abel
      rw [h4] at this
      exact this
    rw [← h2.deriv]
    exact hmono.deriv_nonneg
  have h1 : HasFDerivAt (fun x => τ * (ψ x * κ x)) (τ • (ψ x • fderiv ℝ κ x + κ x • fderiv ℝ ψ x)) x :=
    (dψ.hasFDerivAt.mul dκ.hasFDerivAt).const_mul τ
  rw [h1.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  have h2 : 0 ≤ κ x * fderiv ℝ ψ x w := mul_nonneg (hκ0 x) h0
  have h3 : -M ≤ ψ x * fderiv ℝ κ x w := by
    have := hκM x
    have h01x := h01 x
    by_cases hs : 0 ≤ fderiv ℝ κ x w
    · have := mul_nonneg h01x.1 hs; linarith
    · push Not at hs; nlinarith
  nlinarith

theorem mem_iff_of_id_off {X : Type*} (e : X ≃ X) {B S : Set X} (hB : B ⊆ S)
    (h : ∀ x, x ∉ B → e x = x) (x : X) : e x ∈ S ↔ x ∈ S := by
  by_cases hx : x ∈ B
  · have : e x ∈ B := by
      by_contra hcon
      have h1 := h _ hcon
      have h2 := e.injective h1
      rw [h2] at hcon; exact hcon hx
    exact ⟨fun _ => hB hx, fun _ => hB this⟩
  · rw [h x hx]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem inv_uc {C K : Set X} {g : X → Y} (hC : IsClosed C) (hg : ContinuousOn g C) (hi : InjOn g C)
    (hp : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ C ∧ ‖g x‖ ≤ R}) (hK : IsCompact K) (hKC : K ⊆ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ x ∈ C, ∀ k ∈ K, dist (g x) (g k) < θ → dist x k < η := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ k ∈ K, ‖g k‖ ≤ R := by
    obtain ⟨R, hR⟩ := (hK.image_of_continuousOn (hg.mono hKC)).isBounded.exists_norm_le
    exact ⟨R, fun k hk => hR _ (mem_image_of_mem g hk)⟩
  obtain ⟨ρ, hρ⟩ := (hp (R + 1)).subset_closedBall 0
  let D : Set (X × X) := ((C ∩ closedBall 0 ρ) ×ˢ K) ∩ {q | η ≤ dist q.1 q.2}
  have hD : IsCompact D := by
    apply IsCompact.inter_right
    · exact ((isCompact_closedBall _ _).inter_left hC).prod hK
    · exact isClosed_le continuous_const continuous_dist
  have hcont : ContinuousOn (fun q : X × X => dist (g q.1) (g q.2)) D := by
    exact continuous_dist.comp_continuousOn
      ((hg.comp continuousOn_fst (fun q hq => hq.1.1.1)).prodMk
        (hg.comp continuousOn_snd (fun q hq => hKC hq.1.2)))
  obtain ⟨a, ha, hle⟩ := hD.exists_forall_le' hcont (a := 0) (by
    intro q hq
    apply dist_pos.2
    intro heq
    have := hi hq.1.1.1 (hKC hq.1.2) heq
    have h2 : η ≤ dist q.1 q.2 := hq.2
    rw [this, dist_self] at h2; linarith)
  refine ⟨min a 1, lt_min ha one_pos, fun x hx k hk hd => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : ‖g x‖ ≤ R + 1 := by
    have h2 : ‖g x‖ ≤ ‖g k‖ + dist (g x) (g k) := by
      rw [dist_eq_norm]
      have := norm_add_le (g k) (g x - g k)
      simpa using this
    have := hR k hk
    have := lt_of_lt_of_le hd (min_le_right _ _)
    linarith
  have := hle (x, k) ⟨⟨⟨hx, hρ ⟨hx, h1⟩⟩, hk⟩, hcon⟩
  have := lt_of_lt_of_le hd (min_le_left _ _)
  simp only at *
  linarith

structure Core (C : Set X) (f : X → Y) (U : Set X) (g : X → Y) : Prop where
  opn : IsOpen U
  sub : U ⊆ C
  cont : ContinuousOn g C
  inj : InjOn g C
  eqf : ∀ x ∈ C, x ∉ U → g x = f x
  smooth : ContDiffOn ℝ ∞ g U
  imm : ∀ x ∈ U, Injective (fderiv ℝ g x)
  close : ∀ x ∈ C, dist (g x) (f x) ≤ 1

def Inv (W U : Set X) (w : X) : Prop :=
  ∀ x ∈ W, x ∉ U → ∀ t : ℝ, 0 ≤ t → x + t • w ∈ W → x + t • w ∉ U

def Rel (C W : Set X) (f : X → Y) (U : Set X) (g g' : X → Y) (δ : ℝ) : Prop :=
  ∀ x ∈ C, g' x = g x ∨ (dist (g' x) (f x) ≤ δ ∧ ∃ z ∈ W, z ∉ U ∧ dist x z ≤ δ)


theorem step {C W : Set X} {f : X → Y} (hC : IsClosed C) (hf : ContinuousOn f C)
    (hp : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ C ∧ ‖f x‖ ≤ R}) (hWC : W ⊆ C)
    {p w : X} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : ‖w‖ = 1)
    (hb : closedBall p (3 * r) ⊆ W) (a : X →L[ℝ] Y) (b : Y) (ha : Injective a) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ r / 4 ∧ ∀ U g, Core C f U g → U ⊆ W → Inv W U w →
      (∀ x ∈ ball p (3 * r), x ∉ U → f x = a x + b) →
      ∃ U' g', Core C f U' g' ∧ U ⊆ U' ∧ U' ⊆ W ∧ Inv W U' w ∧ Rel C W f U g g' δ ∧
        ∀ x ∈ W, x ∉ U' → ∃ z ∈ W, z ∉ U ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ τ ∧ x = z + s • w ∧
          (z ∈ closedBall p (r / 2) → s = τ) := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  let χ : ContDiffBump p := ⟨r / 2, r, by positivity, by linarith⟩
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => χ.nonneg
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => χ.le_one
  have hχsupp : ∀ x, χ x ≠ 0 → x ∈ ball p r := by
    intro x hx
    have : x ∈ support χ := hx
    rwa [χ.support_eq] at this
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, ‖fderiv ℝ χ x‖ ≤ M :=
    (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hχs.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p)
  have hχd : ∀ x, -M ≤ fderiv ℝ χ x w := by
    intro x
    have h1 := (fderiv ℝ χ x).le_opNorm w
    rw [hw, mul_one] at h1
    have h2 := (abs_le.1 (h1.trans (hM x))).1
    exact h2
  have hBC : closedBall p (3 * r) ⊆ C := hb.trans hWC
  have hfu := (isCompact_closedBall p (3 * r)).uniformContinuousOn_of_continuous (hf.mono hBC)
  rw [Metric.uniformContinuousOn_iff] at hfu
  obtain ⟨η₀, hη₀, hfu⟩ := hfu (δ / 3) (by positivity)
  obtain ⟨L, hL⟩ : ∃ L : Y →L[ℝ] X, ∀ x, L (a x) = x := by
    obtain ⟨L, hL⟩ := (a : X →ₗ[ℝ] Y).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ha)
    exact ⟨L.toContinuousLinearMap, fun x => by simpa using LinearMap.congr_fun hL x⟩
  let τ : ℝ := min (r / 4) (min (δ / 3) (min (η₀ / 2) (min (1 / (2 * (M + 1))) (δ / (3 * (‖a w‖ + 1))))))
  have hτ0 : 0 < τ := by
    have : 0 ≤ ‖a w‖ := norm_nonneg _
    simp only [τ, lt_min_iff]
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have hτ1 : τ ≤ r / 4 := min_le_left _ _
  have hτ2 : τ ≤ δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ3 : τ ≤ η₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ4 : τ ≤ 1 / (2 * (M + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ5 : τ ≤ δ / (3 * (‖a w‖ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hτM : τ * M < 1 := by
    have h1 : τ * (2 * (M + 1)) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hτ4
    nlinarith
  have hτw : τ * ‖a w‖ ≤ δ / 3 := by
    have h0 : 0 ≤ ‖a w‖ := norm_nonneg _
    have h1 : τ * (3 * (‖a w‖ + 1)) ≤ δ := by
      rwa [le_div_iff₀ (by positivity)] at hτ5
    nlinarith
  clear_value τ
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro U g hcore hUW hinv hfa
  have hgp : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ C ∧ ‖g x‖ ≤ R} := by
    intro R
    refine (hp (R + 1)).subset ?_
    rintro x ⟨hx, hx'⟩
    refine ⟨hx, ?_⟩
    have h1 := hcore.close x hx
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := norm_add_le (g x) (f x - g x)
    simp only [add_sub_cancel] at h2
    linarith
  let K1 : Set X := closedBall p (3 * r / 2) \ U
  have hK1 : IsCompact K1 := (isCompact_closedBall _ _).diff hcore.opn
  have hK1C : K1 ⊆ C := fun x hx => hBC (closedBall_subset_closedBall (by linarith) hx.1)
  have hgu := (isCompact_closedBall p (3 * r)).uniformContinuousOn_of_continuous (hcore.cont.mono hBC)
  rw [Metric.uniformContinuousOn_iff] at hgu
  obtain ⟨η₁, hη₁, hgu⟩ := hgu (δ / 3) (by positivity)
  let η : ℝ := min (min (r / 2) (δ / 3)) (min η₁ (η₀ / 2))
  have hη0 : 0 < η := by simp only [η, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> positivity
  have hηr : η ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : η ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  clear_value η
  obtain ⟨θ₁, hθ₁, hiu⟩ := inv_uc hC hcore.cont hcore.inj hgp hK1 hK1C hη0
  let θ : ℝ := min η (min θ₁ (r / (2 * (‖L‖ + 1))))
  have hL0 : 0 ≤ ‖L‖ := norm_nonneg _
  have hθ0 : 0 < θ := by simp only [θ, lt_min_iff]; refine ⟨hη0, hθ₁, ?_⟩; positivity
  have hθη : θ ≤ η := min_le_left _ _
  have hθ1 : θ ≤ θ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hθL : ‖L‖ * θ ≤ r / 2 := by
    have h1 : θ ≤ r / (2 * (‖L‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  clear_value θ
  let F : Set X := closedBall p (2 * r) \ U
  have hFW : F ⊆ W := fun x hx => hb (closedBall_subset_closedBall (by linarith) hx.1)
  let N : Set X := {x | ∃ q ∈ F, ∃ t : ℝ, 0 ≤ t ∧ x = q + t • w}
  let N' : Set Y := {v | ∃ q ∈ F, ∃ t : ℝ, 0 ≤ t ∧ v = a q + b + t • a w}
  obtain ⟨ψ, hψs, hψ01, hψ1, hψn, hψm⟩ := cut N w (by
    rintro x ⟨q, hq, t, ht, rfl⟩ s hs
    exact ⟨q, hq, t + s, by positivity, by rw [add_smul]; abel⟩) hθ0
  obtain ⟨ψ', hψs', hψ01', hψ1', hψn', hψm'⟩ := cut N' (a w) (by
    rintro x ⟨q, hq, t, ht, rfl⟩ s hs
    exact ⟨q, hq, t + s, by positivity, by rw [add_smul]; abel⟩) hθ0
  let κ : Y → ℝ := fun v => χ (L (v - b))
  have hκs : ContDiff ℝ ∞ κ := hχs.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hκd : ∀ v, -M ≤ fderiv ℝ κ v (a w) := by
    intro v
    have h1 : HasFDerivAt (fun v => L (v - b)) L v := by
      have h0 : HasFDerivAt (fun v => L (v - b)) (L.comp (ContinuousLinearMap.id ℝ Y)) v :=
        (L.hasFDerivAt (x := v - b)).comp v ((hasFDerivAt_id v).sub_const b)
      rwa [ContinuousLinearMap.comp_id] at h0
    have h2 : HasFDerivAt κ ((fderiv ℝ χ (L (v - b))).comp L) v :=
      ((hχs.differentiable (by simp)) _).hasFDerivAt.comp v h1
    rw [h2.fderiv, ContinuousLinearMap.comp_apply, hL]
    exact hχd _
  let μ : X → ℝ := fun x => τ * (ψ x * χ x)
  let lam : Y → ℝ := fun v => τ * (ψ' v * κ v)
  have hbnd : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ τ * (s * t) ∧ τ * (s * t) ≤ τ := by
    intro s t h1 h2 h3 h4
    refine ⟨by positivity, ?_⟩
    have : s * t ≤ 1 := mul_le_one₀ h2 h3 h4
    nlinarith
  have hμb : ∀ x, 0 ≤ μ x ∧ μ x ≤ τ := fun x => hbnd _ _ (hψ01 x).1 (hψ01 x).2 (hχ0 x) (hχ1 x)
  have hlb : ∀ v, 0 ≤ lam v ∧ lam v ≤ τ := fun x => hbnd _ _ (hψ01' x).1 (hψ01' x).2 (hχ0 _) (hχ1 _)
  obtain ⟨H, hH, hHs, hHs', hHi, hHi', hHm⟩ := shear w μ (contDiff_const.mul (hψs.mul hχs)) τ
    (fun x => abs_le.2 ⟨by linarith [(hμb x).1], (hμb x).2⟩)
    (dmu w ψ χ hψs hχs hψ01 hψm hχ0 hM0 hχd hτ0.le hτM)
  obtain ⟨E, hE, hEs, hEs', hEi, hEi', hEm⟩ := shear (a w) lam (contDiff_const.mul (hψs'.mul hκs)) τ
    (fun x => abs_le.2 ⟨by linarith [(hlb x).1], (hlb x).2⟩)
    (dmu (a w) ψ' κ hψs' hκs hψ01' hψm' (fun v => hχ0 _) hM0 hκd hτ0.le hτM)
  -- support claims
  have c1 : ∀ x, μ x ≠ 0 → ∃ k ∈ K1, dist x k < θ := by
    intro x hx
    have h1 : ψ x ≠ 0 := by rintro h; exact hx (by simp [μ, h])
    have h2 : χ x ≠ 0 := by rintro h; exact hx (by simp [μ, h])
    obtain ⟨z, ⟨q, hq, t, ht, rfl⟩, hz⟩ := hψn x h1
    have h3 := mem_ball.1 (hχsupp x h2)
    have h4 : q + t • w ∈ closedBall p (3 * r / 2) := by
      rw [mem_closedBall]
      have := dist_triangle_left (q + t • w) p x
      linarith
    exact ⟨_, ⟨h4, hinv q (hFW hq) hq.2 t ht (hb (closedBall_subset_closedBall (by linarith) h4))⟩, hz⟩
  have c2 : ∀ v, lam v ≠ 0 → ∃ k ∈ K1, dist v (g k) < θ := by
    intro v hv
    have h1 : ψ' v ≠ 0 := by rintro h; exact hv (by simp [lam, h])
    have h2 : χ (L (v - b)) ≠ 0 := by
      rintro h; exact hv (by show τ * (ψ' v * χ (L (v - b))) = 0; rw [h]; simp)
    obtain ⟨z, ⟨q, hq, t, ht, rfl⟩, hz⟩ := hψn' v h1
    have h3 := mem_ball.1 (hχsupp _ h2)
    have h5 : a q + b + t • a w = a (q + t • w) + b := by rw [map_add, map_smul]; abel
    rw [h5] at hz
    have h6 : dist (L (v - b)) (q + t • w) ≤ r / 2 := by
      have : L (v - b) - (q + t • w) = L (v - (a (q + t • w) + b)) := by
        conv_lhs => rw [← hL (q + t • w), ← map_sub]
        congr 1; abel
      rw [dist_eq_norm, this]
      refine (L.le_opNorm _).trans ?_
      rw [← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hz.le hL0).trans hθL
    have h4 : q + t • w ∈ closedBall p (3 * r / 2) := by
      rw [mem_closedBall]
      have := dist_triangle_left (q + t • w) p (L (v - b))
      linarith
    have h4' : q + t • w ∈ closedBall p (3 * r) := closedBall_subset_closedBall (by linarith) h4
    have h7 := hinv q (hFW hq) hq.2 t ht (hb h4')
    refine ⟨_, ⟨h4, h7⟩, ?_⟩
    rw [hcore.eqf _ (hBC h4') h7, hfa _ (mem_ball.2 (by
      have := mem_closedBall.1 h4; linarith : dist (q + t • w) p < 3 * r)) h7]
    exact hz
  have c3 : ∀ y ∈ C, (μ y ≠ 0 ∨ lam (g y) ≠ 0) → ∃ k ∈ K1, dist y k < η := by
    rintro y hy (h | h)
    · obtain ⟨k, hk, hk'⟩ := c1 y h
      exact ⟨k, hk, hk'.trans_le hθη⟩
    · obtain ⟨k, hk, hk'⟩ := c2 _ h
      exact ⟨k, hk, hiu y hy k hk (hk'.trans_le hθ1)⟩
  have c3' : ∀ y ∈ C, y ∉ ball p (3 * r) → μ y = 0 ∧ lam (g y) = 0 := by
    intro y hy hyb
    by_contra hcon
    rw [not_and_or] at hcon
    obtain ⟨k, hk, hk'⟩ := c3 y hy hcon
    apply hyb
    have := mem_closedBall.1 hk.1
    have := dist_triangle y k p
    rw [mem_ball]; linarith
  have c4 : ∀ z ∈ W, z ∉ U → μ z = τ * χ z := by
    intro z hz hzU
    by_cases h : χ z = 0
    · simp [μ, h]
    · have h1 := hχsupp z h
      have : ψ z = 1 := hψ1 z ⟨z, ⟨ball_subset_closedBall (ball_subset_ball (by linarith) h1), hzU⟩,
        0, le_rfl, by simp⟩
      simp [μ, this]
  have c5 : ∀ z ∈ ball p (3 * r), z ∉ U → lam (g z) = τ * χ z ∧ g z = a z + b := by
    intro z hz hzU
    have h0 : g z = a z + b := by
      rw [hcore.eqf z (hBC (ball_subset_closedBall hz)) hzU, hfa z hz hzU]
    refine ⟨?_, h0⟩
    have h2 : κ (g z) = χ z := by simp [κ, h0, hL]
    by_cases h : χ z = 0
    · simp [lam, h2, h]
    · have h1 := hχsupp z h
      have : ψ' (g z) = 1 := hψ1' _ ⟨z, ⟨ball_subset_closedBall (ball_subset_ball (by linarith) h1), hzU⟩,
        0, le_rfl, by simp [h0]⟩
      simp [lam, this, h2]
  have hoff : ∀ x, x ∉ ball p r → H x = x := by
    intro x hx
    have : χ x = 0 := by by_contra h; exact hx (hχsupp x h)
    rw [hH]; simp [μ, this]
  have hbW : ball p r ⊆ W := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hb
  have hHW : ∀ x, H x ∈ W ↔ x ∈ W := mem_iff_of_id_off H.toEquiv hbW hoff
  have hHC : ∀ x, H x ∈ C ↔ x ∈ C := mem_iff_of_id_off H.toEquiv (hbW.trans hWC) hoff
  have hdist : ∀ x, dist (H x) x ≤ τ := by
    intro x
    rw [hH, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg (hμb x).1]
    exact (hμb x).2
  let U' : Set X := H '' U
  let g' : X → Y := fun x => E (g (H.symm x))
  have hrel : Rel C W f U g g' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := H.surjective x
    have hy : y ∈ C := (hHC y).1 hx
    have hg'y : g' (H y) = g y + lam (g y) • a w := by simp [g', hE]
    by_cases h : μ y ≠ 0 ∨ lam (g y) ≠ 0
    · right
      obtain ⟨k, hk, hk'⟩ := c3 y hy h
      have hd1 := hdist y
      have hkb := mem_closedBall.1 hk.1
      have hkb' : k ∈ closedBall p (3 * r) := closedBall_subset_closedBall (by linarith) hk.1
      have hyb : y ∈ closedBall p (3 * r) := by
        have := dist_triangle y k p
        rw [mem_closedBall]; linarith
      have hxk : dist (H y) k ≤ η + τ := by
        have := dist_triangle (H y) y k; linarith
      have hxk' : dist (H y) k < η₀ := by
        have := dist_triangle (H y) y k; linarith
      have hxb : H y ∈ closedBall p (3 * r) := by
        have := dist_triangle (H y) k p
        rw [mem_closedBall]; linarith
      refine ⟨?_, k, hb hkb', hk.2, by linarith⟩
      have e1 : dist (g' (H y)) (g y) ≤ δ / 3 := by
        rw [hg'y, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hlb _).1]
        exact (mul_le_mul_of_nonneg_right (hlb _).2 (norm_nonneg _)).trans hτw
      have e2 : dist (g y) (g k) < δ / 3 := hgu y hyb k hkb' (hk'.trans_le hη1)
      have e3 : dist (f (H y)) (f k) < δ / 3 := hfu _ hxb k hkb' hxk'
      rw [← hcore.eqf k (hBC hkb') hk.2, dist_comm] at e3
      have := dist_triangle4 (g' (H y)) (g y) (g k) (f (H y))
      linarith
    · left
      push Not at h
      rw [hg'y, h.2]
      have : H y = y := by rw [hH, h.1]; simp
      rw [this]; simp
  have hInv' : Inv W U' w := by
    intro x hx hxU t ht hxt hcon
    obtain ⟨y, hyU, hy⟩ := hcon
    obtain ⟨z, rfl⟩ := H.surjective x
    have hzU : z ∉ U := fun h => hxU (mem_image_of_mem _ h)
    have hzW : z ∈ W := (hHW z).1 hx
    have hyW : y ∈ W := hUW hyU
    have h1 : y = z + (μ z + t - μ y) • w := by
      rw [hH, hH] at hy
      have : y = z + μ z • w + t • w - μ y • w := by rw [← hy]; abel
      refine this.trans ?_
      rw [sub_smul, add_smul]; abel
    have h2 : 0 ≤ μ z + t - μ y := by
      apply hHm z
      rw [← h1]; linarith
    exact hinv z hzW hzU _ h2 (h1 ▸ hyW) (h1 ▸ hyU)
  have hlast : ∀ x ∈ W, x ∉ U' → ∃ z ∈ W, z ∉ U ∧ H z = x ∧ x = z + (τ * χ z) • w := by
    intro x hx hxU
    obtain ⟨z, rfl⟩ := H.surjective x
    have hzU : z ∉ U := fun h => hxU (mem_image_of_mem _ h)
    have hzW : z ∈ W := (hHW z).1 hx
    exact ⟨z, hzW, hzU, rfl, by rw [hH, c4 z hzW hzU]⟩
  have hU'W : U' ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hHW y).2 (hUW hy)
  have hUU' : U ⊆ U' := by
    intro x hx
    by_contra hcon
    obtain ⟨z, hz, hzU, -, hxz⟩ := hlast x (hUW hx) hcon
    refine hinv z hz hzU (τ * χ z) (mul_nonneg hτ0.le (hχ0 z)) ?_ ?_
    · rw [← hxz]; exact hUW hx
    · rw [← hxz]; exact hx
  have hmaps : ∀ x ∈ C, H.symm x ∈ C := by
    intro x hx
    rw [← hHC, H.apply_symm_apply]; exact hx
  have hmapsU : ∀ x ∈ U', H.symm x ∈ U := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [H.symm_apply_apply]
  refine ⟨U', g', ⟨H.isOpenMap _ hcore.opn, hU'W.trans hWC, ?_, ?_, ?_, ?_, ?_, ?_⟩, hUU', hU'W, hInv', hrel, ?_⟩
  · exact E.continuous.comp_continuousOn (hcore.cont.comp H.symm.continuous.continuousOn hmaps)
  · intro x hx y hy hxy
    exact H.symm.injective (hcore.inj (hmaps x hx) (hmaps y hy) (E.injective hxy))
  · intro x hx hxU
    obtain ⟨y, rfl⟩ := H.surjective x
    have hyU : y ∉ U := fun h => hxU (mem_image_of_mem _ h)
    have hy : y ∈ C := (hHC y).1 hx
    have hg'y : g' (H y) = g y + lam (g y) • a w := by simp [g', hE]
    by_cases hyb : y ∈ ball p (3 * r)
    · have hyW : y ∈ W := hb (ball_subset_closedBall hyb)
      obtain ⟨h1, h2⟩ := c5 y hyb hyU
      have h3 : H y = y + (τ * χ y) • w := by rw [hH, c4 y hyW hyU]
      have hHyU : H y ∉ U := by
        rw [h3]
        refine hinv y hyW hyU _ (mul_nonneg hτ0.le (hχ0 y)) ?_
        rw [← h3]; exact (hHW y).2 hyW
      have h4 : H y ∈ ball p (3 * r) := by
        by_cases h : χ y = 0
        · rw [h3, h]; simpa using hyb
        · have h5 := mem_ball.1 (hχsupp y h)
          have := dist_triangle (H y) y p
          have := hdist y
          rw [mem_ball]; linarith
      rw [hg'y, h1, h2, hfa _ h4 hHyU, h3]
      simp only [map_add, map_smul]; abel
    · obtain ⟨h1, h2⟩ := c3' y hy hyb
      have h3 : H y = y := by rw [hH, h1]; simp
      rw [hg'y, h2, h3, hcore.eqf y hy hyU]; simp
  · exact hEs.comp_contDiffOn (hcore.smooth.comp hHs'.contDiffOn hmapsU)
  · intro x hx
    have hyU := hmapsU x hx
    have d1 : HasFDerivAt H.symm (fderiv ℝ H.symm x) x := (hHs'.differentiable (by simp) x).hasFDerivAt
    have d2 : HasFDerivAt g (fderiv ℝ g (H.symm x)) (H.symm x) :=
      ((hcore.smooth.contDiffAt (hcore.opn.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
    have d3 : HasFDerivAt E (fderiv ℝ E (g (H.symm x))) (g (H.symm x)) :=
      (hEs.differentiable (by simp) _).hasFDerivAt
    have d4 : HasFDerivAt g' _ x := d3.comp x (d2.comp x d1)
    rw [d4.fderiv]
    exact (hEi _).comp ((hcore.imm _ hyU).comp (hHi' x))
  · intro x hx
    rcases hrel x hx with h | h
    · rw [h]; exact hcore.close x hx
    · exact h.1.trans hδ1
  · intro x hx hxU
    obtain ⟨z, hz, hzU, -, hxz⟩ := hlast x hx hxU
    refine ⟨z, hz, hzU, τ * χ z, mul_nonneg hτ0.le (hχ0 z), ?_, hxz, ?_⟩
    · nlinarith [hχ1 z]
    · intro h
      have : χ z = 1 := χ.one_of_mem_closedBall h
      rw [this, mul_one]

theorem push {C W : Set X} {f : X → Y} (hC : IsClosed C) (hf : ContinuousOn f C)
    (hp : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ C ∧ ‖f x‖ ≤ R}) (hWC : W ⊆ C)
    {p w : X} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : ‖w‖ = 1)
    (hb : closedBall p (3 * r) ⊆ W) (a : X →L[ℝ] Y) (b : Y) (ha : Injective a)
    {t₀ s₀ : ℝ} (ht₀ : 0 < t₀) (ht₀r : t₀ ≤ r / 8) (hs₀r : s₀ ≤ r / 8)
    {U : Set X} {g : X → Y} (hcore : Core C f U g) (hUW : U ⊆ W) (hinv : Inv W U w)
    (hfa : ∀ x ∈ ball p (3 * r), x ∉ U → f x = a x + b) (hball : ball (p - t₀ • w) s₀ ⊆ U) :
    ∃ U' g', Core C f U' g' ∧ U ⊆ U' ∧ U' ⊆ W ∧ Inv W U' w ∧ Rel C W f U g g' δ ∧
      ball p s₀ ⊆ U' := by
  obtain ⟨τ, hτ0, hτr, hstep⟩ := step hC hf hp hWC hr hδ hδ1 hw hb a b ha
  have key : ∀ N : ℕ, ∃ U' g', Core C f U' g' ∧ U ⊆ U' ∧ U' ⊆ W ∧ Inv W U' w ∧ Rel C W f U g g' δ ∧
      ∀ x ∈ W, x ∉ U' → ∀ s : ℝ, 0 ≤ s → s ≤ N * τ → dist x p + s ≤ r / 4 → x - s • w ∉ U := by
    intro N
    induction N with
    | zero =>
      refine ⟨U, g, hcore, Subset.rfl, hUW, hinv, fun x _ => Or.inl rfl, ?_⟩
      intro x hx hxU s hs hs' _
      have : s = 0 := by simp at hs'; linarith
      simpa [this] using hxU
    | succ N ih =>
      obtain ⟨U₁, g₁, h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨U₂, g₂, k1, k2, k3, k4, k5, k6⟩ := hstep U₁ g₁ h1 h3 h4
        (fun x hx hxU => hfa x hx (fun h => hxU (h2 h)))
      refine ⟨U₂, g₂, k1, h2.trans k2, k3, k4, ?_, ?_⟩
      · intro x hx
        rcases k5 x hx with h | ⟨h, z, hz, hzU, hz'⟩
        · rw [h]; exact h5 x hx
        · exact Or.inr ⟨h, z, hz, fun h' => hzU (h2 h'), hz'⟩
      · intro x hx hxU s hs hsN hsr
        obtain ⟨z, hz, hzU, c, hc0, hcτ, hxz, hc⟩ := k6 x hx hxU
        have hd : dist z x ≤ c := by
          rw [hxz, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hw, mul_one,
            Real.norm_of_nonneg hc0]
        have hzp : dist z p ≤ dist x p + c := by linarith [dist_triangle z x p]
        have hcτ' : c = τ := by
          apply hc; rw [mem_closedBall]; linarith
        subst hcτ'
        by_cases hsc : c ≤ s
        · have := h6 z hz hzU (s - c) (by linarith) (by push_cast at hsN; linarith) (by linarith)
          have e : x - s • w = z - (s - c) • w := by rw [hxz, sub_smul]; abel
          rwa [e]
        · push Not at hsc
          have e : x - s • w = z + (c - s) • w := by rw [hxz, sub_smul]; abel
          rw [e]
          refine hinv z hz (fun h => hzU (h2 h)) (c - s) (by linarith) (hb ?_)
          rw [mem_closedBall]
          have : dist (z + (c - s) • w) z = c - s := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith)]
          have := dist_triangle (z + (c - s) • w) z p
          linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (t₀ / τ)
  rw [div_le_iff₀ hτ0] at hN
  obtain ⟨U', g', h1, h2, h3, h4, h5, h6⟩ := key N
  refine ⟨U', g', h1, h2, h3, h4, h5, ?_⟩
  intro x hx
  by_contra hcon
  have hx' := mem_ball.1 hx
  refine h6 x (hb ?_) hcon t₀ ht₀.le hN (by linarith) (hball ?_)
  · rw [mem_closedBall]; linarith
  · rw [mem_ball, dist_sub_right]; exact hx'

theorem lowest {U : Set X} (hU : IsOpen U) {z w : X} (hz : z ∉ U) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (h1 : z - t₁ • w ∈ U) :
    ∃ t : ℝ, 0 ≤ t ∧ t < t₁ ∧ z - t • w ∉ U ∧ ∀ s : ℝ, t < s → s ≤ t₁ → z - s • w ∈ U := by
  let A : Set ℝ := Icc 0 t₁ ∩ (fun t : ℝ => z - t • w) ⁻¹' Uᶜ
  have hA : IsCompact A := isCompact_Icc.inter_right (hU.isClosed_compl.preimage (by fun_prop))
  obtain ⟨t, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := hA.exists_isGreatest ⟨0, ⟨le_rfl, ht₁⟩, by simpa using hz⟩
  refine ⟨t, h2, lt_of_le_of_ne h3 ?_, h4, ?_⟩
  · rintro rfl; exact h4 h1
  · intro s hs hs'
    by_contra hcon
    have := h5 ⟨⟨h2.trans hs.le, hs'⟩, hcon⟩
    linarith

theorem baire_pt {ι : Type*} [Countable ι] {W U : Set X} (hW : IsOpen W) (hU : IsOpen U) (hUW : U ⊆ W)
    (hWc : Convex ℝ W) {w : X} (hw : ‖w‖ = 1) (hinv : Inv W U w) (S : ι → Set X)
    (hSc : ∀ i, IsClosed (S i)) (hSv : ∀ i, Convex ℝ (S i)) (hcov : W ⊆ ⋃ i, S i)
    (hlf : ∀ x ∈ W, ∃ t ∈ 𝓝 x, {i | (S i ∩ t).Nonempty}.Finite)
    (hreach : ∀ x ∈ W, ∃ t : ℝ, 0 ≤ t ∧ x - t • w ∈ U) (hne : ∃ x ∈ W, x ∉ U) :
    ∃ p ∈ W, p ∉ U ∧ ∃ i, ∃ r : ℝ, 0 < r ∧ closedBall p (3 * r) ⊆ W ∧
      (∀ x ∈ ball p (3 * r), x ∉ U → x ∈ S i) ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ r / 8 ∧ p - t₀ • w ∈ U := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have hnw : ∀ (x : X) (t : ℝ), 0 ≤ t → dist (x - t • w) x = t := by
    intro x t ht
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hw, mul_one, Real.norm_of_nonneg ht]
  obtain ⟨z, hz, hzU⟩ := hne
  obtain ⟨t₁, ht₁, hzt⟩ := hreach z hz
  obtain ⟨ts, hts0, hts1, hp0U, hts⟩ := lowest hU hzU ht₁ hzt
  set p₀ := z - ts • w with hp0
  have hp0W : p₀ ∈ W := by
    have h1 : z - t₁ • w ∈ W := hUW hzt
    have h2 := hWc hz h1 (a := 1 - ts / t₁) (b := ts / t₁)
      (by rw [sub_nonneg]; exact div_le_one_of_le₀ hts1.le ht₁) (by positivity) (by ring)
    convert h2 using 1
    have h3 : t₁ ≠ 0 := by linarith
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ h3, sub_smul, one_smul, hp0]; abel
  obtain ⟨ρ₀, hρ₀, hρ₀W⟩ := Metric.isOpen_iff.1 hW p₀ hp0W
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ ρ₀ ∧ ρ ≤ t₁ - ts :=
    ⟨min (ρ₀ / 2) (t₁ - ts), lt_min (by positivity) (by linarith),
      by linarith [min_le_left (ρ₀ / 2) (t₁ - ts)], min_le_right _ _⟩
  have hρW : ∀ x, dist x p₀ < 2 * ρ → x ∈ W := fun x hx => hρ₀W (mem_ball.2 (by linarith))
  have hun : ∀ n : ℕ, 0 < ρ / (n + 1) ∧ ρ / (n + 1) ≤ ρ := by
    intro n
    refine ⟨by positivity, div_le_self hρ.le (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hulim : Filter.Tendsto (fun n : ℕ => ρ / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ
  let L : Set X := ball p₀ ρ ∩ Uᶜ ∩ ⋂ n : ℕ, {x | x - (ρ / (n + 1)) • w ∈ U}
  have hLG : IsGδ L := by
    refine (isOpen_ball.isGδ.inter hU.isClosed_compl.isGδ).inter (IsGδ.iInter_of_isOpen fun n => ?_)
    exact hU.preimage (by fun_prop : Continuous fun x : X => x - (ρ / ((n : ℝ) + 1)) • w)
  have hp0L : p₀ ∈ L := by
    refine ⟨⟨mem_ball_self hρ, hp0U⟩, mem_iInter.2 fun n => ?_⟩
    have := hts (ts + ρ / (n + 1)) (by linarith [(hun n).1]) (by linarith [(hun n).2])
    change p₀ - (ρ / (n + 1)) • w ∈ U
    rw [hp0, sub_sub, ← add_smul]; exact this
  have hB : BaireSpace L := hLG.baireSpace_of_t2Space_locallyCompactSpace
  have hNe : Nonempty L := ⟨⟨p₀, hp0L⟩⟩
  have hLW : ∀ x ∈ L, x ∈ W := fun x hx => hρW x (by have := mem_ball.1 hx.1.1; linarith)
  let T : ι × ℕ → Set X := fun q => {x | ∀ t ∈ Icc (0 : ℝ) (1 / (q.2 + 1)), x + t • w ∈ S q.1}
  have hTc : ∀ q, IsClosed (T q) := by
    intro q
    have : T q = ⋂ t ∈ Icc (0 : ℝ) (1 / (q.2 + 1)), (fun x : X => x + t • w) ⁻¹' S q.1 := by
      ext x; simp [T]
    rw [this]
    exact isClosed_biInter fun t _ => (hSc q.1).preimage (by fun_prop)
  have hTcov : ∀ x ∈ W, ∃ q, x ∈ T q := by
    intro x hx
    obtain ⟨t, ht, hfin⟩ := hlf x hx
    have hlim : Filter.Tendsto (fun n : ℕ => x + (1 / ((n : ℝ) + 1)) • w) Filter.atTop (𝓝 x) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w).const_add x
      simpa using this
    have hex : ∃ i, ∃ᶠ n : ℕ in Filter.atTop, x + (1 / ((n : ℝ) + 1)) • w ∈ S i := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ᶠ n : ℕ in Filter.atTop, ∀ i ∈ {i | (S i ∩ t).Nonempty},
          x + (1 / ((n : ℝ) + 1)) • w ∉ S i :=
        (Filter.eventually_all_finite hfin).2 fun i _ => by simpa using hcon i
      have h2 := hlim.eventually (Filter.inter_mem ht (hW.mem_nhds hx))
      obtain ⟨n, h3, h4⟩ := (h1.and h2).exists
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov h4.2)
      exact h3 i ⟨_, hi, h4.1⟩ hi
    obtain ⟨i, hi⟩ := hex
    have hxi : x ∈ S i := (hSc i).mem_of_frequently_of_tendsto hi hlim
    obtain ⟨n, hn⟩ := hi.exists
    refine ⟨(i, n), fun s hs => ?_⟩
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    have h2 := hSv i hxi hn (a := 1 - s * (n + 1)) (b := s * (n + 1)) (by
      have := hs.2
      rw [le_div_iff₀ hn0] at this
      linarith) (mul_nonneg hs.1 hn0.le) (by ring)
    convert h2 using 1
    rw [smul_add, smul_smul, sub_smul, one_smul]
    have : s * ((n : ℝ) + 1) * (1 / (n + 1)) = s := by field_simp
    rw [this]; abel
  obtain ⟨q, ⟨p, hpL⟩, hpi⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun q => ((↑) : L → X) ⁻¹' T q) (fun q => (hTc q).preimage continuous_subtype_val) (by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      exact hTcov x (hLW x x.2))
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hpi
  obtain ⟨ε, hε, hεT⟩ := hpi
  have hpp : dist p p₀ < ρ := mem_ball.1 hpL.1.1
  have hpU : p ∉ U := hpL.1.2
  have hpn : ∀ n : ℕ, p - (ρ / (n + 1)) • w ∈ U := fun n => mem_iInter.1 hpL.2 n
  have hq0 : (0 : ℝ) < 1 / ((q.2 : ℝ) + 1) := by positivity
  obtain ⟨m, hm⟩ := (hulim.eventually (gt_mem_nhds
    (lt_min hq0 (lt_min (half_pos hε) (half_pos (sub_pos.2 hpp)))))).exists
  set s := ρ / ((m : ℝ) + 1) with hs
  have hs0 : 0 < s := (hun m).1
  have hs1 : s < 1 / ((q.2 : ℝ) + 1) := hm.trans_le (min_le_left _ _)
  have hs2 : s < ε / 2 := hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : s < (ρ - dist p p₀) / 2 := hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε₂, hε₂, hε₂U⟩ := Metric.isOpen_iff.1 hU _ (hpn m)
  obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r ≤ ε₂ ∧ 3 * r ≤ ε / 2 ∧ 3 * r ≤ (ρ - dist p p₀) / 2 := by
    refine ⟨min ε₂ (min (ε / 2) ((ρ - dist p p₀) / 2)) / 3, ?_, ?_, ?_, ?_⟩
    · have : 0 < min ε₂ (min (ε / 2) ((ρ - dist p p₀) / 2)) :=
        lt_min hε₂ (lt_min (half_pos hε) (half_pos (sub_pos.2 hpp)))
      positivity
    · linarith [min_le_left ε₂ (min (ε / 2) ((ρ - dist p p₀) / 2))]
    · linarith [min_le_right ε₂ (min (ε / 2) ((ρ - dist p p₀) / 2)), min_le_left (ε / 2) ((ρ - dist p p₀) / 2)]
    · linarith [min_le_right ε₂ (min (ε / 2) ((ρ - dist p p₀) / 2)), min_le_right (ε / 2) ((ρ - dist p p₀) / 2)]
  refine ⟨p, hLW p hpL, hpU, q.1, r, hr, ?_, ?_, ?_⟩
  · intro x hx
    have := mem_closedBall.1 hx
    exact hρW x (by linarith [dist_triangle x p p₀, dist_nonneg (x := p) (y := p₀)])
  · intro x hx hxU
    have hx' := mem_ball.1 hx
    have hxs : x - s • w ∈ U := hε₂U (by rw [mem_ball, dist_sub_right]; linarith)
    obtain ⟨t, ht0, hts', htU, htl⟩ := lowest hU hxU hs0.le hxs
    have hd1 := hnw x t ht0
    have hd2 : dist (x - t • w) p₀ < ρ := by
      linarith [dist_triangle4 (x - t • w) x p p₀]
    have hyL : x - t • w ∈ L := by
      refine ⟨⟨mem_ball.2 hd2, htU⟩, mem_iInter.2 fun n => ?_⟩
      change x - t • w - (ρ / (n + 1)) • w ∈ U
      have hu := hun n
      by_cases h : t + ρ / (n + 1) ≤ s
      · have := htl (t + ρ / (n + 1)) (by linarith) h
        rwa [sub_sub, ← add_smul]
      · push Not at h
        by_contra hcon
        have hin : x - t • w - (ρ / (n + 1)) • w ∈ W := by
          apply hρW
          have := hnw (x - t • w) (ρ / (n + 1)) hu.1.le
          linarith [dist_triangle (x - t • w - (ρ / ((n : ℝ) + 1)) • w) (x - t • w) p₀]
        have e : x - t • w - (ρ / (n + 1)) • w + (t + ρ / (n + 1) - s) • w = x - s • w := by
          rw [sub_smul, add_smul]; abel
        have := hinv _ hin hcon (t + ρ / (n + 1) - s) (by linarith) (by rw [e]; exact hUW hxs)
        rw [e] at this
        exact this hxs
    have hyT : (⟨x - t • w, hyL⟩ : L) ∈ ((↑) : L → X) ⁻¹' T q := by
      apply hεT
      rw [mem_ball, Subtype.dist_eq]
      change dist (x - t • w) p < ε
      linarith [dist_triangle (x - t • w) x p]
    have := hyT t ⟨ht0, by linarith⟩
    simpa using this
  · obtain ⟨n, hn⟩ := (hulim.eventually (gt_mem_nhds (show (0 : ℝ) < r / 8 by positivity))).exists
    exact ⟨_, (hun n).1, hn.le, hpn n⟩

theorem greedy {α : Type*} (r : α → α → Prop) (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
    (φ : α → ℝ) (hm : ∀ a b, r a b → φ a ≤ φ b) (B : ℝ) (hB : ∀ a, φ a ≤ B)
    (hs : ∀ s : ℕ → α, (∀ n, r (s n) (s (n + 1))) → ∃ u, ∀ n, r (s n) u) (a : α) :
    ∃ m, r a m ∧ ∀ b, r m b → φ b ≤ φ m := by
  have step : ∀ x, ∃ y, r x y ∧ ∀ z, r x z → φ z - φ x ≤ 2 * (φ y - φ x) := by
    intro x
    let A : Set ℝ := φ '' {z | r x z}
    have hA : A.Nonempty := ⟨_, mem_image_of_mem φ (hr x)⟩
    have hAb : BddAbove A := ⟨B, by rintro _ ⟨z, -, rfl⟩; exact hB z⟩
    have h1 : φ x ≤ sSup A := le_csSup hAb (mem_image_of_mem φ (hr x))
    rcases h1.eq_or_lt with h | h
    · refine ⟨x, hr x, fun z hz => ?_⟩
      have := le_csSup hAb (mem_image_of_mem φ hz)
      linarith
    · obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := exists_lt_of_lt_csSup hA (show (sSup A + φ x) / 2 < sSup A by linarith)
      refine ⟨y, hy, fun z hz => ?_⟩
      have := le_csSup hAb (mem_image_of_mem φ hz)
      linarith
  choose nx h1 h2 using step
  let s : ℕ → α := fun n => nx^[n] a
  have hs1 : ∀ n, s (n + 1) = nx (s n) := fun n => Function.iterate_succ_apply' nx n a
  obtain ⟨u, hu⟩ := hs s (fun n => by rw [hs1]; exact h1 _)
  refine ⟨u, hu 0, fun b hb => ?_⟩
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, φ a + n * ((φ b - φ u) / 2) ≤ φ (s n) := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have h3 := h2 (s n) b (ht _ _ _ (hu n) hb)
      have h4 := hm _ _ (hu n)
      rw [hs1]; push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - φ a) / ((φ b - φ u) / 2))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n, hB (s n)]

theorem Rel.mono {C W : Set X} {f : X → Y} {U : Set X} {g g' : X → Y} {δ δ' : ℝ}
    (h : Rel C W f U g g' δ) (hd : δ ≤ δ') : Rel C W f U g g' δ' := by
  intro x hx
  rcases h x hx with h | ⟨h, z, hz, hzU, hz'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h.trans hd, z, hz, hzU, hz'.trans hd⟩

theorem Rel.trans {C W : Set X} {f : X → Y} {U U' : Set X} {g g' g'' : X → Y} {a b c : ℝ}
    (h : Rel C W f U g g' (b - a)) (h' : Rel C W f U' g' g'' (c - b)) (hU : U ⊆ U') (hab : a ≤ b)
    (hbc : b ≤ c) : Rel C W f U g g'' (c - a) := by
  intro x hx
  rcases h' x hx with h1 | ⟨h1, z, hz, hzU, hz'⟩
  · rw [h1]; exact h.mono (by linarith) x hx
  · exact Or.inr ⟨by linarith, z, hz, fun h => hzU (hU h), by linarith⟩

theorem lim_seq {C W : Set X} {f : X → Y} (hf : ContinuousOn f C) {w : X} (φ : Set X → ℝ)
    (hφm : ∀ U U', U ⊆ U' → φ U ≤ φ U') (B : ℝ) (hφB : ∀ U, φ U ≤ B)
    (U : ℕ → Set X) (g : ℕ → X → Y) (h1 : ∀ n, Core C f (U n) (g n)) (h2 : ∀ n, U n ⊆ W)
    (h3 : ∀ n, Inv W (U n) w)
    (h4 : ∀ n, U n ⊆ U (n + 1) ∧ Rel C W f (U n) (g n) (g (n + 1)) (φ (U (n + 1)) - φ (U n))) :
    ∃ U' g', Core C f U' g' ∧ U' ⊆ W ∧ Inv W U' w ∧
      ∀ n, U n ⊆ U' ∧ Rel C W f (U n) (g n) g' (φ U' - φ (U n)) := by
  have hU : Monotone U := monotone_nat_of_le_succ fun n => (h4 n).1
  have ha : Monotone (fun n => φ (U n)) := fun n m h => hφm _ _ (hU h)
  have hrel : ∀ n k, Rel C W f (U n) (g n) (g (n + k)) (φ (U (n + k)) - φ (U n)) := by
    intro n k
    induction k with
    | zero => intro x _; exact Or.inl rfl
    | succ k ih =>
      exact ih.trans (h4 (n + k)).2 (hU (Nat.le_add_right _ _)) (ha (Nat.le_add_right _ _))
        (ha (Nat.le_succ _))
  have hbdd : BddAbove (range fun n => φ (U n)) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hφB _⟩
  let l : ℝ := ⨆ n, φ (U n)
  have hal : ∀ n, φ (U n) ≤ l := fun n => le_ciSup hbdd n
  have hlim : Filter.Tendsto (fun n => φ (U n)) Filter.atTop (𝓝 l) := tendsto_atTop_ciSup ha hbdd
  have hlim' : ∀ ε : ℝ, 0 < ε → ∀ n₀, ∃ N ≥ n₀, l - φ (U N) < ε := by
    intro ε hε n₀
    have h5 := (hlim.eventually (lt_mem_nhds (show l - ε < l by linarith))).and (Filter.eventually_ge_atTop n₀)
    obtain ⟨N, h6, h7⟩ := h5.exists
    exact ⟨N, h7, by linarith⟩
  let U' : Set X := ⋃ n, U n
  have hlU' : l ≤ φ U' := ciSup_le fun n => hφm _ _ (subset_iUnion U n)
  have hloc : ∀ y ∈ U', ∃ N, ∃ ρ : ℝ, 0 < ρ ∧ ball y ρ ⊆ U N ∧ ∀ m ≥ N, ∀ x ∈ ball y ρ, g m x = g N x := by
    intro y hy
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hy
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 (h1 n₀).opn y hn₀
    obtain ⟨N, hN, hNl⟩ := hlim' (ρ / 2) (by positivity) n₀
    have hb : ball y (ρ / 2) ⊆ U N := ((ball_subset_ball (by linarith)).trans hρU).trans (hU hN)
    refine ⟨N, ρ / 2, by positivity, hb, fun m hm x hx => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rcases hrel N k x ((h1 N).sub (hb hx)) with h | ⟨-, z, -, hzU, hz⟩
    · exact h
    · exfalso
      apply hzU
      apply hU hN
      apply hρU
      have := hal (N + k)
      have h6 := mem_ball.1 hx
      rw [mem_ball]
      linarith [dist_triangle_left z y x]
  have hstab : ∀ x, ∃ N, x ∈ C → ∀ m ≥ N, g m x = g N x := by
    intro x
    by_cases hx : x ∈ U'
    · obtain ⟨N, ρ, hρ, -, h⟩ := hloc x hx
      exact ⟨N, fun _ m hm => h m hm x (mem_ball_self hρ)⟩
    · refine ⟨0, fun hxC m _ => ?_⟩
      have : ∀ n, x ∉ U n := fun n h => hx (mem_iUnion.2 ⟨n, h⟩)
      rw [(h1 m).eqf x hxC (this m), (h1 0).eqf x hxC (this 0)]
  choose Nx hNx using hstab
  let g' : X → Y := fun x => g (Nx x) x
  have hg' : ∀ x ∈ C, ∀ m ≥ Nx x, g m x = g' x := fun x hx m hm => hNx x hx m hm
  have hloc' : ∀ y ∈ U', ∃ N, ∃ ρ : ℝ, 0 < ρ ∧ ball y ρ ⊆ U N ∧ ∀ x ∈ ball y ρ, g' x = g N x := by
    intro y hy
    obtain ⟨N, ρ, hρ, hb, h⟩ := hloc y hy
    refine ⟨N, ρ, hρ, hb, fun x hx => ?_⟩
    rw [← hg' x ((h1 N).sub (hb hx)) (max N (Nx x)) (le_max_right _ _)]
    exact h _ (le_max_left _ _) x hx
  have hrel' : ∀ n, Rel C W f (U n) (g n) g' (l - φ (U n)) := by
    intro n x hx
    have h5 := hrel n (Nx x) x hx
    rw [hg' x hx (n + Nx x) (Nat.le_add_left _ _)] at h5
    have := hal (n + Nx x)
    rcases h5 with h | ⟨h, z, hz, hzU, hz'⟩
    · exact Or.inl h
    · exact Or.inr ⟨by linarith, z, hz, hzU, by linarith⟩
  have hopen : IsOpen U' := isOpen_iUnion fun n => (h1 n).opn
  have hU'C : U' ⊆ C := iUnion_subset fun n => (h1 n).sub
  have heq : ∀ x ∈ C, x ∉ U' → g' x = f x := fun x hx hxU =>
    (h1 _).eqf x hx (fun h => hxU (mem_iUnion.2 ⟨_, h⟩))
  have hev : ∀ y ∈ U', ∃ N, y ∈ U N ∧ g' =ᶠ[𝓝 y] g N := by
    intro y hy
    obtain ⟨N, ρ, hρ, hb, h⟩ := hloc' y hy
    exact ⟨N, hb (mem_ball_self hρ), Filter.eventuallyEq_of_mem (ball_mem_nhds y hρ) h⟩
  refine ⟨U', g', ⟨hopen, hU'C, ?_, ?_, heq, ?_, ?_, ?_⟩, iUnion_subset h2, ?_, ?_⟩
  · intro x hx
    by_cases hxU : x ∈ U'
    · obtain ⟨N, hN, h⟩ := hev x hxU
      have h5 : ContinuousAt (g N) x := ((h1 N).cont x hx).continuousAt
        (Filter.mem_of_superset ((h1 N).opn.mem_nhds hN) (h1 N).sub)
      exact (h5.congr h.symm).continuousWithinAt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨N, -, hN⟩ := hlim' (ε / 2) (by positivity) 0
      obtain ⟨d₁, hd₁, h5⟩ := Metric.continuousWithinAt_iff.1 ((h1 N).cont x hx) ε hε
      obtain ⟨d₂, hd₂, h6⟩ := Metric.continuousWithinAt_iff.1 (hf x hx) (ε / 2) (by positivity)
      refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun {y} hy hyx => ?_⟩
      have h7 := h5 hy (hyx.trans_le (min_le_left _ _))
      have h8 := h6 hy (hyx.trans_le (min_le_right _ _))
      rw [(h1 N).eqf x hx (fun h => hxU (mem_iUnion.2 ⟨_, h⟩))] at h7
      rw [heq x hx hxU]
      rcases hrel' N y hy with h | ⟨h, -⟩
      · rw [h]; exact h7
      · linarith [dist_triangle (g' y) (f y) (f x)]
  · intro x hx y hy hxy
    apply (h1 (max (Nx x) (Nx y))).inj hx hy
    rw [hg' x hx _ (le_max_left _ _), hg' y hy _ (le_max_right _ _)]
    exact hxy
  · intro x hx
    obtain ⟨N, hN, h⟩ := hev x hx
    exact (((h1 N).smooth.contDiffAt ((h1 N).opn.mem_nhds hN)).congr_of_eventuallyEq h).contDiffWithinAt
  · intro x hx
    obtain ⟨N, hN, h⟩ := hev x hx
    rw [h.fderiv_eq]; exact (h1 N).imm x hN
  · intro x hx; exact (h1 _).close x hx
  · intro x hx hxU t ht hxt hcon
    obtain ⟨n, hn⟩ := mem_iUnion.1 hcon
    exact h3 n x hx (fun h => hxU (mem_iUnion.2 ⟨n, h⟩)) t ht hxt hn
  · intro n
    exact ⟨subset_iUnion U n, (hrel' n).mono (by linarith)⟩

def App (C W : Set X) (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g, Core C f W g ∧ ∀ x ∈ C, dist (g x) (f x) ≤ ε

open Classical in
theorem sweep {C W : Set X} {f : X → Y} (hC : IsClosed C) (hf : ContinuousOn f C)
    (hp : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ C ∧ ‖f x‖ ≤ R}) (hWC : W ⊆ C)
    (hW : IsOpen W) (hWc : Convex ℝ W) {ι : Type*} [Countable ι] (S : ι → Set X)
    (hSc : ∀ i, IsClosed (S i)) (hSv : ∀ i, Convex ℝ (S i)) (hcov : W ⊆ ⋃ i, S i)
    (hlf : ∀ x ∈ W, ∃ t ∈ 𝓝 x, {i | (S i ∩ t).Nonempty}.Finite)
    (haff : ∀ i, ∃ (a : X →L[ℝ] Y) (b : Y), Injective a ∧ ∀ x ∈ S i, f x = a x + b)
    {w : X} (hw : ‖w‖ = 1) {W₀ : Set X} (hW₀ : W₀ ⊆ W) (hinv₀ : Inv W W₀ w)
    (hreach : ∀ x ∈ W, ∃ t : ℝ, 0 ≤ t ∧ x - t • w ∈ W₀) (happ : App C W₀ f) : App C W f := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have : SecondCountableTopology X := secondCountable_of_proper
  intro ε hε
  let e : ℝ := min (ε / 2) 1
  have he0 : 0 < e := lt_min (by positivity) one_pos
  let κ := TopologicalSpace.countableBasis X
  have : Encodable κ := (TopologicalSpace.countable_countableBasis X).toEncodable
  obtain ⟨c, hc0, s, hsum, hse⟩ := posSumOfEncodable he0 κ
  have hcs : Summable c := hsum.summable
  have hck : ∀ k, c k ≤ e := fun k => (le_hasSum hsum k fun j _ => (hc0 j).le).trans hse
  let φ : Set X → ℝ := fun U => ∑' k : κ, if (k : Set X) ⊆ U then c k else 0
  have hφs : ∀ U : Set X, Summable fun k : κ => if (k : Set X) ⊆ U then c k else 0 := by
    intro U
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hcs
    · split_ifs; exacts [(hc0 k).le, le_rfl]
    · split_ifs; exacts [le_rfl, (hc0 k).le]
  have hφ0 : ∀ U, 0 ≤ φ U := fun U => tsum_nonneg fun k => by
    split_ifs; exacts [(hc0 k).le, le_rfl]
  have hφe : ∀ U, φ U ≤ e := by
    intro U
    refine le_trans ?_ hse
    rw [← hsum.tsum_eq]
    refine (hφs U).tsum_le_tsum (fun k => ?_) hcs
    split_ifs; exacts [le_rfl, (hc0 k).le]
  have hφm : ∀ U U', U ⊆ U' → φ U ≤ φ U' := by
    intro U U' h
    refine (hφs U).tsum_le_tsum (fun k => ?_) (hφs U')
    by_cases h1 : (k : Set X) ⊆ U
    · simp [h1, h1.trans h]
    · simp only [h1, if_false]; split_ifs; exacts [(hc0 k).le, le_rfl]
  have hφg : ∀ U U' (k : κ), U ⊆ U' → ¬ (k : Set X) ⊆ U → (k : Set X) ⊆ U' → c k ≤ φ U' - φ U := by
    intro U U' k h h1 h2
    have h3 : Summable fun j : κ => if j = k then c k else 0 := (hasSum_ite_eq k (c k)).summable
    have h4 : φ U + c k = ∑' j : κ, ((if (j : Set X) ⊆ U then c j else 0) + if j = k then c k else 0) := by
      rw [(hφs U).tsum_add h3, tsum_ite_eq]
    have h5 : φ U + c k ≤ φ U' := by
      rw [h4]
      refine ((hφs U).add h3).tsum_le_tsum (fun j => ?_) (hφs U')
      by_cases hj : j = k
      · subst hj; simp [h1, h2]
      · by_cases hjU : (j : Set X) ⊆ U
        · simp [hj, hjU, hjU.trans h]
        · simp only [hj, hjU, if_false, add_zero]; split_ifs; exacts [(hc0 j).le, le_rfl]
    linarith
  obtain ⟨g₀, hg₀, hg₀'⟩ := happ (ε / 2) (by positivity)
  let α := {q : Set X × (X → Y) // Core C f q.1 q.2 ∧ q.1 ⊆ W ∧ Inv W q.1 w}
  let r : α → α → Prop := fun q q' =>
    q.1.1 ⊆ q'.1.1 ∧ Rel C W f q.1.1 q.1.2 q'.1.2 (φ q'.1.1 - φ q.1.1)
  obtain ⟨⟨⟨U, g⟩, hcore, hUW, hinv⟩, ⟨hUr, hrel⟩, hmax⟩ := greedy r (fun a => ⟨Subset.rfl, fun x _ => Or.inl rfl⟩)
    (fun a b c h h' => ⟨h.1.trans h'.1, h.2.trans h'.2 h.1 (hφm _ _ h.1) (hφm _ _ h'.1)⟩)
    (fun q => φ q.1.1) (fun a b h => hφm _ _ h.1) e (fun a => hφe _) (by
      intro s hs
      obtain ⟨U', g', k1, k2, k3, k4⟩ := lim_seq hf φ hφm e hφe (fun n => (s n).1.1) (fun n => (s n).1.2)
        (fun n => (s n).2.1) (fun n => (s n).2.2.1) (fun n => (s n).2.2.2) hs
      exact ⟨⟨(U', g'), k1, k2, k3⟩, k4⟩) ⟨(W₀, g₀), hg₀, hW₀, hinv₀⟩
  simp only at hUr hrel hcore hUW hinv
  have hUeq : U = W := by
    by_contra hcon
    have hne : ∃ x ∈ W, x ∉ U := by
      by_contra h; push Not at h; exact hcon (hUW.antisymm h)
    obtain ⟨p, hpW, hpU, i, ρ, hρ, hb, hSi, t₀, ht₀, ht₀ρ, htU⟩ := baire_pt hW hcore.opn hUW hWc hw hinv S
      hSc hSv hcov hlf (fun x hx => (hreach x hx).imp fun t ht => ⟨ht.1, hUr ht.2⟩) hne
    obtain ⟨a, b, ha, hab⟩ := haff i
    obtain ⟨s₁, hs₁, hs₁U⟩ := Metric.isOpen_iff.1 hcore.opn _ htU
    let s₀ := min s₁ (ρ / 8)
    have hs₀ : 0 < s₀ := lt_min hs₁ (by positivity)
    obtain ⟨k, hk, hpk, hkb⟩ := (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
      (mem_ball_self hs₀ : p ∈ ball p s₀) isOpen_ball
    obtain ⟨U', g', k1, k2, k3, k4, k5, k6⟩ := push hC hf hp hWC hρ (hc0 ⟨k, hk⟩)
      ((hck ⟨k, hk⟩).trans (min_le_right _ _)) hw hb a b ha ht₀ ht₀ρ (min_le_right _ _) hcore hUW hinv
      (fun x hx hxU => hab x (hSi x hx hxU)) ((ball_subset_ball (min_le_left _ _)).trans hs₁U)
    have hgain := hφg U U' ⟨k, hk⟩ k2 (fun h => hpU (h hpk)) (hkb.trans k6)
    have := hmax ⟨(U', g'), k1, k3, k4⟩ ⟨k2, k5.mono hgain⟩
    simp only at this
    linarith [hc0 ⟨k, hk⟩]
  subst hUeq
  refine ⟨g, hcore, fun x hx => ?_⟩
  rcases hrel x hx with h | ⟨h, -⟩
  · rw [h]; linarith [hg₀' x hx]
  · have h1 := hφe U
    have h2 := hφ0 W₀
    have h3 : e ≤ ε / 2 := min_le_left _ _
    linarith

section boxes

variable {n : ℕ}

def Box (K : Fin n → Set ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ K i}

theorem Box.isOpen {K : Fin n → Set ℝ} (h : ∀ i, IsOpen (K i)) : IsOpen (Box K) := by
  have : Box K = ⋂ i, (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' K i := by ext x; simp [Box]
  rw [this]
  exact isOpen_iInter_of_finite fun i => (h i).preimage (by fun_prop)

theorem Box.convex {K : Fin n → Set ℝ} (h : ∀ i, Convex ℝ (K i)) : Convex ℝ (Box K) := by
  intro x hx y hy a b ha hb hab i
  have := h i (hx i) (hy i) ha hb hab
  simpa using this

theorem Box.mono {K K' : Fin n → Set ℝ} (h : ∀ i, K i ⊆ K' i) : Box K ⊆ Box K' :=
  fun _ hx i => h i (hx i)

theorem sweep_coord {C W : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → Y}
    (hC : IsClosed C) (hf : ContinuousOn f C)
    (hp : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ C ∧ ‖f x‖ ≤ R}) (hWC : W ⊆ C)
    {ι : Type*} [Countable ι] (S : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hSc : ∀ i, IsClosed (S i)) (hSv : ∀ i, Convex ℝ (S i)) (hcov : W ⊆ ⋃ i, S i)
    (hlf : ∀ x ∈ W, ∃ t ∈ 𝓝 x, {i | (S i ∩ t).Nonempty}.Finite)
    (haff : ∀ i, ∃ (a : EuclideanSpace ℝ (Fin n) →L[ℝ] Y) (b : Y), Injective a ∧ ∀ x ∈ S i, f x = a x + b)
    (K : Fin n → Set ℝ) (i : Fin n) (A A' : Set ℝ) (hA : A ⊆ A')
    (hKo : ∀ j, IsOpen (update K i A' j)) (hKc : ∀ j, Convex ℝ (update K i A' j))
    (hKW : Box (update K i A') ⊆ W) {σ : ℝ} (hσ : |σ| = 1)
    (hinv : ∀ u ∈ A', u ∉ A → ∀ t : ℝ, 0 ≤ t → u + t * σ ∈ A' → u + t * σ ∉ A)
    (hreach : ∀ u ∈ A', ∃ t : ℝ, 0 ≤ t ∧ u - t * σ ∈ A)
    (happ : App C (Box (update K i A)) f) : App C (Box (update K i A')) f := by
  have hmem : ∀ (B : Set ℝ) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ Box (update K i B) ↔ x i ∈ B ∧ ∀ j, j ≠ i → x j ∈ K j := by
    intro B x
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [hj] using h2 j hj
  refine sweep hC hf hp (hKW.trans hWC) (Box.isOpen hKo) (Box.convex hKc) S hSc hSv (hKW.trans hcov)
    (fun x hx => hlf x (hKW hx)) haff (w := EuclideanSpace.single i σ) (by simpa using hσ)
    (W₀ := Box (update K i A)) ?_ ?_ ?_ happ
  · intro x hx
    rw [hmem] at hx ⊢
    exact ⟨hA hx.1, hx.2⟩
  · intro x hx hxU t ht hxt hcon
    rw [hmem] at hx hxU hxt hcon
    have h1 : x i ∉ A := fun h => hxU ⟨h, hx.2⟩
    refine hinv (x i) hx.1 h1 t ht ?_ ?_
    · simpa using hxt.1
    · simpa using hcon.1
  · intro x hx
    rw [hmem] at hx
    obtain ⟨t, ht, h⟩ := hreach _ hx.1
    refine ⟨t, ht, ?_⟩
    rw [hmem]
    refine ⟨by simpa using h, fun j hj => ?_⟩
    simpa [hj] using hx.2 j hj

theorem boxes {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → Y}
    (hC : IsClosed C) (hf : ContinuousOn f C) (hinj : InjOn f C)
    (hp : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ C ∧ ‖f x‖ ≤ R})
    (J : Fin n → Set ℝ) (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, Convex ℝ (J i)) (hWC : Box J ⊆ C)
    (hne : (Box J).Nonempty)
    {ι : Type*} [Countable ι] (S : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hSc : ∀ i, IsClosed (S i)) (hSv : ∀ i, Convex ℝ (S i)) (hcov : Box J ⊆ ⋃ i, S i)
    (hlf : ∀ x ∈ Box J, ∃ t ∈ 𝓝 x, {i | (S i ∩ t).Nonempty}.Finite)
    (haff : ∀ i, ∃ (a : EuclideanSpace ℝ (Fin n) →L[ℝ] Y) (b : Y), Injective a ∧ ∀ x ∈ S i, f x = a x + b) :
    App C (Box J) f := by
  classical
  have hWo : IsOpen (Box J) := Box.isOpen hJo
  -- an interior point of some piece
  obtain ⟨o, i₀, hoW, hoS⟩ : ∃ o, ∃ i, o ∈ Box J ∧ o ∈ interior (S i) := by
    let F : Option ι → Set (EuclideanSpace ℝ (Fin n)) := fun q => q.elim (Box J)ᶜ S
    have hF : ∀ q, IsClosed (F q) := by
      rintro (_ | i)
      · exact hWo.isClosed_compl
      · exact hSc i
    have hU : ⋃ q, F q = univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x ∈ Box J
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
        exact ⟨some i, hi⟩
      · exact ⟨none, hx⟩
    obtain ⟨o, hoW, ho⟩ := (dense_iUnion_interior_of_closed hF hU).inter_open_nonempty _ hWo hne
    obtain ⟨q, hq⟩ := mem_iUnion.1 ho
    rcases q with _ | i
    · exact absurd hoW (interior_subset hq)
    · exact ⟨o, i, hoW, hq⟩
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ i, x i ∈ Ioo (o i - δ) (o i + δ)) → x ∈ S i₀ := by
    have h1 : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' (interior (S i₀)) ∈
        𝓝 (WithLp.ofLp o) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.preimage_mem_nhds
      exact isOpen_interior.mem_nhds hoS
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨δ, hδ, fun x hx => interior_subset ?_⟩
    have h2 : WithLp.ofLp x ∈ ball (WithLp.ofLp o) δ := by
      rw [mem_ball, dist_pi_lt_iff hδ]
      intro i
      have := hx i
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [this.1, this.2]
    exact h h2
  let I : Fin n → Set ℝ := fun i => Ioo (o i - δ) (o i + δ)
  let K : Finset (Fin n) → Fin n → Set ℝ := fun s i => if i ∈ s then J i else J i ∩ I i
  have hstart : App C (Box (K ∅)) f := by
    intro ε hε
    have hsub : Box (K ∅) ⊆ Box J := Box.mono fun i => by simp [K]
    have hopen : IsOpen (Box (K ∅)) := Box.isOpen fun i => by
      simpa [K] using (hJo i).inter isOpen_Ioo
    obtain ⟨a, b, ha, hab⟩ := haff i₀
    have heq : EqOn f (fun x => a x + b) (Box (K ∅)) := fun x hx => hab x (hδS x fun i => by
      have := hx i
      simp only [K, Finset.notMem_empty, if_false] at this
      exact this.2)
    refine ⟨f, ⟨hopen, hsub.trans hWC, hf, hinj, fun _ _ _ => rfl, ?_, ?_, ?_⟩, ?_⟩
    · exact (a.contDiff.add contDiff_const).contDiffOn.congr heq
    · intro x hx
      have h1 : f =ᶠ[𝓝 x] (fun x => a x + b) := Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) heq
      rw [h1.fderiv_eq, fderiv_add_const, ContinuousLinearMap.fderiv]
      exact ha
    · intro x _; simp
    · intro x _; simpa using hε.le
  have hall : ∀ s : Finset (Fin n), App C (Box (K s)) f := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hstart
    | insert i s his ih =>
      have e0 : K s = update (K s) i (J i ∩ I i) := by
        rw [eq_comm, update_eq_self_iff]; simp [K, his]
      have e2 : K (insert i s) = update (K s) i (J i) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [K]
        · simp [K, hj]
      have hoi : o i ∈ J i := hoW i
      have hKo : ∀ j, IsOpen (K s j) := by
        intro j; simp only [K]; split_ifs
        · exact hJo j
        · exact (hJo j).inter isOpen_Ioo
      have hKc : ∀ j, Convex ℝ (K s j) := by
        intro j; simp only [K]; split_ifs
        · exact hJc j
        · exact (hJc j).inter (convex_Ioo _ _)
      have hKJ : ∀ j, K s j ⊆ J j := by
        intro j; simp only [K]; split_ifs
        · exact Subset.rfl
        · exact inter_subset_left
      rw [e0] at ih
      have mid : App C (Box (update (K s) i (J i ∩ Ioi (o i - δ)))) f := by
        refine sweep_coord hC hf hp hWC S hSc hSv hcov hlf haff (K s) i _ _ ?_ ?_ ?_ ?_ (σ := 1) (by simp) ?_ ?_ ih
        · exact inter_subset_inter_right _ Ioo_subset_Ioi_self
        · intro j
          by_cases hj : j = i
          · subst hj; simpa using (hJo j).inter isOpen_Ioi
          · simpa [hj] using hKo j
        · intro j
          by_cases hj : j = i
          · subst hj; simpa using (hJc j).inter (convex_Ioi _)
          · simpa [hj] using hKc j
        · apply Box.mono; intro j
          by_cases hj : j = i
          · subst hj; simp
          · simpa [hj] using hKJ j
        · rintro u ⟨hu, hu1⟩ hu2 t ht - ⟨-, -, h4⟩
          have h5 : o i + δ ≤ u := by
            by_contra h; push Not at h; exact hu2 ⟨hu, hu1, h⟩
          linarith
        · rintro u ⟨hu, hu1⟩
          by_cases h : u < o i + δ
          · exact ⟨0, le_rfl, by simpa using ⟨hu, hu1, h⟩⟩
          · push Not at h
            refine ⟨u - o i, by linarith, ?_⟩
            have : u - (u - o i) * 1 = o i := by ring
            rw [this]
            exact ⟨hoi, by simp [I, hδ]⟩
      rw [e2]
      refine sweep_coord hC hf hp hWC S hSc hSv hcov hlf haff (K s) i _ _ ?_ ?_ ?_ ?_ (σ := -1) (by simp) ?_ ?_ mid
      · exact inter_subset_left
      · intro j
        by_cases hj : j = i
        · subst hj; simpa using hJo j
        · simpa [hj] using hKo j
      · intro j
        by_cases hj : j = i
        · subst hj; simpa using hJc j
        · simpa [hj] using hKc j
      · apply Box.mono; intro j
        by_cases hj : j = i
        · subst hj; simp
        · simpa [hj] using hKJ j
      · rintro u hu hu2 t ht - ⟨-, h4⟩
        have h5 : u ≤ o i - δ := by
          by_contra h; push Not at h; exact hu2 ⟨hu, h⟩
        have h6 : o i - δ < u + t * -1 := h4
        linarith
      · rintro u hu
        by_cases h : o i - δ < u
        · exact ⟨0, le_rfl, by simpa using ⟨hu, h⟩⟩
        · push Not at h
          refine ⟨o i - u, by linarith, ?_⟩
          have : u - (o i - u) * -1 = o i := by ring
          rw [this]
          exact ⟨hoi, by simp [hδ]⟩
  have : K Finset.univ = J := by ext i; simp [K]
  rw [← this]; exact hall _

end boxes

theorem inj_ext (p : Submodule ℝ X) (φ : X →ₗ[ℝ] Y) (h : ∀ v ∈ p, φ v = 0 → v = 0)
    (hd : Module.finrank ℝ X ≤ Module.finrank ℝ Y) :
    ∃ a : X →ₗ[ℝ] Y, Injective a ∧ ∀ v ∈ p, a v = φ v := by
  obtain ⟨q, hq⟩ := p.exists_isCompl
  let φp : p →ₗ[ℝ] Y := φ.domRestrict p
  have hφp : Injective φp := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (h v v.2 hv)
  obtain ⟨q', hq'⟩ := (LinearMap.range φp).exists_isCompl
  have h1 : Module.finrank ℝ (LinearMap.range φp) = Module.finrank ℝ p := LinearMap.finrank_range_of_inj hφp
  have h2 := Submodule.finrank_add_eq_of_isCompl hq
  have h3 := Submodule.finrank_add_eq_of_isCompl hq'
  obtain ⟨ψ, hψ⟩ := finrank_le_iff_exists_linearMap.1
    (by omega : Module.finrank ℝ q ≤ Module.finrank ℝ q')
  refine ⟨LinearMap.ofIsCompl hq φp (q'.subtype ∘ₗ ψ), ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hq x
    rw [map_add, LinearMap.ofIsCompl_apply_left, LinearMap.ofIsCompl_apply_right] at hx
    have h5 : φp u = -(ψ v : Y) := eq_neg_of_add_eq_zero_left hx
    have h6 : φp u ∈ LinearMap.range φp ⊓ q' :=
      ⟨LinearMap.mem_range_self _ _, by rw [h5]; exact q'.neg_mem (ψ v).2⟩
    rw [hq'.inf_eq_bot, Submodule.mem_bot] at h6
    have h7 : u = 0 := hφp (by rw [h6, map_zero])
    have h8 : v = 0 := by
      apply hψ
      rw [map_zero]
      apply Subtype.ext
      rw [h6] at h5
      simpa using h5.symm
    simp [h7, h8]
  · intro v hv
    exact LinearMap.ofIsCompl_apply_left hq (⟨v, hv⟩ : p)

theorem small_move {s : Set X} (hs : s.Nonempty) {v : X} (hv : v ∈ vectorSpan ℝ s) :
    ∃ x ∈ convexHull ℝ s, ∃ t : ℝ, t ≠ 0 ∧ x + t • v ∈ convexHull ℝ s := by
  obtain ⟨x, y, hy, rfl⟩ := (hs.convexHull (𝕜 := ℝ)).intrinsicInterior (convex_convexHull ℝ s)
  have hy' := interior_subset hy
  refine ⟨y, hy', ?_⟩
  have hdir : v ∈ (affineSpan ℝ (convexHull ℝ s)).direction := by
    rw [affineSpan_convexHull, direction_affineSpan]; exact hv
  let F : ℝ → affineSpan ℝ (convexHull ℝ s) := fun t =>
    ⟨(y : X) + t • v, by
      have := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hdir) y.2
      rwa [vadd_eq_add, add_comm] at this⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    fun_prop
  have hF0 : F 0 = y := by apply Subtype.ext; simp [F]
  have h1 : F ⁻¹' (interior ((↑) ⁻¹' convexHull ℝ s)) ∈ 𝓝 (0 : ℝ) := by
    apply hF.continuousAt.preimage_mem_nhds
    rw [hF0]; exact isOpen_interior.mem_nhds hy
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ε / 2, by positivity, ?_⟩
  have h3 : ε / 2 ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
  have h4 := interior_subset (h2 h3)
  exact h4

theorem pl_data {f : X → Y} {U : Set X} (hinj : InjOn f U)
    (hd : Module.finrank ℝ X ≤ Module.finrank ℝ Y) (K : Geometry.SimplicialComplex ℝ X) (hK : K.space = U)
    (hlf : LocallyFinite (fun s : K.faces => convexHull ℝ ((s : Finset X) : Set X)))
    (haff : ∀ s ∈ K.faces, ∃ A : X →ᵃ[ℝ] Y, Set.EqOn f A (convexHull ℝ (s : Set X))) :
    Countable K.faces ∧ (∀ s : K.faces, IsClosed (convexHull ℝ ((s : Finset X) : Set X))) ∧
    (∀ s : K.faces, Convex ℝ (convexHull ℝ ((s : Finset X) : Set X))) ∧
    (U ⊆ ⋃ s : K.faces, convexHull ℝ ((s : Finset X) : Set X)) ∧
    (∀ s : K.faces, ∃ (a : X →L[ℝ] Y) (b : Y), Injective a ∧
      ∀ x ∈ convexHull ℝ ((s : Finset X) : Set X), f x = a x + b) := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have hne : ∀ s : K.faces, ((s : Finset X) : Set X).Nonempty := fun s => K.nonempty_of_mem_faces s.2
  refine ⟨?_, ?_, fun s => convex_convexHull ℝ _, ?_, ?_⟩
  · rw [← Set.countable_univ_iff]
    exact hlf.countable_univ fun s => (hne s).convexHull
  · intro s
    exact ((s : Finset X).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  · intro x hx
    rw [← hK, Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hx⟩ := hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
  · intro s
    obtain ⟨A, hA⟩ := haff s s.2
    have hsub : convexHull ℝ ((s : Finset X) : Set X) ⊆ U := hK ▸ K.convexHull_subset_space s.2
    obtain ⟨a, ha, haV⟩ := inj_ext (vectorSpan ℝ ((s : Finset X) : Set X)) A.linear (by
      intro v hv hv0
      obtain ⟨x, hx, t, ht, hxt⟩ := small_move (hne s) hv
      have h1 : f x = f (x + t • v) := by
        rw [hA hx, hA hxt, add_comm x, ← vadd_eq_add (t • v) x, A.map_vadd, map_smul, hv0]; simp
      have h2 := hinj (hsub hx) (hsub hxt) h1
      have h3 : t • v = 0 := by simpa using h2
      exact (smul_eq_zero.1 h3).resolve_left ht) hd
    obtain ⟨x₀, hx₀⟩ := hne s
    refine ⟨a.toContinuousLinearMap, f x₀ - a x₀, ha, fun x hx => ?_⟩
    have hx₀' := subset_convexHull ℝ _ hx₀
    have h1 : x - x₀ ∈ vectorSpan ℝ ((s : Finset X) : Set X) := by
      have h2 := AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hx)
        (convexHull_subset_affineSpan _ hx₀')
      rwa [direction_affineSpan] at h2
    have h2 := haV _ h1
    have h3 : A.linear (x - x₀) = f x - f x₀ := by
      rw [hA hx, hA hx₀', ← vsub_eq_sub x x₀, A.linearMap_vsub]; simp
    rw [h3, map_sub] at h2
    simp only [LinearMap.coe_toContinuousLinearMap']
    have : f x = f x - f x₀ + f x₀ := by abel
    rw [this, ← h2]; abel


end topo

theorem entire_dom (c : ℕ → ℝ) : ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧
    ∀ t : ℝ, ∃ y : ℝ, φ t = y ∧ 1 ≤ y ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ t → c k ≤ y := by
  let N : ℕ → ℕ := fun k => k + ⌈|c k|⌉₊
  let F : ℕ → ℂ → ℂ := fun k z => (2 * z / (k + 1)) ^ (2 * N k)
  let u : ℝ → ℕ → ℝ := fun R k => (2 * R / (k + 1)) ^ (2 * N k)
  have hu : ∀ R : ℝ, 0 < R → Summable (u R) := by
    intro R hR
    refine Summable.of_norm_bounded_eventually_nat (g := fun k => (1 / 2 : ℝ) ^ k)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    obtain ⟨K, hK⟩ := exists_nat_ge (4 * R)
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : 0 ≤ 2 * R / ((k : ℝ) + 1) := by positivity
    have h1 : 2 * R / ((k : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
    calc (2 * R / ((k : ℝ) + 1)) ^ (2 * N k) ≤ (1 / 2) ^ (2 * N k) := pow_le_pow_left₀ h0 h1 _
      _ ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp only [N]; omega)
  have hFle : ∀ (R : ℝ) (k : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) R → ‖F k z‖ ≤ u R k := by
    intro R k z hz
    have hz' : ‖z‖ ≤ R := by simpa using (mem_ball_zero_iff.1 hz).le
    simp only [F, u, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [norm_div, norm_mul]
    have : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      have : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [this]
    simp only [Complex.norm_ofNat]
    gcongr
  refine ⟨fun z => 1 + ∑' k, F k z, ?_, ?_⟩
  · intro z
    have hR : 0 < ‖z‖ + 1 := by positivity
    have h1 : DifferentiableOn ℂ (fun z => ∑' k, F k z) (ball 0 (‖z‖ + 1)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (hu _ hR) (fun k => ?_) isOpen_ball (hFle _)
      simp only [F]; fun_prop
    exact ((h1 z (by simp)).differentiableAt (isOpen_ball.mem_nhds (by simp))).const_add 1
  · intro t
    let G : ℕ → ℝ := fun k => (2 * t / (k + 1)) ^ (2 * N k)
    have hG0 : ∀ k, 0 ≤ G k := fun k => (even_two_mul _).pow_nonneg _
    have hFG : ∀ k, F k t = (G k : ℂ) := by intro k; simp only [F, G]; push_cast; ring
    have hGs : Summable G := by
      refine Summable.of_norm_bounded (hu (|t| + 1) (by positivity)) fun k => ?_
      have := hFle (|t| + 1) k t (by simp)
      rwa [hFG, Complex.norm_real] at this
    refine ⟨1 + ∑' k, G k, ?_, ?_, ?_⟩
    · simp only [hFG]; push_cast; rfl
    · have h0 : 0 ≤ ∑' k, G k := tsum_nonneg hG0
      linarith
    · intro k hk
      have h1 : G k ≤ ∑' k, G k := hGs.le_tsum k fun j _ => hG0 j
      have h2 : (2 : ℝ) ≤ 2 * t / (k + 1) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : (2 : ℝ) ^ (2 * N k) ≤ G k := pow_le_pow_left₀ (by norm_num) h2 _
      have h4 : c k ≤ (N k : ℝ) := by
        simp only [N]; push_cast
        have := Nat.le_ceil |c k|
        linarith [le_abs_self (c k), k.cast_nonneg (α := ℝ)]
      have h5 : (N k : ℝ) ≤ (2 : ℝ) ^ (2 * N k) := by
        have h6 : N k < 2 ^ N k := Nat.lt_two_pow_self
        have h7 : 2 ^ N k ≤ 2 ^ (2 * N k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast (h6.le.trans h7)
      linarith

theorem theta (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) : ∃ (θ p : ℝ → ℝ), ContDiff ℝ ω θ ∧
    (∀ t, HasDerivAt θ (-(p t)⁻¹) t) ∧ (∀ t, 0 < θ t) ∧ (∀ t, 0 < p t) ∧
    ∀ k : ℕ, ∀ t : ℝ, (k : ℝ) + 1 ≤ t → θ t ≤ Real.pi / c k ∧ c k * (1 + t ^ 2) ≤ p t := by
  obtain ⟨φ, hφ, hy⟩ := entire_dom c
  choose y hy1 hy2 hy3 using hy
  let q : ℂ → ℂ := fun z => φ z * (1 + z ^ 2)
  have hq : Differentiable ℂ q := hφ.mul (by fun_prop)
  let p : ℝ → ℝ := fun t => y t * (1 + t ^ 2)
  have hqp : ∀ t : ℝ, q t = (p t : ℂ) := by intro t; simp only [q, p, hy1]; push_cast; ring
  have hp0 : ∀ t, 0 < p t := fun t => mul_pos (by linarith [hy2 t]) (by positivity)
  have hpc : Continuous p := by
    have h1 : p = fun t : ℝ => (q t).re := by ext t; rw [hqp]; simp
    rw [h1]
    exact Complex.continuous_re.comp (hq.continuous.comp Complex.continuous_ofReal)
  have hic : Continuous fun t => (p t)⁻¹ := hpc.inv₀ fun t => (hp0 t).ne'
  have hle : ∀ t, (p t)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
    intro t
    apply inv_anti₀ (by positivity)
    have h1 := hy2 t
    have : (0:ℝ) ≤ 1 + t ^ 2 := by positivity
    show 1 + t ^ 2 ≤ y t * (1 + t ^ 2)
    nlinarith
  have hint : Integrable fun t => (p t)⁻¹ := by
    refine integrable_inv_one_add_sq.mono hic.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hp0 t).le), Real.norm_of_nonneg (by positivity)]
    exact hle t
  let θ : ℝ → ℝ := fun t => ∫ u in Ioi t, (p u)⁻¹
  have hθd : ∀ t, HasDerivAt θ (-(p t)⁻¹) t := by
    intro t
    have h1 : θ = fun s => θ 0 - ∫ u in (0:ℝ)..s, (p u)⁻¹ := by
      ext s
      have := intervalIntegral.integral_interval_add_Ioi' (hic.intervalIntegrable 0 s)
        (hint.integrableOn (s := Ioi s))
      simp only [θ]; linarith
    rw [h1]
    exact (intervalIntegral.integral_hasDerivAt_right (hic.intervalIntegrable _ _)
      (hic.stronglyMeasurableAtFilter _ _) hic.continuousAt).const_sub _
  refine ⟨θ, p, ?_, hθd, ?_, hp0, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t₀
    have h0 : q t₀ ≠ 0 := by rw [hqp]; exact_mod_cast (hp0 t₀).ne'
    obtain ⟨r, hr, hrq⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun hq.continuous continuous_const) (t₀ : ℂ) h0
    have h1 : DifferentiableOn ℂ (fun z => (q z)⁻¹) (ball (t₀ : ℂ) r) :=
      hq.differentiableOn.inv fun z hz => hrq hz
    obtain ⟨G, hG⟩ := h1.isExactOn_ball
    have hGd : DifferentiableOn ℂ G (ball (t₀ : ℂ) r) := fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have hGa : ContDiffAt ℂ ω G (t₀ : ℂ) :=
      ((hGd.analyticOnNhd isOpen_ball) _ (mem_ball_self hr)).contDiffAt
    have hGr : ContDiffAt ℝ ω (fun t : ℝ => (G t).re) t₀ := hGa.real_of_complex
    have hin : ∀ t ∈ ball t₀ r, (t : ℂ) ∈ ball (t₀ : ℂ) r := by
      intro t ht
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      simpa [Real.dist_eq] using ht
    have hGrd : ∀ t ∈ ball t₀ r, HasDerivAt (fun t : ℝ => (G t).re) (p t)⁻¹ t := by
      intro t ht
      have := (hG t (hin t ht)).real_of_complex
      simp only at this
      rw [hqp, ← Complex.ofReal_inv, Complex.ofReal_re] at this
      exact this
    obtain ⟨a, ha⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball t₀ r).isPreconnected
      (f := fun t => θ t + (G t).re)
      (fun t ht => ((hθd t).add (hGrd t ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have h9 : HasDerivAt (fun t => θ t + (G t).re) (-(p t)⁻¹ + (p t)⁻¹) t := (hθd t).add (hGrd t ht)
        rw [h9.deriv]; simp)
    have h2 : θ =ᶠ[𝓝 t₀] fun t => a - (G t).re :=
      Filter.eventuallyEq_of_mem (ball_mem_nhds t₀ hr) fun t ht => by
        have := ha t ht
        show θ t = a - (G t).re
        linarith
    exact (contDiffAt_const.sub hGr).congr_of_eventuallyEq h2
  · intro t
    simp only [θ]
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun u => (inv_pos.2 (hp0 u)).le)
      hint.integrableOn]
    have : support (fun u => (p u)⁻¹) = univ := by
      ext u; simp [(hp0 u).ne']
    rw [this, univ_inter, Real.volume_Ioi]; simp
  · intro k t hkt
    have hck := hc k
    have hpk : ∀ u, t ≤ u → c k * (1 + u ^ 2) ≤ p u := by
      intro u hu
      exact mul_le_mul_of_nonneg_right (hy3 u k (hkt.trans hu)) (by positivity)
    refine ⟨?_, hpk t le_rfl⟩
    calc θ t ≤ ∫ u in Ioi t, (c k)⁻¹ * (1 + u ^ 2)⁻¹ := by
          refine setIntegral_mono_on hint.integrableOn (integrable_inv_one_add_sq.const_mul _).integrableOn
            measurableSet_Ioi fun u hu => ?_
          rw [← mul_inv]
          exact inv_anti₀ (by positivity) (hpk u (le_of_lt hu))
      _ ≤ ∫ u, (c k)⁻¹ * (1 + u ^ 2)⁻¹ :=
          setIntegral_le_integral (integrable_inv_one_add_sq.const_mul _)
            (Filter.Eventually.of_forall fun u => by positivity)
      _ = Real.pi / c k := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]; field_simp

theorem dl {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (M : V → ℝ) (hM : Continuous M) : ∃ ρ : V → ℝ, ContDiff ℝ ω ρ ∧
      ∀ x, 0 < ρ x ∧ M x * ρ x ≤ 1 ∧ M x * ‖fderiv ℝ ρ x‖ ≤ 1 := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hB : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closedBall (0 : V) (k + 1), M x ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V) ((k : ℝ) + 1)).exists_bound_of_continuousOn hM.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    exact ((le_abs_self _).trans (hB x hx)).trans (le_max_left _ _)
  choose B hB0 hB using hB
  let c : ℕ → ℝ := fun k => 4 * (B k + 1)
  have hc : ∀ k, 0 < c k := fun k => by have := hB0 k; simp only [c]; positivity
  obtain ⟨θ, p, hθ, hθd, hθ0, hp0, hθp⟩ := theta c hc
  let s : V → ℝ := fun x => 1 + ‖x‖ ^ 2
  have hs : ContDiff ℝ ω s := contDiff_const.add (contDiff_norm_sq ℝ)
  refine ⟨fun x => θ (s x), hθ.comp hs, fun x => ?_⟩
  let k := ⌊‖x‖ ^ 2⌋₊
  have hk1 : (k : ℝ) + 1 ≤ s x := by
    have := Nat.floor_le (sq_nonneg ‖x‖)
    simp only [s, k]; linarith
  have hk2 : x ∈ closedBall (0 : V) (k + 1) := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖x‖ ^ 2 < k + 1 := Nat.lt_floor_add_one _
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    by_contra hcon
    push Not at hcon
    nlinarith
  have hMB := hB k x hk2
  have hBk := hB0 k
  obtain ⟨h1, h2⟩ := hθp k (s x) hk1
  have hθx := hθ0 (s x)
  refine ⟨hθx, ?_, ?_⟩
  · have h3 : θ (s x) * (4 * (B k + 1)) ≤ Real.pi := by
      rwa [le_div_iff₀ (hc k)] at h1
    have h4 := Real.pi_le_four
    have h5 : M x * θ (s x) ≤ (B k + 1) * θ (s x) := mul_le_mul_of_nonneg_right (by linarith) hθx.le
    nlinarith
  · have hsd : HasFDerivAt s (2 • (innerSL ℝ x)) x := by
      have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
      exact this
    have hd : HasFDerivAt (fun x => θ (s x)) (-(p (s x))⁻¹ • (2 • (innerSL ℝ x))) x :=
      (hθd (s x)).comp_hasFDerivAt x hsd
    rw [hd.fderiv]
    have hpp := hp0 (s x)
    have hn : ‖-(p (s x))⁻¹ • (2 • (innerSL ℝ x) : V →L[ℝ] ℝ)‖ ≤ (p (s x))⁻¹ * (2 * ‖x‖) := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hpp.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpp.le)
      refine (norm_nsmul_le).trans ?_
      rw [innerSL_apply_norm]; simp
    have h6 : 2 * ‖x‖ ≤ 1 + (s x) ^ 2 := by
      simp only [s]; nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)]
    have h7 : (B k + 1) * (2 * ‖x‖) ≤ p (s x) := by
      have h8 : (B k + 1) * (2 * ‖x‖) ≤ (B k + 1) * (1 + (s x) ^ 2) :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
      have h9 : 0 ≤ (B k + 1) * (1 + (s x) ^ 2) := by positivity
      have h10 : 4 * (B k + 1) * (1 + (s x) ^ 2) ≤ p (s x) := h2
      nlinarith
    calc M x * _ ≤ (B k + 1) * ((p (s x))⁻¹ * (2 * ‖x‖)) := by
          refine mul_le_mul (by linarith) hn (norm_nonneg _) (by linarith)
      _ = (B k + 1) * (2 * ‖x‖) * (p (s x))⁻¹ := by ring
      _ ≤ p (s x) * (p (s x))⁻¹ := mul_le_mul_of_nonneg_right h7 (inv_nonneg.2 hpp.le)
      _ = 1 := mul_inv_cancel₀ hpp.ne'

theorem lt_analytic {X V Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X → V →L[ℝ] ℝ) (hL : Continuous L) (h : X → Y) (hh : Continuous h) (q₀ : V) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun u => ‖Real.exp (L u q₀) • h u‖ * Real.exp (r * ‖L u‖)) ν) :
    ContDiffAt ℝ ω (fun q => ∫ u, Real.exp (L u q) • h u ∂ν) q₀ := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have : SecondCountableTopology X := secondCountable_of_proper
  let H : X → Y := fun u => Real.exp (L u q₀) • h u
  have hLq : ∀ q, Continuous fun u => L u q := fun q => hL.clm_apply continuous_const
  have hH : Continuous H := (Real.continuous_exp.comp (hLq q₀)).smul hh
  let D : X → ℝ := fun u => ‖H u‖ * Real.exp (r * ‖L u‖)
  have hD : Integrable D ν := hint
  let T : ∀ m : ℕ, (V →L[ℝ] ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ := fun m l =>
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap (fun _ => l)
  have hTc : ∀ m, Continuous (T m) := by
    intro m
    have h1 := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin m => V) (fun _ : Fin m => ℝ) ℝ).cont
    have h2 : Continuous fun l : V →L[ℝ] ℝ => (fun _ : Fin m => l) := by fun_prop
    exact (h1.comp h2).clm_apply continuous_const
  have hTn : ∀ m l, ‖T m l‖ ≤ ‖l‖ ^ m := by
    intro m l
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [ContinuousMultilinearMap.norm_mkPiAlgebra]; simp
  have hTa : ∀ m l y, T m l (fun _ => y) = (l y) ^ m := by
    intro m l y
    simp [T, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let F : ∀ m : ℕ, X → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) Y := fun m u =>
    ((m.factorial : ℝ)⁻¹ • T m (L u)).smulRight (H u)
  have hFc : ∀ m, Continuous (F m) := by
    intro m
    have h1 : Continuous fun u => (m.factorial : ℝ)⁻¹ • T m (L u) := by
      have h0 := ((hTc m).comp hL).const_smul ((m.factorial : ℝ)⁻¹)
      exact h0
    have h2 := ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => V) Y).continuous.comp h1).clm_apply hH
    exact h2
  have hFn : ∀ m u, ‖F m u‖ ≤ (m.factorial : ℝ)⁻¹ * ‖L u‖ ^ m * ‖H u‖ := by
    intro m u
    simp only [F]
    rw [ContinuousMultilinearMap.norm_smulRight, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hTn m _
  have hFr : ∀ m u, ‖F m u‖ * r ^ m ≤ D u := by
    intro m u
    calc ‖F m u‖ * r ^ m ≤ (m.factorial : ℝ)⁻¹ * ‖L u‖ ^ m * ‖H u‖ * r ^ m := by
          gcongr; exact hFn m u
      _ = ‖H u‖ * ((r * ‖L u‖) ^ m / m.factorial) := by rw [mul_pow]; ring
      _ ≤ D u := by
          simp only [D]
          gcongr
          exact Real.pow_div_factorial_le_exp _ (by positivity) m
  have hFi : ∀ m, Integrable (F m) ν := by
    intro m
    refine (hD.mul_const ((r ^ m)⁻¹)).mono' (hFc m).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hFr m u
  let p : FormalMultilinearSeries ℝ V Y := fun m => ∫ u, F m u ∂ν
  let r' : NNReal := ⟨r, hr.le⟩
  have hball : HasFPowerSeriesOnBall (fun q => ∫ u, Real.exp (L u q) • h u ∂ν) p q₀ (r' : ENNReal) := by
    refine ⟨?_, ?_, ?_⟩
    · refine p.le_radius_of_bound (∫ u, D u ∂ν) fun m => ?_
      calc ‖p m‖ * (r' : ℝ) ^ m ≤ (∫ u, ‖F m u‖ ∂ν) * r ^ m := by
            gcongr
            · exact norm_integral_le_integral_norm _
            · exact le_rfl
        _ = ∫ u, ‖F m u‖ * r ^ m ∂ν := (integral_mul_const _ _).symm
        _ ≤ ∫ u, D u ∂ν := integral_mono ((hFi m).norm.mul_const _) hD (hFr m)
    · have : 0 < r' := hr
      exact_mod_cast this
    · intro y hy
      have hy' : ‖y‖ ≤ r := by
        have h1 : ‖y‖ < (r' : ℝ) := by simpa using hy
        exact le_of_lt h1
      have h1 : (fun m => p m fun _ => y) = fun m => ∫ u, (((m.factorial : ℝ)⁻¹ * (L u y) ^ m) • H u) ∂ν := by
        ext1 m
        simp only [p]
        rw [ContinuousMultilinearMap.integral_apply (hFi m)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [F, ContinuousMultilinearMap.smulRight_apply, ContinuousMultilinearMap.smul_apply, hTa,
          smul_eq_mul]
      have h2 : ∀ u, Real.exp (L u (q₀ + y)) • h u = Real.exp (L u y) • H u := by
        intro u; simp only [H]; rw [smul_smul, map_add, Real.exp_add, mul_comm]
      rw [h1]
      simp only [h2]
      have hLy : ∀ u, |L u y| ≤ r * ‖L u‖ := by
        intro u
        have := (L u).le_opNorm y
        rw [Real.norm_eq_abs] at this
        refine this.trans ?_
        rw [mul_comm]; gcongr
      have hexp : ∀ x : ℝ, HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * x ^ m) (Real.exp x) := by
        intro x
        have h3 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
        rw [← Real.exp_eq_exp_ℝ] at h3
        have h4 : (fun m : ℕ => (m.factorial : ℝ)⁻¹ * x ^ m) = fun m => x ^ m / m.factorial := by
          ext m; rw [div_eq_mul_inv, mul_comm]
        rw [h4]; exact h3
      refine hasSum_integral_of_dominated_convergence
        (fun m u => (m.factorial : ℝ)⁻¹ * (r * ‖L u‖) ^ m * ‖H u‖) ?_ ?_ ?_ ?_ ?_
      · intro m
        exact ((((hLq y).pow m).const_mul _).smul hH).aestronglyMeasurable
      · intro m
        refine Filter.Eventually.of_forall fun u => ?_
        rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹), norm_pow,
          Real.norm_eq_abs]
        gcongr
        exact hLy u
      · exact Filter.Eventually.of_forall fun u => (hexp _).summable.mul_right _
      · have : (fun u => ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * (r * ‖L u‖) ^ m * ‖H u‖) = D := by
          ext u
          rw [tsum_mul_right, (hexp _).tsum_eq, mul_comm]
        rw [this]; exact hD
      · exact Filter.Eventually.of_forall fun u => (hexp _).smul_const _
  exact hball.analyticAt.contDiffAt

section conv

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem gauss_int {a : ℝ} (ha : 0 < a) : Integrable (fun v : X => Real.exp (-a * ‖v‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
  positivity

theorem gauss_pos : 0 < ∫ v : X, Real.exp (-‖v‖ ^ 2) := by
  have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := X) (b := 1) one_pos
  simp only [neg_mul, one_mul] at this
  rw [this]; positivity

theorem gauss_int1 : Integrable (fun v : X => Real.exp (-‖v‖ ^ 2)) := by
  simpa using gauss_int (X := X) one_pos

theorem gauss_mom : Integrable (fun v : X => Real.exp (-‖v‖ ^ 2) * ‖v‖) := by
  refine (gauss_int (X := X) (a := 1 / 2) (by norm_num)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖v‖ ≤ Real.exp (‖v‖ ^ 2 / 2) := by
    have := Real.add_one_le_exp (‖v‖ ^ 2 / 2)
    nlinarith [sq_nonneg (‖v‖ - 1)]
  calc Real.exp (-‖v‖ ^ 2) * ‖v‖ ≤ Real.exp (-‖v‖ ^ 2) * Real.exp (‖v‖ ^ 2 / 2) := by gcongr
    _ = Real.exp (-(1 / 2) * ‖v‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring

theorem conv_analytic (h : X → Y) (hh : Continuous h) (hb : ∀ x, ‖h x‖ ≤ 1) (σ : X → ℝ)
    (hσ : ContDiff ℝ ω σ) (hσ0 : ∀ x, 0 < σ x) :
    ContDiff ℝ ω (fun x => ∫ v, Real.exp (-‖v‖ ^ 2) • h (x - σ x • v)) := by
  let L : X → (X × ℝ) →L[ℝ] ℝ := fun u =>
    (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ X ℝ) - ‖u‖ ^ 2 • ContinuousLinearMap.snd ℝ X ℝ
  have hLa : ∀ u q, L u q = inner ℝ u q.1 - ‖u‖ ^ 2 * q.2 := by intro u q; simp [L]
  have hL : Continuous L := by
    refine Continuous.sub ?_ ?_
    · exact (innerSL ℝ).continuous.clm_comp continuous_const
    · exact (continuous_norm.pow 2).smul continuous_const
  have hLn : ∀ u, ‖L u‖ ≤ ‖u‖ + ‖u‖ ^ 2 := by
    intro u
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    rw [hLa]
    have h1 : ‖(inner ℝ u q.1 : ℝ)‖ ≤ ‖u‖ * ‖q‖ :=
      (norm_inner_le_norm u q.1).trans (by gcongr; exact norm_fst_le q)
    have h2 : ‖‖u‖ ^ 2 * q.2‖ ≤ ‖u‖ ^ 2 * ‖q‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖u‖ ^ 2)]
      gcongr; exact norm_snd_le q
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2
  let F : X × ℝ → Y := fun q => ∫ u, Real.exp (L u q) • h u
  have hF : ∀ q : X × ℝ, 0 < q.2 → ContDiffAt ℝ ω F q := by
    intro q hq
    refine lt_analytic L hL h hh q (half_pos hq) ?_
    let β := ‖q.1‖ + q.2 / 2
    refine ((gauss_int (X := X) (a := q.2 / 4) (by positivity)).const_mul (Real.exp (β ^ 2 / q.2))).mono' ?_ ?_
    · have h1 : Continuous fun u => L u q := hL.clm_apply continuous_const
      exact (((Real.continuous_exp.comp h1).smul hh).norm.mul
        (Real.continuous_exp.comp (hL.norm.const_mul _))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u => ?_
      rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have e1 : Real.exp (L u q) * ‖h u‖ * Real.exp (q.2 / 2 * ‖L u‖) ≤
          Real.exp (L u q) * 1 * Real.exp (q.2 / 2 * ‖L u‖) := by gcongr; exact hb u
      refine e1.trans ?_
      rw [mul_one, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [hLa]
      have h1 : (inner ℝ u q.1 : ℝ) ≤ ‖u‖ * ‖q.1‖ := real_inner_le_norm u q.1
      have h2 : q.2 / 2 * ‖L u‖ ≤ q.2 / 2 * (‖u‖ + ‖u‖ ^ 2) := by gcongr; exact hLn u
      have h3 : β * ‖u‖ ≤ q.2 / 4 * ‖u‖ ^ 2 + β ^ 2 / q.2 := by
        have h4 : 0 ≤ (q.2 * ‖u‖ / 2 - β) ^ 2 / q.2 := by positivity
        have h5 : (q.2 * ‖u‖ / 2 - β) ^ 2 / q.2 = q.2 / 4 * ‖u‖ ^ 2 + β ^ 2 / q.2 - β * ‖u‖ := by
          field_simp; ring
        linarith
      simp only [β] at h3 ⊢
      nlinarith
  let n := Module.finrank ℝ X
  have hkey : ∀ x, ∫ v, Real.exp (-‖v‖ ^ 2) • h (x - σ x • v) =
      ((σ x ^ n)⁻¹ * Real.exp (-((σ x ^ 2)⁻¹ * ‖x‖ ^ 2))) •
        F ((2 * (σ x ^ 2)⁻¹) • x, (σ x ^ 2)⁻¹) := by
    intro x
    have hs := hσ0 x
    have h1 : (fun v => Real.exp (-‖v‖ ^ 2) • h (x - σ x • v)) =
        fun v => (fun w => Real.exp (-‖(σ x)⁻¹ • w‖ ^ 2) • h (x - w)) (σ x • v) := by
      ext v; simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [h1, Measure.integral_comp_smul_of_nonneg (volume : Measure X)
        (fun w => Real.exp (-‖(σ x)⁻¹ • w‖ ^ 2) • h (x - w)) (σ x) (hR := hs.le),
      ← integral_sub_left_eq_self (fun w => Real.exp (-‖(σ x)⁻¹ • w‖ ^ 2) • h (x - w)) volume x,
      mul_smul]
    congr 1
    simp only [F]
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [sub_sub_cancel, smul_smul]
    congr 1
    rw [← Real.exp_add, hLa]
    congr 1
    rw [norm_smul, mul_pow, @norm_sub_sq_real, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inner_smul_right,
      real_inner_comm, inv_pow]
    ring
  have h2 : (fun x => ∫ v, Real.exp (-‖v‖ ^ 2) • h (x - σ x • v)) = fun x =>
      ((σ x ^ n)⁻¹ * Real.exp (-((σ x ^ 2)⁻¹ * ‖x‖ ^ 2))) •
        F ((2 * (σ x ^ 2)⁻¹) • x, (σ x ^ 2)⁻¹) := funext hkey
  rw [h2]
  have hi : ∀ k : ℕ, ContDiff ℝ ω fun x => (σ x ^ k)⁻¹ := fun k =>
    (hσ.pow k).inv fun x => (pow_pos (hσ0 x) k).ne'
  refine ContDiff.smul ((hi n).mul (Real.contDiff_exp.comp ((hi 2).mul (contDiff_norm_sq ℝ)).neg)) ?_
  rw [contDiff_iff_contDiffAt]
  intro x
  have h3 : ContDiff ℝ ω fun x => ((2 * (σ x ^ 2)⁻¹) • x, (σ x ^ 2)⁻¹) :=
    ((contDiff_const.mul (hi 2)).smul contDiff_id).prodMk (hi 2)
  have h4 := hF ((2 * (σ x ^ 2)⁻¹) • x, (σ x ^ 2)⁻¹) (by have := hσ0 x; positivity)
  have h5 := ContDiffAt.comp (g := F) x h4 h3.contDiffAt
  exact h5

end conv

section wa

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- approximation of a bounded function with bounded derivative -/
theorem wa_bdd (h : X → Y) (hh : ContDiff ℝ 1 h) (hb : ∀ x, ‖h x‖ ≤ 1) (hb' : ∀ x, ‖fderiv ℝ h x‖ ≤ 1)
    (δ : X → ℝ) (hδ : Continuous δ) (hδ0 : ∀ x, 0 < δ x) :
    ∃ K : X → Y, ContDiff ℝ ω K ∧ ∀ x, ‖K x - h x‖ ≤ δ x ∧ ‖fderiv ℝ K x - fderiv ℝ h x‖ ≤ δ x := by
  borelize X
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have : SecondCountableTopology X := secondCountable_of_proper
  let γ : X → ℝ := fun v => Real.exp (-‖v‖ ^ 2)
  have hγ0 : ∀ v, 0 < γ v := fun v => Real.exp_pos _
  have hγc : Continuous γ := by fun_prop
  have hγi : Integrable γ := gauss_int1
  let Z := ∫ v, γ v
  have hZ : 0 < Z := gauss_pos
  let c₁ := ∫ v, γ v * ‖v‖
  have hc₁ : 0 ≤ c₁ := integral_nonneg fun v => mul_nonneg (hγ0 v).le (norm_nonneg _)
  have hh' : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  let j : X × ℝ → X → ℝ := fun q v =>
    γ v * (‖h (q.1 - q.2 • v) - h q.1‖ + ‖fderiv ℝ h (q.1 - q.2 • v) - fderiv ℝ h q.1‖)
  have hjc : Continuous (uncurry j) := by
    have e1 : Continuous fun z : (X × ℝ) × X => z.1.1 - z.1.2 • z.2 := by fun_prop
    have e2 : Continuous fun z : (X × ℝ) × X => z.1.1 := by fun_prop
    exact (hγc.comp continuous_snd).mul
      (((hh.continuous.comp e1).sub (hh.continuous.comp e2)).norm.add ((hh'.comp e1).sub (hh'.comp e2)).norm)
  have hjb : ∀ q v, ‖j q v‖ ≤ γ v * 4 := by
    intro q v
    rw [Real.norm_of_nonneg (mul_nonneg (hγ0 v).le (by positivity))]
    refine mul_le_mul_of_nonneg_left ?_ (hγ0 v).le
    have h1 := norm_sub_le (h (q.1 - q.2 • v)) (h q.1)
    have h2 := norm_sub_le (fderiv ℝ h (q.1 - q.2 • v)) (fderiv ℝ h q.1)
    linarith [hb (q.1 - q.2 • v), hb q.1, hb' (q.1 - q.2 • v), hb' q.1]
  have hji : ∀ q, Integrable (j q) := fun q =>
    (hγi.mul_const 4).mono' (hjc.comp (by fun_prop : Continuous fun v => (q, v))).aestronglyMeasurable
      (Filter.Eventually.of_forall (hjb q))
  let J : X × ℝ → ℝ := fun q => ∫ v, j q v
  have hJc : Continuous J :=
    continuous_of_dominated (fun q => (hji q).aestronglyMeasurable)
      (fun q => Filter.Eventually.of_forall (hjb q)) (hγi.mul_const 4)
      (Filter.Eventually.of_forall fun v => hjc.comp (by fun_prop : Continuous fun q : X × ℝ => (q, v)))
  have hJ0 : ∀ x, J (x, 0) = 0 := by intro x; simp [J, j]
  let δ₃ : X → ℝ := fun x => Z * δ x / 2
  have hδ₃ : Continuous δ₃ := (continuous_const.mul hδ).div_const _
  have hδ₃0 : ∀ x, 0 < δ₃ x := fun x => by have := hδ0 x; simp only [δ₃]; positivity
  obtain ⟨s, hs⟩ : ∃ s : C(X, ℝ), ∀ x, s x ∈ {y : ℝ | 0 < y ∧ ∀ t ∈ Icc 0 y, J (x, t) < δ₃ x} := by
    refine exists_continuous_forall_mem_convex_of_local_const (fun x => ?_) (fun x => ?_)
    · intro a ha b hb u v hu hv huv
      have hcomb : u • a + v • b ≤ max a b := by
        simp only [smul_eq_mul]
        calc u * a + v * b ≤ u * max a b + v * max a b := by
              gcongr
              exacts [le_max_left _ _, le_max_right _ _]
          _ = max a b := by rw [← add_mul, huv, one_mul]
      constructor
      · simp only [smul_eq_mul]
        have ha0 := ha.1
        have hb0 := hb.1
        rcases hu.eq_or_lt with h | h
        · have : v = 1 := by linarith
          rw [← h, this]; simpa using hb0
        · have : 0 ≤ v * b := by positivity
          have : 0 < u * a := by positivity
          linarith
      · intro t ht
        rcases le_max_iff.1 (ht.2.trans hcomb) with h | h
        · exact ha.2 t ⟨ht.1, h⟩
        · exact hb.2 t ⟨ht.1, h⟩
    · have h1 : IsOpen {q : X × ℝ | J q < δ₃ q.1} := isOpen_lt hJc (hδ₃.comp continuous_fst)
      have h2 : ((x, 0) : X × ℝ) ∈ {q : X × ℝ | J q < δ₃ q.1} := by
        show J (x, 0) < δ₃ x
        rw [hJ0]; exact hδ₃0 x
      obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 h1 _ h2
      refine ⟨ε / 2, ?_⟩
      filter_upwards [ball_mem_nhds x hε] with y hy
      refine ⟨by positivity, fun t ht => ?_⟩
      have : ((y, t) : X × ℝ) ∈ ball ((x, 0) : X × ℝ) ε := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨hy, ?_⟩
        show dist t 0 < ε
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2]
      exact hεb this
  obtain ⟨σ, hσ, hσ'⟩ := dl (fun x => (s x)⁻¹ + c₁ / δ₃ x + 1)
    (((s.continuous.inv₀ fun x => (hs x).1.ne').add (continuous_const.div hδ₃ fun x => (hδ₃0 x).ne')).add
      continuous_const)
  have hM : ∀ x, 0 < (s x)⁻¹ ∧ 0 ≤ c₁ / δ₃ x := fun x =>
    ⟨inv_pos.2 (hs x).1, div_nonneg hc₁ (hδ₃0 x).le⟩
  have hσ0 : ∀ x, 0 < σ x := fun x => (hσ' x).1
  have hσs : ∀ x, σ x ≤ s x := by
    intro x
    have h1 := (hσ' x).2.1
    have h2 := hM x
    have h3 : (s x)⁻¹ * σ x ≤ 1 := by nlinarith [hσ0 x]
    rwa [inv_mul_le_iff₀ (hs x).1, mul_one] at h3
  have hσd1 : ∀ x, ‖fderiv ℝ σ x‖ ≤ 1 := by
    intro x
    have h1 := (hσ' x).2.2
    have h2 := hM x
    nlinarith [norm_nonneg (fderiv ℝ σ x)]
  have hσd2 : ∀ x, ‖fderiv ℝ σ x‖ * c₁ ≤ δ₃ x := by
    intro x
    have h1 := (hσ' x).2.2
    have h2 := hM x
    have h3 : c₁ / δ₃ x * ‖fderiv ℝ σ x‖ ≤ 1 := by nlinarith [norm_nonneg (fderiv ℝ σ x)]
    have h4 := hδ₃0 x
    rw [div_mul_eq_mul_div, div_le_one h4] at h3
    linarith
  have hσdiff : Differentiable ℝ σ := hσ.differentiable (by simp)
  let F : X → X → Y := fun x v => γ v • h (x - σ x • v)
  let F' : X → X → X →L[ℝ] Y := fun x v =>
    γ v • (fderiv ℝ h (x - σ x • v)).comp (ContinuousLinearMap.id ℝ X - (fderiv ℝ σ x).smulRight v)
  have hcv : ∀ x, Continuous fun v : X => x - σ x • v := fun x => by fun_prop
  have hFc : ∀ x, Continuous (F x) := fun x => hγc.smul (hh.continuous.comp (hcv x))
  have hFi : ∀ x, Integrable (F x) := fun x =>
    hγi.mono' (hFc x).aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      simp only [F]
      rw [norm_smul, Real.norm_of_nonneg (hγ0 v).le]
      exact mul_le_of_le_one_right (hγ0 v).le (hb _))
  have hF'c : ∀ x, Continuous (F' x) := by
    intro x
    refine hγc.smul ((hh'.comp (hcv x)).clm_comp (continuous_const.sub ?_))
    exact (ContinuousLinearMap.smulRightL ℝ X X (fderiv ℝ σ x)).continuous
  have hF'n : ∀ x v, ‖F' x v‖ ≤ γ v + γ v * ‖v‖ := by
    intro x v
    simp only [F']
    rw [norm_smul, Real.norm_of_nonneg (hγ0 v).le]
    have h1 : ‖ContinuousLinearMap.id ℝ X - (fderiv ℝ σ x).smulRight v‖ ≤ 1 + ‖v‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_of_le_one_left (norm_nonneg _) (hσd1 x)
    have h2 : ‖(fderiv ℝ h (x - σ x • v)).comp (ContinuousLinearMap.id ℝ X - (fderiv ℝ σ x).smulRight v)‖
        ≤ 1 * (1 + ‖v‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hb' _) h1 (norm_nonneg _) zero_le_one)
    calc _ ≤ γ v * (1 * (1 + ‖v‖)) := mul_le_mul_of_nonneg_left h2 (hγ0 v).le
      _ = _ := by ring
  have hbi : Integrable fun v => γ v + γ v * ‖v‖ := hγi.add gauss_mom
  have hF'i : ∀ x, Integrable (F' x) := fun x =>
    hbi.mono' (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall (hF'n x))
  have hder : ∀ x, HasFDerivAt (fun x => ∫ v, F x v) (∫ v, F' x v) x := by
    intro x
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun v => γ v + γ v * ‖v‖)
      Filter.univ_mem (Filter.Eventually.of_forall fun x => (hFc x).aestronglyMeasurable) (hFi x)
      (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall fun v x _ => hF'n x v) hbi
      (Filter.Eventually.of_forall fun v x _ => ?_)
    have h1 : HasFDerivAt (fun x => x - σ x • v)
        (ContinuousLinearMap.id ℝ X - (fderiv ℝ σ x).smulRight v) x :=
      (hasFDerivAt_id x).sub ((hσdiff x).hasFDerivAt.smul_const v)
    exact ((hhd _).hasFDerivAt.comp x h1).const_smul (γ v)
  let K : X → Y := fun x => Z⁻¹ • ∫ v, F x v
  have hKd : ∀ x, HasFDerivAt K (Z⁻¹ • ∫ v, F' x v) x := fun x => (hder x).const_smul _
  have hJx : ∀ x, J (x, σ x) < δ₃ x := fun x => (hs x).2 _ ⟨(hσ0 x).le, hσs x⟩
  refine ⟨K, (conv_analytic h hh.continuous hb σ hσ hσ0).const_smul _, fun x => ⟨?_, ?_⟩⟩
  · have h1 : K x - h x = Z⁻¹ • ∫ v, γ v • (h (x - σ x • v) - h x) := by
      have h2 : ∫ v, γ v • (h (x - σ x • v) - h x) = (∫ v, F x v) - Z • h x := by
        simp only [smul_sub]
        rw [integral_sub (hFi x) (hγi.smul_const _), integral_smul_const]
      rw [h2, smul_sub, smul_smul, inv_mul_cancel₀ hZ.ne', one_smul]
    have h2 : ‖∫ v, γ v • (h (x - σ x • v) - h x)‖ ≤ J (x, σ x) := by
      refine norm_integral_le_of_norm_le (hji (x, σ x)) (Filter.Eventually.of_forall fun v => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hγ0 v).le]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (hγ0 v).le
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hZ.le), inv_mul_le_iff₀ hZ]
    have h3 := hJx x
    have h4 := hδ0 x
    simp only [δ₃] at h3
    nlinarith
  · rw [(hKd x).fderiv]
    have h1 : Z⁻¹ • (∫ v, F' x v) - fderiv ℝ h x = Z⁻¹ • ∫ v, (F' x v - γ v • fderiv ℝ h x) := by
      rw [integral_sub (hF'i x) (hγi.smul_const _), integral_smul_const, smul_sub, smul_smul,
        inv_mul_cancel₀ hZ.ne', one_smul]
    have h2 : ‖∫ v, (F' x v - γ v • fderiv ℝ h x)‖ ≤ J (x, σ x) + ‖fderiv ℝ σ x‖ * c₁ := by
      have h3 : J (x, σ x) + ‖fderiv ℝ σ x‖ * c₁ = ∫ v, (j (x, σ x) v + ‖fderiv ℝ σ x‖ * (γ v * ‖v‖)) := by
        rw [integral_add (hji _) (gauss_mom.const_mul _), integral_const_mul]
      rw [h3]
      refine norm_integral_le_of_norm_le ((hji _).add (gauss_mom.const_mul _))
        (Filter.Eventually.of_forall fun v => ?_)
      have h4 : F' x v - γ v • fderiv ℝ h x = γ v • ((fderiv ℝ h (x - σ x • v) - fderiv ℝ h x) -
          (fderiv ℝ h (x - σ x • v)).comp ((fderiv ℝ σ x).smulRight v)) := by
        simp only [F']
        rw [← smul_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
        congr 1; abel
      rw [h4, norm_smul, Real.norm_of_nonneg (hγ0 v).le]
      have h5 : ‖(fderiv ℝ h (x - σ x • v)).comp ((fderiv ℝ σ x).smulRight v)‖ ≤ ‖fderiv ℝ σ x‖ * ‖v‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_of_le_one_left (by positivity) (hb' _)
      calc _ ≤ γ v * (‖fderiv ℝ h (x - σ x • v) - fderiv ℝ h x‖ + ‖fderiv ℝ σ x‖ * ‖v‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (hγ0 v).le
            exact (norm_sub_le _ _).trans (by gcongr)
        _ ≤ γ v * (‖h (x - σ x • v) - h x‖ + ‖fderiv ℝ h (x - σ x • v) - fderiv ℝ h x‖) +
            ‖fderiv ℝ σ x‖ * (γ v * ‖v‖) := by
            have := mul_nonneg (hγ0 v).le (norm_nonneg (h (x - σ x • v) - h x))
            nlinarith
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hZ.le), inv_mul_le_iff₀ hZ]
    have h3 := hJx x
    have h4 := hσd2 x
    simp only [δ₃] at h3 h4
    linarith

theorem whitney (g : X → Y) (hg : ContDiff ℝ 1 g) (δ : X → ℝ) (hδ : Continuous δ) (hδ0 : ∀ x, 0 < δ x) :
    ∃ G : X → Y, ContDiff ℝ ω G ∧ ∀ x, ‖G x - g x‖ < δ x ∧ ‖fderiv ℝ G x - fderiv ℝ g x‖ < δ x := by
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  obtain ⟨ρ, hρ, hρ'⟩ := dl (fun x => 2 * (1 + ‖g x‖ + ‖fderiv ℝ g x‖))
    (continuous_const.mul ((continuous_const.add hg.continuous.norm).add hg'.norm))
  have hρ0 : ∀ x, 0 < ρ x := fun x => (hρ' x).1
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  let ri : X → ℝ := fun x => (ρ x)⁻¹
  have hri : ContDiff ℝ ω ri := hρ.inv fun x => (hρ0 x).ne'
  have hrid : Differentiable ℝ ri := hri.differentiable (by simp)
  have hri0 : ∀ x, 0 < ri x := fun x => inv_pos.2 (hρ0 x)
  let h : X → Y := fun x => ρ x • g x
  have hh : ContDiff ℝ 1 h := (hρ.of_le (by simp)).smul hg
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  obtain ⟨K, hK, hK'⟩ := wa_bdd h hh (by
      intro x
      have h1 := (hρ' x).2.1
      have h2 := hρ0 x
      simp only [h]
      rw [norm_smul, Real.norm_of_nonneg h2.le]
      nlinarith [norm_nonneg (g x), norm_nonneg (fderiv ℝ g x), mul_nonneg h2.le (norm_nonneg (g x)),
        mul_nonneg h2.le (norm_nonneg (fderiv ℝ g x))]) (by
      intro x
      have h1 := (hρ' x).2.1
      have h2 := hρ0 x
      have h3 := (hρ' x).2.2
      have h4 : HasFDerivAt h (ρ x • fderiv ℝ g x + (fderiv ℝ ρ x).smulRight (g x)) x :=
        (hρd x).hasFDerivAt.smul (hgd x).hasFDerivAt
      rw [h4.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg h2.le]
      have p1 := mul_nonneg h2.le (norm_nonneg (g x))
      have p2 := mul_nonneg h2.le (norm_nonneg (fderiv ℝ g x))
      have p3 := mul_nonneg (norm_nonneg (fderiv ℝ ρ x)) (norm_nonneg (g x))
      have p4 := mul_nonneg (norm_nonneg (fderiv ℝ ρ x)) (norm_nonneg (fderiv ℝ g x))
      nlinarith [norm_nonneg (fderiv ℝ ρ x)])
    (fun x => δ x / (2 * (1 + ri x + ‖fderiv ℝ ri x‖)))
    (hδ.div (continuous_const.mul ((continuous_const.add hri.continuous).add
      (hri.continuous_fderiv (by simp)).norm)) fun x => by have := hri0 x; positivity)
    (fun x => by have := hri0 x; have := hδ0 x; positivity)
  have hKd : Differentiable ℝ K := hK.differentiable (by simp)
  refine ⟨fun x => ri x • K x, hri.smul hK, fun x => ?_⟩
  obtain ⟨k1, k2⟩ := hK' x
  have hr := hri0 x
  have hd := hδ0 x
  have hn := norm_nonneg (fderiv ℝ ri x)
  set D := 2 * (1 + ri x + ‖fderiv ℝ ri x‖) with hD
  have hD0 : 0 < D := by positivity
  have hq : 0 < δ x / D := by positivity
  have hqD : δ x / D * D = δ x := div_mul_cancel₀ _ hD0.ne'
  have key : ∀ q : ℝ, 0 < q → q * D = δ x → ri x * q < δ x ∧ ri x * q + ‖fderiv ℝ ri x‖ * q < δ x := by
    intro q hq h
    rw [← h, hD]
    constructor <;> nlinarith [mul_pos hq hr, mul_nonneg hq.le hn]
  obtain ⟨key1, key2⟩ := key _ hq hqD
  have hgx : ∀ x, g x = ri x • h x := by
    intro x; simp only [ri, h, smul_smul, inv_mul_cancel₀ (hρ0 x).ne', one_smul]
  have hgf : g = fun x => ri x • h x := funext hgx
  constructor
  · rw [hgx x, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    calc ri x * ‖K x - h x‖ ≤ ri x * (δ x / D) := by gcongr
      _ < δ x := key1
  · have d1 : HasFDerivAt (fun x => ri x • K x) (ri x • fderiv ℝ K x + (fderiv ℝ ri x).smulRight (K x)) x :=
      (hrid x).hasFDerivAt.smul (hKd x).hasFDerivAt
    have d2 : HasFDerivAt g (ri x • fderiv ℝ h x + (fderiv ℝ ri x).smulRight (h x)) x := by
      have : HasFDerivAt (fun x => ri x • h x) (ri x • fderiv ℝ h x + (fderiv ℝ ri x).smulRight (h x)) x :=
        (hrid x).hasFDerivAt.smul (hhd x).hasFDerivAt
      rwa [← hgf] at this
    rw [d1.fderiv, d2.fderiv]
    have e : ri x • fderiv ℝ K x + (fderiv ℝ ri x).smulRight (K x) -
        (ri x • fderiv ℝ h x + (fderiv ℝ ri x).smulRight (h x)) =
        ri x • (fderiv ℝ K x - fderiv ℝ h x) + (fderiv ℝ ri x).smulRight (K x - h x) := by
      ext v; simp only [ContinuousLinearMap.smulRight_apply, add_apply, sub_apply, smul_apply, smul_sub]; abel
    rw [e]
    calc _ ≤ ri x * ‖fderiv ℝ K x - fderiv ℝ h x‖ + ‖fderiv ℝ ri x‖ * ‖K x - h x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hr.le, ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ ri x * (δ x / D) + ‖fderiv ℝ ri x‖ * (δ x / D) := by gcongr
      _ < δ x := key2

end wa


section final

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem lin_lb (L : X →L[ℝ] Y) (hL : Injective L) : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ ‖L v‖ := by
  obtain ⟨K, hK, h⟩ := (L : X →ₗ[ℝ] Y).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK', fun v => ?_⟩
  have h1 := h.le_mul_dist v 0
  rw [inv_mul_le_iff₀ hK']
  simpa using h1

theorem low_bound (g : X → Y) (hg : ContDiff ℝ 1 g) {K : Set X} (hK : IsCompact K) (hi : InjOn g K)
    (hd : ∀ x ∈ K, Injective (fderiv ℝ g x)) :
    ∃ c : ℝ, 0 < c ∧ (∀ x ∈ K, ∀ y ∈ K, c * ‖x - y‖ ≤ ‖g x - g y‖) ∧
      ∀ x ∈ K, ∀ v, c * ‖v‖ ≤ ‖fderiv ℝ g x v‖ := by
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨c₁, hc₁, h1⟩ : ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K ×ˢ K, c * ‖q.1 - q.2‖ ≤ ‖g q.1 - g q.2‖ := by
    refine (hK.prod hK).induction_on (p := fun S => ∃ c : ℝ, 0 < c ∧ ∀ q ∈ S, c * ‖q.1 - q.2‖ ≤ ‖g q.1 - g q.2‖)
      ⟨1, one_pos, by simp⟩ (fun s t hst ⟨c, hc, h⟩ => ⟨c, hc, fun q hq => h q (hst hq)⟩) ?_ ?_
    · rintro s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      refine ⟨min c c', lt_min hc hc', ?_⟩
      rintro q (hq | hq)
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h q hq)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (h' q hq)
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only at hx hy
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨c, hc, hcv⟩ := lin_lb _ (hd x hx)
        have hs : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.contDiffAt.hasStrictFDerivAt (by simp)
        have h2 := hs.isLittleO.def (half_pos hc)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds h2, c / 2, half_pos hc, fun q hq => ?_⟩
        have h3 : ‖g q.1 - g q.2 - fderiv ℝ g x (q.1 - q.2)‖ ≤ c / 2 * ‖q.1 - q.2‖ := hq
        have h4 := hcv (q.1 - q.2)
        have h5 := norm_sub_norm_le (fderiv ℝ g x (q.1 - q.2)) (g q.1 - g q.2)
        rw [norm_sub_rev (fderiv ℝ g x (q.1 - q.2)) (g q.1 - g q.2)] at h5
        linarith
      · have hm : 0 < ‖g x - g y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hxy (hi hx hy h))
        have e1 : Continuous fun q : X × X => ‖g q.1 - g q.2‖ :=
          ((hg.continuous.comp continuous_fst).sub (hg.continuous.comp continuous_snd)).norm
        have e2 : Continuous fun q : X × X => ‖q.1 - q.2‖ := (continuous_fst.sub continuous_snd).norm
        have h2 : {q : X × X | ‖g x - g y‖ / 2 < ‖g q.1 - g q.2‖ ∧ ‖q.1 - q.2‖ < ‖x - y‖ + 1} ∈ 𝓝 (x, y) :=
          ((isOpen_lt continuous_const e1).inter (isOpen_lt e2 continuous_const)).mem_nhds
            ⟨by show ‖g x - g y‖ / 2 < ‖g x - g y‖; linarith, by show ‖x - y‖ < ‖x - y‖ + 1; linarith⟩
        have hp : 0 < ‖x - y‖ + 1 := by positivity
        refine ⟨_, mem_nhdsWithin_of_mem_nhds h2, ‖g x - g y‖ / 2 / (‖x - y‖ + 1), by positivity, ?_⟩
        rintro q ⟨hq1, hq2⟩
        rw [div_mul_eq_mul_div, div_le_iff₀ hp]
        exact mul_le_mul hq1.le hq2.le (norm_nonneg _) (norm_nonneg _)
  obtain ⟨c₂, hc₂, h2⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ≤ ‖fderiv ℝ g x v‖ := by
    refine hK.induction_on (p := fun S => ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, ∀ v, c * ‖v‖ ≤ ‖fderiv ℝ g x v‖)
      ⟨1, one_pos, by simp⟩ (fun s t hst ⟨c, hc, h⟩ => ⟨c, hc, fun q hq => h q (hst hq)⟩) ?_ ?_
    · rintro s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      refine ⟨min c c', lt_min hc hc', ?_⟩
      rintro q (hq | hq) v
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h q hq v)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (h' q hq v)
    · intro x hx
      obtain ⟨c, hc, hcv⟩ := lin_lb _ (hd x hx)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hg'.continuousAt (ball_mem_nhds _ (half_pos hc))), c / 2,
        half_pos hc, fun y hy v => ?_⟩
      have h3 : ‖fderiv ℝ g y - fderiv ℝ g x‖ < c / 2 := by rw [← dist_eq_norm]; exact hy
      have h4 := (fderiv ℝ g y - fderiv ℝ g x).le_opNorm v
      have h5 := hcv v
      have h6 : ‖fderiv ℝ g y - fderiv ℝ g x‖ * ‖v‖ ≤ c / 2 * ‖v‖ := by gcongr
      have h7 := norm_sub_norm_le (fderiv ℝ g x v) (fderiv ℝ g y v)
      rw [norm_sub_rev, ← sub_apply] at h7
      linarith
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun x hx y hy => ?_, fun x hx v => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h1 (x, y) ⟨hx, hy⟩)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (h2 x hx v)

/-- analytic approximation of a smooth embedding of a compact set -/
theorem embed_analytic (g : X → Y) (hg : ContDiff ℝ 1 g) {K : Set X} (hK : IsCompact K) (hi : InjOn g K)
    (hd : ∀ x ∈ K, Injective (fderiv ℝ g x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : X → Y, ContDiff ℝ ω G ∧ InjOn G K ∧ (∀ x ∈ K, Injective (fderiv ℝ G x)) ∧
      ∀ x, ‖G x - g x‖ < ε := by
  obtain ⟨c, hc, h1, h2⟩ := low_bound g hg hK hi hd
  obtain ⟨G, hG, hG'⟩ := whitney g hg (fun _ => min ε (c / 2)) continuous_const
    (fun _ => lt_min hε (half_pos hc))
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  refine ⟨G, hG, ?_, ?_, fun x => (hG' x).1.trans_le (min_le_left _ _)⟩
  · intro x hx y hy hxy
    have h3 : ‖(G - g) x - (G - g) y‖ ≤ c / 2 * ‖x - y‖ := by
      refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
        (f' := fun x => fderiv ℝ G x - fderiv ℝ g x)
        (fun z _ => ((hGd z).hasFDerivAt.sub (hgd z).hasFDerivAt).hasFDerivWithinAt)
        (fun z _ => ((hG' z).2.trans_le (min_le_right _ _)).le) (mem_univ _) (mem_univ _)
    have h4 : (G - g) x - (G - g) y = -(g x - g y) := by
      simp only [Pi.sub_apply, hxy]; abel
    rw [h4, norm_neg] at h3
    have h5 := h1 x hx y hy
    have h6 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h6)
  · intro x hx
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h3 := (fderiv ℝ G x - fderiv ℝ g x).le_opNorm v
    rw [sub_apply, hv, zero_sub, norm_neg] at h3
    have h4 := h2 x hx v
    have h5 : ‖fderiv ℝ G x - fderiv ℝ g x‖ * ‖v‖ ≤ c / 2 * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((hG' x).2.trans_le (min_le_right _ _)).le (norm_nonneg _)
    have h6 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
    exact norm_le_zero_iff.1 h6

theorem homeo_of (g : X → X) (hg : ContDiff ℝ ∞ g) (hi : Injective g)
    (hd : ∀ x, Injective (fderiv ℝ g x)) (f : X ≃ₜ X) (hfg : ∀ x, dist (g x) (f x) ≤ 1) :
    ∃ e : X ≃ₜ X, (∀ x, e x = g x) ∧ ContDiff ℝ ∞ e.symm := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  let D : X → X ≃L[ℝ] X := fun x =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g x).toLinearMap (hd x)).toContinuousLinearEquiv
  have hD : ∀ x, ((D x : X ≃L[ℝ] X) : X →L[ℝ] X) = fderiv ℝ g x := by intro x; ext v; rfl
  have hD' : ∀ x, HasFDerivAt g (D x : X →L[ℝ] X) x := by
    intro x; rw [hD]; exact (hgd x).hasFDerivAt
  have hopen : IsOpenMap g := isOpenMap_of_hasStrictFDerivAt_equiv fun x =>
    hg.contDiffAt.hasStrictFDerivAt' (hD' x) (by simp)
  have hcl : IsClosedMap g := by
    have h1 : IsProperMap g := by
      rw [isProperMap_iff_tendsto_cocompact]
      refine ⟨hg.continuous, ?_⟩
      have h2 : Filter.Tendsto (fun x => ‖f x‖) (Filter.cocompact X) Filter.atTop :=
        tendsto_norm_cocompact_atTop.comp f.isClosedEmbedding.tendsto_cocompact
      rw [← Metric.cobounded_eq_cocompact (α := X)] at h2 ⊢
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine Filter.tendsto_atTop_mono (fun x => ?_) (Filter.tendsto_atTop_add_const_right _ (-1) h2)
      have h3 := hfg x
      rw [dist_comm, dist_eq_norm] at h3
      have := norm_sub_norm_le (f x) (g x)
      linarith
    exact h1.isClosedMap
  have hsurj : Surjective g := by
    rw [← range_eq_univ]
    have h1 : IsClopen (range g) := ⟨hcl.isClosed_range, hopen.isOpen_range⟩
    exact h1.eq_univ ⟨g 0, mem_range_self 0⟩
  let e : X ≃ₜ X := (Equiv.ofBijective g ⟨hi, hsurj⟩).toHomeomorphOfContinuousOpen hg.continuous hopen
  exact ⟨e, fun x => rfl, e.contDiff_symm (f₀' := D) hD' hg⟩

theorem diffeo_analytic (g : X ≃ₜ X) (hg : ContDiff ℝ 1 g) (hg' : ContDiff ℝ 1 g.symm) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : X ≃ₜ X, ContDiff ℝ ω G ∧ ContDiff ℝ ω G.symm ∧ ∀ x, dist (g x) (G x) < ε := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hgd' : Differentiable ℝ g.symm := hg'.differentiable (by simp)
  let B : X → ℝ := fun x => ‖fderiv ℝ g.symm (g x)‖
  have hB : Continuous B := ((hg'.continuous_fderiv (by simp)).comp g.continuous).norm
  have hB0 : ∀ x, 0 ≤ B x := fun x => norm_nonneg _
  obtain ⟨G, hG, hG'⟩ := whitney g hg (fun x => min ε (1 / (2 * (1 + B x))))
    (continuous_const.min (continuous_const.div (continuous_const.mul (continuous_const.add hB))
      fun x => by have := hB0 x; positivity))
    (fun x => lt_min hε (by have := hB0 x; positivity))
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hid : ∀ x, (fderiv ℝ g x).comp (fderiv ℝ g.symm (g x)) = ContinuousLinearMap.id ℝ X := by
    intro x
    have h1 : HasFDerivAt (g ∘ g.symm) ((fderiv ℝ g (g.symm (g x))).comp (fderiv ℝ g.symm (g x))) (g x) :=
      (hgd _).hasFDerivAt.comp _ (hgd' _).hasFDerivAt
    rw [g.symm_apply_apply] at h1
    have h2 : g ∘ g.symm = id := by ext y; simp
    rw [h2] at h1
    exact h1.unique (hasFDerivAt_id _)
  have hhalf : ∀ x, ‖fderiv ℝ G x - fderiv ℝ g x‖ * B x ≤ 1 / 2 := by
    intro x
    have h1 := ((hG' x).2.trans_le (min_le_right _ _)).le
    have h2 := hB0 x
    calc _ ≤ 1 / (2 * (1 + B x)) * B x := by gcongr
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  let Φ : X → X := G ∘ g.symm
  have hΦ : ∀ y, HasFDerivAt Φ ((fderiv ℝ G (g.symm y)).comp (fderiv ℝ g.symm y)) y := fun y =>
    (hGd _).hasFDerivAt.comp y (hgd' y).hasFDerivAt
  have hΦ' : ∀ y, ‖(fderiv ℝ G (g.symm y)).comp (fderiv ℝ g.symm y) - ContinuousLinearMap.id ℝ X‖ ≤ 1 / 2 := by
    intro y
    obtain ⟨x, rfl⟩ := g.surjective y
    rw [g.symm_apply_apply, ← hid x, ← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (hhalf x)
  have happ : ApproximatesLinearOn Φ ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) : X →L[ℝ] X) univ (1 / 2 : NNReal) := by
    intro x _ y _
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun y => Φ y - y)
      (f' := fun y => (fderiv ℝ G (g.symm y)).comp (fderiv ℝ g.symm y) - ContinuousLinearMap.id ℝ X)
      (fun z _ => ((hΦ z).sub (hasFDerivAt_id z)).hasFDerivWithinAt)
      (fun z _ => hΦ' z) (mem_univ y) (mem_univ x)
    have h2 : Φ x - Φ y - ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) : X →L[ℝ] X) (x - y) =
        Φ x - x - (Φ y - y) := by simp; abel
    rw [h2]
    simpa using h1
  have hc : Subsingleton X ∨ (1 / 2 : NNReal) < ‖((ContinuousLinearEquiv.refl ℝ X).symm : X →L[ℝ] X)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial X with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ X).symm : X →L[ℝ] X)‖₊ = 1 := by
        apply NNReal.eq
        exact ContinuousLinearMap.norm_id
      rw [this, inv_one]
      exact NNReal.half_lt_self one_ne_zero
  let ΦH : X ≃ₜ X := happ.toHomeomorph Φ hc
  let e : X ≃ₜ X := g.trans ΦH
  have he : ∀ x, e x = G x := by
    intro x
    show Φ (g x) = G x
    simp [Φ]
  have he' : (e : X → X) = G := funext he
  have hinj : ∀ x, Injective (fderiv ℝ G x) := by
    intro x
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : v = fderiv ℝ g.symm (g x) (fderiv ℝ g x v) := by
      have h2 : HasFDerivAt (g.symm ∘ g) ((fderiv ℝ g.symm (g x)).comp (fderiv ℝ g x)) x :=
        (hgd' _).hasFDerivAt.comp _ (hgd _).hasFDerivAt
      have h3 : g.symm ∘ g = id := by ext y; simp
      rw [h3] at h2
      have h4 := h2.unique (hasFDerivAt_id _)
      have := congrArg (fun T : X →L[ℝ] X => T v) h4
      simpa using this.symm
    have h2 : ‖v‖ ≤ B x * ‖fderiv ℝ g x v‖ := by
      conv_lhs => rw [h1]
      exact ContinuousLinearMap.le_opNorm _ _
    have h3 : ‖fderiv ℝ g x v‖ ≤ ‖fderiv ℝ G x - fderiv ℝ g x‖ * ‖v‖ := by
      have := (fderiv ℝ G x - fderiv ℝ g x).le_opNorm v
      rwa [sub_apply, hv, zero_sub, norm_neg] at this
    have h4 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
      calc ‖v‖ ≤ B x * (‖fderiv ℝ G x - fderiv ℝ g x‖ * ‖v‖) :=
            h2.trans (mul_le_mul_of_nonneg_left h3 (hB0 x))
        _ = ‖fderiv ℝ G x - fderiv ℝ g x‖ * B x * ‖v‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hhalf x) (norm_nonneg _)
    exact norm_le_zero_iff.1 (by linarith)
  let D : X → X ≃L[ℝ] X := fun x =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ G x).toLinearMap (hinj x)).toContinuousLinearEquiv
  have hD : ∀ x, ((D x : X ≃L[ℝ] X) : X →L[ℝ] X) = fderiv ℝ G x := by intro x; ext v; rfl
  have hD' : ∀ x, HasFDerivAt e (D x : X →L[ℝ] X) x := by
    intro x; rw [hD, he']; exact (hGd x).hasFDerivAt
  have hGe : ContDiff ℝ ω e := by rw [he']; exact hG
  refine ⟨e, hGe, e.contDiff_symm (f₀' := D) hD' hGe, fun x => ?_⟩
  rw [he, dist_comm, dist_eq_norm]
  exact (hG' x).1.trans_le (min_le_left _ _)

end final


section main

theorem part1 (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (Q : Set (EuclideanSpace ℝ (Fin n))) (hQ : Q = {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1})
    (hf : ContinuousOn f Q) (hi : InjOn f Q) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.space = Q)
    (hlf : LocallyFinite (fun s : K.faces => convexHull ℝ ((s : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))))
    (haff : ∀ s ∈ K.faces, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      Set.EqOn f A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)), ContDiff ℝ ω g ∧ InjOn g Q ∧
      (∀ x ∈ Q, Injective (fderiv ℝ g x)) ∧ ∀ x ∈ Q, dist (f x) (g x) < ε := by
  obtain ⟨hcount, hSc, hSv, hcov, hab⟩ := pl_data hi (by simp) K hK hlf haff
  have hQc : IsCompact Q := by
    have h1 : Q = (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' (univ.pi fun _ => Icc (0 : ℝ) 1) := by
      ext x
      rw [hQ]
      constructor
      · intro hx; exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
      · rintro ⟨y, hy, rfl⟩ i; exact hy i (mem_univ i)
    rw [h1]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  let J : Fin n → Set ℝ := fun _ => Ioo 0 1
  have hJQ : Box J ⊆ Q := by
    intro x hx; rw [hQ]; exact fun i => Ioo_subset_Icc_self (hx i)
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => 1 / 2)
  have hci : ∀ i, c i = 1 / 2 := fun i => rfl
  have hcJ : c ∈ Box J := fun i => by rw [hci]; constructor <;> norm_num
  have hbd : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ Q ∧ ‖f x‖ ≤ R} := fun R =>
    hQc.isBounded.subset fun x hx => hx.1
  obtain ⟨g₀, hg₀, hg₀f⟩ := boxes hQc.isClosed hf hi hbd J (fun _ => isOpen_Ioo) (fun _ => convex_Ioo _ _) hJQ
    ⟨c, hcJ⟩ (fun s : K.faces => convexHull ℝ ((s : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    hSc hSv (hJQ.trans hcov) (fun x _ => hlf x) hab (ε / 4) (by positivity)
  obtain ⟨R, hR⟩ := hQc.isBounded.subset_closedBall c
  have hfu := hQc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hfu
  obtain ⟨d, hd, hfu⟩ := hfu (ε / 4) (by positivity)
  let η : ℝ := min (1 / 2) (d / (2 * (|R| + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η * |R| < d := by
    have h1 : η ≤ d / (2 * (|R| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg R]
  clear_value η
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => c + (1 - η) • (x - c)
  have hTs : ContDiff ℝ ∞ T := contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)
  have hTd : ∀ x, HasFDerivAt T ((1 - η) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := fun x =>
    (((hasFDerivAt_id x).sub_const c).const_smul (1 - η)).const_add c
  have hTi : Injective T := by
    intro x y hxy
    have h1 : (1 - η) • (x - c) = (1 - η) • (y - c) := add_left_cancel hxy
    have h2 := smul_right_injective _ (by linarith : (1 - η) ≠ 0) h1
    exact sub_left_injective h2
  have hTQ : ∀ x ∈ Q, T x ∈ Box J := by
    intro x hx i
    rw [hQ] at hx
    have h1 : T x i = 1 / 2 + (1 - η) * (x i - 1 / 2) := by simp [T, hci]
    have h2 := hx i
    rw [h1]
    constructor
    · nlinarith [h2.1, h2.2]
    · nlinarith [h2.1, h2.2]
  have hTdist : ∀ x ∈ Q, dist x (T x) < d := by
    intro x hx
    have h1 : x - T x = η • (x - c) := by simp only [T]; rw [sub_smul, one_smul]; abel
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg hη0.le, ← dist_eq_norm]
    have h2 := mem_closedBall.1 (hR hx)
    have h3 : dist x c ≤ |R| := h2.trans (le_abs_self R)
    exact (mul_le_mul_of_nonneg_left h3 hη0.le).trans_lt hη2
  let O : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' Box J
  have hO : IsOpen O := hg₀.opn.preimage hTs.continuous
  obtain ⟨δ, hδ, hδO⟩ := hQc.exists_thickening_subset_open hO hTQ
  obtain ⟨ψ, hψs, -, hψ1, hψn, -⟩ := cut (thickening (δ / 3) Q) 0 (by intro x hx t _; simpa using hx)
    (by positivity : 0 < δ / 3)
  let g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun x => ψ x • g₀ (T x)
  have hg₂s : ContDiff ℝ ∞ g₂ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · have h1 : ContDiffAt ℝ ∞ g₀ (T x) := hg₀.smooth.contDiffAt (hg₀.opn.mem_nhds hx)
      exact hψs.contDiffAt.smul (h1.comp x hTs.contDiffAt)
    · have h1 : g₂ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [ball_mem_nhds x (by positivity : 0 < δ / 3)] with y hy
        have h2 : ψ y = 0 := by
          by_contra h
          obtain ⟨z, hz, hyz⟩ := hψn y h
          obtain ⟨q, hq, hzq⟩ := mem_thickening_iff.1 hz
          apply hx
          apply hδO
          refine mem_thickening_iff.2 ⟨q, hq, ?_⟩
          have h3 := mem_ball'.1 hy
          linarith [dist_triangle4 x y z q]
        simp [g₂, h2]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hg₂e : ∀ x ∈ Q, g₂ =ᶠ[𝓝 x] fun x => g₀ (T x) := by
    intro x hx
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (by positivity : 0 < δ / 3) Q hx)] with y hy
    simp [g₂, hψ1 y hy]
  obtain ⟨G, hG, hGi, hGd, hGg⟩ := embed_analytic g₂ (hg₂s.of_le (by simp)) hQc (by
      intro x hx y hy hxy
      rw [(hg₂e x hx).eq_of_nhds, (hg₂e y hy).eq_of_nhds] at hxy
      exact hTi (hg₀.inj (hJQ (hTQ x hx)) (hJQ (hTQ y hy)) hxy)) (by
      intro x hx
      rw [(hg₂e x hx).fderiv_eq]
      have h1 : HasFDerivAt g₀ (fderiv ℝ g₀ (T x)) (T x) :=
        ((hg₀.smooth.contDiffAt (hg₀.opn.mem_nhds (hTQ x hx))).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun x => g₀ (T x)) _ x := h1.comp x (hTd x)
      rw [h2.fderiv]
      refine (hg₀.imm _ (hTQ x hx)).comp ?_
      intro u v huv
      exact smul_right_injective _ (by linarith : (1 - η) ≠ 0) huv) (by positivity : 0 < ε / 4)
  refine ⟨G, hG, hGi, hGd, fun x hx => ?_⟩
  have h1 := hGg x
  rw [(hg₂e x hx).eq_of_nhds, ← dist_eq_norm, dist_comm] at h1
  have h2 := hg₀f (T x) (hJQ (hTQ x hx))
  rw [dist_comm] at h2
  have h3 := hfu x hx (T x) (hJQ (hTQ x hx)) (hTdist x hx)
  linarith [dist_triangle4 (f x) (f (T x)) (g₀ (T x)) (G x)]

theorem part2 (n : ℕ) (f : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (hK : K.space = univ)
    (hlf : LocallyFinite (fun s : K.faces => convexHull ℝ ((s : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))))
    (haff : ∀ s ∈ K.faces, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      Set.EqOn f A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n), ContDiff ℝ ω g ∧ ContDiff ℝ ω g.symm ∧
      ∀ x, dist (f x) (g x) < ε := by
  obtain ⟨hcount, hSc, hSv, hcov, hab⟩ := pl_data (U := univ) f.injective.injOn le_rfl K hK hlf haff
  let J : Fin n → Set ℝ := fun _ => univ
  have hJ : Box J = univ := by ext x; simp [Box, J]
  have hbd : ∀ R : ℝ, Bornology.IsBounded {x | x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) ∧ ‖f x‖ ≤ R} := by
    intro R
    have h1 : {x | x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) ∧ ‖f x‖ ≤ R} = f.symm '' closedBall 0 R := by
      ext x
      constructor
      · rintro ⟨-, hx⟩; exact ⟨f x, by simpa using hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨mem_univ _, by simpa using hy⟩
    rw [h1]
    exact ((isCompact_closedBall _ _).image f.symm.continuous).isBounded
  obtain ⟨g₀, hg₀, hg₀f⟩ := boxes isClosed_univ f.continuous.continuousOn f.injective.injOn hbd J
    (fun _ => isOpen_univ) (fun _ => convex_univ) (subset_univ _) (by rw [hJ]; exact univ_nonempty)
    (fun s : K.faces => convexHull ℝ ((s : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    hSc hSv ((subset_univ _).trans hcov) (fun x _ => hlf x) hab (ε / 2) (by positivity)
  rw [hJ] at hg₀
  obtain ⟨e, he, hes⟩ := homeo_of g₀ (contDiffOn_univ.1 hg₀.smooth) (injOn_univ.1 hg₀.inj)
    (fun x => hg₀.imm x (mem_univ x)) f (fun x => hg₀.close x (mem_univ x))
  have he' : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = g₀ := funext he
  obtain ⟨G, hG, hG', hGe⟩ := diffeo_analytic e (by rw [he']; exact (contDiffOn_univ.1 hg₀.smooth).of_le (by simp))
    (hes.of_le (by simp)) (half_pos hε)
  refine ⟨G.toEquiv, hG, hG', fun x => ?_⟩
  have h1 := hGe x
  have h2 := hg₀f x (mem_univ x)
  rw [he] at h1
  rw [dist_comm] at h2
  show dist (f x) (G x) < ε
  linarith [dist_triangle (f x) (g₀ x) (G x)]

end main


end PLS


theorem OMA.solution : type_of% @OMA.S_mo_439845.main := by
  refine ⟨fun n f hf hi hpl ε hε => ?_, fun n f hpl ε hε => ?_⟩
  · obtain ⟨K, hK, hlf, haff⟩ := hpl
    exact PLS.part1 n f _ rfl hf hi K hK hlf haff ε hε
  · obtain ⟨K, hK, hlf, haff⟩ := hpl
    exact PLS.part2 n f K hK hlf haff ε hε
