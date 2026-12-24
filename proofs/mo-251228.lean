import OMAStatements.S_mo_251228
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

-- Problem: Is the increasing union of disk bundles a disk bundle?
-- Upstream: formal-conjectures statements/mo-251228.lean:0 (declaration OMA.S_mo_251228.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof outline. Inside B every U i is locally trivial over M. A germ of a fiberwise
diffeomorphism along the section extends locally by a cutoff argument, and local
extensions are glued by rescaling the fibers. This gives fiberwise diffeomorphisms
U 0 → U i equal to the identity near the section. Compactly supported squeezing maps
then make the trivializations over a fixed neighborhood stabilize on larger and larger
balls, so B is locally trivial, and the first step applied to U i ⊆ B finishes the proof.
-/

open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace OMA.DB

section analysis

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The inverse of a smooth map with injective derivative is smooth. -/
theorem inverse_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {r : ℕ∞ω} (hr : 1 ≤ r) {H H' : X → X} {S : Set X} (hS : IsOpen S)
    (hH : ContDiffOn ℝ r H S) (hl : ∀ x ∈ S, H' (H x) = x)
    (hinj : ∀ x ∈ S, ∀ v, fderiv ℝ H x v = 0 → v = 0)
    {y : X} (hy : H' y ∈ S) (hry : H (H' y) = y) : ContDiffAt ℝ r H' y := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  set x := H' y with hx
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hc : ContDiffAt ℝ r H x := hH.contDiffAt (hS.mem_nhds hy)
  have hk : Function.Injective (fderiv ℝ H x : X →ₗ[ℝ] X) := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => hinj x hy v hv
  let e : X ≃L[ℝ] X := (LinearEquiv.ofInjectiveEndo _ hk).toContinuousLinearEquiv
  have he : HasFDerivAt H (e : X →L[ℝ] X) x := by
    have h1 : (e : X →L[ℝ] X) = fderiv ℝ H x := by
      ext v; simp [e]
    rw [h1]
    exact (hc.differentiableAt hr0).hasFDerivAt
  have hs : HasStrictFDerivAt H (e : X →L[ℝ] X) x := hc.hasStrictFDerivAt' he hr0
  have hloc : ContDiffAt ℝ r (hc.localInverse he hr0) (H x) := hc.to_localInverse he hr0
  have h0 : hc.localInverse he hr0 (H x) = x := hc.localInverse_apply_image he hr0
  have h1 : ∀ᶠ z in 𝓝 (H x), H (hc.localInverse he hr0 z) = z := hs.eventually_right_inverse
  have h2 : ∀ᶠ z in 𝓝 (H x), hc.localInverse he hr0 z ∈ S := by
    apply hloc.continuousAt.eventually_mem
    rw [h0]; exact hS.mem_nhds hy
  rw [← hry]
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [h1, h2] with z hz1 hz2
  conv_lhs => rw [← hz1]
  exact hl _ hz2

omit [FiniteDimensional ℝ F] in
theorem contraction_inverse [CompleteSpace F] {g : F → F} (hg : LipschitzWith (1/2) g) :
    ∃ k : F → F, ∀ x y, x + g x = y ↔ x = k y := by
  have hc : ∀ y, ContractingWith (1/2) (fun x => y - g x) := by
    intro y
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_sub_left]
    exact hg.dist_le_mul a b
  refine ⟨fun y => (hc y).fixedPoint _, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply (hc y).fixedPoint_unique
    change y - g x = x
    rw [← h]; abel
  · have h2 := (hc y).fixedPoint_isFixedPt
    change y - g _ = _ at h2
    subst h
    exact (sub_eq_iff_eq_add.1 h2).symm

/-- Fiberwise perturbation of the identity: the inverse is jointly smooth. -/
theorem perturb_inverse {r : ℕ∞ω} (hr : 1 ≤ r) {S : Set P} (hS : IsOpen S) {g : P × F → F}
    (hg : ContDiffOn ℝ r g (S ×ˢ univ)) (hL : ∀ u ∈ S, LipschitzWith (1/2) (fun x => g (u, x))) :
    ∃ h' : P × F → F, ContDiffOn ℝ r h' (S ×ˢ univ) ∧
      ∀ u ∈ S, ∀ x y, x + g (u, x) = y ↔ x = h' (u, y) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hex : ∀ u, ∃ k : F → F, u ∈ S → ∀ x y, x + g (u, x) = y ↔ x = k y := by
    intro u
    by_cases hu : u ∈ S
    · obtain ⟨k, hk⟩ := contraction_inverse (hL u hu)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨id, fun h => absurd h hu⟩
  choose k hk using hex
  refine ⟨fun a => k a.1 a.2, ?_, fun u hu => hk u hu⟩
  have hSo : IsOpen (S ×ˢ (univ : Set F)) := hS.prod isOpen_univ
  let H : P × F → P × F := fun a => (a.1, a.2 + g a)
  let H' : P × F → P × F := fun a => (a.1, k a.1 a.2)
  have hH : ContDiffOn ℝ r H (S ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add hg)
  have hl : ∀ a ∈ S ×ˢ (univ : Set F), H' (H a) = a := by
    rintro ⟨u, x⟩ ⟨hu, -⟩
    simp only [H, H', Prod.mk.injEq, true_and]
    exact ((hk u hu x _).1 rfl).symm
  have hinj : ∀ a ∈ S ×ˢ (univ : Set F), ∀ v, fderiv ℝ H a v = 0 → v = 0 := by
    rintro a ha ⟨v, w⟩ hv
    have hga : DifferentiableAt ℝ g a := (hg.contDiffAt (hSo.mem_nhds ha)).differentiableAt hr0
    have hd : HasFDerivAt H ((ContinuousLinearMap.fst ℝ P F).prod
        (ContinuousLinearMap.snd ℝ P F + fderiv ℝ g a)) a :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hga.hasFDerivAt)
    rw [hd.fderiv] at hv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      add_apply, ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hv
    obtain ⟨rfl, hv⟩ := hv
    have h1 : HasFDerivAt (fun x => g (a.1, x))
        ((fderiv ℝ g a).comp (ContinuousLinearMap.inr ℝ P F)) a.2 := by
      have := hga.hasFDerivAt
      exact HasFDerivAt.comp (g := g) (f := fun x => (a.1, x)) a.2 this
        (hasFDerivAt_prodMk_right a.1 a.2)
    have h2 := h1.le_of_lipschitz (hL a.1 ha.1)
    have h3 : ‖fderiv ℝ g a (0, w)‖ ≤ 1/2 * ‖w‖ := by
      have := ((fderiv ℝ g a).comp (ContinuousLinearMap.inr ℝ P F)).le_opNorm w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at this
      refine this.trans (mul_le_mul_of_nonneg_right (h2.trans (by norm_num)) (norm_nonneg _))
    have h4 : ‖w‖ = ‖fderiv ℝ g a (0, w)‖ := by
      rw [eq_neg_of_add_eq_zero_left hv, norm_neg]
      rw [← eq_neg_of_add_eq_zero_left hv]
    have h5 : ‖w‖ = 0 := by linarith [norm_nonneg w]
    simp [norm_eq_zero.1 h5]
  rintro ⟨u, y⟩ ⟨hu, -⟩
  have hy : H' (u, y) ∈ S ×ˢ (univ : Set F) := ⟨hu, mem_univ _⟩
  have hry : H (H' (u, y)) = (u, y) := by
    simp only [H, H', Prod.mk.injEq, true_and]
    exact (hk u hu _ _).2 rfl
  exact (contDiff_snd.contDiffAt.comp (u, y)
    (inverse_smooth hr hSo hH hl hinj hy hry)).contDiffWithinAt

/-- A cutoff function with its Lipschitz constant, at scale `ε`. -/
theorem exists_cutoff [HasContDiffBump F] : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ χ : F → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, ‖x‖ ≤ ε → χ x = 1) ∧ (∀ x, 2 * ε ≤ ‖x‖ → χ x = 0) ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
    ∀ x y, |χ x - χ y| ≤ K / ε * ‖x - y‖ := by
  let b : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    (b.contDiff (n := 1)) (by simp)
  refine ⟨K, K.2, fun ε hε => ⟨fun x => b (ε⁻¹ • x), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact b.contDiff.comp (contDiff_const_smul _)
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
    change ε⁻¹ * ‖x‖ ≤ 1
    rw [inv_mul_le_iff₀ hε]; simpa using hx
  · intro x hx
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
    change 2 ≤ ε⁻¹ * ‖x‖
    rw [le_inv_mul_iff₀ hε]; linarith
  · intro x; exact b.nonneg
  · intro x; exact b.le_one
  · intro x y
    have := hK.dist_le_mul (ε⁻¹ • x) (ε⁻¹ • y)
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, norm_inv,
      Real.norm_of_nonneg hε.le] at this
    calc _ ≤ _ := this
      _ = _ := by rw [div_eq_mul_inv]; ring

/-- Extending a germ along the zero section to a fiberwise diffeomorphism. -/
theorem extend_germ [HasContDiffBump F] {r : ℕ∞} (hr : 1 ≤ r) {O : Set (P × F)} (hO : IsOpen O) {f : P × F → F}
    (hf : ContDiffOn ℝ r f O) {u₀ : P} (h0 : (u₀, (0 : F)) ∈ O) (hz : ∀ u, (u, (0 : F)) ∈ O → f (u, 0) = 0)
    (hd : ∀ x, fderiv ℝ f (u₀, 0) (0, x) = x) :
    ∃ W : Set P, IsOpen W ∧ u₀ ∈ W ∧ ∃ ε > 0, ∃ h h' : P × F → F,
      ContDiffOn ℝ r h (W ×ˢ univ) ∧ ContDiffOn ℝ r h' (W ×ˢ univ) ∧
      (∀ u ∈ W, ∀ x, h' (u, h (u, x)) = x) ∧ (∀ u ∈ W, ∀ y, h (u, h' (u, y)) = y) ∧
      ∀ u ∈ W, ∀ x, ‖x‖ < ε → h (u, x) = f (u, x) := by
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hr0 : (r : ℕ∞ω) ≠ 0 := by intro h; rw [h] at hr1; simp at hr1
  obtain ⟨K, hK0, hK⟩ := exists_cutoff (F := F)
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c * (1 + 2 * K) ≤ 1 / 2 := by
    refine ⟨1 / (2 * (1 + 2 * K)), by positivity, ?_⟩
    have : 0 < 1 + 2 * K := by positivity
    field_simp; exact le_refl _
  have hs : HasStrictFDerivAt f (fderiv ℝ f (u₀, 0)) (u₀, 0) :=
    (hf.contDiffAt (hO.mem_nhds h0)).hasStrictFDerivAt hr0
  obtain ⟨s, hs1, hs2⟩ := hs.approximates_deriv_on_nhds (c := ⟨c, hc0.le⟩) (Or.inr hc0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs1 (hO.mem_nhds h0))
  have hmem : ∀ u x, dist u u₀ < δ → ‖x‖ < δ → (u, x) ∈ s ∩ O := by
    intro u x hu hx
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hu, by simpa using hx⟩
  obtain ⟨χ, χs, χ1, χ0, χnn, χle, χL⟩ := hK (δ / 4) (by positivity)
  let g : P × F → F := fun a => χ a.2 • (f a - a.2)
  have he : ∀ u x y, dist u u₀ < δ → ‖x‖ < δ → ‖y‖ < δ →
      ‖(f (u, x) - x) - (f (u, y) - y)‖ ≤ c * ‖x - y‖ := by
    intro u x y hu hx hy
    have := hs2 (u, x) (hmem u x hu hx).1 (u, y) (hmem u y hu hy).1
    simp only [Prod.mk_sub_mk, sub_self, hd] at this
    calc _ = ‖f (u, x) - f (u, y) - (x - y)‖ := by congr 1; abel
      _ ≤ _ := this
      _ = _ := by
        have h3 : ‖((0 : P), x - y)‖ = ‖x - y‖ := by simp [Prod.norm_def]
        rw [h3]; rfl
  have he0 : ∀ u y, dist u u₀ < δ → ‖y‖ < δ → ‖f (u, y) - y‖ ≤ c * ‖y‖ := by
    intro u y hu hy
    have := he u y 0 hu hy (by simpa using hδ)
    rw [hz u (hmem u 0 hu (by simpa using hδ)).2] at this
    simpa using this
  have key : ∀ u x y, dist u u₀ < δ → ‖y‖ < 2 * (δ / 4) → ‖g (u, x) - g (u, y)‖ ≤ 1/2 * ‖x - y‖ := by
    intro u x y hu hy
    have hyδ : ‖y‖ < δ := by linarith
    have h2 : ‖(χ x - χ y) • (f (u, y) - y)‖ ≤ 2 * K * c * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ (K / (δ / 4) * ‖x - y‖) * (c * (2 * (δ / 4))) := by
            refine mul_le_mul (χL x y) ((he0 u y hu hyδ).trans ?_) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hy.le hc0.le
        _ = _ := by field_simp
    by_cases hx : ‖x‖ < δ
    · have h1 : ‖χ x • ((f (u, x) - x) - (f (u, y) - y))‖ ≤ c * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (χnn x)]
        calc _ ≤ 1 * (c * ‖x - y‖) :=
              mul_le_mul (χle x) (he u x y hu hx hyδ) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc _ = ‖χ x • ((f (u, x) - x) - (f (u, y) - y)) + (χ x - χ y) • (f (u, y) - y)‖ := by
            congr 1; simp only [g, smul_sub, sub_smul]; abel
        _ ≤ c * ‖x - y‖ + 2 * K * c * ‖x - y‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = c * (1 + 2 * K) * ‖x - y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    · have hx0 : χ x = 0 := χ0 x (by linarith [not_lt.1 hx])
      calc _ = ‖(χ x - χ y) • (f (u, y) - y)‖ := by
            congr 1; simp [g, hx0]
        _ ≤ _ := h2
        _ ≤ c * (1 + 2 * K) * ‖x - y‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hL : ∀ u ∈ Metric.ball u₀ δ, LipschitzWith (1/2) (fun x => g (u, x)) := by
    intro u hu
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    by_cases hy : ‖y‖ < 2 * (δ / 4)
    · exact key u x y hu hy
    by_cases hx : ‖x‖ < 2 * (δ / 4)
    · rw [norm_sub_rev, norm_sub_rev x]; exact key u y x hu hx
    · simp only [g, χ0 x (not_lt.1 hx), χ0 y (not_lt.1 hy), zero_smul, sub_self, norm_zero]
      positivity
  have hgs : ContDiffOn ℝ r g (Metric.ball u₀ δ ×ˢ univ) := by
    rintro ⟨u, x⟩ ⟨hu, -⟩
    apply ContDiffAt.contDiffWithinAt
    by_cases hx : ‖x‖ < δ
    · have h1 : ContDiffAt ℝ r f (u, x) := hf.contDiffAt (hO.mem_nhds (hmem u x hu hx).2)
      exact ((χs.of_le (by exact_mod_cast le_top)).contDiffAt.comp (u, x) contDiffAt_snd).smul (h1.sub contDiffAt_snd)
    · have : ∀ᶠ a : P × F in 𝓝 (u, x), 2 * (δ / 4) < ‖a.2‖ := by
        apply (continuous_snd.norm.continuousAt).eventually (lt_mem_nhds _)
        change 2 * (δ/4) < ‖x‖
        linarith [not_lt.1 hx]
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [this] with a ha
      simp [g, χ0 a.2 ha.le]
  obtain ⟨h', hh', hinv⟩ := perturb_inverse hr1 Metric.isOpen_ball hgs hL
  refine ⟨Metric.ball u₀ δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, δ / 4, by positivity,
    fun a => a.2 + g a, h', contDiffOn_snd.add hgs, hh', ?_, ?_, ?_⟩
  · intro u hu x
    exact ((hinv u hu x _).1 rfl).symm
  · intro u hu y
    exact (hinv u hu _ y).2 rfl
  · intro u _ x hx
    simp [g, χ1 x hx.le]

/-- A compactly supported diffeomorphism squeezing a large ball into a small one. -/
theorem squeeze [HasContDiffBump F] (R ε : ℝ) (hε : 0 < ε) : ∃ (σ σ' : F → F) (R' : ℝ), ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ' ∧
    (∀ x, σ' (σ x) = x) ∧ (∀ x, σ (σ' x) = x) ∧ (∀ x, R' ≤ ‖x‖ → σ x = x) ∧ σ 0 = 0 ∧
    ∀ x, ‖x‖ ≤ R → ‖σ x‖ < ε := by
  obtain ⟨K, hK0, hK⟩ := exists_cutoff (F := F)
  obtain ⟨χ, χs, χ1, χ0, χnn, χle, -⟩ := hK (max R 1) (by positivity)
  set R₁ := max R 1 with hR₁
  have hR1 : 1 ≤ R₁ := le_max_right _ _
  let e : F → F := fun x => χ x • x
  have hes : ContDiff ℝ ∞ e := χs.smul contDiff_id
  have hec : HasCompactSupport e := by
    have : ProperSpace F := FiniteDimensional.proper ℝ F
    apply HasCompactSupport.intro (isCompact_closedBall (0 : F) (2 * R₁))
    intro x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp [e, χ0 x hx.le]
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hec hes (by simp)
  obtain ⟨c, hc0, hc1, hcL⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ c * L ≤ 1 / 2 := by
    refine ⟨1 / (2 * (1 + L)), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith [L.2, show (0:ℝ) ≤ L from L.2]
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (0:ℝ) ≤ L from L.2]
  let g : ℝ × F → F := fun a => -(c • e a.2)
  have hg : ContDiffOn ℝ ∞ g (univ ×ˢ univ) :=
    (((hes.comp contDiff_snd).const_smul c).neg).contDiffOn
  have hgL : ∀ u ∈ (univ : Set ℝ), LipschitzWith (1/2) (fun x => g (u, x)) := by
    intro u _
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := hL.dist_le_mul x y
    simp only [g, dist_neg_neg, dist_smul₀, Real.norm_of_nonneg hc0.le]
    push_cast
    calc _ ≤ c * (L * dist x y) := mul_le_mul_of_nonneg_left this hc0.le
      _ = c * L * dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcL dist_nonneg
  obtain ⟨h', hh', hinv⟩ := perturb_inverse (r := ∞) (by simp) isOpen_univ hg hgL
  let τ : F → F := fun x => x - c • e x
  let τ' : F → F := fun y => h' (0, y)
  have hτ : ContDiff ℝ ∞ τ := contDiff_id.sub (hes.const_smul c)
  have hτ' : ContDiff ℝ ∞ τ' := by
    rw [univ_prod_univ, contDiffOn_univ] at hh'
    exact hh'.comp (contDiff_const.prodMk contDiff_id)
  have h1 : Function.LeftInverse τ' τ := by
    intro x
    exact ((hinv 0 (mem_univ _) x (τ x)).1 (by simp [g, τ, sub_eq_add_neg])).symm
  have h2 : Function.LeftInverse τ τ' := by
    intro y
    have := (hinv 0 (mem_univ _) (τ' y) y).2 rfl
    simpa [g, τ, sub_eq_add_neg] using this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 - c) ^ n * R₁ < ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / R₁ by positivity) (show 1 - c < 1 by linarith)
    exact ⟨n, by rwa [lt_div_iff₀ (by positivity)] at hn⟩
  have hit : ∀ t : F → F, ContDiff ℝ ∞ t → ∀ m : ℕ, ContDiff ℝ ∞ (t^[m]) := by
    intro t ht m
    induction m with
    | zero => exact contDiff_id
    | succ m ih => rw [Function.iterate_succ]; exact ih.comp ht
  refine ⟨τ^[n], τ'^[n], 2 * R₁, hit τ hτ n, hit τ' hτ' n, h1.iterate n, h2.iterate n, ?_, ?_, ?_⟩
  · intro x hx
    apply Function.iterate_fixed
    simp [τ, e, χ0 x hx]
  · apply Function.iterate_fixed
    simp [τ, e]
  · intro x hx
    have : ∀ m : ℕ, ‖τ^[m] x‖ ≤ (1 - c) ^ m * R₁ := by
      intro m
      induction m with
      | zero => simpa only [Function.iterate_zero, id, pow_zero, one_mul] using hx.trans (le_max_left R 1)
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have hle : ‖τ^[m] x‖ ≤ R₁ := ih.trans
          (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by linarith) (by linarith)))
        have : τ (τ^[m] x) = (1 - c) • τ^[m] x := by
          simp [τ, e, χ1 _ hle, sub_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith), pow_succ']
        calc _ ≤ (1 - c) * ((1 - c) ^ m * R₁) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = _ := by ring
    exact (this n).trans_lt hn

end analysis
end OMA.DB

namespace OMA.DB


section setup

variable {EB EM F B M : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace M] [ChartedSpace EM M]

variable (EB EM) in
/-- A trivialization of `p` on the open set `U` over the open set `W`, as a pair of total functions. -/
structure Triv (r : ℕ∞ω) (p : B → M) (U : Set B) (W : Set M) (Φ : M × F → B) (Ψ : B → F) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, EB) r Φ (W ×ˢ univ)
  smooth_symm : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, F) r Ψ (U ∩ p ⁻¹' W)
  mem : ∀ w ∈ W, ∀ x, Φ (w, x) ∈ U
  proj : ∀ w ∈ W, ∀ x, p (Φ (w, x)) = w
  left_inv : ∀ w ∈ W, ∀ x, Ψ (Φ (w, x)) = x
  right_inv : ∀ b ∈ U, p b ∈ W → Φ (p b, Ψ b) = b

variable (EB) in
/-- A fiberwise diffeomorphism from `U` to `V` over `O` that is the identity near the section `s`. -/
structure FD (r : ℕ∞ω) (p : B → M) (s : M → B) (U V : Set B) (O : Set M) (g g' : B → B) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) r g (U ∩ p ⁻¹' O)
  smooth_symm : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) r g' (V ∩ p ⁻¹' O)
  mem : ∀ b ∈ U, p b ∈ O → g b ∈ V
  mem_symm : ∀ b ∈ V, p b ∈ O → g' b ∈ U
  proj : ∀ b ∈ U, p b ∈ O → p (g b) = p b
  proj_symm : ∀ b ∈ V, p b ∈ O → p (g' b) = p b
  left_inv : ∀ b ∈ U, p b ∈ O → g' (g b) = b
  right_inv : ∀ b ∈ V, p b ∈ O → g (g' b) = b
  germ : ∀ w ∈ O, ∀ᶠ b in 𝓝 (s w), g b = b

variable {r : ℕ∞ω} {p : B → M} {s : M → B} {U V : Set B} {W O O₁ O₂ : Set M}

theorem Triv.mono {Φ : M × F → B} {Ψ : B → F} (h : Triv EB EM r p U W Φ Ψ) (hO : O ⊆ W) :
    Triv EB EM r p U O Φ Ψ where
  smooth := h.smooth.mono (prod_mono hO le_rfl)
  smooth_symm := h.smooth_symm.mono (inter_subset_inter le_rfl (preimage_mono hO))
  mem w hw := h.mem w (hO hw)
  proj w hw := h.proj w (hO hw)
  left_inv w hw := h.left_inv w (hO hw)
  right_inv b hb hw := h.right_inv b hb (hO hw)

theorem FD.mono {g g' : B → B} (h : FD EB r p s U V W g g') (hO : O ⊆ W) :
    FD EB r p s U V O g g' where
  smooth := h.smooth.mono (inter_subset_inter le_rfl (preimage_mono hO))
  smooth_symm := h.smooth_symm.mono (inter_subset_inter le_rfl (preimage_mono hO))
  mem b hb hw := h.mem b hb (hO hw)
  mem_symm b hb hw := h.mem_symm b hb (hO hw)
  proj b hb hw := h.proj b hb (hO hw)
  proj_symm b hb hw := h.proj_symm b hb (hO hw)
  left_inv b hb hw := h.left_inv b hb (hO hw)
  right_inv b hb hw := h.right_inv b hb (hO hw)
  germ w hw := h.germ w (hO hw)

/-- Being a fiberwise diffeomorphism is local on the base. -/
theorem FD.of_local (hp : Continuous p) (hU : IsOpen U) (hV : IsOpen V) (hsU : ∀ m, s m ∈ U)
    (hps : ∀ m, p (s m) = m) {g g' : B → B}
    (h : ∀ m ∈ O, ∃ N, IsOpen N ∧ m ∈ N ∧ ∃ k k' : B → B, FD EB r p s U V N k k' ∧
      (∀ b ∈ U, p b ∈ N → g b = k b) ∧ (∀ b ∈ V, p b ∈ N → g' b = k' b)) :
    FD EB r p s U V O g g' where
  smooth := by
    rintro b ⟨hb, hpb⟩
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h (p b) hpb
    apply ContMDiffAt.contMDiffWithinAt
    have ho : IsOpen (U ∩ p ⁻¹' N) := hU.inter (hN.preimage hp)
    refine (hk.smooth.contMDiffAt (ho.mem_nhds ⟨hb, hm⟩)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds ⟨hb, hm⟩] with c hc using e1 c hc.1 hc.2
  smooth_symm := by
    rintro b ⟨hb, hpb⟩
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h (p b) hpb
    apply ContMDiffAt.contMDiffWithinAt
    have ho : IsOpen (V ∩ p ⁻¹' N) := hV.inter (hN.preimage hp)
    refine (hk.smooth_symm.contMDiffAt (ho.mem_nhds ⟨hb, hm⟩)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds ⟨hb, hm⟩] with c hc using e2 c hc.1 hc.2
  mem b hb hpb := by
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h (p b) hpb
    rw [e1 b hb hm]; exact hk.mem b hb hm
  mem_symm b hb hpb := by
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h (p b) hpb
    rw [e2 b hb hm]; exact hk.mem_symm b hb hm
  proj b hb hpb := by
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h (p b) hpb
    rw [e1 b hb hm]; exact hk.proj b hb hm
  proj_symm b hb hpb := by
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h (p b) hpb
    rw [e2 b hb hm]; exact hk.proj_symm b hb hm
  left_inv b hb hpb := by
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h (p b) hpb
    rw [e1 b hb hm, e2 _ (hk.mem b hb hm) (by rw [hk.proj b hb hm]; exact hm)]; exact hk.left_inv b hb hm
  right_inv b hb hpb := by
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h (p b) hpb
    rw [e2 b hb hm, e1 _ (hk.mem_symm b hb hm) (by rw [hk.proj_symm b hb hm]; exact hm)]; exact hk.right_inv b hb hm
  germ w hw := by
    obtain ⟨N, hN, hm, k, k', hk, e1, e2⟩ := h w hw
    have : ∀ᶠ b in 𝓝 (s w), p b ∈ N :=
      (hp.continuousAt (x := s w)).eventually_mem (by rw [hps]; exact hN.mem_nhds hm)
    filter_upwards [hk.germ w hm, this, hU.mem_nhds (hsU w)] with b h1 h2 h3
    rw [e1 b h3 h2, h1]

open Classical in
/-- Gluing two fiberwise diffeomorphisms that agree over the overlap. -/
theorem FD.glue (hp : Continuous p) (hU : IsOpen U) (hV : IsOpen V) (hsU : ∀ m, s m ∈ U)
    (hps : ∀ m, p (s m) = m) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) {g g' k k' : B → B}
    (h1 : FD EB r p s U V O₁ g g') (h2 : FD EB r p s U V O₂ k k')
    (he : ∀ b ∈ U, p b ∈ O₁ → p b ∈ O₂ → g b = k b) :
    FD EB r p s U V (O₁ ∪ O₂) (fun b => if p b ∈ O₁ then g b else k b)
      (fun b => if p b ∈ O₁ then g' b else k' b) := by
  have he' : ∀ b ∈ V, p b ∈ O₁ → p b ∈ O₂ → g' b = k' b := by
    intro b hb h3 h4
    have h5 := he (k' b) (h2.mem_symm b hb h4) (by rwa [h2.proj_symm b hb h4])
      (by rwa [h2.proj_symm b hb h4])
    rw [h2.right_inv b hb h4] at h5
    have h6 := h1.left_inv _ (h2.mem_symm b hb h4) (by rwa [h2.proj_symm b hb h4])
    rwa [h5] at h6
  refine FD.of_local hp hU hV hsU hps fun m hm => ?_
  by_cases hm1 : m ∈ O₁
  · exact ⟨O₁, hO₁, hm1, g, g', h1, fun b _ hb => if_pos hb, fun b _ hb => if_pos hb⟩
  · refine ⟨O₂, hO₂, hm.resolve_left hm1, k, k', h2, fun b hb hb2 => ?_, fun b hb hb2 => ?_⟩
    · beta_reduce
      split_ifs with h
      · exact he b hb h hb2
      · rfl
    · beta_reduce
      split_ifs with h
      · exact he' b hb h hb2
      · rfl

/-- Rescaled map `x ↦ θ (t x) / t`, extended by the identity at `t = 0`. -/
noncomputable def blend (t : M → ℝ) (θ : M × F → F) (a : M × F) : F :=
  if t a.1 = 0 then a.2 else (t a.1)⁻¹ • θ (a.1, t a.1 • a.2)

theorem blend_smooth {t : M → ℝ} {θ : M × F → F} (ht : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℝ) r t)
    (hO : IsOpen O) (hθ : ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r θ (O ×ˢ univ))
    (h0 : ∀ w ∈ O, ∀ᶠ a in 𝓝 (w, (0 : F)), θ a = a.2) :
    ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r (blend t θ) (O ×ˢ univ) := by
  rintro ⟨w, x⟩ ⟨hw, -⟩
  apply ContMDiffAt.contMDiffWithinAt
  have hcont : Continuous fun a : M × F => (a.1, t a.1 • a.2) := by
    have := ht.continuous
    fun_prop
  have hsm : ContMDiff (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) r
      fun a : M × F => (a.1, t a.1 • a.2) :=
    contMDiff_fst.prodMk ((ht.comp contMDiff_fst).smul contMDiff_snd)
  by_cases htw : t w = 0
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have h1 : Tendsto (fun a : M × F => (a.1, t a.1 • a.2)) (𝓝 (w, x)) (𝓝 (w, (0 : F))) := by
      have := hcont.tendsto (w, x)
      simpa [htw] using this
    filter_upwards [h1.eventually (h0 w hw)] with a ha
    unfold blend
    split_ifs with h
    · rfl
    · rw [ha, smul_smul, inv_mul_cancel₀ h, one_smul]
  · have hne : ∀ᶠ a : M × F in 𝓝 (w, x), t a.1 ≠ 0 :=
      ((ht.continuous.comp continuous_fst).continuousAt (x := (w, x))).eventually_ne htw
    have h1 : ContMDiffAt (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r
        (fun a : M × F => (t a.1)⁻¹ • θ (a.1, t a.1 • a.2)) (w, x) := by
      have h2 : ContMDiffAt (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r θ (w, t w • x) :=
        hθ.contMDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hw, mem_univ _⟩)
      have h3 : ContMDiffAt (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) r (fun a : M × F => (t a.1)⁻¹) (w, x) :=
        ((contDiffAt_inv ℝ htw).contMDiffAt (n := r)).comp (w, x) ((ht.comp contMDiff_fst) (w, x))
      exact h3.smul (ContMDiffAt.comp (w, x) h2 (hsm (w, x)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hne] with a ha
    simp [blend, ha]

theorem blend_germ {t : M → ℝ} {θ : M × F → F} (ht : Continuous t) {w : M}
    (h0 : ∀ᶠ a in 𝓝 (w, (0 : F)), θ a = a.2) : ∀ᶠ a in 𝓝 (w, (0 : F)), blend t θ a = a.2 := by
  have hcont : Continuous fun a : M × F => (a.1, t a.1 • a.2) := by fun_prop
  have h1 : Tendsto (fun a : M × F => (a.1, t a.1 • a.2)) (𝓝 (w, 0)) (𝓝 (w, (0 : F))) := by
    simpa using hcont.tendsto (w, 0)
  filter_upwards [h1.eventually h0] with a ha
  unfold blend
  split_ifs with h
  · rfl
  · rw [ha, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem blend_inv {t : M → ℝ} {θ θ' : M × F → F} {w : M} (h : ∀ x, θ' (w, θ (w, x)) = x) (x : F) :
    blend t θ' (w, blend t θ (w, x)) = x := by
  unfold blend
  dsimp only
  split_ifs with h1
  · rfl
  · rw [smul_smul, mul_inv_cancel₀ h1, one_smul, h, smul_smul, inv_mul_cancel₀ h1, one_smul]

end setup
end OMA.DB

namespace OMA.DB


section setup

variable {EB EM F B M : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace M] [ChartedSpace EM M]
  {r : ℕ∞ω} {p : B → M} {s : M → B} {U V : Set B} {W O O₁ O₂ : Set M}

theorem FD.symm {g g' : B → B} (hU : IsOpen U) (hsU : ∀ m, s m ∈ U) (hp : Continuous p) (hps : ∀ m, p (s m) = m)
    (hO : IsOpen O) (h : FD EB r p s U V O g g') : FD EB r p s V U O g' g where
  smooth := h.smooth_symm
  smooth_symm := h.smooth
  mem := h.mem_symm
  mem_symm := h.mem
  proj := h.proj_symm
  proj_symm := h.proj
  left_inv := h.right_inv
  right_inv := h.left_inv
  germ w hw := by
    have : ∀ᶠ b in 𝓝 (s w), p b ∈ O :=
      (hp.continuousAt (x := s w)).eventually_mem (by rw [hps]; exact hO.mem_nhds hw)
    filter_upwards [h.germ w hw, this, hU.mem_nhds (hsU w)] with b h1 h2 h3
    have := h.left_inv b h3 h2
    rwa [h1] at this

theorem FD.comp {V₂ : Set B} {g g' k k' : B → B} (h : FD EB r p s U V O g g')
    (h2 : FD EB r p s V V₂ O k k') : FD EB r p s U V₂ O (fun b => k (g b)) (fun b => g' (k' b)) where
  smooth := h2.smooth.comp h.smooth fun b hb =>
    ⟨h.mem b hb.1 hb.2, by rw [mem_preimage, h.proj b hb.1 hb.2]; exact hb.2⟩
  smooth_symm := h.smooth_symm.comp h2.smooth_symm fun b hb =>
    ⟨h2.mem_symm b hb.1 hb.2, by rw [mem_preimage, h2.proj_symm b hb.1 hb.2]; exact hb.2⟩
  mem b hb hw := h2.mem _ (h.mem b hb hw) (by rwa [h.proj b hb hw])
  mem_symm b hb hw := h.mem_symm _ (h2.mem_symm b hb hw) (by rwa [h2.proj_symm b hb hw])
  proj b hb hw := by rw [h2.proj _ (h.mem b hb hw) (by rwa [h.proj b hb hw]), h.proj b hb hw]
  proj_symm b hb hw := by
    rw [h.proj_symm _ (h2.mem_symm b hb hw) (by rwa [h2.proj_symm b hb hw]), h2.proj_symm b hb hw]
  left_inv b hb hw := by
    rw [h2.left_inv _ (h.mem b hb hw) (by rwa [h.proj b hb hw]), h.left_inv b hb hw]
  right_inv b hb hw := by
    rw [h.right_inv _ (h2.mem_symm b hb hw) (by rwa [h2.proj_symm b hb hw]), h2.right_inv b hb hw]
  germ w hw := by
    filter_upwards [h.germ w hw, h2.germ w hw] with b h1 h3
    rw [h1, h3]

theorem Triv.zero {Φ : M × F → B} {Ψ : B → F} (hT : Triv EB EM r p U W Φ Ψ) (hsU : ∀ m, s m ∈ U)
    (hps : ∀ m, p (s m) = m) (hz : ∀ w ∈ W, Ψ (s w) = 0) {w : M} (hw : w ∈ W) : Φ (w, 0) = s w := by
  have := hT.right_inv (s w) (hsU w) (by rwa [hps])
  rwa [hz w hw, hps] at this

theorem Triv.mapsTo {Φ : M × F → B} {Ψ : B → F} (hT : Triv EB EM r p U W Φ Ψ) :
    MapsTo Φ (W ×ˢ univ) (U ∩ p ⁻¹' W) := by
  rintro ⟨w, x⟩ ⟨hw, -⟩
  exact ⟨hT.mem w hw x, by rw [mem_preimage, hT.proj w hw x]; exact hw⟩

/-- Reading a fiberwise diffeomorphism in a trivialization. -/
theorem Triv.read {Φ : M × F → B} {Ψ : B → F} (hT : Triv EB EM r p U W Φ Ψ) (hW : IsOpen W)
    (hsU : ∀ m, s m ∈ U) (hps : ∀ m, p (s m) = m) (hz : ∀ w ∈ W, Ψ (s w) = 0) {q q' : B → B}
    (h : FD EB r p s U U W q q') :
    ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r (fun a => Ψ (q (Φ a))) (W ×ˢ univ) ∧
    (∀ w ∈ W, ∀ᶠ a in 𝓝 (w, (0 : F)), Ψ (q (Φ a)) = a.2) ∧
    ∀ w ∈ W, ∀ x, Ψ (q' (Φ (w, Ψ (q (Φ (w, x)))))) = x := by
  refine ⟨?_, ?_, ?_⟩
  · refine hT.smooth_symm.comp (h.smooth.comp hT.smooth hT.mapsTo) ?_
    intro a ha
    have := hT.mapsTo ha
    exact ⟨h.mem _ this.1 this.2, by
      change p (q (Φ a)) ∈ W
      rw [h.proj _ this.1 this.2]; exact this.2⟩
  · intro w hw
    have ho : (W ×ˢ (univ : Set F)) ∈ 𝓝 (w, (0 : F)) := (hW.prod isOpen_univ).mem_nhds ⟨hw, mem_univ _⟩
    have hc : ContinuousAt Φ (w, 0) := hT.smooth.continuousOn.continuousAt ho
    have h1 : ∀ᶠ a in 𝓝 (w, (0 : F)), q (Φ a) = Φ a := by
      apply hc.eventually (p := fun c => q c = c)
      rw [hT.zero hsU hps hz hw]
      exact h.germ w hw
    filter_upwards [h1, ho] with a h2 h3
    rw [h2]; exact hT.left_inv a.1 h3.1 a.2
  · intro w hw x
    have h1 := hT.mem w hw x
    have h2 : p (Φ (w, x)) ∈ W := by rw [hT.proj w hw x]; exact hw
    have h3 := hT.right_inv (q (Φ (w, x))) (h.mem _ h1 h2) (by rw [h.proj _ h1 h2]; exact h2)
    rw [h.proj _ h1 h2, hT.proj w hw x] at h3
    rw [h3, h.left_inv _ h1 h2, hT.left_inv w hw x]

/-- Building a fiberwise diffeomorphism from its expression in a trivialization. -/
theorem Triv.write {Φ : M × F → B} {Ψ : B → F} (hT : Triv EB EM r p U W Φ Ψ) (hW : IsOpen W) (hU : IsOpen U)
    (hp : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EM) r p)
    (hsU : ∀ m, s m ∈ U) (hps : ∀ m, p (s m) = m) (hz : ∀ w ∈ W, Ψ (s w) = 0) (hO : IsOpen O) (hOW : O ⊆ W)
    {θ θ' : M × F → F}
    (h1 : ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r θ (O ×ˢ univ))
    (h1' : ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r θ' (O ×ˢ univ))
    (h2 : ∀ w ∈ O, ∀ᶠ a in 𝓝 (w, (0 : F)), θ a = a.2)
    (h3 : ∀ w ∈ O, ∀ x, θ' (w, θ (w, x)) = x) (h3' : ∀ w ∈ O, ∀ x, θ (w, θ' (w, x)) = x) :
    FD EB r p s U U O (fun b => Φ (p b, θ (p b, Ψ b))) (fun b => Φ (p b, θ' (p b, Ψ b))) := by
  have hTO := hT.mono hOW
  have sm : ∀ η : M × F → F, ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r η (O ×ˢ univ) →
      ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) r (fun b => Φ (p b, η (p b, Ψ b))) (U ∩ p ⁻¹' O) := by
    intro η hη
    refine hTO.smooth.comp (hp.contMDiffOn.prodMk (hη.comp (hp.contMDiffOn.prodMk hTO.smooth_symm) ?_)) ?_
    · exact fun b hb => ⟨hb.2, mem_univ _⟩
    · exact fun b hb => ⟨hb.2, mem_univ _⟩
  refine ⟨sm θ h1, sm θ' h1', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun b hb hw => hTO.mem _ hw _
  · exact fun b hb hw => hTO.mem _ hw _
  · exact fun b hb hw => hTO.proj _ hw _
  · exact fun b hb hw => hTO.proj _ hw _
  · intro b hb hw
    rw [hTO.proj _ hw, hTO.left_inv _ hw, h3 _ hw, hTO.right_inv b hb hw]
  · intro b hb hw
    rw [hTO.proj _ hw, hTO.left_inv _ hw, h3' _ hw, hTO.right_inv b hb hw]
  · intro w hw
    have ho : U ∩ p ⁻¹' O ∈ 𝓝 (s w) :=
      (hU.inter (hO.preimage hp.continuous)).mem_nhds ⟨hsU w, by rw [mem_preimage, hps]; exact hw⟩
    have hc : ContinuousAt (fun b => (p b, Ψ b)) (s w) :=
      hp.continuous.continuousAt.prodMk (hTO.smooth_symm.continuousOn.continuousAt ho)
    have h4 : ∀ᶠ b in 𝓝 (s w), θ (p b, Ψ b) = Ψ b := by
      apply hc.eventually (p := fun a : M × F => θ a = a.2)
      dsimp only
      rw [hps, hz w (hOW hw)]
      exact h2 w hw
    filter_upwards [h4, ho] with b h5 h6
    rw [h5, hTO.right_inv b h6.1 h6.2]

/-- One gluing step. -/
theorem glue_step {Φ : M × F → B} {Ψ : B → F} (hT : Triv EB EM r p U W Φ Ψ) (hW : IsOpen W)
    (hU : IsOpen U) (hV : IsOpen V)
    (hp : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EM) r p)
    (hsU : ∀ m, s m ∈ U) (hsV : ∀ m, s m ∈ V) (hps : ∀ m, p (s m) = m) (hz : ∀ w ∈ W, Ψ (s w) = 0)
    (hO₁ : IsOpen O₁) {g₁ g₁' g₂ g₂' : B → B}
    (h1 : FD EB r p s U V O₁ g₁ g₁') (h2 : FD EB r p s U V W g₂ g₂')
    {t : M → ℝ} (ht : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℝ) r t) (htW : tsupport t ⊆ W) :
    ∃ g g' : B → B, FD EB r p s U V (O₁ ∪ interior {w | t w = 1}) g g' ∧
      (∀ b, p b ∈ O₁ → p b ∉ tsupport t → g b = g₁ b) ∧
      (∀ b, p b ∈ O₁ → p b ∉ tsupport t → g' b = g₁' b) := by
  have hpc := hp.continuous
  have hOW : IsOpen (O₁ ∩ W) := hO₁.inter hW
  have hT' := hT.mono (inter_subset_right : O₁ ∩ W ⊆ W)
  have h1' := h1.mono (inter_subset_left : O₁ ∩ W ⊆ O₁)
  have h2' := h2.mono (inter_subset_right : O₁ ∩ W ⊆ W)
  have hz' : ∀ w ∈ O₁ ∩ W, Ψ (s w) = 0 := fun w hw => hz w hw.2
  have q1 : FD EB r p s U U (O₁ ∩ W) (fun b => g₁' (g₂ b)) (fun b => g₂' (g₁ b)) :=
    h2'.comp (h1'.symm hU hsU hpc hps hOW)
  have q2 := q1.symm hU hsU hpc hps hOW
  obtain ⟨a1, a2, a3⟩ := hT'.read hOW hsU hps hz' q1
  obtain ⟨b1, b2, b3⟩ := hT'.read hOW hsU hps hz' q2
  set θ : M × F → F := fun a => Ψ (g₁' (g₂ (Φ a))) with hθ
  set θ' : M × F → F := fun a => Ψ (g₂' (g₁ (Φ a))) with hθ'
  have κ := hT'.write hOW hU hp hsU hps hz' hOW le_rfl (blend_smooth ht hOW a1 a2)
    (blend_smooth ht hOW b1 b2) (fun w hw => blend_germ ht.continuous (a2 w hw))
    (fun w hw x => blend_inv (a3 w hw) x) (fun w hw x => blend_inv (b3 w hw) x)
  have k := κ.comp h1'
  have hOt : IsOpen (O₁ \ tsupport t) := hO₁.sdiff (isClosed_tsupport t)
  have e1 := FD.glue hpc hU hV hsU hps hOt hOW (h1.mono sdiff_subset) k (by
    intro b hb hb1 hb2
    have : t (p b) = 0 := image_eq_zero_of_notMem_tsupport hb1.2
    simp only [blend, this, if_true]
    rw [hT.right_inv b hb hb2.2])
  have hu : O₁ \ tsupport t ∪ O₁ ∩ W = O₁ := by
    ext w
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases h' : w ∈ tsupport t
      · exact Or.inr ⟨h, htW h'⟩
      · exact Or.inl ⟨h, h'⟩
  rw [hu] at e1
  have hIW : interior {w | t w = 1} ⊆ W := by
    intro w hw
    apply htW
    apply subset_tsupport
    have : w ∈ {w | t w = 1} := interior_subset hw
    have : t w = 1 := this
    simp [this]
  have e2 := FD.glue hpc hU hV hsU hps hO₁ isOpen_interior e1 (h2.mono hIW) (by
    intro b hb hb1 hb2
    have h3 : p b ∈ {w | t w = 1} := interior_subset hb2
    replace h3 : t (p b) = 1 := h3
    have h4 : p b ∉ O₁ \ tsupport t := by
      intro h
      apply h.2
      apply subset_tsupport
      simp [h3]
    have hbW := hIW hb2
    rw [if_neg h4]
    simp only [blend, h3, one_ne_zero, if_false, inv_one, one_smul, hθ]
    rw [hT.right_inv b hb hbW]
    have h5 := h2.mem b hb hbW
    have h6 := h2.proj b hb hbW
    have h7 := h1.mem_symm (g₂ b) h5 (by rwa [h6])
    have h8 := h1.proj_symm (g₂ b) h5 (by rwa [h6])
    have h9 := hT.right_inv (g₁' (g₂ b)) h7 (by rwa [h8, h6])
    rw [h8, h6] at h9
    rw [h9, h1.right_inv _ h5 (by rwa [h6])])
  refine ⟨_, _, e2, ?_, ?_⟩
  · intro b hb hb2
    have : p b ∈ O₁ \ tsupport t := ⟨hb, hb2⟩
    simp only [hb, this, if_true]
  · intro b hb hb2
    have : p b ∈ O₁ \ tsupport t := ⟨hb, hb2⟩
    simp only [hb, this, if_true]

end setup
end OMA.DB

namespace OMA.DB


section setup

variable {EB EM F B M : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace M] [ChartedSpace EM M]
  {r : ℕ∞ω} {p : B → M} {s : M → B} {U V : Set B} {W O O₁ O₂ : Set M}

theorem exists_seq {α : Type*} {G : ℕ → α → Prop} {R : ℕ → α → α → Prop} (h0 : ∃ q, G 0 q)
    (hs : ∀ i q, G i q → ∃ q', G (i + 1) q' ∧ R i q q') :
    ∃ f : ℕ → α, (∀ i, G i (f i)) ∧ ∀ i, R i (f i) (f (i + 1)) := by
  obtain ⟨q0, hq0⟩ := h0
  choose! nx h1 h2 using hs
  let f : ℕ → α := fun n => Nat.rec q0 (fun i q => nx i q) n
  have hG : ∀ i, G i (f i) := by
    intro i
    induction i with
    | zero => exact hq0
    | succ i ih => exact h1 i _ ih
  exact ⟨f, hG, fun i => h2 i _ (hG i)⟩

theorem bump_smooth [FiniteDimensional ℝ EM] [T2Space M] {r : ℕ∞} [IsManifold 𝓘(ℝ, EM) r M] {c : M}
    (f : SmoothBumpFunction 𝓘(ℝ, EM) c) : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, ℝ) r f := by
  refine contMDiff_of_tsupport fun x hx => ?_
  have : x ∈ (chartAt EM c).source := f.tsupport_subset_chartAt_source hx
  refine ContMDiffAt.congr_of_eventuallyEq ?_ <| f.eqOn_source.eventuallyEq_of_mem <|
    (chartAt EM c).open_source.mem_nhds this
  exact (f.contDiffAt.of_le (by exact_mod_cast le_top)).contMDiffAt.comp _ (contMDiffAt_extChartAt' this)

theorem FD.empty (g g' : B → B) : FD EB r p s U V ∅ g g' := by
  constructor <;> simp [ContMDiffOn]

theorem exists_global [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M] {r : ℕ∞}
    [IsManifold 𝓘(ℝ, EM) r M] (hU : IsOpen U) (hV : IsOpen V)
    (hp : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EM) r p)
    (hsU : ∀ m, s m ∈ U) (hsV : ∀ m, s m ∈ V) (hps : ∀ m, p (s m) = m)
    (hloc : ∀ m : M, ∃ W, IsOpen W ∧ m ∈ W ∧ ∃ (Φ : M × F → B) (Ψ : B → F), Triv EB EM r p U W Φ Ψ ∧
      (∀ w ∈ W, Ψ (s w) = 0) ∧ ∃ g g', FD EB r p s U V W g g') :
    ∃ g g', FD EB r p s U V univ g g' := by
  choose W hWo hmW Φ Ψ hT hz g g' hg using hloc
  obtain ⟨ι, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate (M := M) 𝓘(ℝ, EM) isClosed_univ
    (U := W) (fun x _ => (hWo x).mem_nhds (hmW x))
  have hlf : LocallyFinite fun i => tsupport (f i) := f.locallyFinite'.closure
  have hct : Countable ι := by
    have := f.locallyFinite'.countable_univ (fun i => ⟨f.c i, (f i).c_mem_support⟩)
    exact countable_univ_iff.1 this
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  obtain ⟨Q, hQ1, hQ2⟩ := exists_seq (α := Set M × (B → B) × (B → B))
    (G := fun _ q => IsOpen q.1 ∧ FD EB r p s U V q.1 q.2.1 q.2.2)
    (R := fun j q q' => q.1 ⊆ q'.1 ∧ (∀ i, e i = j → interior {w | f i w = 1} ⊆ q'.1) ∧
      ∀ b, p b ∈ q.1 → (∀ i, e i = j → p b ∉ tsupport (f i)) → q'.2.1 b = q.2.1 b ∧ q'.2.2 b = q.2.2 b)
    ⟨(∅, id, id), isOpen_empty, FD.empty _ _⟩ (by
      rintro j ⟨O, k, k'⟩ ⟨hO, hk⟩
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        obtain ⟨l, l', hl, h3, h4⟩ := glue_step (hT (f.c i)) (hWo _) hU hV hp hsU hsV hps (hz _) hO hk
          (hg (f.c i)) (bump_smooth (f i)) (hf i)
        refine ⟨(O ∪ interior {w | f i w = 1}, l, l'), ⟨hO.union isOpen_interior, hl⟩,
          subset_union_left, ?_, ?_⟩
        · intro i' hi'
          rw [he hi']; exact subset_union_right
        · intro b hb hb2
          exact ⟨h3 b hb (hb2 i rfl), h4 b hb (hb2 i rfl)⟩
      · push Not at hj
        exact ⟨(O, k, k'), ⟨hO, hk⟩, le_rfl, fun i hi => absurd hi (hj i), fun b _ _ => ⟨rfl, rfl⟩⟩)
  have hmono : ∀ i j, i ≤ j → (Q i).1 ⊆ (Q j).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact ih.trans (hQ2 j).1
  have hN : ∀ m : M, ∃ N : Set M, IsOpen N ∧ m ∈ N ∧ ∃ J : ℕ, N ⊆ (Q J).1 ∧
      ∀ i, J ≤ e i → ∀ w ∈ N, w ∉ tsupport (f i) := by
    intro m
    obtain ⟨N, hN1, hN2⟩ := hlf m
    obtain ⟨J₁, hJ₁⟩ := (hN2.image e).bddAbove
    obtain ⟨i₀, hi₀⟩ := f.eventuallyEq_one' m (mem_univ m)
    have hm0 : m ∈ (Q (e i₀ + 1)).1 := by
      apply (hQ2 (e i₀)).2.1 i₀ rfl
      rw [mem_interior_iff_mem_nhds]
      exact hi₀
    refine ⟨interior N ∩ (Q (max (J₁ + 1) (e i₀ + 1))).1, isOpen_interior.inter (hQ1 _).1,
      ⟨mem_interior_iff_mem_nhds.2 hN1, hmono _ _ (le_max_right _ _) hm0⟩, _, inter_subset_right, ?_⟩
    intro i hi w hw hw2
    have h1 : e i ≤ J₁ := hJ₁ ⟨i, ⟨w, hw2, interior_subset hw.1⟩, rfl⟩
    have := (le_max_left _ _).trans hi
    omega
  choose N hNo hmN J hNJ hJ using hN
  have hstat : ∀ m b, p b ∈ N m → ∀ j, J m ≤ j → (Q j).2.1 b = (Q (J m)).2.1 b ∧
      (Q j).2.2 b = (Q (J m)).2.2 b := by
    intro m b hb j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ j hj ih =>
      have := (hQ2 j).2.2 b (hmono _ _ hj (hNJ m hb)) (fun i hi => hJ m i (by omega) _ hb)
      exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
  refine ⟨fun b => (Q (J (p b))).2.1 b, fun b => (Q (J (p b))).2.2 b, ?_⟩
  refine FD.of_local hp.continuous hU hV hsU hps fun m _ => ⟨N m, hNo m, hmN m, (Q (J m)).2.1,
    (Q (J m)).2.2, (hQ1 (J m)).2.mono (hNJ m), ?_, ?_⟩
  · intro b _ hb
    have h1 := hstat m b hb (max (J m) (J (p b))) (le_max_left _ _)
    have h2 := hstat (p b) b (hmN _) (max (J m) (J (p b))) (le_max_right _ _)
    exact h2.1.symm.trans h1.1
  · intro b _ hb
    have h1 := hstat m b hb (max (J m) (J (p b))) (le_max_left _ _)
    have h2 := hstat (p b) b (hmN _) (max (J m) (J (p b))) (le_max_right _ _)
    exact h2.2.symm.trans h1.2

end setup
end OMA.DB

namespace OMA.DB


section setup

variable {EB EM F B M : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace M] [ChartedSpace EM M]
  {r : ℕ∞ω} {p : B → M} {s : M → B} {U V : Set B} {W O O₁ O₂ : Set M}

theorem exists_local [FiniteDimensional ℝ EM] [FiniteDimensional ℝ F] [HasContDiffBump F] {r : ℕ∞}
    (hr : 1 ≤ r) [IsManifold 𝓘(ℝ, EM) r M] (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hp : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EM) r p)
    (hsU : ∀ m, s m ∈ U) (hps : ∀ m, p (s m) = m)
    {Φ Φ₂ : M × F → B} {Ψ Ψ₂ : B → F} (hT : Triv EB EM r p U W Φ Ψ) (hz : ∀ w ∈ W, Ψ (s w) = 0)
    (hT₂ : Triv EB EM r p V W Φ₂ Ψ₂) (hz₂ : ∀ w ∈ W, Ψ₂ (s w) = 0) (hW : IsOpen W) {m : M} (hm : m ∈ W) :
    ∃ W', IsOpen W' ∧ m ∈ W' ∧ W' ⊆ W ∧ ∃ g g', FD EB r p s U V W' g g' := by
  have hsV : ∀ m, s m ∈ V := fun m => hUV (hsU m)
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hr0 : (r : ℕ∞ω) ≠ 0 := by intro h; rw [h] at hr1; simp at hr1
  have hWo : IsOpen (W ×ˢ (univ : Set F)) := hW.prod isOpen_univ
  have hUo : IsOpen (U ∩ p ⁻¹' W) := hU.inter (hW.preimage hp.continuous)
  -- transition maps
  have hf : ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) r (fun a => Ψ₂ (Φ a)) (W ×ˢ univ) :=
    hT₂.smooth_symm.comp hT.smooth fun a ha => ⟨hUV (hT.mapsTo ha).1, (hT.mapsTo ha).2⟩
  have hfi : ∀ w ∈ W, ∀ x, Φ₂ (w, Ψ₂ (Φ (w, x))) = Φ (w, x) := by
    intro w hw x
    have := hT₂.right_inv (Φ (w, x)) (hUV (hT.mem w hw x)) (by rw [hT.proj w hw x]; exact hw)
    rwa [hT.proj w hw x] at this
  have hki : ∀ w ∈ W, ∀ x, Ψ (Φ₂ (w, Ψ₂ (Φ (w, x)))) = x := by
    intro w hw x
    rw [hfi w hw x, hT.left_inv w hw x]
  have hf0 : ∀ w ∈ W, Ψ₂ (Φ (w, 0)) = 0 := by
    intro w hw
    rw [hT.zero hsU hps hz hw, hz₂ w hw]
  -- chart
  set φ := chartAt EM m with hφ
  have hmφ : m ∈ φ.source := mem_chart_source EM m
  have hφs : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, EM) r φ φ.source := contMDiffOn_chart
  have hφt : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, EM) r φ.symm φ.target := contMDiffOn_chart_symm
  let O₀ : Set EM := φ.target ∩ φ.symm ⁻¹' W
  have hO₀ : IsOpen O₀ := φ.isOpen_inter_preimage_symm hW
  have hj : ContMDiffOn 𝓘(ℝ, EM × F) (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) r
      (fun a : EM × F => (φ.symm a.1, a.2)) (O₀ ×ˢ univ) :=
    (hφt.comp (contDiff_fst.contMDiff.contMDiffOn) (fun a ha => ha.1.1)).prodMk
      contDiff_snd.contMDiff.contMDiffOn
  have hft : ContDiffOn ℝ r (fun a : EM × F => Ψ₂ (Φ (φ.symm a.1, a.2))) (O₀ ×ˢ univ) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hf.comp hj fun a ha => ⟨ha.1.2, mem_univ _⟩
  have hu₀ : φ m ∈ O₀ := ⟨φ.map_source hmφ, by rw [mem_preimage, φ.left_inv hmφ]; exact hm⟩
  have hO₀' : IsOpen (O₀ ×ˢ (univ : Set F)) := hO₀.prod isOpen_univ
  -- the derivative along the fiber is invertible
  set D := fderiv ℝ (fun a : EM × F => Ψ₂ (Φ (φ.symm a.1, a.2))) (φ m, 0) with hD
  have hDd : HasFDerivAt (fun a : EM × F => Ψ₂ (Φ (φ.symm a.1, a.2))) D (φ m, 0) :=
    ((hft.contDiffAt (hO₀'.mem_nhds ⟨hu₀, mem_univ _⟩)).differentiableAt hr0).hasFDerivAt
  have hA : HasFDerivAt (fun x : F => Ψ₂ (Φ (m, x))) (D.comp (ContinuousLinearMap.inr ℝ EM F)) 0 := by
    have := HasFDerivAt.comp (g := fun a : EM × F => Ψ₂ (Φ (φ.symm a.1, a.2)))
      (f := fun x : F => (φ m, x)) 0 hDd (hasFDerivAt_prodMk_right (φ m) 0)
    simpa only [Function.comp_def, φ.left_inv hmφ] using this
  have hk : DifferentiableAt ℝ (fun y : F => Ψ (Φ₂ (m, y))) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, EB) r (fun y : F => Φ₂ (m, y)) 0 := by
      have : ContMDiffAt (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, EB) r Φ₂ (m, 0) :=
        hT₂.smooth.contMDiffAt (hWo.mem_nhds ⟨hm, mem_univ _⟩)
      exact ContMDiffAt.comp (0 : F) this (contMDiffAt_const.prodMk contMDiffAt_id)
    have h2 : ContMDiffAt 𝓘(ℝ, EB) 𝓘(ℝ, F) r Ψ (Φ₂ (m, 0)) := by
      rw [hT₂.zero hsV hps hz₂ hm]
      exact hT.smooth_symm.contMDiffAt (hUo.mem_nhds ⟨hsU m, by rw [mem_preimage, hps]; exact hm⟩)
    have h3 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) r (fun y : F => Ψ (Φ₂ (m, y))) 0 :=
      ContMDiffAt.comp (0 : F) h2 h1
    exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt hr0
  have hinj : Function.Injective (D.comp (ContinuousLinearMap.inr ℝ EM F) : F →ₗ[ℝ] F) := by
    have h1 : HasFDerivAt (fun y : F => Ψ (Φ₂ (m, y))) (fderiv ℝ (fun y : F => Ψ (Φ₂ (m, y))) 0)
        ((fun x : F => Ψ₂ (Φ (m, x))) 0) := by
      dsimp only
      rw [hf0 m hm]; exact hk.hasFDerivAt
    have h2 := HasFDerivAt.comp (0 : F) h1 hA
    have h3 : ((fun y : F => Ψ (Φ₂ (m, y))) ∘ fun x : F => Ψ₂ (Φ (m, x))) = id := by
      funext x; exact hki m hm x
    rw [h3] at h2
    have h4 := h2.unique (hasFDerivAt_id (0 : F))
    intro x y hxy
    have h5 := DFunLike.congr_fun h4 x
    have h6 := DFunLike.congr_fun h4 y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h5 h6
    rw [← h5, ← h6]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at hxy
    rw [hxy]
  let e : F ≃L[ℝ] F := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have he : ∀ x, e x = D (0, x) := by intro x; simp [e]
  have hf' : ContDiffOn ℝ r (fun a : EM × F => e.symm (Ψ₂ (Φ (φ.symm a.1, a.2)))) (O₀ ×ˢ univ) :=
    e.symm.contDiff.comp_contDiffOn hft
  obtain ⟨W₁, hW₁, hmW₁, ε, hε, h, h', hh, hh', hi1, hi2, hg⟩ := extend_germ hr hO₀' hf'
    (u₀ := φ m) ⟨hu₀, mem_univ _⟩ (by
      intro u hu
      simp only
      rw [hf0 _ hu.1.2, map_zero]) (by
      intro x
      have : HasFDerivAt (fun a : EM × F => e.symm (Ψ₂ (Φ (φ.symm a.1, a.2))))
        ((e.symm : F →L[ℝ] F).comp D) (φ m, 0) := e.symm.hasFDerivAt.comp _ hDd
      rw [this.fderiv, ContinuousLinearMap.comp_apply, ← he]
      simp)
  let W' : Set M := (φ.source ∩ φ ⁻¹' W₁) ∩ W
  have hW' : IsOpen W' := (φ.isOpen_inter_preimage hW₁).inter hW
  have hW'W : W' ⊆ W := inter_subset_right
  have hTa := hT.mono hW'W
  have hTb := hT₂.mono hW'W
  have hco : ∀ {Z : Set B} {η : B → F}, ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, F) r η (Z ∩ p ⁻¹' W') →
      ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EM × F) r (fun b => (φ (p b), η b)) (Z ∩ p ⁻¹' W') := by
    intro Z η hη
    exact (hφs.comp hp.contMDiffOn (fun b hb => hb.2.1.1)).prodMk_space hη
  refine ⟨W', hW', ⟨⟨hmφ, hmW₁⟩, hm⟩, hW'W, fun b => Φ₂ (p b, e (h (φ (p b), Ψ b))),
    fun c => Φ (p c, h' (φ (p c), e.symm (Ψ₂ c))), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hTb.smooth.comp (hp.contMDiffOn.prodMk ?_) (fun b hb => ⟨hb.2, mem_univ _⟩)
    exact e.contDiff.contMDiff.comp_contMDiffOn
      (hh.contMDiffOn.comp (hco hTa.smooth_symm) (fun b hb => ⟨hb.2.1.2, mem_univ _⟩))
  · refine hTa.smooth.comp (hp.contMDiffOn.prodMk ?_) (fun b hb => ⟨hb.2, mem_univ _⟩)
    exact hh'.contMDiffOn.comp (hco (e.symm.contDiff.contMDiff.comp_contMDiffOn hTb.smooth_symm))
      (fun b hb => ⟨hb.2.1.2, mem_univ _⟩)
  · exact fun b hb hw => hTb.mem _ hw _
  · exact fun b hb hw => hTa.mem _ hw _
  · exact fun b hb hw => hTb.proj _ hw _
  · exact fun b hb hw => hTa.proj _ hw _
  · intro b hb hw
    rw [hTb.proj _ hw, hTb.left_inv _ hw, e.symm_apply_apply, hi1 _ hw.1.2, hTa.right_inv b hb hw]
  · intro b hb hw
    rw [hTa.proj _ hw, hTa.left_inv _ hw, hi2 _ hw.1.2, e.apply_symm_apply, hTb.right_inv b hb hw]
  · intro w hw
    have ho : U ∩ p ⁻¹' W' ∈ 𝓝 (s w) :=
      (hU.inter (hW'.preimage hp.continuous)).mem_nhds ⟨hsU w, by rw [mem_preimage, hps]; exact hw⟩
    have hc : ContinuousAt Ψ (s w) := hTa.smooth_symm.continuousOn.continuousAt ho
    have h4 : ∀ᶠ b in 𝓝 (s w), ‖Ψ b‖ < ε := by
      apply hc.norm.eventually (gt_mem_nhds _)
      dsimp only
      rw [hz w hw.2, norm_zero]; exact hε
    filter_upwards [h4, ho] with b h5 h6
    rw [hg _ h6.2.1.2 _ h5, e.apply_symm_apply]
    dsimp only
    rw [φ.left_inv h6.2.1.1, hTa.right_inv b h6.1 h6.2, hTb.right_inv b (hUV h6.1) h6.2]

/-- Moving the section to the origin of the fibers. -/
theorem Triv.recenter {r : ℕ∞ω} {Φ : M × F → B} {Ψ : B → F} (hT : Triv EB EM r p U W Φ Ψ) (hU : IsOpen U)
    (hW : IsOpen W)
    (hp : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EM) r p) (hs : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EB) r s)
    (hsU : ∀ m, s m ∈ U) (hps : ∀ m, p (s m) = m) :
    ∃ (Φ' : M × F → B) (Ψ' : B → F), Triv EB EM r p U W Φ' Ψ' ∧ ∀ w ∈ W, Ψ' (s w) = 0 := by
  have hc : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, F) r (fun w => Ψ (s w)) W :=
    hT.smooth_symm.comp hs.contMDiffOn fun w hw => ⟨hsU w, by rw [mem_preimage, hps]; exact hw⟩
  refine ⟨fun a => Φ (a.1, a.2 + Ψ (s a.1)), fun b => Ψ b - Ψ (s (p b)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine hT.smooth.comp (contMDiffOn_fst.prodMk (contMDiffOn_snd.add
      (hc.comp contMDiffOn_fst fun a ha => ha.1))) fun a ha => ⟨ha.1, mem_univ _⟩
  · exact hT.smooth_symm.sub (hc.comp hp.contMDiffOn fun b hb => hb.2)
  · exact fun w hw x => hT.mem w hw _
  · exact fun w hw x => hT.proj w hw _
  · intro w hw x
    dsimp only
    rw [hT.left_inv w hw, hT.proj w hw, add_sub_cancel_right]
  · intro b hb hw
    dsimp only
    rw [sub_add_cancel, hT.right_inv b hb hw]
  · intro w hw
    dsimp only
    rw [hps, sub_self]

/-- An inclusion of disk bundles is fiberwise isotopic to a diffeomorphism near the section. -/
theorem inclusion_diffeo [FiniteDimensional ℝ EM] [FiniteDimensional ℝ F] [HasContDiffBump F]
    [T2Space M] [SigmaCompactSpace M] {r : ℕ∞}
    (hr : 1 ≤ r) [IsManifold 𝓘(ℝ, EM) r M] (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hp : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EM) r p) (hs : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EB) r s)
    (hsU : ∀ m, s m ∈ U) (hps : ∀ m, p (s m) = m)
    (h1 : ∀ m, ∃ W, IsOpen W ∧ m ∈ W ∧ ∃ (Φ : M × F → B) (Ψ : B → F), Triv EB EM r p U W Φ Ψ)
    (h2 : ∀ m, ∃ W, IsOpen W ∧ m ∈ W ∧ ∃ (Φ : M × F → B) (Ψ : B → F), Triv EB EM r p V W Φ Ψ) :
    ∃ g g', FD EB r p s U V univ g g' := by
  refine exists_global (F := F) hU hV hp hsU (fun m => hUV (hsU m)) hps fun m => ?_
  obtain ⟨W₁, hW₁, hm₁, Φ₁, Ψ₁, hT₁⟩ := h1 m
  obtain ⟨W₂, hW₂, hm₂, Φ₂, Ψ₂, hT₂⟩ := h2 m
  obtain ⟨Φ₃, Ψ₃, hT₃, hz₃⟩ := hT₁.recenter hU hW₁ hp hs hsU hps
  obtain ⟨Φ₄, Ψ₄, hT₄, hz₄⟩ := hT₂.recenter hV hW₂ hp hs (fun m => hUV (hsU m)) hps
  obtain ⟨W', hW', hm', hsub, g, g', hg⟩ := exists_local hr hU hV hUV hp hsU hps
    (hT₃.mono (inter_subset_left : W₁ ∩ W₂ ⊆ W₁)) (fun w hw => hz₃ w hw.1)
    (hT₄.mono (inter_subset_right : W₁ ∩ W₂ ⊆ W₂)) (fun w hw => hz₄ w hw.2) (hW₁.inter hW₂) ⟨hm₁, hm₂⟩
  exact ⟨W', hW', hm', Φ₃, Ψ₃, hT₃.mono (hsub.trans inter_subset_left),
    fun w hw => hz₃ w (hsub hw).1, g, g', hg⟩

end setup
end OMA.DB

namespace OMA.DB


section setup

variable {EB EM F B M : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace M] [ChartedSpace EM M]
  {r : ℕ∞ω} {p : B → M} {s : M → B} {U V : Set B} {W O O₁ O₂ : Set M}

/-- Modify a trivialization of the larger set so that it extends a big piece of the smaller one. -/
theorem absorb [FiniteDimensional ℝ F] [HasContDiffBump F] [T2Space B] [LocallyCompactSpace M] {r : ℕ∞}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (hp : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EM) r p)
    {Φ φ : M × F → B} {Φ' φ' : B → F} (hT : Triv EB EM r p U W Φ Φ') (hT₂ : Triv EB EM r p V W φ φ')
    (hW : IsOpen W) (ha : ∀ w ∈ W, ∀ᶠ a in 𝓝 (w, (0 : F)), Φ a = φ a) {C : Set M} (hC : IsCompact C)
    (hCW : C ⊆ W) (R : ℝ) :
    ∃ (Φ₁ : M × F → B) (Φ₁' : B → F), Triv EB EM r p V W Φ₁ Φ₁' ∧
      (∀ w ∈ C, ∀ x, ‖x‖ ≤ R → Φ₁ (w, x) = Φ (w, x)) ∧
      ∀ w ∈ W, ∀ᶠ a in 𝓝 (w, (0 : F)), Φ₁ a = Φ a := by
  classical
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨u, v, hu, hv, hCu, h0v, huv⟩ := generalized_tube_lemma hC (isCompact_singleton (x := (0 : F)))
    (isOpen_interior (s := {a | Φ a = φ a})) (by
      rintro ⟨w, x⟩ ⟨hw, hx⟩
      rw [mem_singleton_iff] at hx
      dsimp only at hx hw
      subst hx
      rw [mem_interior_iff_mem_nhds]
      exact ha w (hCW hw))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  obtain ⟨σ, σ', R', hσ, hσ', h1, h2, h3, h30, h4⟩ := squeeze (F := F) R ε hε
  have h3' : ∀ x, R' ≤ ‖x‖ → σ' x = x := fun x hx => by
    conv_lhs => rw [← h3 x hx]
    exact h1 x
  let T : (F → F) → B → B := fun τ b => if b ∈ U then Φ (p b, τ (Φ' b)) else b
  have hTU : ∀ τ b, b ∈ U → p b ∈ W → T τ b ∈ U := fun τ b hb hw => by
    simp only [T, if_pos hb]; exact hT.mem _ hw _
  have hTn : ∀ τ b, b ∉ U → T τ b = b := fun τ b hb => by simp only [T, if_neg hb]
  have hTV : ∀ τ b, b ∈ V → p b ∈ W → T τ b ∈ V := fun τ b hb hw => by
    by_cases h : b ∈ U
    · exact hUV (hTU τ b h hw)
    · rwa [hTn τ b h]
  have hTp : ∀ τ b, p b ∈ W → p (T τ b) = p b := fun τ b hw => by
    by_cases h : b ∈ U
    · simp only [T, if_pos h]; exact hT.proj _ hw _
    · rw [hTn τ b h]
  have hTi : ∀ τ τ' : F → F, (∀ x, τ' (τ x) = x) → ∀ b, p b ∈ W → T τ' (T τ b) = b := by
    intro τ τ' hττ b hw
    by_cases h : b ∈ U
    · have h5 := hTU τ b h hw
      have h6 := hTp τ b hw
      have h7 : T τ b = Φ (p b, τ (Φ' b)) := by simp only [T, if_pos h]
      have h8 : T τ' (T τ b) = Φ (p (T τ b), τ' (Φ' (T τ b))) := by
        conv_lhs => simp only [T]
        rw [if_pos]
        exact h5
      rw [h8, h6, h7, hT.left_inv _ hw, hττ, hT.right_inv b h hw]
    · rw [hTn τ b h, hTn τ' b h]
  have hTs : ∀ τ : F → F, ContDiff ℝ ∞ τ → (∀ x, R' ≤ ‖x‖ → τ x = x) →
      ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) r (T τ) (V ∩ p ⁻¹' W) := by
    intro τ hτ hτR b hb
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : b ∈ U
    · have ho : U ∩ p ⁻¹' W ∈ 𝓝 b := (hU.inter (hW.preimage hp.continuous)).mem_nhds ⟨h, hb.2⟩
      have h5 : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) r (fun b => Φ (p b, τ (Φ' b))) (U ∩ p ⁻¹' W) :=
        hT.smooth.comp (hp.contMDiffOn.prodMk ((hτ.of_le (by exact_mod_cast le_top)).contMDiff.comp_contMDiffOn
          hT.smooth_symm)) fun b hb => ⟨hb.2, mem_univ _⟩
      refine (h5.contMDiffAt ho).congr_of_eventuallyEq ?_
      filter_upwards [ho] with c hc
      simp only [T, if_pos hc.1]
    · obtain ⟨N, hN, hNW, hNc⟩ := local_compact_nhds (hW.mem_nhds hb.2)
      have hZ : IsCompact (Φ '' (N ×ˢ Metric.closedBall 0 R')) :=
        (hNc.prod (isCompact_closedBall _ _)).image_of_continuousOn
          (hT.smooth.continuousOn.mono (prod_mono hNW (subset_univ _)))
      have hbZ : b ∉ Φ '' (N ×ˢ Metric.closedBall 0 R') := by
        rintro ⟨⟨w, x⟩, ⟨hw, -⟩, rfl⟩
        exact h (hT.mem w (hNW hw) x)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds hbZ, hp.continuous.continuousAt hN] with c hc hcN
      by_cases hcU : c ∈ U
      · have h6 := hT.right_inv c hcU (hNW hcN)
        have h7 : R' ≤ ‖Φ' c‖ := by
          by_contra h8
          exact hc ⟨(p c, Φ' c), ⟨hcN, by rw [mem_closedBall_zero_iff]; exact (not_le.1 h8).le⟩, h6⟩
        simp only [T, if_pos hcU, id, hτR _ h7, h6]
      · simp only [T, if_neg hcU, id]
  have hval : ∀ w ∈ W, ∀ x, Φ (w, σ x) = φ (w, σ x) → T σ' (φ (w, σ x)) = Φ (w, x) := by
    intro w hw x hx
    rw [← hx]
    simp only [T, if_pos (hT.mem w hw (σ x))]
    rw [hT.proj w hw, hT.left_inv w hw, h1]
  refine ⟨fun a => T σ' (φ (a.1, σ a.2)), fun b => σ' (φ' (T σ b)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine (hTs σ' hσ' h3').comp (hT₂.smooth.comp (contMDiffOn_fst.prodMk
      ((hσ.of_le (by exact_mod_cast le_top)).contMDiff.comp_contMDiffOn contMDiffOn_snd))
      fun a ha => ⟨ha.1, mem_univ _⟩) fun a ha => ?_
    exact hT₂.mapsTo ⟨ha.1, mem_univ _⟩
  · refine (hσ'.of_le (by exact_mod_cast le_top)).contMDiff.comp_contMDiffOn
      (hT₂.smooth_symm.comp (hTs σ hσ h3) fun b hb => ⟨hTV _ _ hb.1 hb.2, ?_⟩)
    rw [mem_preimage, hTp _ _ hb.2]; exact hb.2
  · intro w hw x
    exact hTV _ _ (hT₂.mem w hw _) (by rw [hT₂.proj w hw]; exact hw)
  · intro w hw x
    dsimp only
    rw [hTp _ _ (by rw [hT₂.proj w hw]; exact hw), hT₂.proj w hw]
  · intro w hw x
    dsimp only
    rw [hTi _ _ h2 _ (by rw [hT₂.proj w hw]; exact hw), hT₂.left_inv w hw, h1]
  · intro b hb hw
    dsimp only
    have h5 := hT₂.right_inv (T σ b) (hTV _ _ hb hw) (by rw [hTp _ _ hw]; exact hw)
    rw [hTp _ _ hw] at h5
    rw [h2, h5, hTi _ _ h1 _ hw]
  · intro w hw x hx
    apply hval w (hCW hw)
    have : ((w, σ x) : M × F) ∈ interior {a | Φ a = φ a} :=
      huv ⟨hCu hw, hεv (by rw [mem_ball_zero_iff]; exact h4 x hx)⟩
    exact interior_subset (s := {a | Φ a = φ a}) this
  · intro w hw
    have hc : Continuous fun a : M × F => (a.1, σ a.2) :=
      continuous_fst.prodMk (hσ.continuous.comp continuous_snd)
    have h5 : ∀ᶠ a in 𝓝 (w, (0 : F)), Φ (a.1, σ a.2) = φ (a.1, σ a.2) := by
      apply (hc.continuousAt (x := (w, (0 : F)))).eventually (p := fun a => Φ a = φ a)
      dsimp only
      rw [h30]; exact ha w hw
    filter_upwards [h5, (hW.prod isOpen_univ).mem_nhds (show (w, (0 : F)) ∈ W ×ˢ univ from ⟨hw, mem_univ _⟩)]
      with a h6 h7
    exact hval a.1 h7.1 a.2 h6

end setup
end OMA.DB

namespace OMA.DB


section setup

variable {EB EM F B M : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace M] [ChartedSpace EM M]
  {r : ℕ∞ω} {p : B → M} {s : M → B} {U V : Set B} {W O O₁ O₂ : Set M}

/-- An increasing union of compatible trivial disk bundles is trivial over a smaller open set. -/
theorem union_triv [FiniteDimensional ℝ F] [HasContDiffBump F] [T2Space B] [SigmaCompactSpace B]
    [T2Space M] [LocallyCompactSpace M] {r : ℕ∞} (hp : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EM) r p)
    {U : ℕ → Set B} (hU : ∀ i, IsOpen (U i)) (hUm : Monotone U) (hUu : ⋃ i, U i = univ) (hW : IsOpen W)
    {φ : ℕ → M × F → B} {φ' : ℕ → B → F} (hT : ∀ i, Triv EB EM r p (U i) W (φ i) (φ' i))
    {Φ₀ : M × F → B} (ha : ∀ i, ∀ w ∈ W, ∀ᶠ a in 𝓝 (w, (0 : F)), φ i a = Φ₀ a) {C : Set M}
    (hC : IsCompact C) (hCW : C ⊆ W) :
    ∃ (Φ : M × F → B) (Ψ : B → F), Triv EB EM r p univ (interior C) Φ Ψ := by
  let K := compactCovering B
  have hKc : ∀ n, IsCompact (K n) := isCompact_compactCovering B
  have hrad : ∀ i (Φ : M × F → B) (Φ' : B → F), Triv EB EM r p (U i) W Φ Φ' → ∀ ρ : ℝ, ∃ ρ', ρ ≤ ρ' ∧
      ∀ n ≤ i, K n ⊆ U i → ∀ b ∈ K n, p b ∈ C → ‖Φ' b‖ < ρ' := by
    intro i Φ Φ' hΦ ρ
    have h1 : ∀ n, ∃ c : ℝ, K n ⊆ U i → ∀ b ∈ K n, p b ∈ C → ‖Φ' b‖ ≤ c := by
      intro n
      by_cases hn : K n ⊆ U i
      · have h2 : IsCompact (K n ∩ p ⁻¹' C) := (hKc n).inter_right (hC.isClosed.preimage hp.continuous)
        obtain ⟨c, hc⟩ := h2.exists_bound_of_continuousOn (hΦ.smooth_symm.continuousOn.mono
          (inter_subset_inter hn (preimage_mono hCW)))
        exact ⟨c, fun _ b hb hb2 => hc b ⟨hb, hb2⟩⟩
      · exact ⟨0, fun h => absurd h hn⟩
    choose c hc using h1
    obtain ⟨m, hm⟩ := ((Finset.range (i + 1)).image c).bddAbove
    refine ⟨max ρ (m + 1), le_max_left _ _, fun n hn hK b hb hb2 => ?_⟩
    have h3 : c n ≤ m := hm (by
      rw [Finset.coe_image]; exact ⟨n, by simpa using Nat.lt_succ_of_le hn, rfl⟩)
    exact (hc n hK b hb hb2).trans_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  obtain ⟨Q, hG, hR⟩ := exists_seq (α := (M × F → B) × (B → F) × ℝ)
    (G := fun i q => Triv EB EM r p (U i) W q.1 q.2.1 ∧ (∀ w ∈ W, ∀ᶠ a in 𝓝 (w, (0 : F)), q.1 a = Φ₀ a) ∧
      (i : ℝ) ≤ q.2.2 ∧ ∀ n ≤ i, K n ⊆ U i → ∀ b ∈ K n, p b ∈ C → ‖q.2.1 b‖ < q.2.2)
    (R := fun i q q' => q.2.2 ≤ q'.2.2 ∧ ∀ w ∈ C, ∀ x, ‖x‖ ≤ q.2.2 → q'.1 (w, x) = q.1 (w, x))
    (by
      obtain ⟨ρ, h1, h2⟩ := hrad 0 _ _ (hT 0) ((0 : ℕ) : ℝ)
      exact ⟨(φ 0, φ' 0, ρ), hT 0, ha 0, h1, h2⟩)
    (by
      rintro i ⟨Φ, Φ', ρ⟩ ⟨h1, h2, h3, h4⟩
      obtain ⟨Φ₁, Φ₁', h5, h6, h7⟩ := absorb (hU i) (hU (i + 1)) (hUm (Nat.le_succ i)) hp h1 (hT (i + 1)) hW
        (fun w hw => by
          filter_upwards [h2 w hw, ha (i + 1) w hw] with a h8 h9
          rw [h8, h9]) hC hCW ρ
      obtain ⟨ρ', h8, h9⟩ := hrad (i + 1) _ _ h5 (max ρ ((i + 1 : ℕ) : ℝ))
      refine ⟨(Φ₁, Φ₁', ρ'), ⟨h5, ?_, (le_max_right _ _).trans h8, h9⟩, (le_max_left _ _).trans h8, h6⟩
      intro w hw
      filter_upwards [h7 w hw, h2 w hw] with a h10 h11
      rw [h10, h11])
  have hρm : Monotone fun i => (Q i).2.2 := monotone_nat_of_le_succ fun i => (hR i).1
  have hst : ∀ i j, i ≤ j → ∀ w ∈ C, ∀ x, ‖x‖ ≤ (Q i).2.2 → (Q j).1 (w, x) = (Q i).1 (w, x) := by
    intro i j hij w hw x hx
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [(hR j).2 w hw x (hx.trans (hρm hj)), ih]
  have eqΦ : ∀ i j, ∀ w ∈ C, ∀ x, ‖x‖ ≤ (Q i).2.2 → ‖x‖ ≤ (Q j).2.2 → (Q j).1 (w, x) = (Q i).1 (w, x) := by
    intro i j w hw x h1 h2
    rw [← hst i (max i j) (le_max_left _ _) w hw x h1, ← hst j (max i j) (le_max_right _ _) w hw x h2]
  have hst' : ∀ i j, i ≤ j → ∀ b ∈ U i, p b ∈ C → ‖(Q i).2.1 b‖ ≤ (Q i).2.2 → (Q j).2.1 b = (Q i).2.1 b := by
    intro i j hij b hb hbC h1
    have h2 := (hG i).1.right_inv b hb (hCW hbC)
    have h3 := (hG j).1.left_inv (p b) (hCW hbC) ((Q i).2.1 b)
    rwa [hst i j hij _ hbC _ h1, h2] at h3
  have eqΨ : ∀ i j, ∀ b ∈ U i, b ∈ U j → p b ∈ C → ‖(Q i).2.1 b‖ ≤ (Q i).2.2 → ‖(Q j).2.1 b‖ ≤ (Q j).2.2 →
      (Q j).2.1 b = (Q i).2.1 b := by
    intro i j b h1 h2 h3 h4 h5
    rw [← hst' i (max i j) (le_max_left _ _) b h1 h3 h4, ← hst' j (max i j) (le_max_right _ _) b h2 h3 h5]
  have hcov : ∀ b, p b ∈ C → ∃ i, b ∈ U i ∧ ‖(Q i).2.1 b‖ < (Q i).2.2 := by
    intro b hb
    obtain ⟨n, hn⟩ := mem_iUnion.1 (by rw [iUnion_compactCovering]; exact mem_univ b : b ∈ ⋃ n, K n)
    obtain ⟨i₀, hi₀⟩ := (hKc n).elim_directed_cover U hU (by rw [hUu]; exact subset_univ _)
      hUm.directed_le
    have h1 : K n ⊆ U (max n i₀) := hi₀.trans (hUm (le_max_right _ _))
    exact ⟨max n i₀, h1 hn, (hG _).2.2.2 n (le_max_left _ _) h1 b hn hb⟩
  choose! I hI1 hI2 using hcov
  have hceil : ∀ x : F, ‖x‖ ≤ (Q ⌈‖x‖⌉₊).2.2 := fun x => (Nat.le_ceil _).trans (hG _).2.2.1
  have hiC : interior C ⊆ C := interior_subset
  refine ⟨fun a => (Q ⌈‖a.2‖⌉₊).1 a, fun b => (Q (I b)).2.1 b, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨w, x⟩ ⟨hw, -⟩
    apply ContMDiffAt.contMDiffWithinAt
    set j := ⌈‖x‖ + 1⌉₊ with hj
    have h1 : ContMDiffAt (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 𝓘(ℝ, EB) r (Q j).1 (w, x) :=
      (hG j).1.smooth.contMDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hCW (hiC hw), mem_univ _⟩)
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ a : M × F in 𝓝 (w, x), ‖a.2‖ < ‖x‖ + 1 :=
      (continuous_snd.norm.continuousAt (x := (w, x))).eventually (gt_mem_nhds (by simp))
    filter_upwards [h2, (isOpen_interior.prod isOpen_univ).mem_nhds
      (show (w, x) ∈ interior C ×ˢ univ from ⟨hw, mem_univ _⟩)] with a h3 h4
    exact eqΦ j _ a.1 (hiC h4.1) a.2 (h3.le.trans ((Nat.le_ceil _).trans (hG j).2.2.1)) (hceil a.2)
  · rintro b ⟨-, hb⟩
    apply ContMDiffAt.contMDiffWithinAt
    have hbC : p b ∈ C := hiC hb
    have h0 : U (I b) ∩ p ⁻¹' interior C ∈ 𝓝 b :=
      ((hU _).inter (isOpen_interior.preimage hp.continuous)).mem_nhds ⟨hI1 b hbC, hb⟩
    have h1 : ContMDiffAt 𝓘(ℝ, EB) 𝓘(ℝ, F) r (Q (I b)).2.1 b :=
      ((hG (I b)).1.smooth_symm.mono (inter_subset_inter le_rfl (preimage_mono (hiC.trans hCW)))).contMDiffAt h0
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ c in 𝓝 b, ‖(Q (I b)).2.1 c‖ < (Q (I b)).2.2 :=
      h1.continuousAt.norm.eventually (gt_mem_nhds (hI2 b hbC))
    filter_upwards [h0, h2] with c h3 h4
    have h5 : p c ∈ C := hiC h3.2
    exact eqΨ _ _ c h3.1 (hI1 c h5) h5 h4.le (hI2 c h5).le
  · exact fun _ _ _ => mem_univ _
  · intro w hw x
    exact (hG _).1.proj w (hCW (hiC hw)) x
  · intro w hw x
    dsimp only
    have hwC := hiC hw
    set j := ⌈‖x‖⌉₊ with hj
    have h1 := (hG j).1.mem w (hCW hwC) x
    have h2 := (hG j).1.proj w (hCW hwC) x
    have h3 := (hG j).1.left_inv w (hCW hwC) x
    have h4 : p ((Q j).1 (w, x)) ∈ C := by rw [h2]; exact hwC
    rw [eqΨ j _ _ h1 (hI1 _ h4) h4 (by rw [h3]; exact hceil x) (hI2 _ h4).le, h3]
  · intro b _ hb
    dsimp only
    have hbC : p b ∈ C := hiC hb
    rw [eqΦ (I b) _ (p b) hbC _ (hI2 b hbC).le (hceil _)]
    exact (hG (I b)).1.right_inv b (hI1 b hbC) (hCW hbC)

end setup
end OMA.DB

namespace OMA.DB

theorem toOpens_smooth {E₁ H₁ X E₂ H₂ Y : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace X] [ChartedSpace H₁ X]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace Y] [ChartedSpace H₂ Y] {r : ℕ∞ω}
    {O : TopologicalSpace.Opens Y} {f : X → O} {x : X} {g : X → Y} (h : ContMDiffAt I₁ I₂ r g x)
    (he : ∀ᶠ z in 𝓝 x, (f z : Y) = g z) : ContMDiffAt I₁ I₂ r f x := by
  have h1 : ContMDiffAt I₁ I₂ r (Subtype.val ∘ f) x := h.congr_of_eventuallyEq he
  rw [ContMDiffAt] at h1 ⊢
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 h1

open Classical in
noncomputable def toO {X : Type*} [TopologicalSpace X] (O : TopologicalSpace.Opens X) (o : O) (x : X) : O :=
  if h : x ∈ O then ⟨x, h⟩ else o

theorem toO_val {X : Type*} [TopologicalSpace X] {O : TopologicalSpace.Opens X} {o : O} {x : X} (h : x ∈ O) :
    (toO O o x : X) = x := by
  simp [toO, h]

theorem toO_coe {X : Type*} [TopologicalSpace X] {O : TopologicalSpace.Opens X} {o : O} (x : O) :
    toO O o (x : X) = x := by
  ext; exact toO_val x.2

theorem toO_smooth {E₁ H₁ X : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace X] [ChartedSpace H₁ X] {r : ℕ∞ω}
    {O : TopologicalSpace.Opens X} {o : O} {x : X} (hx : x ∈ O) : ContMDiffAt I₁ I₁ r (toO O o) x :=
  toOpens_smooth contMDiffAt_id (by
    filter_upwards [O.isOpen.mem_nhds hx] with z hz using toO_val hz)

open OMA.S_mo_251228

/-- The standard diffeomorphism from the whole space to the open disk. -/
noncomputable def toDisk {d : ℕ} (x : Euc d) : openDisk d :=
  ⟨OpenPartialHomeomorph.univUnitBall x, OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x)⟩

noncomputable def ofDisk {d : ℕ} (y : Euc d) : Euc d := OpenPartialHomeomorph.univUnitBall.symm y

theorem ofDisk_toDisk {d : ℕ} (x : Euc d) : ofDisk (toDisk x : Euc d) = x :=
  OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ x)

theorem toDisk_ofDisk {d : ℕ} (y : openDisk d) : toDisk (ofDisk (y : Euc d)) = y := by
  ext1; exact OpenPartialHomeomorph.univUnitBall.right_inv y.2

theorem toDisk_smooth {d : ℕ} {r : ℕ∞} : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) r (toDisk (d := d)) := fun x =>
  toOpens_smooth (g := fun x => OpenPartialHomeomorph.univUnitBall x)
    (OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffAt) (Eventually.of_forall fun _ => rfl)

theorem ofDisk_smooth {d : ℕ} {r : ℕ∞} : ContMDiffOn 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) r (ofDisk (d := d)) (openDisk d) :=
  OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn

section final

variable {n k : ℕ} {r : ℕ∞} {B M : Type}
  [TopologicalSpace B] [ChartedSpace (Euc n) B] [TopologicalSpace M] [ChartedSpace (Euc k) M]
  {p : B → M} {s : M → B}

theorem triv_of_bundle {U : TopologicalSpace.Opens B} (hsU : ∀ m, s m ∈ U) (hps : ∀ m, p (s m) = m)
    (hp : Continuous p) (h : IsCrDiskBundle (n := n) (k := k) (r : ℕ∞ω) (fun x : U => p x.1)) (m : M) :
    ∃ W, IsOpen W ∧ m ∈ W ∧ ∃ (Φ : M × Euc (n - k) → B) (Ψ : B → Euc (n - k)),
      Triv (Euc n) (Euc k) (r : ℕ∞ω) p (U : Set B) W Φ Ψ := by
  obtain ⟨hq, h⟩ := h
  obtain ⟨V, hm, Θ, hΘ⟩ := h m
  let E : TopologicalSpace.Opens U :=
    ⟨(fun x : U => p x.1) ⁻¹' (V : Set M), V.isOpen.preimage hq.continuous⟩
  have hsE : (⟨s m, hsU m⟩ : U) ∈ E := by
    change p (s m) ∈ V
    rw [hps]; exact hm
  let j : M × Euc (n - k) → V × openDisk (n - k) := fun a => (toO V ⟨m, hm⟩ a.1, toDisk a.2)
  let l : B → E := fun b => toO E ⟨⟨s m, hsU m⟩, hsE⟩ (toO U ⟨s m, hsU m⟩ b)
  have hl : ∀ b (hb : b ∈ U) (hb2 : p b ∈ V), l b = ⟨⟨b, hb⟩, hb2⟩ := by
    intro b hb hb2
    have h1 : toO U ⟨s m, hsU m⟩ b = ⟨b, hb⟩ := toO_coe (⟨b, hb⟩ : U)
    simp only [l, h1]
    exact toO_coe (⟨⟨b, hb⟩, hb2⟩ : E)
  have hΘs : ∀ y, p ((Θ.symm y : E) : U).1 = y.1 := by
    intro y
    have := hΘ (Θ.symm y)
    rw [Θ.apply_symm_apply] at this
    exact this.symm
  refine ⟨V, V.isOpen, hm, fun a => ((Θ.symm (j a) : E) : U).1, fun b => ofDisk ((Θ (l b)).2 : Euc (n - k)),
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨w, x⟩ ⟨hw, -⟩
    apply ContMDiffAt.contMDiffWithinAt
    have h1 : ContMDiffAt (𝓘(ℝ, Euc k).prod 𝓘(ℝ, Euc (n - k))) (𝓘(ℝ, Euc k).prod 𝓘(ℝ, Euc (n - k))) (r : ℕ∞ω) j (w, x) :=
      (ContMDiffAt.comp (w, x) (toO_smooth (show (w, x).1 ∈ V from hw)) contMDiffAt_fst).prodMk
        ((toDisk_smooth _).comp (w, x) contMDiffAt_snd)
    have h2 := (Θ.symm.contMDiff (j (w, x))).comp (w, x) h1
    have h3 := (contMDiff_subtype_val (n := (r : ℕ∞ω)) (I := 𝓘(ℝ, Euc n)) (U := E) (Θ.symm (j (w, x)))).comp (w, x) h2
    exact (contMDiff_subtype_val (n := (r : ℕ∞ω)) (I := 𝓘(ℝ, Euc n)) (U := U) ((Θ.symm (j (w, x)) : E) : U)).comp (w, x) h3
  · rintro b ⟨hb, hb2⟩
    apply ContMDiffAt.contMDiffWithinAt
    have h1 : toO U ⟨s m, hsU m⟩ b = ⟨b, hb⟩ := toO_coe (⟨b, hb⟩ : U)
    have h2 : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (r : ℕ∞ω) l b := by
      refine ContMDiffAt.comp b (g := toO E ⟨⟨s m, hsU m⟩, hsE⟩) (toO_smooth ?_) (toO_smooth hb)
      rw [h1]; exact hb2
    have h3 := (Θ.contMDiff (l b)).comp b h2
    have h4 := (contMDiff_subtype_val (n := (r : ℕ∞ω)) (I := 𝓘(ℝ, Euc (n - k))) (U := openDisk (n - k)) (Θ (l b)).2).comp b
      ((contMDiffAt_snd (p := Θ (l b))).comp b h3)
    have h5 := ofDisk_smooth (d := n - k) (r := r) |>.contMDiffAt
      ((openDisk (n - k)).isOpen.mem_nhds (Θ (l b)).2.2)
    exact ContMDiffAt.comp b h5 h4
  · intro w hw x
    exact ((Θ.symm (j (w, x)) : E) : U).2
  · intro w hw x
    rw [hΘs]; exact toO_val hw
  · intro w hw x
    have h1 : l ((Θ.symm (j (w, x)) : E) : U).1 = Θ.symm (j (w, x)) := hl _ _ (Θ.symm (j (w, x))).2
    rw [h1, Θ.apply_symm_apply]
    exact ofDisk_toDisk x
  · intro b hb hb2
    have h1 := hl b hb hb2
    have h2 : j (p b, ofDisk ((Θ (l b)).2 : Euc (n - k))) = Θ (l b) := by
      apply Prod.ext
      · apply Subtype.ext
        rw [hΘ, h1]; exact toO_val hb2
      · exact toDisk_ofDisk _
    rw [h2, Θ.symm_apply_apply, h1]

theorem bundle_of_triv (hp : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc k) (r : ℕ∞ω) p)
    (h : ∀ m : M, ∃ W, IsOpen W ∧ m ∈ W ∧ ∃ (Φ : M × Euc (n - k) → B) (Ψ : B → Euc (n - k)),
      Triv (Euc n) (Euc k) (r : ℕ∞ω) p univ W Φ Ψ) : IsCrDiskBundle (n := n) (k := k) (r : ℕ∞ω) p := by
  refine ⟨hp, fun m => ?_⟩
  obtain ⟨W, hW, hm, Φ, Ψ, hT⟩ := h m
  refine ⟨⟨W, hW⟩, hm, ⟨⟨fun b => (⟨p b.1, b.2⟩, toDisk (Ψ b.1)),
    fun a => ⟨Φ (a.1.1, ofDisk (a.2 : Euc (n - k))), ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · change p _ ∈ W
    rw [hT.proj _ a.1.2]; exact a.1.2
  · rintro ⟨b, hb⟩
    apply Subtype.ext
    dsimp only
    rw [ofDisk_toDisk]; exact hT.right_inv b (mem_univ _) hb
  · rintro ⟨⟨w, hw⟩, y⟩
    apply Prod.ext
    · apply Subtype.ext
      exact hT.proj w hw _
    · dsimp only
      rw [hT.left_inv w hw, toDisk_ofDisk]
  · intro b
    have h1 := contMDiff_subtype_val (n := (r : ℕ∞ω)) (I := 𝓘(ℝ, Euc n))
      (U := (⟨p ⁻¹' W, hW.preimage hp.continuous⟩ : TopologicalSpace.Opens B)) b
    have h2 : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n - k)) (r : ℕ∞ω) Ψ b.1 :=
      hT.smooth_symm.contMDiffAt ((isOpen_univ.inter (hW.preimage hp.continuous)).mem_nhds ⟨mem_univ _, b.2⟩)
    exact (toOpens_smooth (ContMDiffAt.comp b (hp b.1) h1) (Eventually.of_forall fun _ => rfl)).prodMk
      ((toDisk_smooth _).comp b (ContMDiffAt.comp b h2 h1))
  · rintro ⟨w, y⟩
    refine toOpens_smooth (g := fun a : (⟨W, hW⟩ : TopologicalSpace.Opens M) × openDisk (n - k) =>
      Φ (a.1.1, ofDisk (a.2 : Euc (n - k)))) ?_ (Eventually.of_forall fun _ => rfl)
    have h1 : ContMDiffAt (𝓘(ℝ, Euc k).prod 𝓘(ℝ, Euc (n - k))) 𝓘(ℝ, Euc n) (r : ℕ∞ω) Φ (w.1, ofDisk (y : Euc (n - k))) :=
      hT.smooth.contMDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨w.2, mem_univ _⟩)
    have h2 := ofDisk_smooth (d := n - k) (r := r) |>.contMDiffAt ((openDisk (n - k)).isOpen.mem_nhds y.2)
    have h3 := (contMDiff_subtype_val (n := (r : ℕ∞ω)) (I := 𝓘(ℝ, Euc (n - k))) (U := openDisk (n - k)) y).comp (w, y)
      (contMDiffAt_snd (I := 𝓘(ℝ, Euc k)) (J := 𝓘(ℝ, Euc (n - k))) (p := (w, y)))
    have h4 := (contMDiff_subtype_val (n := (r : ℕ∞ω)) (I := 𝓘(ℝ, Euc k)) (U := (⟨W, hW⟩ : TopologicalSpace.Opens M)) w).comp (w, y)
      (contMDiffAt_fst (I := 𝓘(ℝ, Euc k)) (J := 𝓘(ℝ, Euc (n - k))) (p := (w, y)))
    exact ContMDiffAt.comp (w, y) h1 (h4.prodMk (ContMDiffAt.comp (w, y) h2 h3))
  · intro b; rfl

theorem diffeo_of_FD {U : TopologicalSpace.Opens B} {g g' : B → B}
    (h : FD (Euc n) (r : ℕ∞ω) p s (U : Set B) univ univ g g') :
    ExistsFiberPreservingDiffeomorph (n := n) (r : ℕ∞ω) (fun x : U => p x.1) p := by
  refine ⟨⟨⟨fun x => g x.1, fun b => ⟨g' b, h.mem_symm b (mem_univ _) (mem_univ _)⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro x
    exact Subtype.ext (h.left_inv x.1 x.2 (mem_univ _))
  · intro b
    exact h.right_inv b (mem_univ _) (mem_univ _)
  · intro x
    have h1 : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (r : ℕ∞ω) g x.1 :=
      h.smooth.contMDiffAt (by simpa using U.isOpen.mem_nhds x.2)
    exact ContMDiffAt.comp x (g := g) (f := (Subtype.val : U → B)) h1
      (contMDiff_subtype_val (n := (r : ℕ∞ω)) (I := 𝓘(ℝ, Euc n)) (U := U) x)
  · intro b
    exact toOpens_smooth (h.smooth_symm.contMDiffAt (by simp)) (Eventually.of_forall fun _ => rfl)
  · intro x
    exact h.proj x.1 x.2 (mem_univ _)

theorem Triv.map {EB EM F B M : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace EB B]
    [TopologicalSpace M] [ChartedSpace EM M] {r : ℕ∞ω} {p : B → M} {s : M → B} {U V : Set B} {W : Set M}
    {Φ : M × F → B} {Ψ : B → F} (hT : Triv EB EM r p U W Φ Ψ) {g g' : B → B}
    (h : FD EB r p s U V univ g g') : Triv EB EM r p V W (fun a => g (Φ a)) (fun b => Ψ (g' b)) where
  smooth := h.smooth.comp hT.smooth fun a ha => ⟨(hT.mapsTo ha).1, mem_univ _⟩
  smooth_symm := hT.smooth_symm.comp (h.smooth_symm.mono (inter_subset_inter le_rfl (preimage_mono (subset_univ _))))
    fun b hb => ⟨h.mem_symm b hb.1 (mem_univ _), by
      rw [mem_preimage, h.proj_symm b hb.1 (mem_univ _)]; exact hb.2⟩
  mem w hw x := h.mem _ (hT.mem w hw x) (mem_univ _)
  proj w hw x := by rw [h.proj _ (hT.mem w hw x) (mem_univ _), hT.proj w hw x]
  left_inv w hw x := by rw [h.left_inv _ (hT.mem w hw x) (mem_univ _), hT.left_inv w hw x]
  right_inv b hb hw := by
    have h1 := hT.right_inv (g' b) (h.mem_symm b hb (mem_univ _)) (by rwa [h.proj_symm b hb (mem_univ _)])
    rw [h.proj_symm b hb (mem_univ _)] at h1
    rw [h1, h.right_inv b hb (mem_univ _)]

end final

end OMA.DB

open OMA.S_mo_251228 OMA.DB in
theorem OMA.solution : type_of% @OMA.S_mo_251228.main := by
  intro n k _ r hr B M _ _ _ _ _ _ _ _ _ _ ι p U hι _ hps hsub hU0 hUm hUu hbun _
  have hp : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc k) (r : ℕ∞ω) p := hsub.contMDiff
  have hs : ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) (r : ℕ∞ω) ι := hι.contMDiff
  have hsU : ∀ i m, ι m ∈ U i := fun i m => hUm (Nat.zero_le i) (hU0 ⟨m, rfl⟩)
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (Euc n) B
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc k) M
  have htr := fun i m => triv_of_bundle (hsU i) hps hp.continuous (hbun i) m
  have hG := fun i => inclusion_diffeo (F := Euc (n - k)) hr (U 0).isOpen (U i).isOpen
    (hUm (Nat.zero_le i)) hp hs (hsU 0) hps (htr 0) (htr i)
  choose g g' hg using hG
  have hB : ∀ m : M, ∃ W, IsOpen W ∧ m ∈ W ∧ ∃ (Φ : M × Euc (n - k) → B) (Ψ : B → Euc (n - k)),
      Triv (Euc n) (Euc k) (r : ℕ∞ω) p univ W Φ Ψ := by
    intro m
    obtain ⟨W, hW, hm, Φ₁, Ψ₁, hT₁⟩ := htr 0 m
    obtain ⟨Φ, Ψ, hT, hz⟩ := hT₁.recenter (U 0).isOpen hW hp hs (hsU 0) hps
    obtain ⟨C, hC, hCW, hCc⟩ := local_compact_nhds (hW.mem_nhds hm)
    refine ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.2 hC, ?_⟩
    refine union_triv (U := fun i => (U i : Set B)) hp (fun i => (U i).isOpen) (fun i j h => hUm h) hUu hW
      (fun i => hT.map (hg i)) (Φ₀ := Φ) ?_ hCc hCW
    intro i w hw
    have hc : ContinuousAt Φ (w, 0) := hT.smooth.continuousOn.continuousAt
      ((hW.prod isOpen_univ).mem_nhds ⟨hw, mem_univ _⟩)
    apply hc.eventually (p := fun b => g i b = b)
    rw [hT.zero (hsU 0) hps hz hw]
    exact (hg i).germ w (mem_univ _)
  refine ⟨bundle_of_triv hp hB, fun i => ?_⟩
  obtain ⟨h, h', hh⟩ := inclusion_diffeo (F := Euc (n - k)) hr (U i).isOpen isOpen_univ
    (subset_univ _) hp hs (hsU i) hps (htr i) hB
  exact diffeo_of_FD hh

