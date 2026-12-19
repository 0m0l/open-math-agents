import OMAStatements.S_mo_98449
import Mathlib

open Set
open scoped Topology

namespace OMA.S_mo_98449

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private abbrev restrictDual (W : Submodule 𝕜 Y) :
    StrongDual 𝕜 Y →ₗ[𝕜] Module.Dual 𝕜 W :=
  W.dualRestrict.comp (ContinuousLinearMap.coeLM 𝕜)

/-- A finite-dimensional space of functionals can be normed using finitely many test vectors. -/
private lemma finite_tests (T : X →L[𝕜] Y) (F : Submodule 𝕜 (StrongDual 𝕜 Y))
    [FiniteDimensional 𝕜 F] {c : ℝ} (hc : 0 < c)
    (hF : ∀ f ∈ F, c * ‖f‖ ≤ ‖f.comp T‖) :
    ∃ (W : Submodule 𝕜 Y), FiniteDimensional 𝕜 W ∧
      ∀ f ∈ F, ∀ g, restrictDual W f = restrictDual W g → c * ‖f‖ ≤ 2 * ‖g.comp T‖ := by
  classical
  let I := {x : X // ‖x‖ = 1}
  let U (x : I) : Set F := {f | c / 2 < ‖(f : StrongDual 𝕜 Y) (T x)‖}
  have hU (x : I) : IsOpen (U x) := by
    apply isOpen_lt continuous_const
    exact ((ContinuousLinearMap.apply 𝕜 𝕜 (T x)).continuous.comp continuous_subtype_val).norm
  have hcover : Metric.sphere (0 : F) 1 ⊆ ⋃ x, U x := by
    intro f hf
    have hu : ‖(f : StrongDual 𝕜 Y)‖ = 1 := mem_sphere_zero_iff_norm.mp hf
    simp only [mem_iUnion, U, mem_ofPred_eq]
    by_contra! h
    have h' : ‖(f : StrongDual 𝕜 Y).comp T‖ ≤ c / 2 :=
      ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => h ⟨x, hx⟩
    have := hF f f.property
    rw [hu, mul_one] at this
    linarith
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : F) 1).elim_finite_subcover U hU hcover
  let W := Submodule.span 𝕜 ((fun x : I => T x) '' (s : Set I))
  refine ⟨W, FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image _), ?_⟩
  intro f hf g heq
  by_cases hf0 : f = 0
  · simp [hf0, norm_nonneg]
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  let a : 𝕜 := (‖f‖⁻¹ : ℝ)
  let u : F := a • (⟨f, hf⟩ : F)
  have hu : u ∈ Metric.sphere (0 : F) 1 := by
    change dist (a • f) (0 : StrongDual 𝕜 Y) = 1
    rw [dist_zero_right, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hfn.ne']
  obtain ⟨x, hx, hux⟩ := by simpa only [mem_iUnion] using hs hu
  have hmem : T x ∈ W := Submodule.subset_span (mem_image_of_mem _ hx)
  have hfg : f (T x) = g (T x) :=
    congrArg (fun p : Module.Dual 𝕜 W => p ⟨T x, hmem⟩) heq
  have hn : c * ‖f‖ ≤ 2 * ‖f (T x)‖ := by
    change c / 2 < ‖(a • f) (T x)‖ at hux
    rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (by positivity), ← div_eq_inv_mul, lt_div_iff₀ hfn] at hux
    linarith
  rw [hfg] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left ((g.comp T).unit_le_opNorm x x.property.le) (by norm_num))

/-- The selected functionals and the vectors used to test their norms at one stage. -/
private structure Selection (T : X →L[𝕜] Y) (E : Submodule 𝕜 (StrongDual 𝕜 Y)) (c : ℝ) where
  funcs : Submodule 𝕜 (StrongDual 𝕜 Y)
  tests : Submodule 𝕜 Y
  finite_funcs : FiniteDimensional 𝕜 funcs
  finite_tests : FiniteDimensional 𝕜 tests
  funcs_le : funcs ≤ E
  bound : ∀ f ∈ funcs, ∀ g, restrictDual tests f = restrictDual tests g →
    c * ‖f‖ ≤ 2 * ‖g.comp T‖

private lemma selection_step {T : X →L[𝕜] Y} {E : Submodule 𝕜 (StrongDual 𝕜 Y)}
    {c : ℝ} (hc : 0 < c) (hE : ¬ FiniteDimensional 𝕜 E)
    (hbound : ∀ f ∈ E, c * ‖f‖ ≤ ‖f.comp T‖) (s : Selection T E c) (y : Y) :
    ∃ t : Selection T E c, s.funcs < t.funcs ∧ s.tests ≤ t.tests ∧ y ∈ t.tests ∧
      t.funcs ≤ s.funcs ⊔ LinearMap.ker (restrictDual s.tests) := by
  have := s.finite_funcs
  have := s.finite_tests
  let L : E →ₗ[𝕜] Module.Dual 𝕜 s.tests := (restrictDual s.tests).comp E.subtype
  have hi : ¬ Function.Injective L := fun hinj => hE (FiniteDimensional.of_injective L hinj)
  have hk : LinearMap.ker L ≠ ⊥ := by
    intro hz
    apply hi
    intro a b hab
    have hab' : a - b ∈ LinearMap.ker L := by
      change L (a - b) = 0
      exact (L.map_sub a b).trans (sub_eq_zero.mpr hab)
    rw [hz] at hab'
    exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp hab')
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp hk
  have hzero : restrictDual s.tests (f : StrongDual 𝕜 Y) = 0 := LinearMap.mem_ker.mp hf
  have hnmem : (f : StrongDual 𝕜 Y) ∉ s.funcs := by
    intro hm
    have h := s.bound f hm 0 (by simpa using hzero)
    simp only [ContinuousLinearMap.zero_comp, norm_zero, mul_zero] at h
    exact hf0 (Subtype.ext (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h hc) (norm_nonneg _))))
  let F := s.funcs ⊔ 𝕜 ∙ (f : StrongDual 𝕜 Y)
  have : FiniteDimensional 𝕜 F := by dsimp [F]; infer_instance
  have hFE : F ≤ E := sup_le s.funcs_le ((Submodule.span_singleton_le_iff_mem _ _).mpr f.property)
  obtain ⟨W, hW, htest⟩ := finite_tests T F hc (fun g hg => hbound g (hFE hg))
  have := hW
  let V := (s.tests ⊔ 𝕜 ∙ y) ⊔ W
  have hWV : W ≤ V := le_sup_right
  let t : Selection T E c :=
    { funcs := F, tests := V, finite_funcs := inferInstance
      finite_tests := by dsimp [V]; infer_instance
      funcs_le := hFE
      bound := fun g hg a ha => htest g hg a (by
        ext w
        exact congrArg (fun b : Module.Dual 𝕜 V => b ⟨w, hWV w.property⟩) ha) }
  have hy : y ∈ s.tests ⊔ 𝕜 ∙ y := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  refine ⟨t, lt_of_le_not_ge le_sup_left ?_, le_sup_left.trans le_sup_left,
    Submodule.mem_sup_left hy, ?_⟩
  · exact fun h => hnmem (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  · exact sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hzero) _

set_option maxHeartbeats 600000 in
/-- A lower bound on an infinite-dimensional subspace of the dual yields the same kind
of lower bound on the annihilator of a closed subspace of infinite codimension. -/
private lemma quotient_annihilator_bound [TopologicalSpace.SeparableSpace Y]
    (T : X →L[𝕜] Y) (E : Submodule 𝕜 (StrongDual 𝕜 Y))
    (hE : ¬ FiniteDimensional 𝕜 E) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ f ∈ E, c * ‖f‖ ≤ ‖f.comp T‖) :
    ∃ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) ∧ ¬ FiniteDimensional 𝕜 (Y ⧸ Z) ∧
      ∀ g : StrongDual 𝕜 Y, (∀ y ∈ Z, g y = 0) → c * ‖g‖ ≤ 2 * ‖g.comp T‖ := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  choose next hnext using fun (s : Selection T E c) n => selection_step hc hE hbound s (d n)
  let initial : Selection T E c :=
    { funcs := ⊥, tests := ⊥, finite_funcs := inferInstance, finite_tests := inferInstance
      funcs_le := bot_le
      bound := fun f hf g _ => by
        simp [(Submodule.mem_bot 𝕜).mp hf, norm_nonneg] }
  let stages : ℕ → Selection T E c := Nat.rec initial (fun n s => next s n)
  let F (n : ℕ) := (stages n).funcs
  let W (n : ℕ) := (stages n).tests
  have hstep (n : ℕ) : F n < F (n + 1) ∧ W n ≤ W (n + 1) ∧ d n ∈ W (n + 1) ∧
      F (n + 1) ≤ F n ⊔ LinearMap.ker (restrictDual (W n)) := hnext (stages n) n
  have hF : StrictMono F := strictMono_nat_of_lt_succ fun n => (hstep n).1
  have hW : Monotone W := monotone_nat_of_le_succ fun n => (hstep n).2.1
  let S := ⨆ n, F n
  have hS : ¬ FiniteDimensional 𝕜 S := by
    intro hfinite
    have hr (n : ℕ) : n ≤ Module.finrank 𝕜 (F n) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have : FiniteDimensional 𝕜 (F (n + 1)) := (stages (n + 1)).finite_funcs
        exact (Nat.succ_le_succ ih).trans (Submodule.finrank_lt_finrank_of_lt (hstep n).1)
    have hle (n : ℕ) : Module.finrank 𝕜 (F n) ≤ Module.finrank 𝕜 S :=
      Submodule.finrank_mono (le_iSup F n)
    let N := Module.finrank 𝕜 S
    exact (Nat.not_succ_le_self N) ((hr (N + 1)).trans (hle (N + 1)))
  let A : Submodule 𝕜 (Module.Dual 𝕜 Y) := S.map (ContinuousLinearMap.coeLM 𝕜)
  let Z := A.dualCoannihilator
  have hZ (y : Y) : y ∈ Z ↔ ∀ f ∈ S, (f : StrongDual 𝕜 Y) y = 0 := by
    simp only [Z, Submodule.mem_dualCoannihilator, A, Submodule.mem_map]
    exact ⟨fun h f hf => h _ ⟨f, hf, rfl⟩, fun h _ ⟨f, hf, heq⟩ => heq ▸ h f hf⟩
  refine ⟨Z, ?_, ?_, ?_⟩
  · have hset : (Z : Set Y) = ⋂ f : S, {y : Y | (f : StrongDual 𝕜 Y) y = 0} := by
      ext y
      simp only [mem_iInter, mem_ofPred_eq, SetLike.mem_coe, hZ, Subtype.forall]
    rw [hset]
    exact isClosed_iInter fun f => isClosed_eq (f : StrongDual 𝕜 Y).continuous continuous_const
  · intro hfinite
    have hA := (Subspace.finiteDimensional_quot_dualCoannihilator_iff (W := A)).mp hfinite
    apply hS
    exact FiniteDimensional.of_injective ((ContinuousLinearMap.coeLM 𝕜).submoduleMap S)
      (fun a b hab => Subtype.ext (ContinuousLinearMap.ext fun y =>
        congrArg (fun p : A => (p : Module.Dual 𝕜 Y) y) hab))
  · intro g hg
    apply (le_div_iff₀' hc).mp
    apply g.opNorm_le_bound (by positivity)
    intro y
    refine hd.induction_on y (isClosed_le g.continuous.norm (continuous_const.mul continuous_norm))
      (fun n => ?_)
    let m := n + 1
    let B := (F m).map (restrictDual (W m))
    have hmap : S.map (restrictDual (W m)) ≤ B := by
      rw [Submodule.map_iSup]
      apply iSup_le
      intro k
      rcases le_total k m with h | h
      · exact Submodule.map_mono (hF.monotone h)
      · induction k, h using Nat.le_induction with
        | base => exact le_rfl
        | succ k h ih =>
          have hker : LinearMap.ker (restrictDual (W k)) ≤
              LinearMap.ker (restrictDual (W m)) := by
            intro a ha
            apply LinearMap.mem_ker.mpr
            ext w
            exact congrArg (fun p : Module.Dual 𝕜 (W k) => p ⟨w, hW h w.property⟩)
              (LinearMap.mem_ker.mp ha)
          have hker_map := LinearMap.le_ker_iff_map.mp hker
          exact (Submodule.map_mono (hstep k).2.2.2).trans (by
            rwa [Submodule.map_sup, hker_map, sup_bot_eq])
    have hBg : restrictDual (W m) g ∈ B := by
      have : FiniteDimensional 𝕜 (F m) := (stages m).finite_funcs
      have : FiniteDimensional 𝕜 B := by dsimp [B]; infer_instance
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := B)]
      apply (Submodule.mem_dualAnnihilator (W := B.dualCoannihilator) _).mpr
      intro w hw
      exact hg w ((hZ w).2 (by
        intro f hf
        exact (Submodule.mem_dualCoannihilator w).mp hw _
          (hmap (Submodule.mem_map_of_mem (f := restrictDual (W m)) hf))))
    obtain ⟨f, hf, hfg⟩ := Submodule.mem_map.mp hBg
    have hfnorm := (stages m).bound f hf g hfg
    have hfd : f (d n) = g (d n) :=
      congrArg (fun p : Module.Dual 𝕜 (W m) => p ⟨d n, (hstep n).2.2.1⟩) hfg
    rw [← hfd]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀' hc).2 hfnorm) (norm_nonneg _))

/-- A lower bound on the adjoint forces the closure of the image of the unit ball
to contain a ball. -/
private lemma closedBall_subset_closure_image (L : X →L[𝕜] Y)
    {δ : ℝ} (hL : ∀ g : StrongDual 𝕜 Y, δ * ‖g‖ ≤ ‖g.comp L‖) :
    Metric.closedBall (0 : Y) δ ⊆ closure (L '' Metric.closedBall (0 : X) 1) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  have hc : Convex ℝ (closure (L '' Metric.closedBall (0 : X) 1)) :=
    ((convex_closedBall (0 : X) 1).linear_image (L.restrictScalars ℝ).toLinearMap).closure
  intro y hy
  by_contra hyC
  obtain ⟨g, u, hu, huy⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hc isClosed_closure hyC
  have hunit (x : X) (hx : ‖x‖ ≤ 1) : RCLike.re (g (L x)) < u :=
    hu _ (subset_closure (mem_image_of_mem L (by simpa [Metric.mem_closedBall, dist_zero_right])))
  have hu0 : 0 ≤ u := (by simpa using hunit 0 (by simp) : 0 < u).le
  have hg : ‖g.comp L‖ ≤ u := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hu0
    intro x hx
    let v := g (L x)
    change ‖v‖ ≤ u
    by_cases hv : v = 0
    · simpa [hv] using hu0
    let a : 𝕜 := (‖v‖ : 𝕜) / v
    have ha : ‖a‖ = 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v),
        div_self (norm_pos_iff.mpr hv).ne']
    have h := hunit (a • x) (by simp [norm_smul, ha, hx])
    rw [map_smul, map_smul, smul_eq_mul] at h
    change RCLike.re (a * v) < u at h
    dsimp [a] at h
    rw [div_mul_cancel₀ _ hv, RCLike.ofReal_re] at h
    exact h.le
  have hy' : ‖y‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hgy : RCLike.re (g y) ≤ u := calc
    RCLike.re (g y) ≤ ‖g y‖ := RCLike.re_le_norm _
    _ ≤ ‖g‖ * ‖y‖ := g.le_opNorm y
    _ ≤ ‖g‖ * δ := mul_le_mul_of_nonneg_left hy' (norm_nonneg g)
    _ = δ * ‖g‖ := mul_comm _ _
    _ ≤ ‖g.comp L‖ := hL g
    _ ≤ u := hg
  exact (not_lt_of_ge hgy) huy

private lemma approx_preimage (L : X →L[𝕜] Y) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.closedBall (0 : Y) δ ⊆ closure (L '' Metric.closedBall (0 : X) 1))
    (y : Y) : ∃ x : X, ‖x‖ ≤ ‖y‖ / δ ∧ ‖y - L x‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy], by simp [hy]⟩
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let r : ℝ := ‖y‖ / δ
  have hr : 0 < r := div_pos hyn hδ
  let a : 𝕜 := (r : 𝕜)
  have ha : ‖a‖ = r := by rw [RCLike.norm_ofReal, abs_of_pos hr]
  have ha0 : a ≠ 0 := by
    intro h
    exact hr.ne' (by simpa [h] using ha.symm)
  let z := a⁻¹ • y
  have hz : z ∈ Metric.closedBall (0 : Y) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, ha,
      ← div_eq_inv_mul, div_le_iff₀ hr]
    rw [mul_comm δ r]
    exact (div_mul_cancel₀ _ hδ.ne').symm.le
  obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hball hz) (δ / 2) (by positivity)
  have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  refine ⟨a • x, ?_, ?_⟩
  · rw [norm_smul, ha]
    exact mul_le_of_le_one_right hr.le hx'
  have hscale : a • z = y := smul_inv_smul₀ ha0 y
  calc
    ‖y - L (a • x)‖ = r * ‖z - L x‖ := by
      rw [map_smul, ← hscale, ← smul_sub, norm_smul, ha]
    _ ≤ r * (δ / 2) := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hdist.le) hr.le
    _ = (1 / 2 : ℝ) * ‖y‖ := by dsimp [r]; field_simp

/-- Successively approximating the residuals gives a summable series of preimages. -/
private lemma surjective_of_approx_preimages [CompleteSpace X] (L : X →L[𝕜] Y)
    {δ : ℝ} (hδ : 0 < δ)
    (happ : ∀ y : Y, ∃ x : X, ‖x‖ ≤ ‖y‖ / δ ∧ ‖y - L x‖ ≤ (1 / 2 : ℝ) * ‖y‖) :
    Function.Surjective L := by
  classical
  choose pre hpre herr using happ
  intro y
  let r : ℕ → Y := Nat.rec y (fun _ z => z - L (pre z))
  have hr (n : ℕ) : ‖r n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      change ‖r n - L (pre (r n))‖ ≤ _
      refine (herr _).trans ?_
      calc
        (1 / 2 : ℝ) * ‖r n‖ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖y‖) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ']; ring
  have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (‖y‖ / δ)) :=
    (summable_geometric_of_norm_lt_one hhalf).mul_right _
  have hsum : Summable (fun n => pre (r n)) := .of_norm_bounded hs fun n =>
    (hpre _).trans (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hr n) hδ.le)
  refine ⟨∑' n, pre (r n), ?_⟩
  have ht : Filter.Tendsto (fun n => L (∑ i ∈ Finset.range n, pre (r i))) Filter.atTop
      (𝓝 (L (∑' n, pre (r n)))) :=
    (L.continuous.tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have htel (n : ℕ) : L (∑ i ∈ Finset.range n, pre (r i)) = y - r n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih]
      change y - r n + L (pre (r n)) = y - (r n - L (pre (r n)))
      abel
  have hlimr : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg (r n)) hr
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hhalf).mul_const ‖y‖
  have hlim : Filter.Tendsto (fun n => y - r n) Filter.atTop (𝓝 y) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlimr
  exact tendsto_nhds_unique ht (hlim.congr fun n => (htel n).symm)

end OMA.S_mo_98449

open OMA.S_mo_98449

theorem OMA.solution : type_of% @OMA.S_mo_98449.main := by
  classical
  intro 𝕜 _ X Y _ _ _ _ _ _ _ _ _ _ T hT E _ hE
  rintro ⟨c, hc, hbound⟩
  obtain ⟨Z, hZ, hZinf, hZbound⟩ :=
    quotient_annihilator_bound T E hE hc (fun f hf => hbound ⟨f, hf⟩)
  have := hZ
  let L : X →L[𝕜] Y ⧸ Z := Z.mkQL.comp T
  apply hT Z hZ hZinf
  apply surjective_of_approx_preimages L (δ := c / 4) (by positivity)
  apply approx_preimage L (by positivity)
  apply closedBall_subset_closure_image L
  intro g
  let f : StrongDual 𝕜 Y := g.comp Z.mkQL
  have hf : ∀ y ∈ Z, f y = 0 := by
    intro y hy
    change g (Z.mkQ y) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Z).mpr hy, map_zero]
  have hnorm : ‖g‖ ≤ 2 * ‖f‖ := by
    apply g.opNorm_le_of_unit_norm (by positivity)
    intro z hz
    obtain ⟨y, hy, hny⟩ := Submodule.Quotient.norm_mk_lt z (ε := 1) (by norm_num)
    have heq : f y = g z := congrArg g hy
    rw [← heq]
    calc
      ‖f y‖ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
      _ ≤ 2 * ‖f‖ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg f)
  have hb : c * ‖f‖ ≤ 2 * ‖g.comp L‖ := hZbound f hf
  have h := mul_le_mul_of_nonneg_left hnorm hc.le
  linarith
