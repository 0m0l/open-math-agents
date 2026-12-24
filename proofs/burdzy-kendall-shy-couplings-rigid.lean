import OMAStatements.S_burdzy_kendall_shy_couplings_rigid
import Mathlib

/-!
Problem: https://lefttosolve.com/p/burdzy-kendall-shy-couplings-rigid
Upstream: https://sites.math.washington.edu/~burdzy/open_mathjax.php
Credit: @agi2029

The statement is false. We give a bounded connected open set `Dm` in `ℝ³` with a shy coupling of reflected
Brownian motions in which no reflected pair that is shy can satisfy `Y t = f (X t)` for all `t`.

`Dm` is the product of the square annulus `(-4,4) × (-1,1) \ [-2,2] × [-1/2,1/2]` with `(-1,1)`, from which the
horizontal slit `[-7/2,-5/2] × [-1/2,1/2] × {0}` is removed. A written counterexample of another shape (two
prisms of different heights over a square annulus) was noted earlier by @pmaster.

Scope: the boundary of `Dm` is not smooth (the slit is a two-sided wall), which the statement allows.

* **Existence of reflected motion.** For any bounded open set, the operators `l (l - Δ/2)⁻¹` with Neumann
  conditions define stationary chains. Davies' method bounds their fourth moments, and a limit along
  step sizes `1/l → 0` has a continuous version whose occupation integrals are given by the Neumann
  resolvent (`Lim.reflected`).
* **A shy coupling.** Averaging over the height and turning the annulus by a half turn commutes with the
  Neumann resolvent, since functions that do not depend on the height do not see the slit (`Jo_sy`). So
  the horizontal part `U` of the motion has the same law as `-U`. Gluing two copies along `U` and `-U`
  gives a pair at distance at least `1` for all time (`Dm_shy`).
* **No function.** If `Y = f(X)` for a shy pair, then `f` preserves volume (`Rg.mp`), moves almost every
  point by at least `ε` (`Rg.sep`), and composition with `f` commutes with the resolvent (`Rg.star`). So
  it preserves the energy and does not increase gradients (`Rg.energy`), and `f` is `1`-Lipschitz on balls
  (`Rg.one_lip`). The unit ball about `p0 = (3,0,0)` then fills a unit ball in the closure of `Dm`, whose
  centre must be `p0` or `-p0` (`centre`). The first is excluded because `f` has no almost fixed points. In
  the second case a bump function cut off at the slit is smooth on `Dm`, so `f` sends a small ball to
  one side of the slit, which contradicts preservation of volume (`no_rigid`).
-/

/-! ## Weak derivatives on a domain -/

namespace Shy
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff BigOperators
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ}

/-- Smooth test functions with compact support in `D`. -/
structure Test (D : Set (E d)) (φ : E d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  cpt : HasCompactSupport φ
  sub : tsupport φ ⊆ D

/-- Partial derivative. -/
noncomputable def dv (i : Fin d) (φ : E d → ℝ) (x : E d) : ℝ := fderiv ℝ φ x (EuclideanSpace.single i 1)

noncomputable abbrev m (D : Set (E d)) : Measure (E d) := volume.restrict D
noncomputable abbrev L (D : Set (E d)) := Lp ℝ 2 (m D)

lemma grad_iff {D : Set (E d)} {v : E d → ℝ} {a : Fin d → E d → ℝ} : SobolevGrad D v a ↔
    MemLp v 2 (m D) ∧ ∀ i, MemLp (a i) 2 (m D) ∧ ∀ φ, Test D φ →
      (∫ x in D, v x * dv i φ x) = -(∫ x in D, a i x * φ x) :=
  ⟨fun h => ⟨h.1, fun i => ⟨(h.2 i).1, fun φ t => (h.2 i).2 φ t.1 t.2 t.3⟩⟩,
   fun h => ⟨h.1, fun i => ⟨(h.2 i).1, fun φ t1 t2 t3 => (h.2 i).2 φ ⟨t1, t2, t3⟩⟩⟩⟩

variable {D : Set (E d)}

lemma Test.dv {φ : E d → ℝ} (h : Test D φ) (i : Fin d) : Test D (dv i φ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · exact (h.cpt.fderiv ℝ).comp_left (g := fun T : E d →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) rfl
  · refine (closure_mono fun x hx => ?_).trans ((tsupport_fderiv_subset ℝ).trans h.sub)
    simp only [Function.mem_support, Shy.dv] at hx ⊢
    intro h0; rw [h0] at hx; simp at hx

lemma Test.bdd {φ : E d → ℝ} (h : Test D φ) : ∃ C, 0 ≤ C ∧ ∀ x, |φ x| ≤ C := by
  obtain ⟨C, hC⟩ := h.cpt.exists_bound_of_continuous h.smooth.continuous
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The class of a function in `L²(D)`; zero if the function is not square integrable. -/
noncomputable def tl (D : Set (E d)) (g : E d → ℝ) : L D := by
  classical exact if h : MemLp g 2 (m D) then h.toLp g else 0

lemma tl_ae {g : E d → ℝ} (h : MemLp g 2 (m D)) : tl D g =ᵐ[m D] g := by
  rw [tl, dif_pos h]; exact h.coeFn_toLp

lemma tl_coe (f : L D) : tl D f = f := by
  rw [tl, dif_pos (Lp.memLp f)]; exact Lp.toLp_coeFn f _

lemma tl_congr {f g : E d → ℝ} (h : f =ᵐ[m D] g) : tl D f = tl D g := by
  by_cases hf : MemLp f 2 (m D)
  · rw [tl, tl, dif_pos hf, dif_pos (hf.ae_eq h)]; exact (MemLp.toLp_eq_toLp_iff _ _).2 h
  · rw [tl, tl, dif_neg hf, dif_neg fun hg => hf (hg.ae_eq h.symm)]

lemma inner_tl {g : E d → ℝ} (h : MemLp g 2 (m D)) (f : L D) : inner ℝ (tl D g) f = ∫ x in D, g x * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tl_ae h] with x hx
  simp [hx, mul_comm]

lemma inner_L (f g : L D) : inner ℝ f g = ∫ x in D, f x * g x := by
  rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])

variable [IsFiniteMeasure (m D)]

lemma memLp_bdd {g : E d → ℝ} (hg : AEStronglyMeasurable g (m D)) {C : ℝ} (hC : ∀ᵐ x ∂(m D), |g x| ≤ C) {p : ℝ≥0∞} :
    MemLp g p (m D) := MemLp.of_bound hg C hC

lemma Test.memLp {φ : E d → ℝ} (h : Test D φ) {p : ℝ≥0∞} : MemLp φ p (m D) := by
  obtain ⟨C, -, hC⟩ := h.bdd
  exact memLp_bdd h.smooth.continuous.aestronglyMeasurable (.of_forall hC)

/-- Pairs (function, scaled gradient). -/
abbrev Amb (D : Set (E d)) := PiLp 2 fun _ : Option (Fin d) => L D

/-- `H¹(D)`; the gradient is divided by `√2`, so that the inner product is `⟨u,v⟩ + ½ ⟨∇u,∇v⟩`. -/
noncomputable def H1 (D : Set (E d)) [IsFiniteMeasure (m D)] : Submodule ℝ (Amb D) where
  carrier := {w | ∀ i φ, Test D φ → inner ℝ (tl D (dv i φ)) (w none) + √2 * inner ℝ (tl D φ) (w (some i)) = 0}
  zero_mem' := by intro i φ _; simp
  add_mem' := by
    intro a b ha hb i φ t
    have := ha i φ t; have := hb i φ t
    simp only [PiLp.add_apply, inner_add_right]; linarith
  smul_mem' := by
    intro c a ha i φ t
    have := ha i φ t
    simp only [PiLp.smul_apply, inner_smul_right]
    linear_combination c * this

lemma isClosed_H1 : IsClosed (H1 D : Set (Amb D)) := by
  have : (H1 D : Set (Amb D)) = ⋂ (i : Fin d) (φ : E d → ℝ) (_ : Test D φ),
      {w | inner ℝ (tl D (dv i φ)) (w none) + √2 * inner ℝ (tl D φ) (w (some i)) = 0} := by
    ext w; simp [H1]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun φ => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  fun_prop

instance : CompleteSpace (H1 D) := isClosed_H1.completeSpace_coe

noncomputable def iot (D : Set (E d)) [IsFiniteMeasure (m D)] : H1 D →L[ℝ] L D :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option (Fin d) => L D) none).comp (H1 D).subtypeL

lemma iot_apply (v : H1 D) : iot D v = (v : Amb D) none := rfl

/-- The gradient components of an element of `H¹(D)`. -/
noncomputable def gr (v : H1 D) (i : Fin d) : L D := √2 • (v : Amb D) (some i)

lemma sob (v : H1 D) : SobolevGrad D (iot D v) (fun i => gr v i) := by
  refine grad_iff.2 ⟨Lp.memLp _, fun i => ⟨Lp.memLp _, fun φ t => ?_⟩⟩
  have := v.2 i φ t
  rw [inner_tl (t.dv i).memLp, inner_tl t.memLp] at this
  have e : ∫ x in D, gr v i x * φ x = √2 * ∫ x in D, φ x * (v : Amb D) (some i) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (√2) ((v : Amb D) (some i))] with x hx
    rw [gr, hx]; simp; ring
  rw [e, iot_apply, ← eq_neg_of_add_eq_zero_left this]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

lemma exists_H1 {v : E d → ℝ} {a : Fin d → E d → ℝ} (h : SobolevGrad D v a) :
    ∃ w : H1 D, iot D w = tl D v ∧ ∀ i, gr w i = tl D (a i) := by
  have h := grad_iff.1 h
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : √2 ≠ 0 := by positivity
  refine ⟨⟨WithLp.toLp 2 fun o => o.elim (tl D v) fun i => (√2)⁻¹ • tl D (a i), ?_⟩, rfl, fun i => ?_⟩
  · intro i φ t
    have := (h.2 i).2 φ t
    simp only [Option.elim_none, Option.elim_some, inner_smul_right]
    rw [inner_tl (t.dv i).memLp, inner_tl t.memLp]
    have e1 : ∫ x in D, dv i φ x * tl D v x = ∫ x in D, v x * dv i φ x :=
      integral_congr_ae (by filter_upwards [tl_ae h.1] with x hx; rw [hx, mul_comm])
    have e2 : ∫ x in D, φ x * tl D (a i) x = ∫ x in D, a i x * φ x :=
      integral_congr_ae (by filter_upwards [tl_ae (h.2 i).1] with x hx; rw [hx, mul_comm])
    rw [e1, e2, this]; field_simp; ring
  · simp [gr, smul_smul, s0]

lemma inner_H1 (u v : H1 D) : inner ℝ u v = inner ℝ (iot D u) (iot D v) +
    (1 / 2 : ℝ) * ∑ i, inner ℝ (gr u i) (gr v i) := by
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  change inner ℝ (u : Amb D) (v : Amb D) = _
  rw [PiLp.inner_apply, Fintype.sum_option, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gr, inner_smul_left, inner_smul_right, ← mul_assoc, conj_trivial]
  rw [mul_assoc (1/2:ℝ), s2]; simp

/-- Weak gradients are unique. -/
lemma grad_unique (hD : IsOpen D) {f g : L D}
    (h : ∀ φ, Test D φ → ∫ x in D, f x * φ x = ∫ x in D, g x * φ x) : f = g := by
  have hi : ∀ f : L D, IntegrableOn f D := fun f => (Lp.memLp f).integrable (by norm_num)
  refine Lp.ext ?_
  have := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := fun x => f x - g x)
    (((hi f).sub (hi g)).locallyIntegrableOn) fun φ h1 h2 h3 => by
      have t : Test D φ := ⟨h1, h2, h3⟩
      obtain ⟨C, -, hC⟩ := t.bdd
      have i1 : ∀ f : L D, Integrable (fun x => f x * φ x) (m D) := fun f =>
        (hi f).mul_bdd (c := C) h1.continuous.aestronglyMeasurable (.of_forall hC)
      have : ∫ x in D, (f x * φ x - g x * φ x) = 0 := by rw [integral_sub (i1 f) (i1 g), h φ t, sub_self]
      rw [← this, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
      · exact integral_congr_ae (.of_forall fun x => by simp; ring)
      · intro x hx
        have : φ x = 0 := by
          by_contra h0; exact hx (h3 (subset_tsupport _ h0))
        simp [this]
  filter_upwards [(ae_restrict_iff' hD.measurableSet).2 this] with x hx
  linarith

lemma iot_inj (hD : IsOpen D) : Function.Injective (iot D) := by
  intro u v h
  apply Subtype.ext
  ext1 o
  cases o with
  | none => exact h
  | some i =>
    have : gr u i = gr v i := grad_unique hD fun φ t => by
      have h1 := ((grad_iff.1 (sob u)).2 i).2 φ t
      have h2 := ((grad_iff.1 (sob v)).2 i).2 φ t
      rw [h] at h1; linarith
    exact smul_right_injective _ (by positivity : √2 ≠ 0) this

end Shy

/-! ## Smoothing -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators Convolution
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ}

noncomputable def bmp (d n : ℕ) : ContDiffBump (0 : E d) where
  rIn := 1 / (2 * (n + 1))
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]]

noncomputable def ps (d n : ℕ) (x : E d) : ℝ := (bmp d n).normed volume x

lemma ps_nonneg (n : ℕ) (x : E d) : 0 ≤ ps d n x := (bmp d n).nonneg_normed x
lemma ps_smooth (n : ℕ) : ContDiff ℝ ∞ (ps d n) := (bmp d n).contDiff_normed
lemma ps_cpt (n : ℕ) : HasCompactSupport (ps d n) := (bmp d n).hasCompactSupport_normed
lemma ps_tsupport (n : ℕ) : tsupport (ps d n) = closedBall 0 (1 / (n + 1)) := (bmp d n).tsupport_normed_eq
lemma ps_int (n : ℕ) : ∫ x, ps d n x = 1 := (bmp d n).integral_normed
lemma ps_integrable (n : ℕ) : Integrable (ps d n) := (bmp d n).integrable_normed
lemma ps_int' (n : ℕ) (x : E d) : ∫ y, ps d n (x - y) = 1 := by
  rw [integral_sub_left_eq_self (ps d n) volume x, ps_int]

/-- Mollification. -/
noncomputable def mol (n : ℕ) (g : E d → ℝ) (x : E d) : ℝ := ∫ y, ps d n (x - y) * g y

lemma mol_conv (n : ℕ) (g : E d → ℝ) : mol n g = (ps d n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  ext x; rw [convolution_eq_swap]; simp [mol]

lemma mol_ae {g : E d → ℝ} (hg : LocallyIntegrable g) :
    ∀ᵐ x, Tendsto (fun n => mol n g x) atTop (𝓝 (g x)) := by
  have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure (E d)))
    (φ := fun n => bmp d n) (l := atTop) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat
    (.of_forall fun n => by simp only [bmp]; field_simp; exact le_refl _) hg
  filter_upwards [this] with x hx
  simp only [mol_conv]; exact hx

lemma ps_mul_int {g : E d → ℝ} (hg : Integrable g) (n : ℕ) (x : E d) : Integrable fun y => ps d n (x - y) * g y := by
  obtain ⟨C, hC⟩ := (ps_cpt (d := d) n).exists_bound_of_continuous (ps_smooth n).continuous
  exact hg.bdd_mul (c := C) (((ps_smooth n).continuous.comp (by fun_prop)).aestronglyMeasurable) (.of_forall fun y => hC _)

lemma mol_smooth (n : ℕ) {g : E d → ℝ} (hg : LocallyIntegrable g) : ContDiff ℝ ∞ (mol n g) := by
  rw [mol_conv]
  exact (ps_cpt n).contDiff_convolution_left _ (ps_smooth n) hg

lemma mol_fderiv (n : ℕ) {g : E d → ℝ} (hg : LocallyIntegrable g) (x : E d) (i : Fin d) :
    dv i (mol n g) x = ∫ y, dv i (ps d n) (x - y) * g y := by
  have h1 := (ps_cpt (d := d) n).hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (ps_smooth n |>.of_le (by simp)) hg x
  rw [dv, mol_conv, h1.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply]
  · simp [ContinuousLinearMap.precompL_apply, dv]
  · have := ((ps_cpt (d := d) n).fderiv ℝ).convolutionExists_left
      (ContinuousLinearMap.precompL (E d) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      ((ps_smooth (d := d) n).continuous_fderiv (by simp)) hg x
    exact this.integrable_swap

lemma mol_l1 {g : E d → ℝ} (hg : Integrable g) (n : ℕ) :
    Integrable (mol n g) ∧ ∫ x, |mol n g x| ≤ ∫ x, |g x| := by
  have hF : Integrable (fun p : E d × E d => ps d n (p.1 - p.2) * g p.2) (volume.prod volume) := by
    have := (ps_integrable (d := d) n).mul_prod hg
    have e := (measurePreserving_sub_prod (volume : Measure (E d)) (volume : Measure (E d)))
    exact (e.integrable_comp (g := fun p : E d × E d => ps d n p.1 * g p.2) this.aestronglyMeasurable).2 this
  refine ⟨hF.integral_prod_left, ?_⟩
  calc ∫ x, |mol n g x| ≤ ∫ x, ∫ y, ps d n (x - y) * |g y| := by
        refine integral_mono hF.integral_prod_left.abs ?_ fun x => ?_
        · have := hF.abs.integral_prod_left
          refine this.congr (.of_forall fun x => ?_)
          exact integral_congr_ae (.of_forall fun y => by simp [abs_mul, abs_of_nonneg (ps_nonneg n _)])
        · refine (abs_integral_le_integral_abs).trans_eq ?_
          exact integral_congr_ae (.of_forall fun y => by simp [abs_mul, abs_of_nonneg (ps_nonneg n _)])
    _ = ∫ y, ∫ x, ps d n (x - y) * |g y| := by
        apply integral_integral_swap
        refine hF.abs.congr (.of_forall fun p => ?_)
        simp [abs_mul, abs_of_nonneg (ps_nonneg n _), Function.uncurry]
    _ = ∫ y, |g y| := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only
        rw [integral_mul_const, integral_sub_right_eq_self (ps d n) y, ps_int, one_mul]

lemma mol_bound {g : E d → ℝ} {C : ℝ} (hg : Integrable g) (h : ∀ x, |g x| ≤ C) (n : ℕ) (x : E d) : |mol n g x| ≤ C := by
  calc |mol n g x| ≤ ∫ y, ps d n (x - y) * C := by
        refine (abs_integral_le_integral_abs).trans (integral_mono (ps_mul_int hg n x).abs ?_ fun y => ?_)
        · exact ((ps_integrable n).comp_sub_left x).mul_const C
        · simp only [abs_mul, abs_of_nonneg (ps_nonneg n _)]
          exact mul_le_mul_of_nonneg_left (h y) (ps_nonneg n _)
    _ = C := by rw [integral_mul_const, ps_int', one_mul]

lemma mol_cc {g : E d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, |mol n g x - g x|) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  have hi := hg.integrable_of_hasCompactSupport hc (μ := volume)
  have hK : IsCompact (cthickening 1 (tsupport g)) := hc.isCompact.cthickening
  have h0 : ∀ n : ℕ, ∀ x ∉ cthickening 1 (tsupport g), mol n g x = 0 := by
    intro n x hx
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    by_cases hy : g y = 0
    · simp [hy]
    · have : ps d n (x - y) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [ps_tsupport, mem_closedBall_zero_iff]
        intro h
        apply hx
        refine mem_cthickening_of_dist_le x y 1 _ (subset_tsupport _ hy) ?_
        rw [dist_eq_norm]
        refine h.trans ((div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]))
      simp [this]
  have : Tendsto (fun n => ∫ x, |mol n g x - g x|) atTop (𝓝 (∫ x : E d, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (indicator (cthickening 1 (tsupport g)) fun _ => C + C)
      (fun n => ((mol_smooth n hi.locallyIntegrable).continuous.sub hg).abs.aestronglyMeasurable) ?_ ?_ ?_
    · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
    · refine fun n => .of_forall fun x => ?_
      by_cases hx : x ∈ cthickening 1 (tsupport g)
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (mol_bound hi hC n x) (hC x))
      · have : g x = 0 := by
          by_contra h; exact hx (self_subset_cthickening _ (subset_tsupport _ h))
        simp [h0 n x hx, this, indicator_of_notMem hx]
    · filter_upwards [mol_ae hi.locallyIntegrable] with x hx
      simpa using (hx.sub_const (g x)).abs
  simpa using this

lemma mol_sub {g h : E d → ℝ} (hg : Integrable g) (hh : Integrable h) (n : ℕ) (x : E d) :
    mol n (fun y => g y - h y) x = mol n g x - mol n h x := by
  rw [mol, mol, mol, ← integral_sub (ps_mul_int hg n x) (ps_mul_int hh n x)]
  exact integral_congr_ae (.of_forall fun y => by simp; ring)

theorem mol_tendsto {g : E d → ℝ} (hg : Integrable g) :
    Tendsto (fun n => ∫ x, |mol n g x - g x|) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (integral_nonneg fun x => abs_nonneg _), fun ε hε => ?_⟩
  obtain ⟨c, hc, h1, h2, h3⟩ := hg.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  filter_upwards [(tendsto_order.1 (mol_cc h2 hc)).2 (ε / 4) (by positivity)] with n hn
  have hgc : Integrable (fun y => g y - c y) := hg.sub h3
  have ia := mol_l1 hgc n
  have hcc : Integrable (fun x => |mol n c x - c x|) := ((mol_l1 h3 n).1.sub h3).abs
  have ic := (mol_l1 h3 n)
  have e : ∀ x, |mol n g x - g x| ≤ |mol n (fun y => g y - c y) x| + |mol n c x - c x| + |g x - c x| := by
    intro x
    rw [mol_sub hg h3]
    calc |mol n g x - g x| = |(mol n g x - mol n c x) + (mol n c x - c x) - (g x - c x)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
  calc ∫ x, |mol n g x - g x| ≤ ∫ x, (|mol n (fun y => g y - c y) x| + |mol n c x - c x| + |g x - c x|) := by
        exact integral_mono ((mol_l1 hg n).1.sub hg).abs ((ia.1.abs.add hcc).add hgc.abs) e
    _ = (∫ x, |mol n (fun y => g y - c y) x|) + (∫ x, |mol n c x - c x|) + ∫ x, |g x - c x| := by
        have i1 : Integrable (fun x => |mol n (fun y => g y - c y) x| + |mol n c x - c x|) := ia.1.abs.add hcc
        rw [integral_add i1 hgc.abs, integral_add ia.1.abs hcc]
    _ < ε := by
        have h1' : ∫ x, |g x - c x| ≤ ε / 4 := h1
        have h2' := ia.2
        beta_reduce at h2'
        have h3' : ∫ x, |mol n c x - c x| < ε / 4 := hn
        generalize (∫ x, |g x - c x|) = r1 at *
        generalize (∫ x, |mol n (fun y => g y - c y) x|) = r2 at *
        generalize (∫ x, |mol n c x - c x|) = r3 at *
        linarith

end Shy

/-! ## The chain rule -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators Convolution
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ} {D : Set (E d)}

/-- Extension by zero. -/
noncomputable def ex (D : Set (E d)) (g : E d → ℝ) : E d → ℝ := D.indicator g

lemma ex_int [IsFiniteMeasure (m D)] (hD : IsOpen D) {g : E d → ℝ} (h : MemLp g 2 (m D)) : Integrable (ex D g) :=
  (integrable_indicator_iff hD.measurableSet).2 (h.integrable (by norm_num))

lemma ex_mul (hD : IsOpen D) (g f : E d → ℝ) : ∫ x, f x * ex D g x = ∫ x in D, f x * g x := by
  rw [← integral_indicator hD.measurableSet]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ D <;> simp [ex, hx]

/-- The function `y ↦ ps (x - y)` is a test function when the ball lies in `D`. -/
lemma ps_test (n : ℕ) {x : E d} (h : closedBall x (1 / (n + 1)) ⊆ D) : Test D fun y => ps d n (x - y) := by
  have hs : tsupport (fun y => ps d n (x - y)) ⊆ closedBall x (1 / (n + 1)) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have : x - y ∈ tsupport (ps d n) := subset_tsupport _ hy
    rw [ps_tsupport, mem_closedBall_zero_iff] at this
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact this
  exact ⟨(ps_smooth n).comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x _) ((subset_tsupport _).trans hs), hs.trans h⟩

lemma dv_flip (n : ℕ) (x y : E d) (i : Fin d) : dv i (fun y => ps d n (x - y)) y = -dv i (ps d n) (x - y) := by
  have h := ((ps_smooth (d := d) n).differentiable (by simp) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  have h' : HasFDerivAt (fun y => ps d n (x - y)) _ y := h
  rw [dv, h'.fderiv]
  simp [dv]

variable [IsFiniteMeasure (m D)]

lemma mol_grad (hD : IsOpen D) {v : E d → ℝ} {a : Fin d → E d → ℝ} (h : SobolevGrad D v a) (n : ℕ) {x : E d}
    (hx : closedBall x (1 / (n + 1)) ⊆ D) (i : Fin d) : dv i (mol n (ex D v)) x = mol n (ex D (a i)) x := by
  have h := grad_iff.1 h
  rw [mol_fderiv n (ex_int hD h.1).locallyIntegrable, mol, ex_mul hD, ex_mul hD]
  have := (h.2 i).2 _ (ps_test n hx)
  simp only [dv_flip] at this
  calc _ = -(∫ y in D, v y * -dv i (ps d n) (x - y)) := by
        rw [← integral_neg]; exact integral_congr_ae (.of_forall fun y => by simp; ring)
    _ = _ := by rw [this, neg_neg]; exact integral_congr_ae (.of_forall fun y => by simp; ring)

omit [IsFiniteMeasure (m D)] in
lemma eventually_ball (hD : IsOpen D) {K : Set (E d)} (hK : IsCompact K) (h : K ⊆ D) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, closedBall x (1 / ((n:ℝ) + 1)) ⊆ D := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_cthickening_subset_open hD h
  filter_upwards [(tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 δ hδ] with n hn x hx y hy
  exact hs (mem_cthickening_of_dist_le y x δ K hx ((mem_closedBall.1 hy).trans hn.le))

lemma l1_mul {f : ℕ → E d → ℝ} {φ : E d → ℝ} {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (hφ : Continuous φ)
    (hf : ∀ n, Integrable (f n)) (h : Tendsto (fun n => ∫ x, |f n x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * φ x) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => (∫ x, |f n x|) * C) (fun n => ?_) (by simpa using h.mul_const C)
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ((hf n).abs.mul_const C) fun x => ?_)
  · exact ((hf n).mul_bdd hφ.aestronglyMeasurable (.of_forall hC)).norm
  · simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Chain rule for weak gradients. -/
theorem chain (hD : IsOpen D) {v : E d → ℝ} {a : Fin d → E d → ℝ} (h : SobolevGrad D v a)
    {F F' : ℝ → ℝ} (hF : ∀ s, HasDerivAt F (F' s) s) (cF : Continuous F') {C : ℝ} (hC : ∀ s, |F' s| ≤ C) :
    SobolevGrad D (fun x => F (v x)) (fun i x => F' (v x) * a i x) := by
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have dF : Differentiable ℝ F := fun s => (hF s).differentiableAt
  have lip : ∀ s t, |F s - F t| ≤ C * |s - t| := fun s t => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F') (s := univ) (C := C) (x := t) (y := s)
      (fun x _ => (hF x).hasDerivWithinAt) (fun x _ => hC x) convex_univ trivial trivial
    simpa using this
  have h' := grad_iff.1 h
  have mFv : MemLp (fun x => F (v x)) 2 (m D) := by
    have h1 : MemLp (fun x => |v x|) 2 (m D) := h'.1.abs
    have h2 : MemLp (fun x => C * |v x|) 2 (m D) := h1.const_mul C
    have h3 : MemLp (fun _ : E d => |F 0|) 2 (m D) := memLp_const _
    have : MemLp (fun x => |F 0| + C * |v x|) 2 (m D) := h3.add h2
    refine this.mono' (dF.continuous.comp_aestronglyMeasurable h'.1.1) (.of_forall fun x => ?_)
    have := lip (v x) 0
    rw [sub_zero] at this
    have h2 := abs_sub_abs_le_abs_sub (F (v x)) (F 0)
    rw [Real.norm_eq_abs]; linarith
  have mG : ∀ i, MemLp (fun x => F' (v x) * a i x) 2 (m D) := fun i => by
    have h1 : MemLp (fun x => |a i x|) 2 (m D) := (h'.2 i).1.abs
    have h2 : MemLp (fun x => C * |a i x|) 2 (m D) := h1.const_mul C
    refine h2.mono' ((cF.comp_aestronglyMeasurable h'.1.1).mul (h'.2 i).1.1) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  refine grad_iff.2 ⟨mFv, fun i => ⟨mG i, fun φ t => ?_⟩⟩
  set V := ex D v
  set A := ex D (a i)
  have iV : Integrable V := ex_int hD h'.1
  have iA : Integrable A := ex_int hD (h'.2 i).1
  obtain ⟨M, hM0, hM⟩ := t.bdd
  obtain ⟨M', hM0', hM'⟩ := (t.dv i).bdd
  have cφ := t.smooth.continuous
  have cφ' := (t.dv i).smooth.continuous
  have zφ : ∀ x ∉ D, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (t.sub h)
  have zφ' : ∀ x ∉ D, dv i φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx ((t.dv i).sub h)
  -- limits of the two sides
  have L1 : Tendsto (fun n => ∫ x, (F (mol n V x) - F (V x)) * dv i φ x) atTop (𝓝 0) := by
    refine l1_mul hM' cφ' (fun n => ?_) ?_
    · refine ((((mol_l1 iV n).1.sub iV).abs).const_mul C).mono' ?_ (.of_forall fun x => lip _ _)
      exact ((dF.continuous.comp_aestronglyMeasurable (mol_l1 iV n).1.1).sub (dF.continuous.comp_aestronglyMeasurable iV.1))
    · refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (g := fun n => C * ∫ x, |mol n V x - V x|) (fun n => ?_) (by simpa using (mol_tendsto iV).const_mul C)
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) ((((mol_l1 iV n).1.sub iV).abs).const_mul C) (.of_forall fun x => lip _ _)
  have L2 : Tendsto (fun n => ∫ x, (F' (mol n V x) * (mol n A x - A x)) * φ x) atTop (𝓝 0) := by
    refine l1_mul hM cφ (fun n => ?_) ?_
    · exact ((mol_l1 iA n).1.sub iA).bdd_mul (cF.comp_aestronglyMeasurable (mol_l1 iV n).1.1) (.of_forall fun x => hC _)
    · refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (g := fun n => C * ∫ x, |mol n A x - A x|) (fun n => ?_) (by simpa using (mol_tendsto iA).const_mul C)
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) ((((mol_l1 iA n).1.sub iA).abs).const_mul C) (.of_forall fun x => ?_)
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  have L3 : Tendsto (fun n => ∫ x, F' (mol n V x) * A x * φ x) atTop (𝓝 (∫ x, F' (V x) * A x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * |A x| * M) (fun n => ?_) ((iA.abs.const_mul C).mul_const M) (fun n => .of_forall fun x => ?_) ?_
    · exact ((cF.comp_aestronglyMeasurable (mol_l1 iV n).1.1).mul iA.1).mul cφ.aestronglyMeasurable
    · simp only [norm_mul, Real.norm_eq_abs]
      have := hC (mol n V x); have := hM x
      gcongr
    · filter_upwards [mol_ae iV.locallyIntegrable] with x hx
      exact ((cF.tendsto _).comp hx |>.mul_const _).mul_const _
  -- identity for smooth approximations
  have I : ∀ᶠ n : ℕ in atTop, ∫ x, F (mol n V x) * dv i φ x = -∫ x, F' (mol n V x) * mol n A x * φ x := by
    filter_upwards [eventually_ball hD t.cpt.isCompact t.sub] with n hn
    have sU := mol_smooth n iV.locallyIntegrable
    have dU : ∀ x, HasFDerivAt (fun x => F (mol n V x)) (F' (mol n V x) • fderiv ℝ (mol n V) x) x := fun x =>
      (hF _).comp_hasFDerivAt x (sU.differentiable (by simp) x).hasFDerivAt
    have e : ∀ x, fderiv ℝ (fun x => F (mol n V x)) x (EuclideanSpace.single i 1) * φ x = F' (mol n V x) * mol n A x * φ x := by
      intro x
      rw [(dU x).fderiv]
      by_cases hx : x ∈ tsupport φ
      · have := mol_grad hD h n (hn x hx) i
        rw [← this]; rfl
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
      (f := fun x => F (mol n V x)) (g := φ) (v := EuclideanSpace.single i 1) ?_ ?_ ?_
      (fun x _ => (dU x).differentiableAt) (fun x _ => t.smooth.differentiable (by simp) x)
    · rw [show (∫ x, F (mol n V x) * dv i φ x) = ∫ x, F (mol n V x) * fderiv ℝ φ x (EuclideanSpace.single i 1) from rfl, this]
      simp only [e]
    · simp only [e]
      have : Continuous fun x => mol n A x := (mol_smooth n iA.locallyIntegrable).continuous
      exact Continuous.integrable_of_hasCompactSupport (by have := sU.continuous; fun_prop) t.cpt.mul_left
    · exact Continuous.integrable_of_hasCompactSupport ((dF.continuous.comp sU.continuous).mul cφ') (t.dv i).cpt.mul_left
    · exact Continuous.integrable_of_hasCompactSupport ((dF.continuous.comp sU.continuous).mul cφ) t.cpt.mul_left
  have iU : ∀ n, Integrable fun x => F (mol n V x) * dv i φ x := fun n =>
    Continuous.integrable_of_hasCompactSupport ((dF.continuous.comp (mol_smooth n iV.locallyIntegrable).continuous).mul cφ') (t.dv i).cpt.mul_left
  have bdM : ∀ {f : E d → ℝ}, AEStronglyMeasurable f volume → (∀ x, |f x| ≤ C) → Integrable fun x => f x * A x * φ x := fun hf hb =>
    (iA.bdd_mul hf (.of_forall hb)).mul_bdd cφ.aestronglyMeasurable (.of_forall hM)
  have iFV : Integrable fun x => F (V x) * dv i φ x := by
    refine ((iV.abs.const_mul C).mul_const M' |>.add ((cφ'.integrable_of_hasCompactSupport (t.dv i).cpt).abs.const_mul |F 0|)).mono' ((dF.continuous.comp_aestronglyMeasurable iV.1).mul cφ'.aestronglyMeasurable) (.of_forall fun x => ?_)
    have h1 := lip (V x) 0
    rw [sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (F (V x)) (F 0)
    simp only [norm_mul, Real.norm_eq_abs, Pi.add_apply]
    calc |F (V x)| * |dv i φ x| ≤ (C * |V x| + |F 0|) * |dv i φ x| := by gcongr; linarith
      _ ≤ _ := by rw [add_mul]; gcongr; exact hM' x
  have T1 : Tendsto (fun n => ∫ x, F (mol n V x) * dv i φ x) atTop (𝓝 (∫ x, F (V x) * dv i φ x)) := by
    have := L1.add_const (∫ x, F (V x) * dv i φ x)
    rw [zero_add] at this
    refine this.congr fun n => ?_
    simp only [sub_mul]
    rw [integral_sub (iU n) iFV]; ring
  have T2 : Tendsto (fun n => ∫ x, F' (mol n V x) * mol n A x * φ x) atTop (𝓝 (∫ x, F' (V x) * A x * φ x)) := by
    have := L2.add L3
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [← integral_add]
    · exact integral_congr_ae (.of_forall fun x => by simp only; ring)
    · exact (((mol_l1 iA n).1.sub iA).bdd_mul (cF.comp_aestronglyMeasurable (mol_l1 iV n).1.1) (.of_forall fun x => hC _)).mul_bdd cφ.aestronglyMeasurable (.of_forall hM)
    · exact bdM (cF.comp_aestronglyMeasurable (mol_l1 iV n).1.1) fun x => hC _
  have fin := tendsto_nhds_unique (T1.congr' I) T2.neg
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun x hx => by simp [zφ' x hx],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (f := fun x => F' (V x) * A x * φ x) fun x hx => by simp [zφ x hx]] at fin
  rw [setIntegral_congr_fun hD.measurableSet (g := fun x => F (V x) * dv i φ x) fun x hx => by simp [V, ex, hx], fin,
    setIntegral_congr_fun hD.measurableSet (g := fun x => F' (v x) * a i x * φ x) fun x hx => by simp [V, A, ex, hx]]

end Shy

/-! ## Products, constants, and Lipschitz bounds on balls -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators Convolution
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ} {D : Set (E d)}

/-- Smooth on `D`, bounded by `M` together with its first derivatives. -/
structure Sm (D : Set (E d)) (g : E d → ℝ) (M : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ g D
  bd : ∀ x ∈ D, |g x| ≤ M
  dbd : ∀ x ∈ D, ∀ i, |dv i g x| ≤ M

lemma Sm.at {g : E d → ℝ} {M : ℝ} (h : Sm D g M) (hD : IsOpen D) {x : E d} (hx : x ∈ D) : ContDiffAt ℝ ∞ g x :=
  h.smooth.contDiffAt (hD.mem_nhds hx)

lemma Sm.meas {g : E d → ℝ} {M : ℝ} (h : Sm D g M) (hD : IsOpen D) : AEStronglyMeasurable g (m D) :=
  h.smooth.continuousOn.aestronglyMeasurable hD.measurableSet

lemma Sm.dmeas {g : E d → ℝ} {M : ℝ} (h : Sm D g M) (hD : IsOpen D) (i : Fin d) : AEStronglyMeasurable (dv i g) (m D) := by
  refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) hD.measurableSet
  have := (h.at hD hx).fderiv_right (m := 0) (by simp)
  exact (this.continuousAt.clm_apply continuousAt_const).continuousWithinAt

lemma ctd_ts {f : E d → ℝ} (h : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact h x hx
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)

lemma Sm.test_mul {g : E d → ℝ} {M : ℝ} (h : Sm D g M) (hD : IsOpen D) {φ : E d → ℝ} (t : Test D φ) :
    Test D (fun x => g x * φ x) := by
  have hs : tsupport (fun x => g x * φ x) ⊆ tsupport φ := closure_mono fun x hx => by
    simp only [Function.mem_support] at hx ⊢; exact right_ne_zero_of_mul hx
  exact ⟨ctd_ts fun x hx => (h.at hD (t.sub (hs hx))).mul t.smooth.contDiffAt, t.cpt.mul_left, hs.trans t.sub⟩

lemma Sm.dv_mul {g : E d → ℝ} {M : ℝ} (h : Sm D g M) (hD : IsOpen D) {φ : E d → ℝ} {x : E d} (hφ : DifferentiableAt ℝ φ x) (hx : x ∈ D)
    (i : Fin d) : dv i (fun x => g x * φ x) x = g x * dv i φ x + φ x * dv i g x := by
  have := (h.at hD hx).differentiableAt (by simp)
  rw [dv, fderiv_fun_mul this hφ]; simp [dv]

lemma Sm.nonneg {g : E d → ℝ} {M : ℝ} (h : Sm D g M) (hx : D.Nonempty) : 0 ≤ M :=
  (abs_nonneg _).trans (h.bd _ hx.some_mem)

variable [IsFiniteMeasure (m D)]

lemma Sm.memLp {g : E d → ℝ} {M : ℝ} (h : Sm D g M) (hD : IsOpen D) {p : ℝ≥0∞} : MemLp g p (m D) :=
  memLp_bdd (h.meas hD) (ae_restrict_of_forall_mem hD.measurableSet h.bd)

omit [IsFiniteMeasure (m D)] in
lemma mul_memLp {g v : E d → ℝ} {M : ℝ} (hg : AEStronglyMeasurable g (m D)) (h : ∀ᵐ x ∂(m D), |g x| ≤ M)
    (hv : MemLp v 2 (m D)) : MemLp (fun x => g x * v x) 2 (m D) := by
  have h1 : MemLp (fun x => |v x|) 2 (m D) := hv.abs
  have h2 : MemLp (fun x => M * |v x|) 2 (m D) := h1.const_mul M
  refine h2.mono' (hg.mul hv.1) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, abs_mul]; gcongr

theorem prod_smooth (hD : IsOpen D) {g : E d → ℝ} {M : ℝ} (hg : Sm D g M) {v : E d → ℝ} {a : Fin d → E d → ℝ}
    (h : SobolevGrad D v a) : SobolevGrad D (fun x => g x * v x) (fun i x => g x * a i x + dv i g x * v x) := by
  have h := grad_iff.1 h
  have b0 := ae_restrict_of_forall_mem (μ := volume) hD.measurableSet hg.bd
  have b1 := fun i => ae_restrict_of_forall_mem (μ := volume) hD.measurableSet fun x hx => hg.dbd x hx i
  have m0 := mul_memLp (hg.meas hD) b0 h.1
  have m1 := fun i => mul_memLp (hg.meas hD) b0 (h.2 i).1
  have m2 := fun i => mul_memLp (hg.dmeas hD i) (b1 i) h.1
  refine grad_iff.2 ⟨m0, fun i => ⟨(m1 i).add (m2 i), fun φ t => ?_⟩⟩
  have key := (h.2 i).2 _ (hg.test_mul hD t)
  obtain ⟨C, -, hC⟩ := t.bdd
  obtain ⟨C', -, hC'⟩ := (t.dv i).bdd
  have cφ := t.smooth.continuous.aestronglyMeasurable (μ := m D)
  have cφ' := (t.dv i).smooth.continuous.aestronglyMeasurable (μ := m D)
  have i1 : Integrable (fun x => g x * v x * dv i φ x) (m D) := (m0.integrable (by norm_num)).mul_bdd cφ' (.of_forall hC')
  have i2 : Integrable (fun x => dv i g x * v x * φ x) (m D) := ((m2 i).integrable (by norm_num)).mul_bdd cφ (.of_forall hC)
  have i3 : Integrable (fun x => g x * a i x * φ x) (m D) := ((m1 i).integrable (by norm_num)).mul_bdd cφ (.of_forall hC)
  have e : ∫ x in D, v x * dv i (fun x => g x * φ x) x = ∫ x in D, (g x * v x * dv i φ x + dv i g x * v x * φ x) :=
    setIntegral_congr_fun hD.measurableSet fun x hx => by
      rw [hg.dv_mul hD (t.smooth.differentiable (by simp) x) hx]; ring
  rw [e, integral_add i1 i2] at key
  have e2 : ∫ x in D, (g x * a i x + dv i g x * v x) * φ x = (∫ x in D, g x * a i x * φ x) + ∫ x in D, dv i g x * v x * φ x := by
    rw [← integral_add i3 i2]; exact integral_congr_ae (.of_forall fun x => by simp only; ring)
  have e3 : ∫ x in D, a i x * (g x * φ x) = ∫ x in D, g x * a i x * φ x :=
    integral_congr_ae (.of_forall fun x => by simp only; ring)
  rw [e2, neg_add, ← e3, ← key]; ring

lemma one_mem (hD : IsOpen D) : SobolevGrad D (fun _ => 1) (fun _ _ => 0) := by
  refine grad_iff.2 ⟨memLp_const _, fun i => ⟨memLp_const _, fun φ t => ?_⟩⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
      (f := fun _ => (1:ℝ)) (g := φ) (v := EuclideanSpace.single i 1) (by simp)
      (by simp only [one_mul]; exact (t.dv i).smooth.continuous.integrable_of_hasCompactSupport (t.dv i).cpt)
      (by simpa using t.smooth.continuous.integrable_of_hasCompactSupport t.cpt)
      (fun x _ => differentiableAt_const _) (fun x _ => t.smooth.differentiable (by simp) x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport fun h => hx ((t.dv i).sub h)]]
  simpa [dv] using h

lemma smooth_mem (hD : IsOpen D) {g : E d → ℝ} {M : ℝ} (hg : Sm D g M) : SobolevGrad D g (fun i => dv i g) := by
  simpa using prod_smooth hD hg (one_mem hD)

/-- Points where mollification converges. -/
def Leb (D : Set (E d)) (v : E d → ℝ) : Set (E d) := {x | Tendsto (fun n => mol n (ex D v) x) atTop (𝓝 (ex D v x))}

lemma ae_Leb (hD : IsOpen D) {v : E d → ℝ} (h : MemLp v 2 (m D)) : ∀ᵐ x, x ∈ Leb D v :=
  mol_ae (ex_int hD h).locallyIntegrable

/-- A function whose weak gradient has size at most `C` is `C`-Lipschitz on balls contained in `D`. -/
theorem lip_ball (hD : IsOpen D) {v : E d → ℝ} {a : Fin d → E d → ℝ} (h : SobolevGrad D v a) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ w, Test D w → (∀ x, 0 ≤ w x) → ∫ x in D, (∑ i, a i x ^ 2) * w x ≤ C ^ 2 * ∫ x in D, w x)
    {p : E d} {r : ℝ} (hr : ball p r ⊆ D) {x y : E d} (hx : x ∈ ball p r) (hy : y ∈ ball p r)
    (lx : x ∈ Leb D v) (ly : y ∈ Leb D v) : |v x - v y| ≤ C * ‖x - y‖ := by
  have h' := grad_iff.1 h
  have iV := ex_int hD h'.1
  set r' := max (dist x p) (dist y p)
  have hr' : r' < r := max_lt hx hy
  have key : ∀ᶠ n : ℕ in atTop, |mol n (ex D v) x - mol n (ex D v) y| ≤ C * ‖x - y‖ := by
    filter_upwards [(tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 (r - r') (sub_pos.2 hr')] with n hn
    have sU := mol_smooth n iV.locallyIntegrable
    have sub : ∀ z ∈ closedBall p r', closedBall z (1 / ((n:ℝ) + 1)) ⊆ D := fun z hz u hu => hr <| by
      rw [mem_ball]
      calc dist u p ≤ dist u z + dist z p := dist_triangle _ _ _
        _ ≤ 1 / ((n:ℝ) + 1) + r' := add_le_add hu hz
        _ < r := by linarith
    have bd : ∀ z ∈ closedBall p r', ‖fderiv ℝ (mol n (ex D v)) z‖ ≤ C := by
      intro z hz
      refine ContinuousLinearMap.opNorm_le_bound _ hC fun e => ?_
      have t := ps_test n (sub z hz)
      have iai : ∀ i, Integrable (fun y => a i y) (m D) := fun i => (h'.2 i).1.integrable (by norm_num)
      obtain ⟨B, -, hB⟩ := t.bdd
      have cφ := t.smooth.continuous.aestronglyMeasurable (μ := m D)
      have iφ : Integrable (fun y => ps d n (z - y)) (m D) := (t.memLp (p := 1)).integrable le_rfl
      have hφ1 : ∫ y in D, ps d n (z - y) = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => image_eq_zero_of_notMem_tsupport (f := fun y => ps d n (z - y)) fun h => hu (t.sub h), ps_int']
      have e1 : fderiv ℝ (mol n (ex D v)) z e = ∫ y in D, ps d n (z - y) * ∑ i, e i * a i y := by
        have : e = ∑ i, e i • EuclideanSpace.single i (1:ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [this, map_sum]
        simp only [map_smul, smul_eq_mul, Finset.mul_sum]
        rw [integral_finsetSum _ fun i _ => ?_]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have := mol_grad hD h n (sub z hz) i
          rw [dv] at this
          rw [this, mol, ex_mul hD, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun y => by simp only; ring)
        · exact (((iai i).const_mul (e i)).bdd_mul cφ (.of_forall hB))
      have isq : Integrable (fun y => (∑ i, a i y ^ 2) * ps d n (z - y)) (m D) := by
        refine Integrable.mul_bdd (c := B) (integrable_finsetSum _ fun i _ => (h'.2 i).1.integrable_sq) cφ (.of_forall hB)
      have e2 : (∫ y in D, ps d n (z - y) * ∑ i, e i * a i y) ^ 2 ≤ (C * ‖e‖) ^ 2 := by
        set I := ∫ y in D, ps d n (z - y) * ∑ i, e i * a i y
        have iI : Integrable (fun y => ps d n (z - y) * ∑ i, e i * a i y) (m D) :=
          (integrable_finsetSum _ fun i _ => (iai i).const_mul (e i)).bdd_mul cφ (.of_forall hB)
        have hs : ‖e‖ ^ 2 = ∑ i, e i ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
        have pt : ∀ y, ps d n (z - y) * (2 * I * (∑ i, e i * a i y) - I ^ 2) ≤ ‖e‖ ^ 2 * ((∑ i, a i y ^ 2) * ps d n (z - y)) := fun y => by
          have cs : (∑ i, e i * a i y) ^ 2 ≤ ‖e‖ ^ 2 * ∑ i, a i y ^ 2 := hs ▸ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          have h0 := ps_nonneg n (z - y)
          have : 2 * I * (∑ i, e i * a i y) - I ^ 2 ≤ ‖e‖ ^ 2 * ∑ i, a i y ^ 2 := by
            nlinarith [sq_nonneg (I - ∑ i, e i * a i y)]
          calc _ ≤ ps d n (z - y) * (‖e‖ ^ 2 * ∑ i, a i y ^ 2) := mul_le_mul_of_nonneg_left this h0
            _ = _ := by ring
        have i4 : Integrable (fun y => ps d n (z - y) * (2 * I * (∑ i, e i * a i y) - I ^ 2)) (m D) :=
          ((iI.const_mul (2 * I)).sub (iφ.mul_const (I ^ 2))).congr (.of_forall fun y => by simp only [Pi.sub_apply]; ring)
        have := integral_mono i4 (isq.const_mul (‖e‖ ^ 2)) pt
        rw [integral_const_mul] at this
        have l : ∫ y in D, ps d n (z - y) * (2 * I * (∑ i, e i * a i y) - I ^ 2) = I ^ 2 := by
          have : ∀ y, ps d n (z - y) * (2 * I * (∑ i, e i * a i y) - I ^ 2) = 2 * I * (ps d n (z - y) * ∑ i, e i * a i y) - ps d n (z - y) * I ^ 2 := fun y => by ring
          simp only [this]
          rw [integral_sub (iI.const_mul _) (iφ.mul_const _), integral_const_mul, integral_mul_const, hφ1]
          change 2 * I * I - 1 * I ^ 2 = _; ring
        have hh := hw _ t fun y => ps_nonneg n _
        rw [hφ1, mul_one] at hh
        rw [l] at this
        calc I ^ 2 ≤ _ := this
          _ ≤ ‖e‖ ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by ring
      rw [e1]
      exact abs_le_of_sq_le_sq e2 (by positivity)
    have := (convex_closedBall p r').norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := mol n (ex D v))
      (fun z _ => sU.differentiable (by simp) z) bd (mem_closedBall.2 (le_max_right _ _) : y ∈ closedBall p r')
      (mem_closedBall.2 (le_max_left _ _) : x ∈ closedBall p r')
    exact this
  have hlim : Tendsto (fun n => |mol n (ex D v) x - mol n (ex D v) y|) atTop (𝓝 |ex D v x - ex D v y|) := (lx.sub ly).abs
  have := le_of_tendsto hlim key
  simpa [ex, hr hx, hr hy] using this

/-- On a connected open set a function with zero weak gradient is almost everywhere constant. -/
theorem const_of_grad (hD : IsOpen D) (hc : IsPreconnected D) {v : E d → ℝ} (h : SobolevGrad D v fun _ _ => 0) :
    ∃ c : ℝ, v =ᵐ[m D] fun _ => c := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, by simp [m, EventuallyEq]⟩
  have h' := grad_iff.1 h
  have lb := ae_Leb hD h'.1
  have dense : ∀ s : Set (E d), IsOpen s → s.Nonempty → ∃ x ∈ s, x ∈ Leb D v := by
    intro s hs hn
    by_contra hcon
    push Not at hcon
    have := measure_mono_null (fun x hx => hcon x hx : s ⊆ {x | x ∉ Leb D v}) lb
    exact (hs.measure_pos volume hn).ne' this
  have loc : ∀ q r, ball q r ⊆ D → ∀ x ∈ ball q r, ∀ y ∈ ball q r, x ∈ Leb D v → y ∈ Leb D v → v x = v y := by
    intro q r hr x hx y hy lx ly
    have := lip_ball hD h (C := 0) le_rfl (fun w _ _ => by simp) hr hx hy lx ly
    rw [zero_mul] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.1 hD p hp
  obtain ⟨x0, hx0, lx0⟩ := dense _ isOpen_ball ⟨p, mem_ball_self hr0⟩
  -- the set where `v` is locally `v x0`
  let U : Set (E d) := {x | ∃ r > 0, ball x r ⊆ D ∧ ∀ y ∈ ball x r, y ∈ Leb D v → v y = v x0}
  let W : Set (E d) := {x | ∃ r > 0, ball x r ⊆ D ∧ ∀ y ∈ ball x r, y ∈ Leb D v → v y ≠ v x0}
  have op : ∀ P : ℝ → Prop, IsOpen {x : E d | ∃ r > 0, ball x r ⊆ D ∧ ∀ y ∈ ball x r, y ∈ Leb D v → P (v y)} := by
    intro P
    refine Metric.isOpen_iff.2 fun x ⟨r, h0, h1, h2⟩ => ⟨r / 2, by positivity, fun z hz => ?_⟩
    have : ball z (r / 2) ⊆ ball x r := fun u hu => by
      rw [mem_ball] at *; linarith [dist_triangle u z x]
    exact ⟨r / 2, by positivity, this.trans h1, fun y hy => h2 y (this hy)⟩
  have cov : D ⊆ U ∪ W := by
    intro x hx
    obtain ⟨r, h0, h1⟩ := Metric.isOpen_iff.1 hD x hx
    obtain ⟨y, hy, ly⟩ := dense _ isOpen_ball ⟨x, mem_ball_self h0⟩
    by_cases e : v y = v x0
    · exact .inl ⟨r, h0, h1, fun z hz lz => (loc x r h1 z hz y hy lz ly).trans e⟩
    · exact .inr ⟨r, h0, h1, fun z hz lz => by rw [loc x r h1 z hz y hy lz ly]; exact e⟩
  have hU : (D ∩ U).Nonempty := ⟨p, hp, r, hr0, hr, fun y hy ly => loc p r hr y hy x0 hx0 ly lx0⟩
  have hsub : D ⊆ U := by
    refine hc.subset_left_of_subset_union (op (· = v x0)) (op (· ≠ v x0)) ?_ cov hU
    rw [Set.disjoint_left]
    rintro x ⟨r1, h1, h2, h3⟩ ⟨r2, h4, h5, h6⟩
    obtain ⟨y, hy, ly⟩ := dense (ball x r1 ∩ ball x r2) (isOpen_ball.inter isOpen_ball) ⟨x, mem_ball_self h1, mem_ball_self h4⟩
    exact h6 y hy.2 ly (h3 y hy.1 ly)
  refine ⟨v x0, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' hD.measurableSet]
  filter_upwards [lb] with x lx hx
  obtain ⟨r, h0, h1, h2⟩ := hsub hx
  exact h2 x (mem_ball_self h0) lx

/-! ### Squares -/

noncomputable def pp (x : ℝ) : ℝ := max x 0 ^ 2

lemma pp_deriv (x : ℝ) : HasDerivAt pp (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : pp =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with y hy; simp [pp, max_eq_right hy.le]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [pp, max_self, sub_zero, smul_zero]
    have : (fun x : ℝ => max x 0 ^ 2 - 0 ^ 2) =O[𝓝 0] fun x => x ^ 2 := by
      refine Asymptotics.isBigO_of_le _ fun y => ?_
      simp only [Real.norm_eq_abs, abs_pow, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      rcases le_total y 0 with h | h <;> simp [h, sq_nonneg]
    refine this.trans_isLittleO ?_
    simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)
  · have : pp =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [lt_mem_nhds h] with y hy; simp [pp, max_eq_left hy.le]
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq this

/-- The square rule for bounded functions. -/
theorem sq_rule (hD : IsOpen D) {v : E d → ℝ} {a : Fin d → E d → ℝ} (h : SobolevGrad D v a) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ x ∂(m D), |v x| ≤ M) : SobolevGrad D (fun x => v x ^ 2) (fun i x => 2 * v x * a i x) := by
  have h1 := chain hD h (F := fun s => s ^ 2 - pp (s - M) - pp (-s - M))
    (F' := fun s => 2 * s - 2 * max (s - M) 0 + 2 * max (-s - M) 0) (C := 2 * M) (fun s => ?_) (by fun_prop) (fun s => ?_)
  · have h1 := grad_iff.1 h1
    have e1 : (fun x => v x ^ 2 - pp (v x - M) - pp (-v x - M)) =ᵐ[m D] fun x => v x ^ 2 := by
      filter_upwards [hv] with x hx
      have := abs_le.1 hx
      simp [pp, max_eq_right (by linarith : v x - M ≤ 0), max_eq_right (by linarith : -v x - M ≤ 0)]
    have e2 : ∀ i, (fun x => (2 * v x - 2 * max (v x - M) 0 + 2 * max (-v x - M) 0) * a i x) =ᵐ[m D] fun x => 2 * v x * a i x := by
      intro i
      filter_upwards [hv] with x hx
      have := abs_le.1 hx
      simp [max_eq_right (by linarith : v x - M ≤ 0), max_eq_right (by linarith : -v x - M ≤ 0)]
    refine grad_iff.2 ⟨h1.1.ae_eq e1, fun i => ⟨(h1.2 i).1.ae_eq (e2 i), fun φ t => ?_⟩⟩
    have := (h1.2 i).2 φ t
    have E1 : ∫ x in D, (v x ^ 2 - pp (v x - M) - pp (-v x - M)) * dv i φ x = ∫ x in D, v x ^ 2 * dv i φ x :=
      integral_congr_ae (by filter_upwards [e1] with x hx; rw [hx])
    have E2 : ∫ x in D, (2 * v x - 2 * max (v x - M) 0 + 2 * max (-v x - M) 0) * a i x * φ x = ∫ x in D, 2 * v x * a i x * φ x :=
      integral_congr_ae (by filter_upwards [e2 i] with x hx; rw [hx])
    rw [← E1, ← E2]; exact this
  · have d1 := (pp_deriv (s - M)).comp s ((hasDerivAt_id s).sub_const M)
    have d2 := (pp_deriv (-s - M)).comp s ((hasDerivAt_id s).neg.sub_const M)
    have := ((hasDerivAt_pow 2 s).sub d1).sub d2
    convert! this using 1
    simp
  · rw [abs_le]
    rcases max_cases (s - M) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases max_cases (-s - M) 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h3] <;> constructor <;> linarith

end Shy

/-! ## Resolvents in Hilbert space -/

namespace Shy.Abs
open Filter Topology
open scoped RealInnerProductSpace

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] (ι : S →L[ℝ] H)

/-- The energy part of the inner product of `S`. -/
noncomputable def en (u v : S) : ℝ := ⟪u, v⟫ - ⟪ι u, ι v⟫

/-- `λ ⟨ιu,ιv⟩ + E(u,v)`. -/
noncomputable def fm (l : ℝ) (u v : S) : ℝ := l * ⟪ι u, ι v⟫ + en ι u v

omit [CompleteSpace H] [CompleteSpace S] in
lemma fm_symm (l : ℝ) (u v : S) : fm ι l u v = fm ι l v u := by
  simp only [fm, en]; rw [real_inner_comm u v, real_inner_comm (ι u) (ι v)]

theorem exists_G (hι : ∀ v, ‖ι v‖ ≤ ‖v‖) {l : ℝ} (hl : 0 < l) :
    ∃ G : H →L[ℝ] S, ∀ h v, fm ι l (G h) v = ⟪h, ι v⟫ := by
  let A : S →L[ℝ] S := ContinuousLinearMap.id ℝ S + (l - 1) • (ContinuousLinearMap.adjoint ι).comp ι
  have hA : ∀ u v, ⟪A u, v⟫ = fm ι l u v := fun u v => by
    simp only [A, fm, en, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left, conj_trivial]
    ring
  let B : S →L[ℝ] S →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hB : ∀ u v, B u v = fm ι l u v := fun u v => by simp [B, hA]
  have co : IsCoercive B := by
    refine ⟨min 1 l, lt_min one_pos hl, fun u => ?_⟩
    rw [hB, fm, en, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h1 := hι u
    have h2 : ‖ι u‖ ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
    have h3 := min_le_left 1 l
    have h4 := min_le_right 1 l
    nlinarith [sq_nonneg ‖ι u‖, sq_nonneg ‖u‖]
  refine ⟨(co.continuousLinearEquivOfBilin.symm : S →L[ℝ] S).comp (ContinuousLinearMap.adjoint ι), fun h v => ?_⟩
  rw [← hB, ← co.continuousLinearEquivOfBilin_apply]
  simp [ContinuousLinearMap.adjoint_inner_left]

open Classical in
/-- The solution operator with values in `S`. -/
noncomputable def G (l : ℝ) : H →L[ℝ] S :=
  if h : ∃ G : H →L[ℝ] S, ∀ h v, fm ι l (G h) v = ⟪h, ι v⟫ then h.choose else 0

/-- The resolvent. -/
noncomputable def R (l : ℝ) : H →L[ℝ] H := ι.comp (G ι l)

omit [CompleteSpace H] [CompleteSpace S] in
lemma R_apply (l : ℝ) (h : H) : R ι l h = ι (G ι l h) := rfl

variable {ι} (hι : ∀ v, ‖ι v‖ ≤ ‖v‖) {l : ℝ} (hl : 0 < l)
include hι

omit [CompleteSpace H] [CompleteSpace S] in
lemma en_nonneg (u : S) : 0 ≤ en ι u u := by
  rw [en, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have := hι u
  nlinarith [norm_nonneg (ι u), norm_nonneg u]

include hl

lemma G_spec (h : H) (v : S) : fm ι l (G ι l h) v = ⟪h, ι v⟫ := by
  have := exists_G ι hι hl
  rw [G, dif_pos this]; exact this.choose_spec h v

omit [CompleteSpace H] [CompleteSpace S] in
lemma fm_unique (hi : Function.Injective ι) {u v : S} (h : ∀ w, fm ι l u w = fm ι l v w) : u = v := by
  have h1 : fm ι l (u - v) (u - v) = 0 := by
    have e : fm ι l (u - v) (u - v) = fm ι l u (u - v) - fm ι l v (u - v) := by
      simp only [fm, en, map_sub, inner_sub_left]; ring
    rw [e, h, sub_self]
  have h2 := en_nonneg hι (u - v)
  rw [fm, real_inner_self_eq_norm_sq] at h1
  have h3 : ‖ι (u - v)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ι (u - v)‖]
  have h4 : ι (u - v) = 0 := norm_eq_zero.1 (by simpa using h3)
  rw [map_sub] at h4
  exact hi (sub_eq_zero.1 h4)

omit hl in
lemma G_one (hi : Function.Injective ι) (h : H) : ContinuousLinearMap.adjoint ι h = G ι 1 h := by
  refine (fm_unique hι one_pos hi fun w => ?_)
  rw [G_spec hι one_pos, fm, en, ContinuousLinearMap.adjoint_inner_left]; ring

lemma G_unique (hi : Function.Injective ι) {u : S} {h : H} (hu : ∀ w, fm ι l u w = ⟪h, ι w⟫) : u = G ι l h :=
  fm_unique hι hl hi fun w => by rw [hu, G_spec hι hl]

lemma R_symm (h k : H) : ⟪R ι l h, k⟫ = ⟪h, R ι l k⟫ := by
  rw [R_apply, R_apply, ← G_spec hι hl h, real_inner_comm, ← G_spec hι hl k, fm_symm]

lemma R_nonneg (h : H) : 0 ≤ ⟪R ι l h, h⟫ := by
  rw [real_inner_comm, R_apply, ← G_spec hι hl h, fm, real_inner_self_eq_norm_sq]
  have := en_nonneg hι (G ι l h)
  positivity

lemma R_norm (h : H) : l * ‖R ι l h‖ ≤ ‖h‖ := by
  have h1 := G_spec hι hl h (G ι l h)
  have h2 := en_nonneg hι (G ι l h)
  have h3 := real_inner_le_norm h (ι (G ι l h))
  rw [fm, real_inner_self_eq_norm_sq] at h1
  rw [R_apply]
  by_contra hc
  push Not at hc
  have h4 : 0 < ‖ι (G ι l h)‖ := by
    by_contra h0
    have : ‖ι (G ι l h)‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, mul_zero] at hc
    exact absurd hc (not_lt.2 (norm_nonneg _))
  nlinarith

/-- Resolvent identity. -/
lemma R_res (hi : Function.Injective ι) {k : ℝ} (hk : 0 < k) (h : H) :
    R ι l h - R ι k h = (k - l) • R ι l (R ι k h) := by
  have e : G ι k h = G ι l (h + (l - k) • R ι k h) := by
    refine G_unique hι hl hi fun w => ?_
    have := G_spec hι hk h w
    rw [inner_add_left, inner_smul_left, ← this, R_apply]
    simp only [fm, conj_trivial]; ring
  have e2 : R ι k h = R ι l h + (l - k) • R ι l (R ι k h) := by
    conv_lhs => rw [R_apply, e, ← R_apply]
    simp
  have e3 : R ι l h = R ι k h - (l - k) • R ι l (R ι k h) := eq_sub_of_add_eq e2.symm
  rw [e3, show (k - l) = -(l - k) by ring, neg_smul]; abel

lemma R_cont (hi : Function.Injective ι) {k : ℝ} (hk : 0 < k) (h : H) :
    ‖R ι l h - R ι k h‖ ≤ |k - l| / (l * k) * ‖h‖ := by
  rw [R_res hι hl hi hk, norm_smul, Real.norm_eq_abs]
  have h1 := R_norm hι hl (R ι k h)
  have h2 := R_norm hι hk h
  have : ‖R ι l (R ι k h)‖ ≤ ‖h‖ / (l * k) := by
    rw [le_div_iff₀ (by positivity)]
    calc ‖R ι l (R ι k h)‖ * (l * k) = (l * ‖R ι l (R ι k h)‖) * k := by ring
      _ ≤ ‖R ι k h‖ * k := by gcongr
      _ ≤ _ := by linarith
  calc _ ≤ |k - l| * (‖h‖ / (l * k)) := by gcongr
    _ = _ := by ring

/-- An operator that maps `S` to itself and is symmetric for both forms commutes with the resolvent. -/
lemma R_comm (hi : Function.Injective ι) {J : H →L[ℝ] H} (hJ : ∀ h k, ⟪J h, k⟫ = ⟪h, J k⟫)
    {j : S → S} (h1 : ∀ v, ι (j v) = J (ι v)) (h2 : ∀ u v, en ι (j u) v = en ι u (j v)) (h : H) :
    R ι l (J h) = J (R ι l h) := by
  rw [R_apply, R_apply, ← h1]; congr 1
  refine (G_unique hι hl hi fun w => ?_).symm
  rw [hJ, ← h1, ← G_spec hι hl h, fm, fm, h2, h1, hJ, ← h1]

omit hl
/-- Mean ergodic theorem for the resolvent: on vectors orthogonal to the fixed vectors `λ R_λ` tends to zero. -/
lemma R_ergodic (hi : Function.Injective ι) {h : H} (hh : ∀ k, R ι 1 k = k → ⟪k, h⟫ = 0) :
    Tendsto (fun l => l • R ι l h) (𝓝[>] 0) (𝓝 0) := by
  let Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - R ι 1
  have hQ : ∀ a b, ⟪Q a, b⟫ = ⟪a, Q b⟫ := fun a b => by
    simp [Q, inner_sub_left, inner_sub_right, R_symm hι one_pos]
  have hc : h ∈ (LinearMap.range (Q : H →ₗ[ℝ] H)).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro k hk
    apply hh
    rw [Submodule.mem_orthogonal] at hk
    have h1 : ⟪Q (Q k), k⟫ = 0 := hk _ ⟨Q k, rfl⟩
    rw [hQ, real_inner_self_eq_norm_sq] at h1
    have : Q k = 0 := norm_eq_zero.1 (by simpa using h1)
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply] at this
    exact (sub_eq_zero.1 this).symm
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨y, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hc (ε / 2) (by positivity)
  have hbd : ∀ᶠ l : ℝ in 𝓝[>] 0, l * (4 * ‖g‖) < ε / 2 := by
    have : Tendsto (fun l : ℝ => l * (4 * ‖g‖)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun l : ℝ => l * (4 * ‖g‖)) (𝓝 0) (𝓝 (0 * (4 * ‖g‖))) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (tendsto_order.1 this).2 _ (by positivity)
  filter_upwards [hbd, self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with l h1 hl h2
  have hl : 0 < l := hl
  -- `λ R_λ (1 - R) g` is small
  have e1 : R ι l (Q g) = (1 / (1 - l)) • (R ι 1 g - l • R ι l g) := by
    have := R_res hι hl hi one_pos g
    have h3 : R ι l (R ι 1 g) = (1 / (1 - l)) • (R ι l g - R ι 1 g) := by
      rw [this, smul_smul, one_div, inv_mul_cancel₀ (by linarith [h2.2]), one_smul]
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply, map_sub, h3]
    have : (1 - l) ≠ 0 := by linarith [h2.2]
    rw [smul_sub, smul_sub, smul_smul]
    have e : R ι l g = (1 / (1 - l)) • R ι l g - (1 / (1 - l) * l) • R ι l g := by
      rw [← sub_smul]; rw [show 1 / (1 - l) - 1 / (1 - l) * l = 1 by field_simp, one_smul]
    nth_rw 1 [e]; abel
  have n1 := R_norm hι one_pos g
  have n2 := R_norm hι hl g
  rw [one_mul] at n1
  have b1 : ‖R ι l (Q g)‖ ≤ 4 * ‖g‖ := by
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by apply one_div_pos.2; linarith [h2.2])]
    have : 1 / (1 - l) ≤ 2 := by rw [div_le_iff₀] <;> linarith [h2.2]
    have h3 : ‖R ι 1 g - l • R ι l g‖ ≤ ‖g‖ + ‖g‖ := by
      refine (norm_sub_le _ _).trans (add_le_add n1 ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]; exact n2
    calc _ ≤ 2 * (‖g‖ + ‖g‖) := by gcongr
      _ = _ := by ring
  have b2 := R_norm hι hl (h - Q g)
  rw [dist_eq_norm] at hg
  calc ‖l • R ι l h‖ = ‖l • R ι l (h - Q g) + l • R ι l (Q g)‖ := by rw [← smul_add, ← map_add, sub_add_cancel]
    _ ≤ l * ‖R ι l (h - Q g)‖ + l * ‖R ι l (Q g)‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    _ < ε := by
        have h5 : l * ‖R ι l (Q g)‖ ≤ l * (4 * ‖g‖) := by gcongr
        have hg' : ‖h - Q g‖ < ε / 2 := hg
        linarith

omit hι in
/-- Extension of a bounded operator to `S` from the range of `ι†`. -/
lemma ext_S (hi : Function.Injective ι) {T : H →L[ℝ] H} {t : H → S} {C : ℝ}
    (h1 : ∀ h, ι (t h) = T (ι (ContinuousLinearMap.adjoint ι h)))
    (h2 : ∀ h, ‖t h‖ ≤ C * ‖ContinuousLinearMap.adjoint ι h‖) (v : S) :
    ∃ w, ι w = T (ι v) ∧ ‖w‖ ≤ C * ‖v‖ := by
  have hd : v ∈ closure (Set.range (ContinuousLinearMap.adjoint ι)) := by
    have : v ∈ (LinearMap.range (ContinuousLinearMap.adjoint ι : H →ₗ[ℝ] S)).topologicalClosure := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
      intro k hk
      rw [Submodule.mem_orthogonal] at hk
      have : ι k = 0 := by
        have h3 : ⟪ContinuousLinearMap.adjoint ι (ι k), k⟫ = 0 := hk _ ⟨ι k, rfl⟩
        rw [ContinuousLinearMap.adjoint_inner_left] at h3
        exact inner_self_eq_zero.1 h3
      rw [hi (this.trans (map_zero ι).symm), inner_zero_left]
    exact this
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hd
  choose h hh using hx
  have sub : ∀ m n, ‖t (h m) - t (h n)‖ ≤ C * ‖x m - x n‖ := fun m n => by
    have : t (h m) - t (h n) = t (h m - h n) := hi (by simp [h1])
    rw [this]; refine (h2 _).trans_eq ?_
    rw [map_sub, hh, hh]
  have hC : 0 ≤ C ∨ ∀ m n, x m = x n := by
    by_cases hC : 0 ≤ C
    · exact .inl hC
    · refine .inr fun m n => ?_
      have := (norm_nonneg _).trans (sub m n)
      have h3 : ‖x m - x n‖ = 0 := by nlinarith [norm_nonneg (x m - x n)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have cs : CauchySeq fun n => t (h n) := by
    rcases hC with hC | hC
    · have := hlim.cauchySeq
      rw [Metric.cauchySeq_iff] at this ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := this (ε / (C + 1)) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h3 := hN m hm n hn
      rw [dist_eq_norm] at h3 ⊢
      rw [lt_div_iff₀ (by positivity)] at h3
      nlinarith [sub m n, norm_nonneg (x m - x n)]
    · have : (fun n => t (h n)) = fun _ => t (h 0) := by
        funext n; have := sub n 0
        rw [hC n 0, sub_self, norm_zero, mul_zero] at this
        exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))
      rw [this]; exact cauchySeq_const _
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨w, ?_, ?_⟩
  · refine tendsto_nhds_unique ((ι.continuous.tendsto w).comp hw) ?_
    refine (((T.continuous.comp ι.continuous).tendsto v).comp hlim).congr fun n => ?_
    simp [h1, hh]
  · refine le_of_tendsto_of_tendsto hw.norm (hlim.norm.const_mul C) (.of_forall fun n => ?_)
    have := h2 (h n)
    rw [hh] at this; exact this

end Shy.Abs

/-! ## The Neumann resolvent -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]

lemma en_eq (u v : H1 D) : Abs.en (iot D) u v = (1 / 2 : ℝ) * ∑ i, ⟪gr u i, gr v i⟫ := by
  rw [Abs.en, inner_H1]; ring

lemma iot_le (v : H1 D) : ‖iot D v‖ ≤ ‖v‖ := by
  have h1 := inner_H1 v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 : 0 ≤ ∑ i, ⟪gr v i, gr v i⟫ := Finset.sum_nonneg fun i _ => real_inner_self_nonneg
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- The Neumann resolvent `(λ - Δ/2)⁻¹` on `L²(D)`. -/
noncomputable def Rs (D : Set (E d)) [IsFiniteMeasure (m D)] (l : ℝ) : L D →L[ℝ] L D := Abs.R (iot D) l
noncomputable def Gs (D : Set (E d)) [IsFiniteMeasure (m D)] (l : ℝ) : L D →L[ℝ] H1 D := Abs.G (iot D) l

lemma iot_G (l : ℝ) (h : L D) : iot D (Gs D l h) = Rs D l h := rfl

omit [IsFiniteMeasure (m D)] in
lemma inner_tl2 {f g : E d → ℝ} (hf : MemLp f 2 (m D)) (hg : MemLp g 2 (m D)) :
    ⟪tl D f, tl D g⟫ = ∫ x in D, f x * g x := by
  rw [inner_tl hf]; exact integral_congr_ae (by filter_upwards [tl_ae hg] with x hx; rw [hx])

lemma en_tl {u v : H1 D} {a b : Fin d → E d → ℝ} (ha : ∀ i, MemLp (a i) 2 (m D)) (hb : ∀ i, MemLp (b i) 2 (m D))
    (h1 : ∀ i, gr u i = tl D (a i)) (h2 : ∀ i, gr v i = tl D (b i)) :
    Abs.en (iot D) u v = (1 / 2 : ℝ) * ∫ x in D, ∑ i, a i x * b i x := by
  rw [en_eq, integral_finsetSum _ fun i _ => ?_]
  · congr 1; exact Finset.sum_congr rfl fun i _ => by rw [h1, h2, inner_tl2 (ha i) (hb i)]
  · exact (ha i).integrable_mul (hb i)

theorem res_iff (hD : IsOpen D) {l : ℝ} (hl : 0 < l) {h u : E d → ℝ} (hh : MemLp h 2 (m D)) :
    Resolvent D l h u ↔ MemLp u 2 (m D) ∧ tl D u = Rs D l (tl D h) := by
  constructor
  · rintro ⟨a, sa, H⟩
    have sa' := grad_iff.1 sa
    refine ⟨sa'.1, ?_⟩
    obtain ⟨w, w1, w2⟩ := exists_H1 sa
    rw [← w1, ← iot_G]
    congr 1
    refine Abs.G_unique iot_le hl (iot_inj hD) fun v => ?_
    have := H _ _ (sob v)
    rw [Abs.fm, en_tl (fun i => (sa'.2 i).1) (fun i => Lp.memLp (gr v i)) w2 fun i => (tl_coe _).symm, inner_tl hh, ← this, w1,
      inner_tl sa'.1]
  · rintro ⟨mu, hu⟩
    have s := sob (Gs D l (tl D h))
    have s' := grad_iff.1 s
    rw [iot_G, ← hu] at s'
    have hae := tl_ae mu
    refine ⟨fun i => gr (Gs D l (tl D h)) i, grad_iff.2 ⟨mu, fun i => ⟨(s'.2 i).1, fun φ t => ?_⟩⟩, fun v b sb => ?_⟩
    · rw [← (s'.2 i).2 φ t]
      exact integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    · obtain ⟨w, w1, w2⟩ := exists_H1 sb
      have sb' := grad_iff.1 sb
      have := Abs.G_spec (ι := iot D) iot_le hl (tl D h) w
      rw [Abs.fm, en_tl (u := Abs.G (iot D) l (tl D h)) (fun i => Lp.memLp (gr (Gs D l (tl D h)) i)) (fun i => (sb'.2 i).1) (fun i => (tl_coe _).symm) w2,
        w1, inner_tl2 hh sb'.1] at this
      rw [← this]; congr 2
      have e : iot D (Abs.G (iot D) l (tl D h)) = tl D u := hu.symm
      rw [e, inner_tl2 mu sb'.1]

lemma pp_zero {x : ℝ} (h : x ≤ 0) : pp x = 0 := by simp [pp, max_eq_right h]

/-- The resolvent preserves positivity. -/
theorem R_pos (hD : IsOpen D) {l : ℝ} (hl : 0 < l) {h : L D} (hh : ∀ᵐ x ∂(m D), 0 ≤ h x) :
    ∀ᵐ x ∂(m D), 0 ≤ Rs D l h x := by
  set u := Gs D l h
  have su := sob u
  let F : ℝ → ℝ := fun s => pp (-s - 1) - pp (-s)
  let F' : ℝ → ℝ := fun s => 2 * max (-s) 0 - 2 * max (-s - 1) 0
  have dF : ∀ s, HasDerivAt F (F' s) s := fun s => by
    have d1 := (pp_deriv (-s - 1)).comp s ((hasDerivAt_id s).neg.sub_const 1)
    have d2 := (pp_deriv (-s)).comp s ((hasDerivAt_id s).neg)
    convert! d1.sub d2 using 1
    simp [F']; ring
  have hF' : ∀ s, 0 ≤ F' s ∧ F' s ≤ 2 := fun s => by
    simp only [F']
    rcases max_cases (-s) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases max_cases (-s - 1) 0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h3] <;> constructor <;> linarith
  have hF0 : ∀ s, 0 ≤ s → F s = 0 := fun s hs => by simp [F, pp_zero (by linarith : -s ≤ 0), pp_zero (by linarith : -s - 1 ≤ 0)]
  have hF1 : ∀ s, s < 0 → F s < 0 := fun s hs => by
    simp only [F, pp]
    rw [max_eq_left (by linarith : 0 ≤ -s)]
    rcases max_cases (-s - 1) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  have hFn : ∀ s, F s ≤ 0 := fun s => (le_or_gt 0 s).elim (fun h => (hF0 s h).le) fun h => (hF1 s h).le
  have hsF : ∀ s, 0 ≤ s * F s := fun s => (le_or_gt 0 s).elim (fun h => by rw [hF0 s h, mul_zero]) fun h => (mul_pos_of_neg_of_neg h (hF1 s h)).le
  have sw := chain hD su dF (by simp only [F']; fun_prop) (C := 2) fun s => by rw [abs_of_nonneg (hF' s).1]; exact (hF' s).2
  obtain ⟨w, w1, w2⟩ := exists_H1 sw
  have sw' := grad_iff.1 sw
  have su' := grad_iff.1 su
  have key := Abs.G_spec (ι := iot D) iot_le hl h w
  rw [Abs.fm, en_tl (u := Abs.G (iot D) l h) (fun i => Lp.memLp (gr u i)) (fun i => (sw'.2 i).1) (fun i => (tl_coe _).symm) w2, w1] at key
  have e1 : ⟪iot D (Abs.G (iot D) l h), tl D fun x => F (iot D u x)⟫ = ∫ x in D, iot D u x * F (iot D u x) := by
    rw [← inner_tl2 su'.1 sw'.1, tl_coe]; rfl
  have e2 : ⟪h, tl D fun x => F (iot D u x)⟫ ≤ 0 := by
    rw [← tl_coe h, inner_tl2 (Lp.memLp h) sw'.1]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hh] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos hx (hFn _)
  have e3 : 0 ≤ ∫ x in D, ∑ i, gr u i x * (F' (iot D u x) * gr u i x) :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => by
      have := (hF' (iot D u x)).1
      nlinarith [mul_nonneg this (mul_self_nonneg (gr u i x))]
  have e4 : 0 ≤ ∫ x in D, iot D u x * F (iot D u x) := integral_nonneg fun x => hsF _
  rw [e1] at key
  have e5 : ∫ x in D, iot D u x * F (iot D u x) = 0 := by nlinarith
  rw [integral_eq_zero_iff_of_nonneg (fun x => hsF _) (su'.1.integrable_mul sw'.1)] at e5
  filter_upwards [e5] with x hx
  by_contra hc
  push Not at hc
  have hx : iot D u x * F (iot D u x) = 0 := hx
  exact (mul_pos_of_neg_of_neg hc (hF1 _ hc)).ne' hx

lemma R_one (hD : IsOpen D) {l : ℝ} (hl : 0 < l) : Rs D l (tl D fun _ => 1) = tl D fun _ => 1 / l := by
  refine (((res_iff hD hl (memLp_const _)).1 ⟨fun _ _ => 0, ?_, fun v b _ => ?_⟩).2).symm
  · have := prod_smooth hD (g := fun _ => 1 / l) (M := |1 / l|) ⟨contDiffOn_const, fun x _ => le_rfl, fun x _ i => by simp [dv]⟩ (one_mem hD)
    simpa [dv] using this
  · simp only [zero_mul, Finset.sum_const_zero, integral_zero, mul_zero, add_zero, one_mul]
    rw [integral_const_mul]; field_simp

omit [IsFiniteMeasure (m D)] in
lemma tl_add {f g : E d → ℝ} (hf : MemLp f 2 (m D)) (hg : MemLp g 2 (m D)) : tl D (fun x => f x + g x) = tl D f + tl D g := by
  refine Lp.ext ?_
  filter_upwards [tl_ae hf, tl_ae hg, tl_ae (D := D) (hf.add hg), Lp.coeFn_add (tl D f) (tl D g)] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2]; exact h3

omit [IsFiniteMeasure (m D)] in
lemma tl_smul (c : ℝ) {f : E d → ℝ} (hf : MemLp f 2 (m D)) : tl D (fun x => c * f x) = c • tl D f := by
  refine Lp.ext ?_
  filter_upwards [tl_ae hf, tl_ae (D := D) (hf.const_mul c), Lp.coeFn_smul c (tl D f)] with x h1 h3 h4
  rw [h4, Pi.smul_apply, h1, smul_eq_mul]; exact h3

/-- The resolvent satisfies the maximum principle. -/
theorem R_bdd (hD : IsOpen D) {l : ℝ} (hl : 0 < l) {h : L D} {M : ℝ} (hh : ∀ᵐ x ∂(m D), |h x| ≤ M) :
    ∀ᵐ x ∂(m D), |Rs D l h x| ≤ M / l := by
  have e : ∀ s : ℝ, ∀ᵐ x ∂(m D), Rs D l (M • tl D (fun _ => 1) + s • h) x = M / l + s * Rs D l h x := by
    intro s
    rw [map_add, map_smul, map_smul, R_one hD hl]
    filter_upwards [Lp.coeFn_add (M • tl D fun _ => 1 / l) (s • Rs D l h), Lp.coeFn_smul M (tl D fun _ => 1 / l), Lp.coeFn_smul s (Rs D l h),
      tl_ae (D := D) (memLp_const (1 / l))] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]; simp; ring
  have p : ∀ s : ℝ, |s| = 1 → ∀ᵐ x ∂(m D), 0 ≤ Rs D l (M • tl D (fun _ => 1) + s • h) x := by
    intro s hs
    refine R_pos hD hl ?_
    filter_upwards [hh, Lp.coeFn_add (M • tl D fun _ => 1) (s • h), Lp.coeFn_smul M (tl D fun _ => 1), Lp.coeFn_smul s h,
      tl_ae (D := D) (memLp_const (1:ℝ))] with x h0 h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]
    simp only [smul_eq_mul, mul_one]
    have := neg_abs_le (s * h x)
    rw [abs_mul, hs, one_mul] at this; linarith
  filter_upwards [e 1, e (-1), p 1 (by simp), p (-1) (by simp)] with x h1 h2 h3 h4
  rw [h1] at h3; rw [h2] at h4
  rw [abs_le]; constructor <;> linarith

end Shy

/-! ## Chains with a given transition operator -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ} {D : Set (E d)}

/-- Measurable, and bounded by `C` on `D`. -/
structure Bm (D : Set (E d)) (g : E d → ℝ) (C : ℝ) : Prop where
  meas : AEStronglyMeasurable g (m D)
  bd : ∀ᵐ x ∂(m D), |g x| ≤ C

/-- Multiplication of a class by a function. -/
noncomputable def mu (g : E d → ℝ) (f : L D) : L D := tl D fun x => g x * f x

lemma mu_ae {g : E d → ℝ} {C : ℝ} (h : Bm D g C) (f : L D) : mu g f =ᵐ[m D] fun x => g x * f x :=
  tl_ae (mul_memLp h.meas h.bd (Lp.memLp f))

lemma mu_add {g : E d → ℝ} {C : ℝ} (h : Bm D g C) (f f' : L D) : mu g (f + f') = mu g f + mu g f' := by
  refine Lp.ext ?_
  filter_upwards [mu_ae h (f + f'), mu_ae h f, mu_ae h f', Lp.coeFn_add f f', Lp.coeFn_add (mu g f) (mu g f')] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]

lemma mu_smul {g : E d → ℝ} {C : ℝ} (h : Bm D g C) (c : ℝ) (f : L D) : mu g (c • f) = c • mu g f := by
  refine Lp.ext ?_
  filter_upwards [mu_ae h (c • f), mu_ae h f, Lp.coeFn_smul c f, Lp.coeFn_smul c (mu g f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

lemma mu_norm {g : E d → ℝ} {C : ℝ} (h : Bm D g C) (f : L D) : ‖mu g f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mu_ae h f, h.bd] with x h1 h2
  rw [h1, norm_mul]; gcongr; exact h2

lemma mu_one (f : L D) : mu (fun _ => 1) f = f := by simp [mu, tl_coe]

lemma mu_sub_left {g g' : E d → ℝ} {C C' : ℝ} (h : Bm D g C) (h' : Bm D g' C') (f : L D) :
    mu (fun x => g x - g' x) f = mu g f - mu g' f := by
  have h2 : Bm D (fun x => g x - g' x) (C + C') := ⟨h.meas.sub h'.meas, by
    filter_upwards [h.bd, h'.bd] with x a b using (abs_sub _ _).trans (add_le_add a b)⟩
  refine Lp.ext ?_
  filter_upwards [mu_ae h2 f, mu_ae h f, mu_ae h' f, Lp.coeFn_sub (mu g f) (mu g' f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3, sub_mul]

variable [IsFiniteMeasure (m D)]

omit [IsFiniteMeasure (m D)] in
lemma mu_tendsto {gs : ℕ → E d → ℝ} {g : E d → ℝ} {C : ℝ} (h1 : ∀ n, Bm D (gs n) C) (h2 : Bm D g C)
    (h3 : ∀ᵐ x ∂(m D), Tendsto (fun n => gs n x) atTop (𝓝 (g x))) {fs : ℕ → L D} {f : L D} (hf : Tendsto fs atTop (𝓝 f)) :
    Tendsto (fun n => mu (gs n) (fs n)) atTop (𝓝 (mu g f)) := by
  have a1 : Tendsto (fun n => mu (gs n) (fs n - f)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => mu_norm (h1 n) _) ?_
    simpa using ((hf.sub_const f).norm).const_mul C
  have a2 : Tendsto (fun n => mu (fun x => gs n x - g x) f) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ n, ‖mu (fun x => gs n x - g x) f‖ ^ 2 = ∫ x in D, ((gs n x - g x) * f x) ^ 2 := fun n => by
      have hb : Bm D (fun x => gs n x - g x) (C + C) := ⟨(h1 n).meas.sub h2.meas, by
        filter_upwards [(h1 n).bd, h2.bd] with x a b using (abs_sub _ _).trans (add_le_add a b)⟩
      rw [← real_inner_self_eq_norm_sq, inner_L]
      refine integral_congr_ae ?_
      filter_upwards [mu_ae hb f] with x hx
      rw [hx]; ring
    have l : Tendsto (fun n => ∫ x in D, ((gs n x - g x) * f x) ^ 2) atTop (𝓝 (∫ x in D, (0:ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (C + C) ^ 2 * f x ^ 2) (fun n => ?_)
        ((Lp.memLp f).integrable_sq.const_mul _) (fun n => ?_) ?_
      · exact (((h1 n).meas.sub h2.meas).mul (Lp.memLp f).1).pow 2
      · filter_upwards [(h1 n).bd, h2.bd] with x a b
        rw [Real.norm_eq_abs, abs_pow, sq_abs, mul_pow]
        have : (gs n x - g x) ^ 2 ≤ (C + C) ^ 2 := by
          rw [← sq_abs]; gcongr; exact (abs_sub _ _).trans (add_le_add a b)
        gcongr
      · filter_upwards [h3] with x hx
        have := ((hx.sub_const (g x)).mul_const (f x)).pow 2
        simpa using this
    simp only [integral_zero] at l
    have := l.sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    rw [← e, Real.sqrt_sq (norm_nonneg _)]
  have : Tendsto (fun n => mu (gs n) (fs n - f) + mu (fun x => gs n x - g x) f + mu g f) atTop (𝓝 (0 + 0 + mu g f)) :=
    (a1.add a2).add_const _
  rw [zero_add, zero_add] at this
  refine this.congr fun n => ?_
  rw [mu_sub_left (h1 n) h2, sub_eq_add_neg (fs n), mu_add (h1 n), show -f = (-1:ℝ) • f by simp, mu_smul (h1 n), neg_one_smul]
  abel

/-- The total integral. -/
noncomputable def It (f : L D) : ℝ := ⟪tl D (fun _ => 1), f⟫

lemma It_eq (f : L D) : It f = ∫ x in D, f x := by
  rw [It, inner_tl (memLp_const _)]; simp

omit [IsFiniteMeasure (m D)] in
lemma It_add (f g : L D) : It (f + g) = It f + It g := inner_add_right _ _ _
omit [IsFiniteMeasure (m D)] in
lemma It_smul (c : ℝ) (f : L D) : It (c • f) = c * It f := inner_smul_right _ _ _
lemma It_nonneg {f : L D} (h : ∀ᵐ x ∂(m D), 0 ≤ f x) : 0 ≤ It f := by rw [It_eq]; exact integral_nonneg_of_ae h
omit [IsFiniteMeasure (m D)] in
lemma continuous_It : Continuous (It : L D → ℝ) := by unfold It; fun_prop

/-- A positive operator that fixes constants and preserves integrals. -/
structure Mk (K : L D →L[ℝ] L D) : Prop where
  pos : ∀ f : L D, (∀ᵐ x ∂(m D), 0 ≤ f x) → ∀ᵐ x ∂(m D), 0 ≤ K f x
  one : K (tl D fun _ => 1) = tl D fun _ => 1
  int : ∀ f, It (K f) = It f

/-- Successive steps and multiplications. -/
noncomputable def fw (K : L D →L[ℝ] L D) (f : L D) (g : ℕ → E d → ℝ) : ℕ → L D
  | 0 => mu (g 0) f
  | n + 1 => mu (g (n + 1)) (K (fw K f g n))

omit [IsFiniteMeasure (m D)] in
lemma fw_shift (K : L D →L[ℝ] L D) (f : L D) (g : ℕ → E d → ℝ) (n : ℕ) :
    fw K f g (n + 1) = fw K (K (mu (g 0) f)) (fun i => g (i + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fw, ih]; rfl

omit [IsFiniteMeasure (m D)] in
lemma fw_add (K : L D →L[ℝ] L D) (f f' : L D) {g : ℕ → E d → ℝ} (hg : ∀ i, ∃ C, Bm D (g i) C) (n : ℕ) :
    fw K (f + f') g n = fw K f g n + fw K f' g n := by
  induction n with
  | zero => exact mu_add (hg 0).choose_spec _ _
  | succ n ih => rw [fw, ih, map_add, mu_add (hg _).choose_spec]; rfl

omit [IsFiniteMeasure (m D)] in
lemma fw_smul (K : L D →L[ℝ] L D) (c : ℝ) (f : L D) {g : ℕ → E d → ℝ} (hg : ∀ i, ∃ C, Bm D (g i) C) (n : ℕ) :
    fw K (c • f) g n = c • fw K f g n := by
  induction n with
  | zero => exact mu_smul (hg 0).choose_spec _ _
  | succ n ih => rw [fw, ih, map_smul, mu_smul (hg _).choose_spec]; rfl

omit [IsFiniteMeasure (m D)] in
lemma fw_zero (K : L D →L[ℝ] L D) {g : ℕ → E d → ℝ} (hg : ∀ i, ∃ C, Bm D (g i) C) (n : ℕ) : fw K 0 g n = 0 := by
  have := fw_smul K 0 0 hg n
  simpa using this

omit [IsFiniteMeasure (m D)] in
lemma fw_sum (K : L D →L[ℝ] L D) {α : Type*} (s : Finset α) (f : α → L D) {g : ℕ → E d → ℝ} (hg : ∀ i, ∃ C, Bm D (g i) C) (n : ℕ) :
    fw K (∑ y ∈ s, f y) g n = ∑ y ∈ s, fw K (f y) g n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fw_zero K hg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fw_add K _ _ hg, ih]

omit [IsFiniteMeasure (m D)] in
lemma fw_tendsto (K : L D →L[ℝ] L D) (f : L D) {gs : ℕ → ℕ → E d → ℝ} {g : ℕ → E d → ℝ} {C : ℕ → ℝ}
    (h1 : ∀ n i, Bm D (gs n i) (C i)) (h2 : ∀ i, Bm D (g i) (C i))
    (h3 : ∀ i, ∀ᵐ x ∂(m D), Tendsto (fun n => gs n i x) atTop (𝓝 (g i x))) (N : ℕ) :
    Tendsto (fun n => fw K f (gs n) N) atTop (𝓝 (fw K f g N)) := by
  induction N with
  | zero => exact mu_tendsto (fun n => h1 n 0) (h2 0) (h3 0) tendsto_const_nhds
  | succ N ih => exact mu_tendsto (fun n => h1 n _) (h2 _) (h3 _) ((K.continuous.tendsto _).comp ih)

/-- Finite chains: exact construction after rounding the positions to finitely many values. -/
lemma disc {K : L D →L[ℝ] L D} (hK : Mk K) (c : SimpleFunc (E d) (E d)) {X : Set (E d)} (hc : ∀ x, c x ∈ X) (N : ℕ) :
    ∀ f : L D, (∀ᵐ x ∂(m D), 0 ≤ f x) → ∃ ν : Measure (ℕ → X), IsFiniteMeasure ν ∧
      ∀ g : ℕ → E d → ℝ, (∀ i, Continuous (g i)) → (∀ i, ∃ C, ∀ x ∈ X, |g i x| ≤ C) →
        Integrable (fun w : ℕ → X => ∏ i ∈ Finset.range (N + 1), g i (w i)) ν ∧
        ∫ w, ∏ i ∈ Finset.range (N + 1), g i (w i) ∂ν = It (fw K f (fun i x => g i (c x)) N) := by
  classical
  have mind : ∀ y, Bm D ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) 1 := fun y =>
    ⟨(measurable_const.indicator (c.measurableSet_fiber y)).aestronglyMeasurable, .of_forall fun x => by
      by_cases hx : x ∈ c ⁻¹' {y} <;> simp [indicator, hx]⟩
  have mg : ∀ g : E d → ℝ, (∃ C, ∀ x ∈ X, |g x| ≤ C) → ∃ C, Bm D (fun x => g (c x)) C := fun g ⟨C, hC⟩ =>
    ⟨C, ((c.map g).stronglyMeasurable).aestronglyMeasurable, .of_forall fun x => hC _ (hc x)⟩
  have dec : ∀ (g : E d → ℝ), (∃ C, ∀ x ∈ X, |g x| ≤ C) → ∀ f : L D,
      mu (fun x => g (c x)) f = ∑ y ∈ c.range, g y • mu ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) f := by
    intro g hg f
    refine Lp.ext ?_
    have h1 : ∀ᵐ x ∂(m D), ∀ y ∈ c.range, (g y • mu ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) f : L D) x
        = g y * ((c ⁻¹' {y}).indicator (fun _ => (1:ℝ)) x * f x) := by
      refine (ae_ball_iff c.range.countable_toSet).2 fun y _ => ?_
      filter_upwards [Lp.coeFn_smul (g y) (mu ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) f), mu_ae (mind y) f] with x a b
      rw [a, Pi.smul_apply, b, smul_eq_mul]
    filter_upwards [mu_ae (mg g hg).choose_spec f, h1, Lp.coeFn_finsetSum c.range fun y => g y • mu ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) f] with x a b e
    rw [a, e, Finset.sum_apply, Finset.sum_congr rfl b, Finset.sum_eq_single (c x)]
    · simp
    · intro y _ hy; simp [indicator, hy.symm]
    · intro h; exact absurd (c.mem_range_self x) h
  have ipos : ∀ y, ∀ f : L D, (∀ᵐ x ∂(m D), 0 ≤ f x) → ∀ᵐ x ∂(m D), 0 ≤ mu ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) f x := fun y f hf => by
    filter_upwards [hf, mu_ae (mind y) f] with x a b
    rw [b]; exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) a
  -- the value `y` as a point of `X`
  let pt : E d → X := fun y => if h : y ∈ X then ⟨y, h⟩ else ⟨c 0, hc 0⟩
  have hpt : ∀ y ∈ c.range, (pt y : E d) = y := fun y hy => by
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hy
    simp [pt, hc x]
  induction N with
  | zero =>
    intro f hf
    refine ⟨∑ y ∈ c.range, ENNReal.ofReal (It (mu ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) f)) • Measure.dirac fun _ => pt y, ?_, fun g cg hg => ?_⟩
    · have : ∀ y, IsFiniteMeasure (ENNReal.ofReal (It (mu ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) f)) • Measure.dirac (fun _ : ℕ => pt y)) :=
        fun y => Measure.smul_finite _ ENNReal.ofReal_ne_top
      infer_instance
    · have hint : ∀ y, Integrable (fun w : ℕ → X => g 0 (w 0)) (Measure.dirac fun _ => pt y) := fun y => by
        have : Continuous fun w : ℕ → X => g 0 (w 0) := by have := cg 0; fun_prop
        exact integrable_dirac' this.stronglyMeasurable (by simp)
      simp only [zero_add, Finset.prod_range_one]
      refine ⟨integrable_finsetSum_measure.2 fun y _ => (hint y).smul_measure ENNReal.ofReal_ne_top, ?_⟩
      rw [integral_finsetSum_measure fun y _ => (hint y).smul_measure ENNReal.ofReal_ne_top, fw, dec _ (hg 0), It, inner_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have : Continuous fun w : ℕ → X => g 0 (w 0) := by have := cg 0; fun_prop
      rw [integral_smul_measure, integral_dirac' _ _ this.stronglyMeasurable, hpt y hy, inner_smul_right, ENNReal.toReal_ofReal (It_nonneg (ipos y f hf)), smul_eq_mul, mul_comm]
      rfl
  | succ N ih =>
    intro f hf
    choose! ν h1 h2 using fun y => ih (K (mu ((c ⁻¹' {y}).indicator fun _ => (1:ℝ)) f)) (hK.pos _ (ipos y f hf))
    let cs : E d → (ℕ → X) → ℕ → X := fun y w n => Nat.casesOn n (pt y) w
    have ccs : ∀ y, Continuous (cs y) := fun y => continuous_pi fun n => by
      cases n with
      | zero => exact continuous_const
      | succ n => exact continuous_apply n
    refine ⟨∑ y ∈ c.range, (ν y).map (cs y), ?_, fun g cg hg => ?_⟩
    · have : ∀ y, IsFiniteMeasure ((ν y).map (cs y)) := fun y => inferInstance
      infer_instance
    · have cp : Continuous fun w : ℕ → X => ∏ i ∈ Finset.range (N + 1 + 1), g i (w i) :=
        continuous_finsetProd _ fun i _ => by have := cg i; fun_prop
      have e : ∀ y ∈ c.range, ∀ w : ℕ → X, ∏ i ∈ Finset.range (N + 1 + 1), g i (Subtype.val (cs y w i)) = g 0 y * ∏ i ∈ Finset.range (N + 1), g (i + 1) (w i) := by
        intro y hy w
        rw [Finset.prod_range_succ', mul_comm]
        congr 1
        exact congrArg (g 0) (hpt y hy)
      have hi : ∀ y ∈ c.range, Integrable (fun w : ℕ → X => ∏ i ∈ Finset.range (N + 1 + 1), g i (w i)) ((ν y).map (cs y)) := fun y hy => by
        rw [integrable_map_measure cp.stronglyMeasurable.aestronglyMeasurable (ccs y).measurable.aemeasurable]
        refine (((h2 y (fun i => g (i + 1)) (fun i => cg _) fun i => hg _).1).const_mul (g 0 y)).congr (.of_forall fun w => ?_)
        exact (e y hy w).symm
      refine ⟨integrable_finsetSum_measure.2 hi, ?_⟩
      rw [integral_finsetSum_measure hi, fw_shift, dec _ (hg 0), map_sum, fw_sum K _ _ fun i => mg _ (hg _), It, inner_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [integral_map (ccs y).measurable.aemeasurable cp.stronglyMeasurable.aestronglyMeasurable, integral_congr_ae (.of_forall (e y hy)), integral_const_mul,
        (h2 y (fun i => g (i + 1)) (fun i => cg _) fun i => hg _).2, map_smul, fw_smul K _ _ fun i => mg _ (hg _), inner_smul_right]
      rfl

end Shy

/-! ## The stationary chain -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]

omit [IsFiniteMeasure (m D)] in
lemma fw_congr (K : L D →L[ℝ] L D) (f : L D) {g g' : ℕ → E d → ℝ} (N : ℕ) (h : ∀ i ≤ N, g i = g' i) : fw K f g N = fw K f g' N := by
  induction N with
  | zero => rw [fw, fw, h 0 le_rfl]
  | succ n ih => rw [fw, fw, h _ le_rfl, ih fun i hi => h i (hi.trans n.le_succ)]

lemma fw_stop {K : L D →L[ℝ] L D} (hK : Mk K) (f : L D) {g : ℕ → E d → ℝ} {N : ℕ} (h : ∀ i > N, g i = fun _ => 1) {n : ℕ} (hn : N ≤ n) :
    It (fw K f g n) = It (fw K f g N) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [fw, h _ (by lia), mu_one, hK.int, ih]

omit [IsFiniteMeasure (m D)] in
/-- Volume of `D`. -/
lemma vol_pos [IsFiniteMeasure (m D)] (hD : IsOpen D) (hne : D.Nonempty) : 0 < It (tl D fun _ => 1) := by
  rw [It, inner_tl2 (memLp_const _) (memLp_const _)]
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  refine ENNReal.toReal_pos (hD.measure_pos volume hne).ne' ?_
  have := measure_lt_top (m D) univ
  rw [Measure.restrict_apply_univ] at this; exact this.ne

/-- The stationary chain with transition operator `K`, as a measure on sequences. -/
theorem exists_chain (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) {K : L D →L[ℝ] L D} (hK : Mk K) :
    ∃ M : ProbabilityMeasure (ℕ → closure D), ∀ N : ℕ, ∀ g : ℕ → E d → ℝ, (∀ i, Continuous (g i)) →
      ∫ w, ∏ i ∈ Finset.range (N + 1), g i (w i) ∂(M : Measure (ℕ → closure D)) =
        (It (tl D fun _ => 1))⁻¹ * It (fw K (tl D fun _ => 1) g N) := by
  have hX : IsCompact (closure D) := hb.isCompact_closure
  have : CompactSpace (closure D) := isCompact_iff_compactSpace.1 hX
  obtain ⟨x0, hx0⟩ := hne
  have hV := vol_pos hD ⟨x0, hx0⟩
  set V := It (tl D fun _ => 1)
  set f : L D := V⁻¹ • tl D fun _ => 1
  have fpos : ∀ᵐ x ∂(m D), 0 ≤ f x := by
    filter_upwards [Lp.coeFn_smul V⁻¹ (tl D fun _ => 1), tl_ae (D := D) (memLp_const (1:ℝ))] with x h1 h2
    rw [h1, Pi.smul_apply, h2]; simp [hV.le]
  let c : ℕ → SimpleFunc (E d) (E d) := SimpleFunc.approxOn id measurable_id (closure D) x0 (subset_closure hx0)
  have bdd : ∀ g : E d → ℝ, Continuous g → ∃ C, ∀ x ∈ closure D, |g x| ≤ C := fun g hg => hX.exists_bound_of_continuousOn hg.continuousOn
  choose ν h1 h2 using fun n => disc hK (c n) (X := closure D) (fun x => SimpleFunc.approxOn_mem _ _ _ _) n f fpos
  have key : ∀ n N, N ≤ n → ∀ g : ℕ → E d → ℝ, (∀ i, Continuous (g i)) →
      ∫ w, ∏ i ∈ Finset.range (N + 1), g i (w i) ∂(ν n) = It (fw K f (fun i x => g i (c n x)) N) := by
    intro n N hN g cg
    let g' : ℕ → E d → ℝ := fun i => if i ≤ N then g i else fun _ => 1
    have cg' : ∀ i, Continuous (g' i) := fun i => by
      by_cases hi : i ≤ N
      · simpa [g', hi] using cg i
      · simpa [g', hi] using continuous_const
    have := (h2 n g' cg' fun i => bdd _ (cg' i)).2
    have e : ∀ w : ℕ → closure D, ∏ i ∈ Finset.range (n + 1), g' i (w i) = ∏ i ∈ Finset.range (N + 1), g i (w i) := by
      intro w
      rw [← Finset.prod_subset (Finset.range_mono (Nat.succ_le_succ hN))]
      · exact Finset.prod_congr rfl fun i hi => by simp [g', Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)]
      · intro i _ hi
        have : ¬ i ≤ N := fun h => hi (Finset.mem_range.2 (Nat.lt_succ_of_le h))
        simp [g', this]
    simp only [e] at this
    rw [this, fw_stop hK f (N := N) (fun i hi => by simp [g', not_le.2 hi]) hN]
    congr 1
    exact fw_congr K f N fun i hi => by simp [g', hi]
  have prob : ∀ n, IsProbabilityMeasure (ν n) := fun n => by
    have := key n 0 (Nat.zero_le _) (fun _ _ => 1) fun _ => continuous_const
    simp only [Finset.prod_const_one, integral_const, smul_eq_mul, mul_one, fw, mu_one] at this
    rw [It_smul, inv_mul_cancel₀ hV.ne'] at this
    refine ⟨?_⟩
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at this; exact this
  obtain ⟨M, -, φ, hφ, hM⟩ := (isCompact_univ (X := ProbabilityMeasure (ℕ → closure D))).tendsto_subseq (x := fun n => ⟨ν n, prob n⟩) fun _ => trivial
  refine ⟨M, fun N g cg => ?_⟩
  choose C hC using fun i => bdd _ (cg i)
  have cp : Continuous fun w : ℕ → closure D => ∏ i ∈ Finset.range (N + 1), g i (w i) :=
    continuous_finsetProd _ fun i _ => by have := cg i; fun_prop
  have l1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hM) (BoundedContinuousFunction.mkOfCompact ⟨_, cp⟩)
  have mD : ∀ᵐ x ∂(m D), x ∈ D := ae_restrict_mem hD.measurableSet
  have l2 : Tendsto (fun n => fw K f (fun i x => g i (c n x)) N) atTop (𝓝 (fw K f g N)) := by
    refine fw_tendsto K f (C := C) (fun n i => ⟨((c n).map (g i)).stronglyMeasurable.aestronglyMeasurable, .of_forall fun x => hC i _ (SimpleFunc.approxOn_mem _ _ _ _)⟩)
      (fun i => ⟨(cg i).aestronglyMeasurable, ?_⟩) (fun i => ?_) N
    · filter_upwards [mD] with x hx using hC i x (subset_closure hx)
    · filter_upwards [mD] with x hx
      exact ((cg i).tendsto x).comp (SimpleFunc.tendsto_approxOn measurable_id (subset_closure hx0) (subset_closure (subset_closure hx)))
  have l3 := ((continuous_It.tendsto _).comp l2).comp hφ.tendsto_atTop
  have := tendsto_nhds_unique l1 (l3.congr' ?_)
  · change ∫ w, ∏ i ∈ Finset.range (N + 1), g i (w i) ∂(M : Measure (ℕ → closure D)) = _ at this
    rw [this, fw_smul K _ _ fun i => ⟨C i, (cg i).aestronglyMeasurable, ?_⟩, It_smul]
    filter_upwards [mD] with x hx using hC i x (subset_closure hx)
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact (key (φ n) N (hn.trans (hφ.id_le n)) g cg).symm

end Shy

/-! ## Weighted bounds -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]

/-- The transition operator `λ (λ - Δ/2)⁻¹`. -/
noncomputable def Kl (D : Set (E d)) [IsFiniteMeasure (m D)] (l : ℝ) : L D →L[ℝ] L D := l • Rs D l

lemma Rs_symm {l : ℝ} (hl : 0 < l) (f g : L D) : ⟪Rs D l f, g⟫ = ⟪f, Rs D l g⟫ := Abs.R_symm iot_le hl f g

lemma Kl_symm {l : ℝ} (hl : 0 < l) (f g : L D) : ⟪Kl D l f, g⟫ = ⟪f, Kl D l g⟫ := by
  simp only [Kl, smul_apply, inner_smul_left, inner_smul_right, Rs_symm hl, conj_trivial]

lemma Kl_mk (hD : IsOpen D) {l : ℝ} (hl : 0 < l) : Mk (Kl D l) := by
  have one : Kl D l (tl D fun _ => 1) = tl D fun _ => 1 := by
    rw [Kl, smul_apply, R_one hD hl, ← tl_smul _ (memLp_const _)]
    congr 1; funext x; field_simp
  refine ⟨fun f hf => ?_, one, fun f => ?_⟩
  · filter_upwards [R_pos hD hl hf, Lp.coeFn_smul l (Rs D l f)] with x h1 h2
    change 0 ≤ (l • Rs D l f : L D) x
    rw [h2]; exact mul_nonneg hl.le h1
  · rw [It, ← Kl_symm hl, one]; rfl

lemma Kl_norm {l : ℝ} (hl : 0 < l) (f : L D) : ‖Kl D l f‖ ≤ ‖f‖ := by
  rw [Kl, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hl]; exact Abs.R_norm iot_le hl f

omit [IsFiniteMeasure (m D)] in
lemma pow_bound {K : L D →L[ℝ] L D} (h : ∀ f, ‖K f‖ ≤ ‖f‖) (k : ℕ) (f : L D) : ‖(K ^ k) f‖ ≤ ‖f‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ']; exact (h _).trans ih

lemma Kl_pow_symm {l : ℝ} (hl : 0 < l) (k : ℕ) (f g : L D) : ⟪(Kl D l ^ k) f, g⟫ = ⟪f, (Kl D l ^ k) g⟫ := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    have e1 : (Kl D l ^ (k + 1)) f = Kl D l ((Kl D l ^ k) f) := by rw [pow_succ']; rfl
    have e2 : (Kl D l ^ (k + 1)) g = (Kl D l ^ k) (Kl D l g) := by rw [pow_succ]; rfl
    rw [e1, e2, Kl_symm hl, ih]

/-- Weighted resolvent bound (Davies' method). -/
theorem davies (hD : IsOpen D) {ψ : E d → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : ∀ x ∈ D, |ψ x| ≤ M)
    (hg : ∀ x, ∑ i, dv i ψ x ^ 2 ≤ 1) {l α : ℝ} (hl : 0 < l) (h : L D) :
    (1 - α ^ 2 / (2 * l)) * ‖mu (fun x => Real.exp (α * ψ x)) (Kl D l h)‖ ≤ ‖mu (fun x => Real.exp (α * ψ x)) h‖ := by
  have d1 : ∀ i x, |dv i ψ x| ≤ 1 := fun i x => by
    have h1 := Finset.single_le_sum (f := fun i => dv i ψ x ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have := (hg x)
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have ex : ∀ β x, x ∈ D → Real.exp (β * ψ x) ≤ Real.exp (|β| * M) := fun β x hx => by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)
  have dexp : ∀ β i x, dv i (fun x => Real.exp (β * ψ x)) x = Real.exp (β * ψ x) * (β * dv i ψ x) := fun β i x => by
    have h1 := ((hψ.differentiable (by simp) x).hasFDerivAt.const_mul β).exp
    rw [dv, h1.fderiv]; simp [dv]
  have sm : ∀ β, Sm D (fun x => Real.exp (β * ψ x)) (Real.exp (|β| * M) * (|β| + 1)) := fun β => by
    refine ⟨(Real.contDiff_exp.comp (contDiff_const.mul hψ)).contDiffOn, fun x hx => ?_, fun x hx i => ?_⟩
    · rw [abs_of_pos (Real.exp_pos _)]
      nlinarith [ex β x hx, Real.exp_pos (|β| * M), abs_nonneg β, mul_nonneg (Real.exp_pos (|β| * M)).le (abs_nonneg β)]
    · rw [dexp, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have := ex β x hx
      have h2 := d1 i x
      gcongr
      nlinarith [abs_nonneg β]
  set e : E d → ℝ := fun x => Real.exp (α * ψ x)
  have ee : ∀ x, Real.exp (2 * α * ψ x) = e x * e x := fun x => by rw [← Real.exp_add]; congr 1; ring
  have mind : ∀ x ∈ D, |e x| ≤ Real.exp (|α| * M) := fun x hx => by rw [abs_of_pos (Real.exp_pos _)]; exact ex α x hx
  have be : Bm D e (Real.exp (|α| * M)) := ⟨(sm α).meas hD, ae_restrict_of_forall_mem hD.measurableSet mind⟩
  set u := Gs D l (l • h)
  have hu : iot D u = Kl D l h := by rw [iot_G, map_smul]; rfl
  have su := sob u
  have su' := grad_iff.1 su
  have sv := prod_smooth hD (sm (2 * α)) su
  have sv' := grad_iff.1 sv
  obtain ⟨w, w1, w2⟩ := exists_H1 sv
  have key := Abs.G_spec (ι := iot D) iot_le hl (l • h) w
  rw [Abs.fm, en_tl (u := Abs.G (iot D) l (l • h)) (fun i => Lp.memLp (gr u i)) (fun i => (sv'.2 i).1) (fun i => (tl_coe _).symm) w2, w1] at key
  have hW := mu_ae be (Kl D l h)
  have hH := mu_ae be h
  set W := mu e (Kl D l h)
  set Hh := mu e h
  have hu' : Abs.G (iot D) l (l • h) = u := rfl
  rw [hu'] at key
  have e1 : ⟪iot D u, tl D fun x => Real.exp (2 * α * ψ x) * iot D u x⟫ = ‖W‖ ^ 2 := by
    have t := inner_tl2 su'.1 sv'.1
    rw [tl_coe] at t
    rw [← real_inner_self_eq_norm_sq, inner_L W W, t]
    refine integral_congr_ae ?_
    filter_upwards [hW] with x hx
    rw [hx, ee, hu]; ring
  have e2 : ⟪l • h, tl D fun x => Real.exp (2 * α * ψ x) * iot D u x⟫ = l * ⟪Hh, W⟫ := by
    have t := inner_tl2 (Lp.memLp h) sv'.1
    rw [tl_coe] at t
    rw [inner_smul_left, conj_trivial, inner_L Hh W, t]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hW, hH] with x hx hx'
    rw [hx, hx', ee, hu]; ring
  have e3 : -(α ^ 2 * ‖W‖ ^ 2) ≤ ∫ x in D, ∑ i, gr u i x * (Real.exp (2 * α * ψ x) * gr u i x + dv i (fun x => Real.exp (2 * α * ψ x)) x * iot D u x) := by
    rw [← real_inner_self_eq_norm_sq, inner_L W W, ← integral_const_mul, ← integral_neg]
    refine integral_mono_ae ?_ ?_ ?_
    · exact (((Lp.memLp W).integrable_mul (Lp.memLp W)).const_mul _).neg
    · exact integrable_finsetSum _ fun i _ => (Lp.memLp (gr u i)).integrable_mul (sv'.2 i).1
    · filter_upwards [hW] with x hx
      simp only [dexp]
      simp only [hx, ee, ← hu]
      have : ∑ i, gr u i x * (e x * e x * gr u i x + e x * e x * (2 * α * dv i ψ x) * iot D u x)
          = e x ^ 2 * (∑ i, (gr u i x + α * iot D u x * dv i ψ x) ^ 2 - α ^ 2 * iot D u x ^ 2 * ∑ i, dv i ψ x ^ 2) := by
        rw [Finset.mul_sum (a := α ^ 2 * iot D u x ^ 2), ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      have p1 : 0 ≤ ∑ i, (gr u i x + α * iot D u x * dv i ψ x) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have p2 : α ^ 2 * iot D u x ^ 2 * ∑ i, dv i ψ x ^ 2 ≤ α ^ 2 * iot D u x ^ 2 := mul_le_of_le_one_right (by positivity) (hg x)
      nlinarith [mul_nonneg (sq_nonneg (e x)) p1, mul_le_mul_of_nonneg_left p2 (sq_nonneg (e x))]
  rw [e1, e2] at key
  have cs := real_inner_le_norm Hh W
  have k2 : (l - α ^ 2 / 2) * ‖W‖ ^ 2 ≤ l * (‖Hh‖ * ‖W‖) := by nlinarith
  have k3 : (1 - α ^ 2 / (2 * l)) * ‖W‖ ^ 2 ≤ ‖Hh‖ * ‖W‖ := by
    have : (1 - α ^ 2 / (2 * l)) = (l - α ^ 2 / 2) / l := by field_simp
    rw [this, div_mul_eq_mul_div, div_le_iff₀ hl]; linarith
  rcases (norm_nonneg W).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    calc _ = (1 - α ^ 2 / (2 * l)) * ‖W‖ ^ 2 := by ring
      _ ≤ _ := k3

/-- Exponential moment of increments over `k` steps. -/
theorem exp_moment (hD : IsOpen D) {ψ : E d → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : ∀ x ∈ D, |ψ x| ≤ M)
    (hg : ∀ x, ∑ i, dv i ψ x ^ 2 ≤ 1) {l α : ℝ} (hl : 0 < l) {k : ℕ} (hk : 0 < k) (hα : α ^ 2 = l / k) :
    It (mu (fun x => Real.exp (α * ψ x)) ((Kl D l ^ k) (mu (fun x => Real.exp (-α * ψ x)) (tl D fun _ => 1)))) ≤
      2 * It (tl D fun _ => 1) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have mind : ∀ β, Bm D (fun x => Real.exp (β * ψ x)) (Real.exp (|β| * M)) := fun β =>
    ⟨(Real.continuous_exp.comp (continuous_const.mul hψ.continuous)).aestronglyMeasurable, ae_restrict_of_forall_mem hD.measurableSet fun x hx => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)⟩
  set c := 1 - α ^ 2 / (2 * l)
  have hc : c = 1 - 1 / (2 * k) := by simp only [c, hα]; field_simp
  have hc0 : 0 ≤ c := by
    rw [hc, sub_nonneg, div_le_one (by positivity)]; linarith
  have it : ∀ j : ℕ, ∀ h : L D, c ^ j * ‖mu (fun x => Real.exp (α * ψ x)) ((Kl D l ^ j) h)‖ ≤ ‖mu (fun x => Real.exp (α * ψ x)) h‖ := by
    intro j
    induction j with
    | zero => intro h; simp
    | succ j ih =>
      intro h
      rw [pow_succ' (Kl D l), mul_apply_eq_comp, pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (davies hD hψ hM hg hl _) (pow_nonneg hc0 j)).trans (ih h)
  have h1 := it k (mu (fun x => Real.exp (-α * ψ x)) (tl D fun _ => 1))
  have h2 : mu (fun x => Real.exp (α * ψ x)) (mu (fun x => Real.exp (-α * ψ x)) (tl D fun _ => 1)) = tl D fun _ => 1 := by
    refine Lp.ext ?_
    filter_upwards [mu_ae (mind α) (mu (fun x => Real.exp (-α * ψ x)) (tl D fun _ => 1)), mu_ae (mind (-α)) (tl D fun _ => 1)] with x a b
    rw [a, b, ← mul_assoc, ← Real.exp_add]; simp
  rw [h2] at h1
  have h3 : (1:ℝ) / 2 ≤ c ^ k := by
    have := one_add_mul_le_pow (a := -(1 / (2 * (k:ℝ)))) (by
      have : 1 / (2 * (k:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith) k
    rw [hc, sub_eq_add_neg]
    refine le_trans (le_of_eq ?_) this
    field_simp; norm_num
  set N := ‖mu (fun x => Real.exp (α * ψ x)) ((Kl D l ^ k) (mu (fun x => Real.exp (-α * ψ x)) (tl D fun _ => 1)))‖
  have h4 : N ≤ 2 * ‖tl D fun _ => 1‖ := by
    have : 1 / 2 * N ≤ c ^ k * N := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    linarith
  have h5 := real_inner_le_norm (tl D fun _ => 1) (mu (fun x => Real.exp (α * ψ x)) ((Kl D l ^ k) (mu (fun x => Real.exp (-α * ψ x)) (tl D fun _ => 1))))
  rw [It, It, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (tl D fun _ => 1)]

end Shy

/-! ## Fourth moments of increments -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace
open OMA.S_burdzy_kendall_shy_couplings_rigid

variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]

/-- `M` is the law of the stationary chain with transition operator `K`. -/
def IsCh (K : L D →L[ℝ] L D) (M : Measure (ℕ → closure D)) : Prop :=
  IsProbabilityMeasure M ∧ ∀ N : ℕ, ∀ g : ℕ → E d → ℝ, (∀ i, Continuous (g i)) →
      ∫ w, ∏ i ∈ Finset.range (N + 1), g i (w i) ∂M = (It (tl D fun _ => 1))⁻¹ * It (fw K (tl D fun _ => 1) g N)

omit [IsFiniteMeasure (m D)] in
lemma cont_Bm (hD : IsOpen D) (hb : Bornology.IsBounded D) {g : E d → ℝ} (hg : Continuous g) : ∃ C, Bm D g C := by
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, hg.aestronglyMeasurable, ae_restrict_of_forall_mem hD.measurableSet fun x hx => hC x (subset_closure hx)⟩

lemma Bm.memLp {g : E d → ℝ} {C : ℝ} (h : Bm D g C) {p : ℝ≥0∞} : MemLp g p (m D) := memLp_bdd h.meas h.bd

lemma It_mu {g : E d → ℝ} {C : ℝ} (h : Bm D g C) (f : L D) : It (mu g f) = ⟪tl D g, f⟫ := by
  rw [It_eq, inner_tl h.memLp]
  exact integral_congr_ae (mu_ae h f)

omit [IsFiniteMeasure (m D)] in
lemma mu_mu {g g' : E d → ℝ} {C C' : ℝ} (h : Bm D g C) (h' : Bm D g' C') (f : L D) :
    mu (fun x => g x * g' x) f = mu g (mu g' f) := by
  have h2 : Bm D (fun x => g x * g' x) (C * C') := ⟨h.meas.mul h'.meas, by
    filter_upwards [h.bd, h'.bd] with x a b
    rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)⟩
  refine Lp.ext ?_
  filter_upwards [mu_ae h2 f, mu_ae h (mu g' f), mu_ae h' f] with x h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

lemma fw_ones {K : L D →L[ℝ] L D} (hK : Mk K) {g : ℕ → E d → ℝ} (N : ℕ) (h : ∀ i < N, g i = fun _ => 1) :
    fw K (tl D fun _ => 1) g N = mu (g N) (tl D fun _ => 1) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [fw, ih fun i hi => h i (by lia), h N (by lia), mu_one, hK.one]

/-- Appending one more observation `k` steps later. -/
theorem chain_append (hD : IsOpen D) (hb : Bornology.IsBounded D) {K : L D →L[ℝ] L D} {M : Measure (ℕ → closure D)} (hM : IsCh K M)
    {g : ℕ → E d → ℝ} (cg : ∀ i, Continuous (g i)) {φ : E d → ℝ} (cφ : Continuous φ) (N k : ℕ) :
    ∫ w, (∏ i ∈ Finset.range (N + 1), g i (w i)) * φ (w (N + k)) ∂M =
      (It (tl D fun _ => 1))⁻¹ * ⟪tl D φ, (K ^ k) (fw K (tl D fun _ => 1) g N)⟫ := by
  obtain ⟨C, hC⟩ := cont_Bm hD hb cφ
  set f := tl D fun _ => 1
  cases k with
  | zero =>
    let g' : ℕ → E d → ℝ := fun i x => if i = N then φ x * g i x else g i x
    have cg' : ∀ i, Continuous (g' i) := fun i => by
      by_cases hi : i = N
      · simp only [g', hi, if_true]; exact cφ.mul (cg N)
      · simp only [g', hi, if_false]; exact cg i
    have := hM.2 N g' cg'
    have e : ∀ w : ℕ → closure D, ∏ i ∈ Finset.range (N + 1), g' i (w i) = (∏ i ∈ Finset.range (N + 1), g i (w i)) * φ (w (N + 0)) := by
      intro w
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : ∏ i ∈ Finset.range N, g' i (w i) = ∏ i ∈ Finset.range N, g i (w i) :=
        Finset.prod_congr rfl fun i hi => by simp [g', (Finset.mem_range.1 hi).ne]
      rw [h1]; simp [g']; ring
    simp only [e] at this
    rw [this]; congr 1
    have h2 : fw K f g' N = mu φ (fw K f g N) := by
      obtain ⟨C', hC'⟩ := cont_Bm hD hb (cg N)
      have e2 : g' N = fun x => φ x * g N x := by funext x; simp [g']
      cases N with
      | zero => rw [fw, fw, e2, mu_mu hC hC']
      | succ N =>
        rw [fw, fw, e2, mu_mu hC hC', fw_congr K f N fun i hi => ?_]
        funext x; simp [g', show i ≠ N + 1 by lia]
    rw [h2, It_mu hC, pow_zero]; rfl
  | succ k =>
    let g' : ℕ → E d → ℝ := fun i => if i ≤ N then g i else if i = N + (k + 1) then φ else fun _ => 1
    have cg' : ∀ i, Continuous (g' i) := fun i => by
      simp only [g']; split_ifs
      · exact cg i
      · exact cφ
      · exact continuous_const
    have := hM.2 (N + (k + 1)) g' cg'
    have e : ∀ w : ℕ → closure D, ∏ i ∈ Finset.range (N + (k + 1) + 1), g' i (w i) = (∏ i ∈ Finset.range (N + 1), g i (w i)) * φ (w (N + (k + 1))) := by
      intro w
      rw [Finset.prod_range_succ]
      have h1 : ∏ i ∈ Finset.range (N + (k + 1)), g' i (w i) = ∏ i ∈ Finset.range (N + 1), g i (w i) := by
        rw [← Finset.prod_subset (Finset.range_mono (show N + 1 ≤ N + (k + 1) by lia))]
        · exact Finset.prod_congr rfl fun i hi => by simp [g', Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)]
        · intro i hi hi'
          have a1 : ¬ i ≤ N := fun h => hi' (Finset.mem_range.2 (Nat.lt_succ_of_le h))
          have a2 : i ≠ N + (k + 1) := (Finset.mem_range.1 hi).ne
          simp only [g', if_neg a1, if_neg a2]
      rw [h1]; simp [g']
    simp only [e] at this
    rw [this]; congr 1
    have h2 : ∀ j ≤ k, fw K f g' (N + j) = (K ^ j) (fw K f g N) := by
      intro j hj
      induction j with
      | zero => exact fw_congr K f N fun i hi => by simp [g', hi]
      | succ j ih =>
        have : g' (N + j + 1) = fun _ => 1 := by
          simp only [g', show ¬ (N + j + 1 ≤ N) by lia, show ¬ (N + j + 1 = N + (k + 1)) by lia, if_false]
        rw [← add_assoc, fw, this, mu_one, ih (by lia), pow_succ']; rfl
    have h3 : g' (N + k + 1) = φ := by simp [g', add_assoc]
    rw [← add_assoc, fw, h3, It_mu hC, h2 k le_rfl, pow_succ']; rfl

omit [IsFiniteMeasure (m D)] in
/-- Observations at finitely many times, possibly with repetitions. -/
lemma chain_family {ι : Type*} [Fintype ι] (idx : ι → ℕ) (γ : ι → E d → ℝ) {N : ℕ} (hN : ∀ a, idx a ≤ N) (w : ℕ → closure D) :
    ∏ i ∈ Finset.range (N + 1), (∏ a with idx a = i, γ a (w i)) = ∏ a, γ a (w (idx a)) := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1)) (g := idx) fun a _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hN a))]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

lemma fw_bound (hD : IsOpen D) {l : ℝ} (hl : 0 < l) {g : ℕ → E d → ℝ} (hg : ∀ i, Bm D (g i) 1) (N : ℕ) :
    ∀ᵐ x ∂(m D), |fw (Kl D l) (tl D fun _ => 1) g N x| ≤ 1 := by
  have st : ∀ i, ∀ f : L D, (∀ᵐ x ∂(m D), |f x| ≤ 1) → ∀ᵐ x ∂(m D), |mu (g i) f x| ≤ 1 := fun i f hf => by
    filter_upwards [hf, (hg i).bd, mu_ae (hg i) f] with x a b c
    rw [c, abs_mul]; exact mul_le_one₀ b (abs_nonneg _) a
  induction N with
  | zero =>
    refine st 0 _ ?_
    filter_upwards [tl_ae (D := D) (memLp_const (1:ℝ))] with x hx
    rw [hx]; simp
  | succ N ih =>
    refine st _ _ ?_
    filter_upwards [R_bdd hD hl ih, Lp.coeFn_smul l (Rs D l (fw (Kl D l) (tl D fun _ => 1) g N))] with x a b
    change |(l • Rs D l _ : L D) x| ≤ 1
    rw [b, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hl]
    calc _ ≤ l * (1 / l) := by gcongr
      _ = 1 := by field_simp

omit [IsFiniteMeasure (m D)] in
lemma coord_smooth (j : Fin d) : ContDiff ℝ ∞ (fun x : E d => x j) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

omit [IsFiniteMeasure (m D)] in
lemma dv_coord (i j : Fin d) (x : E d) : dv i (fun x : E d => x j) x = if i = j then 1 else 0 := by
  have : fderiv ℝ (fun x : E d => x j) x = EuclideanSpace.proj (𝕜 := ℝ) j := (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv
  rw [dv, this]; simp [eq_comm]

/-- Fourth moments of the increments of the chain. -/
theorem fourth (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) {l : ℝ} (hl : 0 < l) {M : Measure (ℕ → closure D)}
    (hM : IsCh (Kl D l) M) (i k : ℕ) :
    ∫ w, ‖(w (i + k) : E d) - w i‖ ^ 4 ∂M ≤ 96 * d ^ 2 * (k / l) ^ 2 := by
  have hX : CompactSpace (closure D) := isCompact_iff_compactSpace.1 hb.isCompact_closure
  have := hM.1
  have hV := vol_pos hD hne
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ci : ∀ {F : (ℕ → closure D) → ℝ}, Continuous F → Integrable F M := fun hF => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact Integrable.of_bound hF.aestronglyMeasurable C (.of_forall fun x => hC x trivial)
  set α := √(l / k)
  have hα : α ^ 2 = l / k := Real.sq_sqrt (by positivity)
  have em : ∀ j : Fin d, ∀ β : ℝ, β ^ 2 = l / k → ∫ w, Real.exp (β * ((w (i + k) : E d) j - (w i : E d) j)) ∂M ≤ 2 := by
    intro j β hβ
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (f := fun x : E d => x j) (coord_smooth j).continuous.continuousOn
    let g : ℕ → E d → ℝ := fun a => if a = i then fun x => Real.exp (-β * x j) else fun _ => 1
    have cc : ∀ c : ℝ, Continuous fun x : E d => Real.exp (c * x j) := fun c => by
      have := (coord_smooth j).continuous; fun_prop
    have cg : ∀ a, Continuous (g a) := fun a => by
      simp only [g]; split_ifs
      · exact cc _
      · exact continuous_const
    have h1 := chain_append hD hb hM cg (cc β) i k
    have h2 : ∀ w : ℕ → closure D, (∏ a ∈ Finset.range (i + 1), g a (w a)) * Real.exp (β * (w (i + k) : E d) j) =
        Real.exp (β * ((w (i + k) : E d) j - (w i : E d) j)) := fun w => by
      rw [Finset.prod_range_succ, Finset.prod_eq_one fun a ha => by simp [g, (Finset.mem_range.1 ha).ne]]
      simp only [g, if_true, one_mul]
      rw [← Real.exp_add]; congr 1; ring
    simp only [h2] at h1
    rw [h1, fw_ones (Kl_mk hD hl) i fun a ha => by simp [g, ha.ne]]
    obtain ⟨C', hC'⟩ := cont_Bm hD hb (cc β)
    have h3 := exp_moment hD (ψ := fun x : E d => x j) (coord_smooth j) (fun x hx => hC x (subset_closure hx)) (fun x => by
      simp [dv_coord]) hl hk hβ
    rw [It_mu hC'] at h3
    rw [inv_mul_le_iff₀ hV]
    simp only [g, if_true]
    linarith
  have cj : ∀ j : Fin d, Continuous fun w : ℕ → closure D => (w (i + k) : E d) j - (w i : E d) j := fun j => by
    have := (coord_smooth j).continuous; fun_prop
  have four : ∀ j : Fin d, ∫ w, ((w (i + k) : E d) j - (w i : E d) j) ^ 4 ∂M ≤ 96 * (k / l) ^ 2 := by
    intro j
    have pt : ∀ y : ℝ, y ^ 4 ≤ 24 * (Real.exp y + Real.exp (-y)) := fun y => by
      have h1 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 4
      have h2 : |y| ^ 4 = y ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
      rw [h2] at h1
      have h3 : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
        rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [Real.exp_pos y, Real.exp_pos (-y)]
      have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h4] at h1; linarith
    have h1 : ∫ w, α ^ 4 * ((w (i + k) : E d) j - (w i : E d) j) ^ 4 ∂M ≤ ∫ w, 24 * (Real.exp (α * ((w (i + k) : E d) j - (w i : E d) j)) + Real.exp (-α * ((w (i + k) : E d) j - (w i : E d) j))) ∂M := by
      refine integral_mono (ci ?_) (ci ?_) fun w => ?_
      · have := cj j; fun_prop
      · have := cj j; fun_prop
      · have := pt (α * ((w (i + k) : E d) j - (w i : E d) j))
        rw [mul_pow] at this; rw [neg_mul]; exact this
    rw [integral_const_mul, integral_const_mul, integral_add (ci (by have := cj j; fun_prop)) (ci (by have := cj j; fun_prop))] at h1
    have h2 := em j α hα
    have h3 := em j (-α) (by rw [neg_sq, hα])
    have h4 : α ^ 4 = (l / k) ^ 2 := by rw [← hα]; ring
    rw [h4] at h1
    have h5 : (l / k) ^ 2 * (k / l) ^ 2 = 1 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ (96:ℝ))) (sq_nonneg (k / l))
    calc _ = (k / l) ^ 2 * ((l / k) ^ 2 * ∫ w, ((w (i + k) : E d) j - (w i : E d) j) ^ 4 ∂M) := by rw [← mul_assoc, mul_comm ((k / l) ^ 2), h5, one_mul]
      _ ≤ _ := h6
      _ = _ := by ring
  have pt : ∀ w : ℕ → closure D, ‖(w (i + k) : E d) - w i‖ ^ 4 ≤ d * ∑ j, ((w (i + k) : E d) j - (w i : E d) j) ^ 4 := fun w => by
    have h1 : ‖(w (i + k) : E d) - w i‖ ^ 4 = (∑ j, ((w (i + k) : E d) j - (w i : E d) j) ^ 2) ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, EuclideanSpace.norm_sq_eq]; simp
    rw [h1]
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ((w (i + k) : E d) j - (w i : E d) j) ^ 2)
    simpa [← pow_mul] using h2
  calc _ ≤ ∫ w, d * ∑ j, ((w (i + k) : E d) j - (w i : E d) j) ^ 4 ∂M := by
        refine integral_mono (ci (by fun_prop)) (ci ?_) pt
        have := cj
        exact continuous_const.mul (continuous_finsetSum _ fun j _ => (cj j).pow 4)
    _ = d * ∑ j, ∫ w, ((w (i + k) : E d) j - (w i : E d) j) ^ 4 ∂M := by
        rw [integral_const_mul]; congr 1; exact integral_finsetSum _ fun j _ => ci ((cj j).pow 4)
    _ ≤ d * ∑ _j : Fin d, 96 * (k / l) ^ 2 := by gcongr with j _; exact four j
    _ = _ := by simp; ring

end Shy

/-! ## Dyadic interpolation -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal BigOperators NNRat

/-- Dyadic times. -/
noncomputable def dy (m k : ℕ) : ℚ≥0 := (k : ℚ≥0) / 2 ^ m

lemma dy_succ (m k : ℕ) : dy (m + 1) (2 * k) = dy m k := by
  simp only [dy, pow_succ]; push_cast; field_simp

/-- Rounding down to the dyadic grid. -/
noncomputable def fl (m : ℕ) (t : ℝ≥0) : ℕ := ⌊t * 2 ^ m⌋₊

lemma fl_succ (m : ℕ) (t : ℝ≥0) : fl (m + 1) t = 2 * fl m t ∨ fl (m + 1) t = 2 * fl m t + 1 := by
  have h1 : (fl m t : ℝ≥0) ≤ t * 2 ^ m := Nat.floor_le (by positivity)
  have h2 : t * 2 ^ m < fl m t + 1 := Nat.lt_floor_add_one _
  have h3 : 2 * fl m t ≤ fl (m + 1) t := Nat.le_floor (by
    push_cast
    calc (2:ℝ≥0) * fl m t ≤ 2 * (t * 2 ^ m) := by gcongr
      _ = _ := by ring)
  have h4 : fl (m + 1) t < 2 * fl m t + 2 := (Nat.floor_lt (by positivity)).2 (by
    push_cast
    calc t * 2 ^ (m + 1) = 2 * (t * 2 ^ m) := by ring
      _ < 2 * (fl m t + 1) := by gcongr
      _ = _ := by ring)
  lia

lemma fl_le (m N : ℕ) {t : ℝ≥0} (h : t ≤ N) : fl m t ≤ N * 2 ^ m := by
  refine Nat.floor_le_of_le ?_
  push_cast; gcongr

lemma fl_near (m : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (h : (t:ℝ) - s ≤ (1 / 2) ^ m) : fl m t = fl m s ∨ fl m t = fl m s + 1 := by
  have h1 : fl m s ≤ fl m t := Nat.floor_le_floor (by gcongr)
  have h2 : s * 2 ^ m < fl m s + 1 := Nat.lt_floor_add_one _
  have h4 : fl m t < fl m s + 2 := (Nat.floor_lt (by positivity)).2 (by
    have h5 : (t:ℝ) * 2 ^ m ≤ s * 2 ^ m + 1 := by
      have : (t:ℝ) ≤ s + (1 / 2) ^ m := by linarith
      calc (t:ℝ) * 2 ^ m ≤ (s + (1 / 2) ^ m) * 2 ^ m := by gcongr
        _ = s * 2 ^ m + 1 := by rw [add_mul, ← mul_pow]; norm_num
    have h2' : (s:ℝ) * 2 ^ m < fl m s + 1 := by exact_mod_cast h2
    have : (t:ℝ) * 2 ^ m < fl m s + 2 := by linarith
    exact_mod_cast this)
  lia

variable {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]

def GoodP (x : ℚ≥0 → F) : Prop := ∃ m0 : ℕ, ∀ m ≥ m0, ∀ k ≤ m * 2 ^ m, ‖x (dy m (k + 1)) - x (dy m k)‖ ≤ (9 / 10 : ℝ) ^ m

/-- Dyadic increments that decay geometrically give a continuous limit. -/
theorem good_limit {x : ℚ≥0 → F} (h : GoodP x) :
    ∃ z : C(ℝ≥0, F), ∀ t, Tendsto (fun m => x (dy m (fl m t))) atTop (𝓝 (z t)) := by
  obtain ⟨m0, hm0⟩ := h
  have step : ∀ (N : ℕ) (t : ℝ≥0), t ≤ N → ∀ m ≥ max m0 N, dist (x (dy m (fl m t))) (x (dy (m + 1) (fl (m + 1) t))) ≤ (9 / 10 : ℝ) ^ m := by
    intro N t ht m hm
    rw [← dy_succ m, dist_comm, dist_eq_norm]
    rcases fl_succ m t with e | e
    · rw [e, sub_self, norm_zero]; positivity
    · rw [e]
      refine (hm0 (m + 1) (by have := le_max_left m0 N; lia) _ ?_).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) m.le_succ)
      calc 2 * fl m t ≤ 2 * (N * 2 ^ m) := by have := fl_le m N ht; gcongr
        _ = N * 2 ^ (m + 1) := by ring
        _ ≤ _ := by have := le_max_right m0 N; gcongr; lia
  have lim : ∀ t : ℝ≥0, ∃ z, Tendsto (fun m => x (dy m (fl m t))) atTop (𝓝 z) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have : CauchySeq fun n => x (dy (n + max m0 N) (fl (n + max m0 N) t)) := by
      refine cauchySeq_of_le_geometric (9 / 10) 1 (by norm_num) fun n => ?_
      rw [show n + 1 + max m0 N = n + max m0 N + 1 by ring, one_mul]
      exact (step N t hN _ (by lia)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia))
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete this
    exact ⟨z, (tendsto_add_atTop_iff_nat _).1 hz⟩
  choose z hz using lim
  have close : ∀ (N : ℕ) (t : ℝ≥0), t ≤ N → ∀ m ≥ max m0 N, dist (x (dy m (fl m t))) (z t) ≤ 10 * (9 / 10 : ℝ) ^ m := by
    intro N t ht m hm
    have h1 := dist_le_of_le_geometric_of_tendsto₀ (9 / 10) ((9 / 10 : ℝ) ^ m) (by norm_num)
      (f := fun n => x (dy (n + m) (fl (n + m) t))) (fun n => by
        have := step N t ht (n + m) (by lia)
        rw [show n + 1 + m = n + m + 1 by ring, ← pow_add, add_comm m n]; exact this) ((tendsto_add_atTop_iff_nat m).2 (hz t))
    simp only [zero_add] at h1
    refine h1.trans (le_of_eq ?_); ring
  have key : ∀ (N : ℕ) (s t : ℝ≥0), s ≤ t → t ≤ N → ∀ m ≥ max m0 N, (t:ℝ) - s ≤ (1 / 2) ^ m → dist (z s) (z t) ≤ 21 * (9 / 10 : ℝ) ^ m := by
    intro N s t hst ht m hm hd
    have h1 := close N s (hst.trans ht) m hm
    have h2 := close N t ht m hm
    have h3 : dist (x (dy m (fl m s))) (x (dy m (fl m t))) ≤ (9 / 10 : ℝ) ^ m := by
      rcases fl_near m hst hd with e | e
      · rw [e, dist_self]; positivity
      · rw [e, dist_comm, dist_eq_norm]
        refine hm0 m (by have := le_max_left m0 N; lia) _ ((fl_le m N (hst.trans ht)).trans ?_)
        have := le_max_right m0 N; gcongr; lia
    have := dist_triangle4 (z s) (x (dy m (fl m s))) (x (dy m (fl m t))) (z t)
    rw [dist_comm] at h1; linarith
  refine ⟨⟨z, continuous_iff_continuousAt.2 fun t => ?_⟩, hz⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (t + 1)
  have hs : Tendsto (fun m : ℕ => 21 * (9 / 10 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9 / 10) (by norm_num)).const_mul 21
  obtain ⟨m, hm1, hm2⟩ := (((tendsto_order.1 hs).2 ε hε).and (eventually_ge_atTop (max m0 N))).exists
  refine ⟨min 1 ((1 / 2) ^ m), by positivity, fun {s} hst => ?_⟩
  rw [NNReal.dist_eq] at hst
  have h1 := hst.trans_le (min_le_left _ _)
  have h2 := hst.trans_le (min_le_right _ _)
  have hN' : (t:ℝ) + 1 ≤ N := by exact_mod_cast hN
  rcases le_total s t with h | h
  · refine (key N s t h (le_trans (by simp) hN) m hm2 ?_).trans_lt hm1
    rw [abs_sub_comm] at h2; exact (le_abs_self _).trans h2.le
  · rw [dist_comm]
    refine (key N t s h ?_ m hm2 ((le_abs_self _).trans h2.le)).trans_lt hm1
    have : (s:ℝ) ≤ N := by linarith [le_abs_self ((s:ℝ) - t)]
    exact_mod_cast this

end Shy

/-! ## Continuous versions -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal BigOperators NNRat
open OMA.S_burdzy_kendall_shy_couplings_rigid

instance (d : ℕ) : BorelSpace (Paths d) := ⟨rfl⟩

/-- The Borel sets of path space are generated by the evaluations. -/
theorem meas_paths {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → Paths d} (h : ∀ t, Measurable fun ω => Z ω t) : Measurable Z := by
  have hb : (pathMeasurable d) = MeasurableSpace.generateFrom {s | ∃ K : Set ℝ≥0, IsCompact K ∧ ∃ U : Set (E d), IsOpen U ∧ {f : Paths d | MapsTo f K U} = s} := by
    refine borel_eq_generateFrom_of_subbasis ?_
    rw [ContinuousMap.compactOpen_eq]; congr 1
  rw [hb]
  refine measurable_generateFrom ?_
  rintro _ ⟨K, hK, U, hU, rfl⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense K
  have : Z ⁻¹' {f : Paths d | MapsTo f K U} = ⋃ n : ℕ, ⋂ q ∈ S, {ω | ((n:ℝ≥0∞) + 1)⁻¹ ≤ infEDist (Z ω q) Uᶜ} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_iInter]
    have cc : Continuous fun x : K => infEDist (Z ω x) Uᶜ := continuous_infEDist.comp ((Z ω).continuous.comp continuous_subtype_val)
    constructor
    · intro hm
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, fun q => (notMem_empty _ q.2).elim⟩
      · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (f := fun x => infEDist (Z ω x) Uᶜ) (continuous_infEDist.comp (Z ω).continuous).continuousOn
        have hpos : infEDist (Z ω x0) Uᶜ ≠ 0 := fun h0 => by
          have := mem_closure_iff_infEDist_zero.2 h0
          rw [hU.isClosed_compl.closure_eq] at this
          exact this (hm hx0)
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos
        refine ⟨n, fun q _ => le_trans ?_ (hmin q.2)⟩
        exact le_trans (ENNReal.inv_le_inv.2 (by simp)) hn.le
    · rintro ⟨n, hn⟩ x hx
      have hcl : IsClosed {x : K | ((n:ℝ≥0∞) + 1)⁻¹ ≤ infEDist (Z ω x) Uᶜ} := isClosed_le continuous_const cc
      have h1 := hcl.closure_subset_iff.2 hn (hSd ⟨x, hx⟩)
      by_contra hc
      have h2 : infEDist (Z ω x) Uᶜ = 0 := infEDist_zero_of_mem hc
      simp only [mem_ofPred_eq, h2] at h1
      simp at h1
  rw [this]
  refine .iUnion fun n => .biInter hSc fun q _ => ?_
  exact measurableSet_le measurable_const (continuous_infEDist.measurable.comp (h q))

lemma sum_aux (C : ℝ) : Summable fun m : ℕ => (m * 2 ^ m + 1) * (C * (1 / 2 ^ m) ^ 2 / ((9 / 10 : ℝ) ^ m) ^ 4) := by
  have h1 : Summable fun m : ℕ => ((m:ℝ) * (5000 / 6561) ^ m + (2500 / 6561) ^ m) * C := by
    refine Summable.mul_right _ (.add ?_ (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (5000 / 6561 : ℝ)) (by norm_num [abs_lt])
  refine h1.congr fun m => ?_
  have e1 : (5000 / 6561 : ℝ) ^ m = 2 ^ m * ((1 / 2 ^ m) ^ 2 / ((9 / 10 : ℝ) ^ m) ^ 4) := by
    rw [one_div, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm m 4, pow_mul, pow_mul, ← div_pow, ← mul_pow]; norm_num
  have e2 : (2500 / 6561 : ℝ) ^ m = ((1 / 2 ^ m) ^ 2 / ((9 / 10 : ℝ) ^ m) ^ 4) := by
    rw [one_div, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm m 4, pow_mul, pow_mul, ← div_pow]; norm_num
  rw [e1, e2]; ring

lemma dy_real (m k : ℕ) : ((dy m k : ℚ≥0) : ℝ) = k / 2 ^ m := by simp [dy]

/-- Continuous version of a process with small fourth moments. -/
theorem kolm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {x : Ω → ℚ≥0 → E d}
    (mx : ∀ q, Measurable fun ω => x ω q) {B C : ℝ} (hB : ∀ ω q, ‖x ω q‖ ≤ B)
    (hC : ∀ q r : ℚ≥0, ∫ ω, ‖x ω q - x ω r‖ ^ 4 ∂Q ≤ C * ((q:ℝ) - r) ^ 2) :
    ∃ Z : Ω → Paths d, Measurable Z ∧ ∀ᵐ ω ∂Q, ∀ q : ℚ≥0, Z ω (q : ℝ≥0) = x ω q := by
  classical
  have mn : ∀ q r, Measurable fun ω => ‖x ω q - x ω r‖ ^ 4 := fun q r => ((mx q).sub (mx r)).norm.pow_const 4
  have int4 : ∀ q r, Integrable (fun ω => ‖x ω q - x ω r‖ ^ 4) Q := fun q r => by
    refine .of_bound (mn q r).aestronglyMeasurable ((B + B) ^ 4) (.of_forall fun ω => ?_)
    rw [norm_pow, norm_norm]; gcongr; exact (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _))
  have hC0 : 0 ≤ C := by
    have := (integral_nonneg fun ω => by positivity).trans (hC 1 0); simpa using this
  let bad : ℕ → Set Ω := fun m => ⋃ k ∈ Finset.range (m * 2 ^ m + 1), {ω | ((9 / 10 : ℝ) ^ m) ^ 4 ≤ ‖x ω (dy m (k + 1)) - x ω (dy m k)‖ ^ 4}
  have hbad : ∀ m, Q (bad m) ≤ ENNReal.ofReal ((m * 2 ^ m + 1) * (C * (1 / 2 ^ m) ^ 2 / ((9 / 10 : ℝ) ^ m) ^ 4)) := fun m => by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ k, Q {ω | ((9 / 10 : ℝ) ^ m) ^ 4 ≤ ‖x ω (dy m (k + 1)) - x ω (dy m k)‖ ^ 4} ≤ ENNReal.ofReal (C * (1 / 2 ^ m) ^ 2 / ((9 / 10 : ℝ) ^ m) ^ 4) := fun k => by
      have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => by positivity) (int4 (dy m (k + 1)) (dy m k)) (((9 / 10 : ℝ) ^ m) ^ 4)
      have h3 := h2.trans (hC _ _)
      rw [dy_real, dy_real] at h3
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine h3.trans (le_of_eq ?_)
      push_cast; ring
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [← ENNReal.ofReal_natCast]; push_cast; exact le_rfl
  have good : ∀ᵐ ω ∂Q, GoodP (x ω) := by
    have h1 : ∑' m, Q (bad m) ≠ ∞ := ne_top_of_le_ne_top (sum_aux C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbad)
    have h2 := ae_eventually_notMem h1
    filter_upwards [h2] with ω hω
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 hω
    refine ⟨m0, fun m hm k hk => ?_⟩
    by_contra hc
    refine hm0 m hm (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) ?_)
    exact pow_le_pow_left₀ (by positivity) (not_le.1 hc).le 4
  let gd : Set Ω := {ω | GoodP (x ω)}
  have mgd : MeasurableSet gd := by
    have : gd = ⋃ m0 : ℕ, ⋂ m : ℕ, ⋂ _ : m ≥ m0, ⋂ k : ℕ, ⋂ _ : k ≤ m * 2 ^ m, {ω | ‖x ω (dy m (k + 1)) - x ω (dy m k)‖ ≤ (9 / 10 : ℝ) ^ m} := by
      ext ω; simp [gd, GoodP]
    rw [this]
    refine .iUnion fun m0 => .iInter fun m => .iInter fun _ => .iInter fun k => .iInter fun _ => ?_
    exact measurableSet_le ((mx _).sub (mx _)).norm measurable_const
  let Z : Ω → Paths d := fun ω => if h : GoodP (x ω) then (good_limit h).choose else .const _ 0
  have hZ : ∀ ω, GoodP (x ω) → ∀ t, Tendsto (fun m => x ω (dy m (fl m t))) atTop (𝓝 (Z ω t)) := fun ω h => by
    simp only [Z, dif_pos h]; exact (good_limit h).choose_spec
  refine ⟨Z, meas_paths fun t => ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable (f := fun m ω => gd.indicator (fun ω => x ω (dy m (fl m t))) ω) (fun m => (mx _).indicator mgd) ?_
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases h : GoodP (x ω)
    · simp only [indicator_of_mem (show ω ∈ gd from h)]; exact hZ ω h t
    · simp only [indicator_of_notMem (show ω ∉ gd from h), Z, dif_neg h]; exact tendsto_const_nhds
  · refine ae_all_iff.2 fun q => ?_
    have h1 : Tendsto (fun m => ∫ ω, ‖x ω (dy m (fl m q)) - x ω q‖ ^ 4 ∂Q) atTop (𝓝 (∫ ω, ‖Z ω q - x ω q‖ ^ 4 ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (B + B) ^ 4) (fun m => (mn _ _).aestronglyMeasurable) (integrable_const _) (fun m => .of_forall fun ω => ?_) ?_
      · rw [norm_pow, norm_norm]; gcongr; exact (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _))
      · filter_upwards [good] with ω h
        exact ((hZ ω h q).sub_const _).norm.pow 4
    have h2 : Tendsto (fun m : ℕ => C * ((1 / 2 : ℝ) ^ m) ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).pow 2).const_mul C
      simpa using this
    have h3 : ∫ ω, ‖Z ω q - x ω q‖ ^ 4 ∂Q ≤ 0 := by
      refine le_of_tendsto_of_tendsto' h1 h2 fun m => (hC _ _).trans ?_
      have a1' : ((fl m q : ℕ) : ℝ≥0) ≤ (q:ℝ≥0) * 2 ^ m := Nat.floor_le (by positivity)
      have a2' : (q:ℝ≥0) * 2 ^ m < ((fl m q : ℕ) : ℝ≥0) + 1 := Nat.lt_floor_add_one _
      have a3 : (((q:ℚ≥0) : ℝ≥0) : ℝ) = q := by norm_cast
      have a1 := NNReal.coe_le_coe.2 a1'
      have a2 := NNReal.coe_lt_coe.2 a2'
      rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, a3] at a1
      rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one, a3] at a2
      refine mul_le_mul_of_nonneg_left (sq_le_sq' ?_ ?_) hC0
      · rw [dy_real, neg_le_sub_iff_le_add, one_div, inv_pow, ← one_div, ← add_div, le_div_iff₀ (by positivity)]; exact a2.le
      · rw [dy_real, sub_le_iff_le_add]
        refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        rw [div_le_iff₀ (by positivity)]; exact a1
    have mz : AEStronglyMeasurable (fun ω => ‖Z ω q - x ω q‖ ^ 4) Q := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun m => (mn (dy m (fl m q)) q).aestronglyMeasurable) ?_
      filter_upwards [good] with ω h
      exact ((hZ ω h q).sub_const _).norm.pow 4
    have iz : Integrable (fun ω => ‖Z ω q - x ω q‖ ^ 4) Q := by
      refine .of_bound mz ((B + B) ^ 4) ?_
      filter_upwards [good] with ω h
      rw [norm_pow, norm_norm]; gcongr; refine (norm_sub_le _ _).trans (add_le_add ?_ (hB _ _))
      exact le_of_tendsto' (hZ ω h q).norm fun m => hB _ _
    have h4 := (integral_eq_zero_iff_of_nonneg (fun ω => by positivity) iz).1 (le_antisymm h3 (integral_nonneg fun ω => by positivity))
    filter_upwards [h4] with ω h
    simpa [sub_eq_zero] using h

end Shy

/-! ## The limit process -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat
open OMA.S_burdzy_kendall_shy_couplings_rigid

/-- Uniform continuity on a compact set, in the form used with fourth moments. -/
lemma modulus {d : ℕ} {ι : Type} [Fintype ι] {K : Set (ι → E d)} (hK : IsCompact K) {F : (ι → E d) → ℝ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ ε + C * ∑ a, ‖x a - y a‖ ^ 4 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have uc := hK.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 uc ε hε
  refine ⟨2 * |B| / δ ^ 4, by positivity, fun x hx y hy => ?_⟩
  have h0 : 0 ≤ ∑ a, ‖x a - y a‖ ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hd : dist x y < δ
  · have := h x hx y hy hd
    rw [Real.dist_eq] at this
    exact this.le.trans (le_add_of_nonneg_right (by positivity))
  · have : ∃ a, δ ≤ ‖x a - y a‖ := by
      by_contra hc
      push Not at hc
      exact hd ((dist_pi_lt_iff hδ).2 fun a => by rw [dist_eq_norm]; exact hc a)
    obtain ⟨a, ha⟩ := this
    have h1 : δ ^ 4 ≤ ∑ a, ‖x a - y a‖ ^ 4 := (pow_le_pow_left₀ hδ.le ha 4).trans
      (Finset.single_le_sum (f := fun a => ‖x a - y a‖ ^ 4) (fun _ _ => by positivity) (Finset.mem_univ a))
    have h2 : |F x - F y| ≤ 2 * |B| := by
      have := abs_sub (F x) (F y)
      have b1 := (hB x hx).trans (le_abs_self B)
      have b2 := (hB y hy).trans (le_abs_self B)
      rw [Real.norm_eq_abs] at b1 b2
      linarith
    refine h2.trans (le_trans ?_ (le_add_of_nonneg_left hε.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr

lemma dy_fl (t : ℝ≥0) : Tendsto (fun k => ((dy k (fl k t) : ℚ≥0) : ℝ≥0)) atTop (𝓝 t) := by
  have h1 : Tendsto (fun k : ℕ => (2:ℝ) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rw [← NNReal.tendsto_coe]
  refine ((tendsto_nat_floor_mul_div_atTop t.2).comp h1).congr fun k => ?_
  have : ⌊(t:ℝ) * 2 ^ k⌋₊ = fl k t := by
    rw [← NNReal.coe_ofNat, ← NNReal.coe_pow, ← NNReal.coe_mul]; rfl
  change (⌊(t:ℝ) * 2 ^ k⌋₊ : ℝ) / 2 ^ k = _
  rw [this]; simp [dy]

variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]

/-- The law of the continuous process obtained as a limit of the chains. -/
structure Lim (D : Set (E d)) [IsFiniteMeasure (m D)] (l : ℕ → ℝ) (M : ℕ → Measure (ℕ → closure D)) (P : Measure (Paths d)) : Prop where
  pos : ∀ n, 0 < l n
  top : Tendsto l atTop atTop
  ch : ∀ n, IsCh (Kl D (l n)) (M n)
  prob : IsProbabilityMeasure P
  mem : ∀ᵐ w ∂P, ∀ t, w t ∈ closure D
  conv : ∀ {ι : Type} [Fintype ι] (i : ι → ℕ → ℕ) (x : ι → ℝ≥0), (∀ a, Tendsto (fun n => (i a n : ℝ) / l n) atTop (𝓝 (x a))) →
    ∀ F : (ι → E d) → ℝ, Continuous F → Tendsto (fun n => ∫ w, F (fun a => w (i a n)) ∂(M n)) atTop (𝓝 (∫ w, F (fun a => w (x a)) ∂P))

theorem exists_lim (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) : ∃ l M P, Lim D l M P := by
  have hX : CompactSpace (closure D) := isCompact_iff_compactSpace.1 hb.isCompact_closure
  have hN : Nonempty (closure D) := ⟨⟨hne.some, subset_closure hne.some_mem⟩⟩
  let L0 : ℕ → ℝ := fun n => n + 1
  have L0p : ∀ n, 0 < L0 n := fun n => by positivity
  choose M0 hM0 using fun n => exists_chain hD hb hne (Kl_mk (D := D) hD (L0p n))
  have ch0 : ∀ n, IsCh (Kl D (L0 n)) (M0 n : Measure (ℕ → closure D)) := fun n => ⟨inferInstance, hM0 n⟩
  let re : ℕ → (ℕ → closure D) → ℚ≥0 → closure D := fun n w q => w ⌊(q:ℝ) * L0 n⌋₊
  have cre : ∀ n, Continuous (re n) := fun n => continuous_pi fun q => continuous_apply _
  obtain ⟨Q, -, φ, hφ, hQ⟩ := (isCompact_univ (X := ProbabilityMeasure (ℚ≥0 → closure D))).tendsto_subseq
    (x := fun n => (M0 n).map (cre n).measurable.aemeasurable) fun _ => trivial
  have hQ' : ∀ F : (ℚ≥0 → closure D) → ℝ, Continuous F →
      Tendsto (fun n => ∫ w, F (re (φ n) w) ∂(M0 (φ n) : Measure (ℕ → closure D))) atTop (𝓝 (∫ x, F x ∂(Q : Measure (ℚ≥0 → closure D)))) := by
    intro F hF
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ) (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
    refine this.congr fun n => ?_
    change ∫ x, F x ∂(((M0 (φ n)).map (cre (φ n)).measurable.aemeasurable : ProbabilityMeasure _) : Measure (ℚ≥0 → closure D)) = _
    rw [ProbabilityMeasure.toMeasure_map, integral_map (cre _).measurable.aemeasurable hF.stronglyMeasurable.aestronglyMeasurable]
  let l : ℕ → ℝ := fun n => L0 (φ n)
  have lp : ∀ n, 0 < l n := fun n => L0p _
  have lt : Tendsto l atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  have fl0 : ∀ q : ℝ, 0 ≤ q → Tendsto (fun n => (⌊q * l n⌋₊ : ℝ) / l n) atTop (𝓝 q) := fun q hq =>
    (tendsto_nat_floor_mul_div_atTop hq).comp lt
  -- moments between arbitrary indices
  have mom : ∀ n i j, ∫ w, ‖(w i : E d) - w j‖ ^ 4 ∂(M0 (φ n) : Measure (ℕ → closure D)) ≤ 96 * d ^ 2 * ((i:ℝ) / l n - j / l n) ^ 2 := by
    intro n i j
    rcases le_total j i with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      refine (fourth hD hb hne (lp n) (ch0 (φ n)) j k).trans (le_of_eq ?_)
      push_cast; ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have e : ∀ w : ℕ → closure D, ‖(w i : E d) - w (i + k)‖ ^ 4 = ‖(w (i + k) : E d) - w i‖ ^ 4 := fun w => by rw [norm_sub_rev]
      rw [integral_congr_ae (.of_forall e)]
      refine (fourth hD hb hne (lp n) (ch0 (φ n)) i k).trans (le_of_eq ?_)
      push_cast; ring
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (f := fun x : E d => x) continuous_id.continuousOn
  obtain ⟨Z, mZ, hZ⟩ := kolm (Q := (Q : Measure (ℚ≥0 → closure D))) (x := fun x q => (x q : E d)) (fun q => by fun_prop) (B := B) (C := 96 * d ^ 2)
    (fun x q => hB _ (x q).2) fun q r => by
      have h1 := hQ' (fun x => ‖(x q : E d) - x r‖ ^ 4) (by fun_prop)
      have h2 := (((fl0 q q.cast_nonneg).sub (fl0 r r.cast_nonneg)).pow 2).const_mul (96 * (d:ℝ) ^ 2)
      exact le_of_tendsto_of_tendsto' h1 h2 fun n => mom n _ _
  refine ⟨l, fun n => M0 (φ n), (Q : Measure (ℚ≥0 → closure D)).map Z, lp, lt, fun n => ch0 _, Measure.isProbabilityMeasure_map mZ.aemeasurable, ?_, ?_⟩
  · have hc : IsClosed {w : Paths d | ∀ t, w t ∈ closure D} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_closure.preimage (continuous_eval_const t)
    rw [ae_map_iff mZ.aemeasurable hc.measurableSet]
    filter_upwards [hZ] with o h t
    have h1 : Tendsto (fun k => Z o ((dy k (fl k t) : ℚ≥0) : ℝ≥0)) atTop (𝓝 (Z o t)) := ((Z o).continuous.tendsto t).comp (dy_fl t)
    exact isClosed_closure.mem_of_tendsto h1 (.of_forall fun k => by rw [h]; exact (o _).2)
  · intro ι _ i x hi F hF
    have hK : IsCompact (Set.pi univ fun _ : ι => closure D) := isCompact_univ_pi fun _ => hb.isCompact_closure
    let q : ℕ → ι → ℚ≥0 := fun k a => dy k (fl k (x a))
    have hq : ∀ a, Tendsto (fun k => ((q k a : ℚ≥0) : ℝ)) atTop (𝓝 (x a)) := fun a => by
      have := (NNReal.continuous_coe.tendsto _).comp (dy_fl (x a))
      refine this.congr fun k => ?_
      norm_cast
    have mev : ∀ y : ι → ℝ≥0, Continuous fun w : Paths d => F fun a => w (y a) := fun y =>
      hF.comp (continuous_pi fun a => continuous_eval_const (y a))
    have e1 : ∀ k, ∫ w, F (fun a => w (q k a)) ∂((Q : Measure (ℚ≥0 → closure D)).map Z) = ∫ o, F (fun a => (o (q k a) : E d)) ∂(Q : Measure (ℚ≥0 → closure D)) := fun k => by
      rw [integral_map mZ.aemeasurable (mev _).stronglyMeasurable.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hZ] with o h
      simp only [h]
    have b1 : ∀ k, Tendsto (fun n => ∫ w, F (fun a => (w ⌊(q k a : ℝ) * l n⌋₊ : E d)) ∂(M0 (φ n) : Measure (ℕ → closure D))) atTop
        (𝓝 (∫ w, F (fun a => w (q k a)) ∂((Q : Measure (ℚ≥0 → closure D)).map Z))) := fun k => by
      rw [e1]
      exact hQ' (fun x => F fun a => (x (q k a) : E d)) (hF.comp (by fun_prop))
    have b2 : Tendsto (fun k => ∫ w, F (fun a => w (q k a)) ∂((Q : Measure (ℚ≥0 → closure D)).map Z)) atTop
        (𝓝 (∫ w, F (fun a => w (x a)) ∂((Q : Measure (ℚ≥0 → closure D)).map Z))) := by
      obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
      simp only [integral_map mZ.aemeasurable (mev _).stronglyMeasurable.aestronglyMeasurable]
      refine tendsto_integral_of_dominated_convergence (fun _ => B') (fun k => ((mev _).measurable.comp mZ).aestronglyMeasurable) (integrable_const _) (fun k => ?_) ?_
      · filter_upwards [hZ] with o h
        exact hB' _ fun a _ => by change Z o _ ∈ _; rw [h]; exact (o _).2
      · refine .of_forall fun o => (hF.tendsto _).comp (tendsto_pi_nhds.2 fun a => ?_)
        exact ((Z o).continuous.tendsto _).comp (dy_fl (x a))
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨C, hC0, hC⟩ := modulus hK hF (ε := η / 4) (by positivity)
    have ci : ∀ n, ∀ {G : (ℕ → closure D) → ℝ}, Continuous G → Integrable G (M0 (φ n) : Measure (ℕ → closure D)) := fun n G hG => by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
      exact Integrable.of_bound hG.aestronglyMeasurable C (.of_forall fun x => hC x trivial)
    have b3 : ∀ k n, |∫ w, F (fun a => (w (i a n) : E d)) ∂(M0 (φ n) : Measure (ℕ → closure D)) - ∫ w, F (fun a => (w ⌊(q k a : ℝ) * l n⌋₊ : E d)) ∂(M0 (φ n) : Measure (ℕ → closure D))|
        ≤ η / 4 + C * ∑ a, 96 * d ^ 2 * ((i a n : ℝ) / l n - (⌊(q k a : ℝ) * l n⌋₊ : ℝ) / l n) ^ 2 := by
      intro k n
      have c1 : Continuous fun w : ℕ → closure D => F fun a => (w (i a n) : E d) := hF.comp (by fun_prop)
      have c2 : Continuous fun w : ℕ → closure D => F fun a => (w ⌊(q k a : ℝ) * l n⌋₊ : E d) := hF.comp (by fun_prop)
      have c3 : ∀ a, Continuous fun w : ℕ → closure D => ‖(w (i a n) : E d) - w ⌊(q k a : ℝ) * l n⌋₊‖ ^ 4 := fun a => by fun_prop
      have c4 : Continuous fun w : ℕ → closure D => ∑ a, ‖(w (i a n) : E d) - w ⌊(q k a : ℝ) * l n⌋₊‖ ^ 4 := continuous_finsetSum _ fun a _ => c3 a
      rw [← integral_sub (ci n c1) (ci n c2)]
      refine abs_integral_le_integral_abs.trans ?_
      calc _ ≤ ∫ w, η / 4 + C * ∑ a, ‖(w (i a n) : E d) - w ⌊(q k a : ℝ) * l n⌋₊‖ ^ 4 ∂(M0 (φ n) : Measure (ℕ → closure D)) := by
            refine integral_mono (ci n (c1.sub c2).abs) (ci n (continuous_const.add (continuous_const.mul c4))) fun w => ?_
            exact hC _ (fun a _ => (w _).2) _ (fun a _ => (w _).2)
        _ = η / 4 + C * ∑ a, ∫ w, ‖(w (i a n) : E d) - w ⌊(q k a : ℝ) * l n⌋₊‖ ^ 4 ∂(M0 (φ n) : Measure (ℕ → closure D)) := by
            rw [integral_add (integrable_const _) ((ci n c4).const_mul C), integral_const_mul, integral_finsetSum _ fun a _ => ci n (c3 a)]
            simp
        _ ≤ _ := by gcongr with a _; exact mom n _ _
    have b4 : ∀ k, Tendsto (fun n => η / 4 + C * ∑ a, 96 * (d:ℝ) ^ 2 * ((i a n : ℝ) / l n - (⌊(q k a : ℝ) * l n⌋₊ : ℝ) / l n) ^ 2) atTop
        (𝓝 (η / 4 + C * ∑ a, 96 * (d:ℝ) ^ 2 * ((x a : ℝ) - q k a) ^ 2)) := fun k =>
      ((tendsto_finsetSum _ fun a _ => (((hi a).sub (fl0 _ (q k a).cast_nonneg)).pow 2).const_mul _).const_mul C).const_add _
    have b5 : Tendsto (fun k => η / 4 + C * ∑ a, 96 * (d:ℝ) ^ 2 * ((x a : ℝ) - q k a) ^ 2) atTop (𝓝 (η / 4)) := by
      have := ((tendsto_finsetSum Finset.univ fun a _ => (((hq a).const_sub (x a : ℝ)).pow 2).const_mul (96 * (d:ℝ) ^ 2)).const_mul C).const_add (η / 4)
      simpa using this
    obtain ⟨k, hk1, hk2⟩ := (((tendsto_order.1 b5).2 (η / 2) (by linarith)).and (Metric.tendsto_nhds.1 b2 (η / 4) (by positivity))).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_order.1 (b4 k)).2 _ hk1).and (Metric.tendsto_nhds.1 (b1 k) (η / 4) (by positivity)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have h3 := (b3 k n).trans_lt h1
    rw [← Real.dist_eq] at h3
    refine (dist_triangle4 _ _ _ _).trans_lt (lt_of_lt_of_eq (add_lt_add (add_lt_add h3 h2) hk2) (by ring))

end Shy

/-! ## Laplace transforms along the chain -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]

lemma elt1 {x : ℝ} (h : x < 0) : Real.exp x < 1 := by simpa using h

lemma exp_int {c : ℝ} (hc : 0 < c) (a b : ℝ) : ∫ t in a..b, Real.exp (-c * t) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  have h : ∀ t, HasDerivAt (fun t => -Real.exp (-c * t) / c) (Real.exp (-c * t)) t := fun t => by
    have := (((hasDerivAt_id t).const_mul (-c)).exp.neg).div_const c
    exact HasDerivAt.congr_deriv this (by simp; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma exp_ioi {c : ℝ} (hc : 0 < c) : IntegrableOn (fun t => Real.exp (-c * t)) (Ioi 0) := by
  simpa using integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0

/-- Laplace transform of a step function solved by telescoping. -/
lemma lap {l c : ℝ} (hl : 0 < l) (hc : 0 < c) {a b : ℕ → ℝ} {A B : ℝ} (hA : ∀ k, |a k| ≤ A) (hB : ∀ k, |b k| ≤ B)
    (h : ∀ k, a k = b k - Real.exp (-c / l) * b (k + 1)) :
    ∫ t in Ioi (0:ℝ), Real.exp (-c * t) * a ⌊t * l⌋₊ = (1 - Real.exp (-c / l)) / c * b 0 := by
  set r := Real.exp (-c / l)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := elt1 (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hl)
  have ms : Measurable fun t : ℝ => a ⌊t * l⌋₊ := (measurable_from_nat (f := a)).comp (Nat.measurable_floor.comp (measurable_id.mul_const l))
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-c * t) * a ⌊t * l⌋₊) (Ioi 0) := by
    refine ((exp_ioi hc).mul_const A).mono' ((by fun_prop : Measurable fun t : ℝ => Real.exp (-c * t)).mul ms).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    gcongr; exact hA _
  have cell : ∀ k : ℕ, ∫ t in (k / l)..((k + 1 : ℕ) / l), Real.exp (-c * t) * a ⌊t * l⌋₊ = r ^ k * ((1 - r) / c) * a k := by
    intro k
    have hk : (k:ℝ) / l ≤ (k + 1 : ℕ) / l := by gcongr; simp
    have e : ∫ t in (k / l)..((k + 1 : ℕ) / l), Real.exp (-c * t) * a ⌊t * l⌋₊ = ∫ t in (k / l)..((k + 1 : ℕ) / l), Real.exp (-c * t) * a k := by
      rw [intervalIntegral.integral_of_le hk, intervalIntegral.integral_of_le hk, ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
      have : ⌊t * l⌋₊ = k := by
        rw [Nat.floor_eq_iff (mul_nonneg ((div_nonneg k.cast_nonneg hl.le).trans ht.1) hl.le)]
        refine ⟨(div_le_iff₀ hl).1 ht.1, ?_⟩
        have := (lt_div_iff₀ hl).1 ht.2
        push_cast at this; exact this
      simp only [this]
    rw [e, intervalIntegral.integral_mul_const, exp_int hc]
    have e1 : Real.exp (-c * (k / l)) = r ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
    have e2 : Real.exp (-c * ((k + 1 : ℕ) / l)) = r ^ (k + 1) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, e2]; ring
  have part : ∀ k : ℕ, ∫ t in (0:ℝ)..(k / l), Real.exp (-c * t) * a ⌊t * l⌋₊ = (1 - r) / c * (b 0 - r ^ k * b k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have ii : ∀ x y : ℝ, 0 ≤ x → x ≤ y → IntervalIntegrable (fun t : ℝ => Real.exp (-c * t) * a ⌊t * l⌋₊) volume x y := fun x y hx hxy =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2 (hi.mono_set fun t ht => lt_of_le_of_lt hx ht.1)
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (k / l) le_rfl (by positivity)) (ii _ _ (by positivity) (by gcongr; simp)), ih, cell, h k]
      ring
  have t1 : Tendsto (fun k : ℕ => (k:ℝ) / l) atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const hl
  have t2 := intervalIntegral_tendsto_integral_Ioi 0 hi t1
  simp only [part] at t2
  have t3 : Tendsto (fun k => r ^ k * b k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => r ^ k * B) (fun k => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 k)]; gcongr; exact hB k
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const B
  have t4 := (t3.const_sub (b 0)).const_mul ((1 - r) / c)
  rw [sub_zero] at t4
  exact tendsto_nhds_unique t2 t4

/-- Solution of the discrete resolvent equation. -/
noncomputable def zz (D : Set (E d)) [IsFiniteMeasure (m D)] (l c : ℝ) (h : L D) : L D :=
  h + (Real.exp (-c / l) * l) • Rs D ((1 - Real.exp (-c / l)) * l) h

lemma zz_eq (hD : IsOpen D) {l c : ℝ} (hl : 0 < l) (hc : 0 < c) (h : L D) :
    h = zz D l c h - Real.exp (-c / l) • Kl D l (zz D l c h) := by
  have hr1 : Real.exp (-c / l) < 1 := elt1 (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hl)
  set r := Real.exp (-c / l)
  have hk : 0 < (1 - r) * l := mul_pos (by linarith) hl
  have h1 := Abs.R_res (ι := iot D) iot_le hl (iot_inj hD) hk h
  change Rs D l h - Rs D ((1 - r) * l) h = _ • Rs D l (Rs D ((1 - r) * l) h) at h1
  simp only [zz, Kl, smul_apply, map_add, map_smul, smul_add]
  have h2 : Rs D ((1 - r) * l) h = Rs D l h - ((1 - r) * l - l) • Rs D l (Rs D ((1 - r) * l) h) := by rw [← h1]; abel
  change h = h + (r * l) • Rs D ((1 - r) * l) h - (r • l • Rs D l h + r • (r * l) • l • Rs D l (Rs D ((1 - r) * l) h))
  generalize Rs D l (Rs D ((1 - r) * l) h) = A at h2 ⊢
  rw [h2]; module

lemma lam_tendsto {l : ℕ → ℝ} (ht : Tendsto l atTop atTop) (c : ℝ) : Tendsto (fun n => (1 - Real.exp (-c / l n)) * l n) atTop (𝓝 c) := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul (-c)).exp
    simpa using this
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h3 : Tendsto (fun n => (l n)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht.inv_tendsto_atTop, (ht.eventually_gt_atTop 0).mono fun n hn => (inv_pos.2 hn).ne'⟩
  have h4 := (h2.comp h3).neg
  rw [neg_neg] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp, inv_inv, zero_add, smul_eq_mul, mul_zero, Real.exp_zero, ← div_eq_mul_inv]; ring

lemma zz_tendsto (hD : IsOpen D) {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (ht : Tendsto l atTop atTop) {c : ℝ} (hc : 0 < c) (h : L D) :
    Tendsto (fun n => ((1 - Real.exp (-c / l n)) / c) • zz D (l n) c h) atTop (𝓝 (Rs D c h)) := by
  have h1 := lam_tendsto ht c
  have h0 : Tendsto (fun n => Real.exp (-c / l n)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (ht.const_div_atTop (-c))
    simpa [Function.comp_def] using this
  have hp : ∀ n, 0 < (1 - Real.exp (-c / l n)) * l n := fun n =>
    mul_pos (sub_pos.2 (elt1 (div_neg_of_neg_of_pos (neg_neg_of_pos hc) (hl n)))) (hl n)
  have h2 : Tendsto (fun n => Rs D ((1 - Real.exp (-c / l n)) * l n) h) atTop (𝓝 (Rs D c h)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Abs.R_cont (ι := iot D) iot_le (hp n) (iot_inj hD) hc h) ?_
    have := (((h1.const_sub c).abs).div (h1.mul_const c) (by positivity)).mul_const ‖h‖
    simpa using this
  have h3 : Tendsto (fun n => ((1 - Real.exp (-c / l n)) / c) • h + ((1 - Real.exp (-c / l n)) * l n / c * Real.exp (-c / l n)) • Rs D ((1 - Real.exp (-c / l n)) * l n) h)
      atTop (𝓝 (((1 - 1) / c) • h + (c / c * 1) • Rs D c h)) :=
    (((h0.const_sub 1).div_const c).smul_const h).add (((h1.div_const c).mul h0).smul h2)
  rw [sub_self, zero_div, zero_smul, zero_add, div_self hc.ne', one_mul, one_smul] at h3
  refine h3.congr fun n => ?_
  rw [zz, smul_add, smul_smul]; congr 2; ring

/-- Laplace transform along the chain. -/
theorem chain_lap (hD : IsOpen D) (hb : Bornology.IsBounded D) {l c : ℝ} (hl : 0 < l) (hc : 0 < c) {M : Measure (ℕ → closure D)} (hM : IsCh (Kl D l) M)
    {g : ℕ → E d → ℝ} (cg : ∀ i, Continuous (g i)) {h : E d → ℝ} (ch : Continuous h) (N : ℕ) :
    ∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ∫ w, (∏ i ∈ Finset.range (N + 1), g i (w i)) * h (w (N + ⌊t * l⌋₊)) ∂M =
      (It (tl D fun _ => 1))⁻¹ * ⟪((1 - Real.exp (-c / l)) / c) • zz D l c (tl D h), fw (Kl D l) (tl D fun _ => 1) g N⟫ := by
  simp only [chain_append hD hb hM cg ch]
  set V := It (tl D fun _ => 1)
  set Φ := fw (Kl D l) (tl D fun _ => 1) g N
  have bd : ∀ (f : L D) k, |V⁻¹ * ⟪f, (Kl D l ^ k) Φ⟫| ≤ |V⁻¹| * (‖f‖ * ‖Φ‖) := fun f k => by
    rw [abs_mul]; gcongr
    exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact pow_bound (Kl_norm hl) k Φ)
  rw [lap (b := fun k => V⁻¹ * ⟪zz D l c (tl D h), (Kl D l ^ k) Φ⟫) hl hc (bd _) (bd _) fun k => ?_]
  · rw [inner_smul_left]; simp; ring
  · have e : ⟪Kl D l (zz D l c (tl D h)), (Kl D l ^ k) Φ⟫ = ⟪zz D l c (tl D h), (Kl D l ^ (k + 1)) Φ⟫ := by
      rw [Kl_symm hl, pow_succ']; rfl
    conv_lhs => rw [zz_eq hD hl hc (tl D h), inner_sub_left, inner_smul_left, e]
    simp; ring

end Shy

/-! ## Laws at fixed times -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]


omit [IsFiniteMeasure (m D)] in
lemma exists_bd (hb : Bornology.IsBounded D) {g : E d → ℝ} (hg : Continuous g) : ∃ B, 0 ≤ B ∧ ∀ x ∈ closure D, |g x| ≤ B := by
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨|B|, abs_nonneg _, fun x hx => (hB x hx).trans (le_abs_self _)⟩

omit [IsFiniteMeasure (m D)] in
lemma ch_int (hb : Bornology.IsBounded D) {M : Measure (ℕ → closure D)} [IsFiniteMeasure M] {G : (ℕ → closure D) → ℝ} (hG : Continuous G) : Integrable G M := by
  have hX : CompactSpace (closure D) := isCompact_iff_compactSpace.1 hb.isCompact_closure
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact Integrable.of_bound hG.aestronglyMeasurable C (.of_forall fun x => hC x trivial)

omit [IsFiniteMeasure (m D)] in
lemma tl_dist {f g : E d → ℝ} (hf : MemLp f 2 (m D)) (hg : MemLp g 2 (m D)) : ‖tl D f - tl D g‖ = (eLpNorm (f - g) 2 (m D)).toReal := by
  rw [Lp.norm_def]; congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [tl_ae hf, tl_ae hg, Lp.coeFn_sub (tl D f) (tl D g)] with x a b e
  rw [e, Pi.sub_apply, a, b]; rfl

omit [IsFiniteMeasure (m D)] in
lemma tl_sub {f g : E d → ℝ} (hf : MemLp f 2 (m D)) (hg : MemLp g 2 (m D)) : tl D (fun x => f x - g x) = tl D f - tl D g := by
  refine Lp.ext ?_
  filter_upwards [tl_ae hf, tl_ae hg, Lp.coeFn_sub (tl D f) (tl D g), tl_ae (hf.sub hg)] with x a b e e'
  rw [e, Pi.sub_apply, a, b]; exact e'

omit [IsFiniteMeasure (m D)] in
/-- Continuous functions are dense in `L²`. -/
lemma dense_cont {u : E d → ℝ} (hu : MemLp u 2 (m D)) {ε : ℝ} (hε : 0 < ε) : ∃ g : E d → ℝ, Continuous g ∧ MemLp g 2 (m D) ∧ ‖tl D u - tl D g‖ ≤ ε := by
  obtain ⟨g, h1, h2⟩ := hu.exists_boundedContinuous_eLpNorm_sub_le (by simp) (ε := ENNReal.ofReal ε) (by simpa using hε)
  refine ⟨g, g.continuous, h2, ?_⟩
  rw [tl_dist hu h2]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h1

variable {l : ℕ → ℝ} {M : ℕ → Measure (ℕ → closure D)} {P : Measure (Paths d)}

lemma Lim.fl (h : Lim D l M P) (x : ℝ≥0) : Tendsto (fun n => (⌊(x:ℝ) * l n⌋₊ : ℝ) / l n) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop x.2).comp h.top

/-- Law at a fixed time, tested on continuous functions. -/
lemma Lim.marg_int (h : Lim D l M P) (hD : IsOpen D) (hb : Bornology.IsBounded D) {g : E d → ℝ} (hg : Continuous g) (s : ℝ≥0) :
    ∫ w, g (w s) ∂P = (It (tl D fun _ => 1))⁻¹ * ∫ x in D, g x := by
  have h1 := h.conv (ι := Unit) (fun _ n => ⌊(s:ℝ) * l n⌋₊) (fun _ => s) (fun _ => h.fl s) (fun y => g (y ())) (hg.comp (continuous_apply _))
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
  have h2 := chain_append hD hb (h.ch n) (g := fun _ _ => 1) (fun _ => continuous_const) hg ⌊(s:ℝ) * l n⌋₊ 0
  simp only [Finset.prod_const_one, one_mul, add_zero, pow_zero] at h2
  obtain ⟨C, hC⟩ := cont_Bm hD hb hg
  rw [h2, fw_ones (Kl_mk hD (h.pos n)) _ fun _ _ => rfl, mu_one]
  change _ = _ * ⟪tl D g, tl D fun _ => 1⟫
  rw [inner_tl2 hC.memLp (memLp_const _)]; simp

lemma Lim.marg (h : Lim D l M P) (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) (s : ℝ≥0) :
    P.map (fun w => w s) = ENNReal.ofReal (It (tl D fun _ => 1))⁻¹ • m D := by
  have := h.prob
  have me : Measurable fun w : Paths d => w s := (continuous_eval_const s).measurable
  have : IsFiniteMeasure (ENNReal.ofReal (It (tl D fun _ => 1))⁻¹ • m D) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map me.aemeasurable g.continuous.stronglyMeasurable.aestronglyMeasurable, h.marg_int hD hb g.continuous, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (vol_pos hD hne).le), smul_eq_mul]

lemma Lim.marg_L1 (h : Lim D l M P) (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) (s : ℝ≥0) {f : E d → ℝ} (hf : MemLp f 2 (m D)) :
    Integrable (fun w => f (w s)) P ∧ ∫ w, |f (w s)| ∂P ≤ (It (tl D fun _ => 1))⁻¹ * (‖tl D f‖ * ‖tl D fun _ => 1‖) := by
  have hV := vol_pos hD hne
  have me : Measurable fun w : Paths d => w s := (continuous_eval_const s).measurable
  have i1 : Integrable f (P.map fun w => w s) := by
    rw [h.marg hD hb hne]; exact (hf.integrable (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨i1.comp_measurable me, ?_⟩
  have e : ∫ w, |f (w s)| ∂P = ∫ x, |f x| ∂(P.map fun w => w s) := (integral_map me.aemeasurable i1.1.norm).symm
  rw [e, h.marg hD hb hne, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hV.le), smul_eq_mul]
  gcongr
  have ha : MemLp (fun x => |f x|) 2 (m D) := hf.abs
  have h1 := real_inner_le_norm (tl D fun x => |f x|) (tl D fun _ => 1)
  rw [inner_tl2 ha (memLp_const _)] at h1
  simp only [mul_one] at h1
  refine h1.trans (by
    gcongr
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [tl_ae ha, tl_ae hf] with x a b
    rw [a, b]; simp)

end Shy

/-! ## The key identity -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]



variable {l : ℕ → ℝ} {M : ℕ → Measure (ℕ → closure D)} {P : Measure (Paths d)}

lemma cont_shift {h : E d → ℝ} (ch : Continuous h) (s : ℝ≥0) : Continuous fun p : Paths d × ℝ => h (p.1 (s + p.2.toNNReal)) := by
  have : Continuous fun p : Paths d × ℝ => p.1 (s + p.2.toNNReal) := by fun_prop
  exact ch.comp this

/-- Discounted future occupation integral. -/
noncomputable def Occ (c : ℝ) (f : E d → ℝ) (s : ℝ≥0) (w : Paths d) : ℝ := ∫ t in Ioi (0:ℝ), Real.exp (-c * t) * f (w (s + t.toNNReal))

/-- The key identity for products of continuous functions of the past. -/
theorem Lim.ident (h : Lim D l M P) (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) {ι : Type} [Fintype ι]
    {τ : ι → ℝ≥0} {s : ℝ≥0} (hτ : ∀ a, τ a ≤ s) {γ : ι → E d → ℝ} (cγ : ∀ a, Continuous (γ a)) (bγ : ∀ a x, |γ a x| ≤ 1)
    {c : ℝ} (hc : 0 < c) {f : E d → ℝ} (cf : Continuous f) {u : E d → ℝ} (hu : MemLp u 2 (m D)) (hu' : tl D u = Rs D c (tl D f)) :
    ∫ w, (∏ a, γ a (w (τ a))) * Occ c f s w ∂P = ∫ w, (∏ a, γ a (w (τ a))) * u (w s) ∂P := by
  classical
  have := h.prob
  have hV := vol_pos hD hne
  set V := It (tl D fun _ => 1)
  set S := ‖tl D fun _ => (1:ℝ)‖
  obtain ⟨B, hB0, hB⟩ := exists_bd hb cf
  have pb : ∀ y : ι → E d, |∏ a, γ a (y a)| ≤ 1 := fun y => by
    rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun a _ => bγ a _
  have cpr : Continuous fun y : ι → E d => ∏ a, γ a (y a) := continuous_finsetProd _ fun a _ => (cγ a).comp (continuous_apply a)
  have cO : ∀ {φ : E d → ℝ}, Continuous φ → Continuous fun y : Option ι → E d => (∏ a, γ a (y (some a))) * φ (y none) := fun {φ} hφ =>
    (continuous_finsetProd _ fun a _ => (cγ a).comp (continuous_apply (some a))).mul (hφ.comp (continuous_apply none))
  have cG : Continuous fun w : Paths d => ∏ a, γ a (w (τ a)) := cpr.comp (continuous_pi fun a => continuous_eval_const _)
  let idx : ℕ → ι → ℕ := fun n a => ⌊(τ a:ℝ) * l n⌋₊
  let N : ℕ → ℕ := fun n => ⌊(s:ℝ) * l n⌋₊
  have hN : ∀ n a, idx n a ≤ N n := fun n a => Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast hτ a) (h.pos n).le)
  let g : ℕ → ℕ → E d → ℝ := fun n i x => ∏ a with idx n a = i, γ a x
  have cg : ∀ n i, Continuous (g n i) := fun n i => continuous_finsetProd _ fun a _ => cγ a
  have bg : ∀ n i, Bm D (g n i) 1 := fun n i => ⟨(cg n i).aestronglyMeasurable, .of_forall fun x => by
    simp only [g, Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun a _ => bγ a _⟩
  have fam : ∀ n, ∀ w : ℕ → closure D, ∏ i ∈ Finset.range (N n + 1), g n i (w i) = ∏ a, γ a (w (idx n a)) := fun n w => chain_family (idx n) γ (hN n) w
  let Φ : ℕ → L D := fun n => fw (Kl D (l n)) (tl D fun _ => 1) (g n) (N n)
  have nΦ : ∀ n, ‖Φ n‖ ≤ S := fun n => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [fw_bound hD (h.pos n) (bg n) (N n), tl_ae (D := D) (memLp_const (1:ℝ))] with x a b
    rw [b, Real.norm_eq_abs]; simpa using a
  -- left side
  let X : ℕ → ℝ := fun n => ∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ∫ w, (∏ i ∈ Finset.range (N n + 1), g n i (w i)) * f (w (N n + ⌊t * l n⌋₊)) ∂(M n)
  have X1 : Tendsto X atTop (𝓝 (∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ∫ w, (∏ a, γ a (w (τ a))) * f (w (s + t.toNNReal)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (-c * t) * B) (fun n => ?_) ((exp_ioi hc).mul_const B) (fun n => ?_) ?_
    · have h1 : Measurable fun t : ℝ => Real.exp (-c * t) := by fun_prop
      have h2 : Measurable fun t : ℝ => ∫ w, (∏ i ∈ Finset.range (N n + 1), g n i (w i)) * f (w (N n + ⌊t * l n⌋₊)) ∂(M n) :=
        (measurable_from_nat (f := fun k => ∫ w, (∏ i ∈ Finset.range (N n + 1), g n i (w i)) * f (w (N n + k)) ∂(M n))).comp
          (Nat.measurable_floor.comp (measurable_id.mul_const (l n)))
      exact (h1.mul h2).aestronglyMeasurable
    · refine .of_forall fun t => ?_
      have := (h.ch n).1
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      gcongr
      refine (norm_integral_le_of_norm_le_const (C := B) (.of_forall fun w => ?_)).trans (by simp)
      rw [fam, norm_mul]
      calc _ ≤ 1 * B := mul_le_mul (pb fun a => (w (idx n a) : E d)) (hB _ (w _).2) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0:ℝ) ≤ t := le_of_lt ht
      have h1 := h.conv (ι := Option ι) (fun a n => a.elim (N n + ⌊t * l n⌋₊) (idx n)) (fun a => a.elim (s + t.toNNReal) τ) (fun a => by
        cases a with
        | none =>
          have := (h.fl s).add (h.fl t.toNNReal)
          simp only [Real.coe_toNNReal t ht'] at this
          simp only [Option.elim, NNReal.coe_add, Real.coe_toNNReal t ht']
          refine this.congr fun n => ?_
          push_cast; ring
        | some a => exact h.fl (τ a)) (fun y => (∏ a, γ a (y (some a))) * f (y none))
        (cO cf)
      refine Tendsto.const_mul _ (h1.congr fun n => ?_)
      simp only [fam]; rfl
  have X2 : ∀ n, X n = V⁻¹ * ⟪((1 - Real.exp (-c / l n)) / c) • zz D (l n) c (tl D f), Φ n⟫ := fun n =>
    chain_lap hD hb (h.pos n) hc (h.ch n) (cg n) cf (N n)
  have fub : ∫ w, (∏ a, γ a (w (τ a))) * Occ c f s w ∂P =
      ∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ∫ w, (∏ a, γ a (w (τ a))) * f (w (s + t.toNNReal)) ∂P := by
    simp only [Occ, ← integral_const_mul]
    rw [integral_integral_swap]
    · refine integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun w => ?_))
      simp only; ring
    · have h1 : Continuous fun p : Paths d × ℝ => (∏ a, γ a (p.1 (τ a))) * (Real.exp (-c * p.2) * f (p.1 (s + p.2.toNNReal))) :=
        (cG.comp continuous_fst).mul ((by fun_prop : Continuous fun p : Paths d × ℝ => Real.exp (-c * p.2)).mul (cont_shift cf s))
      have h2 : Integrable (fun p : Paths d × ℝ => (1:ℝ) * (Real.exp (-c * p.2) * B)) (P.prod (volume.restrict (Ioi (0:ℝ)))) :=
        (integrable_const (1:ℝ)).mul_prod ((exp_ioi hc).mul_const B)
      refine h2.mono' h1.measurable.aestronglyMeasurable ?_
      have h3 : ∀ᵐ p ∂(P.prod (volume.restrict (Ioi (0:ℝ)))), ∀ t, p.1 t ∈ closure D := Measure.quasiMeasurePreserving_fst.ae h.mem
      filter_upwards [h3] with p hp
      change ‖(∏ a, γ a (p.1 (τ a))) * (Real.exp (-c * p.2) * f (p.1 (s + p.2.toNNReal)))‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
      gcongr
      · exact pb fun a => p.1 (τ a)
      · exact hB _ (hp _)
  rw [fub]
  -- comparison
  have yl := zz_tendsto hD h.pos h.top hc (tl D f)
  rw [← hu'] at yl
  have main : ∀ ε > 0, |(∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ∫ w, (∏ a, γ a (w (τ a))) * f (w (s + t.toNNReal)) ∂P) - ∫ w, (∏ a, γ a (w (τ a))) * u (w s) ∂P| ≤ 2 * (V⁻¹ * S) * ε := by
    intro ε hε
    obtain ⟨φ, cφ, Lφ, hφ⟩ := dense_cont hu hε
    have Y1 := h.conv (ι := Option ι) (fun a n => a.elim (N n) (idx n)) (fun a => a.elim s τ) (fun a => by
      cases a with
      | none => exact h.fl s
      | some a => exact h.fl (τ a)) (fun y => (∏ a, γ a (y (some a))) * φ (y none))
      (cO cφ)
    have Y2 : ∀ n, ∫ w, (∏ a, γ a (w (idx n a))) * φ (w (N n)) ∂(M n) = V⁻¹ * ⟪tl D φ, Φ n⟫ := fun n => by
      have := chain_append hD hb (h.ch n) (cg n) cφ (N n) 0
      simp only [fam, add_zero, pow_zero] at this
      exact this
    have d1 := (X1.sub (Y1.congr fun n => Y2 n)).abs
    have d2 : Tendsto (fun n => V⁻¹ * (‖((1 - Real.exp (-c / l n)) / c) • zz D (l n) c (tl D f) - tl D φ‖ * S)) atTop (𝓝 (V⁻¹ * (‖tl D u - tl D φ‖ * S))) :=
      ((yl.sub_const _).norm.mul_const S).const_mul _
    have d3 := le_of_tendsto_of_tendsto' d1 d2 fun n => by
      rw [X2, ← mul_sub, ← inner_sub_left, abs_mul, abs_of_pos (inv_pos.2 hV)]
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact nΦ n)
    have Lu : MemLp (fun x => φ x - u x) 2 (m D) := Lφ.sub hu
    obtain ⟨i1, b1⟩ := h.marg_L1 hD hb hne s Lu
    have i2 := (h.marg_L1 hD hb hne s hu).1
    have i3 := (h.marg_L1 hD hb hne s Lφ).1
    have bmul : ∀ {F : Paths d → ℝ}, Integrable F P → Integrable (fun w => (∏ a, γ a (w (τ a))) * F w) P := fun hF =>
      hF.bdd_mul cG.measurable.aestronglyMeasurable (.of_forall fun w => pb fun a => w (τ a))
    have d4 : |∫ w, (∏ a, γ a (w (τ a))) * φ (w s) ∂P - ∫ w, (∏ a, γ a (w (τ a))) * u (w s) ∂P| ≤ V⁻¹ * (‖tl D u - tl D φ‖ * S) := by
      rw [← integral_sub (bmul i3) (bmul i2)]
      refine abs_integral_le_integral_abs.trans (le_trans (integral_mono ((bmul i3).sub (bmul i2)).abs i1.abs fun w => ?_) (b1.trans (le_of_eq ?_)))
      · simp only [← mul_sub, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (pb fun a => w (τ a))
      · rw [norm_sub_rev]; congr 3
        exact (tl_sub Lφ hu)
    have d5 := abs_sub_le (∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ∫ w, (∏ a, γ a (w (τ a))) * f (w (s + t.toNNReal)) ∂P) (∫ w, (∏ a, γ a (w (τ a))) * φ (w s) ∂P) (∫ w, (∏ a, γ a (w (τ a))) * u (w s) ∂P)
    have d6 : V⁻¹ * (‖tl D u - tl D φ‖ * S) ≤ V⁻¹ * (ε * S) := by gcongr
    refine d5.trans ((add_le_add d3 d4).trans ?_)
    linarith
  have h0 : |(∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ∫ w, (∏ a, γ a (w (τ a))) * f (w (s + t.toNNReal)) ∂P) - ∫ w, (∏ a, γ a (w (τ a))) * u (w s) ∂P| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 := main (η / (2 * (V⁻¹ * S) + 1)) (by positivity)
    refine h1.trans ?_
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (inv_pos.2 hV).le (norm_nonneg (tl D fun _ => (1:ℝ)))]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end Shy

/-! ## Reflected Brownian motion exists -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]




variable {l : ℕ → ℝ} {M : ℕ → Measure (ℕ → closure D)} {P : Measure (Paths d)}

lemma past_le (s : ℝ≥0) : Past d s ≤ pathMeasurable d := by
  refine iSup_le fun r => ?_
  exact (continuous_eval_const r.val).measurable.comap_le

/-- Closed conditions at one time. -/
def cyl (s : ℝ≥0) (r : Iic s) : Set (Set (Paths d)) := {A | ∃ F : Set (E d), IsClosed F ∧ (fun w : Paths d => w r.val) ⁻¹' F = A}

lemma past_gen (s : ℝ≥0) : Past d s = MeasurableSpace.generateFrom (piiUnionInter (cyl (d := d) s) univ) := by
  refine le_antisymm (iSup_le fun r => ?_) (generateFrom_piiUnionInter_le _ (fun r => ?_) _)
  · rw [(BorelSpace.measurable_eq : (inferInstance : MeasurableSpace (E d)) = _), borel_eq_generateFrom_isClosed, MeasurableSpace.comap_generateFrom]
    exact (MeasurableSpace.generateFrom_mono (fun A hA => by obtain ⟨F, hF, rfl⟩ := hA; exact ⟨F, hF, rfl⟩)).trans (le_generateFrom_piiUnionInter univ (mem_univ r))
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨F, hF, rfl⟩
    exact le_iSup (fun r : Iic s => MeasurableSpace.comap (fun w : Paths d => w r.val) inferInstance) r _ ⟨F, hF.measurableSet, rfl⟩

/-- Closed conditions at finitely many times as limits of products of continuous functions. -/
lemma cyl_lim {I : Type} (e : I → ℝ≥0) (t : Finset I) (f : I → Set (Paths d)) (hf : ∀ r ∈ t, ∃ F : Set (E d), IsClosed F ∧ (fun w : Paths d => w (e r)) ⁻¹' F = f r) :
    MeasurableSet (⋂ r ∈ t, f r) ∧ ∃ γ : ℕ → t → E d → ℝ, (∀ n r, Continuous (γ n r)) ∧ (∀ n r x, |γ n r x| ≤ 1) ∧
      ∀ (P : Measure (Paths d)) (W : Paths d → ℝ), Integrable W P →
        Tendsto (fun n => ∫ w, (∏ r, γ n r (w (e r.1))) * W w ∂P) atTop (𝓝 (∫ w in ⋂ r ∈ t, f r, W w ∂P)) := by
  choose F hF1 hF2 using fun r : t => hf r.1 r.2
  have dp : ∀ n : ℕ, (0:ℝ) < 1 / (n + 1) := fun n => by positivity
  let γ : ℕ → t → E d → ℝ := fun n r x => (thickenedIndicator (dp n) (F r) x : ℝ)
  have cγ : ∀ n r, Continuous (γ n r) := fun n r => NNReal.continuous_coe.comp (thickenedIndicator (dp n) (F r)).continuous
  have bγ : ∀ n r x, |γ n r x| ≤ 1 := fun n r x => by
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast thickenedIndicator_le_one (dp n) (F r) x
  have mB : MeasurableSet (⋂ r ∈ t, f r) := by
    refine Finset.measurableSet_biInter t fun r hr => ?_
    rw [← hF2 ⟨r, hr⟩]
    exact (continuous_eval_const (e r)).measurable (hF1 ⟨r, hr⟩).measurableSet
  refine ⟨mB, γ, cγ, bγ, fun P W iW => ?_⟩
  have lim : Tendsto (fun n => ∫ w, (∏ r, γ n r (w (e r.1))) * W w ∂P) atTop (𝓝 (∫ w, (⋂ r ∈ t, f r).indicator W w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => |W w|) (fun n => ?_) iW.abs (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
    · refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) iW.1
      exact continuous_finsetProd _ fun r _ => (cγ n r).comp (continuous_eval_const _)
    · rw [norm_mul, norm_prod]
      exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => bγ n r _)
    · have h1 : ∀ r : t, Tendsto (fun n => γ n r (w (e r.1))) atTop (𝓝 ((F r).indicator (fun _ => (1:ℝ)) (w (e r.1)))) := fun r => by
        have h2 := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure dp tendsto_one_div_add_atTop_nhds_zero_nat (F r)) (w (e r.1))
        rw [(hF1 r).closure_eq] at h2
        have h3 := (NNReal.continuous_coe.tendsto _).comp h2
        refine h3.trans (le_of_eq ?_)
        congr 1
        by_cases hx : w (e r.1) ∈ F r <;> simp [hx]
      have h4 := (tendsto_finsetProd Finset.univ fun r _ => h1 r).mul_const (W w)
      refine h4.trans (le_of_eq ?_)
      congr 1
      by_cases hw : w ∈ ⋂ r ∈ t, f r
      · rw [indicator_of_mem hw, Finset.prod_eq_one, one_mul]
        intro r _
        refine indicator_of_mem ?_ _
        have := mem_iInter₂.1 hw r.1 r.2
        rw [← hF2 r] at this; exact this
      · rw [indicator_of_notMem hw]
        simp only [mem_iInter, not_forall] at hw
        obtain ⟨r, hr, hw⟩ := hw
        rw [Finset.prod_eq_zero (Finset.mem_univ ⟨r, hr⟩), zero_mul]
        refine indicator_of_notMem (fun h => hw ?_) _
        rw [← hF2 ⟨r, hr⟩]; exact h
  rw [integral_indicator mB] at lim
  exact lim

/-- A variable that vanishes against products of continuous functions of the past vanishes on every past event. -/
theorem past_zero [IsProbabilityMeasure P] {s : ℝ≥0} {W : Paths d → ℝ} (iW : Integrable W P)
    (H : ∀ (ι : Type) [Fintype ι] (τ : ι → ℝ≥0) (γ : ι → E d → ℝ), (∀ a, τ a ≤ s) → (∀ a, Continuous (γ a)) → (∀ a x, |γ a x| ≤ 1) →
      ∫ w, (∏ a, γ a (w (τ a))) * W w ∂P = 0) {B : Set (Paths d)} (hB : MeasurableSet[Past d s] B) : ∫ w in B, W w ∂P = 0 := by
  have tot : ∫ w, W w ∂P = 0 := by
    have := H Empty (fun a => a.elim) (fun a => a.elim) (fun a => a.elim) (fun a => a.elim) (fun a => a.elim)
    simpa using this
  refine MeasurableSpace.induction_on_inter (C := fun B _ => ∫ w in B, W w ∂P = 0) (past_gen s) (isPiSystem_piiUnionInter _ (fun r => ?_) _) (by simp) ?_ ?_ ?_ B hB
  · rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ -
    exact ⟨F ∩ G, hF.inter hG, rfl⟩
  · rintro _ ⟨t, -, f, hf, rfl⟩
    obtain ⟨mB, γ, cγ, bγ, lim⟩ := cyl_lim (fun r : Iic s => r.1) t f fun r hr => hf r hr
    refine tendsto_nhds_unique (lim P W iW) (tendsto_const_nhds.congr fun n => ?_)
    exact (H t (fun r => r.1.1) (γ n) (fun r => r.1.2) (cγ n) (bγ n)).symm
  · intro A hA h
    have := integral_add_compl (past_le s _ hA) iW
    rw [h, zero_add, tot] at this; exact this
  · intro f hd hf h
    rw [integral_iUnion (fun i => past_le s _ (hf i)) hd iW.integrableOn]
    simp [h]

lemma exp_ioi_int {c : ℝ} (hc : 0 < c) : ∫ t in Ioi (0:ℝ), Real.exp (-c * t) = 1 / c := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hc)]; simp

/-- Occupation integrals are controlled by the `L²` norm. -/
lemma Lim.occ (h : Lim D l M P) (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) {c : ℝ} (hc : 0 < c)
    {g : E d → ℝ} (mg : Measurable g) {K : ℝ} (hK : ∀ x ∈ closure D, |g x| ≤ K) (s : ℝ≥0) :
    (∀ᵐ w ∂P, IntegrableOn (fun t : ℝ => Real.exp (-c * t) * g (w (s + t.toNNReal))) (Ioi 0)) ∧
    Integrable (Occ c g s) P ∧ ∫ w, |Occ c g s w| ∂P ≤ 1 / c * ((It (tl D fun _ => 1))⁻¹ * (‖tl D g‖ * ‖tl D fun _ => 1‖)) := by
  have := h.prob
  have cs : Continuous fun p : Paths d × ℝ => p.1 (s + p.2.toNNReal) := by fun_prop
  have mF : Measurable fun p : Paths d × ℝ => Real.exp (-c * p.2) * g (p.1 (s + p.2.toNNReal)) :=
    (by fun_prop : Measurable fun p : Paths d × ℝ => Real.exp (-c * p.2)).mul (mg.comp cs.measurable)
  have Lg : MemLp g 2 (m D) := memLp_bdd mg.aestronglyMeasurable (C := K) (ae_restrict_of_forall_mem hD.measurableSet fun x hx => hK x (subset_closure hx))
  have iF : Integrable (fun p : Paths d × ℝ => Real.exp (-c * p.2) * g (p.1 (s + p.2.toNNReal))) (P.prod (volume.restrict (Ioi (0:ℝ)))) := by
    have h2 : Integrable (fun p : Paths d × ℝ => (1:ℝ) * (Real.exp (-c * p.2) * K)) (P.prod (volume.restrict (Ioi (0:ℝ)))) :=
      (integrable_const (1:ℝ)).mul_prod ((exp_ioi hc).mul_const K)
    refine h2.mono' mF.aestronglyMeasurable ?_
    have h3 : ∀ᵐ p ∂(P.prod (volume.restrict (Ioi (0:ℝ)))), ∀ t, p.1 t ∈ closure D := Measure.quasiMeasurePreserving_fst.ae h.mem
    filter_upwards [h3] with p hp
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    gcongr; exact hK _ (hp _)
  refine ⟨iF.prod_right_ae, iF.integral_prod_left, ?_⟩
  have iA := iF.norm
  calc ∫ w, |Occ c g s w| ∂P ≤ ∫ w, (∫ t in Ioi (0:ℝ), ‖Real.exp (-c * t) * g (w (s + t.toNNReal))‖) ∂P := by
        refine integral_mono iF.integral_prod_left.abs iA.integral_prod_left fun w => ?_
        exact norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0:ℝ))) fun t => Real.exp (-c * t) * g (w (s + t.toNNReal))
    _ = ∫ t in Ioi (0:ℝ), (∫ w, ‖Real.exp (-c * t) * g (w (s + t.toNNReal))‖ ∂P) := integral_integral_swap iA
    _ ≤ ∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ((It (tl D fun _ => 1))⁻¹ * (‖tl D g‖ * ‖tl D fun _ => 1‖)) := by
        refine integral_mono iA.integral_prod_right ((exp_ioi hc).mul_const _) fun t => ?_
        simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [integral_const_mul]
        gcongr; exact (h.marg_L1 hD hb hne _ Lg).2
    _ = _ := by rw [integral_mul_const, exp_ioi_int hc]

/-- The limit is reflected Brownian motion. -/
theorem Lim.reflected (h : Lim D l M P) (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) : ReflectedLaw D P := by
  have := h.prob
  refine ⟨h.prob, h.mem, fun s _ => ⟨?_, fun c hc f u mf bf mu bu hr B hB => ?_⟩⟩
  · rw [h.marg hD hb hne]; exact Measure.smul_absolutelyContinuous
  obtain ⟨K, hK⟩ := bf
  have Lf : MemLp f 2 (m D) := memLp_bdd mf.aestronglyMeasurable (.of_forall hK)
  obtain ⟨Lu, hu⟩ := (res_iff hD hc Lf).1 hr
  have mB := past_le s _ hB
  change ∫ w in B, Occ c f s w ∂P = _
  have hV := vol_pos hD hne
  set V := It (tl D fun _ => 1)
  set S := ‖tl D fun _ => (1:ℝ)‖
  have main : ∀ ε > 0, |(∫ w in B, Occ c f s w ∂P) - ∫ w in B, u (w s) ∂P| ≤ 2 * (1 / c * (V⁻¹ * S)) * ε := by
    intro ε hε
    obtain ⟨φ, cφ, Lφ, hφ⟩ := dense_cont Lf hε
    obtain ⟨K', hK0', hK'⟩ := exists_bd hb cφ
    let v : E d → ℝ := ⇑(Rs D c (tl D φ))
    have Lv : MemLp v 2 (m D) := Lp.memLp _
    have hv : tl D v = Rs D c (tl D φ) := tl_coe _
    obtain ⟨p1, p2, -⟩ := h.occ hD hb hne hc cφ.measurable hK' s
    obtain ⟨q1, q2, -⟩ := h.occ hD hb hne hc mf (fun x _ => hK x) s
    obtain ⟨-, r2, r3⟩ := h.occ hD hb hne hc (mf.sub cφ.measurable) (K := K + K') (fun x hx => (abs_sub _ _).trans (add_le_add (hK x) (hK' x hx))) s
    have iv := (h.marg_L1 hD hb hne s Lv).1
    have iu := (h.marg_L1 hD hb hne s Lu).1
    have z := past_zero (P := P) (s := s) (W := fun w => Occ c φ s w - v (w s)) (p2.sub iv) (fun ι _ τ γ hτ cγ bγ => by
      have bmul : ∀ {F : Paths d → ℝ}, Integrable F P → Integrable (fun w => (∏ a, γ a (w (τ a))) * F w) P := fun hF =>
        hF.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (continuous_finsetProd _ fun r _ => (cγ r).comp (continuous_eval_const _))) (.of_forall fun w => by
          rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun r _ => bγ r _)
      simp only [mul_sub]
      rw [integral_sub (bmul p2) (bmul iv), h.ident hD hb hne hτ cγ bγ hc cφ Lv hv, sub_self]) hB
    rw [integral_sub p2.integrableOn iv.integrableOn, sub_eq_zero] at z
    have e1 : |(∫ w in B, Occ c f s w ∂P) - ∫ w in B, Occ c φ s w ∂P| ≤ 1 / c * (V⁻¹ * (ε * S)) := by
      rw [← integral_sub q2.integrableOn p2.integrableOn]
      refine abs_integral_le_integral_abs.trans ((setIntegral_le_integral (q2.sub p2).abs (.of_forall fun _ => abs_nonneg _)).trans ?_)
      have : ∫ w, |Occ c f s w - Occ c φ s w| ∂P = ∫ w, |Occ c (f - φ) s w| ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [p1, q1] with w a b
        congr 1
        rw [Occ, Occ, Occ, ← integral_sub b a]
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [Pi.sub_apply]; ring
      change ∫ w, |Occ c f s w - Occ c φ s w| ∂P ≤ _
      rw [this]
      refine r3.trans ?_
      have e := tl_sub Lf Lφ
      change tl D (f - φ) = _ at e
      rw [e]; gcongr
    have e2 : |(∫ w in B, v (w s) ∂P) - ∫ w in B, u (w s) ∂P| ≤ V⁻¹ * (1 / c * ε * S) := by
      rw [← integral_sub iv.integrableOn iu.integrableOn]
      refine abs_integral_le_integral_abs.trans ((setIntegral_le_integral (iv.sub iu).abs (.of_forall fun _ => abs_nonneg _)).trans ?_)
      refine (h.marg_L1 hD hb hne s (Lv.sub Lu)).2.trans ?_
      have e := tl_sub Lv Lu
      change tl D (v - u) = _ at e
      rw [e, hv, hu, ← map_sub]
      have n := Abs.R_norm (ι := iot D) iot_le hc (tl D φ - tl D f)
      change c * ‖Rs D c (tl D φ - tl D f)‖ ≤ _ at n
      rw [norm_sub_rev (tl D φ)] at n
      gcongr
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
      exact n.trans hφ
    rw [z] at e1
    refine (abs_sub_le _ _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))
  have h0 : |(∫ w in B, Occ c f s w ∂P) - ∫ w in B, u (w s) ∂P| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have pc : 0 ≤ 1 / c * (V⁻¹ * S) := by positivity
    have h1 := main (η / (2 * (1 / c * (V⁻¹ * S)) + 1)) (by positivity)
    refine h1.trans ?_
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end Shy

/-! ## Gluing two copies -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ}





instance : PolishSpace (Paths d) := by
  have : CompleteSpace (Paths d) := inferInstance
  infer_instance

lemma all_gen : pathMeasurable d = MeasurableSpace.generateFrom (piiUnionInter (fun r : ℝ≥0 => {A | ∃ F : Set (E d), IsClosed F ∧ (fun w : Paths d => w r) ⁻¹' F = A}) univ) := by
  refine le_antisymm ?_ (generateFrom_piiUnionInter_le _ (fun r => ?_) _)
  · have h := @meas_paths d (Paths d) (MeasurableSpace.generateFrom (piiUnionInter (fun r : ℝ≥0 => {A | ∃ F : Set (E d), IsClosed F ∧ (fun w : Paths d => w r) ⁻¹' F = A}) univ)) id fun r => by
      refine @measurable_of_isClosed _ _ _ _ _ (_) _ fun F hF => ?_
      exact (le_generateFrom_piiUnionInter (π := fun r : ℝ≥0 => {A | ∃ F : Set (E d), IsClosed F ∧ (fun w : Paths d => w r) ⁻¹' F = A}) univ (mem_univ r)) _ (.basic _ ⟨F, hF, rfl⟩)
    exact fun A hA => h hA
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨F, hF, rfl⟩
    exact (continuous_eval_const r).measurable hF.measurableSet

/-- Laws on path space are determined by finitely many times. -/
theorem path_ext {μ ν : Measure (Paths d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : ∀ (ι : Type) [Fintype ι] (τ : ι → ℝ≥0) (γ : ι → E d → ℝ), (∀ a, Continuous (γ a)) → (∀ a x, |γ a x| ≤ 1) →
      ∫ w, (∏ a, γ a (w (τ a))) ∂μ = ∫ w, (∏ a, γ a (w (τ a))) ∂ν) : μ = ν := by
  refine ext_of_generate_finite _ all_gen (isPiSystem_piiUnionInter _ (fun r => ?_) _) ?_ (by simp)
  · rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ -
    exact ⟨F ∩ G, hF.inter hG, rfl⟩
  · rintro _ ⟨t, -, f, hf, rfl⟩
    obtain ⟨mB, γ, cγ, bγ, lim⟩ := cyl_lim (fun r : ℝ≥0 => r) t f fun r hr => hf r hr
    have h1 := lim μ (fun _ => 1) (integrable_const _)
    have h2 := lim ν (fun _ => 1) (integrable_const _)
    simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h1 h2
    have h3 := tendsto_nhds_unique h1 (h2.congr fun n => (H t (fun r => r.1) (γ n) (cγ n) (bγ n)).symm)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h3

/-- Gluing two copies along opposite projections. -/
theorem glue {P : Measure (Paths d)} [IsProbabilityMeasure P] {p : Paths d → Paths d} (mp : Measurable p)
    (sy : (P.map p).map Neg.neg = P.map p) :
    ∃ Q : Measure (Paths d × Paths d), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧ Q.map Prod.snd = P ∧ ∀ᵐ q ∂Q, p q.2 = -p q.1 := by
  have mn : Measurable (Neg.neg : Paths d → Paths d) := continuous_neg.measurable
  set ν := P.map p
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mp.aemeasurable
  let κ : Kernel (Paths d) (Paths d) := condDistrib id p P
  let κ' : Kernel (Paths d) (Paths d) := κ.comap Neg.neg mn
  have h1 : κ ∘ₘ ν = P := by
    have := condDistrib_comp_map (Y := id) (μ := P) mp.aemeasurable aemeasurable_id
    rwa [Measure.map_id] at this
  have h2 : κ' ∘ₘ ν = P := by
    refine Eq.trans ?_ h1
    conv_rhs => rw [← sy]
    ext A hA
    rw [Measure.bind_apply hA κ'.aemeasurable, Measure.bind_apply hA κ.aemeasurable, lintegral_map (κ.measurable_coe hA) mn]
    rfl
  have ae1 : ∀ᵐ U ∂ν, ∀ᵐ x ∂(κ U), p x = U := by
    have h3 := compProd_map_condDistrib (mβ := pathMeasurable d) (X := p) (Y := id) (μ := P) aemeasurable_id
    have m1 : MeasurableSet {z : Paths d × Paths d | p z.2 = z.1} := measurableSet_eq_fun (mp.comp measurable_snd) measurable_fst
    refine (Measure.ae_compProd_iff m1).1 ?_
    change ∀ᵐ z ∂(P.map p ⊗ₘ condDistrib id p P), _
    rw [h3, ae_map_iff (by fun_prop) m1]
    exact .of_forall fun _ => rfl
  have ae2 : ∀ᵐ U ∂ν, ∀ᵐ x ∂(κ' U), p x = -U := by
    rw [← sy] at ae1
    exact ae_of_ae_map mn.aemeasurable ae1
  refine ⟨(κ ×ₖ κ') ∘ₘ ν, inferInstance, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ h1
    rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  · refine Eq.trans ?_ h2
    rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
  · have m1 : MeasurableSet {z : Paths d × Paths d | p z.2 = -p z.1} := measurableSet_eq_fun (mp.comp measurable_snd) (mn.comp (mp.comp measurable_fst))
    rw [Measure.ae_comp_iff m1]
    filter_upwards [ae1, ae2] with U a b
    rw [Kernel.prod_apply]
    have a' := (Measure.quasiMeasurePreserving_fst (μ := κ U) (ν := κ' U)).ae a
    have b' := (Measure.quasiMeasurePreserving_snd (μ := κ U) (ν := κ' U)).ae b
    filter_upwards [a', b'] with z c e
    rw [e, c]

end Shy

/-! ## Symmetry gives a shy coupling -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]






/-- An averaged reflection `J` that commutes with the resolvent and reverses the projection `p`. -/
structure Sy (D : Set (E d)) [IsFiniteMeasure (m D)] (p : E d →L[ℝ] E d) (J : L D →L[ℝ] L D) : Prop where
  symm : ∀ h k, ⟪J h, k⟫ = ⟪h, J k⟫
  one : J (tl D fun _ => 1) = tl D fun _ => 1
  mul : ∀ g : E d → ℝ, Continuous g → ∀ f, J (mu (fun x => g (p x)) f) = mu (fun x => g (-p x)) (J f)
  comm : ∀ l, 0 < l → ∀ f, J (Rs D l f) = Rs D l (J f)

/-- Composition of a path with a continuous linear map. -/
def pj (p : E d →L[ℝ] E d) (w : Paths d) : Paths d := (⟨p, p.continuous⟩ : C(E d, E d)).comp w

lemma pj_apply (p : E d →L[ℝ] E d) (w : Paths d) (t : ℝ≥0) : pj p w t = p (w t) := rfl

lemma pj_meas (p : E d →L[ℝ] E d) : Measurable (pj p) :=
  (ContinuousMap.continuous_postcomp (⟨p, p.continuous⟩ : C(E d, E d))).measurable

lemma Sy.fw {p : E d →L[ℝ] E d} {J : L D →L[ℝ] L D} (h : Sy D p J) {l : ℝ} (hl : 0 < l) {g : ℕ → E d → ℝ} (cg : ∀ i, Continuous (g i)) (N : ℕ) :
    J (fw (Kl D l) (tl D fun _ => 1) (fun i x => g i (p x)) N) = fw (Kl D l) (tl D fun _ => 1) (fun i x => g i (-p x)) N := by
  induction N with
  | zero => rw [Shy.fw, Shy.fw, h.mul _ (cg 0), h.one]
  | succ N ih =>
    rw [Shy.fw, Shy.fw, h.mul _ (cg _), ← ih]
    congr 1
    rw [Kl, smul_apply, smul_apply, map_smul, h.comm l hl]

lemma Sy.It {p : E d →L[ℝ] E d} {J : L D →L[ℝ] L D} (h : Sy D p J) (f : L D) : It (J f) = It f := by
  rw [Shy.It, ← h.symm, h.one]; rfl

variable {l : ℕ → ℝ} {M : ℕ → Measure (ℕ → closure D)} {P : Measure (Paths d)}

/-- The law of the projected path is symmetric. -/
theorem Lim.sym (h : Lim D l M P) {p : E d →L[ℝ] E d} {J : L D →L[ℝ] L D} (hJ : Sy D p J) :
    (P.map (pj p)).map Neg.neg = P.map (pj p) := by
  classical
  have := h.prob
  have mn : Measurable (Neg.neg : Paths d → Paths d) := continuous_neg.measurable
  have i1 : IsProbabilityMeasure (P.map (pj p)) := Measure.isProbabilityMeasure_map (pj_meas p).aemeasurable
  have i2 : IsProbabilityMeasure ((P.map (pj p)).map Neg.neg) := Measure.isProbabilityMeasure_map mn.aemeasurable
  refine path_ext fun ι _ τ γ cγ bγ => ?_
  have cG : Continuous fun w : Paths d => ∏ a, γ a (w (τ a)) := continuous_finsetProd _ fun a _ => (cγ a).comp (continuous_eval_const _)
  have cG' : Continuous fun w : Paths d => ∏ a, γ a ((-w) (τ a)) := cG.comp continuous_neg
  rw [integral_map mn.aemeasurable cG.measurable.aestronglyMeasurable, integral_map (pj_meas p).aemeasurable cG.measurable.aestronglyMeasurable,
    integral_map (pj_meas p).aemeasurable cG'.measurable.aestronglyMeasurable]
  change ∫ w, ∏ a, γ a (-p (w (τ a))) ∂P = ∫ w, ∏ a, γ a (p (w (τ a))) ∂P
  let idx : ℕ → ι → ℕ := fun n a => ⌊(τ a:ℝ) * l n⌋₊
  have c1 := h.conv (fun a n => idx n a) τ (fun a => h.fl (τ a)) (fun y => ∏ a, γ a (-p (y a))) (continuous_finsetProd _ fun a _ => (cγ a).comp (by fun_prop))
  have c2 := h.conv (fun a n => idx n a) τ (fun a => h.fl (τ a)) (fun y => ∏ a, γ a (p (y a))) (continuous_finsetProd _ fun a _ => (cγ a).comp (by fun_prop))
  refine tendsto_nhds_unique c1 (c2.congr fun n => ?_)
  let N := ∑ a, idx n a
  have hN : ∀ a, idx n a ≤ N := fun a => Finset.single_le_sum (f := idx n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have e : ∀ δ : ι → E d → ℝ, (∀ a, Continuous (δ a)) → ∫ w, ∏ a, δ a (w (idx n a)) ∂(M n) =
      (Shy.It (tl D fun _ => 1))⁻¹ * Shy.It (Shy.fw (Kl D (l n)) (tl D fun _ => 1) (fun i x => ∏ a with idx n a = i, δ a x) N) := fun δ cδ => by
    rw [← (h.ch n).2 N _ fun i => continuous_finsetProd _ fun a _ => cδ a]
    exact integral_congr_ae (.of_forall fun w => (chain_family (idx n) δ hN w).symm)
  rw [e (fun a x => γ a (p x)) fun a => (cγ a).comp p.continuous, e (fun a x => γ a (-p x)) fun a => (cγ a).comp p.continuous.neg  ]
  have f1 := hJ.fw (h.pos n) (g := fun i x => ∏ a with idx n a = i, γ a x) (fun i => continuous_finsetProd _ fun a _ => cγ a) N
  have f2 := hJ.It (Shy.fw (Kl D (l n)) (tl D fun _ => 1) (fun i x => ∏ a with idx n a = i, γ a (p x)) N)
  rw [f1] at f2
  congr 1
  exact f2.symm

/-- Existence of a shy coupling. -/
theorem exists_shy (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) {p : E d →L[ℝ] E d} {J : L D →L[ℝ] L D} (hJ : Sy D p J)
    (hp : ∀ x, ‖p x‖ ≤ ‖x‖) (hr : ∀ x ∈ D, 1 / 2 ≤ ‖p x‖) : ∃ Q, Shy D Q := by
  obtain ⟨l, M, P, h⟩ := exists_lim hD hb hne
  have := h.prob
  obtain ⟨Q, q0, q1, q2, q3⟩ := glue (pj_meas p) (h.sym hJ)
  have hr' : ∀ x ∈ closure D, 1 / 2 ≤ ‖p x‖ := fun x hx =>
    closure_minimal hr (isClosed_le continuous_const p.continuous.norm) hx
  refine ⟨Q, q0, q1 ▸ h.reflected hD hb hne, q2 ▸ h.reflected hD hb hne, 1, one_pos, ?_⟩
  have h1 : ∀ᵐ q ∂Q, ∀ t, q.1 t ∈ closure D := by
    have := h.mem; rw [← q1] at this; exact ae_of_ae_map measurable_fst.aemeasurable this
  have h2 : ∀ᵐ q ∂Q, ∀ t : ℝ≥0, (1:ℝ) ≤ dist (q.1 t) (q.2 t) := by
    filter_upwards [h1, q3] with q a b t
    have e : p (q.2 t) = -p (q.1 t) := by
      have := congrArg (fun w : Paths d => w t) b; exact this
    have := hr' _ (a t)
    rw [dist_eq_norm]
    refine le_trans ?_ (hp _)
    rw [map_sub, e, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    norm_num; linarith
  have h3 : Q {q | ∀ t : ℝ≥0, (1:ℝ) ≤ dist (q.1 t) (q.2 t)} = 1 := by
    rw [← measure_univ (μ := Q)]
    exact measure_congr (eventuallyEq_univ.2 h2)
  rw [h3]; exact one_pos

end Shy

/-! ## The domain and its averaged reflection -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid










/-- The vertical unit vector. -/
noncomputable abbrev e2 : E 3 := EuclideanSpace.single 2 1

/-- Projection onto the horizontal plane. -/
noncomputable def pr : E 3 →L[ℝ] E 3 := ContinuousLinearMap.id ℝ (E 3) - (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e2

lemma pr_apply (x : E 3) : pr x = x - x 2 • e2 := rfl
@[simp] lemma pr0 (x : E 3) : pr x 0 = x 0 := by simp [pr_apply]
@[simp] lemma pr1 (x : E 3) : pr x 1 = x 1 := by simp [pr_apply]
@[simp] lemma pr2 (x : E 3) : pr x 2 = 0 := by simp [pr_apply]

lemma pr_norm (x : E 3) : ‖pr x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp; positivity

/-- The square annulus, times an interval. -/
def Db : Set (E 3) := {x | |x 0| < 4 ∧ |x 1| < 1 ∧ |x 2| < 1 ∧ (2 < |x 0| ∨ 1 / 2 < |x 1|)}

/-- The domain: the annulus times an interval, with a horizontal slit removed. -/
def Dm : Set (E 3) := {x | x ∈ Db ∧ (x 2 ≠ 0 ∨ x 0 < -(7 / 2) ∨ -(5 / 2) < x 0 ∨ 1 / 2 < |x 1|)}

lemma cc (i : Fin 3) : Continuous fun x : E 3 => x i := (coord_smooth i).continuous

lemma Db_open : IsOpen Db := by
  have := cc
  refine (isOpen_lt (this 0).abs continuous_const).inter ((isOpen_lt (this 1).abs continuous_const).inter ((isOpen_lt (this 2).abs continuous_const).inter ?_))
  exact (isOpen_lt continuous_const (this 0).abs).union (isOpen_lt continuous_const (this 1).abs)

lemma Dm_open : IsOpen Dm := by
  have := cc
  refine Db_open.inter ((isOpen_ne_fun (this 2) continuous_const).union ((isOpen_lt (this 0) continuous_const).union ((isOpen_lt continuous_const (this 0)).union (isOpen_lt continuous_const (this 1).abs))))

lemma Db_bdd : Bornology.IsBounded Db := by
  refine isBounded_iff_forall_norm_le.2 ⟨6, fun x hx => ?_⟩
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  obtain ⟨h0, h1, h2, -⟩ := hx
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]

lemma Dm_sub : Dm ⊆ Db := fun _ h => h.1
lemma Dm_bdd : Bornology.IsBounded Dm := Db_bdd.subset Dm_sub

/-- The point facing the slit. -/
noncomputable def p0 : E 3 := EuclideanSpace.single 0 3

lemma p0_mem : p0 ∈ Dm := by
  simp only [Dm, Db, mem_ofPred_eq, p0]
  simp; norm_num

lemma plane_null : volume {x : E 3 | x 2 = 0} = 0 := by
  have h : {x : E 3 | x 2 = 0} = (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap : Set (E 3)) := by ext x; simp
  rw [h]
  refine Measure.addHaar_submodule _ _ fun hc => ?_
  have : e2 ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap := by rw [hc]; trivial
  simp at this

lemma m_eq : m Dm = m Db := by
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.2 Dm_sub]; exact measure_empty
  · refine measure_mono_null (fun x hx => ?_) plane_null
    by_contra h
    exact hx.2 ⟨hx.1, .inl h⟩

instance : IsFiniteMeasure (m Dm) := ⟨by rw [Measure.restrict_apply_univ]; exact Dm_bdd.measure_lt_top⟩

/-- Swap the height with an extra variable and reflect the horizontal part. -/
noncomputable def Sw : (E 3 × ℝ) →ₗ[ℝ] (E 3 × ℝ) where
  toFun q := (-pr q.1 + q.2 • e2, q.1 2)
  map_add' a b := by ext i <;> simp [add_smul]; ring
  map_smul' c a := by ext i <;> simp [mul_smul]

lemma Sw_apply (q : E 3 × ℝ) : Sw q = (-pr q.1 + q.2 • e2, q.1 2) := rfl
@[simp] lemma Sw0 (q : E 3 × ℝ) : (Sw q).1 0 = -q.1 0 := by simp [Sw_apply]
@[simp] lemma Sw1 (q : E 3 × ℝ) : (Sw q).1 1 = -q.1 1 := by simp [Sw_apply]
@[simp] lemma Sw2 (q : E 3 × ℝ) : (Sw q).1 2 = q.2 := by simp [Sw_apply]
@[simp] lemma Sw3 (q : E 3 × ℝ) : (Sw q).2 = q.1 2 := rfl

lemma E3_ext {x y : E 3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

lemma Sw_Sw (q : E 3 × ℝ) : Sw (Sw q) = q := Prod.ext (E3_ext (by simp) (by simp) (by simp)) (by simp)

lemma Sw_cont : Continuous Sw := Sw.continuous_of_finiteDimensional

lemma Sw_vol : MeasurePreserving Sw ((volume : Measure (E 3)).prod (volume : Measure ℝ)) (volume.prod volume) := by
  refine ⟨Sw_cont.measurable, ?_⟩
  have hd : LinearMap.det Sw * LinearMap.det Sw = 1 := by
    rw [← LinearMap.det_comp, show Sw ∘ₗ Sw = LinearMap.id from LinearMap.ext Sw_Sw, LinearMap.det_id]
  have h0 : LinearMap.det Sw ≠ 0 := left_ne_zero_of_mul_eq_one hd
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ h0]
  have : |(LinearMap.det Sw)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 hd with h | h <;> simp [h]
  simp [this]

/-- The uniform law of the extra variable. -/
noncomputable def nu : Measure ℝ := (2:ℝ≥0∞)⁻¹ • volume.restrict (Ioo (-1) 1)

instance : IsProbabilityMeasure nu := ⟨by
  rw [nu, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

lemma mem_Db_iff (q : E 3 × ℝ) : Sw q ∈ Db ×ˢ Ioo (-1:ℝ) 1 ↔ q ∈ Db ×ˢ Ioo (-1:ℝ) 1 := by
  simp only [mem_prod, Db, mem_ofPred_eq, Sw0, Sw1, Sw2, Sw3, abs_neg, mem_Ioo, ← abs_lt]; tauto

lemma Sw_pres : MeasurePreserving Sw ((m Dm).prod nu) ((m Dm).prod nu) := by
  have h : (m Dm).prod nu = (2:ℝ≥0∞)⁻¹ • (volume.prod volume).restrict (Db ×ˢ Ioo (-1:ℝ) 1) := by
    rw [m_eq, nu, Measure.prod_smul_right, Measure.prod_restrict]
  rw [h]
  have h1 := Sw_vol.restrict_preimage (s := Db ×ˢ Ioo (-1:ℝ) 1) (Db_open.measurableSet.prod measurableSet_Ioo)
  rw [show Sw ⁻¹' (Db ×ˢ Ioo (-1:ℝ) 1) = Db ×ˢ Ioo (-1:ℝ) 1 from Set.ext mem_Db_iff] at h1
  exact h1.smul_measure _

lemma f_pres : MeasurePreserving (Prod.fst : E 3 × ℝ → E 3) ((m Dm).prod nu) (m Dm) := measurePreserving_fst

/-- Averaging over the height, combined with the horizontal reflection. -/
noncomputable def Jo : L Dm →L[ℝ] L Dm :=
  (ContinuousLinearMap.adjoint (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst f_pres).toContinuousLinearMap) ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ _ (f_pres.comp Sw_pres)).toContinuousLinearMap

lemma Jo_inner (f g : L Dm) : ⟪Jo f, g⟫ = ∫ q, f (Sw q).1 * g q.1 ∂((m Dm).prod nu) := by
  rw [Jo, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (f_pres.comp Sw_pres), Lp.coeFn_compMeasurePreserving g f_pres] with q a b
  change inner ℝ ((Lp.compMeasurePreserving _ (f_pres.comp Sw_pres) f : Lp ℝ 2 _) q) ((Lp.compMeasurePreserving _ f_pres g : Lp ℝ 2 _) q) = _
  rw [a, b]; simp [mul_comm]

lemma Jo_symm (f g : L Dm) : ⟪Jo f, g⟫ = ⟪f, Jo g⟫ := by
  rw [real_inner_comm (Jo g) f, Jo_inner, Jo_inner]
  have h := Sw_pres.integral_comp (MeasurableEquiv.ofInvolutive Sw Sw_Sw Sw_cont.measurable).measurableEmbedding (fun q => f q.1 * g (Sw q).1)
  refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) (h.trans (integral_congr_ae (.of_forall fun q => mul_comm _ _)))
  change f (Sw q).1 * g q.1 = f (Sw q).1 * g (Sw (Sw q)).1
  rw [Sw_Sw]

lemma ae_fst {q : E 3 → Prop} (h : ∀ᵐ x ∂(m Dm), q x) : ∀ᵐ z ∂((m Dm).prod nu), q z.1 := f_pres.quasiMeasurePreserving.ae h
lemma ae_sw {q : E 3 → Prop} (h : ∀ᵐ x ∂(m Dm), q x) : ∀ᵐ z ∂((m Dm).prod nu), q (Sw z).1 := (f_pres.comp Sw_pres).quasiMeasurePreserving.ae h

lemma Jo_one : Jo (tl Dm fun _ => 1) = tl Dm fun _ => 1 := by
  refine ext_inner_right ℝ fun g => ?_
  rw [Jo_inner, inner_L]
  have h := integral_map (μ := (m Dm).prod nu) (φ := Prod.fst) (f := fun x => (tl Dm fun _ => 1) x * g x) measurable_fst.aemeasurable (by
    rw [f_pres.map_eq]; exact (Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _))
  rw [f_pres.map_eq] at h
  rw [h]
  have o := tl_ae (D := Dm) (memLp_const (1:ℝ))
  refine integral_congr_ae ?_
  filter_upwards [ae_fst o, ae_sw o] with q a b
  rw [a, b]

lemma pr_sw (q : E 3 × ℝ) : pr (Sw q).1 = -pr q.1 := E3_ext (by simp) (by simp) (by simp)

lemma Jo_mul (g : E 3 → ℝ) (cg : Continuous g) (f : L Dm) : Jo (mu (fun x => g (pr x)) f) = mu (fun x => g (-pr x)) (Jo f) := by
  obtain ⟨C, hC⟩ := cont_Bm Dm_open Dm_bdd (cg.comp pr.continuous)
  obtain ⟨C', hC'⟩ := cont_Bm Dm_open Dm_bdd (cg.comp pr.continuous.neg)
  refine ext_inner_right ℝ fun k => ?_
  have h1 : ⟪mu (fun x => g (-pr x)) (Jo f), k⟫ = ⟪Jo f, mu (fun x => g (-pr x)) k⟫ := by
    rw [inner_L, inner_L]
    refine integral_congr_ae ?_
    filter_upwards [mu_ae hC' (Jo f), mu_ae hC' k] with x a b
    change mu (fun x => g (-pr x)) (Jo f) x = g (-pr x) * Jo f x at a
    change mu (fun x => g (-pr x)) k x = g (-pr x) * k x at b
    rw [a, b]; ring
  rw [h1, Jo_inner, Jo_inner]
  refine integral_congr_ae ?_
  filter_upwards [ae_sw (mu_ae hC f), ae_fst (mu_ae hC' k)] with q a b
  change mu (fun x => g (pr x)) f (Sw q).1 = g (pr (Sw q).1) * f (Sw q).1 at a
  change mu (fun x => g (-pr x)) k q.1 = g (-pr q.1) * k q.1 at b
  rw [a, b, pr_sw]; ring

end Shy

/-! ## The reflection commutes with the resolvent -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid











/-- Smooth cut-off in the height that vanishes near the slit and near the lids. -/
noncomputable def zc (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition (n * (1 - t ^ 2) - 1) * Real.smoothTransition (n * t ^ 2 - 1)

lemma zc_smooth (n : ℕ) : ContDiff ℝ ∞ (zc n) := by
  have h := Real.smoothTransition.contDiff (n := ⊤)
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (n:ℝ) * (1 - t ^ 2) - 1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun t : ℝ => (n:ℝ) * t ^ 2 - 1 := by fun_prop
  exact (h.comp h1).mul (h.comp h2)

lemma zc_bd (n : ℕ) (t : ℝ) : |zc n t| ≤ 1 := by
  rw [zc, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

lemma zc_supp (n : ℕ) {t : ℝ} (h : zc n t ≠ 0) : 1 ≤ n * (1 - t ^ 2) ∧ 1 ≤ n * t ^ 2 := by
  constructor
  · by_contra hc
    exact h (by rw [zc, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · by_contra hc
    exact h (by rw [zc, Real.smoothTransition.zero_of_nonpos (x := n * t ^ 2 - 1) (by linarith), mul_zero])

lemma zc_lim {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < 1) : Tendsto (fun n => zc n t) atTop (𝓝 1) := by
  have a1 : 0 < 1 - t ^ 2 := by rw [sub_pos, ← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) h1 (by norm_num)
  have a2 : 0 < t ^ 2 := by positivity
  have b1 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const a1
  have b2 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const a2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [b1.eventually_ge_atTop 2, b2.eventually_ge_atTop 2] with n h1 h2
  rw [zc, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- A horizontal slice of a function, reflected and made constant in height. -/
noncomputable def sl (φ : E 3 → ℝ) (z : ℝ) (x : E 3) : ℝ := φ (-pr x + z • e2)

lemma sl_smooth {φ : E 3 → ℝ} (h : ContDiff ℝ ∞ φ) (z : ℝ) : ContDiff ℝ ∞ (sl φ z) :=
  h.comp ((pr.contDiff.neg).add contDiff_const)

lemma dv_zero_two (z : ℝ) {φ : E 3 → ℝ} (h : ContDiff ℝ ∞ φ) (x : E 3) (i : Fin 3) (hi : i ≠ 2) : dv i (sl φ z) x = -dv i φ (-pr x + z • e2) := by
  have h1 : HasFDerivAt (fun x : E 3 => -pr x + z • e2) (-pr) x := (pr.hasFDerivAt.neg).add_const _
  have h2 := ((h.differentiable (by simp) (-pr x + z • e2)).hasFDerivAt).comp x h1
  rw [dv, show sl φ z = φ ∘ fun x => -pr x + z • e2 from rfl, h2.fderiv, dv]
  have : pr (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 := by
    rw [pr_apply]; simp [hi.symm]
  simp [this]

/-- Testing a Sobolev function against functions that do not depend on height. -/
lemma flat_test {v : E 3 → ℝ} {a : Fin 3 → E 3 → ℝ} (h : SobolevGrad Dm v a) {φ : E 3 → ℝ} (t : Test Dm φ) (z : ℝ) {i : Fin 3} (hi : i ≠ 2) :
    ∫ x in Dm, v x * dv i (sl φ z) x = -∫ x in Dm, a i x * sl φ z x := by
  have h' := grad_iff.1 h
  have ss := sl_smooth t.smooth z
  have hz : ∀ n : ℕ, ContDiff ℝ ∞ fun x : E 3 => zc n (x 2) := fun n => (zc_smooth n).comp (coord_smooth 2)
  have csl : Continuous fun x : E 3 => -pr x + z • e2 := by fun_prop
  have T : ∀ n : ℕ, Test Dm fun x => zc n (x 2) * sl φ z x := fun n => by
    let K : Set (E 3) := {x | -pr x + z • e2 ∈ tsupport φ ∧ 1 ≤ n * (1 - x 2 ^ 2) ∧ 1 ≤ n * x 2 ^ 2}
    have Kc : IsClosed K := by
      have := cc 2
      refine ((isClosed_tsupport φ).preimage csl).inter ((isClosed_le continuous_const ((continuous_const.sub (this.pow 2)).const_mul (n:ℝ))).inter (isClosed_le continuous_const ((this.pow 2).const_mul (n:ℝ))))
    have KD : K ⊆ Dm := fun x ⟨h1, h2, h3⟩ => by
      have h4 := (t.sub h1).1
      simp only [Db, mem_ofPred_eq] at h4
      simp at h4
      have n0 : (0:ℝ) ≤ n := n.cast_nonneg
      have h5 : x 2 ≠ 0 := fun h => by rw [h] at h3; norm_num at h3
      have h6 : x 2 ^ 2 < 1 := by by_contra hc; nlinarith
      refine ⟨⟨h4.1, h4.2.1, ?_, by simpa using h4.2.2.2⟩, .inl h5⟩
      rw [← sq_lt_one_iff_abs_lt_one]; exact h6
    have sK : tsupport (fun x => zc n (x 2) * sl φ z x) ⊆ K := closure_minimal (fun x hx => by
      have hx' : zc n (x 2) * sl φ z x ≠ 0 := hx
      exact ⟨subset_tsupport φ (right_ne_zero_of_mul hx'), zc_supp n (left_ne_zero_of_mul hx')⟩) Kc
    exact ⟨(hz n).mul ss, (isCompact_of_isClosed_isBounded Kc (Dm_bdd.subset KD)).of_isClosed_subset (isClosed_tsupport _) sK, sK.trans KD⟩
  have dT : ∀ n x, dv i (fun x => zc n (x 2) * sl φ z x) x = zc n (x 2) * dv i (sl φ z) x := fun n x => by
    have e1 := ((hz n).differentiable (by simp) x).hasFDerivAt
    have e2 := (ss.differentiable (by simp) x).hasFDerivAt
    have e3 : fderiv ℝ (fun x : E 3 => zc n (x 2)) x (EuclideanSpace.single i 1) = 0 := by
      have h1 := ((zc_smooth n).differentiable (by simp) (x 2)).hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      have : fderiv ℝ (fun x : E 3 => zc n (x 2)) x = _ := h1.fderiv
      rw [this]; simp [hi.symm]
    have e4 : fderiv ℝ (fun x => zc n (x 2) * sl φ z x) x = _ := (e1.mul e2).fderiv
    rw [dv, e4]; simp [e3, dv]
  have key := fun n => (h'.2 i).2 _ (T n)
  simp only [dT] at key
  have pt : ∀ᵐ x ∂(m Dm), Tendsto (fun n => zc n (x 2)) atTop (𝓝 1) := by
    filter_upwards [ae_restrict_mem Dm_open.measurableSet, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 plane_null)] with x h1 h2
    exact zc_lim h2 h1.1.2.2.1
  obtain ⟨C, hC⟩ : ∃ C, Bm Dm (dv i (sl φ z)) C := cont_Bm Dm_open Dm_bdd ((ss.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨C', hC'⟩ : ∃ C, Bm Dm (sl φ z) C := cont_Bm Dm_open Dm_bdd ss.continuous
  have lim : ∀ {f g : E 3 → ℝ}, MemLp f 2 (m Dm) → MemLp g 2 (m Dm) → Tendsto (fun n => ∫ x in Dm, f x * (zc n (x 2) * g x)) atTop (𝓝 (∫ x in Dm, f x * g x)) := by
    intro f g hf hg
    refine tendsto_integral_of_dominated_convergence (fun x => |f x * g x|) (fun n => ?_) (hf.integrable_mul hg).abs (fun n => .of_forall fun x => ?_) ?_
    · exact hf.1.mul ((hz n).continuous.aestronglyMeasurable.mul hg.1)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      gcongr; exact mul_le_of_le_one_left (abs_nonneg _) (zc_bd n _)
    · filter_upwards [pt] with x hx
      simpa using (hx.mul_const (g x)).const_mul (f x)
  have l1 := lim h'.1 hC.memLp
  have l2 := (lim (h'.2 i).1 hC'.memLp).neg
  exact tendsto_nhds_unique l1 (l2.congr fun n => (key n).symm)

/-- Fubini for the averaged reflection. -/
lemma Jo_test (v : L Dm) {g : E 3 → ℝ} (cg : Continuous g) :
    ∫ x in Dm, Jo v x * g x = ∫ z, (∫ x in Dm, v x * sl g z x) ∂nu ∧
    ∫ x in Dm, Jo v x * g x = ∫ x in Dm, v x * ∫ z, sl g z x ∂nu := by
  obtain ⟨C, hC⟩ := cont_Bm Dm_open Dm_bdd cg
  have h1 : ∫ x in Dm, Jo v x * g x = ⟪Jo v, tl Dm g⟫ := by
    rw [real_inner_comm, inner_tl hC.memLp]; exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
  rw [h1, Jo_symm, real_inner_comm, Jo_inner]
  have h2 : ∫ q, (tl Dm g) (Sw q).1 * v q.1 ∂((m Dm).prod nu) = ∫ q, v q.1 * sl g q.2 q.1 ∂((m Dm).prod nu) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_sw (tl_ae hC.memLp)] with q a
    rw [a, mul_comm]; rfl
  rw [h2]
  have iv : Integrable v (m Dm) := (Lp.memLp v).integrable (by norm_num)
  have cs : Continuous fun q : E 3 × ℝ => sl g q.2 q.1 := cg.comp (by fun_prop)
  have gb : ∀ᵐ q ∂((m Dm).prod nu), |sl g q.2 q.1| ≤ C := ae_sw hC.bd
  have i2 : Integrable (fun q : E 3 × ℝ => v q.1 * sl g q.2 q.1) ((m Dm).prod nu) := by
    refine (iv.comp_fst nu).mul_bdd (c := C) cs.aestronglyMeasurable gb
  refine ⟨integral_prod_symm _ i2, (integral_prod _ i2).trans ?_⟩
  simp only [integral_const_mul]

/-- The reflected average keeps weak derivatives. -/
lemma Jo_grad {v : E 3 → ℝ} {a : Fin 3 → E 3 → ℝ} (h : SobolevGrad Dm v a) :
    SobolevGrad Dm (Jo (tl Dm v)) (fun i => if i = 2 then 0 else fun x => -(Jo (tl Dm (a i)) x)) := by
  have h' := grad_iff.1 h
  have lv := tl_ae h'.1
  refine grad_iff.2 ⟨Lp.memLp _, fun i => ⟨?_, fun φ t => ?_⟩⟩
  · split_ifs
    · exact MemLp.zero
    · exact (Lp.memLp _).neg
  have cd : Continuous (dv i φ) := (t.dv i).smooth.continuous
  by_cases hi : i = 2
  · subst hi
    simp only [if_true, Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    rw [(Jo_test _ cd).2]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have d : ∀ z : ℝ, HasDerivAt (fun z : ℝ => φ (-pr x + z • e2)) (dv 2 φ (-pr x + z • e2)) z := fun z => by
      have h1 : HasDerivAt (fun z : ℝ => -pr x + z • e2) e2 z := by
        have := ((hasDerivAt_id z).smul_const e2).const_add (-pr x)
        rw [one_smul] at this; exact this
      exact ((t.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt z h1
    have ze : ∀ s : ℝ, 1 ≤ |s| → φ (-pr x + s • e2) = 0 := fun s hs => by
      refine image_eq_zero_of_notMem_tsupport fun hm => ?_
      have := (t.sub hm).1.2.2.1
      simp at this; linarith
    have hz : ∫ z, sl (dv 2 φ) z x ∂nu = 0 := by
      rw [nu, integral_smul_measure, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      have : ∫ z in (-1:ℝ)..1, sl (dv 2 φ) z x = 0 := by
        simp only [sl]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => d z) (Continuous.intervalIntegrable (cd.comp (by fun_prop)) _ _), ze 1 (by simp), ze (-1) (by simp), sub_zero]
      rw [this, smul_zero]
    simp only [hz, mul_zero, Pi.zero_apply]
  · simp only [if_neg hi, neg_mul, integral_neg, neg_neg]
    rw [(Jo_test _ cd).1, (Jo_test _ t.smooth.continuous).1]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have e := flat_test h t z hi
    have e1 : ∫ x in Dm, (tl Dm v) x * sl (dv i φ) z x = -∫ x in Dm, v x * dv i (sl φ z) x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [lv] with x hx
      rw [hx, dv_zero_two z t.smooth x i hi, sl]; ring
    have e2 : ∫ x in Dm, (tl Dm (a i)) x * sl φ z x = ∫ x in Dm, a i x * sl φ z x := by
      refine integral_congr_ae ?_
      filter_upwards [tl_ae (h'.2 i).1] with x hx
      rw [hx]
    simp only [e1, e2, e, neg_neg]

/-- `J` on Sobolev space. -/
lemma Jo_H (v : H1 Dm) : ∃ w : H1 Dm, iot Dm w = Jo (iot Dm v) ∧ ∀ i, gr w i = if i = 2 then 0 else -Jo (gr v i) := by
  have h := Jo_grad (sob v)
  obtain ⟨w, w1, w2⟩ := exists_H1 h
  refine ⟨w, by rw [w1, tl_coe, tl_coe], fun i => ?_⟩
  rw [w2]
  split_ifs
  · have := tl_smul (D := Dm) 0 (f := fun _ => 1) (memLp_const _)
    simp only [zero_mul, zero_smul] at this; exact this
  · have := tl_smul (D := Dm) (-1) (Lp.memLp (Jo (tl Dm (gr v i))))
    simp only [neg_one_mul, neg_one_smul, tl_coe] at this
    rw [tl_coe]; exact this

theorem Jo_sy : Sy Dm pr Jo := by
  refine ⟨Jo_symm, Jo_one, Jo_mul, fun l hl f => ?_⟩
  choose j j1 j2 using Jo_H
  refine (Abs.R_comm (ι := iot Dm) iot_le hl (iot_inj Dm_open) Jo_symm (j := j) j1 (fun u v => ?_) f).symm
  rw [en_eq, en_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [j2, j2]
  split_ifs
  · simp
  · rw [inner_neg_left, inner_neg_right, Jo_symm]

theorem Dm_shy : ∃ Q, Shy Dm Q := by
  refine exists_shy Dm_open Dm_bdd ⟨p0, p0_mem⟩ Jo_sy pr_norm fun x hx => ?_
  rcases hx.1.2.2.2 with h | h
  · have := (PiLp.norm_apply_le (pr x) 0); rw [pr0, Real.norm_eq_abs] at this; linarith
  · have := (PiLp.norm_apply_le (pr x) 1); rw [pr1, Real.norm_eq_abs] at this; linarith

end Shy

/-! ## A Borel version of the function -/

namespace Shy
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal BigOperators
open OMA.S_burdzy_kendall_shy_couplings_rigid

/-- A function relating two paths at all times has a Borel version for positive times. -/
theorem meas_version {d : ℕ} {P : Measure (Paths d × Paths d)} [IsProbabilityMeasure P] {f : E d → E d} (h : ∀ᵐ p ∂P, ∀ t, p.2 t = f (p.1 t)) :
    ∃ g : E d → E d, Measurable g ∧ ∀ᵐ p ∂P, ∀ t : ℝ≥0, 0 < t → p.2 t = g (p.1 t) := by
  classical
  have : CompleteSpace (Paths d) := inferInstance
  have : PolishSpace (Paths d) := inferInstance
  obtain ⟨G, hG, mG, hG'⟩ := h.exists_measurable_mem
  have PG : P G = 1 := by exact (mem_ae_iff_prob_eq_one mG).1 hG
  have ex : ∀ n : ℕ, ∃ K ⊆ G, IsCompact K ∧ 1 - ((n:ℝ≥0∞) + 1)⁻¹ < P K := fun n => by
    refine mG.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) ?_
    rw [PG]; exact ENNReal.sub_lt_self (by simp) (by simp) (by simp)
  choose K KG Kc KP using ex
  have full : ∀ᵐ p ∂P, p ∈ ⋃ n, K n := by
    have mU : MeasurableSet (⋃ n, K n) := .iUnion fun n => (Kc n).isClosed.measurableSet
    refine (mem_ae_iff_prob_eq_one mU).2 (le_antisymm prob_le_one ?_)
    have h1 : Tendsto (fun n : ℕ => 1 - ((n:ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (1 - 0)) := by
      refine ENNReal.Tendsto.sub tendsto_const_nhds ?_ (.inl (by simp))
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    rw [tsub_zero] at h1
    exact le_of_tendsto' h1 fun n => (KP n).le.trans (measure_mono (subset_iUnion K n))
  let ev : ℝ≥0 × (Paths d × Paths d) → E d × E d := fun q => (q.2.1 q.1, q.2.2 q.1)
  have cev : Continuous ev := by simp only [ev]; fun_prop
  let C : ℕ × ℕ → Set (E d × E d) := fun a => ev '' (Icc (1 / ((a.2:ℝ≥0) + 1)) ((a.2:ℝ≥0) + 1) ×ˢ K a.1)
  have Cc : ∀ a, IsCompact (C a) := fun a => (isCompact_Icc.prod (Kc a.1)).image cev
  have Cf : ∀ a, ∀ q ∈ C a, q.2 = f q.1 := by
    rintro a _ ⟨⟨t, p⟩, ⟨-, hp⟩, rfl⟩
    exact hG' p (KG _ hp) t
  let S : Set (E d) := ⋃ a, Prod.fst '' C a
  have key : ∀ F : Set (E d), IsClosed F → MeasurableSet (S ∩ f ⁻¹' F) := fun F hF => by
    have : S ∩ f ⁻¹' F = ⋃ a, Prod.fst '' (C a ∩ Prod.snd ⁻¹' F) := by
      ext x
      simp only [S, mem_inter_iff, mem_iUnion, mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨a, q, hq, rfl⟩, hx⟩
        exact ⟨a, q, ⟨hq, by rw [Cf a q hq]; exact hx⟩, rfl⟩
      · rintro ⟨a, q, ⟨hq, hq'⟩, rfl⟩
        exact ⟨⟨a, q, hq, rfl⟩, by rw [← Cf a q hq]; exact hq'⟩
    rw [this]
    exact .iUnion fun a => (((Cc a).inter_right (hF.preimage continuous_snd)).image continuous_fst).isClosed.measurableSet
  have mS : MeasurableSet S := by simpa using key univ isClosed_univ
  refine ⟨S.indicator f, measurable_of_isClosed fun F hF => ?_, ?_⟩
  · by_cases h0 : (0 : E d) ∈ F
    · have : S.indicator f ⁻¹' F = (S ∩ f ⁻¹' F) ∪ Sᶜ := by
        ext x; by_cases hx : x ∈ S <;> simp [hx, h0]
      rw [this]; exact (key F hF).union mS.compl
    · have : S.indicator f ⁻¹' F = S ∩ f ⁻¹' F := by
        ext x; by_cases hx : x ∈ S <;> simp [hx, h0]
      rw [this]; exact key F hF
  · filter_upwards [full] with p hp t ht
    obtain ⟨n, hn⟩ := mem_iUnion.1 hp
    obtain ⟨k1, hk1⟩ := exists_nat_ge t
    obtain ⟨k2, hk2⟩ := exists_nat_ge t⁻¹
    have hm : ev (t, p) ∈ C (n, max k1 k2) := by
      refine ⟨(t, p), ⟨⟨?_, ?_⟩, hn⟩, rfl⟩
      · rw [one_div]
        refine inv_le_of_inv_le₀ ht (hk2.trans ?_)
        have : (k2 : ℝ≥0) ≤ (max k1 k2 : ℕ) := by exact_mod_cast le_max_right _ _
        exact this.trans (le_add_of_nonneg_right zero_le_one)
      · have : (k1 : ℝ≥0) ≤ (max k1 k2 : ℕ) := by exact_mod_cast le_max_left _ _
        exact hk1.trans (this.trans (le_add_of_nonneg_right zero_le_one))
    have hS : p.1 t ∈ S := mem_iUnion.2 ⟨_, _, hm, rfl⟩
    rw [indicator_of_mem hS]
    exact Cf _ _ hm

end Shy

/-! ## Long-run averages -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]







/-- Mean value over `D`. -/
noncomputable def av (D : Set (E d)) (h : E d → ℝ) : ℝ := (It (tl D fun _ => 1))⁻¹ * ∫ x in D, h x

lemma fix_const (hD : IsOpen D) (hc : IsPreconnected D) {k : L D} (hk : Rs D 1 k = k) : ∃ c : ℝ, k = tl D fun _ => c := by
  set u := Gs D 1 k
  have hu : iot D u = k := by rw [iot_G, hk]
  have h1 := Abs.G_spec (ι := iot D) iot_le one_pos k u
  change Abs.fm (iot D) 1 u u = _ at h1
  rw [Abs.fm, hu, one_mul, en_eq] at h1
  have h2 : ∑ i, ⟪gr u i, gr u i⟫ = 0 := by linarith
  have h3 : ∀ i, gr u i = 0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)).1 h2 i (Finset.mem_univ i)
    exact inner_self_eq_zero.1 this
  have h4 := grad_iff.1 (sob u)
  have h5 : SobolevGrad D (iot D u) fun _ _ => 0 := by
    refine grad_iff.2 ⟨h4.1, fun i => ⟨MemLp.zero, fun φ t => ?_⟩⟩
    rw [(h4.2 i).2 φ t]; congr 1
    refine integral_congr_ae ?_
    rw [h3 i]
    filter_upwards [Lp.coeFn_zero ℝ 2 (m D)] with x hx
    rw [hx]; rfl
  obtain ⟨c, hc⟩ := const_of_grad hD hc h5
  refine ⟨c, ?_⟩
  rw [← tl_congr hc, tl_coe, hu]

lemma erg_L2 (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) {h : E d → ℝ} (Lh : MemLp h 2 (m D)) :
    Tendsto (fun l => l • Rs D l (tl D h)) (𝓝[>] 0) (𝓝 (tl D fun _ => av D h)) := by
  have hV := vol_pos hD hne
  set V := It (tl D fun _ => 1)
  have e1 : tl D (fun _ => av D h) = av D h • tl D fun _ => 1 := by
    rw [← tl_smul _ (memLp_const _)]; simp
  set g := tl D h - tl D fun _ => av D h
  have hg : It g = 0 := by
    have : It (tl D h) = ∫ x in D, h x := by
      rw [It, inner_tl2 (memLp_const _) Lh]; simp
    have e2 : g = tl D h + (-av D h) • tl D fun _ => 1 := by simp only [g, e1]; module
    rw [e2, It_add, It_smul, this, av]
    have := hV.ne'
    change _ + -(V⁻¹ * _) * V = 0
    field_simp; ring
  have h1 := Abs.R_ergodic (ι := iot D) iot_le (iot_inj hD) (h := g) fun k hk => by
    obtain ⟨c, rfl⟩ := fix_const hD hc hk
    have : tl D (fun _ => c) = c • tl D fun _ => 1 := by rw [← tl_smul _ (memLp_const _)]; simp
    rw [this, inner_smul_left]
    change _ * It g = 0
    rw [hg, mul_zero]
  have h2 := h1.add_const (tl D fun _ => av D h)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl : 0 < l := hl
  change l • Rs D l g + _ = _
  simp only [g, e1, map_sub, map_smul, R_one hD hl]
  have : tl D (fun _ => 1 / l) = (1 / l) • tl D fun _ => 1 := by rw [← tl_smul _ (memLp_const _)]; simp
  rw [this, smul_sub, smul_comm l, smul_smul l, mul_one_div_cancel hl.ne', one_smul, sub_add_cancel]

/-- A bounded Borel version of the resolvent. -/
lemma bver (hD : IsOpen D) {l : ℝ} (hl : 0 < l) {h : E d → ℝ} (mh : Measurable h) {K : ℝ} (hK : ∀ x, |h x| ≤ K) :
    ∃ u : E d → ℝ, Measurable u ∧ (∀ x, |u x| ≤ K / l) ∧ tl D u = Rs D l (tl D h) := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have Lh : MemLp h 2 (m D) := memLp_bdd mh.aestronglyMeasurable (.of_forall hK)
  have b := R_bdd hD hl (h := tl D h) (M := K) (by filter_upwards [tl_ae Lh] with x hx; rw [hx]; exact hK x)
  refine ⟨fun x => max (-(K / l)) (min (K / l) (Rs D l (tl D h) x)), ?_, fun x => ?_, ?_⟩
  · exact measurable_const.max (measurable_const.min (Lp.stronglyMeasurable _).measurable)
  · have : 0 ≤ K / l := by positivity
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [← tl_coe (Rs D l (tl D h))]
    refine tl_congr ?_
    filter_upwards [b] with x hx
    rw [tl_coe]
    rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]

omit [IsFiniteMeasure (m D)] in
/-- Bounded functions that vanish in `L²` vanish on average for every absolutely continuous law. -/
lemma L2ae {μ : Measure (E d)} [IsFiniteMeasure μ] (hμ : μ ≪ m D) {g : ℕ → E d → ℝ} (mg : ∀ n, Measurable (g n)) (Lg : ∀ n, MemLp (g n) 2 (m D))
    {K : ℝ} (hK : ∀ n x, |g n x| ≤ K) (h : Tendsto (fun n => tl D (g n)) atTop (𝓝 0)) : Tendsto (fun n => ∫ x, |g n x| ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 := tendstoInMeasure_of_tendsto_Lp (h.comp hns)
  obtain ⟨φ, -, hφ⟩ := h1.exists_seq_tendsto_ae
  refine ⟨φ, ?_⟩
  have h2 : ∀ᵐ x ∂(m D), Tendsto (fun n => g (ns (φ n)) x) atTop (𝓝 0) := by
    have a : ∀ᵐ x ∂(m D), ∀ n, tl D (g n) x = g n x := ae_all_iff.2 fun n => tl_ae (Lg n)
    filter_upwards [hφ, a, Lp.coeFn_zero ℝ 2 (m D)] with x h3 h4 h5
    rw [h5] at h3
    exact h3.congr fun n => h4 _
  have h3 : Tendsto (fun n => ∫ x, |g (ns (φ n)) x| ∂μ) atTop (𝓝 (∫ x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => (mg _).aestronglyMeasurable.norm) (integrable_const _)
      (fun n => .of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hK _ x) ?_
    filter_upwards [hμ.ae_le h2] with x hx
    simpa using hx.abs
  simpa using h3

/-- Long-run averages, on events of the past. -/
theorem erg (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) {P : Measure (Paths d)} (hP : ReflectedLaw D P)
    {s : ℝ≥0} (hs : 0 < s) {h : E d → ℝ} (mh : Measurable h) {K : ℝ} (hK : ∀ x, |h x| ≤ K) {B : Set (Paths d)} (hB : MeasurableSet[Past d s] B) :
    Tendsto (fun l => l * ∫ w in B, Occ l h s w ∂P) (𝓝[>] 0) (𝓝 (av D h * P.real B)) := by
  have := hP.1
  obtain ⟨ac, hr⟩ := hP.2.2 s hs
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have Lh : MemLp h 2 (m D) := memLp_bdd mh.aestronglyMeasurable (.of_forall hK)
  have me : Measurable fun w : Paths d => w s := (continuous_eval_const s).measurable
  refine tendsto_of_seq_tendsto fun ln hln => ?_
  obtain ⟨hl0, hlp⟩ := tendsto_nhdsWithin_iff.1 hln
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hlp
  rw [← tendsto_add_atTop_iff_nat n0]
  let l : ℕ → ℝ := fun n => ln (n + n0)
  have lp : ∀ n, 0 < l n := fun n => hn0 _ (by lia)
  have ll : Tendsto l atTop (𝓝[>] 0) := hln.comp (tendsto_add_atTop_nat n0)
  choose u mu' bu hu using fun n => bver hD (lp n) mh hK
  have bg : ∀ n x, |l n * u n x - av D h| ≤ K + |av D h| := fun n x => by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos (lp n)]
    calc _ ≤ l n * (K / l n) := mul_le_mul_of_nonneg_left (bu n x) (lp n).le
      _ = K := by have := (lp n).ne'; field_simp
  have mg : ∀ n, Measurable fun x => l n * u n x - av D h := fun n => ((mu' n).const_mul _).sub_const _
  have Lu : ∀ n, MemLp (u n) 2 (m D) := fun n => memLp_bdd (mu' n).aestronglyMeasurable (.of_forall (bu n))
  have Lg : ∀ n, MemLp (fun x => l n * u n x - av D h) 2 (m D) := fun n => memLp_bdd (mg n).aestronglyMeasurable (.of_forall (bg n))
  have : IsProbabilityMeasure (P.map fun w => w s) := Measure.isProbabilityMeasure_map me.aemeasurable
  have t1 := L2ae ac mg Lg bg (by
    have := ((erg_L2 hD hc hne Lh).comp ll).sub_const (tl D fun _ => av D h)
    rw [sub_self] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [← hu n, ← tl_smul _ (Lu n), ← tl_sub ((Lu n).const_mul _) (memLp_const _)])
  have mB := past_le s _ hB
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t1)
  have e1 : ∫ w in B, Occ (l n) h s w ∂P = ∫ w in B, u n (w s) ∂P :=
    hr (l n) (lp n) h (u n) mh ⟨K, hK⟩ (mu' n) ⟨_, bu n⟩ ((res_iff hD (lp n) Lh).2 ⟨Lu n, hu n⟩) B hB
  have iu : Integrable (fun w : Paths d => l n * u n (w s) - av D h) P :=
    .of_bound ((mg n).comp me).aestronglyMeasurable _ (.of_forall fun w => bg n _)
  have iu' : Integrable (fun w : Paths d => l n * u n (w s)) P := by
    exact (iu.add (integrable_const (av D h))).congr (.of_forall fun w => sub_add_cancel _ _)
  have e2 : l n * ∫ w in B, Occ (l n) h s w ∂P - av D h * P.real B = ∫ w in B, (l n * u n (w s) - av D h) ∂P := by
    rw [e1, integral_sub iu'.integrableOn (integrable_const _), integral_const_mul]
    simp [mul_comm]
  change ‖l n * ∫ w in B, Occ (l n) h s w ∂P - av D h * P.real B‖ ≤ _
  rw [e2, integral_map me.aemeasurable (mg n).abs.aestronglyMeasurable]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral iu.abs (.of_forall fun _ => abs_nonneg _))

end Shy

/-! ## Isometries that commute with a resolvent -/

namespace Shy.Abs
open Filter Topology
open scoped RealInnerProductSpace

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] {ι : S →L[ℝ] H}
  (hι : ∀ v, ‖ι v‖ ≤ ‖v‖) (hi : Function.Injective ι) {T : H →L[ℝ] H} (hT : ∀ g h, ⟪T g, T h⟫ = ⟪g, h⟫)
  (hs : ∀ l, 0 < l → ∀ g h, ⟪T g, R ι l (T h)⟫ = ⟪g, R ι l h⟫)
include hι hi hT hs

/-- An isometry that compresses the resolvent to itself commutes with it. -/
lemma T_comm {l : ℝ} (hl : 0 < l) (g : H) : R ι l (T g) = T (R ι l g) := by
  have two : ∀ h, ⟪T h, R ι l (R ι l (T g))⟫ = ⟪h, R ι l (R ι l g)⟫ := by
    intro h
    have hk : ∀ n : ℕ, 0 < l + 1 / ((n:ℝ) + 1) := fun n => by positivity
    have e : ∀ n : ℕ, ⟪T h, R ι l (R ι (l + 1 / ((n:ℝ) + 1)) (T g))⟫ = ⟪h, R ι l (R ι (l + 1 / ((n:ℝ) + 1)) g)⟫ := fun n => by
      have h1 := congrArg (fun z => ⟪T h, z⟫) (R_res hι hl hi (hk n) (T g))
      have h2 := congrArg (fun z => ⟪h, z⟫) (R_res hι hl hi (hk n) g)
      simp only [inner_sub_right, inner_smul_right, hs l hl, hs _ (hk n)] at h1 h2
      rw [h2] at h1
      have : (l + 1 / ((n:ℝ) + 1) - l) ≠ 0 := by rw [add_sub_cancel_left]; positivity
      exact (mul_left_cancel₀ this h1).symm
    have lk : Tendsto (fun n : ℕ => l + 1 / ((n:ℝ) + 1)) atTop (𝓝 l) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add l
    have c : ∀ x : H, Tendsto (fun n : ℕ => R ι (l + 1 / ((n:ℝ) + 1)) x) atTop (𝓝 (R ι l x)) := fun x => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => R_cont hι (hk n) hi hl x) ?_
      have := (((lk.const_sub l).abs).div (lk.mul_const l) (by positivity)).mul_const ‖x‖
      simpa using this
    have t1 := (tendsto_const_nhds (x := T h)).inner (𝕜 := ℝ) (((R ι l).continuous.tendsto _).comp (c (T g)))
    have t2 := (tendsto_const_nhds (x := h)).inner (𝕜 := ℝ) (((R ι l).continuous.tendsto _).comp (c g))
    exact tendsto_nhds_unique t1 (t2.congr fun n => (e n).symm)
  have n1 : ⟪R ι l (T g), R ι l (T g)⟫ = ⟪R ι l g, R ι l g⟫ := by
    rw [R_symm hι hl, two, ← R_symm hι hl]
  have n2 : ⟪T (R ι l g), R ι l (T g)⟫ = ⟪R ι l g, R ι l g⟫ := hs l hl _ _
  have : ‖R ι l (T g) - T (R ι l g)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, hT, n1, n2, real_inner_comm (T (R ι l g)) (R ι l (T g)), n2]; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (by simpa using this))

/-- Such an isometry and its adjoint preserve the form domain and are compatible with the energy. -/
theorem T_ext : ∃ t t' : S → S, (∀ v, ι (t v) = T (ι v)) ∧ (∀ v, ι (t' v) = ContinuousLinearMap.adjoint T (ι v)) ∧
    (∀ u v, en ι (t u) (t v) = en ι u v) ∧ ∀ a b, en ι (t a) b = en ι a (t' b) := by
  have hT' : ∀ h, ContinuousLinearMap.adjoint T (T h) = h := fun h => ext_inner_right ℝ fun k => by
    rw [ContinuousLinearMap.adjoint_inner_left, hT]
  have c := T_comm hι hi hT hs one_pos
  have c' : ∀ h, R ι 1 (ContinuousLinearMap.adjoint T h) = ContinuousLinearMap.adjoint T (R ι 1 h) := fun h => ext_inner_right ℝ fun k => by
    rw [R_symm hι one_pos, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, R_symm hι one_pos, c]
  have nG : ∀ h, ‖G ι 1 h‖ ^ 2 = ⟪h, R ι 1 h⟫ := fun h => by
    have := G_spec hι one_pos h (G ι 1 h)
    rw [fm, en] at this
    rw [← real_inner_self_eq_norm_sq, R_apply, ← this]; ring
  have a1 := ext_S hi (T := T) (t := fun h => G ι 1 (T h)) (C := 1) (fun h => by rw [← R_apply, c, G_one hι hi, ← R_apply]) (fun h => by
    rw [one_mul, G_one hι hi]
    refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
    rw [nG, nG, c, hT])
  have a2 := ext_S hi (T := ContinuousLinearMap.adjoint T) (t := fun h => G ι 1 (ContinuousLinearMap.adjoint T h)) (C := 1) (fun h => by rw [← R_apply, c', G_one hι hi, ← R_apply]) (fun h => by
    rw [one_mul, G_one hι hi]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [nG, nG, c', ContinuousLinearMap.adjoint_inner_left]
    set Q := T (ContinuousLinearMap.adjoint T h)
    have e1 : T (ContinuousLinearMap.adjoint T (R ι 1 h)) = R ι 1 Q := by rw [← c', ← c]
    rw [e1]
    have p := R_nonneg hι one_pos (h - Q)
    have q : ⟪Q, R ι 1 (h - Q)⟫ = 0 := by
      rw [← R_symm hι one_pos, ← e1, ← ContinuousLinearMap.adjoint_inner_right, map_sub, hT', sub_self, inner_zero_right]
    rw [R_symm hι one_pos, inner_sub_left, q, sub_zero, map_sub, inner_sub_right] at p
    have q' : ⟪h, R ι 1 Q⟫ = ⟪Q, R ι 1 Q⟫ := by
      rw [map_sub, inner_sub_right] at q
      rw [← R_symm hι one_pos, real_inner_comm]; linarith
    rw [q'] at p
    rw [q']; linarith)
  choose t t1 t2 using a1
  choose t' t'1 t'2 using a2
  let tL : S →L[ℝ] S := LinearMap.mkContinuous
    { toFun := t
      map_add' := fun a b => hi (by simp only [map_add, t1])
      map_smul' := fun r a => hi (by simp only [map_smul, t1, RingHom.id_apply]) } 1 t2
  have tL' : ∀ v, tL v = t v := fun _ => rfl
  have adj : ∀ a b, ⟪t a, b⟫ = ⟪a, t' b⟫ := fun a b => by
    have : ContinuousLinearMap.adjoint tL b = t' b := by
      refine hi (ext_inner_left ℝ fun h => ?_)
      have e : t (ContinuousLinearMap.adjoint ι h) = ContinuousLinearMap.adjoint ι (T h) := by
        refine hi ?_
        rw [t1, G_one hι hi, G_one hι hi, ← R_apply, ← R_apply, c]
      calc ⟪h, ι (ContinuousLinearMap.adjoint tL b)⟫ = ⟪ContinuousLinearMap.adjoint ι h, ContinuousLinearMap.adjoint tL b⟫ := (ContinuousLinearMap.adjoint_inner_left ι _ _).symm
        _ = ⟪tL (ContinuousLinearMap.adjoint ι h), b⟫ := ContinuousLinearMap.adjoint_inner_right tL _ _
        _ = ⟪ContinuousLinearMap.adjoint ι (T h), b⟫ := by rw [tL', e]
        _ = ⟪T h, ι b⟫ := ContinuousLinearMap.adjoint_inner_left ι _ _
        _ = ⟪h, ContinuousLinearMap.adjoint T (ι b)⟫ := (ContinuousLinearMap.adjoint_inner_right T _ _).symm
        _ = _ := by rw [t'1]
    rw [← tL', ← ContinuousLinearMap.adjoint_inner_right, this]
  have E2 : ∀ a b, en ι (t a) b = en ι a (t' b) := fun a b => by
    rw [en, en, adj, t1, t'1, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨t, t', t1, t'1, fun u v => ?_, E2⟩
  rw [E2, show t' (t v) = v from hi (by rw [t'1, t1, hT'])]

end Shy.Abs

/-! ## The function preserves volume and keeps points apart -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]








omit [IsFiniteMeasure (m D)] in
lemma eval_joint (s : ℝ≥0) : Measurable fun p : Paths d × ℝ => p.1 (s + p.2.toNNReal) := by
  have : Continuous fun p : Paths d × ℝ => p.1 (s + p.2.toNNReal) := by fun_prop
  exact this.measurable

omit [IsFiniteMeasure (m D)] in
lemma occ_meas (c : ℝ) {h : E d → ℝ} (mh : Measurable h) (s : ℝ≥0) : Measurable (Occ c h s) := by
  have mF : Measurable (Function.uncurry fun (w : Paths d) (t : ℝ) => Real.exp (-c * t) * h (w (s + t.toNNReal))) :=
    (by fun_prop : Measurable fun p : Paths d × ℝ => Real.exp (-c * p.2)).mul (mh.comp (eval_joint s))
  exact (mF.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi (0:ℝ)))).measurable

omit [IsFiniteMeasure (m D)] in
lemma occ_bd {c : ℝ} (hc : 0 < c) {h : E d → ℝ} {K : ℝ} (hK : ∀ x, |h x| ≤ K) (s : ℝ≥0) (w : Paths d) : |Occ c h s w| ≤ K / c := by
  refine (norm_integral_le_of_norm_le (f := fun t : ℝ => Real.exp (-c * t) * h (w (s + t.toNNReal))) ((exp_ioi hc).mul_const K) (.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; gcongr; exact hK _
  · rw [integral_mul_const, exp_ioi_int hc]; ring

/-- Two reflected motions, the second a function of the first. -/
structure Rg (D : Set (E d)) (P : Measure (Paths d × Paths d)) (f : E d → E d) : Prop where
  prob : IsProbabilityMeasure P
  r1 : ReflectedLaw D (P.map Prod.fst)
  r2 : ReflectedLaw D (P.map Prod.snd)
  meas : Measurable f
  rel : ∀ᵐ p ∂P, ∀ t : ℝ≥0, 0 < t → p.2 t = f (p.1 t)

variable {P : Measure (Paths d × Paths d)} {f : E d → E d}

omit [IsFiniteMeasure (m D)] in
lemma Rg.occ (h : Rg D P f) (c : ℝ) (g : E d → ℝ) {s : ℝ≥0} (hs : 0 < s) : ∀ᵐ p ∂P, Occ c g s p.2 = Occ c (g ∘ f) s p.1 := by
  filter_upwards [h.rel] with p hp
  rw [Occ, Occ]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Function.comp, hp (s + t.toNNReal) (by positivity)]

lemma Rg.av (h : Rg D P f) (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) {g : E d → ℝ} (mg : Measurable g) {K : ℝ} (hK : ∀ x, |g x| ≤ K) :
    av D (g ∘ f) = av D g := by
  have := h.prob
  have e1 := erg hD hc hne h.r1 (s := 1) one_pos (mg.comp h.meas) (fun x => hK _) (B := univ) MeasurableSet.univ
  have e2 := erg hD hc hne h.r2 (s := 1) one_pos mg hK (B := univ) MeasurableSet.univ
  have p1 := h.r1.1
  have p2 := h.r2.1
  simp only [probReal_univ, mul_one, Measure.restrict_univ] at e1 e2
  refine tendsto_nhds_unique e1 (e2.congr fun l => ?_)
  rw [integral_map measurable_snd.aemeasurable (occ_meas _ mg _).aestronglyMeasurable, integral_map measurable_fst.aemeasurable (occ_meas _ (mg.comp h.meas) _).aestronglyMeasurable,
    integral_congr_ae (h.occ l g one_pos)]

lemma av_ind (hD : IsOpen D) (hne : D.Nonempty) {A : Set (E d)} (hA : MeasurableSet A) : Shy.av D (A.indicator fun _ => 1) = (It (tl D fun _ => 1))⁻¹ * (m D).real A := by
  rw [Shy.av, integral_indicator hA]; simp

/-- The function preserves the uniform measure. -/
theorem Rg.mp (h : Rg D P f) (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) : MeasurePreserving f (m D) (m D) := by
  refine ⟨h.meas, ?_⟩
  ext A hA
  rw [Measure.map_apply h.meas hA]
  have e := h.av hD hc hne (g := A.indicator fun _ => 1) (measurable_const.indicator hA) (K := 1) fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  have e' : (A.indicator (fun _ => (1:ℝ))) ∘ f = (f ⁻¹' A).indicator fun _ => 1 := rfl
  rw [e', av_ind hD hne hA, av_ind hD hne (h.meas hA)] at e
  have := mul_left_cancel₀ (inv_pos.2 (vol_pos hD hne)).ne' e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

omit [IsFiniteMeasure (m D)] in
/-- Every event is approximated by events of a bounded past. -/
lemma past_dense {Q : Measure (Paths d)} [IsProbabilityMeasure Q] {B : Set (Paths d)} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ B', MeasurableSet[Past d (n + 1)] B' ∧ Q (symmDiff B B') < ENNReal.ofReal δ := by
  let 𝒜 : Set (Set (Paths d)) := {B | ∃ n : ℕ, MeasurableSet[Past d (n + 1)] B}
  have mono : ∀ {a b : ℕ}, a ≤ b → Past d (a + 1) ≤ Past d (b + 1) := fun {a b} hab => by
    refine iSup_le fun r => ?_
    exact le_iSup (fun r : Iic ((b:ℝ≥0) + 1) => MeasurableSpace.comap (fun w : Paths d => w r.val) inferInstance) ⟨r.1, (show r.1 ≤ _ from r.2).trans (add_le_add_left (by exact_mod_cast hab) 1)⟩
  have alg : IsSetAlgebra 𝒜 := by
    refine ⟨⟨0, @MeasurableSet.empty _ (Past d _)⟩, fun s ⟨n, hn⟩ => ⟨n, MeasurableSet.compl hn⟩, fun s t ⟨n, hn⟩ ⟨k, hk⟩ => ⟨max n k, ?_⟩⟩
    exact MeasurableSet.union (mono (le_max_left _ _) _ hn) (mono (le_max_right _ _) _ hk)
  have gen : pathMeasurable d = MeasurableSpace.generateFrom 𝒜 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s ⟨n, hn⟩ => past_le _ _ hn)
    have h := @meas_paths d (Paths d) (MeasurableSpace.generateFrom 𝒜) id fun r => by
      intro A hA
      obtain ⟨n, hn⟩ := exists_nat_ge r
      refine .basic _ ⟨n, ?_⟩
      exact le_iSup (fun r : Iic ((n:ℝ≥0) + 1) => MeasurableSpace.comap (fun w : Paths d => w r.val) inferInstance) ⟨r, hn.trans (le_add_of_nonneg_right zero_le_one)⟩ _ ⟨A, hA, rfl⟩
    exact fun A hA => h hA
  obtain ⟨B', ⟨n, hn⟩, h⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := Q) alg gen).approx B hB (measure_ne_top _ _) δ hδ
  exact ⟨n, B', hn, h⟩

/-- A shy pair stays apart at almost every point of the domain. -/
theorem Rg.sep (h : Rg D P f) (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) {ε : ℝ}
    (hε : 0 < P {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t)}) : ∀ᵐ x ∂(m D), ε ≤ dist x (f x) := by
  have := h.prob
  have p1 := h.r1.1
  let A : Set (E d) := {x | dist x (f x) < ε}
  have mA : MeasurableSet A := measurableSet_lt (measurable_id.dist h.meas) measurable_const
  let g : E d → ℝ := A.indicator fun _ => 1
  have mg : Measurable g := measurable_const.indicator mA
  have g0 : ∀ x, 0 ≤ g x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have gK : ∀ x, |g x| ≤ 1 := fun x => by by_cases hx : x ∈ A <;> simp [g, hx]
  let l : ℕ → ℝ := fun k => 1 / ((k:ℝ) + 1)
  have lp : ∀ k, 0 < l k := fun k => by positivity
  have ll : Tendsto l atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall lp⟩
  let B : Set (Paths d) := ⋂ k : ℕ, ⋂ n : ℕ, {w | Occ (l k) g (n + 1) w = 0}
  have mB : MeasurableSet B := .iInter fun k => .iInter fun n => measurableSet_eq_fun (occ_meas _ mg _) measurable_const
  set Q := P.map Prod.fst
  have QB : 0 < Q.real B := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    rw [Measure.map_apply measurable_fst mB]
    refine hε.trans_le (measure_mono_ae ?_)
    filter_upwards [h.rel] with p hp hs
    refine mem_iInter.2 fun k => mem_iInter.2 fun n => ?_
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    have e : g (p.1 (n + 1 + t.toNNReal)) = 0 := by
      refine indicator_of_notMem (fun hx => ?_) _
      have h1 : dist (p.1 (n + 1 + t.toNNReal)) (f (p.1 (n + 1 + t.toNNReal))) < ε := hx
      rw [← hp _ (by positivity)] at h1
      exact absurd (hs _) (not_le.2 h1)
    simp only [e, mul_zero, Pi.zero_apply]
  have av0 : 0 ≤ Shy.av D g := mul_nonneg (inv_nonneg.2 (vol_pos hD hne).le) (integral_nonneg g0)
  have main : ∀ δ > 0, Shy.av D g * Q.real B ≤ (Shy.av D g + 1) * δ := by
    intro δ hδ
    obtain ⟨n, B', hB', hd⟩ := past_dense (Q := Q) mB hδ
    have mB' := past_le _ _ hB'
    have hd' : Q.real (symmDiff B B') ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le hd.le
    have t := (erg hD hc hne h.r1 (s := n + 1) (by positivity) mg gK hB').comp ll
    have b : ∀ k, l k * ∫ w in B', Occ (l k) g (n + 1) w ∂Q ≤ δ := fun k => by
      have io : Integrable (Occ (l k) g (n + 1)) Q := .of_bound (occ_meas _ mg _).aestronglyMeasurable _ (.of_forall fun w => occ_bd (lp k) gK _ w)
      have e1 : ∫ w in B', Occ (l k) g (n + 1) w ∂Q = ∫ w in B' \ B, Occ (l k) g (n + 1) w ∂Q := by
        rw [← integral_inter_add_sdiff mB io.integrableOn, setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_, zero_add]
        exact mem_iInter.1 (mem_iInter.1 hw.2 k) n
      rw [e1]
      have e2 : ‖∫ w in B' \ B, Occ (l k) g (n + 1) w ∂Q‖ ≤ 1 / l k * Q.real (B' \ B) :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun w _ => occ_bd (lp k) gK _ w
      have e3 : Q.real (B' \ B) ≤ δ := (measureReal_mono (fun w hw => .inr hw)).trans hd'
      calc _ ≤ l k * (1 / l k * Q.real (B' \ B)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans e2) (lp k).le
        _ = Q.real (B' \ B) := by have := (lp k).ne'; field_simp
        _ ≤ δ := e3
    have c1 : Shy.av D g * Q.real B' ≤ δ := le_of_tendsto' t b
    have c2 : Q.real B ≤ Q.real B' + δ := by
      have : Q.real B ≤ Q.real B' + Q.real (symmDiff B B') := by
        refine (measureReal_mono fun w hw => ?_).trans (measureReal_union_le _ _)
        by_cases h' : w ∈ B'
        · exact .inl h'
        · exact .inr (.inl ⟨hw, h'⟩)
      linarith
    nlinarith
  have z : Shy.av D g * Q.real B ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    refine (main (η / (Shy.av D g + 1)) (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have z' : Shy.av D g = 0 := by nlinarith
  rw [av_ind hD hne mA] at z'
  have z2 : (m D).real A = 0 := by
    rcases mul_eq_zero.1 z' with h | h
    · exact absurd h (inv_pos.2 (vol_pos hD hne)).ne'
    · exact h
  have z3 : (m D) A = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 z2 with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z3] with x hx
  exact not_lt.1 hx

end Shy

/-! ## The function commutes with the resolvent -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]









omit [IsFiniteMeasure (m D)] in
/-- Bounded continuous functions are dense in `L²`. -/
lemma dense_bdd {u : E d → ℝ} (hu : MemLp u 2 (m D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E d → ℝ, Measurable g ∧ (∃ K, ∀ x, |g x| ≤ K) ∧ ‖tl D u - tl D g‖ ≤ ε := by
  obtain ⟨g, h1, h2⟩ := hu.exists_boundedContinuous_eLpNorm_sub_le (by simp) (ε := ENNReal.ofReal ε) (by simpa using hε)
  refine ⟨g, g.continuous.measurable, ⟨‖g‖, fun x => g.norm_coe_le_norm x⟩, ?_⟩
  rw [tl_dist hu h2]
  exact ENNReal.toReal_le_of_le_ofReal hε.le h1

omit [IsFiniteMeasure (m D)] in
lemma occ_fub {Q : Measure (Paths d)} [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 < c) {g : E d → ℝ} (mg : Measurable g) {K : ℝ} (hK : ∀ x, |g x| ≤ K) (s : ℝ≥0) :
    ∫ w, Occ c g s w ∂Q = ∫ t in Ioi (0:ℝ), Real.exp (-c * t) * ∫ w, g (w (s + t.toNNReal)) ∂Q := by
  have mF : Measurable (Function.uncurry fun (w : Paths d) (t : ℝ) => Real.exp (-c * t) * g (w (s + t.toNNReal))) :=
    (by fun_prop : Measurable fun p : Paths d × ℝ => Real.exp (-c * p.2)).mul (mg.comp (eval_joint s))
  have iF : Integrable (Function.uncurry fun (w : Paths d) (t : ℝ) => Real.exp (-c * t) * g (w (s + t.toNNReal))) (Q.prod (volume.restrict (Ioi (0:ℝ)))) := by
    have h2 : Integrable (fun p : Paths d × ℝ => (1:ℝ) * (Real.exp (-c * p.2) * K)) (Q.prod (volume.restrict (Ioi (0:ℝ)))) :=
      (integrable_const (1:ℝ)).mul_prod ((exp_ioi hc).mul_const K)
    refine h2.mono' mF.aestronglyMeasurable (.of_forall fun p => ?_)
    change ‖Real.exp (-c * p.2) * g (p.1 (s + p.2.toNNReal))‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    gcongr; exact hK _
  have := integral_integral_swap iF
  refine this.trans ?_
  simp only [integral_const_mul]

/-- Composition with a measure preserving map. -/
noncomputable def Tf {f : E d → E d} (hf : MeasurePreserving f (m D) (m D)) : L D →L[ℝ] L D := (Lp.compMeasurePreservingₗᵢ ℝ f hf).toContinuousLinearMap

omit [IsFiniteMeasure (m D)] in
lemma Tf_ae {f : E d → E d} (hf : MeasurePreserving f (m D) (m D)) (k : L D) : Tf hf k =ᵐ[m D] fun x => k (f x) := Lp.coeFn_compMeasurePreserving k hf

omit [IsFiniteMeasure (m D)] in
lemma Tf_tl {f : E d → E d} (hf : MeasurePreserving f (m D) (m D)) {g : E d → ℝ} (hg : MemLp g 2 (m D)) :
    MemLp (fun x => g (f x)) 2 (m D) ∧ Tf hf (tl D g) = tl D fun x => g (f x) := by
  have h1 : MemLp (fun x => g (f x)) 2 (m D) := hg.comp_measurePreserving hf
  refine ⟨h1, Lp.ext ?_⟩
  filter_upwards [Tf_ae hf (tl D g), tl_ae h1, hf.quasiMeasurePreserving.ae (tl_ae hg)] with x a b c
  rw [a, c, b]

omit [IsFiniteMeasure (m D)] in
lemma Tf_iso {f : E d → E d} (hf : MeasurePreserving f (m D) (m D)) (g h : L D) : ⟪Tf hf g, Tf hf h⟫ = ⟪g, h⟫ :=
  (Lp.compMeasurePreservingₗᵢ ℝ f hf).inner_map_map g h

lemma ind_bd (A : Set (E d)) (x : E d) : |A.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [hx]

omit [IsFiniteMeasure (m D)] in
lemma int_mp {f : E d → E d} (hf : MeasurePreserving f (m D) (m D)) {g : E d → ℝ} (hg : AEStronglyMeasurable g (m D)) : ∫ x in D, g (f x) = ∫ x in D, g x := by
  have := integral_map (μ := m D) hf.measurable.aemeasurable (f := g) (by rw [hf.map_eq]; exact hg)
  rw [hf.map_eq] at this; exact this.symm

variable {P : Measure (Paths d × Paths d)} {f : E d → E d}

/-- The composition operator compresses the resolvent to itself. -/
theorem Rg.star (h : Rg D P f) (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) (hf : MeasurePreserving f (m D) (m D)) {l : ℝ} (hl : 0 < l) (g k : L D) :
    ⟪Tf hf g, Rs D l (Tf hf k)⟫ = ⟪g, Rs D l k⟫ := by
  have := h.prob
  have p1 := h.r1.1
  have p2 := h.r2.1
  have one : ∀ (A : Set (E d)), MeasurableSet A → ∀ (q : E d → ℝ), Measurable q → ∀ K, (∀ x, |q x| ≤ K) →
      ⟪Tf hf (tl D (A.indicator fun _ => 1)), Rs D l (Tf hf (tl D q))⟫ = ⟪tl D (A.indicator fun _ => 1), Rs D l (tl D q)⟫ := by
    intro A mA q mq K hK
    have mqf : Measurable (q ∘ f) := mq.comp h.meas
    have Lq : MemLp q 2 (m D) := memLp_bdd mq.aestronglyMeasurable (.of_forall hK)
    have Lqf : MemLp (q ∘ f) 2 (m D) := memLp_bdd mqf.aestronglyMeasurable (.of_forall fun x => hK (f x))
    obtain ⟨u, mu', bu, hu⟩ := bver hD hl mq hK
    obtain ⟨v, mv, bv, hv⟩ := bver hD hl mqf (fun x => hK (f x))
    have Lu : MemLp u 2 (m D) := memLp_bdd mu'.aestronglyMeasurable (.of_forall bu)
    have Lv : MemLp v 2 (m D) := memLp_bdd mv.aestronglyMeasurable (.of_forall bv)
    let i : E d → ℝ := A.indicator fun _ => 1
    have mi : Measurable i := measurable_const.indicator mA
    have Li : MemLp i 2 (m D) := memLp_bdd mi.aestronglyMeasurable (.of_forall (ind_bd A))
    let Φ : E d → ℝ := fun x => i (f x) * (v x - u (f x))
    have mΦ : Measurable Φ := (mi.comp h.meas).mul (mv.sub (mu'.comp h.meas))
    have bΦ : ∀ x, |Φ x| ≤ 1 * (K / l + K / l) := fun x => by
      rw [abs_mul]; exact mul_le_mul (ind_bd A _) ((abs_sub _ _).trans (add_le_add (bv x) (bu _))) (abs_nonneg _) zero_le_one
    have zero : ∀ s : ℝ≥0, 0 < s → ∫ w, Φ (w s) ∂(P.map Prod.fst) = 0 := by
      intro s hs
      have ms : Measurable fun w : Paths d => w s := (continuous_eval_const s).measurable
      have mvs : Measurable fun w : Paths d => v (w s) := mv.comp ms
      have mus : Measurable fun w : Paths d => u (w s) := mu'.comp ms
      have mΦs : Measurable fun w : Paths d => Φ (w s) := mΦ.comp ms
      let BX : Set (Paths d) := {w | f (w s) ∈ A}
      let BY : Set (Paths d) := {w | w s ∈ A}
      have hs' : ∀ {F : Set (E d)}, MeasurableSet F → MeasurableSet[Past d s] {w : Paths d | w s ∈ F} := fun {F} hF =>
        le_iSup (fun r : Iic s => MeasurableSpace.comap (fun w : Paths d => w r.val) inferInstance) ⟨s, mem_Iic.2 le_rfl⟩ _ ⟨F, hF, rfl⟩
      have hX : MeasurableSet[Past d s] BX := hs' (h.meas mA)
      have hY : MeasurableSet[Past d s] BY := hs' mA
      have eX := (h.r1.2.2 s hs).2 l hl (q ∘ f) v mqf ⟨K, fun x => hK _⟩ mv ⟨_, bv⟩ ((res_iff hD hl Lqf).2 ⟨Lv, hv⟩) BX hX
      have eY := (h.r2.2.2 s hs).2 l hl q u mq ⟨K, hK⟩ mu' ⟨_, bu⟩ ((res_iff hD hl Lq).2 ⟨Lu, hu⟩) BY hY
      change ∫ w in BX, Occ l (q ∘ f) s w ∂_ = _ at eX
      change ∫ w in BY, Occ l q s w ∂_ = _ at eY
      have mX := past_le s _ hX
      have mY := past_le s _ hY
      rw [setIntegral_map mX (occ_meas _ mqf _).aestronglyMeasurable measurable_fst.aemeasurable, setIntegral_map mX mvs.aestronglyMeasurable measurable_fst.aemeasurable] at eX
      rw [setIntegral_map mY (occ_meas _ mq _).aestronglyMeasurable measurable_snd.aemeasurable, setIntegral_map mY mus.aestronglyMeasurable measurable_snd.aemeasurable] at eY
      have sets : (Prod.snd ⁻¹' BY : Set (Paths d × Paths d)) =ᵐ[P] Prod.fst ⁻¹' BX := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [h.rel] with p hp
        change p.2 s ∈ A ↔ f (p.1 s) ∈ A
        rw [hp s hs]
      rw [setIntegral_congr_set sets, setIntegral_congr_set sets] at eY
      have e1 : ∫ p in Prod.fst ⁻¹' BX, Occ l q s p.2 ∂P = ∫ p in Prod.fst ⁻¹' BX, Occ l (q ∘ f) s p.1 ∂P := integral_congr_ae (ae_restrict_of_ae (h.occ l q hs))
      have e2 : ∫ p in Prod.fst ⁻¹' BX, u (p.2 s) ∂P = ∫ p in Prod.fst ⁻¹' BX, u (f (p.1 s)) ∂P := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [h.rel] with p hp
        rw [hp s hs]
      rw [e1, e2, eX] at eY
      rw [integral_map measurable_fst.aemeasurable mΦs.aestronglyMeasurable]
      have e3 : ∀ p : Paths d × Paths d, Φ (p.1 s) = (Prod.fst ⁻¹' BX).indicator (fun p : Paths d × Paths d => v (p.1 s) - u (f (p.1 s))) p := fun p => by
        by_cases hx : f (p.1 s) ∈ A
        · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' BX from hx)]; simp [Φ, i, hx]
        · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' BX from hx)]; simp [Φ, i, hx]
      simp only [e3]
      rw [integral_indicator (measurable_fst mX), integral_sub, eY, sub_self]
      · exact (Integrable.of_bound (mv.comp (ms.comp measurable_fst)).aestronglyMeasurable _ (.of_forall fun p => bv _)).integrableOn
      · exact (Integrable.of_bound (mu'.comp (h.meas.comp (ms.comp measurable_fst))).aestronglyMeasurable _ (.of_forall fun p => bu _)).integrableOn
    have a0 : Shy.av D Φ = 0 := by
      have t := erg hD hc hne h.r1 (s := 1) one_pos mΦ bΦ (B := univ) MeasurableSet.univ
      simp only [probReal_univ, mul_one, Measure.restrict_univ] at t
      refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with c hc'
      rw [occ_fub hc' mΦ bΦ]
      simp only [zero _ (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (zero_le (α := ℝ≥0)))), mul_zero, integral_zero]
    have a1 : ∫ x in D, Φ x = 0 := by
      rcases mul_eq_zero.1 a0 with h | h
      · exact absurd h (inv_pos.2 (vol_pos hD hne)).ne'
      · exact h
    obtain ⟨Lif, eif⟩ := Tf_tl hf Li
    obtain ⟨Luf, -⟩ := Tf_tl hf Lu
    rw [eif, (Tf_tl hf Lq).2]
    change ⟪_, Rs D l (tl D (q ∘ f))⟫ = _
    rw [← hv, ← hu, inner_tl2 Lif Lv, inner_tl2 Li Lu]
    have em : ∫ x in D, i (f x) * u (f x) = ∫ x in D, i x * u x := int_mp hf (g := fun x => i x * u x) (Li.1.mul Lu.1)
    have i1 : Integrable (fun x => i (f x) * v x) (m D) := Lif.integrable_mul Lv
    have i2 : Integrable (fun x => i (f x) * u (f x)) (m D) := Lif.integrable_mul Luf
    rw [← em, ← sub_eq_zero, ← integral_sub i1 i2, ← a1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Φ]; ring
  -- first extension
  have two : ∀ (q : E d → ℝ), Measurable q → (∃ K, ∀ x, |q x| ≤ K) → ContinuousLinearMap.adjoint (Tf hf) (Rs D l (Tf hf (tl D q))) = Rs D l (tl D q) := by
    rintro q mq ⟨K, hK⟩
    rw [← sub_eq_zero]
    set z := ContinuousLinearMap.adjoint (Tf hf) (Rs D l (Tf hf (tl D q))) - Rs D l (tl D q)
    refine Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero z (by simp) (by simp) (fun s _ _ => ((Lp.memLp z).integrable (by norm_num)).integrableOn) fun A mA _ => ?_).trans (Lp.coeFn_zero ℝ 2 (m D)).symm)
    have Li : MemLp (A.indicator fun _ => (1:ℝ)) 2 (m D) := memLp_bdd (measurable_const.indicator mA).aestronglyMeasurable (.of_forall (ind_bd A))
    have e1 : ∫ x in A, z x ∂(m D) = ⟪tl D (A.indicator fun _ => 1), z⟫ := by
      rw [inner_tl Li, ← integral_indicator mA]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ A <;> simp [hx]
    rw [e1, inner_sub_right, ContinuousLinearMap.adjoint_inner_right, one A mA q mq K hK, sub_self]
  have three : ∀ k, ContinuousLinearMap.adjoint (Tf hf) (Rs D l (Tf hf k)) = Rs D l k := by
    have hd : Dense {k : L D | ∃ q : E d → ℝ, Measurable q ∧ (∃ K, ∀ x, |q x| ≤ K) ∧ tl D q = k} := by
      refine Metric.dense_iff.2 fun k ε hε => ?_
      obtain ⟨q, mq, hK, hq⟩ := dense_bdd (Lp.memLp k) (half_pos hε)
      rw [tl_coe] at hq
      refine ⟨tl D q, ?_, q, mq, hK, rfl⟩
      rw [mem_ball, dist_comm, dist_eq_norm]; linarith
    have e := Continuous.ext_on hd (f := fun k => ContinuousLinearMap.adjoint (Tf hf) (Rs D l (Tf hf k))) (g := fun k => Rs D l k) (by fun_prop) (by fun_prop) (by
      rintro _ ⟨q, mq, hK, rfl⟩; exact two q mq hK)
    exact fun k => congrFun e k
  rw [← ContinuousLinearMap.adjoint_inner_right, three]

end Shy

/-! ## The function does not increase gradients -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]










omit [IsFiniteMeasure (m D)] in
lemma SG_congr {v v' : E d → ℝ} {a a' : Fin d → E d → ℝ} (h : SobolevGrad D v a) (h1 : v =ᵐ[m D] v') (h2 : ∀ i, a i =ᵐ[m D] a' i) : SobolevGrad D v' a' := by
  have h' := grad_iff.1 h
  refine grad_iff.2 ⟨h'.1.ae_eq h1, fun i => ⟨(h'.2 i).1.ae_eq (h2 i), fun φ t => ?_⟩⟩
  have e1 : ∫ x in D, v' x * dv i φ x = ∫ x in D, v x * dv i φ x := integral_congr_ae (by filter_upwards [h1] with x hx; rw [hx])
  have e2 : ∫ x in D, a' i x * φ x = ∫ x in D, a i x * φ x := integral_congr_ae (by filter_upwards [h2 i] with x hx; rw [hx])
  rw [e1, e2, (h'.2 i).2 φ t]

omit [IsFiniteMeasure (m D)] in
lemma Test.sm {φ : E d → ℝ} (t : Test D φ) : ∃ M, Sm D φ M := by
  obtain ⟨C, C0, hC⟩ := t.bdd
  choose C' C0' hC' using fun i => (t.dv i).bdd
  refine ⟨C + ∑ i, C' i, t.smooth.contDiffOn, fun x _ => (hC x).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => C0' i)), fun x _ i => (hC' i x).trans ?_⟩
  exact (Finset.single_le_sum (f := C') (fun i _ => C0' i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left C0)

omit [IsFiniteMeasure (m D)] in
lemma aux {F G H : E d → ℝ} (hF : Integrable F (m D)) (hG : Integrable G (m D)) (h : ∀ x, 2 * H x = 2 * F x - G x) :
    2 * ∫ x in D, H x = 2 * (∫ x in D, F x) - ∫ x in D, G x := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hF.const_mul 2) hG]
  exact integral_congr_ae (.of_forall h)

variable {P : Measure (Paths d × Paths d)} {f : E d → E d}

/-- Composition with the rigid map does not increase gradients. -/
theorem Rg.energy (h : Rg D P f) (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) (hf : MeasurePreserving f (m D) (m D))
    {u : E d → ℝ} {M : ℝ} (su : Sm D u M) {C : ℝ} (hC : ∀ x ∈ D, ∑ i, dv i u x ^ 2 ≤ C ^ 2) :
    ∃ a : Fin d → E d → ℝ, SobolevGrad D (fun x => u (f x)) a ∧
      ∀ w, Test D w → (∀ x, 0 ≤ w x) → ∫ x in D, (∑ i, a i x ^ 2) * w x ≤ C ^ 2 * ∫ x in D, w x := by
  have M0 := su.nonneg hne
  obtain ⟨t, t', t1, t2, t3, t4⟩ := Abs.T_ext (ι := iot D) iot_le (iot_inj hD) (T := Tf hf) (Tf_iso hf) (fun l hl g k => h.star hD hc hne hf hl g k)
  have mD : ∀ᵐ x ∂(m D), x ∈ D := ae_restrict_mem hD.measurableSet
  have SU := smooth_mem hD su
  have SU' := grad_iff.1 SU
  have bu : ∀ᵐ x ∂(m D), |u x| ≤ M := by filter_upwards [mD] with x hx using su.bd x hx
  have bf : ∀ᵐ x ∂(m D), |u (f x)| ≤ M := hf.quasiMeasurePreserving.ae bu
  obtain ⟨U, U1, U2⟩ := exists_H1 SU
  obtain ⟨Luf, euf⟩ := Tf_tl hf SU'.1
  have W1 : iot D (t U) = tl D fun x => u (f x) := by rw [t1, U1, euf]
  set a : Fin d → E d → ℝ := fun i => gr (t U) i
  have SW : SobolevGrad D (fun x => u (f x)) a := SG_congr (sob (t U)) (by rw [W1]; exact tl_ae Luf) fun i => .rfl
  have SW' := grad_iff.1 SW
  refine ⟨a, SW, fun w tw w0 => ?_⟩
  obtain ⟨M', sw⟩ := tw.sm
  have Sw := smooth_mem hD sw
  have Sw' := grad_iff.1 Sw
  obtain ⟨w', w1, w2⟩ := exists_H1 Sw
  -- products
  have SX := prod_smooth hD sw SW
  have SX' := grad_iff.1 SX
  obtain ⟨X, X1, X2⟩ := exists_H1 SX
  have SY := sq_rule hD SW M0 bf
  have SY' := grad_iff.1 SY
  obtain ⟨Y, Y1, Y2⟩ := exists_H1 SY
  have SV := sq_rule hD SU M0 bu
  have SV' := grad_iff.1 SV
  obtain ⟨V, V1, V2⟩ := exists_H1 SV
  have tV : t V = Y := iot_inj hD (by rw [t1, V1, Y1, (Tf_tl hf SV'.1).2])
  let k : E d → ℝ := ⇑(iot D (t' w'))
  have ek : iot D (t' w') = ContinuousLinearMap.adjoint (Tf hf) (tl D w) := by rw [t2, w1]
  have Sk := sob (t' w')
  have Sk' := grad_iff.1 Sk
  have SZ := prod_smooth hD su Sk
  have SZ' := grad_iff.1 SZ
  obtain ⟨Z, Z1, Z2⟩ := exists_H1 SZ
  have tX : t' X = Z := by
    refine iot_inj hD (ext_inner_right ℝ fun g => ?_)
    rw [t2, X1, Z1, ContinuousLinearMap.adjoint_inner_left]
    have Lug : MemLp (fun x => u x * g x) 2 (m D) := mul_memLp (su.meas hD) bu (Lp.memLp g)
    have e1 : ⟪tl D fun x => u x * k x, g⟫ = ⟪iot D (t' w'), tl D fun x => u x * g x⟫ := by
      rw [inner_tl SZ'.1, real_inner_comm, inner_tl Lug]
      exact integral_congr_ae (.of_forall fun x => by simp only [k]; ring)
    rw [e1, ek, ContinuousLinearMap.adjoint_inner_left, (Tf_tl hf Lug).2, inner_tl SX'.1, inner_tl2 Sw'.1 (Tf_tl hf Lug).1]
    refine integral_congr_ae ?_
    filter_upwards [Tf_ae hf g] with x hx
    rw [hx]; ring
  have E1 := en_tl (u := t U) (v := X) (a := a) (fun i => (SW'.2 i).1) (fun i => (SX'.2 i).1) (fun i => (tl_coe _).symm) X2
  have E2 := en_tl (u := Y) (v := w') (fun i => (SY'.2 i).1) (fun i => (Sw'.2 i).1) Y2 w2
  have E3 := en_tl (u := U) (v := Z) (fun i => (SU'.2 i).1) (fun i => (SZ'.2 i).1) U2 Z2
  have E4 := en_tl (u := V) (v := t' w') (b := fun i => gr (t' w') i) (fun i => (SV'.2 i).1) (fun i => (Sk'.2 i).1) V2 (fun i => (tl_coe _).symm)
  rw [t4, tX, E3] at E1
  rw [← tV, t4, E4] at E2
  have im : ∀ {p q : Fin d → E d → ℝ}, (∀ i, MemLp (p i) 2 (m D)) → (∀ i, MemLp (q i) 2 (m D)) → Integrable (fun x => ∑ i, p i x * q i x) (m D) := fun hp hq =>
    integrable_finsetSum _ fun i _ => (hp i).integrable_mul (hq i)
  have L1 : 2 * ∫ x in D, (∑ i, a i x ^ 2) * w x = 2 * (∫ x in D, ∑ i, a i x * (w x * a i x + dv i w x * u (f x))) - ∫ x in D, ∑ i, 2 * u (f x) * a i x * dv i w x := by
    refine aux (im (fun i => (SW'.2 i).1) fun i => (SX'.2 i).1) (im (fun i => (SY'.2 i).1) fun i => (Sw'.2 i).1) fun x => ?_
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have L2 : 2 * (∫ x in D, ∑ i, dv i u x * (u x * gr (t' w') i x + dv i u x * k x)) - ∫ x in D, ∑ i, 2 * u x * dv i u x * gr (t' w') i x = 2 * ∫ x in D, (∑ i, dv i u x ^ 2) * k x := by
    refine (aux (im (fun i => (SU'.2 i).1) fun i => (SZ'.2 i).1) (im (fun i => (SV'.2 i).1) fun i => (Sk'.2 i).1) fun x => ?_).symm
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have k0 : ∀ᵐ x ∂(m D), 0 ≤ k x := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (Sk'.1.integrable (by norm_num)) fun A mA _ => ?_
    have Li : MemLp (A.indicator fun _ => (1:ℝ)) 2 (m D) := memLp_bdd (measurable_const.indicator mA).aestronglyMeasurable (.of_forall (ind_bd A))
    have e1 : ∫ x in A, k x ∂(m D) = ⟪iot D (t' w'), tl D (A.indicator fun _ => 1)⟫ := by
      rw [real_inner_comm, inner_tl Li, ← integral_indicator mA]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ A <;> simp [hx, k]
    rw [e1, ek, ContinuousLinearMap.adjoint_inner_left, (Tf_tl hf Li).2, inner_tl2 Sw'.1 (Tf_tl hf Li).1]
    exact integral_nonneg fun x => mul_nonneg (w0 x) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have ik : ∫ x in D, k x = ∫ x in D, w x := by
    have e1 : ∫ x in D, k x = ⟪iot D (t' w'), tl D fun _ => 1⟫ := by
      rw [real_inner_comm, inner_tl (memLp_const _)]; simp [k]
    rw [e1, ek, ContinuousLinearMap.adjoint_inner_left, (Tf_tl hf (memLp_const _)).2, inner_tl2 Sw'.1 (memLp_const _)]; simp
  have L3 : ∫ x in D, (∑ i, dv i u x ^ 2) * k x ≤ C ^ 2 * ∫ x in D, k x := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((Sk'.1.integrable (by norm_num)).const_mul _) ?_
    · filter_upwards [k0] with x hx using mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hx
    · filter_upwards [k0, mD] with x hx hx' using mul_le_mul_of_nonneg_right (hC x hx') hx
  rw [ik] at L3
  linarith

/-- Composition with the rigid map keeps Lipschitz bounds on balls. -/
theorem Rg.lip (h : Rg D P f) (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) (hf : MeasurePreserving f (m D) (m D))
    {u : E d → ℝ} {M : ℝ} (su : Sm D u M) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x ∈ D, ∑ i, dv i u x ^ 2 ≤ C ^ 2) {p : E d} {r : ℝ} (hr : ball p r ⊆ D) :
    ∃ G : Set (E d), (∀ᵐ x, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, x ∈ ball p r → y ∈ ball p r → |u (f x) - u (f y)| ≤ C * ‖x - y‖ := by
  obtain ⟨a, h1, h2⟩ := h.energy hD hc hne hf su hC
  exact ⟨Leb D fun x => u (f x), ae_Leb hD (grad_iff.1 h1).1, fun x lx y ly hx hy => lip_ball hD h1 hC0 h2 hr hx hy lx ly⟩

end Shy

/-! ## Images of balls -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid


variable {d : ℕ} {D : Set (E d)} [IsFiniteMeasure (m D)]











variable {P : Measure (Paths d × Paths d)} {f : E d → E d}

lemma inner_sm (hD : IsOpen D) (hb : Bornology.IsBounded D) (n : E d) : (∃ M, Sm D (fun x => ⟪n, x⟫) M) ∧ ∀ x, ∑ i, dv i (fun x => ⟪n, x⟫) x ^ 2 ≤ ‖n‖ ^ 2 := by
  have e : ∀ i x, dv i (fun x : E d => ⟪n, x⟫) x = n i := fun i x => by
    have : fderiv ℝ (fun x : E d => ⟪n, x⟫) x = innerSL ℝ n := (innerSL ℝ n).fderiv
    rw [dv, this]
    change ⟪n, EuclideanSpace.single i 1⟫ = n i
    rw [EuclideanSpace.inner_single_right]; simp
  have e2 : ∑ i, n i ^ 2 = ‖n‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨⟨‖n‖ * |R| + ‖n‖, ?_, fun x hx => ?_, fun x _ i => ?_⟩, fun x => by simp only [e, e2]; exact le_rfl⟩
  · exact (innerSL ℝ n).contDiff.contDiffOn
  · have h1 := abs_real_inner_le_norm n x
    have h2 := (hR x hx).trans (le_abs_self R)
    have := mul_le_mul_of_nonneg_left h2 (norm_nonneg n)
    linarith [norm_nonneg n]
  · rw [e]
    have := PiLp.norm_apply_le n i
    rw [Real.norm_eq_abs] at this
    have h2 : 0 ≤ ‖n‖ * |R| := by positivity
    linarith

/-- The rigid map does not stretch distances on balls. -/
theorem Rg.one_lip (h : Rg D P f) (hD : IsOpen D) (hc : IsPreconnected D) (hne : D.Nonempty) (hb : Bornology.IsBounded D) {p : E d} {r : ℝ} (hr : ball p r ⊆ D) :
    ∃ G : Set (E d), (∀ᵐ x, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, x ∈ ball p r → y ∈ ball p r → ‖f x - f y‖ ≤ ‖x - y‖ := by
  have hf := h.mp hD hc hne
  let n : ℕ → E d := TopologicalSpace.denseSeq (E d)
  choose M hM using fun k => (inner_sm hD hb (n k)).1
  choose G G1 G2 using fun k => h.lip hD hc hne hf (hM k) (norm_nonneg (n k)) (fun x _ => (inner_sm hD hb (n k)).2 x) hr
  refine ⟨⋂ k, G k, by filter_upwards [ae_all_iff.2 G1] with x hx using mem_iInter.2 hx, fun x hx y hy bx by' => ?_⟩
  have h1 : ∀ k, |⟪n k, f x - f y⟫| ≤ ‖n k‖ * ‖x - y‖ := fun k => by
    rw [inner_sub_right]; exact G2 k x (mem_iInter.1 hx k) y (mem_iInter.1 hy k) bx by'
  have hcl : IsClosed {z : E d | |⟪z, f x - f y⟫| ≤ ‖z‖ * ‖x - y‖} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : ∀ z : E d, |⟪z, f x - f y⟫| ≤ ‖z‖ * ‖x - y‖ := fun z =>
    hcl.closure_subset_iff.2 (range_subset_iff.2 h1) ((TopologicalSpace.denseRange_denseSeq (E d)) z)
  have h3 := h2 (f x - f y)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h3
  rcases (norm_nonneg (f x - f y)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

omit [IsFiniteMeasure (m D)] in
lemma ball_limit {G : Set (E d)} (hG : ∀ᵐ x, x ∈ G) {p : E d} {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ G, ∀ y ∈ G, x ∈ ball p r → y ∈ ball p r → ‖f x - f y‖ ≤ ‖x - y‖) :
    ∃ y0, ∀ x ∈ G, x ∈ ball p r → ‖f x - y0‖ ≤ ‖x - p‖ := by
  have hd : Dense G := Measure.dense_of_ae hG
  have ex : ∀ n : ℕ, ∃ x ∈ G, dist x p < min r (1 / ((n:ℝ) + 1)) := fun n => by
    obtain ⟨x, hx, hx'⟩ := Metric.dense_iff.1 hd p (min r (1 / ((n:ℝ) + 1))) (by positivity)
    exact ⟨x, hx', hx⟩
  choose x xG xd using ex
  have xb : ∀ n, x n ∈ ball p r := fun n => (xd n).trans_le (min_le_left _ _)
  have xl : Tendsto x atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (xd n).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have xc := xl.cauchySeq
  have fc : CauchySeq fun n => f (x n) := by
    rw [Metric.cauchySeq_iff] at xc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := xc ε hε
    refine ⟨N, fun a ha b hb => lt_of_le_of_lt ?_ (hN a ha b hb)⟩
    rw [dist_eq_norm, dist_eq_norm]; exact h _ (xG a) _ (xG b) (xb a) (xb b)
  obtain ⟨y0, hy0⟩ := cauchySeq_tendsto_of_complete fc
  refine ⟨y0, fun z hz hz' => ?_⟩
  exact le_of_tendsto_of_tendsto' (hy0.const_sub (f z)).norm (xl.const_sub z).norm fun n => h z hz _ (xG n) hz' (xb n)

omit [IsFiniteMeasure (m D)] in
/-- A volume preserving map that sends a ball into a ball of the same size misses no open part of it. -/
lemma no_miss (hf : MeasurePreserving f (m D) (m D)) {p y0 : E d} {r : ℝ} (hr : ball p r ⊆ D) (h1 : ∀ᵐ x, x ∈ ball p r → f x ∈ ball y0 r)
    {O : Set (E d)} (oO : IsOpen O) (neO : O.Nonempty) (sO : O ⊆ ball y0 r) (h2 : ∀ᵐ x, x ∈ ball p r → f x ∉ O) : False := by
  have mb : MeasurableSet (ball y0 r \ O) := measurableSet_ball.diff oO.measurableSet
  have e1 : volume (ball p r) ≤ m D (f ⁻¹' (ball y0 r \ O)) := by
    have : volume (ball p r) = m D (ball p r) := by rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hr]
    rw [this]
    refine measure_mono_ae ?_
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with x a b hx
    exact ⟨a hx, b hx⟩
  rw [hf.measure_preimage mb.nullMeasurableSet] at e1
  have e2 : m D (ball y0 r \ O) ≤ volume (ball y0 r \ O) := Measure.restrict_apply_le _ _
  have e3 : volume (ball y0 r \ O) < volume (ball y0 r) := by
    rw [measure_sdiff sO oO.measurableSet.nullMeasurableSet (measure_ne_top_of_subset sO measure_ball_lt_top.ne)]
    exact ENNReal.sub_lt_self measure_ball_lt_top.ne (by
      obtain ⟨z, hz⟩ := neO
      exact ((oO.measure_pos volume ⟨z, hz⟩).trans_le (measure_mono sO)).ne') (oO.measure_pos volume neO).ne'
  have e4 : volume (ball y0 r) = volume (ball p r) := by rw [Measure.addHaar_ball_center volume y0, Measure.addHaar_ball_center volume p]
  exact absurd (e1.trans e2) (not_le.2 (e4 ▸ e3))

omit [IsFiniteMeasure (m D)] in
/-- The image ball lies in the closure of the domain. -/
lemma ball_closure (hD : IsOpen D) (hf : MeasurePreserving f (m D) (m D)) {p y0 : E d} {r : ℝ} (hr : ball p r ⊆ D) (h1 : ∀ᵐ x, x ∈ ball p r → f x ∈ ball y0 r) :
    ball y0 r ⊆ closure D := by
  by_contra hc
  obtain ⟨z, hz, hz'⟩ := not_subset.1 hc
  refine no_miss hf hr h1 (isOpen_ball.inter isClosed_closure.isOpen_compl) ⟨z, hz, hz'⟩ inter_subset_left ?_
  have h3 : ∀ᵐ x ∂(m D), f x ∈ D := hf.quasiMeasurePreserving.ae (ae_restrict_mem hD.measurableSet)
  filter_upwards [(ae_restrict_iff' hD.measurableSet).1 h3] with x hx hb ho
  exact ho.2 (subset_closure (hx (hr hb)))

end Shy

/-! ## Geometry of the domain -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid



/-- Open boxes. -/
def bx (a0 b0 a1 b1 a2 b2 : ℝ) : Set (E 3) := {x | (a0 < x 0 ∧ x 0 < b0) ∧ (a1 < x 1 ∧ x 1 < b1) ∧ (a2 < x 2 ∧ x 2 < b2)}

lemma bx_pre (a0 b0 a1 b1 a2 b2 : ℝ) : IsPreconnected (bx a0 b0 a1 b1 a2 b2) := by
  have h : ∀ (i : Fin 3) (a b : ℝ), Convex ℝ {x : E 3 | a < x i ∧ x i < b} := fun i a b =>
    (convex_Ioo a b).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  exact ((h 0 a0 b0).inter ((h 1 a1 b1).inter (h 2 a2 b2))).isPreconnected

lemma Dm_union : Dm = ((((((bx 2 4 (-1) 1 (-1) 1 ∪ bx (-4) 4 (1/2) 1 (-1) 1) ∪ bx (-4) 4 (-1) (-1/2) (-1) 1) ∪ bx (-4) (-7/2) (-1) 1 (-1) 1) ∪
    bx (-5/2) (-2) (-1) 1 (-1) 1) ∪ bx (-4) (-2) (-1) 1 0 1) ∪ bx (-4) (-2) (-1) 1 (-1) 0) := by
  ext x
  simp only [Dm, Db, bx, mem_union, mem_ofPred_eq, abs_lt, lt_abs]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4⟩
    by_cases a1 : 1 / 2 < x 1
    · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨h0, ⟨a1, h1.2⟩, h2⟩)))))
    by_cases a2 : 1 / 2 < -x 1
    · exact .inl (.inl (.inl (.inl (.inr ⟨h0, ⟨h1.1, by linarith⟩, h2⟩))))
    have h3' : 2 < x 0 ∨ 2 < -x 0 := by tauto
    rcases h3' with h | h
    · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨⟨h, h0.2⟩, h1, h2⟩)))))
    rcases lt_trichotomy (x 2) 0 with a | a | a
    · exact .inr ⟨⟨h0.1, by linarith⟩, h1, h2.1, a⟩
    · rcases h4 with b | b | b | b
      · exact absurd a b
      · exact .inl (.inl (.inl (.inr ⟨⟨h0.1, by linarith⟩, h1, h2⟩)))
      · exact .inl (.inl (.inr ⟨⟨by linarith, by linarith⟩, h1, h2⟩))
      · tauto
    · exact .inl (.inr ⟨⟨h0.1, by linarith⟩, h1, a, h2.2⟩)
  · rintro (((((( ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ | ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩) | ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩) | ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩) | ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩) | ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩) | ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩)
    · exact ⟨⟨⟨by linarith, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, .inl (.inl a)⟩, .inr (.inr (.inl (by linarith)))⟩
    · exact ⟨⟨⟨a, a'⟩, ⟨by linarith, b'⟩, ⟨c, c'⟩, .inr (.inl b)⟩, .inr (.inr (.inr (.inl b)))⟩
    · exact ⟨⟨⟨a, a'⟩, ⟨b, by linarith⟩, ⟨c, c'⟩, .inr (.inr (by linarith))⟩, .inr (.inr (.inr (.inr (by linarith))))⟩
    · exact ⟨⟨⟨a, by linarith⟩, ⟨b, b'⟩, ⟨c, c'⟩, .inl (.inr (by linarith))⟩, .inr (.inl (by linarith))⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, ⟨b, b'⟩, ⟨c, c'⟩, .inl (.inr (by linarith))⟩, .inr (.inr (.inl (by linarith)))⟩
    · exact ⟨⟨⟨a, by linarith⟩, ⟨b, b'⟩, ⟨by linarith, c'⟩, .inl (.inr (by linarith))⟩, .inl c.ne'⟩
    · exact ⟨⟨⟨a, by linarith⟩, ⟨b, b'⟩, ⟨c, by linarith⟩, .inl (.inr (by linarith))⟩, .inl c'.ne⟩

lemma mem_bx (a b c a0 b0 a1 b1 a2 b2 : ℝ) : (!₂[a, b, c] : E 3) ∈ bx a0 b0 a1 b1 a2 b2 ↔ (a0 < a ∧ a < b0) ∧ (a1 < b ∧ b < b1) ∧ (a2 < c ∧ c < b2) := Iff.rfl

lemma Dm_pre : IsPreconnected Dm := by
  rw [Dm_union]
  refine IsPreconnected.union !₂[-3, 3/4, -1/2] ?_ ?_ (IsPreconnected.union !₂[-3, 3/4, 1/2] ?_ ?_ (IsPreconnected.union !₂[-9/4, 3/4, 0] ?_ ?_
    (IsPreconnected.union !₂[-15/4, 3/4, 0] ?_ ?_ (IsPreconnected.union !₂[3, -3/4, 0] ?_ ?_ (IsPreconnected.union !₂[3, 3/4, 0] ?_ ?_ (bx_pre _ _ _ _ _ _) (bx_pre _ _ _ _ _ _))
      (bx_pre _ _ _ _ _ _)) (bx_pre _ _ _ _ _ _)) (bx_pre _ _ _ _ _ _)) (bx_pre _ _ _ _ _ _)) (bx_pre _ _ _ _ _ _)
  all_goals simp only [mem_union, mem_bx]; norm_num

lemma p0_ball : ball p0 1 ⊆ Dm := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have h0 := (PiLp.norm_apply_le (x - p0) 0).trans_lt hx
  have h1 := (PiLp.norm_apply_le (x - p0) 1).trans_lt hx
  have h2 := (PiLp.norm_apply_le (x - p0) 2).trans_lt hx
  simp [p0, abs_lt] at h0 h1 h2
  refine ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 h1, abs_lt.2 h2, .inl (lt_abs.2 (.inl (by linarith)))⟩, .inr (.inr (.inl (by linarith)))⟩

/-- The only unit balls inside the closed domain are centred at the point `p0` and at its mirror image in the slit. -/
lemma centre {y : E 3} (h : ball y 1 ⊆ closure Dm) : y = p0 ∨ y = -p0 := by
  have cl : closure Dm ⊆ {x : E 3 | |x 0| ≤ 4 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ (2 ≤ |x 0| ∨ 1 / 2 ≤ |x 1|)} := by
    refine closure_minimal (fun x hx => ⟨hx.1.1.le, hx.1.2.1.le, hx.1.2.2.1.le, hx.1.2.2.2.imp le_of_lt le_of_lt⟩) ?_
    exact (isClosed_le (cc 0).abs continuous_const).inter ((isClosed_le (cc 1).abs continuous_const).inter ((isClosed_le (cc 2).abs continuous_const).inter
      ((isClosed_le continuous_const (cc 0).abs).union (isClosed_le continuous_const (cc 1).abs))))
  have mv : ∀ (i : Fin 3) (t : ℝ), |t| < 1 → y + t • EuclideanSpace.single i 1 ∈ {x : E 3 | |x 0| ≤ 4 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ (2 ≤ |x 0| ∨ 1 / 2 ≤ |x 1|)} := fun i t ht =>
    cl (h (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]; simpa using ht))
  have small : ∀ a b : ℝ, (∀ η, 0 < η → η < 1 → a ≤ b + η) → a ≤ b := fun a b h => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact (h (min ε (1 / 2)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))).trans (by gcongr; exact min_le_left _ _)
  have lim : ∀ (a K : ℝ), (∀ t : ℝ, |t| < 1 → |a + t| ≤ K) → |a| ≤ K - 1 := fun a K ha => by
    refine abs_le'.2 ⟨small _ _ fun η h0 h1 => ?_, small _ _ fun η h0 h1 => ?_⟩
    · have := (abs_le.1 (ha (1 - η) (abs_lt.2 ⟨by linarith, by linarith⟩))).2; linarith
    · have := (abs_le.1 (ha (-(1 - η)) (abs_lt.2 ⟨by linarith, by linarith⟩))).1; linarith
  have h1 : y 1 = 0 := by
    have := lim (y 1) 1 fun t ht => by simpa using (mv 1 t ht).2.1
    exact abs_nonpos_iff.1 (by linarith)
  have h2 : y 2 = 0 := by
    have := lim (y 2) 1 fun t ht => by simpa using (mv 2 t ht).2.2.1
    exact abs_nonpos_iff.1 (by linarith)
  have h0 : |y 0| ≤ 3 := by
    have := lim (y 0) 4 fun t ht => by simpa using (mv 0 t ht).1
    linarith
  have h3 : ∀ t : ℝ, |t| < 1 → 2 ≤ |y 0 + t| := fun t ht => by
    have := (mv 0 t ht).2.2.2
    simp [h1] at this
    rcases this with h | h
    · exact h
    · norm_num at h
  have h4 := h3 0 (by simp)
  rw [add_zero] at h4
  rcases le_total 0 (y 0) with hy | hy
  · left
    rw [abs_of_nonneg hy] at h0 h4
    have : 3 ≤ y 0 := small _ _ fun η e0 e1 => by
      have := h3 (-(1 - η)) (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [abs_of_nonneg (by linarith)] at this; linarith
    exact E3_ext (by simp [p0]; linarith) (by simp [p0, h1]) (by simp [p0, h2])
  · right
    rw [abs_of_nonpos hy] at h0 h4
    have : 3 ≤ -y 0 := small _ _ fun η e0 e1 => by
      have := h3 (1 - η) (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [abs_of_nonpos (by linarith)] at this; linarith
    exact E3_ext (by simp [p0]; linarith) (by simp [p0, h1]) (by simp [p0, h2])

end Shy

/-! ## Conclusion -/

namespace Shy
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff BigOperators RealInnerProductSpace NNRat ProbabilityTheory
open OMA.S_burdzy_kendall_shy_couplings_rigid




/-- A bump around the middle of the slit. -/
noncomputable def ch : ContDiffBump (-p0) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The upper half of the bump: smooth in the domain because of the slit. -/
noncomputable def up (x : E 3) : ℝ := if 0 < x 2 then ch x else 0

lemma up_loc {x : E 3} (hx : x ∈ Dm) : up =ᶠ[𝓝 x] ch ∨ up =ᶠ[𝓝 x] fun _ => 0 := by
  rcases lt_trichotomy (x 2) 0 with h | h | h
  · right
    filter_upwards [(isOpen_lt (cc 2) continuous_const).mem_nhds h] with y hy
    simp only [up, if_neg (not_lt.2 (le_of_lt (show y 2 < 0 from hy)))]
  · right
    have hn : x ∉ closedBall (-p0) (1 / 2) := fun hb => by
      rw [mem_closedBall, dist_eq_norm] at hb
      have a0 := (PiLp.norm_apply_le (x - -p0) 0).trans hb
      have a1 := (PiLp.norm_apply_le (x - -p0) 1).trans hb
      simp [p0, abs_le] at a0 a1
      rcases hx.2 with b | b | b | b
      · exact b h
      · linarith
      · linarith
      · rcases lt_abs.1 b with b | b <;> linarith
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hn] with y hy
    have : ch y = 0 := by
      refine image_eq_zero_of_notMem_tsupport ?_
      rw [ch.tsupport_eq]; exact hy
    simp only [up, this, ite_self]
  · left
    filter_upwards [(isOpen_lt continuous_const (cc 2)).mem_nhds h] with y hy
    simp only [up, if_pos (show 0 < y 2 from hy)]

lemma up_sm : ∃ M, 0 ≤ M ∧ Sm Dm up M := by
  have t : Test (univ : Set (E 3)) ch := ⟨ch.contDiff, ch.hasCompactSupport, subset_univ _⟩
  obtain ⟨M, h⟩ := t.sm
  have M0 : 0 ≤ M := (abs_nonneg _).trans (h.bd 0 trivial)
  refine ⟨M, M0, fun x hx => ?_, fun x hx => ?_, fun x hx i => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    rcases up_loc hx with e | e
    · exact (ch.contDiff.contDiffAt).congr_of_eventuallyEq e
    · exact contDiffAt_const.congr_of_eventuallyEq e
  · rcases up_loc hx with e | e
    · rw [e.eq_of_nhds]; exact h.bd x trivial
    · rw [e.eq_of_nhds, abs_zero]; exact M0
  · rcases up_loc hx with e | e
    · rw [dv, e.fderiv_eq]; exact h.dbd x trivial i
    · rw [dv, e.fderiv_eq]; simpa using M0

/-- No function relates a shy pair in this domain. -/
theorem no_rigid {P : Measure (Paths 3 × Paths 3)} {f : E 3 → E 3} (h : Rg Dm P f) {ε : ℝ} (hε : 0 < ε)
    (hs : 0 < P {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t)}) : False := by
  have hne : Dm.Nonempty := ⟨p0, p0_mem⟩
  have hf := h.mp Dm_open Dm_pre hne
  have sep := (ae_restrict_iff' Dm_open.measurableSet).1 (h.sep Dm_open Dm_pre hne hs)
  obtain ⟨G, G1, G2⟩ := h.one_lip Dm_open Dm_pre hne Dm_bdd p0_ball
  obtain ⟨y0, hy0⟩ := ball_limit G1 one_pos G2
  have img : ∀ r ≤ 1, ∀ᵐ x, x ∈ ball p0 r → f x ∈ ball y0 r := fun r hr => by
    filter_upwards [G1] with x hx hb
    rw [mem_ball, dist_eq_norm] at hb ⊢
    exact (hy0 x hx (by rw [mem_ball, dist_eq_norm]; exact hb.trans_le hr)).trans_lt hb
  have pick : ∀ {S : Set (E 3)}, (∀ᵐ x, x ∈ S) → ∀ r > 0, ∃ x ∈ S, x ∈ ball p0 r := fun hS r hr => by
    obtain ⟨x, hx, hx'⟩ := Metric.dense_iff.1 (Measure.dense_of_ae hS) p0 r hr
    exact ⟨x, hx', hx⟩
  rcases centre (ball_closure Dm_open hf p0_ball (img 1 le_rfl)) with e | e
  · subst e
    obtain ⟨x, ⟨x1, x2⟩, x3⟩ := pick (S := {x | (x ∈ Dm → ε ≤ dist x (f x)) ∧ (x ∈ ball p0 (min 1 (ε / 2)) → f x ∈ ball p0 (min 1 (ε / 2)))})
      (by filter_upwards [sep, img _ (min_le_left 1 (ε / 2))] with x a b using ⟨a, b⟩) (min 1 (ε / 2)) (by positivity)
    have x4 := x1 (p0_ball (ball_subset_ball (min_le_left _ _) x3))
    have x5 := x2 x3
    rw [mem_ball] at x3 x5
    have := dist_triangle_right x (f x) p0
    have := min_le_right 1 (ε / 2)
    linarith
  · subst e
    obtain ⟨M, M0, sm⟩ := up_sm
    obtain ⟨G', G1', G2'⟩ := h.lip Dm_open Dm_pre hne hf sm (C := 2 * M) (by positivity) (fun x hx => by
      rw [Fin.sum_univ_three]
      have b := fun i => sq_le_sq' (abs_le.1 (sm.dbd x hx i)).1 (abs_le.1 (sm.dbd x hx i)).2
      nlinarith [b 0, b 1, b 2, sq_nonneg M]) p0_ball
    set r : ℝ := min (1 / 4) (1 / (4 * M + 4))
    have r0 : 0 < r := by positivity
    have r1 : r ≤ 1 / 4 := min_le_left _ _
    have r2 : 4 * M * r < 1 := by
      have : r ≤ 1 / (4 * M + 4) := min_le_right _ _
      have h2 : r * (4 * M + 4) ≤ 1 := (le_div_iff₀ (by positivity)).1 this
      nlinarith
    have b1 : ball p0 r ⊆ ball p0 1 := ball_subset_ball (by linarith)
    have im := img r (by linarith)
    let F : Set (E 3) := {x | x ∈ G' ∧ (x ∈ ball p0 r → f x ∈ ball (-p0) r)}
    have F1 : ∀ᵐ x, x ∈ F := by filter_upwards [G1', im] with x a b using ⟨a, b⟩
    have val : ∀ x ∈ F, x ∈ ball p0 r → up (f x) = if 0 < f x 2 then 1 else 0 := fun x hx hb => by
      have : ch (f x) = 1 := ch.one_of_mem_closedBall (ball_subset_closedBall (ball_subset_ball r1 (hx.2 hb)))
      rw [up, this]
    obtain ⟨x0, x1, x2⟩ := pick F1 r r0
    have same : ∀ x ∈ F, x ∈ ball p0 r → (0 < f x 2 ↔ 0 < f x0 2) := fun x hx hb => by
      have h1 := G2' x hx.1 x0 x1.1 (b1 hb) (b1 x2)
      rw [val x hx hb, val x0 x1 x2] at h1
      have h2 : ‖x - x0‖ ≤ 2 * r := by
        rw [← dist_eq_norm]
        have := dist_triangle_right x x0 p0
        rw [mem_ball] at hb x2; linarith
      have h3 : 2 * M * ‖x - x0‖ < 1 := by nlinarith [mul_le_mul_of_nonneg_left h2 M0]
      by_cases c1 : 0 < f x 2 <;> by_cases c2 : 0 < f x0 2 <;> simp [c1, c2] at h1 ⊢ <;> linarith
    have pt : ∀ s : ℝ, |s| = 1 → (-p0 + (s * (r / 2)) • e2) ∈ ball (-p0) r ∧ (-p0 + (s * (r / 2)) • e2 : E 3) 2 = s * (r / 2) := fun s hs => by
      refine ⟨?_, by simp [p0]⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hs, abs_of_pos (by positivity)]
      simp; linarith
    by_cases c : 0 < f x0 2
    · refine no_miss hf (b1.trans p0_ball) im (O := ball (-p0) r ∩ {x | x 2 < 0}) (isOpen_ball.inter (isOpen_lt (cc 2) continuous_const)) ⟨_, (pt (-1) (by simp)).1, ?_⟩ inter_subset_left ?_
      · change (_ : E 3) 2 < 0
        rw [(pt (-1) (by simp)).2]; linarith
      · filter_upwards [F1] with x hx hb ho
        have a1 : 0 < f x 2 := (same x hx hb).2 c
        have a2 : f x 2 < 0 := ho.2
        linarith
    · refine no_miss hf (b1.trans p0_ball) im (O := ball (-p0) r ∩ {x | 0 < x 2}) (isOpen_ball.inter (isOpen_lt continuous_const (cc 2))) ⟨_, (pt 1 (by simp)).1, ?_⟩ inter_subset_left ?_
      · change 0 < (_ : E 3) 2
        rw [(pt 1 (by simp)).2]; linarith
      · filter_upwards [F1] with x hx hb ho
        exact c ((same x hx hb).1 ho.2)

end Shy

theorem OMA.disproof : ¬ (type_of% @OMA.S_burdzy_kendall_shy_couplings_rigid.main) := by
  intro H
  obtain ⟨P, f, ⟨hP, h1, h2, ε, hε, h0⟩, hr⟩ := H 3 (by norm_num) Shy.Dm Shy.Dm_open ⟨⟨Shy.p0, Shy.p0_mem⟩, Shy.Dm_pre⟩ Shy.Dm_bdd Shy.Dm_shy
  obtain ⟨g, mg, hg⟩ := Shy.meas_version hr
  exact Shy.no_rigid ⟨hP, h1, h2, mg, hg⟩ hε h0
