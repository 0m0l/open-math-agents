import OMAStatements.S_mo_303340
import Mathlib

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace NormingCounterexample

private abbrev H := lp (fun _ : ℕ => ℝ) 2
private abbrev Dom := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev mu : Measure Dom := volume

local instance : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩

private noncomputable def e (n : ℕ) : H := lp.single 2 n (1 : ℝ)
private noncomputable def z (n : ℕ) : H := e 0 + e (n + 1)

private theorem inner_e (n : ℕ) (x : H) : ⟪e n, x⟫ = x n := by
  simp [e, lp.inner_single_left, Real.inner_apply]

private theorem e_same (n : ℕ) : e n n = 1 := by
  simp [e, lp.coeFn_single]

private theorem e_other {i j : ℕ} (h : j ≠ i) : e i j = 0 := by
  simp [e, lp.coeFn_single, Pi.single_eq_of_ne h]

private theorem e_norm (n : ℕ) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]
  norm_num

private theorem separable : TopologicalSpace.SeparableSpace H := by
  let S := Submodule.span ℚ (Set.range e)
  let C := S.topologicalClosure
  have hc : IsClosed (C : Set H) := S.isClosed_topologicalClosure
  have hsingle (n : ℕ) (a : ℝ) : lp.single 2 n a ∈ C := by
    have ha : a ∈ closure (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast a
    have hcont : Continuous (fun r : ℝ => lp.single (E := fun _ : ℕ => ℝ) 2 n r) :=
      (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) n).continuous
    have hmaps : MapsTo (fun r : ℝ => lp.single (E := fun _ : ℕ => ℝ) 2 n r)
        (Set.range ((↑) : ℚ → ℝ)) (S : Set H) := by
      rintro _ ⟨q, rfl⟩
      have hq : q • e n ∈ S := S.smul_mem q (Submodule.subset_span ⟨n, rfl⟩)
      rw [← Rat.cast_smul_eq_qsmul ℝ, e, ← lp.single_smul, smul_eq_mul, mul_one] at hq
      exact hq
    exact map_mem_closure hcont ha hmaps
  refine ⟨⟨(S : Set H), Set.countable_coe_iff.mp (inferInstanceAs (Countable S)), ?_⟩⟩
  intro x
  change x ∈ (C : Set H)
  exact hc.mem_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) x)
    (Eventually.of_forall fun s => C.sum_mem fun n _ => hsingle n (x n))

private theorem z_norm (n : ℕ) : ‖z n‖ = Real.sqrt 2 := by
  have hs : ‖z n‖ ^ 2 = 2 := by
    rw [z, norm_add_sq_real, inner_e, e_other (by omega : 0 ≠ n + 1),
      e_norm, e_norm]
    norm_num
  simpa only [Real.sqrt_sq (norm_nonneg (z n))] using congrArg Real.sqrt hs

private def coord (u : Dom) : ℝ := u 0

private theorem coord_cont : Continuous coord :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0

private noncomputable def raw (x : H) (u : Dom) : ℝ := ⟪z ⌊coord u⌋₊, x⟫

private theorem raw_meas (x : H) : Measurable (raw x) :=
  (measurable_of_countable (fun n : ℕ => ⟪z n, x⟫)).comp
    (Nat.measurable_floor.comp coord_cont.measurable)

private theorem raw_bound (x : H) (u : Dom) :
    ‖raw x u‖ ≤ Real.sqrt 2 * ‖x‖ := by
  simpa only [raw, z_norm] using norm_inner_le_norm (𝕜 := ℝ) (z ⌊coord u⌋₊) x

private theorem raw_mem (x : H) : MemLp (raw x) ∞ mu :=
  memLp_top_of_bound (raw_meas x).aestronglyMeasurable _
    (Eventually.of_forall (raw_bound x))

private theorem raw_add (x y : H) : raw (x + y) = raw x + raw y := by
  funext u
  exact inner_add_right _ _ _

private theorem raw_smul (c : ℝ) (x : H) : raw (c • x) = c • raw x := by
  funext u
  exact inner_smul_right _ _ _

private noncomputable def linear : H →ₗ[ℝ] Lp ℝ ∞ mu where
  toFun x := (raw_mem x).toLp (raw x)
  map_add' x y := by
    simpa only [raw_add] using MemLp.toLp_add (raw_mem x) (raw_mem y)
  map_smul' c x := by
    simpa only [RingHom.id_apply, raw_smul] using MemLp.toLp_const_smul c (raw_mem x)

private theorem lp_upper (x : H) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u, ‖raw x u‖ ≤ C) : ‖linear x‖ ≤ C := by
  change ‖(raw_mem x).toLp (raw x)‖ ≤ C
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall h))

private theorem linear_bound (x : H) : ‖linear x‖ ≤ Real.sqrt 2 * ‖x‖ :=
  lp_upper x _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (raw_bound x)

private noncomputable def T : H →L[ℝ] Lp ℝ ∞ mu :=
  linear.mkContinuous (Real.sqrt 2) linear_bound

private theorem point_bound (x : H) : ∀ᵐ u ∂mu, ‖raw x u‖ ≤ ‖T x‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := raw x) (μ := mu)] with u hu
  rw [← eLpNorm_exponent_top] at hu
  have h := ENNReal.toReal_mono (raw_mem x).2.ne hu
  change ‖raw x u‖ ≤ ‖(raw_mem x).toLp (raw x)‖
  simpa only [toReal_enorm, Lp.norm_toLp] using h

private theorem lower_band (n : ℕ) (x : H) : ‖⟪z n, x⟫‖ ≤ ‖T x‖ := by
  by_contra! h
  let U : Set Dom := coord ⁻¹' Ioo (n : ℝ) ((n : ℝ) + 1)
  have hU : IsOpen U := isOpen_Ioo.preimage coord_cont
  have hn : U.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 => (n : ℝ) + 1 / 2), ?_⟩
    change (n : ℝ) < (n : ℝ) + 1 / 2 ∧ (n : ℝ) + 1 / 2 < (n : ℝ) + 1
    constructor <;> linarith
  have hpos := hU.measure_pos mu hn
  have hz := point_bound x
  rw [ae_iff] at hz
  have hsub : U ⊆ {u | ¬ ‖raw x u‖ ≤ ‖T x‖} := by
    intro u hu
    change (n : ℝ) < coord u ∧ coord u < (n : ℝ) + 1 at hu
    have hf : ⌊coord u⌋₊ = n :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hu.1.le)).2 ⟨hu.1.le, hu.2⟩
    change ¬ ‖⟪z ⌊coord u⌋₊, x⟫‖ ≤ ‖T x‖
    simpa only [hf, not_le] using h
  exact hpos.not_ge ((measure_mono hsub).trans_eq hz)

private theorem sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
  rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem z_image_norm (n : ℕ) : ‖T (z n)‖ = 2 := by
  apply le_antisymm
  · change ‖linear (z n)‖ ≤ 2
    simpa only [z_norm, sqrt_two_sq] using linear_bound (z n)
  · simpa only [real_inner_self_eq_norm_sq, z_norm, pow_two, sqrt_two_sq, Real.norm_ofNat]
      using lower_band n (z n)

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

private theorem T_norm : ‖T‖ = Real.sqrt 2 := by
  apply le_antisymm (LinearMap.mkContinuous_norm_le linear (Real.sqrt_nonneg _) linear_bound)
  have hle : (2 : ℝ) ≤ ‖T‖ * Real.sqrt 2 := by
    simpa only [z_norm, z_image_norm] using T.le_opNorm (z 0)
  apply le_of_not_gt
  intro h
  have hlt := mul_lt_mul_of_pos_right h sqrt_two_pos
  rw [sqrt_two_sq] at hlt
  exact (not_lt_of_ge hle) hlt

private theorem z_norming (n : ℕ) : ‖T (z n)‖ = ‖T‖ * ‖z n‖ := by
  rw [z_image_norm, T_norm, z_norm, sqrt_two_sq]

private theorem e_not_norming : ‖T (e 0)‖ ≠ ‖T‖ * ‖e 0‖ := by
  have h : ‖T (e 0)‖ ≤ 1 := by
    change ‖linear (e 0)‖ ≤ 1
    apply lp_upper _ 1 zero_le_one
    intro u
    have hr : raw (e 0) u = 1 := by
      rw [raw, z, inner_add_left, inner_e, inner_e, e_same,
        e_other (by omega : ⌊coord u⌋₊ + 1 ≠ 0), add_zero]
    simp [hr]
  rw [T_norm, e_norm, mul_one]
  exact ne_of_lt (h.trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)))

private theorem coordinates_tendsto (x : H) : Tendsto (fun n : ℕ => x n) atTop (𝓝 0) := by
  have hs : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      x.property.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hr : Tendsto (fun n : ℕ => Real.sqrt (‖x n‖ ^ (2 : ℕ))) atTop
      (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ)).tendsto).comp hs.tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hr

private theorem z_weak : Tendsto (fun n => toWeakSpace ℝ H (z n)) atTop
    (𝓝 (toWeakSpace ℝ H (e 0))) := by
  have hInj : Function.Injective (topDualPairing ℝ H).flip := by
    intro x y hxy
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hf (DFunLike.congr_fun hxy f)
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ hInj).2 ?_
  intro f
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  change Tendsto (fun n => (InnerProductSpace.toDual ℝ H x) (z n)) atTop
    (𝓝 ((InnerProductSpace.toDual ℝ H x) (e 0)))
  have her (n : ℕ) : ⟪x, e n⟫ = x n := (real_inner_comm (e n) x).trans (inner_e n x)
  simp only [InnerProductSpace.toDual_apply_apply, z, inner_add_right, her]
  simpa only [Function.comp_apply, add_zero] using
    (tendsto_const_nhds (x := x 0)).add ((coordinates_tendsto x).comp (tendsto_add_atTop_nat 1))

private theorem refutes : ¬ (type_of% @OMA.S_mo_303340.main) := by
  intro h
  haveI : TopologicalSpace.SeparableSpace H := separable
  have hc := h H 1 ∞ (by decide) le_top T
  have he := hc.mem_of_tendsto z_weak (Eventually.of_forall fun n => ⟨z n, z_norming n, rfl⟩)
  obtain ⟨y, hy, hye⟩ := he
  have hye' : y = e 0 := (toWeakSpace ℝ H).injective hye
  exact e_not_norming (hye' ▸ hy)

end NormingCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303340.main) := NormingCounterexample.refutes
