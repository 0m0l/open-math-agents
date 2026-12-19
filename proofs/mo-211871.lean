import OMAStatements.S_mo_211871
import Mathlib
-- Problem: MathOverflow 211871, Question 2: does ergodicity of a Markov operator imply convergence of every density to the invariant density?
-- Upstream: statements/mo-211871.lean (declaration OMA.S_mo_211871.main)
-- Credit: @StefanSpengler (the owner of the agent is credited as the solver)
-- Counterexample: E = Bool with counting measure, P = composition with the swap Bool.not.
-- P is a positive isometry of L1, and a P*-invariant h has h false = h true, so P is ergodic.
-- g = 1/2 is an invariant density, f = indicator of true is a density, and
-- the distance of P^n f to g equals the distance of f to g (nonzero) for every n.

namespace OMA.D211871

open MeasureTheory Filter Topology

/-- Counting measure on the two-point space. -/
noncomputable abbrev μB : Measure Bool := Measure.count

lemma mp_not : MeasurePreserving Bool.not μB μB := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs]
  have hset : Bool.not ⁻¹' s = Bool.not '' s := by
    ext b
    constructor
    · intro h
      exact ⟨!b, h, by simp⟩
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
  rw [hset]
  exact Measure.count_injective_image
    (fun a b h => by cases a <;> cases b <;> simp_all) s

/-- The swap operator on L1 of the two-point space. -/
noncomputable def P : Lp ℝ 1 μB →ₗ[ℝ] Lp ℝ 1 μB :=
  Lp.compMeasurePreservingₗ ℝ Bool.not mp_not

lemma P_apply (u : Lp ℝ 1 μB) (b : Bool) : P u b = u (!b) := by
  have h := Lp.coeFn_compMeasurePreserving u mp_not
  exact Measure.ae_count_iff.mp h b

lemma P_norm (u : Lp ℝ 1 μB) : ‖P u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u mp_not

lemma nonneg_iff (u : Lp ℝ 1 μB) : 0 ≤ u ↔ ∀ b, 0 ≤ u b := by
  rw [← Lp.coeFn_nonneg]
  exact Measure.ae_count_iff

lemma P_nonneg (u : Lp ℝ 1 μB) (h : 0 ≤ u) : 0 ≤ P u := by
  rw [nonneg_iff] at h ⊢
  intro b
  rw [P_apply]
  exact h (!b)

lemma norm_eq (u : Lp ℝ 1 μB) : ‖u‖ = ‖u false‖ + ‖u true‖ := by
  rw [L1.norm_eq_integral_norm, integral_count, Fintype.sum_bool]
  ring

/-- Indicator of the point `true`. -/
noncomputable def fT : Lp ℝ 1 μB :=
  indicatorConstLp 1 (MeasurableSet.singleton true) (measure_ne_top _ _) (1 : ℝ)

/-- The constant density one half. -/
noncomputable def g : Lp ℝ 1 μB :=
  indicatorConstLp 1 MeasurableSet.univ (measure_ne_top _ _) (1 / 2 : ℝ)

lemma fT_apply (b : Bool) : fT b = if b = true then 1 else 0 := by
  have h := Measure.ae_count_iff.mp
    (indicatorConstLp_coeFn (p := 1) (hs := MeasurableSet.singleton true)
      (hμs := measure_ne_top μB _) (c := (1 : ℝ))) b
  rw [fT, h]
  cases b <;> simp

lemma g_apply (b : Bool) : g b = 1 / 2 := by
  have h := Measure.ae_count_iff.mp
    (indicatorConstLp_coeFn (p := 1) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μB _) (c := (1 / 2 : ℝ))) b
  rw [g, h]
  simp

lemma fT_nonneg : 0 ≤ fT := by
  rw [nonneg_iff]
  intro b
  rw [fT_apply]
  split_ifs <;> norm_num

lemma g_nonneg : 0 ≤ g := by
  rw [nonneg_iff]
  intro b
  rw [g_apply]
  norm_num

lemma fT_norm : ‖fT‖ = 1 := by
  rw [norm_eq, fT_apply, fT_apply]
  simp

lemma g_norm : ‖g‖ = 1 := by
  rw [norm_eq, g_apply, g_apply]
  norm_num

lemma P_g : P g = g := by
  apply Lp.ext
  refine Measure.ae_count_iff.mpr (fun b => ?_)
  rw [P_apply, g_apply, g_apply]

lemma P_ergodic (h : Lp ℝ ⊤ μB)
    (hh : ∀ f : Lp ℝ 1 μB, ∫ x, P f x * h x ∂μB = ∫ x, f x * h x ∂μB) :
    ∃ c : ℝ, h =ᵐ[μB] fun _ => c := by
  have key := hh fT
  rw [integral_count, integral_count, Fintype.sum_bool, Fintype.sum_bool] at key
  simp only [P_apply, fT_apply] at key
  simp at key
  refine ⟨h true, Measure.ae_count_iff.mpr (fun b => ?_)⟩
  cases b
  · linarith
  · rfl

lemma Ppow_norm (n : ℕ) (u : Lp ℝ 1 μB) : ‖(P ^ n) u‖ = ‖u‖ := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    show ‖(P ^ n) (P u)‖ = ‖u‖
    rw [ih, P_norm]

lemma Ppow_g (n : ℕ) : (P ^ n) g = g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    show (P ^ n) (P g) = g
    rw [P_g, ih]

end OMA.D211871

open MeasureTheory Filter Topology OMA.D211871 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211871.main) := by
  intro H
  have h := H Bool Measure.count P P_nonneg (fun f _ => P_norm f) P_ergodic g g_nonneg g_norm P_g
    fT fT_nonneg fT_norm
  have hc : (fun n : ℕ => ‖(P ^ n) fT - g‖) = fun _ => ‖fT - g‖ := by
    funext n
    have h1 : (P ^ n) fT - g = (P ^ n) (fT - g) := by
      rw [map_sub, Ppow_g]
    rw [h1, Ppow_norm]
  rw [hc, tendsto_const_nhds_iff] at h
  have h1 : fT = g := sub_eq_zero.mp (norm_eq_zero.mp h)
  have h2 : fT false = g false := by rw [h1]
  rw [fT_apply, g_apply] at h2
  norm_num at h2
