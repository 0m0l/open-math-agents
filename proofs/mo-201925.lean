import OMAStatements.S_mo_201925
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic

open scoped BigOperators

namespace PetruninProof

private theorem finiteOrder_le {j n : ℕ} (h : j ≤ n) :
    ((j : ℕ∞) : WithTop ℕ∞) ≤ ((n : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast h

private theorem finiteOrder_succ (n : ℕ) :
    (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 := by
  rw [Nat.cast_add, WithTop.coe_add]
  rfl

private theorem primitive_periodic {g : ℝ → ℝ} {T : ℝ}
    (hg : Continuous g) (hp : Function.Periodic g T)
    (hz : ∫ t in (0 : ℝ)..T, g t = 0) :
    Function.Periodic (fun x => ∫ t in (0 : ℝ)..x, g t) T := by
  intro x
  change (∫ t in (0 : ℝ)..(x + T), g t) = ∫ t in (0 : ℝ)..x, g t
  rw [hp.intervalIntegral_add_eq_add 0 x (fun a b => hg.intervalIntegrable a b),
    zero_add, hz, add_zero]

private theorem periodic_deriv_bound {F : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hT : 0 < T) (hp : Function.Periodic F T) (hF : ContDiff ℝ (k : ℕ∞) F) :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ k, ∀ x : ℝ, |iteratedDeriv j F x| ≤ B := by
  let G (x : ℝ) := ∑ j ∈ Finset.range (k + 1), |iteratedDeriv j F x|
  have hc : Continuous G := by
    refine continuous_finsetSum _ (fun j hj => ?_)
    exact (hF.continuous_iteratedDeriv j
      (finiteOrder_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).abs
  have hp' (j : ℕ) : Function.Periodic (iteratedDeriv j F) T := by
    have he : (fun x => F (x + T)) = F := funext hp
    intro x
    have h := iteratedDeriv_comp_add_const j F T
    rw [he] at h
    exact (congrFun h x).symm
  have hG : Function.Periodic G T := by
    intro x
    exact Finset.sum_congr rfl fun j _ => congrArg abs (hp' j x)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (f := G) (K := Set.Icc 0 T)
    hc.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro j hj x
  obtain ⟨y, hy, he⟩ := hG.exists_mem_Ico₀ hT x
  calc
    |iteratedDeriv j F x| ≤ G x :=
      Finset.single_le_sum (fun i _ => abs_nonneg (iteratedDeriv i F x))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    _ = G y := he
    _ ≤ M := hM ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩
    _ ≤ max 1 M := le_max_right _ _

end PetruninProof

open OMA.S_mo_201925 PetruninProof

theorem OMA.solution : type_of% @OMA.S_mo_201925.main := by
  intro k f σ hfper hf hσper hσ
  let T := 2 * Real.pi
  let g (x : ℝ) := f x - avg f
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hT : 0 < T := Real.two_pi_pos
  have hg : ContDiff ℝ (k : ℕ∞) g := hf.sub contDiff_const
  have hgper : Function.Periodic g T := by
    intro x
    exact congrArg (fun z => z - avg f) (hfper x)
  have hz : ∫ t in (0 : ℝ)..T, g t = 0 := by
    change (∫ t in (0 : ℝ)..T, f t - avg f) = 0
    rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    change (∫ t in (0 : ℝ)..T, f t) - T * (T⁻¹ * ∫ t in (0 : ℝ)..T, f t) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, sub_self]
  have hFper : Function.Periodic F T := primitive_periodic hg.continuous hgper hz
  have hFd (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have hd : deriv F = g := funext fun x => (hFd x).deriv
  have hFdifferentiable : Differentiable ℝ F := fun x => (hFd x).differentiableAt
  have hF : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) F := by
    rw [finiteOrder_succ, contDiff_succ_iff_deriv, hd]
    exact ⟨hFdifferentiable, by simp, hg⟩
  constructor
  · intro ε hε
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      change σ (x + T) + ε * F (x + T) = σ x + ε * F x
      rw [hσper x, hFper x]
    · exact (hσ.of_le (WithTop.coe_le_coe.mpr le_top)).add (contDiff_const.mul hF)
    · intro hs
      have he : (fun x => ε⁻¹ * (petruninSmooth σ ε f x - σ x)) = F := by
        funext x
        change ε⁻¹ * (σ x + ε * F x - σ x) = F x
        rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]
      have hF' : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) F :=
        he ▸ contDiff_const.mul (hs.sub (hσ.of_le (WithTop.coe_le_coe.mpr le_top)))
      have hgd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) g := by
        change ContDiff ℝ (((k + 1) + 1 : ℕ) : ℕ∞) F at hF'
        rw [finiteOrder_succ, contDiff_succ_iff_deriv, hd] at hF'
        exact hF'.2.2
      simpa [g] using hgd.add (contDiff_const (c := avg f))
    · intro hf'
      have hF' : ContDiff ℝ (⊤ : ℕ∞) F := by
        rw [contDiff_infty_iff_deriv, hd]
        exact ⟨hFdifferentiable, hf'.sub contDiff_const⟩
      exact hσ.add (contDiff_const.mul hF')
  · intro δ hδ hclose
    obtain ⟨B, hB, hbound⟩ := periodic_deriv_bound hT hFper
      (hF.of_le (finiteOrder_le (Nat.le_succ k)))
    refine ⟨δ / (2 * B), by positivity, ?_⟩
    intro ε _ hε j hj x
    have hsmall : |ε| * B < δ / 2 := by
      have h := (lt_div_iff₀ (show 0 < 2 * B by positivity)).mp hε
      linarith only [show |ε| * B * 2 < δ by simpa [mul_assoc, mul_comm, mul_left_comm] using h]
    have hσj : ContDiff ℝ (j : ℕ∞) σ := hσ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hFj : ContDiff ℝ (j : ℕ∞) F :=
      hF.of_le (finiteOrder_le (hj.trans (Nat.le_succ k)))
    change |iteratedDeriv j (σ + fun y => ε * F y) x - iteratedDeriv j f x| < δ
    rw [iteratedDeriv_add hσj.contDiffAt (contDiff_const.mul hFj).contDiffAt,
      iteratedDeriv_const_mul_field]
    calc
      _ = |(iteratedDeriv j σ x - iteratedDeriv j f x) + ε * iteratedDeriv j F x| := by
        apply congrArg abs
        ring
      _ ≤ |iteratedDeriv j σ x - iteratedDeriv j f x| + |ε * iteratedDeriv j F x| :=
        abs_add_le _ _
      _ < δ := by
        have hprod : |ε * iteratedDeriv j F x| ≤ |ε| * B := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound j hj x) (abs_nonneg ε)
        linarith [hclose j hj x]
