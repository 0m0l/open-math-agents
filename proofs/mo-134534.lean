import OMAStatements.S_mo_134534
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory OMA.S_mo_134534
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_134534.main := by
  intro Ω m P _ F τ M C D A B _ _ _ a b hd
  obtain ⟨pa,za,ma,ca,ha⟩ := a
  obtain ⟨pb,zb,mb,cb,hb⟩ := b
  let V := fun t ω => (1/4 : ℝ) * (A t ω - B t ω)
  refine ⟨V, ?_,fun ω => by simp [V,za,zb],
    fun ω => continuous_const.mul ((ca ω).sub (cb ω)),?_,?_⟩
  · unfold IsStronglyPredictable at *
    exact (stronglyMeasurable_const (b := (1/4 : ℝ))).mul (pa.sub pb)
  · intro ω t ht k
    induction k with
    | zero =>
      have u := ma ω (show (0 : ℝ≥0) ≤ t 0 from bot_le)
      have v := mb ω (show (0 : ℝ≥0) ≤ t 0 from bot_le)
      simp only [za,zb] at u v
      rw [Finset.range_zero, Finset.sum_empty]
      linarith
    | succ k ih =>
      rw [Finset.sum_range_succ, ← le_sub_iff_add_le', abs_le]
      have u : A (t k) ω ≤ A (t (k+1)) ω := ma ω (ht (Nat.le_succ k))
      have v : B (t k) ω ≤ B (t (k+1)) ω := mb ω (ht (Nat.le_succ k))
      unfold V at *
      constructor <;> linarith
  · intro n
    have h := (((ha n).sub (hb n)).smul (1/4 : ℝ)).add (hd n)
    convert h using 1
    funext t ω
    simp only [stoppedProcess, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,V]
    ring
