import OMAStatements.S_mo_332325
import Mathlib

namespace OMA.P_mo_332325

theorem sup_sq_le {n : ℕ} (x m : Fin (n + 1) → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.sup' Finset.univ_nonempty m) ^ 2 ≤
      ∑ i, (x i - m i) ^ 2 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
  have hxk : x k ≤ Finset.univ.sup' Finset.univ_nonempty x := Finset.le_sup' x (Finset.mem_univ k)
  have hmj : m j ≤ Finset.univ.sup' Finset.univ_nonempty m := Finset.le_sup' m (Finset.mem_univ j)
  rcases le_total (Finset.univ.sup' Finset.univ_nonempty m) (Finset.univ.sup' Finset.univ_nonempty x) with h | h
  · have : (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.sup' Finset.univ_nonempty m) ^ 2 ≤ (x j - m j) ^ 2 := by
      rw [hj] at h ⊢; nlinarith
    exact this.trans (Finset.single_le_sum (f := fun i => (x i - m i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  · have : (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.sup' Finset.univ_nonempty m) ^ 2 ≤ (x k - m k) ^ 2 := by
      rw [hk] at h ⊢; nlinarith
    exact this.trans (Finset.single_le_sum (f := fun i => (x i - m i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k))

end OMA.P_mo_332325

open OMA.P_mo_332325 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_332325.main := by
  intro d μ S hS
  set P := multivariateGaussian μ S with hP
  let m : Fin (d + 1) → ℝ := fun i => P[fun x => x i]
  set c := Finset.univ.sup' Finset.univ_nonempty m with hc
  have hmeas : Measurable (OMA.S_mo_332325.coordinateMax (d := d)) := by
    unfold OMA.S_mo_332325.coordinateMax
    fun_prop
  have hL : ∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x i) 2 P := fun i =>
    IsGaussian.memLp_dual P (EuclideanSpace.proj i) 2 (by simp)
  have hint : ∀ i, Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (x i - m i) ^ 2) P :=
    fun i => ((hL i).sub (memLp_const (m i))).integrable_sq
  calc Var[OMA.S_mo_332325.coordinateMax (d := d); P]
      = Var[fun x => OMA.S_mo_332325.coordinateMax (d := d) x - c; P] :=
        (variance_sub_const hmeas.aestronglyMeasurable c).symm
    _ ≤ P[(fun x => OMA.S_mo_332325.coordinateMax (d := d) x - c) ^ 2] :=
        variance_le_expectation_sq (by fun_prop)
    _ ≤ P[fun x => ∑ i, (x i - m i) ^ 2] := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun x => sq_nonneg _))
          (integrable_finsetSum _ (fun i _ => hint i))
        refine ae_of_all _ (fun x => ?_)
        exact sup_sq_le (fun i => x i) m
    _ = ∑ i, P[fun x => (x i - m i) ^ 2] := integral_finsetSum _ (fun i _ => hint i)
    _ = ∑ i, S i i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← variance_eval_multivariateGaussian hS i, variance_eq_integral (by fun_prop)]
    _ = Matrix.trace S := rfl
