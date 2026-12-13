import OMAStatements.S_mo_105910
import Mathlib

open OMA.S_mo_105910 in
theorem OMA.lagr (u v : Point3) (t : ℝ) :
    normSq (u - t • v) * normSq v = normSq (cross u v) + (dot3 u v - t * normSq v) ^ 2 := by
  simp only [normSq, cross, dot3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

open OMA.S_mo_105910 in
theorem OMA.nsq_nonneg (u : Point3) : 0 ≤ normSq u := by
  unfold normSq
  exact Finset.sum_nonneg (fun k _ => sq_nonneg (u k))

open OMA.S_mo_105910 in
theorem OMA.solution : type_of% @OMA.S_mo_105910.main := by
  intro n model anchor direction budget hpos
  constructor
  · rintro ⟨pose, g, t, hc, hg, hsum⟩
    refine ⟨pose, g, fun i => Real.sqrt (originalResidualSq (pose (g i)) (anchor i) (direction i) (t i)),
      hc, hg, fun i => ⟨Real.sqrt_nonneg _, ?_⟩, hsum⟩
    have h := OMA.lagr (pose (g i) - anchor i) (direction i) (t i)
    have h0 := OMA.nsq_nonneg (pose (g i) - anchor i - t i • direction i)
    unfold perpSq
    unfold originalResidualSq
    rw [Real.sq_sqrt h0]
    nlinarith [sq_nonneg (dot3 (pose (g i) - anchor i) (direction i) - t i * normSq (direction i))]
  · rintro ⟨pose, g, s, hc, hg, hs, hsum⟩
    refine ⟨pose, g, fun i => dot3 (pose (g i) - anchor i) (direction i) / normSq (direction i),
      hc, hg, le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsum⟩
    obtain ⟨hs0, hp⟩ := hs i
    have hv := hpos i
    have h := OMA.lagr (pose (g i) - anchor i) (direction i)
      (dot3 (pose (g i) - anchor i) (direction i) / normSq (direction i))
    have hz : dot3 (pose (g i) - anchor i) (direction i) -
        dot3 (pose (g i) - anchor i) (direction i) / normSq (direction i) * normSq (direction i) = 0 := by
      field_simp; ring
    rw [hz] at h
    unfold perpSq at hp
    unfold originalResidualSq
    apply Real.sqrt_le_iff.mpr
    refine ⟨hs0, ?_⟩
    have : normSq (pose (g i) - anchor i -
        (dot3 (pose (g i) - anchor i) (direction i) / normSq (direction i)) • direction i) * normSq (direction i)
        ≤ s i ^ 2 * normSq (direction i) := by nlinarith
    exact le_of_mul_le_mul_right this hv
