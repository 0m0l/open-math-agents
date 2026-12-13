import OMAStatements.S_mo_112241
import Mathlib

-- Problem: mo-112241
-- Upstream: https://mathoverflow.net/questions/112241
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_112241.main := by
  intro F inst m hm h
  obtain ⟨s, hs⟩ := Monoid.fg_def.mp (Group.fg_iff_monoid_fg.mp h)
  let N := s.sup fun A => Finset.univ.sup fun i =>
    Finset.univ.sup fun j => totalDegree (A.val i j)
  have bound (A : GeneralLinearGroup (Fin 2) (MvPolynomial (Fin m) F))
      (j : Fin 2) (hj : A.val 1 j ≠ 0) :
      totalDegree (A.val 0 j) ≤ totalDegree (A.val 1 j) + N := by
    have ha : A ∈ Submonoid.closure (s : Set _) := by rw [hs]; trivial
    revert j hj
    induction ha using Submonoid.closure_induction_right with
    | one =>
      intro j _
      fin_cases j <;> simp
    | mul_right B _ C hc ih =>
      intro j _
      have hC (i : Fin 2) : totalDegree (C.val i j) ≤ N := by
        unfold N
        refine le_trans ?_ (Finset.le_sup (show C ∈ s from hc))
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
        exact Finset.le_sup (f := fun k => totalDegree (C.val i k)) (Finset.mem_univ j)
      have hd : totalDegree B.val.det = 0 := by
        have e := totalDegree_mul_of_isDomain B.det.ne_zero (B.det⁻¹).ne_zero
        rw [Units.mul_inv, totalDegree_one] at e
        exact (Nat.eq_zero_of_add_eq_zero_right e.symm)
      obtain ⟨i, hi⟩ : ∃ i, B.val 1 i ≠ 0 := by
        by_contra! hz
        exact GeneralLinearGroup.det_ne_zero B (by simp [det_fin_two, hz])
      let D := (B * C).val
      have cross : totalDegree (B.val 1 i * D 0 j - B.val 0 i * D 1 j) ≤ N := by
        fin_cases i
        · have e : B.val 1 0 * D 0 j - B.val 0 0 * D 1 j = -(B.val.det * C.val 1 j) := by
            simp only [D, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
            ring
          change totalDegree (B.val 1 0 * D 0 j - B.val 0 0 * D 1 j) ≤ N
          rw [e, totalDegree_neg]
          exact (totalDegree_mul _ _).trans (by simpa [hd] using hC 1)
        · have e : B.val 1 1 * D 0 j - B.val 0 1 * D 1 j = B.val.det * C.val 0 j := by
            simp only [D, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
            ring
          change totalDegree (B.val 1 1 * D 0 j - B.val 0 1 * D 1 j) ≤ N
          rw [e]
          exact (totalDegree_mul _ _).trans (by simpa [hd] using hC 0)
      change totalDegree (D 0 j) ≤ totalDegree (D 1 j) + N
      by_cases hz : D 0 j = 0
      · simp [hz]
      have ht := totalDegree_add (B.val 1 i * D 0 j - B.val 0 i * D 1 j) (B.val 0 i * D 1 j)
      rw [sub_add_cancel, totalDegree_mul_of_isDomain hi hz] at ht
      have hp := totalDegree_mul (B.val 0 i) (D 1 j)
      have := ih i hi
      omega
  let x : MvPolynomial (Fin m) F := X ⟨0, hm⟩ ^ (N + 1)
  let A := GeneralLinearGroup.mk'' !![1, x; 0, 1] (by simp [det_fin_two])
  have bad := bound A 1 (by change (1 : MvPolynomial (Fin m) F) ≠ 0; exact one_ne_zero)
  change totalDegree x ≤ totalDegree (1 : MvPolynomial (Fin m) F) + N at bad
  simp [x, totalDegree_X_pow] at bad
