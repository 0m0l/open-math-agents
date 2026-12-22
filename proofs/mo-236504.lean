import OMAStatements.S_mo_236504
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Interval.Set.Infinite

private theorem vanishes_on_cosine_graph (P : MvPolynomial (Fin 2) ℝ)
    (hP : ∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) : P = 0 := by
  have slice (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
      MvPolynomial.eval ![x, y] P = 0 := by
    let Q : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, Polynomial.C y] P
    have eval_Q (t : ℝ) : Q.eval t = MvPolynomial.eval ![t, y] P := by
      unfold Q
      rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
      have h : (fun i : Fin 2 ↦ Polynomial.aeval t (![Polynomial.X, Polynomial.C y] i)) =
          ![t, y] := by
        funext i
        fin_cases i <;> simp
      rw [h, MvPolynomial.aeval_eq_eval]
    let root : ℕ → ℝ := fun n ↦ Real.arccos y + n * (2 * Real.pi)
    have root_inj : Function.Injective root := by
      intro m n h
      exact Nat.cast_injective
        (mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (add_left_cancel h))
    have hQ : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective root_inj).mono
      rintro _ ⟨n, rfl⟩
      change Q.eval (root n) = 0
      rw [eval_Q]
      simpa only [root, Real.cos_add_nat_mul_two_pi, Real.cos_arccos hy.1 hy.2] using
        hP (root n)
    rw [← eval_Q, hQ, Polynomial.eval_zero]
  -- The horizontal slices give vanishing on a box with two infinite sides.
  let sides : Fin 2 → Set ℝ := ![Set.univ, Set.Icc (-1) 1]
  have sides_infinite (i : Fin 2) : (sides i).Infinite := by
    fin_cases i
    · exact Set.infinite_univ
    · exact Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)
  apply MvPolynomial.funext_set sides sides_infinite
  intro v hv
  have hy : v 1 ∈ Set.Icc (-1 : ℝ) 1 := hv 1 (Set.mem_univ _)
  have hvec : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [map_zero, ← hvec]
  exact slice (v 1) hy (v 0)

theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by
  refine ⟨vanishes_on_cosine_graph, ?_⟩
  rintro ⟨P, hP⟩
  have hzero := vanishes_on_cosine_graph P fun x ↦ (hP x (Real.cos x)).2 rfl
  subst P
  have h := (hP 0 0).1 (map_zero _)
  simp at h
