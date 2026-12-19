import OMAStatements.S_mo_244456

open Matrix Polynomial OMA.S_mo_244456

private theorem continuous_evaluation {n : ℕ} (A : GL (Fin n) ℝ[X]) :
    Continuous (fun t : ℝ => evaluate n t A) := by
  have hval (B : GL (Fin n) ℝ[X]) :
      Continuous (fun t : ℝ => (evaluate n t B).val) :=
    continuous_matrix fun i j => (B.val i j).continuous
  apply Units.continuous_iff.mpr
  refine ⟨hval A, ?_⟩
  simpa only [map_inv] using hval A⁻¹

-- adapted from `polynomial_ext_nat` in proofs/mo-186352.lean
private theorem eq_of_evaluations_eq {n : ℕ} {A B : GL (Fin n) ℝ[X]}
    (h : ∀ t : Set.Icc (0 : ℝ) 1, evaluate n t A = evaluate n t B) : A = B := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (zero_lt_one' ℝ)).mono
  intro t ht
  exact congrArg (fun U : GL (Fin n) ℝ => U.val i j) (h ⟨t, ht⟩)

private theorem evaluate_constants {n : ℕ} (t : ℝ) (A : GL (Fin n) ℝ) :
    evaluate n t (constants n A) = A := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (Polynomial.C (A.val i j)).eval t = A.val i j
  exact Polynomial.eval_C

theorem OMA.solution : type_of% @OMA.S_mo_244456.main := by
  intro n m hcontinuous hleft
  let I := Set.Icc (0 : ℝ) 1
  have : Nonempty I := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  let f (A B : GL (Fin n) ℝ[X]) (t : I) : ℝ :=
    @dist _ m.toDist (evaluate n t A) (evaluate n t B)
  have hbounded (A B : GL (Fin n) ℝ[X]) : BddAbove (Set.range (f A B)) := by
    have hA : Continuous (fun t : I => evaluate n t A) :=
      (continuous_evaluation A).comp continuous_subtype_val
    have hB : Continuous (fun t : I => evaluate n t B) :=
      (continuous_evaluation B).comp continuous_subtype_val
    exact (isCompact_range (hcontinuous.comp (hA.prodMk hB))).bddAbove
  let D (A B : GL (Fin n) ℝ[X]) : ℝ := ⨆ t : I, f A B t
  have hle (A B : GL (Fin n) ℝ[X]) (t : I) : f A B t ≤ D A B :=
    le_ciSup (hbounded A B) t
  let M : MetricSpace (GL (Fin n) ℝ[X]) :=
    { dist := D
      dist_self := by
        intro A
        simp only [D, f, m.dist_self, ciSup_const]
      dist_comm := by
        intro A B
        unfold D
        congr 1
        funext t
        exact m.dist_comm _ _
      dist_triangle := by
        intro A B C
        apply ciSup_le
        intro t
        exact (m.dist_triangle (evaluate n t A) (evaluate n t B) (evaluate n t C)).trans
          (add_le_add (hle A B t) (hle B C t))
      eq_of_dist_eq_zero := by
        intro A B h
        apply eq_of_evaluations_eq
        intro t
        apply m.eq_of_dist_eq_zero
        apply le_antisymm _ (@dist_nonneg _ m.toPseudoMetricSpace _ _)
        exact (hle A B t).trans_eq h }
  refine ⟨M, fun _ _ => rfl, ?_, ?_⟩
  · intro A B C
    change D (A * B) (A * C) = D B C
    simp only [D, f, map_mul, hleft]
  · intro A B
    change D (constants n A) (constants n B) = @dist _ m.toDist A B
    simp only [D, f, evaluate_constants, ciSup_const]
