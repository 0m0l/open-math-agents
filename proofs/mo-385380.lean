import OMAStatements.S_mo_385380

open scoped TensorProduct
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_385380.main := by
  intro k _
  dsimp only
  let R := Polynomial k ⊗[k] PowerSeries k
  let t : R := (1 : Polynomial k) ⊗ₜ[k] PowerSeries.X
  let I : Ideal R := Ideal.span {t}
  let x : R := Polynomial.X ⊗ₜ[k] (1 : PowerSeries k)
  let p : Polynomial k →ₐ[k] Polynomial (PowerSeries k) :=
    Polynomial.mapAlgHom (Algebra.ofId k (PowerSeries k))
  let q : PowerSeries k →ₐ[k] Polynomial (PowerSeries k) :=
    IsScalarTower.toAlgHom k (PowerSeries k) (Polynomial (PowerSeries k))
  let g : R →ₐ[k] Polynomial (PowerSeries k) := Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)
  have gt : g t = C PowerSeries.X := by
    dsimp only [g, t]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have gx : g x = X := by
    dsimp only [g, x]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact map_X _
  have ht : t ∈ I := Ideal.subset_span (Set.mem_singleton t)
  have htx : t * x ∈ I := I.mul_mem_right x ht
  change ¬ IsAdicComplete I R ∧ ¬ HenselianRing R I ∧ _
  have hn : ¬ IsUnit (1 - t * x) := by
    intro h
    have hu := h.map g
    rw [map_sub, map_one, map_mul, gt, gx] at hu
    have hd : (1 - C (PowerSeries.X : PowerSeries k) * X).natDegree = 1 := by
      rw [natDegree_sub_eq_right_of_natDegree_lt]
      · simp [PowerSeries.X_ne_zero]
      · simp [PowerSeries.X_ne_zero]
    simpa [hd] using natDegree_eq_zero_of_isUnit hu
  have hj : ¬ I ≤ Ideal.jacobson ⊥ := by
    intro h
    apply hn
    have hu : IsUnit ((-(t * x)) * (1 : R) + 1) :=
      (Ideal.mem_jacobson_bot.mp (h (I.neg_mem htx))) 1
    rwa [mul_one, ← sub_eq_neg_add] at hu
  refine ⟨?_, fun h => hj h.jac, ?_⟩
  · intro h
    exact hj (IsAdicComplete.le_jacobson_bot I)
  · let f : Polynomial R := X ^ 2 - X + C (t * x)
    have hm : f.Monic := by
      unfold f
      apply Monic.add_of_left
      · apply Monic.sub_of_left
        · exact monic_X_pow 2
        · simp
      · rw [degree_sub_eq_left_of_degree_lt
          (by simp : (X : Polynomial R).degree < (X ^ 2).degree)]
        exact degree_C_le.trans_lt (by simp)
    refine ⟨f, hm, ?_, ?_, ?_⟩
    · simpa [f] using htx
    · have hu : IsUnit (- (1 : R)) := (isUnit_one : IsUnit (1 : R)).neg
      simpa [f, derivative_sub] using hu.map (Ideal.Quotient.mk I)
    · rintro ⟨a, ha, _⟩
      have he : g a ^ 2 - g a = -(C PowerSeries.X * X) := by
        have hh := congrArg g ha
        simp [f, gt, gx] at hh
        exact eq_neg_of_add_eq_zero_left hh
      have hd : (-(C (PowerSeries.X : PowerSeries k) * X)).natDegree = 1 := by simp [PowerSeries.X_ne_zero]
      by_cases h0 : (g a).natDegree = 0
      · have hh := natDegree_sub_le (g a ^ 2) (g a)
        rw [he, hd, natDegree_pow, h0] at hh
        omega
      · have hh : (g a ^ 2 - g a).natDegree = (g a ^ 2).natDegree := by
          apply natDegree_sub_eq_left_of_natDegree_lt
          rw [natDegree_pow]
          omega
        rw [he, hd, natDegree_pow] at hh
        omega
