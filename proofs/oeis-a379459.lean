import OMAStatements.S_oeis_a379459

-- Problem: A379459, Kurkov's conjecture A(n,0) = A006351(n+2).
-- Upstream: formal-conjectures statements/oeis-a379459.lean:0 (declaration OMA.S_oeis_a379459.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `K_n = Sum_k A(n,k) x^(k+1)/(k+1)!`, so `K_n' = Sum_k A(n,k) x^k/k!`, and
`P_n = Sum_k (Sum_{j<=k} A(n,j)/j!) x^k`, so `(1 - x) P_n = K_n'`. The recursion of the array says
`K_{n+1} = K_n' - A(n,0) + 2 x P_n`, hence `(1 - x) (K_{n+1} + A(n,0)) = (1 + x) K_n'`.
Let `S = Sum a(m) x^m/m!` (A006351); its recurrence is the coefficient form of
`(1 - S) S' = 1 + S`, and `S(0) = 0`. Put `T_n = K_n(S)`. By the chain rule
`(1 - S) T_n' = K_n'(S) (1 + S) = (1 - S) (T_{n+1} + A(n,0))`, so `T_n' = T_{n+1} + A(n,0)`,
and `T_0 = 2S/(1 - S) = S' - 1` (`K_0 = 2x/(1 - x)`). Hence `T_n' = S^(n+2)` and, taking constant
terms, `A(n,0) = S^(n+2)(0) = a(n+2)`. -/

namespace A379459Aux

open PowerSeries OMA.S_oeis_a379459

noncomputable def S : ℚ⟦X⟧ := PowerSeries.mk fun m => (a m : ℚ) / (m.factorial : ℚ)

noncomputable def K (n : ℕ) : ℚ⟦X⟧ :=
  X * PowerSeries.mk fun k => A379459 n k / ((k + 1).factorial : ℚ)

noncomputable def P (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => ∑ j ∈ Finset.range (k + 1), A379459 n j / (j.factorial : ℚ)

theorem dK (n : ℕ) :
    derivative ℚ (K n) = PowerSeries.mk fun k => A379459 n k / (k.factorial : ℚ) := by
  ext k
  rw [coeff_derivative, K, coeff_succ_X_mul, coeff_mk, coeff_mk, Nat.factorial_succ]
  push_cast
  field_simp

theorem factA (n : ℕ) : (1 - X) * P n = derivative ℚ (K n) := by
  rw [dK]
  ext k
  rcases k with _ | m <;> simp [sub_mul, P, Finset.sum_range_succ]

theorem factB (n : ℕ) :
    K (n + 1) = derivative ℚ (K n) - A379459 n 0 • (1 : ℚ⟦X⟧) + (X * P n + X * P n) := by
  rw [dK]
  ext k
  rcases k with _ | m <;> simp [K, P, A379459]
  field_simp
  ring

theorem K0 : (1 - X) * K 0 = (2 : ℕ) • X := by
  ext k
  rcases k with _ | _ | m <;> simp [K, sub_mul, A379459, ← mul_assoc, mul_comm X] <;>
    simp [← map_ofNat (C (R := ℚ)) 2] <;> field_simp <;> ring

theorem hSd : derivative ℚ S = PowerSeries.mk fun k => (a (k + 1) : ℚ) / (k.factorial : ℚ) := by
  ext k
  rw [coeff_derivative, S, coeff_mk, coeff_mk, Nat.factorial_succ]
  push_cast
  field_simp

theorem egf_mul (f g : ℕ → ℚ) (n : ℕ) :
    coeff n ((PowerSeries.mk fun k => f k / (k.factorial : ℚ)) *
      (PowerSeries.mk fun k => g k / (k.factorial : ℚ))) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * f k * g (n - k)) / (n.factorial : ℚ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [coeff_mk]
  rw [Nat.cast_choose ℚ (Finset.mem_range_succ_iff.1 hk)]
  field_simp

theorem hrec (n : ℕ) : (a (n + 1 + 1) : ℚ) = a (n + 1) +
    ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℚ) * (a k : ℚ) * (a (n + 1 - k + 1) : ℚ) := by
  rw [a.eq_3, Finset.sum_range_succ', Finset.sum_range]
  push_cast
  simp [a]
  exact Finset.sum_congr rfl fun k _ => by rw [Nat.sub_add_comm k.is_le]

theorem ode : (1 - S) * derivative ℚ S = 1 + S := by
  ext m
  rw [sub_mul, one_mul, hSd, map_sub, map_add, coeff_one,
    show coeff m (S * _) = _ from egf_mul (fun k => (a k : ℚ)) (fun k => (a (k + 1) : ℚ)) m]
  rcases m with _ | n
  · simp [S, a]
  · rw [if_neg (Nat.succ_ne_zero n), S, coeff_mk, coeff_mk, hrec n]
    ring

theorem solve : ∀ n : ℕ, A379459 n 0 = (a (n + 2) : ℚ) := by
  have hS0 : constantCoeff S = 0 := by simp [← coeff_zero_eq_constantCoeff_apply, S, a]
  have hA : HasSubst S := HasSubst.of_constantCoeff_zero' hS0
  have hne : (1 - S : ℚ⟦X⟧) ≠ 0 := fun h => by simpa [hS0] using congrArg constantCoeff h
  have key : ∀ n, derivative ℚ ((K n).subst S : ℚ⟦X⟧) =
      ((K (n + 1)).subst S : ℚ⟦X⟧) + A379459 n 0 • (1 : ℚ⟦X⟧) := by
    intro n
    have hP : (1 - X) * (K (n + 1) + A379459 n 0 • (1 : ℚ⟦X⟧)) = (1 + X) * derivative ℚ (K n) := by
      linear_combination (1 - X) * factB n + 2 * X * factA n
    generalize K (n + 1) = g at hP
    generalize hh : derivative ℚ (K n) = h at hP
    have hP2 := congrArg (substAlgHom (R := ℚ) hA) hP
    simp only [map_mul, map_sub, map_add, map_one, map_smul, substAlgHom_X, coe_substAlgHom] at hP2
    apply mul_left_cancel₀ hne
    rw [derivative_subst hA, hh]
    linear_combination (h.subst S : ℚ⟦X⟧) * ode - hP2
  have T0 : ((K 0).subst S : ℚ⟦X⟧) = derivative ℚ S - 1 := by
    have hK0S := congrArg (substAlgHom (R := ℚ) hA) K0
    simp only [map_mul, map_sub, map_one, map_nsmul, substAlgHom_X, coe_substAlgHom] at hK0S
    apply mul_left_cancel₀ hne
    linear_combination hK0S - ode
  have hD : ∀ n, derivative ℚ ((K n).subst S : ℚ⟦X⟧) = (derivative ℚ)^[n + 2] S := by
    intro n
    induction n with
    | zero => simp [T0]
    | succ k ih =>
      rw [show (K (k + 1)).subst S = derivative ℚ ((K k).subst S : ℚ⟦X⟧) - A379459 k 0 • (1 : ℚ⟦X⟧) by
        rw [key k]; ring, map_sub, ih, ← Function.iterate_succ_apply' (derivative ℚ)]
      simp
  intro n
  have h0 : constantCoeff ((K (n + 1)).subst S : ℚ⟦X⟧) = 0 :=
    constantCoeff_subst_eq_zero hS0 _ (by simp [K])
  have h1 := congrArg constantCoeff (key n)
  rw [hD n, constantCoeff_iterate_derivative, map_add, h0] at h1
  simp [S, ← coeff_zero_eq_constantCoeff_apply] at h1
  rw [← h1]
  field_simp

end A379459Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a379459.main := A379459Aux.solve
