import OMAStatements.S_mo_496276

namespace OMA.P_mo_496276
open OMA.S_mo_496276 PowerSeries

noncomputable def f : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else 1

theorem coeff_f (n : ℕ) : coeff n f = if n = 0 then 0 else 1 := by
  simp [f]

theorem not_beyond (p : ℕ) : ¬ beyondUnit p f := by
  rintro ⟨r, hr, C, hC⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr
  have h1 := hC (n + 1)
  rw [coeff_f, if_neg (Nat.succ_ne_zero n), padicNorm.one] at h1
  have : r ^ n ≤ r ^ (n + 1) := pow_le_pow_right₀ hr.le (Nat.le_succ n)
  push_cast at h1
  linarith

theorem beyond_zero (p : ℕ) : beyondUnit p 0 :=
  ⟨2, by norm_num, 0, fun n => by simp⟩

theorem ode : ((Polynomial.X - Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ) *
    derivative ℚ f = f := by
  ext n
  rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, sub_mul, map_sub, pow_two,
    mul_assoc]
  rcases n with _ | _ | n
  · simp [f]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul]
    simp [f, coeff_derivative]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [coeff_derivative, coeff_f]
    simp only [Nat.succ_ne_zero, if_false]
    push_cast
    ring

end OMA.P_mo_496276

open OMA.S_mo_496276 OMA.P_mo_496276 PowerSeries in
/-- Counterexample: (X - X²) f' = f with f(0) = 0 is solved by 0 (beyond the unit disc) and by X/(1-X) = Σ_{n≥1} Xⁿ (radius exactly 1); both are integral and computable. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496276.main) := by
  intro h
  have hP : (![Polynomial.X - Polynomial.X ^ 2, 1] : Fin 2 → Polynomial ℤ) 0 ≠ 0 := by
    intro h0
    have := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_X] at this
  have hcomp0 : Computable (fun n : ℕ => Encodable.encode (coeff n (0 : PowerSeries ℚ))) := by
    simp only [map_zero]; exact Computable.const _
  have hcompf : Computable (fun n : ℕ => Encodable.encode (coeff n f)) := by
    simp only [coeff_f]
    have : (fun n : ℕ => Encodable.encode (if n = 0 then (0 : ℚ) else 1)) =
        fun n => if n = 0 then Encodable.encode (0 : ℚ) else Encodable.encode (1 : ℚ) := by
      funext n; split_ifs <;> rfl
    rw [this]
    exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const _)
      (Primrec.const _)).to_comp
  have key := h 2 Nat.prime_two 2 (by norm_num) 1 Nat.one_pos _ hP f 0
    ⟨fun n => by rw [coeff_f]; split_ifs <;> simp, hcompf⟩
    ⟨fun n => by simp, hcomp0⟩
    (Or.inl (not_beyond 2)) (Or.inr fun r _ _ => ⟨0, fun n => by simp⟩)
    (by
      unfold solves
      simp only [Fin.sum_univ_one, Function.iterate_one, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, Polynomial.map_one,
        Polynomial.coe_one, one_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_pow]
      exact ode)
    (by unfold solves; simp)
    (fun i => by
      rw [Fin.fin_one_eq_zero i]
      simp [f])
  exact not_beyond 2 (key.2 (beyond_zero 2))
