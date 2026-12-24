import OMAStatements.S_mo_442780
import Mathlib

/-!
Multiply the two reflections to get a rotation and use angle addition
to compute its powers. Repeated powers give a period by cancellation.
The cosine criterion for full turns is equivalent to rationality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_442780.main := by
  intro θ R0 Rθ
  have h0 : R0 * R0 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [R0, Matrix.one_apply]
  have ht : Rθ * Rθ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      norm_num [Rθ, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
  let rot (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.cos x, -Real.sin x; Real.sin x, Real.cos x]
  have mul (x y : ℝ) : rot x * rot y = rot (x + y) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [rot, Real.cos_add, Real.sin_add] <;> ring
  have base : Rθ * R0 = rot (2 * θ) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [rot, Rθ, R0]
  have zero : rot 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  have powers (n : ℕ) : (Rθ * R0) ^ n = rot (n * (2 * θ)) := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [pow_succ, ih, base, mul, Nat.cast_succ, add_mul, one_mul]
  have period : (∃ n : ℕ, 0 < n ∧ (Rθ * R0) ^ n = 1) ↔
      ∃ q : ℚ, θ = (q : ℝ) * Real.pi := by
    constructor
    · rintro ⟨n, hn, h⟩
      rw [powers] at h
      have hc : Real.cos (n * (2 * θ)) = 1 := by
        simpa [rot] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hc
      refine ⟨(k : ℚ) / n, ?_⟩
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_mul_eq_mul_div,
        eq_div_iff (by positivity : (n : ℝ) ≠ 0)]
      linarith
    · rintro ⟨q, hq⟩
      refine ⟨q.den, q.den_pos, ?_⟩
      have he : (q.den : ℝ) * (2 * θ) = (q.num : ℝ) * (2 * Real.pi) := by
        rw [hq, Rat.cast_def]
        have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        field_simp
      have hc := Real.cos_int_mul_two_pi q.num
      have hs : Real.sin ((q.num : ℝ) * (2 * Real.pi)) = 0 := by
        simpa using Real.sin_int_mul_two_pi_sub 0 q.num
      rw [powers, he, ← zero]
      simp [rot, hc, hs]
  refine ⟨h0, ht, Iff.trans ?_ period, period⟩
  constructor
  · intro h
    have mem (i : ℕ) : (Rθ * R0) ^ i ∈ Set.range (fun n : ℕ => (Rθ * R0) ^ n) :=
      Set.mem_range_self i
    obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := fun i : ℕ => (Rθ * R0) ^ i) mem h
    have hu : IsUnit (Rθ * R0) :=
      (show IsUnit Rθ from ⟨⟨Rθ, Rθ, ht, ht⟩, rfl⟩).mul
        (show IsUnit R0 from ⟨⟨R0, R0, h0, h0⟩, rfl⟩)
    refine ⟨n - m, Nat.sub_pos_of_lt hmn, (hu.pow m).mul_left_cancel ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hmn.le, mul_one]
    exact he.symm
  · intro h
    exact (isOfFinOrder_iff_pow_eq_one.mpr h).finite_powers
