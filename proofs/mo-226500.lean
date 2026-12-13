import OMAStatements.S_mo_226500
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226500.main) := by
  rintro ⟨q, h⟩
  set A : Fin 4 → ℝ := fun _ => 1 with hA
  set E : Fin 4 → ℝ := Pi.single 0 1 with hE
  have hA2 : q A ^ 2 = 24 := by
    have := h (fun _ => 1); simpa [Fin.prod_univ_four] using this
  have hE2 : q E ^ 2 = 0 := by
    have := h (Pi.single 0 1)
    have e : (fun i => ((Pi.single 0 1 : Fin 4 → ℤ) i : ℝ)) = E := by
      funext i; fin_cases i <;> simp [hE]
    rw [e] at this; rw [this]; simp [hA, hE, Fin.prod_univ_four]
  have hm2 : q (A - E) ^ 2 = 0 := by
    have := h ![0, 1, 1, 1]
    have e : (fun i => ((![0, 1, 1, 1] : Fin 4 → ℤ) i : ℝ)) = A - E := by
      funext i; fin_cases i <;> simp [hA, hE]
    rw [e] at this; rw [this]; simp [hA, hE, Fin.prod_univ_four]
  have hp2 : q (A + E) ^ 2 = 48 := by
    have := h ![2, 1, 1, 1]
    have e : (fun i => ((![2, 1, 1, 1] : Fin 4 → ℤ) i : ℝ)) = A + E := by
      funext i; fin_cases i <;> simp [hA, hE] <;> norm_num
    rw [e] at this; rw [this]; simp [hA, hE, Fin.prod_univ_four]; norm_num
  have hEz : q E = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hE2
  have hmz : q (A - E) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hm2
  have p1 : QuadraticMap.polar q A E = q (A + E) - q A - q E := rfl
  have p2 : QuadraticMap.polar q A (-E) = q (A + -E) - q A - q (-E) := rfl
  rw [QuadraticMap.polar_neg_right, QuadraticMap.map_neg, ← sub_eq_add_neg] at p2
  have : q (A + E) = 2 * q A := by linarith
  rw [this] at hp2
  nlinarith
