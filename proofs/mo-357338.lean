import OMAStatements.S_mo_357338
import Mathlib

lemma A (e o t : ℤ) (n : ℕ) (a : 2 ∣ e) (b : ¬ 2 ∣ o) (h : e * o = t ^ n) : 2 ^ n ∣ e :=
  (Int.prime_two.coprime_iff_not_dvd.2 b).pow_left.dvd_of_dvd_mul_right (h ▸ pow_dvd_pow_of_dvd (Int.prime_two.dvd_of_dvd_pow (h ▸ a.mul_right o)) n)

theorem OMA.solution : type_of% @OMA.S_mo_357338.main := by
  intro x y t n _ k h
  have := k.isUnit_of_dvd' (x := 2)
  have p := @Int.prime_two
  by_cases hx : 2 ∣ x <;> by_cases hy : 2 ∣ y
  · simp_all [Int.isUnit_iff]
  · exact .inl ⟨A x (y*(x+y)) t n hx (by simp [p.dvd_mul]; omega) (by rw [← h]; ring), by omega⟩
  · exact .inr (.inl ⟨A y (x*(x+y)) t n hy (by simp [p.dvd_mul]; omega) (by rw [← h]; ring), by omega⟩)
  · exact .inr (.inr ⟨A (x+y) (x*y) t n (by omega) (by simp [p.dvd_mul]; omega) (by rw [← h]; ring), by omega⟩)
