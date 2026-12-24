import OMAStatements.S_mo_301750

open OMA.S_mo_301750

namespace OMA.P_mo_301750

lemma deriv_rotate (f : ℂ → ℂ) (a t : ℂ) :
    HasDerivAt (fun z => f z * Complex.I) (a * Complex.I) t ↔ HasDerivAt f a t := by
  constructor
  · intro h
    simpa [mul_assoc, Complex.I_mul_I] using h.mul_const (-Complex.I)
  · intro h
    exact h.mul_const Complex.I

lemma acceleration_rotate {n : ℕ} (q v : Fin n → ℂ)
    (c d : ℂ → ℂ) (hd : ∀ x, d (x * Complex.I) = c x) (i : Fin n) :
    acceleration Complex.sinh d (fun j => q j * Complex.I) (fun j => v j * Complex.I) i =
      acceleration Complex.sin c q v i * Complex.I := by
  unfold acceleration
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub_right_distrib, Complex.sinh_mul_I, hd]
  calc
    _ = (v i * v j * (2 * c (q i - q j)) * Complex.I) * Complex.I /
        (Complex.sin (q i - q j) * Complex.I) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [mul_div_mul_right _ _ Complex.I_ne_zero]
      simp only [div_eq_mul_inv]
      ring

end OMA.P_mo_301750

open OMA.P_mo_301750

theorem OMA.solution : type_of% @OMA.S_mo_301750.main := by
  intro n q v t b
  have hd (x : ℂ) :
      (if b then Complex.cosh else fun _ => 1) (x * Complex.I) =
        (if b then Complex.cos else fun _ => 1) x := by
    cases b
    · rfl
    · exact Complex.cosh_mul_I x
  simp only [solvesAt, ← mul_sub_right_distrib, Complex.sinh_mul_I,
    mul_ne_zero_iff_right Complex.I_ne_zero, acceleration_rotate _ _ _ _ hd, deriv_rotate]
