import OMAStatements.S_mo_359178

open OMA.S_mo_359178 Polynomial

private theorem nilpotent_coordinate (n : ℕ) : (q n X)^n = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem lift_coordinate (z : J 3) (f : ℂ[X]) (h : red z = q 2 f) :
    ∃ a : J 3, z = q 3 f + (q 3 X)^2 * a := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  change q 2 g = q 2 f at h
  have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem g f).mp h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨q 3 a, ?_⟩
  have he := congrArg (q 3) ha
  simp only [map_sub, map_mul, map_pow] at he
  exact eq_add_of_sub_eq' he

private theorem coefficient_nonzero : (6 : J 3) * (q 3 X)^2 ≠ 0 := by
  intro h
  have hC6 : Polynomial.C (6 : ℂ) = (6 : ℂ[X]) := map_natCast Polynomial.C 6
  have hq : q 3 (Polynomial.C 6 * X^2) = 0 := by
    rw [hC6, map_mul, map_pow, map_ofNat]
    exact h
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have he := congrArg (fun g : ℂ[X] => g.coeff 2) hf
  have hr : (X^3 * f).coeff 2 = 0 := by
    rw [mul_comm, coeff_mul_X_pow']
    norm_num
  change (Polynomial.C (6 : ℂ) * X^2).coeff 2 = (X^3 * f).coeff 2 at he
  rw [hr] at he
  norm_num [coeff_C_mul_X_pow] at he

theorem OMA.solution : type_of% @OMA.S_mo_359178.main := by
  let e := q 2 X
  have he : e^2 = 0 := nilpotent_coordinate 2
  let A : Mat (J 2) := !![0,0,0; 1,0,0; 0,e,0]
  let B : Mat (J 2) := !![0,0,0; 0,0,e; 1,0,0]
  refine ⟨A, B, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> rfl
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A,B, Matrix.mul_apply, Fin.sum_univ_succ, ← sq, he]
    · intro u v k
      have square : (u • A + v • B)^2 = !![0,0,0; v^2*e,0,0; u^2*e,0,0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pow_succ, A, B, Matrix.mul_apply, Fin.sum_univ_succ] <;>
          (ring_nf <;> simp [he])
      fin_cases k
      · simp [A, B, Matrix.trace, Fin.sum_univ_succ]
      · simp [square, Matrix.trace, Fin.sum_univ_succ]
      · change Matrix.trace ((u • A + v • B)^2 * (u • A + v • B)) = 0
        rw [square]
        simp [A,B, Matrix.trace, Fin.sum_univ_succ]
  · rintro ⟨C,D,⟨hc,hd,hcd,ht⟩,hC,hD⟩
    let x := q 3 X
    have hx : x^3 = 0 := nilpotent_coordinate 3
    have x4 : x^4 = 0 := by rw [pow_succ, hx, zero_mul]
    have hc' (i j : Fin 3) : red (C i j) = A i j := congrArg (fun M : Mat (J 2) => M i j) hC
    have hd' (i j : Fin 3) : red (D i j) = B i j := congrArg (fun M : Mat (J 2) => M i j) hD
    have zeroLift (z : J 3) (hz : red z = 0) : ∃ a, z = x^2*a := by
      obtain ⟨a, ha⟩ := lift_coordinate z 0 (by simpa using hz)
      exact ⟨a, by simpa [x] using ha⟩
    have xLift (z : J 3) (hz : red z = e) : ∃ a, z = x + x^2*a :=
      lift_coordinate z X hz
    obtain ⟨c11,hc11⟩ := zeroLift (C 1 1) (hc' 1 1)
    obtain ⟨c12,hc12⟩ := zeroLift (C 1 2) (hc' 1 2)
    obtain ⟨c21,hc21⟩ := xLift (C 2 1) (hc' 2 1)
    obtain ⟨c22,hc22⟩ := zeroLift (C 2 2) (hc' 2 2)
    obtain ⟨d11,hd11⟩ := zeroLift (D 1 1) (hd' 1 1)
    obtain ⟨d12,hd12⟩ := xLift (D 1 2) (hd' 1 2)
    obtain ⟨d21,hd21⟩ := zeroLift (D 2 1) (hd' 2 1)
    obtain ⟨d22,hd22⟩ := zeroLift (D 2 2) (hd' 2 2)
    have h₁ := congrArg (fun M : Mat (J 3) => M 1 1) hcd
    have h₂ := congrArg (fun M : Mat (J 3) => M 2 2) hcd
    have h₃ := ht 1 1 1
    have h₄ := ht 1 0 1
    have h₅ := ht 0 1 1
    norm_num [pow_succ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, hc, hd,
      hc11,hc12,hc21,hc22,hd11,hd12,hd21,hd22] at h₁ h₂ h₃ h₄ h₅
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 1 by decide, if_false, zero_add, add_zero, one_mul, mul_one]
      at h₁ h₂ h₃ h₄ h₅
    apply coefficient_nonzero
    change 6 * x^2 = 0
    linear_combination (norm := (ring_nf; simp [hx, x4])) h₃ - h₄ - h₅ - 2*h₁ + 2*h₂
