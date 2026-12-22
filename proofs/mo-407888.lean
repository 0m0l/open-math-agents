import OMAStatements.S_mo_407888
import Mathlib

-- MathOverflow 407888. With ζ = ζ_9 we have ζ⁹ = 1 and conj ζ = ζ⁻¹ = ζ⁸, so every entry is a
-- power of ζ; a = diag(1, ζ³, ζ⁶), c = diag(ζ, ζ, ζ⁷), and the inverses are a², b², c⁸. Each
-- claim is then a 3×3 matrix identity checked entry by entry, reducing exponents mod 9.

namespace OMA.Proof_mo_407888

open Complex Matrix OMA.S_mo_407888

lemma hz9 : ζ9 ^ 9 = 1 := by
  have h := (Complex.isPrimitiveRoot_exp 9 (by norm_num)).pow_eq_one
  simpa [ζ9] using h

lemma red (k : ℕ) : ζ9 ^ (k + 9) = ζ9 ^ k := by rw [pow_add, hz9, mul_one]

lemma z18 : ζ9 ^ 18 = 1 := by rw [show 18 = 9 * 2 from rfl, pow_mul, hz9, one_pow]

lemma z24 : ζ9 ^ 24 = ζ9 ^ 6 := by rw [show 24 = 6 + 9 + 9 from rfl, red, red]

lemma hinv : ζ9⁻¹ = ζ9 ^ 8 := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← pow_succ, hz9]

lemma hstar : star ζ9 = ζ9 ^ 8 := by
  rw [← hinv]
  unfold ζ9
  rw [← Complex.exp_neg]
  have : star (Complex.exp (2 * Real.pi * I / 9)) = Complex.exp (star (2 * Real.pi * I / 9)) :=
    (Complex.exp_conj _).symm
  rw [this]
  congr 1
  simp [Complex.conj_ofReal]
  ring

lemma hconj : (starRingEnd ℂ) ζ9 = ζ9 ^ 8 := hstar

lemma ha : a = !![1, 0, 0; 0, ζ9 ^ 3, 0; 0, 0, ζ9 ^ 6] := by
  simp only [a, ζ3, ← pow_mul]

lemma hc : c = !![ζ9, 0, 0; 0, ζ9, 0; 0, 0, ζ9 ^ 7] := by
  simp only [c, hinv, ← pow_mul]
  rw [show 8 * 2 = 7 + 9 from rfl, red]

lemma ainv : a⁻¹ = !![1, 0, 0; 0, ζ9 ^ 6, 0; 0, 0, ζ9 ^ 3] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [ha]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, ← pow_add, hz9] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])

lemma binv : b⁻¹ = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b, Matrix.mul_apply, Fin.sum_univ_three]

lemma cinv : c⁻¹ = !![ζ9 ^ 8, 0, 0; 0, ζ9 ^ 8, 0; 0, 0, ζ9 ^ 2] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, ← pow_add, hz9] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])

theorem main_proof :
    a ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧ b ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
      c ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
      a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ c ^ 9 = 1 ∧ a * c = c * a ∧
      a * b * a⁻¹ * b⁻¹ = c⁻¹ ^ 3 ∧ b * c * b⁻¹ * c⁻¹ = a⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, ha]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, star_pow, hstar,
          ← pow_mul, ← pow_add, hz9, red, hconj] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])
    · simp [Matrix.det_fin_three, ← pow_add, hz9, red, hconj] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [b, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · simp [b, Matrix.det_fin_three]
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, hc]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, star_pow, hstar,
          ← pow_mul, ← pow_add, hz9, red, hconj] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])
    · simp [Matrix.det_fin_three, ← pow_add, hz9, red, hconj] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])
  · rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, ← pow_add, hz9, red, hconj] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [b, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [hc]
    have hd : !![ζ9, 0, 0; 0, ζ9, 0; 0, 0, ζ9 ^ 7] = Matrix.diagonal ![ζ9, ζ9, ζ9 ^ 7] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hd, Matrix.diagonal_pow, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp [← pow_mul, hz9, red, hconj] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])
  · rw [ha, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  · rw [ainv, binv, cinv, ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, ← pow_add, hz9, red, hconj] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])
  · rw [ainv, binv, cinv, hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, Matrix.mul_apply, Fin.sum_univ_three, ← pow_add, hz9, red, hconj] <;> (try ring_nf) <;> (try simp [hz9, z18, z24])

end OMA.Proof_mo_407888

open OMA.Proof_mo_407888 in
theorem OMA.solution : type_of% @OMA.S_mo_407888.main := main_proof
