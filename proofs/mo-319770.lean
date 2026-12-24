import OMAStatements.S_mo_319770

namespace OMAConjugation

open Matrix

private def conjSU {n : ℕ} (A : specialUnitaryGroup (Fin n) ℂ) :
    specialUnitaryGroup (Fin n) ℂ := by
  let f := starRingEnd ℂ
  refine ⟨A.val.map f, mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · have h := mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp A.property).1
    have hs : star (A.val.map f) = (star A.val).map f := by
      ext i j
      rfl
    apply mem_unitaryGroup_iff.mpr
    rw [hs, ← Matrix.map_mul (f := f), h, Matrix.map_one f (map_zero f) (map_one f)]
  · change (f.mapMatrix A.val).det = 1
    rw [← RingHom.map_det, (mem_specialUnitaryGroup_iff.mp A.property).2, map_one]

private theorem conjSU_involutive (n : ℕ) : Function.Involutive (@conjSU n) := by
  intro A
  apply Subtype.ext
  ext i j
  exact star_star (A.val i j)

private def Jmat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private def J : specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨Jmat, mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Jmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply]
  · norm_num [Jmat, Matrix.det_fin_two]

private theorem inner_eq (A : specialUnitaryGroup (Fin 2) ℂ) :
    (J * A * J⁻¹).val = A.val.map (starRingEnd ℂ) := by
  have hd := (mem_specialUnitaryGroup_iff.mp A.property).2
  have hu := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp A.property).1
  have ha : A.val * A.val.adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
  have hs : star A.val = A.val.adjugate := calc
    star A.val = star A.val * (A.val * A.val.adjugate) := by rw [ha, mul_one]
    _ = A.val.adjugate := by rw [← mul_assoc, hu, one_mul]
  have hmap : A.val.map (starRingEnd ℂ) = A.val.adjugateᵀ := by
    rw [← hs]
    ext i j
    rfl
  change Jmat * A.val * star Jmat = _
  rw [hmap, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jmat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply]

end OMAConjugation

theorem OMA.solution : type_of% @OMA.S_mo_319770.main := by
  constructor
  · intro n
    refine ⟨{ toFun := OMAConjugation.conjSU
              invFun := OMAConjugation.conjSU
              left_inv := OMAConjugation.conjSU_involutive n
              right_inv := OMAConjugation.conjSU_involutive n
              map_mul' := ?_ }, fun _ => rfl, OMAConjugation.conjSU_involutive n⟩
    intro A B
    apply Subtype.ext
    exact Matrix.map_mul (f := starRingEnd ℂ)
  · exact ⟨OMAConjugation.J, OMAConjugation.inner_eq⟩
