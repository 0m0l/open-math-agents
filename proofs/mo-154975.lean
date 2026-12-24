import OMAStatements.S_mo_154975

open OMA.S_mo_154975
open scoped Matrix

namespace OMA.P_mo_154975

def mat (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.mk q.re q.imI, Complex.mk q.imJ q.imK;
     Complex.mk (-q.imJ) q.imK, Complex.mk q.re (-q.imI)]

theorem mat_mul (p q : Quaternion ℝ) : mat (p * q) = mat p * mat q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem mat_det (q : Quaternion ℝ) (hq : q.normSq = 1) : (mat q).det = 1 := by
  rw [Quaternion.normSq_def'] at hq
  apply Complex.ext <;>
    simp [mat, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> nlinarith only [hq]

theorem mat_unitary (q : Quaternion ℝ) (hq : q.normSq = 1) :
    (mat q)ᴴ * mat q = 1 := by
  rw [Quaternion.normSq_def'] at hq
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;> nlinarith only [hq]

def toSU (q : UnitQuaternions) : SU2 :=
  ⟨⟨mat q.1, mat_det q.1 q.2⟩, mat_unitary q.1 q.2⟩

theorem toSU_injective : Function.Injective toSU := by
  intro p q h
  have hmat : mat p.1 = mat q.1 := congrArg (fun x : SU2 => x.1.1) h
  have h00 : Complex.mk p.1.re p.1.imI = Complex.mk q.1.re q.1.imI :=
    congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) hmat
  have h01 : Complex.mk p.1.imJ p.1.imK = Complex.mk q.1.imJ q.1.imK :=
    congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) hmat
  exact Subtype.ext (Quaternion.ext p.1 q.1 (congrArg Complex.re h00) (congrArg Complex.im h00)
    (congrArg Complex.re h01) (congrArg Complex.im h01))

theorem toSU_surjective : Function.Surjective toSU := by
  intro A
  let M := A.1.1
  have hu : Mᴴ * M = 1 := A.2
  have hi : M * (A.1⁻¹).1 = 1 := by
    change A.1.1 * (A.1⁻¹).1 = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hstar : Mᴴ = (A.1⁻¹).1 := by
    calc
      Mᴴ = Mᴴ * (M * (A.1⁻¹).1) := by rw [hi, Matrix.mul_one]
      _ = (A.1⁻¹).1 := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl A.1] at hstar
  have hd : star (M 0 0) = M 1 1 :=
    congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) hstar
  have hc : star (M 0 1) = -M 1 0 :=
    congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 0) hstar
  have hc' : -star (M 0 1) = M 1 0 := by rw [hc, neg_neg]
  let q : Quaternion ℝ := ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩
  have hm : mat q = M := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact Complex.eta _
    · exact Complex.eta _
    · change mat q 1 0 = M 1 0
      rw [← hc']
      apply Complex.ext <;> simp [mat, q, Complex.star_def]
    · change mat q 1 1 = M 1 1
      rw [← hd]
      apply Complex.ext <;> simp [mat, q, Complex.star_def]
  have hdet : (mat q).det = 1 := hm.symm ▸ A.1.2
  have hq : q.normSq = 1 := by
    have hr := congrArg Complex.re hdet
    simp [mat, Matrix.det_fin_two, Complex.mul_re] at hr
    rw [Quaternion.normSq_def']
    nlinarith only [hr]
  exact ⟨⟨q, hq⟩, Subtype.ext (Subtype.ext hm)⟩

end OMA.P_mo_154975

open OMA.P_mo_154975

theorem OMA.solution : type_of% @OMA.S_mo_154975.main := by
  exact ⟨{ Equiv.ofBijective toSU ⟨toSU_injective, toSU_surjective⟩ with
           map_mul' := fun p q => Subtype.ext (Subtype.ext (mat_mul p.1 q.1)) }⟩
