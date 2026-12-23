import OMAStatements.S_mo_483813
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_483813.main := by
  intro p
  let H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℤ) :=
    { carrier := {g | p ∣ g.1 2 0 ∧ p ∣ g.1 2 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ => by
        constructor
        · change p ∣ (a.1 * b.1) 2 0
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha0 _) (dvd_mul_of_dvd_left ha1 _))
            (dvd_mul_of_dvd_right hb0 _)
        · change p ∣ (a.1 * b.1) 2 1
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha0 _) (dvd_mul_of_dvd_left ha1 _))
            (dvd_mul_of_dvd_right hb1 _)
      inv_mem' := fun {g} ⟨hg0, hg1⟩ => by
        set A : Matrix (Fin 3) (Fin 3) ℤ := g.1
        set B : Matrix (Fin 3) (Fin 3) ℤ := g⁻¹.1
        have hBA : B * A = 1 := g.inv_mul
        have hdet : B.det * A.det = 1 := by
          rw [← Matrix.det_mul, hBA, Matrix.det_one]
        have hB : B = B.det • A.adjugate := by
          calc
            B = B * (1 : Matrix (Fin 3) (Fin 3) ℤ) := (Matrix.mul_one B).symm
            _ = B * ((B.det * A.det) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) := by rw [hdet, one_smul]
            _ = B.det • (B * (A.det • (1 : Matrix (Fin 3) (Fin 3) ℤ))) := by
                  rw [mul_smul, Matrix.mul_smul]
            _ = B.det • (B * (A * A.adjugate)) := by rw [Matrix.mul_adjugate]
            _ = B.det • ((B * A) * A.adjugate) := by rw [Matrix.mul_assoc]
            _ = B.det • A.adjugate := by rw [hBA, Matrix.one_mul]
        have hadj20 : A.adjugate 2 0 = A 1 0 * A 2 1 - A 1 1 * A 2 0 := by
          rw [Matrix.adjugate_apply, Matrix.det_fin_three]
          simp [Matrix.updateRow_apply]
        have hadj21 : A.adjugate 2 1 = A 0 1 * A 2 0 - A 0 0 * A 2 1 := by
          rw [Matrix.adjugate_apply, Matrix.det_fin_three]
          simp [Matrix.updateRow_apply]
          ring
        change p ∣ B 2 0 ∧ p ∣ B 2 1
        rw [hB, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hadj20, hadj21]
        exact ⟨dvd_mul_of_dvd_right
            (dvd_sub (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg0 _)) _,
          dvd_mul_of_dvd_right
            (dvd_sub (dvd_mul_of_dvd_right hg0 _) (dvd_mul_of_dvd_right hg1 _)) _⟩ }
  exact ⟨H, fun _ => Iff.rfl⟩
