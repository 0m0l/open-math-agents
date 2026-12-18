import OMAStatements.S_mo_34766
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod

theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  intro G _
  constructor
  · constructor
    · intro hcomm
      refine ⟨{
        toFun := fun p => p.1 * p.2
        map_one' := mul_one 1
        map_mul' := fun p q => by
          show (p.1 * q.1) * (p.2 * q.2) = (p.1 * p.2) * (q.1 * q.2)
          rw [mul_assoc, ← mul_assoc q.1, hcomm q.1 p.2, mul_assoc p.2, ← mul_assoc]
      }, fun _ => rfl⟩
    · rintro ⟨m, hm⟩ x y
      have h := m.map_mul (1, x) (y, 1)
      simpa [hm] using h.symm
  · constructor
    · intro hcomm
      refine ⟨{
        toFun := fun x => x⁻¹
        map_one' := inv_one
        map_mul' := fun x y => by rw [mul_inv_rev, hcomm]
      }, fun _ => rfl⟩
    · rintro ⟨i, hi⟩ x y
      have h := i.map_mul x⁻¹ y⁻¹
      simp only [hi, mul_inv_rev, inv_inv] at h
      exact h.symm
