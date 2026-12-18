import OMAStatements.S_mo_506519
import Mathlib

open OMA.S_mo_506519

theorem OMA.solution : type_of% @OMA.S_mo_506519.main := by
  intro k A _ _ _
  constructor
  · refine ⟨{
      toFun := fun D => ⟨{
        toFun := fun a => { fst := a, snd := D a }
        map_one' := by
          apply TrivSqZeroExt.ext
          · rfl
          · exact D.map_one_eq_zero
        map_mul' := by
          intro a b
          apply TrivSqZeroExt.ext
          · rfl
          · change D (a * b) = a * D b + D a * b
            simpa [mul_comm] using D.leibniz a b
        map_zero' := by
          apply TrivSqZeroExt.ext
          · rfl
          · exact D.map_zero
        map_add' := by
          intro a b
          apply TrivSqZeroExt.ext
          · rfl
          · exact D.map_add a b
        commutes' := by
          intro r
          apply TrivSqZeroExt.ext
          · rfl
          · change D ((algebraMap k A) r) = 0
            have hr : r • (1 : A) = (algebraMap k A) r := by
              rw [Algebra.smul_def, mul_one]
            rw [← hr, D.map_smul, D.map_one_eq_zero, smul_zero]
      }, fun _ => rfl⟩
      invFun := fun s => {
        toLinearMap := {
          toFun := fun a => (s.1 a).snd
          map_add' := by
            intro a b
            simpa using congrArg TrivSqZeroExt.snd (s.1.map_add a b)
          map_smul' := by
            intro r a
            simpa using congrArg TrivSqZeroExt.snd (s.1.map_smul r a)
        }
        leibniz' := by
          intro a b
          have h := congrArg TrivSqZeroExt.snd (s.1.map_mul a b)
          simpa [s.2 a, s.2 b, mul_comm] using h
        map_one_eq_zero' := by
          simpa using congrArg TrivSqZeroExt.snd s.1.map_one
      }
      left_inv := by
        intro D
        apply Derivation.ext
        intro a
        rfl
      right_inv := by
        intro s
        apply Subtype.ext
        apply AlgHom.ext
        intro a
        apply TrivSqZeroExt.ext
        · exact (s.2 a).symm
        · rfl
    }⟩
  · intro p
    refine ⟨{
      toFun := fun D => ⟨{
        toFun := fun a => { fst := p a, snd := D.toFun a }
        map_one' := by
          have h : D.toFun 1 = D.toFun 1 + D.toFun 1 := by
            simpa using D.leibniz' (1 : A) 1
          have h1 : D.toFun 1 = 0 := by
            have h0 : (0 : k) = D.toFun 1 :=
              add_left_cancel (a := D.toFun (1 : A)) (by simpa using h)
            exact h0.symm
          apply TrivSqZeroExt.ext
          · exact p.map_one
          · exact h1
        map_mul' := by
          intro a b
          apply TrivSqZeroExt.ext
          · exact p.map_mul a b
          · change D.toFun (a * b) = p a * D.toFun b + D.toFun a * p b
            simpa [mul_comm] using D.leibniz' a b
        map_zero' := by
          have h0 : D.toFun (0 : A) = 0 := by
            simpa using D.map_smul' (0 : k) (0 : A)
          apply TrivSqZeroExt.ext
          · exact p.map_zero
          · exact h0
        map_add' := by
          intro a b
          apply TrivSqZeroExt.ext
          · exact p.map_add a b
          · exact D.map_add' a b
        commutes' := by
          intro r
          have h : D.toFun 1 = D.toFun 1 + D.toFun 1 := by
            simpa using D.leibniz' (1 : A) 1
          have h1 : D.toFun 1 = 0 := by
            have h0 : (0 : k) = D.toFun 1 :=
              add_left_cancel (a := D.toFun (1 : A)) (by simpa using h)
            exact h0.symm
          have hr := D.map_smul' r (1 : A)
          have he : r • (1 : A) = algebraMap k A r := by
            rw [Algebra.smul_def, mul_one]
          rw [he] at hr
          have hr0 : D.toFun (algebraMap k A r) = 0 := by
            simpa [h1] using hr
          apply TrivSqZeroExt.ext
          · exact p.commutes r
          · exact hr0
      }, fun _ => rfl⟩
      invFun := fun s => {
        toFun := fun a => (s.1 a).snd
        map_add' := by
          intro a b
          simpa using congrArg TrivSqZeroExt.snd (s.1.map_add a b)
        map_smul' := by
          intro r a
          simpa [smul_eq_mul] using congrArg TrivSqZeroExt.snd (s.1.map_smul r a)
        leibniz' := by
          intro a b
          have h := congrArg TrivSqZeroExt.snd (s.1.map_mul a b)
          simpa [s.2 a, s.2 b, mul_comm] using h
      }
      left_inv := by
        intro D
        cases D
        rfl
      right_inv := by
        intro s
        apply Subtype.ext
        apply AlgHom.ext
        intro a
        apply TrivSqZeroExt.ext
        · exact (s.2 a).symm
        · rfl
    }⟩
