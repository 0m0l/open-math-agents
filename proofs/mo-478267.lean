import OMAStatements.S_mo_478267
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_478267

theorem OMA.solution : type_of% @OMA.S_mo_478267.main := by
  intro K _ h2 n
  have orth (A B : Matrix (Fin n) (Fin n) K) (ha : isSkewSymm A) (hb : isSymm B) :
      frobPairing A B = 0 := by
    have e : frobPairing A B = frobPairing A.transpose B.transpose := by
      unfold frobPairing
      rw [Finset.sum_comm]
      rfl
    unfold isSkewSymm at ha
    unfold isSymm at hb
    rw [ha, hb] at e
    have f : frobPairing A B = -frobPairing A B := by
      simpa [frobPairing, Finset.sum_neg_distrib] using e
    apply (mul_eq_zero.mp _).resolve_left h2
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp f
  have entry (i j : Fin n) (M : Matrix (Fin n) (Fin n) K) :
      frobPairing (Matrix.single i j 1) M = M i j := by
    simp [frobPairing, Matrix.single_apply, ite_and]
  refine ⟨fun B => ⟨fun hb A ha => orth A B ha hb, ?_⟩,
    fun A => ⟨fun ha B hb => orth A B ha hb, ?_⟩, ?_⟩
  · intro h
    unfold isSymm
    ext i j
    have e := h (Matrix.single j i 1 - Matrix.single i j 1) (by
      simp [isSkewSymm, Matrix.transpose_single])
    change B j i = B i j
    rw [← sub_eq_zero, ← entry j i B, ← entry i j B]
    simpa [frobPairing, sub_mul, Finset.sum_sub_distrib] using e
  · intro h
    unfold isSkewSymm
    ext i j
    have e := h (Matrix.single j i 1 + Matrix.single i j 1) (by
      simp [isSymm, Matrix.transpose_single, add_comm])
    change A j i = -A i j
    rw [eq_neg_iff_add_eq_zero, ← entry j i A, ← entry i j A]
    simpa [frobPairing, mul_add, Finset.sum_add_distrib, mul_comm] using e
  · intro M
    refine ⟨(Matrix.of fun i j => (M i j - M j i) / 2,
      Matrix.of fun i j => (M i j + M j i) / 2), ⟨?_, ?_, ?_⟩, ?_⟩
    · unfold isSkewSymm
      ext i j
      simp [← neg_div, neg_sub]
    · unfold isSymm
      ext i j
      simp [add_comm]
    · ext i j
      simp only [Matrix.add_apply, Matrix.of_apply]
      field_simp
      ring
    · rintro ⟨A, B⟩ ⟨ha, hb, rfl⟩
      change A.transpose = -A at ha
      change B.transpose = B at hb
      apply Prod.ext <;> ext i j
      all_goals
        have a : A j i = -A i j := congrArg (fun X => X i j) ha
        have b : B j i = B i j := congrArg (fun X => X i j) hb
        simp only [Matrix.of_apply, Matrix.add_apply, a, b]
        rw [eq_div_iff h2]
        ring
