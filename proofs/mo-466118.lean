import OMAStatements.S_mo_466118
import Mathlib.Tactic.Abel

open OMA.S_mo_466118

namespace OMA.P_mo_466118

theorem face_diff {K : Type} [Field K] (C : CubicalSet) (v : C.Cell 0 → K)
    (n : Nat) (c : C.Cell (n + 1)) (i : Fin (n + 1)) :
    vassExt C v n (C.face n i true c) - vassExt C v n (C.face n i false c) =
      vassExt C v (n + 1) c := by
  induction n with
  | zero =>
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := by
        apply Fin.ext
        omega
      rw [hi] <;> rfl
  | succ n ih =>
      by_cases h : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext h
        rw [hi] <;> rfl
      · have hi : 0 < i.val := Nat.pos_of_ne_zero h
        let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
        let z : Fin (n + 2) := ⟨0, Nat.zero_lt_succ (n + 1)⟩
        have comm (ε δ : Bool) :
            C.face n ⟨0, Nat.zero_lt_succ n⟩ ε (C.face (n + 1) i δ c) =
              C.face n j δ (C.face (n + 1) z ε c) :=
          C.face_comm n 0 i.val (Nat.zero_lt_succ n) i.isLt hi ε δ c
        calc
          _ =
              (vassExt C v n (C.face n j true (C.face (n + 1) z true c)) -
                vassExt C v n (C.face n j false (C.face (n + 1) z true c))) -
              (vassExt C v n (C.face n j true (C.face (n + 1) z false c)) -
                vassExt C v n (C.face n j false (C.face (n + 1) z false c))) := by
                  change
                    (vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ true (C.face (n + 1) i true c)) -
                      vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ false (C.face (n + 1) i true c))) -
                    (vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ true (C.face (n + 1) i false c)) -
                      vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ false (C.face (n + 1) i false c))) = _
                  rw [comm true true, comm false true, comm true false, comm false false]
                  abel
          _ = _ := by rw [ih _ j, ih _ j] <;> rfl

theorem iterate_eq {K : Type} [Field K] [CharZero K] (C : CubicalSet)
    (v : C.Cell 0 → K) (n : Nat) : iterateDual C v n = vassExt C v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext c
      rw [iterateDual, ih, resolvingDual]
      simp only [face_diff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : ((n + 1 : Nat) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [mul_comm, mul_div_cancel_right₀ _ h]

end OMA.P_mo_466118

open OMA.P_mo_466118

theorem OMA.solution : type_of% @OMA.S_mo_466118.main := by
  intro K _ _ C v n
  refine ⟨iterate_eq C v n, ?_, ?_⟩
  · rw [iterate_eq C v (n + 1)]
    rfl
  · rw [iterate_eq C v n]
    constructor
    · intro h c i
      exact sub_eq_zero.mp ((face_diff C v n c i).trans (h c))
    · intro h c
      let i : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
      exact (face_diff C v n c i).symm.trans (sub_eq_zero.mpr (h c i))
