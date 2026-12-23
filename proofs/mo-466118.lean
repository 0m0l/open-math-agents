import OMAStatements.S_mo_466118
import Mathlib
namespace OMA.P_mo_466118
open OMA.S_mo_466118

lemma diff {K : Type} [Field K] (C : CubicalSet) (v : C.Cell 0 → K) :
    ∀ (n : Nat) (i : Fin (n + 1)) (c : C.Cell (n + 1)),
      vassExt C v n (C.face n i true c) - vassExt C v n (C.face n i false c) =
        vassExt C v (n + 1) c := by
  intro n
  induction n with
  | zero =>
    intro i c
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by omega
    rfl
  | succ m ih =>
    intro i c
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => rfl
    | succ j =>
      have hc : ∀ ε δ : Bool, C.face m ⟨0, by omega⟩ ε (C.face (m + 1) ⟨j + 1, hi⟩ δ c) =
          C.face m ⟨j, by omega⟩ δ (C.face (m + 1) ⟨0, by omega⟩ ε c) := by
        intro ε δ
        rw [C.face_comm m 0 (j + 1) (by omega) hi (by omega)]
        rfl
      have e : ∀ x, vassExt C v (m + 1) x =
          vassExt C v m (C.face m ⟨0, by omega⟩ true x) -
            vassExt C v m (C.face m ⟨0, by omega⟩ false x) := fun x => rfl
      rw [show vassExt C v (m + 1 + 1) c =
          vassExt C v (m + 1) (C.face (m + 1) ⟨0, by omega⟩ true c) -
            vassExt C v (m + 1) (C.face (m + 1) ⟨0, by omega⟩ false c) from rfl]
      rw [← ih ⟨j, by omega⟩ (C.face (m + 1) ⟨0, by omega⟩ true c),
        ← ih ⟨j, by omega⟩ (C.face (m + 1) ⟨0, by omega⟩ false c)]
      rw [e, e, hc true true, hc false true, hc true false, hc false false]
      ring

lemma iter {K : Type} [Field K] [CharZero K] (C : CubicalSet) (v : C.Cell 0 → K) :
    ∀ n, iterateDual C v n = vassExt C v n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext c
    show resolvingDual C (iterateDual C v n) c = _
    rw [ih]
    unfold resolvingDual
    simp_rw [diff C v n]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((n + 1 : Nat) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp

end OMA.P_mo_466118

open OMA.S_mo_466118 in
/-- By face commutation every crossing difference of the skein extension equals the next-level
skein extension, so the average equals it too; the iff's follow. -/
theorem OMA.solution : type_of% @OMA.S_mo_466118.main := by
  intro K _ _ C v n
  have h := OMA.P_mo_466118.iter C v
  refine ⟨h n, ?_, ?_⟩
  · rw [h (n + 1)]; rfl
  · rw [h n]
    constructor
    · intro hf c i
      rw [← sub_eq_zero, OMA.P_mo_466118.diff C v n i c]
      exact hf c
    · intro hd c
      rw [← OMA.P_mo_466118.diff C v n 0 c, sub_eq_zero]
      exact hd c 0
