import OMAStatements.S_mo_322474
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_322474

universe u v

theorem cr2_left_eq {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N] (T : M → N)
    (x y z : M) : cr2 T (x + y) z - cr2 T x z - cr2 T y z = cr3 T x y z := by
  unfold cr2 cr3
  rw [add_right_comm x y z]
  abel

theorem cr2_right_eq {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N] (T : M → N)
    (x y z : M) : cr2 T x (y + z) - cr2 T x y - cr2 T x z = cr3 T x y z := by
  unfold cr2 cr3
  rw [← add_assoc]
  abel

theorem cr2_nsmul {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N] (T : M → N)
    (h0 : T 0 = 0) (h : ∀ x y z : M, cr3 T x y z = 0) (x y : M) (n : ℕ) :
    cr2 T (n • x) y = n • cr2 T x y := by
  induction n with
  | zero => simp [cr2, h0]
  | succ m ih =>
    have := cr2_left_eq T (m • x) x y
    rw [h, sub_sub, sub_eq_zero] at this
    rw [succ_nsmul, this, ih, succ_nsmul]

theorem sol_aux {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N] (T : M → N)
    (h0 : T 0 = 0) :
      (((∀ x y z : M, cr2 T (x + y) z = cr2 T x z + cr2 T y z) ∧
        (∀ x y z : M, cr2 T x (y + z) = cr2 T x y + cr2 T x z)) ↔
        ∀ x y z : M, cr3 T x y z = 0) ∧
      ((∀ x y : M, cr2 T x y = cr2 T y x) ∧
        (∀ x : M, cr2 T x 0 = 0) ∧
        (∀ y : M, cr2 T 0 y = 0)) ∧
      ((∀ x y z : M, cr3 T x y z = 0) →
        ∀ (n : ℕ) (x : M), T (n • x) = n • T x + (n.choose 2) • cr2 T x x) := by
  refine ⟨⟨fun h x y z => ?_, fun h => ⟨fun x y z => ?_, fun x y z => ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← cr2_left_eq, h.1]; abel
  · have := cr2_left_eq T x y z
    rw [h, sub_sub, sub_eq_zero] at this
    exact this
  · have := cr2_right_eq T x y z
    rw [h, sub_sub, sub_eq_zero] at this
    exact this
  · intro x y; unfold cr2; rw [add_comm]; abel
  · intro x; simp [cr2, h0]
  · intro y; simp [cr2, h0]
  · intro h n x
    induction n with
    | zero => simp [h0]
    | succ m ih =>
      have e : T ((m + 1) • x) = T (m • x) + T x + cr2 T (m • x) x := by
        rw [succ_nsmul]; unfold cr2; abel
      rw [e, ih, cr2_nsmul T h0 h, Nat.choose_succ_succ, Nat.choose_one_right, add_nsmul,
        add_nsmul, one_nsmul]
      abel

end OMA.S_mo_322474

theorem OMA.solution : type_of% @OMA.S_mo_322474.main :=
  fun T h0 => OMA.S_mo_322474.sol_aux T h0
