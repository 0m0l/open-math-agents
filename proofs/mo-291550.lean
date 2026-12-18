import OMAStatements.S_mo_291550
import Mathlib
open OMA.S_mo_291550
private def interpret {W A : Type} (m : A → A → A) (lex : W → A) : Parse W → A
  | .word w => lex w
  | .join l r => m (interpret m lex l) (interpret m lex r)

theorem OMA.solution : type_of% @OMA.S_mo_291550.main := by
  intro n
  let m (x y : V n) : V n := fun i => x 0 * y i + y 1 * x i
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; ext i; simp [m, add_mul, mul_add]; ring
  · intro a x y; ext i; simp [m]; ring
  · intro x y z; ext i; simp [m, mul_add, add_mul]; ring
  · intro a x y; ext i; simp [m]; ring
  · let x : V n := fun i => if i = 0 then 1 else 0
    let y : V n := fun i => if i = 0 then 0 else 1
    refine ⟨x,y,dist_pos.mpr ?_⟩
    intro h
    have h' := congrFun h 0
    have hn : (1 : Fin (n+2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simp [m,x,y,hn] at h'
  · let x : V n := fun i => if i = 0 then 1 else 0
    let y : V n := fun i => if i = 0 then 0 else 1
    refine ⟨x,x,y,dist_pos.mpr ?_⟩
    intro h
    have h' := congrFun h 0
    have hn : (1 : Fin (n+2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    norm_num [m,x,y,hn] at h'
  · intro W lex
    refine ⟨interpret m lex, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
    intro g hg
    funext t
    induction t with
    | word w => exact hg.1 w
    | join l r hl hr => rw [hg.2, hl, hr]; rfl
