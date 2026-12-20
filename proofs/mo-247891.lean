import OMAStatements.S_mo_247891
import Mathlib
open OMA.S_mo_247891

theorem OMA.solution : type_of% @OMA.S_mo_247891.main := fun X Y => ⟨{
  toFun := fun f => ⟨fun s k => f.1 (k + 1) (fun i => s i) (Fin.last k), fun n s t h i hi => congrArg (fun w => f.1 (i + 1) w (Fin.last i)) (funext fun j => h j (j.2.trans_le hi))⟩
  invFun := fun g => ⟨fun n w i => g.1 (fun k => if h : k < n then w ⟨k, h⟩ else w i) i, fun m n h w => funext fun i => g.2 m _ _ (fun k hk => by simp [restrict, hk, hk.trans_le h]) i i.2⟩
  left_inv := fun f => Subtype.ext <| funext fun n => funext fun w => funext fun i => by
    dsimp only
    rw [show (fun j : Fin (i + 1) => _) = restrict i.2 w from funext fun j => by simp [restrict, j.2.trans_le i.2]]
    exact congrFun (f.2 _ _ i.2 w) _
  right_inv := fun g => Subtype.ext <| funext fun s => funext fun k => g.2 (k + 1) _ _ (fun i hi => by simp [hi]) k (by omega) }⟩
