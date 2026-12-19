import OMAStatements.S_mo_85826
import Mathlib

namespace OMA.P_mo_85826

def R (n k : ℕ) : ZMod n ⊕ ZMod n → ZMod n ⊕ ZMod n → Prop
  | .inl i, .inr j => (j - i).val < k
  | .inr j, .inl i => (j - i).val < k
  | _, _ => False

def Gk (n k : ℕ) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj := R n k
  symm := ⟨by rintro (a|a) (b|b) h <;> simp_all [R]⟩
  loopless := ⟨by rintro (a|a) h <;> simp [R] at h⟩

theorem nb_inl (n k : ℕ) (i : ZMod n) :
    (Gk n k).neighborSet (.inl i) = Sum.inr '' {j | (j - i).val < k} := by
  ext w; rcases w with w|w <;> simp [Gk, R, SimpleGraph.mem_neighborSet]

theorem nb_inr (n k : ℕ) (j : ZMod n) :
    (Gk n k).neighborSet (.inr j) = Sum.inl '' {i | (j - i).val < k} := by
  ext w; rcases w with w|w <;> simp [Gk, R, SimpleGraph.mem_neighborSet]

theorem card1 (n k : ℕ) [NeZero n] (hk : k ≤ n) (i : ZMod n) :
    Nat.card {j : ZMod n | (j - i).val < k} = k := by
  have e : {j : ZMod n | (j - i).val < k} ≃ Fin k :=
    { toFun := fun j => ⟨(j.1 - i).val, j.2⟩
      invFun := fun m => ⟨(m.val : ZMod n) + i, by
        show ((m.val : ZMod n) + i - i).val < k
        rw [add_sub_cancel_right, ZMod.val_cast_of_lt (by omega)]; exact m.2⟩
      left_inv := fun j => by ext; simp [ZMod.natCast_zmod_val]
      right_inv := fun m => by ext; simp [ZMod.val_cast_of_lt (show m.val < n by omega)] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card2 (n k : ℕ) [NeZero n] (hk : k ≤ n) (j : ZMod n) :
    Nat.card {i : ZMod n | (j - i).val < k} = k := by
  have e : {i : ZMod n | (j - i).val < k} ≃ Fin k :=
    { toFun := fun i => ⟨(j - i.1).val, i.2⟩
      invFun := fun m => ⟨j - (m.val : ZMod n), by
        show (j - (j - (m.val : ZMod n))).val < k
        rw [sub_sub_cancel, ZMod.val_cast_of_lt (by omega)]; exact m.2⟩
      left_inv := fun i => by ext; simp [ZMod.natCast_zmod_val]
      right_inv := fun m => by ext; simp [ZMod.val_cast_of_lt (show m.val < n by omega)] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem deg (n k : ℕ) [NeZero n] (hk : k ≤ n) (v : ZMod n ⊕ ZMod n) :
    OMA.S_mo_85826.degreeOf (Gk n k) v = k := by
  unfold OMA.S_mo_85826.degreeOf
  rcases v with i|j
  · rw [nb_inl, Nat.card_image_of_injective Sum.inr_injective, card1 n k hk]
  · rw [nb_inr, Nat.card_image_of_injective Sum.inl_injective, card2 n k hk]

end OMA.P_mo_85826

open OMA.P_mo_85826 in
theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  intro n _ p
  refine ⟨p.map (fun k => Gk n k.val), fun v => ?_⟩
  rw [PMF.map_comp]
  congr 1
  funext k
  exact deg n k.val (by omega) v
