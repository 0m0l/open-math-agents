import OMAStatements.S_mo_279667
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_279667

namespace OMA.P_mo_279667

lemma swap_zero : blockSwap 0 = permId 0 := by
  ext i
  exact Fin.elim0 i

lemma swap_ne (n : Nat) (hn : 0 < n) : blockSwap n ≠ permId (n+n) := by
  intro h
  have he := congrArg (fun p : Perm (n+n) => (p ⟨0, by omega⟩).val) h
  simp [blockSwap, permId, hn] at he <;> omega

lemma fix_diag (P : PropStruct) {m n : Nat} (f : P.Hom m n) :
    biAct P (blockSwap m) (blockSwap n) (P.horiz f f) = P.horiz f f := by
  have hp : permMul (blockSwap n) (permInv (blockSwap n)) = permId (n+n) := by
    apply Equiv.ext
    intro i
    exact (blockSwap n).apply_symm_apply i
  unfold biAct
  rw [P.actL_actR, P.braid_self, ← P.actR_mul, hp, P.actR_id]

lemma no_bi_mod (P : PropStruct) (I : PropIdeal P) (m n : Nat)
    (hm : 0 < m) (hn : 0 < n) (hex : ∃ x : P.Hom m n, ¬ I.mem (P.horiz x x)) :
    ¬ BiSigmaFreeMod P I := by
  intro h
  obtain ⟨x, hx⟩ := hex
  exact swap_ne m hm (h (by omega) (by omega) (P.horiz x x) hx
    (blockSwap m) (blockSwap n) (fix_diag P x)).1

lemma all_zero : ∀ n : Nat, Nonempty (DiscardProp.Hom n 0) := by
  intro n
  exact ⟨⟨Fin.elim0, fun i _ _ => Fin.elim0 i⟩⟩

lemma unit_zero : Nonempty (DiscardProp.Hom 0 0 ≃ Unit) := by
  obtain ⟨z⟩ := all_zero 0
  exact ⟨{
    toFun := fun _ => ()
    invFun := fun _ => z
    left_inv := fun f => by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    right_inv := fun u => by cases u; rfl }⟩

lemma ideal_zero : ContainsZeroArity DiscardZeroIdeal := by
  constructor
  · intro n hn f
    exact ⟨⟨0, hn⟩, fun x => Fin.elim0 x⟩
  · intro n hn f
    exact Fin.elim0 (f.val ⟨0, hn⟩)

lemma side_free : OneSidedSigmaFreeMod DiscardProp DiscardZeroIdeal := by
  classical
  intro m n hm hn f hf
  have hs : ∀ y : Fin m, ∃ x : Fin n, f.val x = y := by
    intro y
    by_contra hy
    exact hf ⟨y, fun x hx => hy ⟨x, hx⟩⟩
  constructor
  · intro σ he
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact congrArg (fun g : DiscardProp.Hom m n => g.val x) he
  · intro τ he
    apply Equiv.ext
    intro x
    have hee := congrArg (fun g : DiscardProp.Hom m n => g.val x) he
    exact f.property (τ x) x hee

lemma nonfree_three : ¬ LeftSigmaFreeAt DiscardProp 3 1 := by
  intro h
  let f : DiscardProp.Hom 3 1 := ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩
  let σ : Perm 3 := Equiv.swap 1 2
  have hf : DiscardProp.actL σ f = f := by
    apply Subtype.ext
    funext x
    change σ 0 = 0
    decide
  have he := congrArg (fun p : Perm 3 => p 1) (h f σ hf)
  change (2 : Fin 3) = 1 at he
  exact (by decide : (2 : Fin 3) ≠ 1) he

lemma square_not_mem :
    ¬ DiscardZeroIdeal.mem (DiscardProp.horiz (DiscardProp.idP 1) (DiscardProp.idP 1)) := by
  rintro ⟨y, hy⟩
  apply hy y
  change (discardHoriz (DiscardProp.idP 1) (DiscardProp.idP 1)).val y = y
  have h : y = 0 ∨ y = 1 := by
    have hylt := y.isLt
    rcases y with ⟨v, hv⟩
    by_cases hz : v = 0
    · left; exact Fin.ext hz
    · right; apply Fin.ext; change v = 1; omega
  rcases h with rfl | rfl <;> rfl

end OMA.P_mo_279667

open OMA.P_mo_279667

theorem OMA.solution : type_of% @OMA.S_mo_279667.main := by
  refine ⟨?_, ?_, ?_, no_bi_mod, ⟨unit_zero, all_zero, ideal_zero⟩,
    side_free, nonfree_three, ?_⟩
  · intro P n hn ⟨x⟩ h
    have he := P.braid_self x
    rw [swap_zero, P.actR_id] at he
    exact swap_ne n hn (h (P.horiz x x) (blockSwap n) he)
  · intro P n hn ⟨x⟩ h
    have he := P.braid_self x
    rw [swap_zero, P.actL_id] at he
    exact swap_ne n hn (h (P.horiz x x) (blockSwap n) he.symm)
  · intro P m n hm hn ⟨x⟩ h
    exact swap_ne m hm (h (P.horiz x x) (blockSwap m) (blockSwap n) (fix_diag P x)).1
  · exact no_bi_mod DiscardProp DiscardZeroIdeal 1 1 (by decide) (by decide)
      ⟨DiscardProp.idP 1, square_not_mem⟩
