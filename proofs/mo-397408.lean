import OMAStatements.S_mo_397408
import Mathlib

-- Problem: mo-397408
-- Upstream: https://mathoverflow.net/questions/397408
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_397408

namespace OMA.Aux_mo_397408

variable (m : Nat) (t : Fin (m + 1))

lemma special : IsSpecialVertex m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  constructor
  · intro h
    by_contra ht
    have e := (h ⟨0, by omega⟩ ⟨t.val, by omega⟩ (by change 0 < t.val; omega)).1
    simp [alcoveVertex, show 0 < t.val by omega] at e
  · intro ht i j _
    unfold alcoveVertex
    split_ifs <;> omega

lemma lift_iff (w : SignedPerm m) :
    (∃ g : AffineWeylElem m, g.linear = w ∧
      g.act (alcoveVertex m t) = alcoveVertex m t) ↔ PreservesPrefix t w := by
  constructor
  · rintro ⟨g, rfl, hg⟩ i
    have e := congrFun hg (g.linear.toFun i)
    simp only [AffineWeylElem.act, SignedPerm.act, g.linear.left_inv, alcoveVertex] at e
    split_ifs at e <;> omega
  · intro h
    refine ⟨⟨fun i => if w.sign i then alcoveVertex m t i else 0, w⟩, rfl, ?_⟩
    funext i
    have hi := h (w.invFun i)
    rw [w.right_inv] at hi
    simp only [AffineWeylElem.act, SignedPerm.act, alcoveVertex, ← hi]
    split_ifs <;> omega

lemma full : HasFullWeylStabilizer m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  constructor
  · intro h
    by_contra ht
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨t.val, by omega⟩
    let s := Equiv.swap a b
    let w : SignedPerm m := ⟨s, s.symm, s.symm_apply_apply, s.apply_symm_apply, fun _ => false⟩
    have e := (lift_iff m t w).mp (h w) a
    change (Equiv.swap a b a).val < t.val ↔ 0 < t.val at e
    rw [Equiv.swap_apply_left] at e
    change t.val < t.val ↔ 0 < t.val at e
    omega
  · intro ht w
    apply (lift_iff m t w).mpr
    intro i
    omega

lemma count (k n : Nat) :
    sumFin k (fun i => if i.val < n then 2 else 0) = 2 * (min k n : Nat) := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, Fin.val_castSucc, ih]
    split <;> omega

end OMA.Aux_mo_397408

open OMA.Aux_mo_397408

theorem OMA.solution : type_of% @OMA.S_mo_397408.main := by
  refine ⟨fun m t => ⟨special m t, full m t⟩, ?_, lift_iff, ?_, ?_, ?_, ?_⟩
  · intro m t
    constructor
    · intro h
      by_contra ht
      have e := h.2 ⟨0, by omega⟩
      simp [alcoveVertex, show 0 < t.val by omega] at e
    · intro ht
      exact ⟨(special m t).mpr (.inl ht), fun i => by simp [alcoveVertex, ht]⟩
  · intro m t hp hl
    rw [special, full]
    omega
  · intro m t
    refine ⟨?_, ?_, ?_⟩
    · simp [LatticeProfile.IsParahoricChain, LatticeProfile.dual, stdLattice]
      all_goals intros; split_ifs <;> omega
    · have h := count m t.val
      rw [Nat.min_eq_right (by omega)] at h
      rw [← h]
      simp only [quotientDualDim, stdLattice, LatticeProfile.dual, neg_zero, sub_zero, zero_add, sub_neg_eq_add]
      congr 1
      funext i
      split <;> norm_num
    · constructor
      · intro h
        by_contra ht
        have e := congrArg (fun L : LatticeProfile m => L.posVal ⟨0, by omega⟩) h
        simp [stdLattice, LatticeProfile.dual, show 0 < t.val by omega] at e
      · intro ht
        simp [LatticeProfile.IsSelfDual, stdLattice, LatticeProfile.dual, ht]
  · intro m t z
    simpa [HasFullWeylStabilizerGU, AffineWeylElem.actGU, HasFullWeylStabilizer] using full m t
  · intro m vc vdet h
    push_cast at h
    refine ⟨vdet - (m : Int) * vc, ?_⟩
    linear_combination h
