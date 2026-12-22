import OMAStatements.S_mo_450345
import Mathlib

-- Problem: mo-450345
-- Upstream: https://mathoverflow.net/questions/450345
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_450345

namespace OMA.Aux_mo_450345

lemma vanish (f : Laurent) (h : isBarInv f) (hn : isNegDeg f) : f = lZero := by
  funext k
  by_cases hk : 0 ≤ k
  · exact hn k hk
  · exact (congrFun h k).symm.trans (hn (-k) (by omega))

lemma triangular (B : (Nat → Laurent) → Nat → Laurent) (n : Nat) (x : Nat → Laurent)
    (ht : isUpperTriBar B) (hx : B x = x) (hb : ∀ j, n ≤ j → x j = lZero)
    (hn : ∀ j, isNegDeg (x j)) : ∀ j, x j = lZero := by
  induction n with
  | zero => exact fun j => hb j (Nat.zero_le j)
  | succ n ih =>
    apply ih
    intro j hj
    by_cases h : n < j
    · exact hb j h
    · have he := ht.2 x j (fun k hk => hb k (by omega))
      rw [hx] at he
      exact vanish _ he.symm (hn j)

lemma oneBar : lBar lOne = lOne := by
  funext k
  simp [lBar, lOne]

lemma shifted (d : Int) (f : Laurent) : lBar (lShift d f) = lShift (-d) (lBar f) := by
  funext k
  simp only [lBar, lShift]
  congr 1
  omega

lemma fixed : barSL2 (lShift (-1) lOne, lOne) = (lShift (-1) lOne, lOne) := by
  simp only [barSL2, shifted, oneBar, neg_neg, Prod.mk.injEq, and_true]
  funext k
  simp only [lAdd, lSub, lNeg]
  omega

end OMA.Aux_mo_450345

open OMA.Aux_mo_450345

theorem OMA.solution : type_of% @OMA.S_mo_450345.main := by
  have hn : isNegDeg (lShift (-1) lOne) := by
    intro k hk
    exact if_neg (by omega)
  refine ⟨⟨?_, fun _ _ => rfl, fun _ => rfl, oneBar, shifted, fun _ _ => rfl,
    ?_, ?_, ?_, vanish⟩, triangular, ?_, ?_, ?_, fixed, hn, ?_⟩
  · intro f
    funext k
    simp [lBar]
  · intro f g hf hg k hk
    simp [lAdd, hf k hk, hg k hk]
  · intro f hf k hk
    simp [lNeg, hf k hk]
  · intro d f hd hf k hk
    exact hf _ (by omega)
  · intro B i a b ht ha hb j
    have hz : ∀ k, i ≤ k → vSub a b k = lZero := by
      intro k hk
      have he : a k = b k := by
        rcases hk.eq_or_lt with rfl | h
        · exact ha.2.1.trans hb.2.1.symm
        · exact (ha.2.2.1 k h).trans (hb.2.2.1 k h).symm
      funext t
      simp [vSub, he, lSub, lAdd, lNeg, lZero]
    have hv := triangular B i (vSub a b) ht (by rw [ht.1, ha.1, hb.1]) hz (by
      intro k
      rcases lt_or_ge k i with h | h
      · intro t h'
        simp [vSub, lSub, lAdd, lNeg, ha.2.2.2 k h t h', hb.2.2.2 k h t h']
      · rw [hz k h]
        exact fun _ _ => rfl) j
    funext t
    have he := congrFun hv t
    simp only [vSub, lSub, lAdd, lNeg, lZero] at he
    omega
  · intro x
    apply Prod.ext
    · funext k
      simp only [barSL2, lAdd, lSub, lNeg, lShift, lBar, neg_neg,
        show -(-k - -1) = k - 1 by omega, show -(-k - 1) = k - -1 by omega]
      omega
    · funext k
      simp [barSL2, lBar]
  · apply Prod.ext
    · funext k
      simp only [barSL2, oneBar, lAdd, lSub, lNeg, lShift, lBar, lZero]
      omega
    · rfl
  · intro p hp he
    have hz : lSub p (lShift (-1) lOne) = lZero := by
      apply vanish
      · funext k
        have h₁ := congrFun (congrArg Prod.fst he) k
        have h₂ := congrFun (congrArg Prod.fst fixed) k
        simp only [barSL2, lBar, lSub, lAdd, lNeg] at h₁ h₂ ⊢
        omega
      · intro k hk
        simp [lSub, lAdd, lNeg, hp k hk, hn k hk]
    funext k
    have h := congrFun hz k
    simp only [lSub, lAdd, lNeg, lZero] at h
    omega
