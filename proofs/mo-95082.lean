import OMAStatements.S_mo_95082
import Mathlib

-- Problem: mo-95082
-- Upstream: https://mathoverflow.net/questions/95082
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_95082
open OMA.S_mo_95082

lemma counts (n : ℕ) (p : Fin n → Bool) :
    countFin n p = ∑ i, if p i then 1 else 0 := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    rw [countFin, ih, Fin.sum_univ_castSucc, Nat.add_comm]
    rfl

variable (N : ℕ) (c : Fin N → Fin N) (r : Fin N → Bool)

lemma pairing (h : ∀ i, c (c i) = i) :
    realTypeCount N c r + quatTypeCount N c r + 2 * complexPairCount N c = N := by
  let e : Equiv.Perm (Fin N) := ⟨c, c, h, h⟩
  let f := fun i : Fin N => if i.val < (c i).val then 1 else 0
  have he : complexPairCount N c = ∑ i, f (c i) := by
    simp only [complexPairCount, counts, decide_eq_true_eq]
    exact (Equiv.sum_comp e f).symm
  rw [two_mul]
  conv_lhs => rhs; rhs; rw [he]
  simp only [realTypeCount, quatTypeCount, complexPairCount, counts,
    Bool.and_eq_true, decide_eq_true_eq, f, h, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin N, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      cases r i <;> simp <;> split_ifs <;> omega
    _ = N := by simp

lemma three (k : ℕ) :
    kTheoryRankGroupRing N c r (4*k+3) = complexPairCount N c := by
  simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank,
    show 2 ≤ 4*k+3 by omega, show (4*k+3)%4 = 3 by omega]

lemma one (k : ℕ) (hk : 1 ≤ k) :
    kTheoryRankGroupRing N c r (4*k+1) =
      realTypeCount N c r + quatTypeCount N c r + complexPairCount N c := by
  simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank,
    show 2 ≤ 4*k+1 by omega, show (4*k+1)%4 = 1 by omega]

end OMA.Aux_mo_95082

open OMA.S_mo_95082 OMA.Aux_mo_95082 in
theorem OMA.solution : type_of% @OMA.S_mo_95082.main := by
  refine ⟨pairing, ?_, ?_, ?_, ?_, ?_⟩
  · intro N c r h
    constructor
    · intro n hn
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm <;>
        simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, hm]
    · intro k hk
      rw [one N c r k hk, three]
      have := pairing N c r h
      omega
  · intro n hn
    simp [kTheoryRankGroupRing, realTypeCount, quatTypeCount, complexPairCount,
      countFin, borelRealFactorRank, hn]
  · rintro N c r k h ⟨i, _, _⟩
    rw [three]
    have := pairing N c r h
    omega
  · intro N c r k h
    rw [three, complexPairCount, counts, Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
    simp only [Finset.mem_univ, forall_const, decide_eq_true_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_lt]
    constructor
    · intro hl i
      have hi := hl (c i)
      rw [h] at hi
      exact Fin.ext (Nat.le_antisymm (hl i) hi)
    · intro hf i
      rw [hf]
  · let c : Fin 3 → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 2 else 1
    refine ⟨c, fun _ => true, ?_, ⟨0, rfl, rfl⟩, ?_⟩
    · unfold c
      decide
    · intro k hk
      rw [one _ _ _ k hk, three]
      unfold c
      decide
