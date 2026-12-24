import OMAStatements.S_mo_402123
import Mathlib

-- Problem: mo-402123
-- Upstream: https://mathoverflow.net/questions/402123
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_402123
open OMA.S_mo_402123

lemma reverseSum (n : Nat) (c : Nat → Nat) (m : Nat) (h : m ≤ 2*n+1) :
    altSum (dualCounts (2*n) c) m + altSum c (2*n+1-m) = altSum c (2*n+1) := by
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    specialize ih (by omega)
    rw [show 2*n+1-m = (2*n-m)+1 by omega, altSum] at ih
    rw [altSum, show 2*n+1-(m+1) = 2*n-m by omega]
    simp only [dualCounts, if_pos (show m ≤ 2*n by omega), dualIndex, altTerm,
      show (2*n-m)%2 = m%2 by omega] at ih ⊢
    omega

lemma flipCount (xs : List Int) : negCount (negHess xs) = posCount xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [negHess, negCount, posCount] at ih ⊢; exact ih

lemma total (xs : List Int) (h : nonDegenerate xs) :
    negCount xs + posCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    simp only [negCount, posCount, List.length_cons]
    split_ifs <;> omega

lemma prefixEq (c : Nat → Nat) (n k m : Nat) (h : m ≤ k) :
    altSum (cancelPair c k) m = altSum c m ∧
    supercritCount (cancelPair c k) n m = supercritCount c n m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    simp [altSum, supercritCount, a, b, cancelPair, show m ≠ k by omega,
      show m ≠ k+1 by omega]

lemma cancel (c : Nat → Nat) (n k m : Nat) (hk : 1 ≤ c k) (hl : 1 ≤ c (k+1))
    (h : k+2 ≤ m) :
    altSum (cancelPair c k) m = altSum c m ∧
    (n < k → supercritCount (cancelPair c k) n m + 2 = supercritCount c n m) := by
  induction m, h using Nat.le_induction with
  | base =>
    obtain ⟨a,b⟩ := prefixEq c n k k le_rfl
    constructor
    · simp only [altSum, a, cancelPair, altTerm]
      split_ifs <;> omega
    · intro hn
      simp [supercritCount, b, cancelPair, hn, show n < k+1 by omega]
      omega
  | succ m hm ih =>
    have e : cancelPair c k m = c m := by
      simp [cancelPair, show m ≠ k by omega, show m ≠ k+1 by omega]
    constructor
    · rw [altSum, altSum, ih.1, e]
    · intro hn
      rw [supercritCount, supercritCount, e]
      have := ih.2 hn
      omega

end OMA.Aux_mo_402123

open OMA.S_mo_402123 OMA.Aux_mo_402123

theorem OMA.solution : type_of% @OMA.S_mo_402123.main := by
  refine ⟨?_, ?_, ⟨?_, flipCount, ?_, ?_⟩, ?_⟩
  · intro d n c b r h0 hd h
    have eq : ∀ k, k ≤ d+1 → altSum c k - altSum b k = altTerm (k+1) (r k) := by
      intro k hk
      induction k with
      | zero => simp [altSum, altTerm, h0]
      | succ k ih =>
        specialize ih (by omega)
        have := h k (by omega)
        simp only [altSum, altTerm] at ih ⊢
        split_ifs at * <;> omega
    refine ⟨eq, ?_, ?_, ?_⟩
    · have e := eq (d+1) le_rfl
      simp [hd, altTerm] at e
      omega
    · intro k hk
      rw [h k hk]
      omega
    · intro hc k hn hk
      have := hc k hn hk
      have := h k hk
      omega
  · intro n c
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold dualIndex
      omega
    · unfold dualIndex
      omega
    · intro h k hk
      rw [dualCounts, if_pos (by omega)]
      apply h <;> unfold dualIndex <;> omega
    · simpa [altSum] using reverseSum n c (2*n+1) le_rfl
  · intro xs ys
    induction xs with
    | nil => simp [negCount]
    | cons a xs ih => simp [negCount, ih, Nat.add_assoc]
  · intro n xs h hl
    rw [flipCount]
    have := total xs h
    omega
  · intro w x R hw
    induction w generalizing x with
    | nil =>
      cases x <;> simp [quadEnergy]
    | cons a w ih =>
      cases x with
      | nil => simp [quadEnergy]
      | cons z x =>
        have ha := hw a (by simp)
        obtain ⟨hp,hz,hb⟩ := ih x (fun y hy => hw y (by simp [hy]))
        have hs := mul_self_nonneg z
        have hm : z*z ≤ a*(z*z) := le_mul_of_one_le_left hs ha
        rw [quadEnergy]
        refine ⟨by omega, ?_, ?_⟩
        · intro h
          have he := hz (fun y hy => h y (by simp [hy]))
          simp [h z (by simp), he]
        · intro hl hex
          obtain ⟨y,hy,hr⟩ := hex
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := hb (by simpa using hl) ⟨y,hy,hr⟩
            omega
  · intro d n k c h hk hl
    obtain ⟨a,b⟩ := cancel c n k (d+1) hk hl (by omega)
    refine ⟨a, ?_, b⟩
    intro hc j hn hj
    simp [cancelPair, hc j hn hj]
