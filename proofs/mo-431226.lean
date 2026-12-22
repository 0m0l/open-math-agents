import OMAStatements.S_mo_431226
import Mathlib

-- Problem: mo-431226
-- Upstream: https://mathoverflow.net/questions/431226
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_431226
open OMA.S_mo_431226

lemma mulZero (A : AbGroup) (k : Nat) : nsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nsmul, ih, A.add_zero]

lemma subEq (A : AbGroup) (x y z : A.Carrier) :
    A.add x (A.neg y) = z ↔ x = A.add z y := by
  constructor
  · intro h
    rw [← h, A.add_assoc, A.add_comm (A.neg y), A.add_neg, A.add_zero]
  · intro h
    rw [h, A.add_assoc, A.add_neg, A.add_zero]

lemma castZero {A B : AbGroup} (h : A = B) (x : A.Carrier) :
    (h ▸ x : B.Carrier) = B.zero ↔ x = A.zero := by
  cases h
  exact Iff.rfl

lemma liftTail (A : AbGroup) (k : Nat) (d : A.Carrier → A.Carrier)
    (hd : ∀ a, nsmul A k (d a) = a) (N : Nat) (f : Nat → A.Carrier)
    (hf : ∀ m, N ≤ m → f m = A.zero) :
    ∃ c : Nat → A.Carrier, FinSupp A c ∧
      ∀ m, telescopeMap A k c (m+1) = f (m+1) := by
  induction N generalizing f with
  | zero =>
    refine ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩, ?_⟩
    intro m
    rw [telescopeMap, subEq, hf _ (Nat.zero_le _), mulZero, A.zero_add]
  | succ N ih =>
    obtain ⟨c, ⟨M, hM⟩, hc⟩ := ih (fun i => f (i+1))
      (fun i hi => hf _ (Nat.succ_le_succ hi))
    let b : Nat → A.Carrier
      | 0 => d (A.add (c 0) (A.neg (f 1)))
      | i+1 => c i
    refine ⟨b, ⟨M+1, ?_⟩, ?_⟩
    · intro i hi
      cases i with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hi)
      | succ i => exact hM i (Nat.le_of_succ_le_succ hi)
    · intro m
      cases m with
      | zero =>
        rw [telescopeMap, subEq]
        change c 0 = A.add (f 1) (nsmul A k (d (A.add (c 0) (A.neg (f 1)))))
        rw [hd, A.add_comm (f 1)]
        exact (subEq A _ _ _).mp rfl
      | succ m => exact hc m

end OMA.Aux_mo_431226

open OMA.S_mo_431226 OMA.Aux_mo_431226

theorem OMA.solution : type_of% @OMA.S_mo_431226.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L H n
    exact ⟨L.exact_pi0 H n, L.exact_piM H n, fun w => (L.exact_pi1 H n w).symm⟩
  · intro A k a ha m
    induction m with
    | zero => exact ha 0
    | succ m ih =>
      have h := ha (m+1)
      rw [telescopeMap, subEq, ih, mulZero, A.zero_add] at h
      exact h
  · intro L H n h
    refine ⟨?_, L.exact_pi0 H n⟩
    intro z
    exact (L.exact_piM H n z).mp (h _ ((L.exact_pi1 H n _).mpr ⟨z, rfl⟩))
  · intro L H n k h1 h2 p q
    constructor
    · intro x
      rw [L.exact_pi0 H n]
      exact exists_congr fun y => by rw [p y]
    · intro w
      rw [← L.exact_pi1 H n w, q w]
      exact castZero h2 _
  · intro A k d hd he
    constructor
    · rintro a ⟨c, ⟨N, hN⟩, hc⟩
      have back : ∀ i, c (i+1) = A.zero → c i = A.zero := by
        intro i hi
        have h := (hc (i+1)).symm
        rw [singleZero, A.zero_add, telescopeMap, subEq, A.zero_add, hi] at h
        calc
          c i = d (nsmul A k (c i)) := (he _).symm
          _ = d (nsmul A k A.zero) := by rw [← h, mulZero]
          _ = A.zero := he _
      have hz : c 0 = A.zero := by
        clear hc
        induction N with
        | zero => exact hN 0 (Nat.le_refl _)
        | succ N ih => exact ih fun i hi => back i (hN _ (Nat.succ_le_succ hi))
      have h := hc 0
      rw [singleZero, A.zero_add, telescopeMap, hz] at h
      exact h
    · rintro f ⟨N, hf⟩
      obtain ⟨c, hfin, hc⟩ := liftTail A k d hd N f hf
      refine ⟨A.add (f 0) (A.neg (c 0)), c, hfin, ?_⟩
      intro i
      cases i with
      | zero => exact (subEq A (f 0) (c 0) _).mp rfl
      | succ i => rw [singleZero, A.zero_add, hc]
