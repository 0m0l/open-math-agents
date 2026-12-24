import OMAStatements.S_mo_77855
import Mathlib

-- Problem: mo-77855
-- Upstream: https://mathoverflow.net/questions/77855
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_77855
open OMA.S_mo_77855

lemma bitLt {y x : Nat} (h : memHF y x = true) : y < x := by
  by_contra! hle
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
    (lt_of_le_of_lt hle (Nat.lt_two_pow_self (n := y)))).symm.trans h)

lemma strictRank (y x : Nat) (h : memHF y x = true) : rankHF y < rankHF x := by
  have aux (k : Nat) (hk : y < k) :
      rankHF y < rankHFAux x k (fun j _ => rankHF j) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [rankHFAux]
      by_cases e : y = k
      · subst k
        simp only [h, if_true, Nat.max_def]
        split <;> omega
      · have := ih (by omega)
        simp only [Nat.max_def]
        split
        · split <;> omega
        · exact this
  conv => rhs; rw [rankHF]
  exact aux x (bitLt h)

lemma bound (r x : Nat) (h : rankHF x ≤ r) : x < rankBound r := by
  induction r generalizing x with
  | zero =>
    by_cases e : x = 0
    · simp [e, rankBound]
    have := strictRank _ x (Nat.testBit_log2 e)
    omega
  | succ r ih =>
    rw [rankBound]
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    cases e : x.testBit i with
    | false => rfl
    | true =>
      have := strictRank i x e
      exact False.elim (Nat.not_lt_of_ge hi (ih i (by omega)))

end OMA.Aux_mo_77855

open OMA.S_mo_77855 OMA.Aux_mo_77855

theorem OMA.solution : type_of% @OMA.S_mo_77855.main := by
  have lower : rankHF 0 < rankHF 1 := strictRank 0 1 (by rfl)
  refine ⟨⟨strictRank, bound⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s C f maps
    constructor
    · rintro ⟨N, hN⟩ b _
      exact ⟨N, fun a ha => hN a ha.1⟩
    · intro fibers
      have aux (k : Nat) : ∃ N : Nat, ∀ a, C a → f a < k → a < N := by
        induction k with
        | zero => exact ⟨0, fun a _ h => False.elim (Nat.not_lt_zero _ h)⟩
        | succ k ih =>
          obtain ⟨N, hN⟩ := ih
          by_cases hk : memHF k s = true
          · obtain ⟨M, hM⟩ := fibers k hk
            refine ⟨max N M, ?_⟩
            intro a ha h
            by_cases e : f a = k
            · exact lt_of_lt_of_le (hM a ⟨ha, e⟩) (le_max_right _ _)
            · exact lt_of_lt_of_le (hN a ha (by omega)) (le_max_left _ _)
          · refine ⟨N, ?_⟩
            intro a ha h
            have ne : f a ≠ k := fun e => hk (e ▸ maps a ha)
            exact hN a ha (by omega)
      obtain ⟨N, hN⟩ := aux s
      exact ⟨N, fun a ha => hN a ha (bitLt (maps a ha))⟩
  · intro em A B f onto
    constructor
    · intro b hb
      let p := fun n => ∃ a, A a ∧ f a = b ∧ rankHF a = n
      let : DecidablePred p := fun n => Classical.choice
        (show Nonempty (Decidable (p n)) from
          (em (p n)).elim (fun h => ⟨isTrue h⟩) (fun h => ⟨isFalse h⟩))
      obtain ⟨x, hx, ex⟩ := onto b hb
      have hp : ∃ n, p n := ⟨_, x, hx, ex, rfl⟩
      obtain ⟨a, ha, ea, ra⟩ := Nat.find_spec hp
      refine ⟨a, ⟨ha, ?_⟩, ea⟩
      intro y hy ey
      rw [ra]
      exact Nat.find_min' hp ⟨y, hy, ey.trans ea, rfl⟩
    · intro b hb
      obtain ⟨x, hx, ex⟩ := onto b hb
      exact ⟨rankBound (rankHF x), fun a ha =>
        bound _ a (ha.1.2 x hx (ex.trans ha.2.symm))⟩
  · intro collect P
    obtain ⟨a, ⟨ha, least⟩, _⟩ :=
      (collect (fun x => x = 1 ∨ P) (fun b => b = 0) (fun _ => 0)
        (fun b hb => ⟨1, Or.inl rfl, hb.symm⟩)).1 0 rfl
    rcases ha with rfl | hp
    · exact Or.inr fun hp => lower.not_ge (least 0 (Or.inr hp) rfl)
    · exact Or.inl hp
  · refine ⟨fun w a => a = 1 ∨ w = true, fun _ b => b = 0, fun _ => 0,
      ?_, fun _ _ hb => ⟨1, Or.inl rfl, hb.symm⟩, rfl, ?_⟩
    · intro w v a h ha
      unfold kripkeLe at h
      grind
    · rintro a ⟨ha, least⟩
      have e : a = 1 := by simpa using ha
      subst a
      exact lower.not_ge (least true (Or.inl rfl) 0 (Or.inr rfl) rfl)
  · intro z h
    have := h (z - 1)
    omega
