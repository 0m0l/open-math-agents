import OMAStatements.S_mo_77855
import Mathlib.Data.Nat.Bitwise

open OMA.S_mo_77855

namespace OMA.P_mo_77855

lemma member_lt {y x : Nat} (h : memHF y x = true) : y < x := by
  by_contra hn
  have hb := Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_of_not_gt hn)
    (Nat.lt_two_pow_self (n := y)))
  change x.testBit y = true at h
  rw [hb] at h
  contradiction

lemma rank_aux_ge (x k y : Nat) (hy : y < k) (hm : memHF y x = true) :
    rankHF y + 1 ≤ rankHFAux x k (fun j _ => rankHF j) := by
  induction k with
  | zero => omega
  | succ k ih =>
      rw [rankHFAux]
      by_cases he : y = k
      · subst y
        simp only [hm, if_true]
        exact Nat.le_max_right _ _
      · have h := ih (by omega)
        split
        · exact h.trans (Nat.le_max_left _ _)
        · exact h

lemma rank_lt (y x : Nat) (hm : memHF y x = true) : rankHF y < rankHF x := by
  rw [rankHF.eq_def x]
  exact rank_aux_ge x x y (member_lt hm) hm

lemma rank_bound (r x : Nat) (hx : rankHF x ≤ r) : x < rankBound r := by
  induction r generalizing x with
  | zero =>
      change x < 1
      apply Nat.lt_pow_two_of_testBit (n := 0)
      intro i _
      cases hb : memHF i x with
      | false => exact hb
      | true => have := rank_lt i x hb; omega
  | succ r ih =>
      change x < 2 ^ rankBound r
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      cases hb : memHF i x with
      | false => exact hb
      | true =>
          have h := rank_lt i x hb
          have := ih i (by omega)
          omega

lemma bounded_union (C : Nat → Prop) (f : Nat → Nat) (k : Nat)
    (h : ∀ b < k, isSmall (fun a => C a ∧ f a = b)) :
    isSmall (fun a => C a ∧ f a < k) := by
  induction k with
  | zero => exact ⟨0, fun _ ha => False.elim (Nat.not_lt_zero _ ha.2)⟩
  | succ k ih =>
      obtain ⟨n, hn⟩ := ih (fun b hb => h b (by omega))
      obtain ⟨m, hm⟩ := h k (Nat.lt_succ_self k)
      refine ⟨n + m, fun a ha => ?_⟩
      by_cases he : f a = k
      · have := hm a ⟨ha.1, he⟩
        omega
      · have hfa := ha.2
        have := hn a ⟨ha.1, by omega⟩
        omega

lemma least_nat (em : ∀ P : Prop, P ∨ ¬ P) (P : Nat → Prop) (n : Nat)
    (hn : P n) : ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases em (∃ k < n, P k) with ⟨k, hk, hp⟩ | h
      · exact ih k hk hp
      · refine ⟨n, hn, fun k hk => ?_⟩
        by_contra hnle
        exact h ⟨k, Nat.lt_of_not_ge hnle, hk⟩

lemma rank_zero_lt_one : rankHF 0 < rankHF 1 := by
  exact rank_lt 0 1 rfl

end OMA.P_mo_77855

open OMA.P_mo_77855

theorem OMA.solution : type_of% @OMA.S_mo_77855.main := by
  refine ⟨⟨rank_lt, rank_bound⟩, ?_, ?_, ?_, ?_⟩
  · intro bSet C f hmap
    constructor
    · rintro ⟨n, hn⟩ b _
      exact ⟨n, fun a ha => hn a ha.1⟩
    · intro hf
      obtain ⟨n, hn⟩ := bounded_union C f bSet (fun b _ => by
        cases hb : memHF b bSet with
        | true => exact hf b hb
        | false =>
            refine ⟨0, fun a ha => ?_⟩
            have hm := hmap a ha.1
            rw [ha.2, hb] at hm
            contradiction)
      exact ⟨n, fun a ha => hn a ⟨ha, member_lt (hmap a ha)⟩⟩
  · constructor
    · intro em A B f hs
      have pick (b : Nat) (hb : B b) : ∃ a, scottSub A f a ∧ f a = b := by
        obtain ⟨a, ha, he⟩ := hs b hb
        obtain ⟨_, ⟨c, hc, hce, hr⟩, hmin⟩ :=
          least_nat em (fun n => ∃ c, A c ∧ f c = b ∧ rankHF c = n)
            (rankHF a) ⟨a, ha, he, rfl⟩
        refine ⟨c, ⟨hc, fun d hd hde => ?_⟩, hce⟩
        rw [hr]
        exact hmin _ ⟨d, hd, hde.trans hce, rfl⟩
      refine ⟨pick, fun b hb => ?_⟩
      obtain ⟨a, ha, he⟩ := pick b hb
      refine ⟨rankBound (rankHF a), fun c hc => rank_bound _ _ ?_⟩
      exact hc.1.2 a ha.1 (he.trans hc.2.symm)
    · intro h P
      let A : Nat → Prop := fun a => a = 1 ∨ (a = 0 ∧ P)
      obtain ⟨a, ha, _⟩ :=
        (h A (fun b => b = 0) (fun _ => 0) (fun _ hb => ⟨1, Or.inl rfl, hb.symm⟩)).1 0 rfl
      rcases ha.1 with h1 | ⟨_, hp⟩
      · refine Or.inr (fun hp => ?_)
        have hle := ha.2 0 (Or.inr ⟨rfl, hp⟩) rfl
        rw [h1] at hle
        exact (Nat.not_lt_of_ge hle) rank_zero_lt_one
      · exact Or.inl hp
  · refine ⟨fun w a => a = 1 ∨ (w = true ∧ a = 0),
      fun _ b => b = 0, fun _ => 0, ?_, ?_, rfl, ?_⟩
    · intro w w' a hw ha
      rcases ha with h1 | ⟨ht, h0⟩
      · exact Or.inl h1
      · rcases hw with hf | ht'
        · simp [ht] at hf
        · exact Or.inr ⟨ht', h0⟩
    · intro w b hb
      exact ⟨1, Or.inl rfl, hb.symm⟩
    · intro a ha
      rcases ha.1 with h1 | ⟨hf, _⟩
      · have hle := ha.2 true (Or.inl rfl) 0 (Or.inr ⟨rfl, rfl⟩) rfl
        rw [h1] at hle
        exact (Nat.not_lt_of_ge hle) rank_zero_lt_one
      · contradiction
  · intro z h
    have := h (z - 1)
    omega
