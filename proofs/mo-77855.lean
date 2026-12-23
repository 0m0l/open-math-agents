import OMAStatements.S_mo_77855
import Mathlib.Data.Nat.Bitwise

namespace OMA.Mo77855

open OMA.S_mo_77855

private theorem index_lt {y x : Nat} (h : memHF y x = true) : y < x := by
  by_contra hn
  have hf := Nat.testBit_eq_false_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_of_not_gt hn) y.lt_two_pow_self)
  rw [memHF, hf] at h
  contradiction

private theorem fold_bound (x k : Nat) (r : (j : Nat) → j < k → Nat)
    (y : Nat) (hy : y < k) (hm : memHF y x = true) :
    r y hy < rankHFAux x k r := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rankHFAux]
    by_cases h : y = k
    · subst y
      rw [hm, if_pos rfl]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · have hlt : y < k := by omega
      have hb := ih (fun i hi => r i (Nat.lt_succ_of_lt hi)) hlt
      split
      · exact lt_of_lt_of_le hb (le_max_left _ _)
      · exact hb

private theorem rank_lt (y x : Nat) (h : memHF y x = true) :
    rankHF y < rankHF x := by
  conv_rhs => rw [rankHF]
  exact fold_bound x x (fun j _ => rankHF j) y (index_lt h) h

private theorem lt_pow_of_bits (x k : Nat)
    (h : ∀ j, k ≤ j → memHF j x = false) : x < 2 ^ k := by
  refine Nat.lt_of_testBit k (h k le_rfl) (by simp) ?_
  intro j hj
  rw [show x.testBit j = false from h j (Nat.le_of_lt hj)]
  exact (Nat.testBit_eq_false_of_lt (Nat.pow_lt_pow_right (by decide) hj)).symm

private theorem rank_bounded (r x : Nat) (h : rankHF x ≤ r) :
    x < rankBound r := by
  induction r generalizing x with
  | zero =>
    change x < 2 ^ 0
    apply lt_pow_of_bits
    intro j _
    cases hj : memHF j x
    · rfl
    · have hh := rank_lt j x hj
      omega
  | succ r ih =>
    change x < 2 ^ rankBound r
    apply lt_pow_of_bits
    intro j hj
    cases hm : memHF j x
    · rfl
    · have hh := rank_lt j x hm
      have hj' := ih j (by omega)
      omega

private theorem small_iff (bSet : Nat) (C : Nat → Prop) (f : Nat → Nat)
    (hf : ∀ a, C a → memHF (f a) bSet = true) :
    isSmall C ↔ ∀ b, memHF b bSet = true → isSmall (fun a => C a ∧ f a = b) := by
  constructor
  · rintro ⟨N, hN⟩ b _
    exact ⟨N, fun a ha => hN a ha.1⟩
  · intro hs
    have bound : ∀ k : Nat, ∃ N : Nat, ∀ a, C a → f a < k → a < N := by
      intro k
      induction k with
      | zero => exact ⟨0, fun a _ ha => (Nat.not_lt_zero _ ha).elim⟩
      | succ k ih =>
        obtain ⟨N, hN⟩ := ih
        by_cases hk : memHF k bSet = true
        · obtain ⟨M, hM⟩ := hs k hk
          refine ⟨max N M, fun a ha hfa => ?_⟩
          by_cases he : f a = k
          · exact lt_of_lt_of_le (hM a ⟨ha, he⟩) (le_max_right _ _)
          · exact lt_of_lt_of_le (hN a ha (by omega)) (le_max_left _ _)
        · refine ⟨N, fun a ha hfa => hN a ha ?_⟩
          have he : f a ≠ k := fun he => hk (he ▸ hf a ha)
          omega
    obtain ⟨N, hN⟩ := bound bSet
    exact ⟨N, fun a ha => hN a ha (index_lt (hf a ha))⟩

private theorem least_witness (em : ∀ P : Prop, P ∨ ¬P)
    (p : Nat → Prop) (hp : ∃ k, p k) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  obtain ⟨k, hk⟩ := hp
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases em (∃ j, j < k ∧ p j) with ⟨j, hj, hpj⟩ | hn
    · exact ih j hj hpj
    · exact ⟨k, hk, fun j hj => Nat.le_of_not_gt (fun h => hn ⟨j, h, hj⟩)⟩

private theorem rank_zero_lt_one : rankHF 0 < rankHF 1 :=
  rank_lt 0 1 (by decide)

private theorem scott_iff :
    (∀ P : Prop, P ∨ ¬P) ↔
      ∀ (A B : Nat → Prop) (f : Nat → Nat),
        (∀ b : Nat, B b → ∃ a : Nat, A a ∧ f a = b) →
        (∀ b : Nat, B b → ∃ a : Nat, scottSub A f a ∧ f a = b) ∧
        (∀ b : Nat, B b → isSmall (fun a => scottSub A f a ∧ f a = b)) := by
  constructor
  · intro em A B f hf
    have surj : ∀ b, B b → ∃ a, scottSub A f a ∧ f a = b := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := hf b hb
      let p := fun k => ∃ c, A c ∧ f c = b ∧ rankHF c = k
      obtain ⟨k, ⟨c, hc, hcb, hck⟩, hmin⟩ :=
        least_witness em p ⟨rankHF a, a, ha, hab, rfl⟩
      refine ⟨c, ⟨hc, fun d hd hdc => ?_⟩, hcb⟩
      rw [hck]
      exact hmin (rankHF d) ⟨d, hd, hdc.trans hcb, rfl⟩
    refine ⟨surj, fun b hb => ?_⟩
    obtain ⟨a, ha, hab⟩ := surj b hb
    exact ⟨rankBound (rankHF a), fun c hc =>
      rank_bounded _ _ (hc.1.2 a ha.1 (hab.trans hc.2.symm))⟩
  · intro hs P
    obtain ⟨a, ha, _⟩ :=
      (hs (fun a => a = 1 ∨ (a = 0 ∧ P)) (fun b => b = 0) (fun _ => 0)
        (fun b hb => ⟨1, Or.inl rfl, hb.symm⟩)).1 0 rfl
    rcases ha.1 with h | ⟨_, hp⟩
    · subst a
      exact Or.inr (fun hp =>
        (Nat.not_le_of_lt rank_zero_lt_one) (ha.2 0 (Or.inr ⟨rfl, hp⟩) rfl))
    · exact Or.inl hp

private theorem kripke_example :
    ∃ (A_K B_K : Bool → Nat → Prop) (f : Nat → Nat),
      (∀ w w' a, kripkeLe w w' → A_K w a → A_K w' a) ∧
      (∀ w b, B_K w b → ∃ a, A_K w a ∧ f a = b) ∧
      B_K false 0 ∧
      ∀ a : Nat, ¬ scottKripke A_K f false a := by
  refine ⟨fun w a => a = 1 ∨ (w = true ∧ a = 0), fun _ b => b = 0,
    fun _ => 0, ?_, ?_, rfl, ?_⟩
  · intro w w' a hw ha
    rcases ha with h | ⟨ht, h⟩
    · exact Or.inl h
    · rcases hw with hf | ht'
      · cases ht.symm.trans hf
      · exact Or.inr ⟨ht', h⟩
  · exact fun _ _ hb => ⟨1, Or.inl rfl, hb.symm⟩
  · intro a ha
    rcases ha.1 with h | ⟨h, _⟩
    · subst a
      exact (Nat.not_le_of_lt rank_zero_lt_one)
        (ha.2 true (Or.inl rfl) 0 (Or.inr ⟨rfl, rfl⟩) rfl)
    · cases h

end OMA.Mo77855

theorem OMA.solution : type_of% @OMA.S_mo_77855.main := by
  refine ⟨⟨OMA.Mo77855.rank_lt, OMA.Mo77855.rank_bounded⟩, OMA.Mo77855.small_iff,
    OMA.Mo77855.scott_iff, OMA.Mo77855.kripke_example, ?_⟩
  intro z hz
  have h := hz (z - 1)
  omega
