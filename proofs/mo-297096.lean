import OMAStatements.S_mo_297096
import Mathlib

-- Problem: mo-297096
-- Upstream: https://mathoverflow.net/questions/297096
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_297096
open OMA.S_mo_297096

lemma characterize (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (k : O.Ord)
    (r : IsRegularIn O M k) (p : PairingOn O k) :
    KappaLtKappaEq O M k ↔ BoundedExpLe O M k := by
  constructor
  · rintro ⟨e, he⟩ t a ht ha
    exact ⟨e, fun g hg b => he t ht g hg fun x hx => O.lt_trans (b x hx) ha⟩
  intro h
  have aux : ∀ t a : O.Ord, ∃ e : O.Ord → O.Ord → O.Ord,
      O.lt t k → O.lt a k → ∀ g, M g → (∀ x, O.lt x t → O.lt (g x) a) →
        ∃ i, O.lt i k ∧ ∀ x, O.lt x t → e i x = g x := by
    intro t a
    by_cases b : O.lt t k ∧ O.lt a k
    · obtain ⟨e, he⟩ := h t a b.1 b.2
      exact ⟨e, fun _ _ => he⟩
    exact ⟨fun _ _ => k, fun ht ha => (b ⟨ht, ha⟩).elim⟩
  choose e he using aux
  refine ⟨fun i => e (p.fst i) (p.fst (p.snd i)) (p.snd (p.snd i)), ?_⟩
  intro t ht g hg b
  have bound : ∃ a, O.lt a k ∧ ∀ x, O.lt x t → O.lt (g x) a := by
    by_contra! hn
    exact r.2 t ht ⟨g, hg, b, hn⟩
  obtain ⟨a, ha, ba⟩ := bound
  obtain ⟨i, hi, eq⟩ := he t a ht ha g hg ba
  have hai := p.pair_lt ha hi
  refine ⟨p.pair t (p.pair a i), p.pair_lt ht hai, ?_⟩
  dsimp only
  rw [p.fst_pair ht hai, p.snd_pair ht hai, p.fst_pair ha hi, p.snd_pair ha hi]
  exact eq

abbrev SeqCode := Σ n : ℕ, Fin n → (ℕ ⊕ ℕ)

def readSeq (i x : ℕ ⊕ ℕ) : ℕ ⊕ ℕ :=
  match i, x with
  | .inl j, .inl m =>
    match (Encodable.decode j : Option SeqCode) with
    | some s => if h : m < s.1 then s.2 ⟨m, h⟩ else .inl 0
    | none => .inl 0
  | _, _ => .inl 0

lemma enumerate (M : (omegaPlusOmega.Ord → omegaPlusOmega.Ord) → Prop) :
    KappaLtKappaEq omegaPlusOmega M (.inr 0) := by
  refine ⟨readSeq, ?_⟩
  rintro (n | n) hn g _ _
  · let s : SeqCode := ⟨n, fun i => g (.inl i.val)⟩
    refine ⟨.inl (Encodable.encode s), trivial, ?_⟩
    rintro (m | m) hm
    · change m < n at hm
      simp [readSeq, Encodable.encodek, s, hm]
    · exact False.elim hm
  · exact (Nat.not_lt_zero n hn).elim

def projNat : ℕ ⊕ ℕ → ℕ
  | .inl n => n
  | .inr _ => 0

lemma boundNat (f : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (n : ℕ) :
    ∃ b : ℕ, ∀ x, omegaPlusOmegaLt x (.inl n) → projNat (f x) < b := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i : Fin n => projNat (f (.inl i.val)))).bddAbove
  refine ⟨b+1, ?_⟩
  rintro (m | m) hm
  · exact Nat.lt_succ_of_le (hb ⟨⟨m, hm⟩, rfl⟩)
  · exact False.elim hm

def collapse : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | .inl 0 => .inr 0
  | .inl (n+1) => .inl n
  | .inr _ => .inl 0

lemma concrete : IsFakeWitness omegaPlusOmega (fun _ => True) (.inr 0) (.inr 2) := by
  have card : IsCardIn omegaPlusOmega (fun _ => True) (.inr 0) := by
    refine ⟨trivial, ?_⟩
    rintro (n | n) hn ⟨f, _, hf⟩
    · obtain ⟨b, hb⟩ := boundNat f n
      obtain ⟨x, hx, ex⟩ := hf (.inl b) trivial
      have h := hb x hx
      rw [ex] at h
      exact Nat.lt_irrefl b h
    · exact Nat.not_lt_zero n hn
  refine ⟨⟨Nat.zero_lt_succ 1, card, ?_⟩, card, ?_⟩
  · rintro (n | n) hn hn'
    · exact False.elim hn
    change 0 < n at hn
    change n < 2 at hn'
    obtain rfl : n = 1 := by omega
    refine ⟨collapse, trivial, ?_⟩
    rintro (m | m) hm
    · exact ⟨.inl (m+1), trivial, rfl⟩
    change m < 1 at hm
    obtain rfl : m = 0 := by omega
    exact ⟨.inl 0, trivial, rfl⟩
  · rintro (n | n) hn ⟨f, _, hf, hc⟩
    · obtain ⟨b, hb⟩ := boundNat f n
      obtain ⟨x, hx, h⟩ := hc (.inl b) trivial
      have lt := hb x hx
      have fin := hf x hx
      apply h
      generalize f x = y at lt fin ⊢
      cases y with
      | inl m => exact lt
      | inr m => exact (Nat.not_lt_zero m fin).elim
    · exact Nat.not_lt_zero n hn

end OMA.Aux_mo_297096

open OMA.S_mo_297096 OMA.Aux_mo_297096

theorem OMA.solution : type_of% @OMA.S_mo_297096.main := by
  refine ⟨⟨fun _ _ _ _ w => w.1, characterize⟩, ?_, ⟨?_, ?_⟩, ?_,
    ⟨concrete, enumerate _⟩, ?_⟩
  · intro O M N k l sub fake coll
    have card : IsCardIn O N k := by
      refine ⟨fake.2.1.1, ?_⟩
      rintro a ha ⟨f, hf, s⟩
      exact fake.2.1.2 a ha ⟨f, sub f hf, s⟩
    have reg : IsRegularIn O N k := by
      refine ⟨card, ?_⟩
      rintro t ht ⟨f, hf, c⟩
      exact fake.2.2 t ht ⟨f, sub f hf, c⟩
    have fn : IsFakeWitness O N k l := ⟨⟨fake.1.1, card, coll⟩, reg⟩
    exact ⟨fn, fun p b => ⟨fn, (characterize O N k reg p).mpr b⟩⟩
  · intro O V M m l k sub suc sing fake
    rcases O.lt_trichotomy k m with h | rfl | h
    · obtain ⟨f, hf, s⟩ := fake.1.2.2 m h suc.2.1
      exact (sing.1.2 k h ⟨f, sub f hf, s⟩).elim
    · obtain ⟨t, ht, c⟩ := sing.2
      exact Or.inl ⟨rfl, t, ht, c, fake.2.2 t ht⟩
    · exact Or.inr ⟨h, fake.1.1, suc.2.2.2 k h fake.1.1, fake.2.1.2 m h⟩
  · rintro O V M m l sub suc ⟨t, ht, c⟩ coll k
    have no : ¬ IsFakeWitness O M k l := by
      intro fake
      rcases O.lt_trichotomy k m with h | rfl | h
      · obtain ⟨f, hf, s⟩ := fake.1.2.2 m h suc.2.1
        exact suc.2.2.1.2 k h ⟨f, sub f hf, s⟩
      · exact fake.2.2 t ht c
      · exact fake.2.1.2 m h (coll k h fake.1.1)
    exact ⟨no, fun w => no w.1⟩
  · exact fun M fake => ⟨fake, enumerate M⟩
  · rintro O M k l one fake ⟨t, ht, no⟩ ⟨_, e, he⟩
    apply no
    refine ⟨e, ?_⟩
    intro g hg b
    apply he t ht g hg
    intro x hx
    rcases b x hx with h | h
    · rw [h]
      exact fake.2.1.1
    · rw [h]
      exact one
