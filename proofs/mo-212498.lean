import OMAStatements.S_mo_212498
import Mathlib

namespace OMA_H_S
open OMA.S_mo_212498

lemma inv1 {T N : Type} {A : N} {w : List (Symbol T N)} {rest s t}
    (h : SCRewrites ((A, w) :: rest) s t) :
    ∃ p u v, s = p ++ Symbol.nonterminal A :: u ∧ t = p ++ w ++ v ∧ SCRewrites rest u v := by
  cases h with
  | cons _ _ _ p u v h => exact ⟨p, u, v, by simp, rfl, h⟩

lemma inv0 {T N : Type} {s t : List (Symbol T N)} (h : SCRewrites [] s t) : s = t := by
  cases h; rfl

lemma one {T N : Type} (A : N) (w p u : List (Symbol T N)) :
    SCRewrites [(A, w)] (p ++ Symbol.nonterminal A :: u) (p ++ w ++ u) := by
  have := SCRewrites.cons A w [] p u u (SCRewrites.nil u)
  simpa using this

lemma split {α : Type} (x : α) : ∀ (l1 l2 p u : List α), x ∉ l1 → x ∉ l2 →
    l1 ++ x :: l2 = p ++ x :: u → p = l1 ∧ u = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 p u _ h2 h
    cases p with
    | nil => simp at h; exact ⟨rfl, h.symm⟩
    | cons y p =>
      simp at h
      exact absurd (h.2 ▸ by simp : x ∈ l2) h2
  | cons z l1 ih =>
    intro l2 p u h1 h2 h
    simp only [List.mem_cons, not_or] at h1
    cases p with
    | nil => simp at h; exact absurd h.1.symm h1.1
    | cons y p =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨a, b⟩ := ih l2 p u h1.2 h2 h.2
      exact ⟨by rw [a, h.1], b⟩

abbrev ta : Symbol Tm Nt := Symbol.terminal Tm.a
abbrev tb : Symbol Tm Nt := Symbol.terminal Tm.b
abbrev tc : Symbol Tm Nt := Symbol.terminal Tm.c
abbrev nA : Symbol Tm Nt := Symbol.nonterminal Nt.A
abbrev nB : Symbol Tm Nt := Symbol.nonterminal Nt.B
abbrev nC : Symbol Tm Nt := Symbol.nonterminal Nt.C

def F (n : ℕ) : List (Symbol Tm Nt) :=
  List.replicate n ta ++ nA :: (List.replicate n tb ++ nB :: (List.replicate n tc ++ [nC]))

def W (n : ℕ) : List (Symbol Tm Nt) :=
  List.replicate n ta ++ (List.replicate n tb ++ List.replicate n tc)

lemma three (x y z p q r : List (Symbol Tm Nt)) :
    SCRewrites [(Nt.A, x), (Nt.B, y), (Nt.C, z)] (p ++ nA :: (q ++ nB :: (r ++ [nC])))
      (p ++ x ++ (q ++ y ++ (r ++ z ++ []))) := by
  have h := SCRewrites.cons Nt.A x _ p _ _ (SCRewrites.cons Nt.B y _ q _ _
    (SCRewrites.cons Nt.C z _ r _ _ (SCRewrites.nil ([] : List (Symbol Tm Nt)))))
  simpa using h

lemma inv3 (x y z : List (Symbol Tm Nt)) (n : ℕ) (t)
    (h : SCRewrites [(Nt.A, x), (Nt.B, y), (Nt.C, z)] (F n) t) :
    t = List.replicate n ta ++ x ++ (List.replicate n tb ++ y ++ (List.replicate n tc ++ z)) := by
  obtain ⟨p, u, v, e1, e2, h⟩ := inv1 h
  obtain ⟨rfl, rfl⟩ := split nA _ _ p u (by simp [List.mem_replicate])
    (by simp [List.mem_replicate]) e1
  obtain ⟨p', u', v', e1, e3, h⟩ := inv1 h
  obtain ⟨rfl, rfl⟩ := split nB _ _ p' u' (by simp [List.mem_replicate])
    (by simp [List.mem_replicate]) e1
  obtain ⟨p'', u'', v'', e1, e4, h⟩ := inv1 h
  obtain ⟨rfl, rfl⟩ := split nC _ _ p'' u'' (by simp [List.mem_replicate])
    (by simp) e1
  have := inv0 h
  subst this e4 e3 e2
  simp

lemma step2 (n : ℕ) : List.replicate n ta ++ [ta, nA] ++ (List.replicate n tb ++ [tb, nB] ++
    (List.replicate n tc ++ [tc, nC])) = F (n+1) := by
  simp only [F, List.replicate_succ' (n := n)]
  simp

lemma step3 (n : ℕ) : List.replicate n ta ++ [ta] ++ (List.replicate n tb ++ [tb] ++
    (List.replicate n tc ++ [tc])) = W (n+1) := by
  simp only [W, List.replicate_succ' (n := n)]

lemma mapW (n : ℕ) : (List.replicate n Tm.a ++ (List.replicate n Tm.b ++ List.replicate n Tm.c)).map
    (Symbol.terminal : Tm → Symbol Tm Nt) = W n := by
  simp [W]

def I (s : List (Symbol Tm Nt)) : Prop :=
  s = [Symbol.nonterminal Nt.S] ∨ (∃ n, s = F n) ∨ ∃ n, 1 ≤ n ∧ s = W n

lemma noNT (n : ℕ) (X : Nt) : Symbol.nonterminal X ∉ W n := by
  simp [W, List.mem_replicate]

lemma pres (s t) (hs : I s) (h : abcGrammar.Produces s t) : I t := by
  obtain ⟨r, hr, h⟩ := h
  change r ∈ abcRules at hr
  change List (Symbol Tm Nt) at s t
  change SCRewrites (T := Tm) (N := Nt) r s t at h
  replace hr : r = [(Nt.S, [nA, nB, nC])] ∨ r = [(Nt.A, [ta, nA]), (Nt.B, [tb, nB]), (Nt.C, [tc, nC])]
      ∨ r = [(Nt.A, [ta]), (Nt.B, [tb]), (Nt.C, [tc])] := by
    rcases List.mem_cons.1 hr with e | hr
    · exact Or.inl e
    rcases List.mem_cons.1 hr with e | hr
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (List.mem_singleton.1 hr))
  rcases hs with rfl | ⟨n, rfl⟩ | ⟨n, _, rfl⟩
  · rcases hr with rfl | rfl | rfl
    · obtain ⟨p, u, v, e1, rfl, h'⟩ := inv1 h
      have := inv0 h'
      subst this
      obtain ⟨rfl, rfl⟩ := split (Symbol.nonterminal Nt.S) [] [] p u (by simp) (by simp) e1
      exact Or.inr (Or.inl ⟨0, rfl⟩)
    all_goals
      obtain ⟨p, u, v, e1, _, _⟩ := inv1 h
      have : nA ∈ [(Symbol.nonterminal Nt.S : Symbol Tm Nt)] := by rw [e1]; simp
      simp at this
  · rcases hr with rfl | rfl | rfl
    · obtain ⟨p, u, v, e1, _, _⟩ := inv1 h
      have : (Symbol.nonterminal Nt.S : Symbol Tm Nt) ∈ F n := by rw [e1]; simp
      simp [F, List.mem_replicate] at this
    · rw [inv3 _ _ _ n t h, step2]
      exact Or.inr (Or.inl ⟨_, rfl⟩)
    · rw [inv3 _ _ _ n t h, step3]
      exact Or.inr (Or.inr ⟨_, by omega, rfl⟩)
  · rcases hr with rfl | rfl | rfl
    all_goals
      obtain ⟨p, u, v, e1, _, _⟩ := inv1 h
      have key : ∀ X : Nt, W n = p ++ Symbol.nonterminal X :: u → False := fun X e =>
        noNT n X (by rw [e]; exact List.mem_append_right _ List.mem_cons_self)
      exact (key _ e1).elim

lemma reachF (n : ℕ) : Relation.ReflTransGen abcGrammar.Produces
    [Symbol.nonterminal abcGrammar.initial] (F n) := by
  induction n with
  | zero =>
    refine Relation.ReflTransGen.single ⟨[(Nt.S, [nA, nB, nC])], ?_, ?_⟩
    · exact List.Mem.head _
    · exact one (T := Tm) Nt.S [nA, nB, nC] [] []
  | succ n ih =>
    refine ih.tail ⟨[(Nt.A, [ta, nA]), (Nt.B, [tb, nB]), (Nt.C, [tc, nC])], ?_, ?_⟩
    · exact List.Mem.tail _ (List.Mem.head _)
    · have := three [ta, nA] [tb, nB] [tc, nC] (List.replicate n ta) (List.replicate n tb)
        (List.replicate n tc)
      rw [List.append_nil, step2] at this
      exact this

end OMA_H_S

open OMA.S_mo_212498 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_212498.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T g
    let G : SCGrammar T := ⟨g.NT, g.initial, g.rules.toList.map (fun r => [(r.input, r.output)])⟩
    refine ⟨G, ?_, ?_⟩
    · intro w
      have e : G.Produces = g.Produces := by
        funext u v
        apply propext
        constructor
        · rintro ⟨r, hr, h⟩
          obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
          obtain ⟨p, q, v', e1, e2, h⟩ := inv1 h
          have := inv0 h
          subst this
          refine ⟨r', Finset.mem_toList.1 hr', ?_⟩
          rw [ContextFreeRule.rewrites_iff]
          exact ⟨p, q, by simpa using e1, e2⟩
        · rintro ⟨r, hr, h⟩
          rw [ContextFreeRule.rewrites_iff] at h
          obtain ⟨p, q, e1, e2⟩ := h
          refine ⟨[(r.input, r.output)], List.mem_map.2 ⟨r, Finset.mem_toList.2 hr, rfl⟩, ?_⟩
          subst e1 e2
          have := one (T := T) r.input r.output p q
          simpa using this
      show Relation.ReflTransGen G.Produces _ _ ↔ _
      rw [e, ContextFreeGrammar.mem_language_iff]
    · intro h r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      refine ⟨by simp, ?_⟩
      intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      exact h r' (Finset.mem_toList.1 hr')
  · show ∀ r ∈ abcRules, r ≠ [] ∧ ∀ q ∈ r, q.2 ≠ []
    refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2
      ⟨?_, List.forall_mem_nil _⟩⟩⟩
    all_goals
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      repeat' (refine List.forall_mem_cons.2 ⟨List.cons_ne_nil _ _, ?_⟩)
      exact List.forall_mem_nil _
  · intro w
    constructor
    · intro h
      have key : ∀ s, Relation.ReflTransGen abcGrammar.Produces
          [Symbol.nonterminal abcGrammar.initial] s → I s := by
        intro s hs
        induction hs with
        | refl => exact Or.inl rfl
        | tail _ h ih => exact pres _ _ ih h
      rcases key _ h with e | ⟨n, e⟩ | ⟨n, hn, e⟩
      · have : (Symbol.nonterminal Nt.S : Symbol Tm Nt) ∈ w.map Symbol.terminal := by
          change w.map Symbol.terminal = [Symbol.nonterminal Nt.S] at e
          rw [e]; simp
        simp at this
      · have : nA ∈ w.map Symbol.terminal := by
          change w.map Symbol.terminal = F n at e
          rw [e]; simp [F]
        simp at this
      · refine ⟨n, hn, ?_⟩
        rw [← mapW] at e
        exact List.map_injective_iff.2 (fun _ _ h => Symbol.terminal.inj h) e
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      show Relation.ReflTransGen _ _ _
      refine (reachF m).tail ⟨[(Nt.A, [ta]), (Nt.B, [tb]), (Nt.C, [tc])], ?_, ?_⟩
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      · have := three [ta] [tb] [tc] (List.replicate m ta) (List.replicate m tb)
          (List.replicate m tc)
        rw [List.append_nil, step3, ← mapW] at this
        exact this
