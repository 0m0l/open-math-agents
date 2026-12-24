import OMAStatements.S_mo_472338
import Mathlib

-- Problem: mo-472338
-- Upstream: https://mathoverflow.net/questions/472338
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_472338
namespace OMA.Aux_mo_472338

variable {P : ForcingPoset} {T : FSForcingTower P} {p q : P.Carrier}

lemma lower {i : Nat} {b : Bool} (h : P.le q p) (e : ForcesBit T p i b) :
    ForcesBit T q i b := by
  cases b
  · exact T.down0 h e
  · exact T.down1 h e

lemma snoc {s : List Bool} {b : Bool} (h : P.le q p) (e : ForcesSeq T p s)
    (f : ForcesBit T q s.length b) : ForcesSeq T q (s ++ [b]) := by
  intro i hi
  simp only [List.get_eq_getElem]
  by_cases a : i < s.length
  · rw [List.getElem_append_left a]
    exact lower h (e i a)
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have eq : i = s.length := by omega
    subst i
    simpa using f

lemma splitBit {n : Nat} (h : T.inStage n p) (b : Bool) :
    ∃ q, P.le q p ∧ T.inStage (n+1) q ∧ ForcesBit T q n b := by
  cases b
  · exact T.split0 h
  · exact T.split1 h

lemma forcePrefix {k : Nat} (h : T.inStage k p) (n : Nat) (hn : n ≤ k) :
    ∃ q, P.le q p ∧ T.inStage k q ∧ ∃ s : List Bool, s.length = n ∧ ForcesSeq T q s := by
  induction n with
  | zero => exact ⟨p, P.le_refl _, h, [], rfl, by simp [ForcesSeq]⟩
  | succ n ih =>
    obtain ⟨r, hr, hs, s, hl, hf⟩ := ih (by omega)
    obtain ⟨q, hq, ht, hb⟩ := T.decide_in_stage (n := n) hn hs
    rw [← hl] at hb
    rcases hb with hb | hb
    · exact ⟨q, P.le_trans hq hr, ht, s ++ [false], by simp [hl], snoc hq hf hb⟩
    · exact ⟨q, P.le_trans hq hr, ht, s ++ [true], by simp [hl], snoc hq hf hb⟩

lemma extendSeq {s : List Bool} (h : T.inStage s.length p) (e : ForcesSeq T p s)
    (u : List Bool) : ∃ q, P.le q p ∧ ForcesSeq T q (s ++ u) := by
  induction u generalizing p s with
  | nil => exact ⟨p, P.le_refl _, by simpa using e⟩
  | cons b u ih =>
    obtain ⟨r, hr, ht, hf⟩ := splitBit h b
    obtain ⟨q, hq, he⟩ := ih (s := s ++ [b]) (p := r) (by simpa using ht) (snoc hr e hf)
    exact ⟨q, P.le_trans hq hr, by simpa using he⟩

lemma segment (c : Nat → Bool) (s : List Bool)
    (h : ∀ i (hi : i < s.length), s[i] = c i) : initSeg c s.length = s := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s b ih =>
    have e := ih fun i hi => by
      rw [← List.getElem_append_left (bs := [b]) hi]
      apply h
      simp; omega
    have f : b = c s.length := by simpa using h s.length (by simp)
    simp [initSeg, e, f]

def stage (R : Nat → ForcingPoset) (k : Nat) (p : FSProdElem R) :=
  ∀ i, k ≤ i → p.val i = (R i).top

lemma replaceAt {R : Nat → ForcingPoset} {n k : Nat} {a : FSProdElem R}
    (hn : n < k) (ha : stage R k a) (v : (R n).Carrier) (hv : (R n).le v (a.val n)) :
    ∃ b : FSProdElem R, (fsProdPoset R).le b a ∧ stage R k b ∧ b.val n = v := by
  have hs : ∀ i, k ≤ i → Function.update a.val n v i = (R i).top := by
    intro i hi
    rw [Function.update_of_ne (show i ≠ n by omega), ha i hi]
  refine ⟨⟨Function.update a.val n v, k, hs⟩, ?_, hs, Function.update_self ..⟩
  intro i
  change (R i).le (Function.update a.val n v i) (a.val i)
  by_cases e : i = n
  · subst i
    simpa using hv
  · rw [Function.update_of_ne e]
    exact (R i).le_refl _

def productTower (Q : Nat → NontrivialForcingPoset) :
    FSForcingTower (fsProdPoset (fun n => (Q n).toForcingPoset)) where
  inStage := stage _
  inStage_mono h hp i hi := hp i (h.trans hi)
  finite_support p := p.supp_bound
  F0 n p := (Q n).le (p.val n) (Q n).witness0
  F1 n p := Incompat (Q n).toForcingPoset (p.val n) (Q n).witness0
  disjoint n p h := h.2 ⟨_, (Q n).le_refl _, h.1⟩
  down0 := by
    intro n p q h e
    exact (Q n).le_trans (h n) e
  down1 := by
    intro n p q h e
    rintro ⟨r, hr, hw⟩
    exact e ⟨r, (Q n).le_trans hr (h n), hw⟩
  decide_in_stage := by
    intro n k p hn hp
    by_cases h : Compat (Q n).toForcingPoset (p.val n) (Q n).witness0
    · obtain ⟨v, hv, hw⟩ := h
      obtain ⟨q, hq, hs, he⟩ := replaceAt hn hp v hv
      exact ⟨q, hq, hs, .inl (by rw [he]; exact hw)⟩
    · exact ⟨p, fun i => (Q i).le_refl _, hp, .inr h⟩
  split0 := by
    intro n p hp
    have hs : stage (fun i => (Q i).toForcingPoset) (n+1) p :=
      fun i hi => hp i (by omega)
    obtain ⟨q, hq, ht, he⟩ := replaceAt (Nat.lt_succ_self n) hs (Q n).witness0
      (by rw [hp n le_rfl]; exact (Q n).le_top _)
    exact ⟨q, hq, ht, by rw [he]; exact (Q n).le_refl _⟩
  split1 := by
    intro n p hp
    have hs : stage (fun i => (Q i).toForcingPoset) (n+1) p :=
      fun i hi => hp i (by omega)
    obtain ⟨q, hq, ht, he⟩ := replaceAt (Nat.lt_succ_self n) hs (Q n).witness1
      (by rw [hp n le_rfl]; exact (Q n).le_top _)
    refine ⟨q, hq, ht, ?_⟩
    rw [he]
    rintro ⟨r, h1, h0⟩
    exact (Q n).incompat_witnesses ⟨r, h0, h1⟩

end OMA.Aux_mo_472338

open OMA.Aux_mo_472338

theorem OMA.solution : type_of% @OMA.S_mo_472338.main := by
  refine ⟨?_, fun Q => ⟨productTower Q, fun _ _ => Iff.rfl⟩, ?_⟩
  · intro P T
    refine ⟨?_, ?_, ?_⟩
    · intro D hd p
      obtain ⟨k, hk⟩ := T.finite_support p
      obtain ⟨q, hq, ht, s, hl, hf⟩ := forcePrefix hk k le_rfl
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hd s
      obtain ⟨r, hr, he⟩ := extendSeq (by rw [hl]; exact ht) hf u
      exact ⟨r, P.le_trans hr hq, _, hu, he⟩
    · intro x p
      obtain ⟨k, hk⟩ := T.finite_support p
      obtain ⟨q, hq, _, hf⟩ := splitBit hk (!x k)
      exact ⟨q, hq, k, hf⟩
    · intro G family hg hd hm
      have bits : ∀ n, ∃ b, ∃ p, G p ∧ ForcesBit T p n b := by
        intro n
        obtain ⟨p, hp, h | h⟩ := hd n
        · exact ⟨false, p, hp, h⟩
        · exact ⟨true, p, hp, h⟩
      choose c hc using bits
      have uniqueBit : ∀ n b, (∃ p, G p ∧ ForcesBit T p n b) → b = c n := by
        rintro n b ⟨p, hp, hb⟩
        obtain ⟨q, hq, he⟩ := hc n
        obtain ⟨r, _, hr, ht⟩ := hg.directed hp hq
        have a := lower hr hb
        have d := lower ht he
        cases b <;> cases eq : c n <;> rw [eq] at d <;> try rfl
        · exact False.elim (T.disjoint n r ⟨a, d⟩)
        · exact False.elim (T.disjoint n r ⟨d, a⟩)
      refine ⟨c, hc, fun y hy => funext fun n => uniqueBit n _ (hy n), ?_⟩
      intro D hD
      obtain ⟨p, hp, s, hs, hf⟩ := hm D hD
      refine ⟨s.length, ?_⟩
      rw [segment c s (fun i hi => uniqueBit i _ ⟨p, hp, hf i hi⟩)]
      exact hs
  · intro S
    have strict : ∀ {n k : Nat}, n < k → S.lt (S.cofinal n) (S.cofinal k) := by
      intro n k h
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases e : n = k
        · subst n
          exact S.cofinal_strict k
        · exact S.lt_trans (ih (by omega)) (S.cofinal_strict k)
    refine ⟨{
      inStage := fun n => S.stage (S.cofinal n)
      inStage_mono := ?_
      finite_support := ?_
      F0 := S.stepF0
      F1 := S.stepF1
      disjoint := S.step_disjoint
      down0 := S.step_down0
      down1 := S.step_down1
      decide_in_stage := fun h => S.step_decide (strict h)
      split0 := S.step_split0
      split1 := S.step_split1
    }, rfl, rfl⟩
    · intro m n p h hp
      rcases h.eq_or_lt with rfl | hl
      · exact hp
      · exact S.stage_mono (strict hl) hp
    · intro p
      obtain ⟨i, hi⟩ := S.finite_support p
      obtain ⟨n, hn⟩ := S.cofinal_unbounded i
      exact ⟨n, S.stage_mono hn hi⟩
