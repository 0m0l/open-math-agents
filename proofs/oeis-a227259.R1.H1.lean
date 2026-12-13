import OMAReductions.R_oeis_a227259_R1

/-!
# OEIS A227259: Automaton Equivalence Proof of `arrayCount n = ternaryCount n`

We prove `OMA.R_oeis_a227259_R1.H1` by:
1. Encoding `actualImage` as a 32-state NFA tracking `(lastRow, col01Strict, col12Strict)`.
2. Determinizing to its exact 18-state reachable DFA and quotienting to a 6-state minimal DFA
   (both verified by finite kernel `decide`).
3. Deriving the length-`n` counting recurrences for both the 6-state DFA and `ternaryCount n`
   via head/tail splitting on `Fin (n + 1) → α`, and proving their equality by simultaneous
   induction on `n`.
-/

namespace OMA.P_oeis_a227259_R1_H1

open OMA.S_oeis_a227259
open Finset

abbrev NFAState := Row × Bool × Bool

private def nextFlag (c : Bool) (a b : Fin 2) : Option Bool :=
  if c then some true
  else if a.val < b.val then some true
  else if a.val == b.val then some false
  else none

private def nfaInit : NFAState → Bool
  | (r, c01, c12) =>
    nextFlag false (bits r 0) (bits r 1) == some c01 &&
    nextFlag false (bits r 1) (bits r 2) == some c12

private def nfaEdge (st : NFAState) (sym : Symbol) (st' : NFAState) : Bool :=
  match st, st' with
  | (r, c01, c12), (s, c01', c12') =>
    decide (r.val ≤ s.val) &&
    (label r s == sym) &&
    (nextFlag c01 (bits s 0) (bits s 1) == some c01') &&
    (nextFlag c12 (bits s 1) (bits s 2) == some c12')

private lemma rowLex_iff_le (r s : Row) : rowLex r s ↔ r.val ≤ s.val := by
  fin_cases r <;> fin_cases s <;> simp [rowLex, lexLE, bits]

private def acceptNFA : NFAState → List Symbol → Prop
  | _, [] => True
  | st, sym :: w => ∃ st' : NFAState, nfaEdge st sym st' = true ∧ acceptNFA st' w

private lemma nextFlag_iff (c : Bool) (a b : Fin 2) (xs ys : List ℕ) :
    (c = true ∨ lexLE (a.val :: xs) (b.val :: ys)) ↔
    ∃ c', nextFlag c a b = some c' ∧ (c' = true ∨ lexLE xs ys) := by
  cases c <;> fin_cases a <;> fin_cases b <;> simp [nextFlag, lexLE]

private lemma acceptNFA_iff (r : Row) (c01 c12 : Bool) (w : List Symbol) :
    acceptNFA (r, c01, c12) w ↔
    ∃ tail : List Row, tail.length = w.length ∧
      rowsOrdered (r :: tail) ∧
      (c01 = true ∨ lexLE (column tail 0) (column tail 1)) ∧
      (c12 = true ∨ lexLE (column tail 1) (column tail 2)) ∧
      thresholds (r :: tail) = w := by
  induction w generalizing r c01 c12 with
  | nil =>
    constructor
    · intro _
      refine ⟨[], rfl, trivial, Or.inr trivial, Or.inr trivial, rfl⟩
    · intro _
      trivial
  | cons sym w ih =>
    constructor
    · rintro ⟨⟨s, c01', c12'⟩, hedge, hacc⟩
      simp only [nfaEdge, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
      obtain ⟨⟨⟨hrs, hlab⟩, hc01⟩, hc12⟩ := hedge
      obtain ⟨tail, hlen, hord, h01, h12, hthr⟩ := (ih s c01' c12').mp hacc
      refine ⟨s :: tail, by simp [hlen], ⟨(rowLex_iff_le r s).mpr hrs, hord⟩, ?_, ?_, ?_⟩
      · exact (nextFlag_iff c01 (bits s 0) (bits s 1) _ _).mpr ⟨c01', hc01, h01⟩
      · exact (nextFlag_iff c12 (bits s 1) (bits s 2) _ _).mpr ⟨c12', hc12, h12⟩
      · simp [thresholds, hlab, hthr]
    · rintro ⟨tail, hlen, hord, h01, h12, hthr⟩
      cases tail with
      | nil => simp at hlen
      | cons s tail' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        obtain ⟨hrs, hord'⟩ := hord
        simp only [thresholds, List.cons.injEq] at hthr
        obtain ⟨hlab, hthr'⟩ := hthr
        obtain ⟨c01', hc01, h01'⟩ := (nextFlag_iff c01 (bits s 0) (bits s 1) _ _).mp h01
        obtain ⟨c12', hc12, h12'⟩ := (nextFlag_iff c12 (bits s 1) (bits s 2) _ _).mp h12
        refine ⟨(s, c01', c12'), ?_, (ih s c01' c12').mpr ⟨tail', hlen, hord', h01', h12', hthr'⟩⟩
        simp only [nfaEdge, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨⟨(rowLex_iff_le r s).mp hrs, hlab⟩, hc01⟩, hc12⟩

private lemma actualImage_iff_nfa (w : List Symbol) :
    actualImage w ↔ ∃ st : NFAState, nfaInit st = true ∧ acceptNFA st w := by
  constructor
  · rintro ⟨rs, hlen, hord, ⟨h01, h12⟩, hthr⟩
    cases rs with
    | nil => simp at hlen
    | cons r tail =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h01' : false = true ∨ lexLE (column (r :: tail) 0) (column (r :: tail) 1) := Or.inr h01
      have h12' : false = true ∨ lexLE (column (r :: tail) 1) (column (r :: tail) 2) := Or.inr h12
      obtain ⟨c01, hc01, h01t⟩ := (nextFlag_iff false (bits r 0) (bits r 1) _ _).mp h01'
      obtain ⟨c12, hc12, h12t⟩ := (nextFlag_iff false (bits r 1) (bits r 2) _ _).mp h12'
      refine ⟨(r, c01, c12), ?_, (acceptNFA_iff r c01 c12 w).mpr ⟨tail, hlen, hord, h01t, h12t, hthr⟩⟩
      simp [nfaInit, hc01, hc12]
  · rintro ⟨⟨r, c01, c12⟩, hinit, hacc⟩
    simp only [nfaInit, Bool.and_eq_true, beq_iff_eq] at hinit
    obtain ⟨hc01, hc12⟩ := hinit
    obtain ⟨tail, hlen, hord, h01t, h12t, hthr⟩ := (acceptNFA_iff r c01 c12 w).mp hacc
    have h01 : lexLE (column (r :: tail) 0) (column (r :: tail) 1) := by
      have h := (nextFlag_iff false (bits r 0) (bits r 1) _ _).mpr ⟨c01, hc01, h01t⟩
      simpa [column] using h
    have h12 : lexLE (column (r :: tail) 1) (column (r :: tail) 2) := by
      have h := (nextFlag_iff false (bits r 1) (bits r 2) _ _).mpr ⟨c12, hc12, h12t⟩
      simpa [column] using h
    exact ⟨r :: tail, by simp [hlen], hord, ⟨h01, h12⟩, hthr⟩

private def dfaMembersList : Fin 18 → List NFAState
  | 0 => [(0, false, false), (1, false, true), (3, true, false), (7, false, false)]
  | 1 => [(7, false, false), (7, true, false)]
  | 2 => [(3, true, false), (3, true, true), (5, true, true), (7, false, true)]
  | 3 => [(0, false, false), (1, false, true), (2, true, true), (3, true, false),
          (4, true, false), (6, false, true), (7, false, false)]
  | 4 => [(6, true, true), (7, false, true), (7, true, false), (7, true, true)]
  | 5 => [(6, true, true)]
  | 6 => [(3, true, false), (3, true, true), (5, true, true)]
  | 7 => [(4, true, false), (4, true, true), (5, true, true)]
  | 8 => [(7, false, false), (7, false, true), (7, true, false), (7, true, true)]
  | 9 => [(6, false, true), (6, true, true), (7, true, false)]
  | 10 => [(0, false, false), (1, false, true), (2, true, true), (3, true, false),
           (4, true, false), (4, true, true), (5, true, true), (6, false, true), (7, false, false)]
  | 11 => [(7, false, true), (7, true, false), (7, true, true)]
  | 12 => [(7, true, true)]
  | 13 => [(6, true, true), (7, true, false), (7, true, true)]
  | 14 => [(6, false, true), (6, true, true)]
  | 15 => [(6, false, true), (6, true, true), (7, true, false), (7, true, true)]
  | 16 => [(7, true, false), (7, true, true)]
  | _ => [(7, false, true), (7, true, true)]

private def dfaMem (q : Fin 18) (st : NFAState) : Bool :=
  (dfaMembersList q).elem st

private def dfaStep : Fin 18 → Symbol → Option (Fin 18)
  | 0, 0 => some 1 | 0, 1 => none | 0, 2 => some 2 | 0, 3 => some 3
  | 1, 0 => some 1 | 1, _ => none
  | 2, 0 => some 4 | 2, 1 => some 5 | 2, 2 => some 6 | 2, 3 => some 7
  | 3, 0 => some 8 | 3, 1 => some 9 | 3, 2 => some 2 | 3, 3 => some 10
  | 4, 0 => some 11 | 4, 1 => some 5 | 4, _ => none
  | 5, 0 => some 12 | 5, 1 => some 5 | 5, _ => none
  | 6, 0 => some 13 | 6, 1 => some 5 | 6, 2 => some 6 | 6, 3 => some 7
  | 7, 0 => some 12 | 7, 1 => some 13 | 7, 2 => none | 7, 3 => some 7
  | 8, 0 => some 8 | 8, _ => none
  | 9, 0 => some 11 | 9, 1 => some 14 | 9, _ => none
  | 10, 0 => some 8 | 10, 1 => some 15 | 10, 2 => some 2 | 10, 3 => some 10
  | 11, 0 => some 11 | 11, _ => none
  | 12, 0 => some 12 | 12, _ => none
  | 13, 0 => some 16 | 13, 1 => some 5 | 13, _ => none
  | 14, 0 => some 17 | 14, 1 => some 14 | 14, _ => none
  | 15, 0 => some 11 | 15, 1 => some 14 | 15, _ => none
  | 16, 0 => some 16 | 16, _ => none
  | 17, 0 => some 17 | 17, _ => none
  | _, _ => none

private def allNFAStates : List NFAState :=
  (List.finRange 8).flatMap fun r =>
    [false, true].flatMap fun c01 =>
      [false, true].map fun c12 => (r, c01, c12)

private lemma mem_allNFAStates (st : NFAState) : st ∈ allNFAStates := by
  rcases st with ⟨r, c01, c12⟩
  simp only [allNFAStates, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨r, c01, ?_, c12, ?_, rfl⟩ <;> cases ‹Bool› <;> simp

private lemma dfaMem_zero (st : NFAState) : dfaMem 0 st = nfaInit st := by
  rcases st with ⟨r, c01, c12⟩
  revert r c01 c12
  decide

private lemma dfaMembersList_nonempty (q : Fin 18) : (dfaMembersList q).isEmpty = false := by
  revert q
  decide

private lemma dfaStep_spec (q : Fin 18) (sym : Symbol) (st' : NFAState) :
    (allNFAStates.any fun st => dfaMem q st && nfaEdge st sym st') =
    match dfaStep q sym with
    | some q' => dfaMem q' st'
    | none => false := by
  rcases st' with ⟨r', c01', c12'⟩
  revert q sym r' c01' c12'
  decide

private def acceptDFA : Fin 18 → List Symbol → Bool
  | _, [] => true
  | q, sym :: w =>
    match dfaStep q sym with
    | some q' => acceptDFA q' w
    | none => false

private lemma acceptDFA_iff (q : Fin 18) (w : List Symbol) :
    (∃ st : NFAState, dfaMem q st = true ∧ acceptNFA st w) ↔ acceptDFA q w = true := by
  induction w generalizing q with
  | nil =>
    simp only [acceptNFA, and_true, acceptDFA]
    have hne := dfaMembersList_nonempty q
    cases h : dfaMembersList q with
    | nil => simp [h] at hne
    | cons st tl =>
      exact ⟨fun _ => by simp, fun _ => ⟨st, by simp [dfaMem, h]⟩⟩
  | cons sym w ih =>
    simp only [acceptNFA, acceptDFA]
    cases hstep : dfaStep q sym with
    | none =>
      simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
      intro st hmem st' hedge _
      have hspec := dfaStep_spec q sym st'
      rw [hstep] at hspec
      have hany : (allNFAStates.any fun s => dfaMem q s && nfaEdge s sym st') = true :=
        List.any_eq_true.mpr ⟨st, mem_allNFAStates st, by simp [hmem, hedge]⟩
      rw [hany] at hspec
      cases hspec
    | some q' =>
      rw [← ih q']
      constructor
      · rintro ⟨st, hmem, st', hedge, hacc⟩
        have hspec := dfaStep_spec q sym st'
        rw [hstep] at hspec
        have hany : (allNFAStates.any fun s => dfaMem q s && nfaEdge s sym st') = true :=
          List.any_eq_true.mpr ⟨st, mem_allNFAStates st, by simp [hmem, hedge]⟩
        rw [hany] at hspec
        exact ⟨st', hspec.symm, hacc⟩
      · rintro ⟨st', hmem', hacc⟩
        have hspec : (allNFAStates.any fun s => dfaMem q s && nfaEdge s sym st') = true := by
          have h0 := dfaStep_spec q sym st'
          rw [hstep] at h0
          exact h0.trans hmem'
        obtain ⟨st, _, hboth⟩ := List.any_eq_true.mp hspec
        simp only [Bool.and_eq_true] at hboth
        exact ⟨st, hboth.1, st', hboth.2, hacc⟩

private def dfaQuot : Fin 18 → Fin 6
  | 0 => 0
  | 1 | 8 | 11 | 12 | 16 | 17 => 5
  | 4 | 5 | 9 | 13 | 14 | 15 => 4
  | 7 => 3
  | 2 | 6 => 2
  | 3 | 10 => 1
  | _ => 0

private def minStep : Fin 6 → Symbol → Option (Fin 6)
  | 0, 0 => some 5 | 0, 1 => none | 0, 2 => some 2 | 0, 3 => some 1
  | 1, 0 => some 5 | 1, 1 => some 4 | 1, 2 => some 2 | 1, 3 => some 1
  | 2, 0 => some 4 | 2, 1 => some 4 | 2, 2 => some 2 | 2, 3 => some 3
  | 3, 0 => some 5 | 3, 1 => some 4 | 3, 2 => none | 3, 3 => some 3
  | 4, 0 => some 5 | 4, 1 => some 4 | 4, _ => none
  | 5, 0 => some 5 | 5, _ => none

private lemma dfaQuot_comm (q : Fin 18) (sym : Symbol) :
    (dfaStep q sym).map dfaQuot = minStep (dfaQuot q) sym := by
  revert q sym
  decide

private def acceptMin : Fin 6 → List Symbol → Bool
  | _, [] => true
  | q, sym :: w =>
    match minStep q sym with
    | some q' => acceptMin q' w
    | none => false

private lemma acceptDFA_eq_acceptMin (q : Fin 18) (w : List Symbol) :
    acceptDFA q w = acceptMin (dfaQuot q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons sym w ih =>
    simp only [acceptDFA, acceptMin]
    have hc := dfaQuot_comm q sym
    cases h : dfaStep q sym with
    | none =>
      rw [h] at hc
      simp only [Option.map_none] at hc
      rw [← hc]
    | some q' =>
      rw [h] at hc
      simp only [Option.map_some] at hc
      rw [← hc]
      exact ih q'

private lemma actualImage_iff_acceptMin (w : List Symbol) :
    actualImage w ↔ acceptMin 0 w = true := by
  rw [actualImage_iff_nfa]
  have h0 : (∃ st : NFAState, nfaInit st = true ∧ acceptNFA st w) ↔
      (∃ st : NFAState, dfaMem 0 st = true ∧ acceptNFA st w) := by
    simp only [dfaMem_zero]
  rw [h0, acceptDFA_iff, acceptDFA_eq_acceptMin]
  rfl

private lemma card_filter_succ {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
    ∑ a : α, (Finset.univ.filter (fun f : Fin n → α => P (Fin.cons a f))).card := by
  have heq : (Finset.univ.filter P).card =
      (Finset.univ.filter (fun p : α × (Fin n → α) => P (Fin.cons p.1 p.2))).card := by
    refine Finset.card_bij' (fun f _ => (f 0, Fin.tail f)) (fun p _ => Fin.cons p.1 p.2)
      ?_ ?_ ?_ ?_
    · intro f hf
      simpa [Fin.cons_self_tail] using hf
    · intro p hp
      simpa using hp
    · intro f _
      simp [Fin.cons_self_tail]
    · intro p _
      simp
  rw [heq, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

private def sCount (q : Fin 6) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Symbol => acceptMin q (List.ofFn w) = true)).card

private lemma sCount_zero (q : Fin 6) : sCount q 0 = 1 := by
  unfold sCount
  have h : Finset.univ.filter (fun w : Fin 0 → Symbol => acceptMin q (List.ofFn w) = true) =
      Finset.univ := by
    ext w
    simp [acceptMin]
  rw [h, Finset.card_univ]
  simp [Fintype.card_fun]

private lemma sCount_succ (q : Fin 6) (n : ℕ) :
    sCount q (n + 1) =
    ∑ sym : Symbol, match minStep q sym with
      | some q' => sCount q' n
      | none => 0 := by
  unfold sCount
  rw [card_filter_succ]
  refine Finset.sum_congr rfl fun sym _ => ?_
  have hof : ∀ f : Fin n → Symbol,
      acceptMin q (List.ofFn (Fin.cons sym f)) =
      match minStep q sym with
      | some q' => acceptMin q' (List.ofFn f)
      | none => false := by
    intro f
    rw [List.ofFn_succ]
    simp [acceptMin]
  simp_rw [hof]
  cases minStep q sym with
  | none => simp
  | some q' => rfl

private def tCount (s n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 3 => (∑ i, (w i).val) ≤ s)).card

private lemma tCount_zero (s : ℕ) : tCount s 0 = 1 := by
  unfold tCount
  have h : Finset.univ.filter (fun w : Fin 0 → Fin 3 => (∑ i, (w i).val) ≤ s) =
      Finset.univ := by
    ext w
    simp
  rw [h, Finset.card_univ]
  simp [Fintype.card_fun]

private lemma tCount_succ (s n : ℕ) :
    tCount s (n + 1) =
    ∑ d : Fin 3, if d.val ≤ s then tCount (s - d.val) n else 0 := by
  unfold tCount
  rw [card_filter_succ]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hsum : ∀ f : Fin n → Fin 3,
      (∑ i : Fin (n + 1), ((Fin.cons d f : Fin (n + 1) → Fin 3) i).val) =
      d.val + ∑ i, (f i).val := by
    intro f
    rw [Fin.sum_univ_succ]
    simp
  simp_rw [hsum]
  split_ifs with hd
  · congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and]
    omega
  · have hemp : Finset.univ.filter (fun f : Fin n → Fin 3 => d.val + ∑ i, (f i).val ≤ s) = ∅ := by
      ext f
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      omega
    rw [hemp, Finset.card_empty]

private lemma sCount_eq_tCount (n : ℕ) :
    sCount 5 n = tCount 0 n ∧
    sCount 4 n = tCount 1 n ∧
    sCount 3 n = tCount 2 n ∧
    sCount 2 n + tCount 1 n = tCount 3 n + tCount 2 n ∧
    sCount 1 n + 1 = sCount 0 n + tCount 1 n ∧
    sCount 0 n = tCount 4 n := by
  induction n with
  | zero =>
    simp [sCount_zero, tCount_zero]
  | succ n ih =>
    obtain ⟨h5, h4, h3, h2, h1, h0⟩ := ih
    have hs5 : sCount 5 (n + 1) = sCount 5 n := by
      rw [sCount_succ, Fin.sum_univ_four]; rfl
    have hs4 : sCount 4 (n + 1) = sCount 5 n + sCount 4 n := by
      rw [sCount_succ, Fin.sum_univ_four]; simp [minStep]
    have hs3 : sCount 3 (n + 1) = sCount 5 n + sCount 4 n + sCount 3 n := by
      rw [sCount_succ, Fin.sum_univ_four]; simp [minStep]
    have hs2 : sCount 2 (n + 1) = sCount 4 n + sCount 4 n + sCount 2 n + sCount 3 n := by
      rw [sCount_succ, Fin.sum_univ_four]; simp [minStep]
    have hs1 : sCount 1 (n + 1) = sCount 5 n + sCount 4 n + sCount 2 n + sCount 1 n := by
      rw [sCount_succ, Fin.sum_univ_four]; simp [minStep]
    have hs0 : sCount 0 (n + 1) = sCount 5 n + sCount 2 n + sCount 1 n := by
      rw [sCount_succ, Fin.sum_univ_four]; simp [minStep]
    have ht0 : tCount 0 (n + 1) = tCount 0 n := by
      rw [tCount_succ, Fin.sum_univ_three]; simp
    have ht1 : tCount 1 (n + 1) = tCount 1 n + tCount 0 n := by
      rw [tCount_succ, Fin.sum_univ_three]; simp
    have ht2 : tCount 2 (n + 1) = tCount 2 n + tCount 1 n + tCount 0 n := by
      rw [tCount_succ, Fin.sum_univ_three]; simp
    have ht3 : tCount 3 (n + 1) = tCount 3 n + tCount 2 n + tCount 1 n := by
      rw [tCount_succ, Fin.sum_univ_three]; simp
    have ht4 : tCount 4 (n + 1) = tCount 4 n + tCount 3 n + tCount 2 n := by
      rw [tCount_succ, Fin.sum_univ_three]; simp
    have ht0_one : tCount 0 n = 1 := by
      clear hs5 hs4 hs3 hs2 hs1 hs0 ht0 ht1 ht2 ht3 ht4 h5 h4 h3 h2 h1 h0
      induction n with
      | zero => exact tCount_zero 0
      | succ k ihk =>
        rw [tCount_succ, Fin.sum_univ_three]
        simpa using ihk
    omega

end OMA.P_oeis_a227259_R1_H1

theorem OMA.solution : OMA.R_oeis_a227259_R1.H1 := by
  intro n _
  have h1 : OMA.S_oeis_a227259.arrayCount n = OMA.P_oeis_a227259_R1_H1.sCount 0 n := by
    unfold OMA.S_oeis_a227259.arrayCount OMA.P_oeis_a227259_R1_H1.sCount
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact OMA.P_oeis_a227259_R1_H1.actualImage_iff_acceptMin (List.ofFn w)
  rw [h1]
  exact (OMA.P_oeis_a227259_R1_H1.sCount_eq_tCount n).2.2.2.2.2
