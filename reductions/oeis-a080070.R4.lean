import OMAStatements.S_oeis_a080070

/-!
# An excluded progression and the middle forest

H1 eliminates every positive multiple of three. Its proof rotates the numbers
of first leaves, long sibling lists, and last leaves. In each remaining
progression, strip the first and last leaves from a putative symmetric term.
H2 and H3 test for a symmetric middle forest directly on the preceding term.

The three-step count was motivated by the six-phase vertex observations in
project note 2477118. The word identities follow PR 287649 by @para1lel
and project note 2551905 by @NIGHTPURI.
-/

namespace OMA.R_oeis_a080070_R4
open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT

private theorem plane_word (t : BT) : (t.word.map not).reverse = t.refl.word := by
  have cat (a b : BT) : (a.fappend b).word = a.word ++ b.word := by
    induction a with
    | leaf => rfl
    | node _ _ _ ih => simp [fappend, word, ih]
  induction t with
  | leaf => rfl
  | node _ _ ih jh => simp [word, BT.refl, cat, ih, jh]

private theorem faithful : Function.Injective BT.word := by
  let read : Bool → List BT → List BT
    | false, s => leaf :: s
    | true, a :: b :: s => node a b :: s
    | true, s => s
  have parse (t : BT) (s : List BT) : t.word.foldr read (leaf :: s) = t :: s := by
    induction t generalizing s with
    | leaf => rfl
    | node a b ha hb =>
      simp only [word, List.cons_append, List.foldr_cons, List.foldr_append, hb, read, ha]
  intro a b h
  have p := parse a []
  rw [h, parse] at p
  exact (List.cons.inj p).1.symm

private theorem plane_twice (x : BT) : x.refl.refl = x := by
  apply faithful
  simp [← plane_word, List.map_reverse, List.map_map, Function.comp_def]

private theorem middle (m : ℕ) (hm : 0 < m)
    (hs : ((seqT (m+1)).word.map not).reverse = (seqT (m+1)).word) :
    ∃ a : BT, a.refl = a ∧ (seqT m).refl.mirror = a.fappend (node leaf leaf) := by
  rw [plane_word, faithful.eq_iff] at hs
  let s := (seqT m).refl.mirror
  change s.refl.fappend (node leaf leaf) = node leaf s at hs
  cases h : s.refl with
  | leaf =>
    rw [h, fappend] at hs
    have e : s = leaf := (BT.node.inj hs).2.symm
    have hm' : (seqT m).refl = leaf := by
      unfold s at e
      cases h' : (seqT m).refl with
      | leaf => rfl
      | node => rw [h'] at e; cases e
    have e' := plane_twice (seqT m)
    rw [hm'] at e'
    cases m with
    | zero => omega
    | succ k => cases e'
  | node l a =>
    rw [h, fappend] at hs
    obtain ⟨hl,ha⟩ := BT.node.inj hs
    subst l
    refine ⟨a, ?_, ha.symm⟩
    have eq := plane_twice s
    rw [h, BT.refl, BT.refl] at eq
    have cat (x y : BT) : (x.fappend y).word = x.word ++ y.word := by
      induction x with
      | leaf => rfl
      | node _ _ _ ih => simp [fappend, word, ih]
    have e := congrArg BT.word (eq.trans ha.symm)
    rw [cat, cat] at e
    exact faithful (List.append_cancel_right e)

def H1 : Prop := ∀ n : ℕ,
    ((seqT (3 * (n + 1))).word.map not).reverse ≠ (seqT (3 * (n + 1))).word

def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ∀ a : BT, a.refl = a →
    (seqT (3*k)).refl.mirror ≠ a.fappend (node leaf leaf)

def H3 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ a : BT, a.refl = a →
    (seqT (3*k+1)).refl.mirror ≠ a.fappend (node leaf leaf)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a080070.main := by
  intro h0 h1 h2 n
  by_cases small : n ≤ 4
  · interval_cases n <;> decide
  have hn : n ∉ ({0, 1, 2, 4} : Finset ℕ) := by simp; omega
  rw [iff_false_intro hn, iff_false]
  intro hs
  let k := n / 3
  rcases show n = 3 * (k-1+1) ∨ n = 3*k+1 ∨ n = 3*k+1+1 by omega with e|e|e
  · rw [e] at hs
    exact h0 (k-1) hs
  · rw [e] at hs
    obtain ⟨a,ha,he⟩ := middle (3*k) (by omega) hs
    exact h1 k (by omega) a ha he
  · rw [e] at hs
    obtain ⟨a,ha,he⟩ := middle (3*k+1) (by omega) hs
    exact h2 k (by omega) a ha he

end OMA.R_oeis_a080070_R4
