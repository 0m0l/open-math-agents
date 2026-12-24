import OMAStatements.S_mo_351067
import Mathlib.Tactic

namespace OMA.P_mo_351067
open OMA.S_mo_351067

theorem nab (x : Int) (n : Nat) : x.natAbs ≤ n ↔ -(n : Int) ≤ x ∧ x ≤ n := by omega

theorem part1 : ∀ (ms : List RMove) (d1 d2 : DiagState),
      RSeq ms d1 d2 →
      Int.natAbs (d2.writhe - d1.writhe) ≤ countR1 ms ∧
      Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤ countR1 ms + 2 * countR2 ms ∧
      (countR1 ms = 0 →
        d1.writhe = d2.writhe ∧
        Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤ 2 * countR2 ms) := by
  intro ms d1 d2 h
  induction h with
  | nil d => simp
  | cons hs hr ih =>
    cases hs <;> simp only [countR1, countR2, DiagState.writhe, DiagState.crossings, nab, false_implies, and_true] at ih ⊢ <;>
      push_cast at ih ⊢ <;> (try simp only [false_implies, and_true, IsEmpty.forall_iff] at ih ⊢) <;> omega

theorem part2 : ∀ (ms : List LinkMove) (L1 L2 : LinkState),
      LinkSeq ms L1 L2 →
      L1.twiceLk = L2.twiceLk ∧
      L1.mixed % 2 = L2.mixed % 2 ∧
      Int.natAbs ((L2.mixed : Int) - L1.mixed) ≤ 2 * countLinkR2 ms := by
  intro ms L1 L2 h
  induction h with
  | nil d => simp
  | cons hs hr ih =>
    cases hs <;> simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at ih ⊢ <;>
      push_cast at ih ⊢ <;> omega

def NC (x y : BraidLetter) : Prop := ¬ (x.1 = y.1 ∧ x.2 = !y.2)

theorem red_chain : ∀ v : BraidWord, List.IsChain NC (freeRed v) := by
  intro v
  induction v with
  | nil => exact List.IsChain.nil
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rcases h : freeRed w with _ | ⟨⟨j, c⟩, rest⟩
    · simp only [freeRed, h]; exact List.IsChain.singleton _
    · rw [h] at ih
      simp only [freeRed, h]
      split_ifs with hc
      · exact ih.tail
      · exact List.IsChain.cons_cons hc ih

theorem red_pair (i : Nat) (b : Bool) (v : BraidWord) :
    freeRed ((i, b) :: (i, !b) :: v) = freeRed v := by
  have hch := red_chain v
  rcases h : freeRed v with _ | ⟨⟨j, c⟩, rest⟩
  · simp [freeRed, h]
  · rw [h] at hch
    by_cases hc : i = j ∧ (!b) = !c
    · obtain ⟨rfl, hbc⟩ := hc
      have hbc' : b = c := by simpa using hbc
      subst hbc'
      rcases rest with _ | ⟨⟨k, d⟩, rest'⟩
      · simp [freeRed, h]
      · have hn : ¬ (i = k ∧ b = !d) := (List.isChain_cons_cons.1 hch).1
        simp [freeRed, h, hn]
    · simp only [freeRed, h, if_neg hc]
      simp

theorem red_append (u v w : BraidWord) (h : freeRed v = freeRed w) :
    freeRed (u ++ v) = freeRed (u ++ w) := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    obtain ⟨i, b⟩ := a
    simp only [List.cons_append, freeRed, ih]

theorem step_inv {w1 w2 : BraidWord} (s : R2Step w1 w2) :
    freeRed w1 = freeRed w2 ∧ ((w2.length : Int) - w1.length = 2 ∨ (w2.length : Int) - w1.length = -2) := by
  cases s with
  | add u v i b =>
    refine ⟨red_append u _ _ (red_pair i b v).symm, ?_⟩
    simp; omega
  | del u v i b =>
    refine ⟨red_append u _ _ (red_pair i b v), ?_⟩
    simp; omega

theorem path_inv : ∀ (k : Nat) (w1 w2 : BraidWord), R2Path k w1 w2 →
    freeRed w1 = freeRed w2 ∧ Int.natAbs ((w2.length : Int) - w1.length) ≤ 2 * k := by
  intro k w1 w2 h
  induction h with
  | nil w => simp
  | cons s p ih =>
    have := step_inv s
    refine ⟨this.1.trans ih.1, ?_⟩
    omega

theorem path_trans {a b : Nat} {x y z : BraidWord} (h1 : R2Path a x y) (h2 : R2Path b y z) :
    R2Path (a + b) x z := by
  induction h1 with
  | nil w => simpa using h2
  | cons s p ih =>
    rw [Nat.add_right_comm]
    exact R2Path.cons s (ih h2)

theorem step_symm {x y : BraidWord} (s : R2Step x y) : R2Step y x := by
  cases s with
  | add u v i b => exact R2Step.del u v i b
  | del u v i b => exact R2Step.add u v i b

theorem path_symm {k : Nat} {x y : BraidWord} (h : R2Path k x y) : R2Path k y x := by
  induction h with
  | nil w => exact R2Path.nil w
  | cons s p ih =>
    exact path_trans ih (R2Path.cons (step_symm s) (R2Path.nil _))

theorem step_lift (a : BraidLetter) {x y : BraidWord} (s : R2Step x y) : R2Step (a :: x) (a :: y) := by
  cases s with
  | add u v i b => exact R2Step.add (a :: u) v i b
  | del u v i b => exact R2Step.del (a :: u) v i b

theorem path_lift (a : BraidLetter) {k : Nat} {x y : BraidWord} (h : R2Path k x y) :
    R2Path k (a :: x) (a :: y) := by
  induction h with
  | nil w => exact R2Path.nil _
  | cons s p ih => exact R2Path.cons (step_lift a s) ih

theorem to_red : ∀ w : BraidWord, ∃ d, R2Path d w (freeRed w) ∧ w.length = (freeRed w).length + 2 * d := by
  intro w
  induction w with
  | nil => exact ⟨0, R2Path.nil _, rfl⟩
  | cons a w ih =>
    obtain ⟨d, hp, hl⟩ := ih
    obtain ⟨i, b⟩ := a
    have hp' := path_lift (i, b) hp
    rcases h : freeRed w with _ | ⟨⟨j, c⟩, rest⟩
    · rw [h] at hp' hl
      refine ⟨d, ?_, ?_⟩
      · simpa [freeRed, h] using hp'
      · simp at hl; simp [freeRed, h]; omega
    · rw [h] at hp' hl
      by_cases hc : i = j ∧ b = !c
      · obtain ⟨rfl, rfl⟩ := hc
        refine ⟨d + 1, ?_, ?_⟩
        · simp only [freeRed, h, if_pos (And.intro rfl rfl)]
          refine path_trans hp' (R2Path.cons ?_ (R2Path.nil _))
          have := R2Step.del [] rest i (!c)
          simpa using this
        · simp [freeRed, h]; simp at hl; omega
      · refine ⟨d, ?_, ?_⟩
        · simp only [freeRed, h, if_neg hc]; exact hp'
        · simp only [freeRed, h, if_neg hc]; simp at hl ⊢; omega

theorem writhe_append (u v : BraidWord) : braidWrithe (u ++ v) = braidWrithe u + braidWrithe v := by
  induction u with
  | nil => simp [braidWrithe]
  | cons a u ih =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [braidWrithe, ih] <;> ring

theorem pos_append (u v : BraidWord) : IsPositive (u ++ v) ↔ IsPositive u ∧ IsPositive v := by
  simp only [IsPositive, List.mem_append]
  constructor
  · intro h; exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h1, h2⟩ l (hl | hl)
    · exact h1 l hl
    · exact h2 l hl

theorem pos_cons (a : BraidLetter) (v : BraidWord) : IsPositive (a :: v) ↔ a.2 = true ∧ IsPositive v := by
  simp [IsPositive]

theorem part4 : ∀ (w1 w2 : BraidWord),
      R3Path w1 w2 →
      w1.length = w2.length ∧
      braidWrithe w1 = braidWrithe w2 ∧
      (IsPositive w1 ↔ IsPositive w2) := by
  intro w1 w2 h
  induction h with
  | nil w => exact ⟨rfl, rfl, Iff.rfl⟩
  | cons s p ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    cases s with
    | braid u v i b =>
      refine ⟨?_, ?_, ?_⟩
      · rw [← ih1]; simp
      · rw [← ih2, writhe_append, writhe_append]
        cases b <;> simp [braidWrithe]
      · rw [← ih3, pos_append, pos_append, pos_cons, pos_cons, pos_cons, pos_cons, pos_cons, pos_cons]
    | comm u v i j bi bj hfar =>
      refine ⟨?_, ?_, ?_⟩
      · rw [← ih1]; simp
      · rw [← ih2, writhe_append, writhe_append]
        cases bi <;> cases bj <;> simp [braidWrithe]
      · rw [← ih3, pos_append, pos_append, pos_cons, pos_cons, pos_cons, pos_cons]
        simp only
        tauto

end OMA.P_mo_351067

open OMA.S_mo_351067 OMA.P_mo_351067 in
/-- Crossing-count bookkeeping by induction on move sequences; free reduction is invariant under
R2 moves (normal-form lemma) and every word R2-reduces to its free reduction, giving exact paths;
R3 moves permute letters preserving length, writhe and positivity. -/
theorem OMA.solution : type_of% @OMA.S_mo_351067.main := by
  refine ⟨part1, part2, ?_, part4⟩
  intro w1 w2
  refine ⟨?_, fun k h => path_inv k w1 w2 h⟩
  intro heq
  obtain ⟨d1, p1, l1⟩ := to_red w1
  obtain ⟨d2, p2, l2⟩ := to_red w2
  rw [← heq] at p2 l2
  refine ⟨d1 + d2, path_trans p1 (path_symm p2), ?_⟩
  omega
