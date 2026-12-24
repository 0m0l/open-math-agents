import OMAReductions.R_oeis_a080070_R4

/-!
# Rotation of three counts on plane forests

The three-step argument uses a count related to the six-phase vertex
observation in project note 2477118. Include the outer sibling list when
counting. After three iterations of a nonempty forest each count has
increased by one, so the discrepancy at index three persists forever.
-/

open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT

namespace ForestCount

/- The decoder and reflection identities follow PR 287649 by @para1lel and project
   note 2551905 by @NIGHTPURI. -/
theorem plane_word (t : BT) : (t.word.map not).reverse = t.refl.word := by
  have cat (a b : BT) : (a.fappend b).word = a.word ++ b.word := by
    induction a with
    | leaf => rfl
    | node _ _ _ ih => simp [fappend, word, ih]
  induction t with
  | leaf => rfl
  | node _ _ ih jh => simp [word, BT.refl, cat, ih, jh]

theorem faithful : Function.Injective BT.word := by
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

theorem plane_twice (x : BT) : x.refl.refl = x := by
  apply faithful
  simp [← plane_word, List.map_reverse, List.map_map, Function.comp_def]

def empty : BT → ℕ
  | leaf => 1
  | node _ _ => 0

def first : BT → ℕ
  | leaf => 0
  | node l _ => empty l

def many : BT → ℕ
  | leaf => 0
  | node _ r => 1 - empty r

def sub (g : BT → ℕ) : BT → ℕ
  | leaf => 0
  | node l r => g l + sub g l + sub g r

/-- Leaves in first position in their sibling list. -/
def f (t : BT) := first t + sub first t

/-- Sibling lists of length at least two. -/
def p (t : BT) := many t + sub many t

/-- Leaves in last position in their sibling list. -/
def z : BT → ℕ
  | leaf => 0
  | node l r => empty l * empty r + z l + z r

lemma empty_refl (t : BT) : empty t.refl = empty t := by
  cases t with
  | leaf => rfl
  | node l r => rw [BT.refl]; cases r.refl <;> rfl

lemma sub_end (g : BT → ℕ) (a b : BT) :
    sub g (a.fappend (node b leaf)) = sub g a + (g b + sub g b) := by
  induction a with
  | leaf => simp [fappend, sub]
  | node _ _ _ ih => simp only [fappend, sub, ih]; omega

lemma f_refl (t : BT) : f t.refl = z t := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    have e (a b : BT) : first (a.fappend (node b leaf)) =
        first a + empty b * empty a := by
      cases a <;> simp [first, fappend, empty]
    simp only [f, BT.refl, e, sub_end, empty_refl, z] at *
    omega

lemma many_refl (t : BT) : many t.refl = many t := by
  cases t with
  | leaf => rfl
  | node l r =>
    have e (a b : BT) : many (a.fappend (node b leaf)) = 1 - empty a := by
      cases a with
      | leaf => rfl
      | node l r => cases r <;> rfl
    rw [BT.refl, e, empty_refl, many]

lemma p_refl (t : BT) : p t.refl = p t := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    have e := many_refl (node l r)
    simp only [p, BT.refl, sub_end, sub] at *
    rw [many_refl r] at hr
    omega

lemma empty_mirror (t : BT) : empty t.mirror = empty t := by
  cases t <;> rfl

lemma mirror_first (t : BT) : sub first t.mirror = p t := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    have e : first r.mirror + many r = 1 - empty r := by
      cases r with
      | leaf => rfl
      | node x y => cases y <;> rfl
    rw [mirror, sub, hl, hr]
    rw [p, p, p, show many (node l r) = 1 - empty r from rfl, sub]
    omega

lemma mirror_many (t : BT) : sub many t.mirror + (1 - empty t) = f t := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    have e : many r.mirror + first r = 1 - empty r := by
      cases r with
      | leaf => rfl
      | node x y => cases x <;> rfl
    have d : 1 - empty l + empty l = 1 := by cases l <;> rfl
    rw [mirror, sub]
    simp only [f, first, sub, empty] at *
    omega

lemma mirror_z (t : BT) : z t.mirror = z t := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    rw [mirror, z, z, hl, hr, empty_mirror, empty_mirror]
    ring

lemma step (n : ℕ) (hn : 0 < n) :
    f (seqT (n + 1)) = 1 + p (seqT n) ∧
    p (seqT (n + 1)) = z (seqT n) ∧
    z (seqT (n + 1)) = f (seqT n) := by
  have he : empty (seqT n) = 0 := by cases n with
    | zero => omega
    | succ k => rfl
  have hr := f_refl (seqT n).refl
  rw [plane_twice] at hr
  have hm := mirror_many (seqT n).refl
  rw [empty_refl, he, f_refl] at hm
  rw [seqT, mirror, mirror]
  refine ⟨?_, ?_, ?_⟩
  · rw [f, sub, mirror_first, p_refl]
    simp [first, sub, empty]
  · rw [p, many, sub, empty_mirror, empty_refl, he]
    change 1 + (0 + 0 + sub many (seqT n).refl.mirror) = _
    omega
  · rw [z, empty_mirror, empty_refl, he, mirror_z, ← hr]
    simp [z]

lemma rotate (n : ℕ) :
    f (seqT (3 * (n + 1))) = n + 2 ∧
    p (seqT (3 * (n + 1))) = n + 1 ∧
    z (seqT (3 * (n + 1))) = n + 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    have h := step (3 * (n + 1)) (by omega)
    have h' := step (3 * (n + 1) + 1) (by omega)
    have h'' := step (3 * (n + 1) + 1 + 1) (by omega)
    rw [show 3 * (n.succ + 1) = 3 * (n + 1) + 1 + 1 + 1 by omega]
    omega

theorem excluded (n : ℕ) :
    ((seqT (3 * (n + 1))).word.map not).reverse ≠ (seqT (3 * (n + 1))).word := by
  rw [plane_word]
  intro h
  have e := f_refl (seqT (3 * (n + 1)))
  rw [faithful h] at e
  have := rotate n
  omega

end ForestCount

theorem OMA.solution : OMA.R_oeis_a080070_R4.H1 := ForestCount.excluded
