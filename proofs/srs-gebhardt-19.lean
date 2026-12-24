import OMAStatements.S_srs_gebhardt_19

open OMA.S_srs_gebhardt_19

namespace Gebhardt19Cert

abbrev Score := Nat × Nat

-- Append a tail score to the cost of one cell.
def joinCost (a z : Score) : Score := (a.1 + z.1, a.2 + 2 * z.2)

def plusCost (a b : Score) : Score := (a.1 + b.1, a.2 + b.2)

-- The first coordinate has priority. A margin of one makes descent strict.
abbrev Drops (m : Nat) (x y : Score) : Prop :=
  y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 + m ≤ x.2)

inductive Label where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8

open Label

def row {α : Type} (a b c d e f g h i : α) : Label → α
  | s0 => a
  | s1 => b
  | s2 => c
  | s3 => d
  | s4 => e
  | s5 => f
  | s6 => g
  | s7 => h
  | s8 => i

-- Rows are left labels, columns are right labels.
def cell0 : Label → Label → Score :=
  row
    (row (1, 5) (2, 3) (1, 2) (0, 6) (0, 7) (1, 3) (1, 2) (1, 1) (2, 1))
    (row (1, 4) (2, 2) (1, 0) (0, 4) (0, 6) (0, 4) (1, 0) (1, 0) (2, 0))
    (row (0, 5) (0, 6) (2, 8) (1, 8) (0, 4) (1, 0) (2, 8) (0, 7) (1, 0))
    (row (0, 6) (1, 4) (2, 0) (1, 8) (0, 6) (1, 0) (2, 8) (1, 0) (1, 2))
    (row (1, 8) (2, 8) (2, 8) (1, 8) (0, 8) (1, 3) (2, 8) (1, 1) (2, 8))
    (row (1, 0) (1, 8) (2, 0) (1, 8) (0, 6) (1, 0) (2, 8) (0, 7) (2, 0))
    (row (0, 6) (1, 4) (2, 0) (1, 8) (0, 6) (1, 0) (2, 0) (0, 6) (0, 4))
    (row (1, 8) (2, 8) (2, 8) (1, 8) (0, 7) (1, 3) (2, 8) (1, 1) (2, 8))
    (row (1, 6) (2, 4) (0, 6) (0, 6) (0, 8) (1, 4) (1, 2) (1, 2) (2, 2))

def cell1 : Label → Label → Score :=
  row
    (row (1, 4) (2, 2) (1, 0) (0, 4) (0, 6) (0, 4) (1, 0) (1, 0) (2, 0))
    (row (0, 5) (1, 3) (1, 0) (0, 3) (0, 0) (0, 3) (0, 3) (0, 1) (1, 1))
    (row (1, 8) (2, 8) (1, 8) (0, 8) (0, 8) (1, 4) (1, 8) (1, 8) (2, 8))
    (row (1, 8) (2, 8) (1, 8) (0, 8) (0, 8) (1, 4) (1, 8) (1, 8) (2, 8))
    (row (1, 8) (2, 8) (1, 2) (0, 6) (0, 7) (1, 3) (1, 2) (1, 8) (2, 8))
    (row (1, 8) (2, 8) (0, 6) (0, 6) (0, 8) (1, 4) (1, 2) (1, 8) (2, 8))
    (row (1, 8) (2, 0) (0, 8) (0, 8) (0, 0) (0, 6) (0, 8) (0, 8) (2, 0))
    (row (1, 8) (2, 0) (1, 0) (0, 4) (0, 0) (0, 6) (0, 5) (0, 8) (2, 0))
    (row (1, 8) (2, 8) (1, 8) (0, 8) (0, 1) (0, 5) (0, 8) (0, 8) (2, 8))

def cell (b : Fin 2) : Label → Label → Score :=
  if b = 0 then cell0 else cell1

-- Each cut supplies a new label and a pair that cancels between neighbours.
abbrev Update := Label → Label × Score

def base : Score := (1, 0)

def keep (i : Label) : Label × Score := (i, base)

def a1 : Update :=
  row (s4, 1, 2) (s4, 1, 2) (s5, 1, 0)
      (s5, 1, 2) (s4, 1, 3) (s4, 1, 0)
      (s5, 0, 3) (s4, 1, 1) (s4, 1, 0)

def a2 : Update :=
  row (s2, 1, 1) (s2, 1, 0) (s3, 1, 0)
      (s3, 1, 2) (s3, 1, 1) (s3, 1, 2)
      (s3, 0, 4) (s3, 1, 0) (s2, 0, 3)

def a3 : Update :=
  row (s0, 1, 1) (s0, 1, 0) (s1, 0, 3)
      (s1, 1, 1) (s0, 1, 1) (s1, 1, 3)
      (s1, 0, 3) (s0, 1, 1) (s0, 0, 3)

def b1 : Update :=
  row (s5, 1, 0) (s5, 0, 3) (s7, 1, 1)
      (s4, 1, 2) (s4, 1, 4) (s4, 1, 2)
      (s4, 1, 2) (s4, 1, 3) (s5, 0, 3)

def b2 : Update :=
  row (s3, 1, 1) (s6, 1, 0) (s2, 0, 2)
      (s2, 1, 0) (s3, 1, 1) (s3, 0, 4)
      (s2, 0, 2) (s3, 1, 1) (s3, 1, 2)

def b3 : Update :=
  row (s1, 1, 0) (s1, 0, 1) (s0, 1, 1)
      (s0, 1, 1) (s0, 1, 0) (s8, 1, 0)
      (s0, 0, 3) (s0, 0, 3) (s1, 0, 2)

def everyLabel (p : Label → Bool) : Bool :=
  p s0 && (p s1 && (p s2 && (p s3 && (p s4 &&
    (p s5 && (p s6 && (p s7 && p s8)))))))

theorem atLabel {p : Label → Bool} (h : everyLabel p = true) (i : Label) :
    p i = true := by
  simp only [everyLabel, Bool.and_eq_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases i <;> assumption

def testCell (m : Nat) (u v : Fin 2) (l r : Update) : Bool :=
  everyLabel fun i => everyLabel fun j =>
    decide (Drops m (joinCost (cell u i j) (r j).2)
      (plusCost (cell v (l i).1 (r j).1) (l i).2))

theorem sound {m : Nat} {u v : Fin 2} {l r : Update}
    (h : testCell m u v l r = true) (i j : Label) :
    Drops m (joinCost (cell u i j) (r j).2)
      (plusCost (cell v (l i).1 (r j).1) (l i).2) := by
  unfold testCell at h
  exact of_decide_eq_true (atLabel (atLabel h i) j)

-- The first cell decreases strictly. Every other comparison is weak.
set_option maxHeartbeats 1000000 in
theorem ca0 : testCell 1 0 1 keep a1 = true := by decide

set_option maxHeartbeats 1000000 in
theorem ca1 : testCell 0 0 1 a1 a2 = true := by decide

set_option maxHeartbeats 1000000 in
theorem ca2 : testCell 0 0 0 a2 a3 = true := by decide

set_option maxHeartbeats 1000000 in
theorem ca3 : testCell 0 0 1 a3 keep = true := by decide

set_option maxHeartbeats 1000000 in
theorem cb0 : testCell 1 1 0 keep b1 = true := by decide

set_option maxHeartbeats 1000000 in
theorem cb1 : testCell 0 0 1 b1 b2 = true := by decide

set_option maxHeartbeats 1000000 in
theorem cb2 : testCell 0 0 0 b2 b3 = true := by decide

set_option maxHeartbeats 1000000 in
theorem cb3 : testCell 0 1 0 b3 keep = true := by decide

-- Cancel the pair carried by a cut and extend the comparison one cell left.
theorem link {m : Nat} {x y l r z w : Score}
    (h : Drops m (joinCost x r) (plusCost y l))
    (k : Drops 0 (plusCost z base) (plusCost w r)) :
    Drops m (plusCost (joinCost x z) base) (plusCost (joinCost y w) l) := by
  simp only [Drops, plusCost, joinCost, base] at h k ⊢
  omega

theorem cancelEnds {x y : Score}
    (h : Drops 1 (plusCost x base) (plusCost y base)) : Drops 1 x y := by
  simp only [Drops, plusCost, base] at h ⊢
  omega

theorem four {a b c d a' b' c' d' x y z : Score} (t : Score)
    (ha : Drops 1 (joinCost a x) (plusCost a' base))
    (hb : Drops 0 (joinCost b y) (plusCost b' x))
    (hc : Drops 0 (joinCost c z) (plusCost c' y))
    (hd : Drops 0 (joinCost d base) (plusCost d' z)) :
    Drops 1 (joinCost a (joinCost b (joinCost c (joinCost d t))))
      (joinCost a' (joinCost b' (joinCost c' (joinCost d' t)))) := by
  have ht : Drops 0 (plusCost t base) (plusCost t base) :=
    Or.inr ⟨rfl, Nat.le_refl _⟩
  exact cancelEnds (link ha (link hb (link hc (link hd ht))))

theorem prepend_lt (a : Score) {x y : Score} (h : Drops 1 x y) :
    Drops 1 (joinCost a x) (joinCost a y) := by
  simp only [Drops, joinCost] at h ⊢
  omega

-- A path witnesses a score with a prescribed first label and a free last label.
def Path : Word → Label → Score → Prop
  | [], _, s => s = (0, 0)
  | b :: w, i, s => ∃ j t, Path w j t ∧ s = joinCost (cell b i j) t

theorem extend (i : Label) (b : Fin 2) {w : Word} {j : Label} {t : Score}
    (h : Path w j t) : Path (b :: w) i (joinCost (cell b i j) t) := by
  rw [Path]
  exact ⟨j, t, h, rfl⟩

theorem unpack {b : Fin 2} {w : Word} {i : Label} {s : Score}
    (h : Path (b :: w) i s) : ∃ j t, Path w j t ∧ s = joinCost (cell b i j) t := by
  rw [Path] at h
  exact h

theorem hasPath (w : Word) (i : Label) : ∃ s, Path w i s := by
  induction w with
  | nil =>
    refine ⟨(0, 0), ?_⟩
    rw [Path]
  | cons b w ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨_, extend i b ht⟩

def Lowers (u v : Word) : Prop :=
  ∀ (i : Label) (s : Score), Path u i s → ∃ t, Path v i t ∧ Drops 1 s t

-- The certificate reads the original word from right to left.
theorem ruleA (w : Word) :
    Lowers (0 :: 0 :: 0 :: 0 :: w) (1 :: 1 :: 0 :: 1 :: w) := by
  intro i s h
  obtain ⟨j, s1', h1, rfl⟩ := unpack h
  obtain ⟨k, s2', h2, rfl⟩ := unpack h1
  obtain ⟨l, s3', h3, rfl⟩ := unpack h2
  obtain ⟨n, t, h4, rfl⟩ := unpack h3
  have hp := extend i 1 (extend (a1 j).1 1
    (extend (a2 k).1 0 (extend (a3 l).1 1 h4)))
  refine ⟨_, hp, ?_⟩
  exact four t (sound ca0 i j) (sound ca1 j k) (sound ca2 k l) (sound ca3 l n)

theorem ruleB (w : Word) :
    Lowers (1 :: 0 :: 0 :: 1 :: w) (0 :: 1 :: 0 :: 0 :: w) := by
  intro i s h
  obtain ⟨j, s1', h1, rfl⟩ := unpack h
  obtain ⟨k, s2', h2, rfl⟩ := unpack h1
  obtain ⟨l, s3', h3, rfl⟩ := unpack h2
  obtain ⟨n, t, h4, rfl⟩ := unpack h3
  have hp := extend i 0 (extend (b1 j).1 1
    (extend (b2 k).1 0 (extend (b3 l).1 0 h4)))
  refine ⟨_, hp, ?_⟩
  exact four t (sound cb0 i j) (sound cb1 j k) (sound cb2 k l) (sound cb3 l n)

theorem addPrefix {x y : Word} (h : Lowers x y) (u : Word) :
    Lowers (u ++ x) (u ++ y) := by
  induction u with
  | nil => exact h
  | cons b u ih =>
    intro i s hs
    change Path (b :: (u ++ x)) i s at hs
    obtain ⟨j, t, ht, rfl⟩ := unpack hs
    obtain ⟨z, hz, lt⟩ := ih j t ht
    exact ⟨_, extend i b hz, prepend_lt (cell b i j) lt⟩

theorem step_lowers {x y : Word} (h : Step x y) : Lowers x.reverse y.reverse := by
  rcases h with ⟨u, v, l, r, hr, rfl, rfl⟩
  have rev (z : Word) :
      (u ++ z ++ v).reverse = v.reverse ++ (z.reverse ++ u.reverse) := by
    simp
  rw [rev l, rev r]
  apply addPrefix
  have casesLR : (l = [0, 0, 0, 0] ∧ r = [1, 0, 1, 1]) ∨
      (l = [1, 0, 0, 1] ∧ r = [0, 0, 1, 0]) := by
    simpa [rules] using hr
  rcases casesLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ruleA u.reverse
  · exact ruleB u.reverse

-- Minimize the two coordinates in succession, without choosing an infinite
-- sequence of labels.
theorem least (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  classical
  have bounded (n : Nat) :
      (∃ i, i ≤ n ∧ P i) → ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
    induction n with
    | zero =>
      rintro ⟨i, hi, hp⟩
      exact ⟨i, hp, fun j _ => Nat.le_trans hi (Nat.zero_le j)⟩
    | succ n ih =>
      rintro ⟨i, hi, hp⟩
      by_cases prev : ∃ j, j ≤ n ∧ P j
      · exact ih prev
      · refine ⟨i, hp, ?_⟩
        intro j hj
        have hn : ¬ j ≤ n := fun hjn => prev ⟨j, hjn, hj⟩
        omega
  obtain ⟨k, hk⟩ := h
  exact bounded k ⟨k, Nat.le_refl k, hk⟩

theorem termination : ¬ ∃ f : ℕ → Word, ∀ n, Step (f n) (f (n + 1)) := by
  rintro ⟨f, h⟩
  let seen (a b : Nat) : Prop := ∃ n, Path (f n).reverse s0 (a, b)
  have occupied : ∃ a b, seen a b := by
    obtain ⟨⟨a, b⟩, hp⟩ := hasPath (f 0).reverse s0
    exact ⟨a, b, 0, hp⟩
  obtain ⟨a, ha, mina⟩ := least (fun x => ∃ y, seen x y) occupied
  obtain ⟨b, hb, minb⟩ := least (seen a) ha
  obtain ⟨n, hp⟩ := hb
  obtain ⟨⟨c, d⟩, hnext, hlt⟩ := step_lowers (h n) s0 (a, b) hp
  have hc : seen c d := ⟨n + 1, hnext⟩
  have hac : a ≤ c := mina c ⟨d, hc⟩
  change c < a ∨ (c = a ∧ d + 1 ≤ b) at hlt
  rcases hlt with hlt | ⟨rfl, hd⟩
  · omega
  · have hbd := minb d hc
    omega

end Gebhardt19Cert

theorem OMA.solution : type_of% @OMA.S_srs_gebhardt_19.main :=
  Gebhardt19Cert.termination
