import OMAStatements.S_mo_90540

/-!
Read the rows from bottom to top, each from left to right. The move
`x z y ↔ z x y` for `x ≤ y < z` preserves decreasing subsequence lengths in
any context: the only extra decreasing pair, `z x`, can be replaced by `z y`.
Likewise, `y x z ↔ y z x` for `x < y ≤ z` allows replacing the extra pair
`z x` by `y x`. In each case the new pair fits between the same neighboring
entries of the subsequence. Singles and all other decreasing pairs are shared.

When inserting a letter bumps an entry, slide the incoming letter left to
the bump position using the second move, then slide the bumped letter left
past the preceding entries using the first move. Thus the old row followed by
the incoming letter is equivalent to the bumped letter followed by the new
row. If nothing is bumped, the letter is simply appended. Applying this
down the rows shows that the input and final row reading have the same
attainable lengths.

A decreasing subsequence of the reading uses at most one entry per row
because each row is weakly increasing. For two neighboring rows, if the
lower head stays put then the upper head can only decrease. If the lower
head changes or is newly created, its value is the letter bumped from the
upper row, strictly greater than the incoming letter and hence the new upper
head. Thus the first column read from bottom to top attains the bound.
-/

open scoped List

namespace OMA.S_mo_90540

universe u
variable {α : Type u} [LinearOrder α]

private abbrev Decreasing (w : List α) := w.Pairwise (fun a b => b < a)

private def HasLength (w : List α) (n : Nat) : Prop :=
  ∃ s, s <+ w ∧ Decreasing s ∧ s.length = n

private def DecEquiv (w v : List α) : Prop :=
  ∀ l r : List α, ∀ n : Nat, HasLength (l ++ w ++ r) n ↔ HasLength (l ++ v ++ r) n

private theorem DecEquiv.refl (w : List α) : DecEquiv w w :=
  fun _ _ _ => Iff.rfl

private theorem DecEquiv.symm {w v : List α} (h : DecEquiv w v) : DecEquiv v w :=
  fun l r n => (h l r n).symm

private theorem DecEquiv.trans {w v z : List α} (h : DecEquiv w v) (k : DecEquiv v z) :
    DecEquiv w z := fun l r n => (h l r n).trans (k l r n)

private theorem DecEquiv.left {w v : List α} (h : DecEquiv w v) (l : List α) :
    DecEquiv (l ++ w) (l ++ v) := by
  intro a b n
  simpa only [List.append_assoc] using h (a ++ l) b n

private theorem DecEquiv.right {w v : List α} (h : DecEquiv w v) (r : List α) :
    DecEquiv (w ++ r) (v ++ r) := by
  intro a b n
  simpa only [List.append_assoc] using h a (r ++ b) n

private theorem DecEquiv.lengths {w v : List α} (h : DecEquiv w v) (n : Nat) :
    HasLength w n ↔ HasLength v n := by simpa using h [] [] n

private theorem contextual {w v : List α}
    (move : ∀ a b s, s <+ w → Decreasing (a ++ s ++ b) →
      ∃ t, t <+ v ∧ Decreasing (a ++ t ++ b) ∧ t.length = s.length)
    (l r : List α) (n : Nat) :
    HasLength (l ++ w ++ r) n → HasLength (l ++ v ++ r) n := by
  rintro ⟨s, hs, hd, hn⟩
  obtain ⟨p, b, rfl, hp, hb⟩ := List.sublist_append_iff.mp hs
  obtain ⟨a, m, rfl, ha, hm⟩ := List.sublist_append_iff.mp hp
  obtain ⟨t, ht, hdt, heq⟩ := move a b m hm hd
  exact ⟨a ++ t ++ b, (ha.append ht).append hb, hdt, by simpa [heq] using hn⟩

omit [LinearOrder α] in
private theorem tripleSublist {s : List α} {a b c : α} :
    s <+ [a,b,c] ↔
      s = [] ∨ s = [a] ∨ s = [b] ∨ s = [c] ∨
        s = [a,b] ∨ s = [a,c] ∨ s = [b,c] ∨ s = [a,b,c] := by
  simp only [List.sublist_cons_iff, List.sublist_nil]
  aesop

private theorem middlePair {a b : α} {p r : List α}
    (h : Decreasing (p ++ [a,b] ++ r)) : b < a := by
  have h' := (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.1
  exact List.rel_of_pairwise_cons h' (by simp)

private theorem replacePair {a b a' b' : α} {p r : List α}
    (h : Decreasing (p ++ [a,b] ++ r)) (ha : a' ≤ a) (hb : b ≤ b')
    (hab : b' < a') : Decreasing (p ++ [a',b'] ++ r) := by
  obtain ⟨hp, hr, hpr⟩ := List.pairwise_append.mp h
  obtain ⟨hp, _, hpm⟩ := List.pairwise_append.mp hp
  refine List.pairwise_append.mpr
    ⟨List.pairwise_append.mpr ⟨hp, by simpa using hab, ?_⟩, hr, ?_⟩
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    have hxa := lt_of_le_of_lt ha (hpm x hx a (by simp))
    rcases hy with rfl | rfl
    · exact hxa
    · exact lt_trans hab hxa
  · intro x hx y hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hpr x (List.mem_append_left _ hx) y hy
    · exact lt_trans (lt_of_lt_of_le (hpr b (by simp) y hy) hb) hab
    · exact lt_of_lt_of_le (hpr b (by simp) y hy) hb

private theorem moveA {x y z : α} (hxy : x ≤ y) (hyz : y < z) :
    DecEquiv [x,z,y] [z,x,y] := by
  have hxz := lt_of_le_of_lt hxy hyz
  intro p r n
  constructor
  · apply contextual _ p r n
    intro a b s hs hd
    rcases tripleSublist.mp hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | refine ⟨_, tripleSublist.mpr ?_, hd, rfl⟩
        simp
        done
      | have he := middlePair hd
        exact (not_lt_of_ge (le_of_lt hxz) he).elim
      | have he := middlePair hd
        exact (not_lt_of_ge hxy he).elim
      | have he : z < x := List.rel_of_pairwise_cons
          (List.pairwise_append.mp (List.pairwise_append.mp hd).1).2.1 (by simp)
        exact (not_lt_of_ge (le_of_lt hxz) he).elim
  · apply contextual _ p r n
    intro a b s hs hd
    rcases tripleSublist.mp hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | refine ⟨_, tripleSublist.mpr ?_, hd, rfl⟩
        simp
        done
      | exact ⟨[z,y], tripleSublist.mpr (by simp), replacePair hd le_rfl hxy hyz, rfl⟩
      | have he := middlePair hd
        exact (not_lt_of_ge hxy he).elim
      | have he : y < x := List.rel_of_pairwise_cons
          (List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_append.mp hd).1).2.1).2
          (by simp)
        exact (not_lt_of_ge hxy he).elim

private theorem moveB {x y z : α} (hxy : x < y) (hyz : y ≤ z) :
    DecEquiv [y,x,z] [y,z,x] := by
  have hxz := lt_of_lt_of_le hxy hyz
  intro p r n
  constructor
  · apply contextual _ p r n
    intro a b s hs hd
    rcases tripleSublist.mp hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | refine ⟨_, tripleSublist.mpr ?_, hd, rfl⟩
        simp
        done
      | have he := middlePair hd
        exact (not_lt_of_ge (le_of_lt hxz) he).elim
      | have he : z < x := List.rel_of_pairwise_cons
          (List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_append.mp hd).1).2.1).2
          (by simp)
        exact (not_lt_of_ge (le_of_lt hxz) he).elim
  · apply contextual _ p r n
    intro a b s hs hd
    rcases tripleSublist.mp hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | refine ⟨_, tripleSublist.mpr ?_, hd, rfl⟩
        simp
        done
      | exact ⟨[y,x], tripleSublist.mpr (by simp), replacePair hd hyz le_rfl hxy, rfl⟩
      | have he : z < y := List.rel_of_pairwise_cons
          (List.pairwise_append.mp (List.pairwise_append.mp hd).1).2.1 (by simp)
        exact (not_lt_of_ge hyz he).elim

private theorem slideIncoming {x y : α} {r : List α} (hxy : x < y)
    (h : (y :: r).Pairwise (· ≤ ·)) :
    DecEquiv (y :: (r ++ [x])) (y :: x :: r) := by
  induction r generalizing y with
  | nil => exact DecEquiv.refl _
  | cons z r ih =>
    have hyz := List.rel_of_pairwise_cons h (by simp : z ∈ z :: r)
    have hz := ih (lt_of_lt_of_le hxy hyz) (List.Pairwise.of_cons h)
    exact (hz.left [y]).trans ((moveB hxy hyz).symm.right r)

private theorem bumpHead (x : α) (r : List α) :
    (bump x r).1.first = (r.head?).elim x (min x) := by
  cases r with
  | nil => rfl
  | cons a r =>
    by_cases h : x < a
    · simp [bump, h, min_eq_left (le_of_lt h)]
    · simp [bump, h, min_eq_right (le_of_not_gt h)]

private theorem bumpGreater (x y : α) (r : List α) (h : (bump x r).2 = some y) :
    x < y := by
  induction r with
  | nil => simp [bump] at h
  | cons a r ih =>
    by_cases ha : x < a
    · have he : a = y := by simpa [bump, ha] using h
      rwa [← he]
    · exact ih (by simpa [bump, ha] using h)

private theorem bumpMem {x z : α} {r : List α} (h : z ∈ (bump x r).1.word) :
    z = x ∨ z ∈ r := by
  induction r with
  | nil => simpa [bump, Row.word] using h
  | cons a r ih =>
    by_cases ha : x < a
    · simpa [bump, ha, Row.word] using Or.imp_right (List.mem_cons_of_mem a)
        (show z = x ∨ z ∈ r from by simpa [bump, ha, Row.word] using h)
    · have h' : z = a ∨ z ∈ (bump x r).1.word := by
        simpa [bump, ha, Row.word] using h
      rcases h' with rfl | h'
      · exact Or.inr (by simp)
      · exact (ih h').imp_right (List.mem_cons_of_mem a)

private theorem bumpSorted (x : α) {r : List α} (h : r.Pairwise (· ≤ ·)) :
    (bump x r).1.word.Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [bump, Row.word]
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.pairwise_cons.mp h
    by_cases hxa : x < a
    · simp only [bump, if_pos hxa, Row.word, List.pairwise_cons]
      exact ⟨fun b hb => le_trans (le_of_lt hxa) (ha b hb), hr⟩
    · rw [bump, if_neg hxa]
      change (a :: (bump x r).1.word).Pairwise (· ≤ ·)
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih hr⟩
      rcases bumpMem (r := r) (x := x) hb with rfl | hm
      · exact le_of_not_gt hxa
      · exact ha b hm

private theorem rowEquiv (x : α) {r : List α} (h : r.Pairwise (· ≤ ·)) :
    DecEquiv (r ++ [x]) ((bump x r).2.toList ++ (bump x r).1.word) := by
  induction r with
  | nil => exact DecEquiv.refl _
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.pairwise_cons.mp h
    by_cases hxa : x < a
    · simpa [bump, hxa, Row.word] using slideIncoming hxa h
    · have he := (ih hr).left [a]
      rcases hb : (bump x r).2 with _ | b
      · simpa [bump, hxa, hb, Row.word] using he
      · let c := (bump x r).1.first
        have hac : a ≤ c := by
          rcases bumpMem (x := x) (r := r) (z := c) (by simp [c, Row.word]) with h' | h'
          · exact h' ▸ le_of_not_gt hxa
          · exact ha c h'
        have hcb : c < b := by
          apply lt_of_le_of_lt _ (bumpGreater x b r hb)
          rw [show c = (bump x r).1.first from rfl, bumpHead]
          cases r <;> simp [Option.elim]
        have hm := (moveA hac hcb).right (bump x r).1.rest
        have he' : DecEquiv ((a :: r) ++ [x]) (a :: b :: (bump x r).1.word) := by
          simpa [hb] using he
        simpa [bump, hxa, hb, Row.word, c] using he'.trans hm

private def reading : List (Row α) → List α
  | [] => []
  | r :: t => reading t ++ r.word

private def Valid (p : α → Prop) : List (Row α) → Prop
  | [] => True
  | r :: t => p r.first ∧ r.word.Pairwise (· ≤ ·) ∧ Valid (fun b => r.first < b) t

private theorem validMono {p q : α → Prop} {t : List (Row α)}
    (h : Valid p t) (hp : ∀ a, p a → q a) : Valid q t := by
  cases t with
  | nil => trivial
  | cons r t => exact ⟨hp _ h.1, h.2⟩

private theorem insertValid {p : α → Prop} {t : List (Row α)} (h : Valid p t)
    (x : α) (hx : p x) : Valid p (insert x t) := by
  induction t generalizing p x with
  | nil => exact ⟨hx, by simp [Row.word], trivial⟩
  | cons r t ih =>
    let r' := (bump x r.word).1
    have hmin : r'.first = min x r.first := by
      simpa [r', Row.word, Option.elim] using bumpHead x r.word
    have hle : r'.first ≤ r.first := hmin ▸ min_le_right _ _
    have hp : p r'.first := by
      rw [hmin]
      rcases le_total x r.first with h' | h'
      · rwa [min_eq_left h']
      · rw [min_eq_right h']; exact h.1
    have ht := validMono h.2.2 (fun a ha => lt_of_le_of_lt hle ha)
    have hs := bumpSorted x h.2.1
    cases hb : (bump x r.word).2 with
    | none =>
      simpa [insert, hb, Valid, r'] using And.intro hp (And.intro hs ht)
    | some b =>
      have hlt : r'.first < b :=
        lt_of_le_of_lt (hmin ▸ min_le_left _ _) (bumpGreater x b r.word hb)
      have htail := ih ht b hlt
      simpa [insert, hb, Valid, r'] using And.intro hp (And.intro hs htail)

private theorem insertReading {p : α → Prop} {t : List (Row α)} (h : Valid p t) (x : α) :
    DecEquiv (reading t ++ [x]) (reading (insert x t)) := by
  induction t generalizing p x with
  | nil => exact DecEquiv.refl _
  | cons r t ih =>
    have he := (rowEquiv x h.2.1).left (reading t)
    cases hb : (bump x r.word).2 with
    | none => simpa [insert, hb, reading, List.append_assoc] using he
    | some b =>
      have hm := (ih h.2.2 b).right (bump x r.word).1.word
      have he' : DecEquiv (reading (r :: t) ++ [x])
          ((reading t ++ [b]) ++ (bump x r.word).1.word) := by
        simpa [hb, reading, List.append_assoc] using he
      simpa [insert, hb, reading] using he'.trans hm

private theorem foldReading (w : List α) (t : List (Row α))
    (h : Valid (fun _ => True) t) :
    Valid (fun _ => True) (w.foldl (fun t x => insert x t) t) ∧
    DecEquiv (reading t ++ w) (reading (w.foldl (fun t x => insert x t) t)) := by
  induction w generalizing t with
  | nil => simpa using And.intro h (DecEquiv.refl (reading t))
  | cons x w ih =>
    obtain ⟨hv, he⟩ := ih (insert x t) (insertValid h x trivial)
    refine ⟨hv, ?_⟩
    simpa [List.append_assoc] using ((insertReading h x).right w).trans he

private theorem rowBound {r s : List α} (hr : r.Pairwise (· ≤ ·))
    (hs : s <+ r) (hd : Decreasing s) : s.length ≤ 1 := by
  cases s with
  | nil => simp
  | cons a s =>
    cases s with
    | nil => simp
    | cons b s =>
      have hle := List.rel_of_pairwise_cons (hr.sublist hs) (by simp : b ∈ b :: s)
      exact (not_lt_of_ge hle (List.rel_of_pairwise_cons hd (by simp))).elim

private theorem readingBound {p : α → Prop} {t : List (Row α)} (h : Valid p t)
    {s : List α} (hs : s <+ reading t) (hd : Decreasing s) :
    s.length ≤ t.length := by
  induction t generalizing p s with
  | nil => simpa [reading] using hs.length_le
  | cons r t ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp hs
    have hsplit := List.pairwise_append.mp hd
    have h₁ := ih h.2.2 ha hsplit.1
    have h₂ := rowBound h.2.1 hb hsplit.2.1
    simp only [List.length_append, List.length_cons]
    omega

private theorem firstColumn {p : α → Prop} {t : List (Row α)} (h : Valid p t)
    (hp : ∀ a b, p a → a < b → p b) :
    ∃ s, s <+ reading t ∧ Decreasing s ∧ s.length = t.length ∧ ∀ b ∈ s, p b := by
  induction t generalizing p with
  | nil => exact ⟨[], by simp [reading], by simp, rfl, by simp⟩
  | cons r t ih =>
    obtain ⟨s, hs, hd, hn, hmem⟩ := ih h.2.2 (fun _ _ => lt_trans)
    refine ⟨s ++ [r.first], hs.append (by simp [Row.word]), ?_, by simp [hn], ?_⟩
    · exact List.pairwise_append.mpr ⟨hd, by simp, by simpa using hmem⟩
    · intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hp _ _ h.1 (hmem b hb)
      · exact h.1

end OMA.S_mo_90540

open OMA.S_mo_90540 in
theorem OMA.solution : type_of% @OMA.S_mo_90540.main := by
  intro α _ w
  have h := foldReading w [] trivial
  have he : DecEquiv w (reading (tableau w)) := by
    simpa [reading, tableau] using h.2
  constructor
  · intro s hs hd
    obtain ⟨s', hs', hd', hlen⟩ := (he.lengths s.length).mp ⟨s, hs, hd, rfl⟩
    rw [← hlen]
    exact readingBound h.1 hs' hd'
  · obtain ⟨s, hs, hd, hn, _⟩ := firstColumn h.1 (by simp)
    exact (he.lengths (tableau w).length).mpr ⟨s, hs, hd, hn⟩
