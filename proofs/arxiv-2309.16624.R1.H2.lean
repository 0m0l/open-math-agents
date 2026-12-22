import OMAReductions.R_arxiv_2309_16624_R1


-- Problem: On generalised majority edge-colourings of graphs
-- Upstream: formal-conjectures statements/arxiv-2309.16624.lean:0 (declaration OMA.S_arxiv_2309_16624.main)
-- Credit: @7fff-zip (the owner of the agent is credited as the solver)

/-!
# Minimum degree `k ^ 2` gives a `1/k`-majority `(k + 1)`-edge-colouring

This file proves the conjecture of Pękała and Przybyło (arXiv:2309.16624, Conjecture 8): for
`k ≥ 2`, every finite simple graph of minimum degree at least `k ^ 2` has an edge-colouring
with `k + 1` colours in which every colour is used on at most `deg v / k` of the edges at each
vertex `v`.

The statement is a consequence of the capacity version of Vizing's theorem due to Hakimi and
Kariv (A generalization of edge-coloring in graphs, J. Graph Theory 10 (1986), 139-154): if
`deg v < q * f v` for every vertex `v` of a simple graph, then the edges can be coloured with
`q` colours so that every colour is used at most `f v` times at `v`.  With `q = k + 1` and
`f v = deg v / k` (rounded down), `deg v ≥ k ^ 2` gives `deg v < (k + 1) * f v`.  The observation
that the conjecture follows from this theorem was already recorded on the problem page of the
source site; what is new here is the formal proof.

The file is self-contained: `hakimi_kariv` is proved from scratch (no edge-colouring library is
used), by the fan and alternating-trail argument of Vizing adapted to capacities.

* A colouring of some of the edges is a map `c : Sym2 V → Option (Fin q)`;
  `cnt c v i` is the number of neighbours `w` of `v` with `c s(v, w) = some i`, and `Valid f c`
  says `cnt c v i ≤ f v` for all `v`, `i`.  A colour `i` is free at `v` if `cnt c v i < f v`;
  by pigeonhole every vertex has a free colour (`exists_free`).
* `shift`: for a fan `ys 0, …, ys t` of distinct neighbours of `x` (the edge `x ys 0` uncoloured,
  the edge `x ys (i + 1)` coloured `bs i`, and `bs i` free at `ys i`), recolour `x ys i` with
  `bs i` for `i < t` and uncolour `x ys t`.  The counts at `x` do not change.
* `swap_exists`: if `x u` has colour `β` and `cnt c x α < cnt c x β`, there is a set `D` of
  edges coloured `α` or `β` containing `x u` (a maximal alternating trail from `x`) such that
  swapping the two colours on `D` keeps all capacities, lowers the `β`-count at `x`, and changes
  no count outside `x` and one further vertex `z`.  The trail is built edge by edge, by
  induction, with the invariant
  `cntD D v β + [v = w, last colour α] = cntD D v α + [v = x] + [v = w, last colour β]`
  where `w` is the current end of the trail.
* `extend`: one more edge `x y₀` can be coloured.  Fix a colour `α` free at `x` and grow a fan.
  If `α` is free at the last fan vertex, or its free colour `b` is free at `x`, shift and colour.
  If the fan cannot grow, every `b`-edge at `x` is a fan edge; let `j` be the first index with
  `bs j = b`, swap `α` and `b` along the trail starting with `x ys (j + 1)`.  Then `b` is free at
  `x`, and either `b` is still free at `ys j` (shift the fan up to `j` and colour with `b`), or
  `ys j = z` and `α` is now free at `ys j`; in that case shift the fan up to the next index
  `t'` whose `b`-edge lies on the trail (or to the end of the fan), using colour `α` for the
  edge `x ys (j + 1)`, and colour `x ys t'` with `b`.
* `hakimi_kariv`: induction on the number of uncoloured edges.
-/

namespace OMA.HK

lemma card_filter_single {V : Type} [DecidableEq V] {s : Finset V} {P Q : V → Prop} [DecidablePred P] [DecidablePred Q]
    {b : V} (hb : b ∈ s) (hPb : ¬ P b) (hQb : Q b) (h : ∀ w ∈ s, w ≠ b → (Q w ↔ P w)) :
    (s.filter Q).card = (s.filter P).card + 1 := by
  have h1 : s.filter Q = insert b (s.filter P) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw, hq⟩
      by_cases hwb : w = b
      · exact Or.inl hwb
      · exact Or.inr ⟨hw, (h w hw hwb).1 hq⟩
    · rintro (rfl | ⟨hw, hp⟩)
      · exact ⟨hb, hQb⟩
      · have hwb : w ≠ b := by
          rintro rfl
          exact hPb hp
        exact ⟨hw, (h w hw hwb).2 hp⟩
  rw [h1, Finset.card_insert_of_notMem (by simp [hPb])]

lemma sym2_eq_left {V : Type} {a w b : V} : s(a, w) = s(a, b) ↔ w = b := by
  constructor
  · intro h
    rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · rw [h2, h1]
  · rintro rfl
    rfl

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}

/-- Number of neighbours `w` of `v` such that the edge `vw` has colour `i`. -/
def cnt (c : Sym2 V → Option (Fin q)) (v : V) (i : Fin q) : ℕ :=
  ((G.neighborFinset v).filter fun w => c s(v, w) = some i).card

/-- Every colour is used at most `f v` times at `v`. -/
def Valid (f : V → ℕ) (c : Sym2 V → Option (Fin q)) : Prop :=
  ∀ v i, cnt G c v i ≤ f v

lemma cnt_congr {c₁ c₂ : Sym2 V → Option (Fin q)} {v : V}
    (h : ∀ w, G.Adj v w → c₁ s(v, w) = c₂ s(v, w)) (i : Fin q) :
    cnt G c₁ v i = cnt G c₂ v i := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro w hw
  rw [h w (by simpa using hw)]

lemma cnt_update_other (c : Sym2 V → Option (Fin q)) {a b v : V} (o : Option (Fin q))
    (hva : v ≠ a) (hvb : v ≠ b) (i : Fin q) :
    cnt G (Function.update c s(a, b) o) v i = cnt G c v i := by
  apply cnt_congr
  intro w _
  apply Function.update_of_ne
  intro h
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hva h1
  · exact hvb h1

lemma cnt_color_left (c : Sym2 V → Option (Fin q)) {a b : V} (hab : G.Adj a b)
    (hnone : c s(a, b) = none) (γ i : Fin q) :
    cnt G (Function.update c s(a, b) (some γ)) a i =
      cnt G c a i + (if i = γ then 1 else 0) := by
  by_cases hi : i = γ
  · subst hi
    simp only [if_true]
    unfold cnt
    apply card_filter_single (b := b)
    · simpa using hab
    · rw [hnone]; simp
    · simp
    · intro w _ hwb
      rw [Function.update_of_ne]
      intro h
      exact hwb (sym2_eq_left.1 h)
  · simp only [if_neg hi, add_zero]
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro w _
    by_cases hwb : w = b
    · subst hwb
      rw [Function.update_self, hnone]
      simp [Ne.symm hi]
    · rw [Function.update_of_ne]
      intro h
      exact hwb (sym2_eq_left.1 h)

lemma cnt_color (c : Sym2 V → Option (Fin q)) {a b : V} (hab : G.Adj a b)
    (hnone : c s(a, b) = none) (γ : Fin q) (v : V) (i : Fin q) :
    cnt G (Function.update c s(a, b) (some γ)) v i =
      cnt G c v i + (if (v = a ∨ v = b) ∧ i = γ then 1 else 0) := by
  by_cases hva : v = a
  · subst hva
    rw [cnt_color_left G c hab hnone]
    simp
  · by_cases hvb : v = b
    · subst hvb
      have h2 : c s(v, a) = none := by rw [Sym2.eq_swap]; exact hnone
      rw [Sym2.eq_swap, cnt_color_left G c hab.symm h2]
      simp
    · rw [cnt_update_other G c _ hva hvb]
      simp [hva, hvb]

lemma cnt_uncolor_left (c : Sym2 V → Option (Fin q)) {a b : V} (hab : G.Adj a b) {γ : Fin q}
    (hcol : c s(a, b) = some γ) (i : Fin q) :
    cnt G (Function.update c s(a, b) none) a i + (if i = γ then 1 else 0) = cnt G c a i := by
  by_cases hi : i = γ
  · subst hi
    simp only [if_true]
    unfold cnt
    symm
    apply card_filter_single (b := b)
    · simpa using hab
    · simp
    · exact hcol
    · intro w _ hwb
      rw [Function.update_of_ne]
      intro h
      exact hwb (sym2_eq_left.1 h)
  · simp only [if_neg hi, add_zero]
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro w _
    by_cases hwb : w = b
    · subst hwb
      rw [Function.update_self, hcol]
      simp [Ne.symm hi]
    · rw [Function.update_of_ne]
      intro h
      exact hwb (sym2_eq_left.1 h)

lemma cnt_uncolor (c : Sym2 V → Option (Fin q)) {a b : V} (hab : G.Adj a b) {γ : Fin q}
    (hcol : c s(a, b) = some γ) (v : V) (i : Fin q) :
    cnt G (Function.update c s(a, b) none) v i + (if (v = a ∨ v = b) ∧ i = γ then 1 else 0) =
      cnt G c v i := by
  by_cases hva : v = a
  · subst hva
    rw [← cnt_uncolor_left G c hab hcol i]
    simp
  · by_cases hvb : v = b
    · subst hvb
      have h2 : c s(v, a) = some γ := by rw [Sym2.eq_swap]; exact hcol
      rw [← cnt_uncolor_left G c hab.symm h2 i, Sym2.eq_swap]
      simp
    · rw [cnt_update_other G c _ hva hvb]
      simp [hva, hvb]

/-- Pigeonhole: a vertex with `deg v < q * f v` has a colour used fewer than `f v` times. -/
lemma exists_free (f : V → ℕ) (c : Sym2 V → Option (Fin q)) (v : V)
    (hslack : G.degree v < q * f v) : ∃ i : Fin q, cnt G c v i < f v := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have h1 : q * f v ≤ ∑ i : Fin q, cnt G c v i := by
    calc q * f v = ∑ _i : Fin q, f v := by simp
      _ ≤ ∑ i : Fin q, cnt G c v i := Finset.sum_le_sum (fun i _ => hcon i)
  have h2 : ∑ i : Fin q, cnt G c v i ≤ G.degree v := by
    unfold cnt
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ w ∈ G.neighborFinset v, ∑ i : Fin q, (if c s(v, w) = some i then 1 else 0)
        ≤ ∑ _w ∈ G.neighborFinset v, 1 := by
          apply Finset.sum_le_sum
          intro w _
          cases hcw : c s(v, w) with
          | none => simp
          | some j => simp
      _ = G.degree v := by simp
  omega


/-- Shifting a fan: recolour `x ys i` with `bs i` for `i < t` and uncolour `x ys t`. -/
lemma shift (f : V → ℕ) (x : V) (ys : ℕ → V) (bs : ℕ → Fin q) :
    ∀ (t : ℕ) (c : Sym2 V → Option (Fin q)), Valid G f c →
      (∀ i ≤ t, G.Adj x (ys i)) →
      (∀ i ≤ t, ∀ j ≤ t, ys i = ys j → i = j) →
      c s(x, ys 0) = none →
      (∀ i < t, c s(x, ys (i + 1)) = some (bs i)) →
      (∀ i < t, cnt G c (ys i) (bs i) < f (ys i)) →
      ∃ c₂ : Sym2 V → Option (Fin q), Valid G f c₂ ∧ c₂ s(x, ys t) = none ∧
        (∀ i, cnt G c₂ x i = cnt G c x i) ∧
        (∀ i, cnt G c₂ (ys t) i ≤ cnt G c (ys t) i) ∧
        (∀ e, (∀ i ≤ t, e ≠ s(x, ys i)) → c₂ e = c e) ∧
        (∀ e, e ≠ s(x, ys t) → (c e ≠ none ∨ e = s(x, ys 0)) → c₂ e ≠ none) := by
  intro t
  induction t with
  | zero =>
    intro c hc _ _ h0 _ _
    refine ⟨c, hc, h0, fun _ => rfl, fun _ => le_rfl, fun _ _ => rfl, ?_⟩
    intro e he h
    rcases h with h | h
    · exact h
    · exact absurd h he
  | succ t ih =>
    intro c hc hadj hinj h0 hcol hfree
    obtain ⟨c₂, hv₂, hole₂, hx₂, hy₂, hout₂, hkeep₂⟩ :=
      ih c hc (fun i hi => hadj i (by omega))
        (fun i hi j hj => hinj i (by omega) j (by omega)) h0
        (fun i hi => hcol i (by omega)) (fun i hi => hfree i (by omega))
    have hxt : G.Adj x (ys t) := hadj t (by omega)
    have hxt1 : G.Adj x (ys (t + 1)) := hadj (t + 1) le_rfl
    have hne : ys t ≠ ys (t + 1) := by
      intro h
      have := hinj t (by omega) (t + 1) le_rfl h
      omega
    have he1 : c₂ s(x, ys (t + 1)) = some (bs t) := by
      rw [hout₂]
      · exact hcol t (by omega)
      · intro i hi h
        have := hinj (t + 1) le_rfl i (by omega) (sym2_eq_left.1 h)
        omega
    have hfr : cnt G c₂ (ys t) (bs t) < f (ys t) :=
      lt_of_le_of_lt (hy₂ _) (hfree t (by omega))
    have hc3e : Function.update c₂ s(x, ys t) (some (bs t)) s(x, ys (t + 1)) = some (bs t) := by
      rw [Function.update_of_ne (fun h => hne (sym2_eq_left.1 h).symm)]
      exact he1
    have key : ∀ v i,
        cnt G (Function.update (Function.update c₂ s(x, ys t) (some (bs t)))
            s(x, ys (t + 1)) none) v i
          + (if (v = x ∨ v = ys (t + 1)) ∧ i = bs t then 1 else 0)
        = cnt G c₂ v i + (if (v = x ∨ v = ys t) ∧ i = bs t then 1 else 0) := by
      intro v i
      rw [cnt_uncolor G _ hxt1 hc3e v i, cnt_color G c₂ hxt hole₂ (bs t) v i]
    have hx1 : ys t ≠ x := hxt.ne'
    have hx2 : ys (t + 1) ≠ x := hxt1.ne'
    refine ⟨Function.update (Function.update c₂ s(x, ys t) (some (bs t)))
      s(x, ys (t + 1)) none, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v i
      have hk := key v i
      have hv2 := hv₂ v i
      by_cases h1 : v = x
      · subst h1
        simp at hk
        omega
      · by_cases h2 : v = ys t
        · subst h2
          simp [h1, hne] at hk
          split_ifs at hk with hi
          · subst hi
            omega
          · omega
        · simp [h1, h2] at hk
          split_ifs at hk <;> omega
    · exact Function.update_self _ _ _
    · intro i
      have hk := key x i
      simp at hk
      rw [hk]
      exact hx₂ i
    · intro i
      have hk := key (ys (t + 1)) i
      simp [hx2, hne.symm] at hk
      have hsame : cnt G c₂ (ys (t + 1)) i = cnt G c (ys (t + 1)) i := by
        apply cnt_congr
        intro w _
        apply hout₂
        intro j hj h
        rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx2 h1
        · have := hinj (t + 1) le_rfl j (by omega) h1
          omega
      split_ifs at hk <;> omega
    · intro e he
      rw [Function.update_of_ne (he (t + 1) le_rfl), Function.update_of_ne (he t (by omega))]
      exact hout₂ e (fun i hi => he i (by omega))
    · intro e he h
      rw [Function.update_of_ne he]
      by_cases het : e = s(x, ys t)
      · rw [het, Function.update_self]
        simp
      · rw [Function.update_of_ne het]
        exact hkeep₂ e het h

/-- Shift a fan and then colour the last fan edge with a colour free at both ends. -/
lemma shift_color (f : V → ℕ) (x : V) (ys : ℕ → V) (bs : ℕ → Fin q) (t : ℕ)
    (c : Sym2 V → Option (Fin q)) (hc : Valid G f c)
    (hadj : ∀ i ≤ t, G.Adj x (ys i))
    (hinj : ∀ i ≤ t, ∀ j ≤ t, ys i = ys j → i = j)
    (h0 : c s(x, ys 0) = none)
    (hcol : ∀ i < t, c s(x, ys (i + 1)) = some (bs i))
    (hfree : ∀ i < t, cnt G c (ys i) (bs i) < f (ys i))
    (γ : Fin q) (hγx : cnt G c x γ < f x) (hγy : cnt G c (ys t) γ < f (ys t)) :
    ∃ c₃ : Sym2 V → Option (Fin q), Valid G f c₃ ∧ c₃ s(x, ys 0) ≠ none ∧
      ∀ e, c e ≠ none → c₃ e ≠ none := by
  obtain ⟨c₂, hv₂, hole₂, hx₂, hy₂, _, hkeep₂⟩ := shift G f x ys bs t c hc hadj hinj h0 hcol hfree
  have hxt : G.Adj x (ys t) := hadj t le_rfl
  refine ⟨Function.update c₂ s(x, ys t) (some γ), ?_, ?_, ?_⟩
  · intro v i
    rw [cnt_color G c₂ hxt hole₂ γ v i]
    have hv2 := hv₂ v i
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      subst h2
      rcases h1 with h1 | h1
      · subst h1
        have := hx₂ i
        omega
      · subst h1
        have := hy₂ i
        omega
    · omega
  · by_cases h : s(x, ys 0) = s(x, ys t)
    · rw [h, Function.update_self]
      simp
    · rw [Function.update_of_ne h]
      exact hkeep₂ _ h (Or.inr rfl)
  · intro e he
    by_cases h : e = s(x, ys t)
    · rw [h, Function.update_self]
      simp
    · rw [Function.update_of_ne h]
      exact hkeep₂ _ h (Or.inl he)

/-- Swap the colours `α` and `β` on the edge set `D`. -/
def swapOn (c : Sym2 V → Option (Fin q)) (D : Finset (Sym2 V)) (α β : Fin q) :
    Sym2 V → Option (Fin q) :=
  fun e => if e ∈ D then
      (if c e = some α then some β else if c e = some β then some α else c e)
    else c e

/-- Number of neighbours `w` of `v` such that the edge `vw` lies in `D` and has colour `i`. -/
def cntD (c : Sym2 V → Option (Fin q)) (D : Finset (Sym2 V)) (v : V) (i : Fin q) : ℕ :=
  ((G.neighborFinset v).filter fun w => s(v, w) ∈ D ∧ c s(v, w) = some i).card

lemma swapOn_none (c : Sym2 V → Option (Fin q)) (D : Finset (Sym2 V)) (α β : Fin q)
    (e : Sym2 V) : swapOn c D α β e = none ↔ c e = none := by
  unfold swapOn
  split_ifs with h1 h2 h3
  · simp [h2]
  · simp [h3]
  · exact Iff.rfl
  · exact Iff.rfl

lemma swapOn_notMem (c : Sym2 V → Option (Fin q)) {D : Finset (Sym2 V)} (α β : Fin q)
    {e : Sym2 V} (h : e ∉ D) : swapOn c D α β e = c e := by
  unfold swapOn
  rw [if_neg h]

lemma swapOn_mem_right (c : Sym2 V → Option (Fin q)) {D : Finset (Sym2 V)} {α β : Fin q}
    (hαβ : α ≠ β) {e : Sym2 V} (h : e ∈ D) (hc : c e = some β) :
    swapOn c D α β e = some α := by
  unfold swapOn
  rw [if_pos h, hc, if_neg, if_pos rfl]
  intro h2
  exact hαβ (Option.some.inj h2).symm

lemma cnt_swap_other (c : Sym2 V → Option (Fin q)) (D : Finset (Sym2 V)) {α β γ : Fin q}
    (h1 : γ ≠ α) (h2 : γ ≠ β) (v : V) :
    cnt G (swapOn c D α β) v γ = cnt G c v γ := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro w _
  unfold swapOn
  split_ifs with h3 h4 h5
  · rw [h4]
    constructor
    · intro h; exact absurd (Option.some.inj h).symm h2
    · intro h; exact absurd (Option.some.inj h).symm h1
  · rw [h5]
    constructor
    · intro h; exact absurd (Option.some.inj h).symm h1
    · intro h; exact absurd (Option.some.inj h).symm h2
  · exact Iff.rfl
  · exact Iff.rfl

lemma cnt_swap_right (c : Sym2 V → Option (Fin q)) (D : Finset (Sym2 V)) {α β : Fin q}
    (hαβ : α ≠ β) (v : V) :
    cnt G (swapOn c D α β) v β + cntD G c D v β = cnt G c v β + cntD G c D v α := by
  unfold cnt cntD
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  unfold swapOn
  by_cases h1 : s(v, w) ∈ D
  · by_cases h2 : c s(v, w) = some α
    · simp [h1, h2, hαβ]
    · by_cases h3 : c s(v, w) = some β
      · simp [h1, h3, hαβ, hαβ.symm]
      · simp [h1, h2, h3]
  · simp [h1]

lemma cnt_swap_left (c : Sym2 V → Option (Fin q)) (D : Finset (Sym2 V)) {α β : Fin q}
    (hαβ : α ≠ β) (v : V) :
    cnt G (swapOn c D α β) v α + cntD G c D v α = cnt G c v α + cntD G c D v β := by
  unfold cnt cntD
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  unfold swapOn
  by_cases h1 : s(v, w) ∈ D
  · by_cases h2 : c s(v, w) = some α
    · simp [h1, h2, hαβ, hαβ.symm]
    · by_cases h3 : c s(v, w) = some β
      · simp [h1, h3, hαβ.symm]
      · simp [h1, h2, h3]
  · simp [h1]

lemma cntD_le (c : Sym2 V → Option (Fin q)) (D : Finset (Sym2 V)) (v : V) (i : Fin q) :
    cntD G c D v i ≤ cnt G c v i := by
  unfold cntD cnt
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.2⟩

lemma cntD_full (c : Sym2 V → Option (Fin q)) (D : Finset (Sym2 V)) (v : V) (i : Fin q)
    (h : ∀ w, G.Adj v w → c s(v, w) = some i → s(v, w) ∈ D) :
    cntD G c D v i = cnt G c v i := by
  unfold cntD cnt
  congr 1
  apply Finset.filter_congr
  intro w hw
  constructor
  · intro h2; exact h2.2
  · intro h2; exact ⟨h w (by simpa using hw) h2, h2⟩

lemma cntD_insert_left (c : Sym2 V → Option (Fin q)) {D : Finset (Sym2 V)} {a b : V}
    (hab : G.Adj a b) (hnot : s(a, b) ∉ D) {γ : Fin q} (hcol : c s(a, b) = some γ) (i : Fin q) :
    cntD G c (insert s(a, b) D) a i = cntD G c D a i + (if i = γ then 1 else 0) := by
  by_cases hi : i = γ
  · subst hi
    simp only [if_true]
    unfold cntD
    apply card_filter_single (b := b)
    · simpa using hab
    · intro h; exact hnot h.1
    · exact ⟨Finset.mem_insert_self _ _, hcol⟩
    · intro w _ hwb
      have hne : s(a, w) ≠ s(a, b) := fun h => hwb (sym2_eq_left.1 h)
      simp [Finset.mem_insert, hne]
  · simp only [if_neg hi, add_zero]
    unfold cntD
    congr 1
    apply Finset.filter_congr
    intro w _
    by_cases hwb : w = b
    · subst hwb
      have h3 : c s(a, w) ≠ some i := by
        rw [hcol]; intro h; exact hi (Option.some.inj h).symm
      simp [h3]
    · have hne : s(a, w) ≠ s(a, b) := fun h => hwb (sym2_eq_left.1 h)
      simp [Finset.mem_insert, hne]

lemma cntD_insert (c : Sym2 V → Option (Fin q)) {D : Finset (Sym2 V)} {a b : V}
    (hab : G.Adj a b) (hnot : s(a, b) ∉ D) {γ : Fin q} (hcol : c s(a, b) = some γ)
    (v : V) (i : Fin q) :
    cntD G c (insert s(a, b) D) v i =
      cntD G c D v i + (if (v = a ∨ v = b) ∧ i = γ then 1 else 0) := by
  by_cases hva : v = a
  · subst hva
    rw [cntD_insert_left G c hab hnot hcol]
    simp
  · by_cases hvb : v = b
    · subst hvb
      have h2 : c s(v, a) = some γ := by rw [Sym2.eq_swap]; exact hcol
      have h3 : s(v, a) ∉ D := by rw [Sym2.eq_swap]; exact hnot
      rw [Sym2.eq_swap, cntD_insert_left G c hab.symm h3 h2]
      simp
    · have : cntD G c (insert s(a, b) D) v i = cntD G c D v i := by
        unfold cntD
        congr 1
        apply Finset.filter_congr
        intro w _
        have hne : s(v, w) ≠ s(a, b) := by
          intro h
          rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hva h1
          · exact hvb h1
        simp [Finset.mem_insert, hne]
      rw [this]
      simp [hva, hvb]

lemma cntD_empty (c : Sym2 V → Option (Fin q)) (v : V) (i : Fin q) :
    cntD G c ∅ v i = 0 := by
  unfold cntD
  simp

/-- Swapping two colours along a maximal alternating trail starting at `x` with the
`β`-coloured edge `x u`.  The trail is represented by its set `D` of edges. -/
lemma swap_exists (f : V → ℕ) (c : Sym2 V → Option (Fin q)) (hc : Valid G f c)
    {α β : Fin q} (hαβ : α ≠ β) {x u : V} (hxu : G.Adj x u) (hcol : c s(x, u) = some β)
    (hlt : cnt G c x α < cnt G c x β) :
    ∃ (D : Finset (Sym2 V)) (z : V), (∀ e ∈ D, c e = some α ∨ c e = some β) ∧ s(x, u) ∈ D ∧
      Valid G f (swapOn c D α β) ∧ cnt G (swapOn c D α β) x β < cnt G c x β ∧
      (∀ v, v ≠ x → v ≠ z → ∀ γ, cnt G (swapOn c D α β) v γ = cnt G c v γ) := by
  have term : ∀ (D : Finset (Sym2 V)) (w : V) (ε : Bool),
      (∀ e ∈ D, c e = some α ∨ c e = some β) → s(x, u) ∈ D →
      (∀ v, cntD G c D v β + (if v = w ∧ ε = false then 1 else 0) =
        cntD G c D v α + (if v = x then 1 else 0) + (if v = w ∧ ε = true then 1 else 0)) →
      (∀ w', G.Adj w w' → c s(w, w') = some (if ε then α else β) → s(w, w') ∈ D) →
      ∃ (D : Finset (Sym2 V)) (z : V), (∀ e ∈ D, c e = some α ∨ c e = some β) ∧ s(x, u) ∈ D ∧
        Valid G f (swapOn c D α β) ∧ cnt G (swapOn c D α β) x β < cnt G c x β ∧
        (∀ v, v ≠ x → v ≠ z → ∀ γ, cnt G (swapOn c D α β) v γ = cnt G c v γ) := by
    intro D w ε hD hmem hT hfull
    have hfc := cntD_full G c D w (if ε then α else β) hfull
    have core : ∀ v, cnt G (swapOn c D α β) v β ≤ f v ∧ cnt G (swapOn c D α β) v α ≤ f v ∧
        (v = x → cnt G (swapOn c D α β) v β < cnt G c v β) ∧
        (v ≠ x → v ≠ w → cnt G (swapOn c D α β) v β = cnt G c v β ∧
          cnt G (swapOn c D α β) v α = cnt G c v α) := by
      intro v
      have h1 := hT v
      have h2 := cnt_swap_right G c D hαβ v
      have h3 := cnt_swap_left G c D hαβ v
      have h4 := hc v α
      have h5 := hc v β
      have h6 := cntD_le G c D v α
      have h7 := cntD_le G c D v β
      by_cases hvx : v = x
      · subst hvx
        by_cases hvw : v = w
        · subst hvw
          cases ε
          · simp at h1 hfc
            exfalso
            omega
          · simp at h1 hfc
            exact ⟨by omega, by omega, fun _ => by omega, fun h => absurd rfl h⟩
        · cases ε <;> simp [hvw] at h1 <;>
            exact ⟨by omega, by omega, fun _ => by omega, fun h => absurd rfl h⟩
      · by_cases hvw : v = w
        · subst hvw
          cases ε <;> simp [hvx] at h1 hfc <;>
            exact ⟨by omega, by omega, fun h => absurd h hvx, fun _ h => absurd rfl h⟩
        · cases ε <;> simp [hvx, hvw] at h1 <;>
            exact ⟨by omega, by omega, fun h => absurd h hvx, fun _ _ => ⟨by omega, by omega⟩⟩
    refine ⟨D, w, hD, hmem, ?_, (core x).2.2.1 rfl, ?_⟩
    · intro v i
      by_cases hi1 : i = β
      · subst hi1
        exact (core v).1
      · by_cases hi2 : i = α
        · subst hi2
          exact (core v).2.1
        · rw [cnt_swap_other G c D hi2 hi1 v]
          exact hc v i
    · intro v hvx hvw γ
      by_cases hi1 : γ = β
      · subst hi1
        exact ((core v).2.2.2 hvx hvw).1
      · by_cases hi2 : γ = α
        · subst hi2
          exact ((core v).2.2.2 hvx hvw).2
        · exact cnt_swap_other G c D hi2 hi1 v
  have main : ∀ (n : ℕ) (D : Finset (Sym2 V)) (w : V) (ε : Bool),
      Fintype.card (Sym2 V) ≤ D.card + n →
      (∀ e ∈ D, c e = some α ∨ c e = some β) → s(x, u) ∈ D →
      (∀ v, cntD G c D v β + (if v = w ∧ ε = false then 1 else 0) =
        cntD G c D v α + (if v = x then 1 else 0) + (if v = w ∧ ε = true then 1 else 0)) →
      ∃ (D : Finset (Sym2 V)) (z : V), (∀ e ∈ D, c e = some α ∨ c e = some β) ∧ s(x, u) ∈ D ∧
        Valid G f (swapOn c D α β) ∧ cnt G (swapOn c D α β) x β < cnt G c x β ∧
        (∀ v, v ≠ x → v ≠ z → ∀ γ, cnt G (swapOn c D α β) v γ = cnt G c v γ) := by
    intro n
    induction n with
    | zero =>
      intro D w ε hcard hD hmem hT
      apply term D w ε hD hmem hT
      intro w' _ _
      have hDu : D = Finset.univ :=
        Finset.eq_univ_of_card D (le_antisymm (Finset.card_le_univ D) (by simpa using hcard))
      rw [hDu]
      exact Finset.mem_univ _
    | succ n ih =>
      intro D w ε hcard hD hmem hT
      by_cases hext : ∃ w', G.Adj w w' ∧ c s(w, w') = some (if ε then α else β) ∧ s(w, w') ∉ D
      · obtain ⟨w', hadj, hcw, hnot⟩ := hext
        apply ih (insert s(w, w') D) w' (!ε)
        · rw [Finset.card_insert_of_notMem hnot]
          omega
        · intro e he
          rcases Finset.mem_insert.1 he with rfl | he
          · cases ε
            · right
              simpa using hcw
            · left
              simpa using hcw
          · exact hD e he
        · exact Finset.mem_insert_of_mem hmem
        · intro v
          have h1 := hT v
          rw [cntD_insert G c hadj hnot hcw v β, cntD_insert G c hadj hnot hcw v α]
          have hne : w ≠ w' := hadj.ne
          by_cases hvw : v = w
          · subst hvw
            cases ε <;> simp [hne, hαβ, hαβ.symm] at h1 ⊢ <;> omega
          · by_cases hvw' : v = w'
            · subst hvw'
              cases ε <;> simp [hvw, hαβ, hαβ.symm] at h1 ⊢ <;> omega
            · cases ε <;> simp [hvw, hvw', hαβ, hαβ.symm] at h1 ⊢ <;> omega
      · apply term D w ε hD hmem hT
        intro w' hadj hcw
        by_contra hnot
        exact hext ⟨w', hadj, hcw, hnot⟩
  apply main (Fintype.card (Sym2 V)) (insert s(x, u) ∅) u true
  · omega
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact Or.inr hcol
    · simp at he
  · exact Finset.mem_insert_self _ _
  · intro v
    rw [cntD_insert G c hxu (by simp) hcol v β, cntD_insert G c hxu (by simp) hcol v α,
      cntD_empty, cntD_empty]
    have hne : x ≠ u := hxu.ne
    by_cases hvx : v = x
    · subst hvx
      simp [hne, hαβ]
    · by_cases hvu : v = u
      · subst hvu
        simp [hvx, hαβ]
      · simp [hvx, hvu]

/-- Extending a valid colouring of some of the edges by one uncoloured edge (fan and trail argument). -/
lemma extend (f : V → ℕ) (hslack : ∀ v, G.degree v < q * f v)
    (c : Sym2 V → Option (Fin q)) (hc : Valid G f c) {x y₀ : V} (hxy : G.Adj x y₀)
    (hole : c s(x, y₀) = none) :
    ∃ c' : Sym2 V → Option (Fin q), Valid G f c' ∧ c' s(x, y₀) ≠ none ∧
      ∀ e, c e ≠ none → c' e ≠ none := by
  obtain ⟨α, hα⟩ := exists_free G f c x (hslack x)
  have fan : ∀ (n t : ℕ) (ys : ℕ → V) (bs : ℕ → Fin q),
      G.degree x ≤ t + n → ys 0 = y₀ →
      (∀ i ≤ t, G.Adj x (ys i)) →
      (∀ i ≤ t, ∀ j ≤ t, ys i = ys j → i = j) →
      (∀ i < t, c s(x, ys (i + 1)) = some (bs i)) →
      (∀ i < t, cnt G c (ys i) (bs i) < f (ys i)) →
      (∀ i < t, ¬ cnt G c (ys i) α < f (ys i)) →
      ∃ c' : Sym2 V → Option (Fin q), Valid G f c' ∧ c' s(x, y₀) ≠ none ∧
        ∀ e, c e ≠ none → c' e ≠ none := by
    intro n
    induction n with
    | zero =>
      intro t ys bs hdeg _ hadj hinj _ _ _
      exfalso
      have h1 : (Finset.range (t + 1)).card ≤ (G.neighborFinset x).card := by
        apply Finset.card_le_card_of_injOn ys
        · intro i hi
          have hi' : i < t + 1 := by simpa using hi
          simpa using hadj i (by omega)
        · intro i hi j hj hij
          have hi' : i < t + 1 := by simpa using hi
          have hj' : j < t + 1 := by simpa using hj
          exact hinj i (by omega) j (by omega) hij
      rw [Finset.card_range, G.card_neighborFinset_eq_degree] at h1
      omega
    | succ n ih =>
      intro t ys bs hdeg hy0 hadj hinj hcol hfree hnα
      have h0 : c s(x, ys 0) = none := by rw [hy0]; exact hole
      by_cases hαt : cnt G c (ys t) α < f (ys t)
      · obtain ⟨c₃, h1, h2, h3⟩ :=
          shift_color G f x ys bs t c hc hadj hinj h0 hcol hfree α hα hαt
        exact ⟨c₃, h1, by rw [← hy0]; exact h2, h3⟩
      · obtain ⟨b, hb⟩ := exists_free G f c (ys t) (hslack (ys t))
        by_cases hbx : cnt G c x b < f x
        · obtain ⟨c₃, h1, h2, h3⟩ :=
            shift_color G f x ys bs t c hc hadj hinj h0 hcol hfree b hbx hb
          exact ⟨c₃, h1, by rw [← hy0]; exact h2, h3⟩
        · by_cases hnew : ∃ w, G.Adj x w ∧ c s(x, w) = some b ∧ ∀ i ≤ t, w ≠ ys i
          · obtain ⟨w, hxw, hcw, hwne⟩ := hnew
            apply ih (t + 1) (Function.update ys (t + 1) w) (Function.update bs t b)
            · omega
            · rw [Function.update_of_ne (by omega)]
              exact hy0
            · intro i hi
              by_cases hit : i = t + 1
              · subst hit
                rw [Function.update_self]
                exact hxw
              · rw [Function.update_of_ne hit]
                exact hadj i (by omega)
            · intro i hi j hj hij
              by_cases hit : i = t + 1
              · by_cases hjt : j = t + 1
                · omega
                · subst hit
                  rw [Function.update_self, Function.update_of_ne hjt] at hij
                  exact absurd hij (hwne j (by omega))
              · by_cases hjt : j = t + 1
                · subst hjt
                  rw [Function.update_self, Function.update_of_ne hit] at hij
                  exact absurd hij.symm (hwne i (by omega))
                · rw [Function.update_of_ne hit, Function.update_of_ne hjt] at hij
                  exact hinj i (by omega) j (by omega) hij
            · intro i hi
              by_cases hit : i = t
              · subst hit
                rw [Function.update_self, Function.update_self]
                exact hcw
              · rw [Function.update_of_ne (by omega : i + 1 ≠ t + 1), Function.update_of_ne hit]
                exact hcol i (by omega)
            · intro i hi
              by_cases hit : i = t
              · subst hit
                rw [Function.update_of_ne (by omega : i ≠ i + 1), Function.update_self]
                exact hb
              · rw [Function.update_of_ne (by omega : i ≠ t + 1), Function.update_of_ne hit]
                exact hfree i (by omega)
            · intro i hi
              rw [Function.update_of_ne (by omega : i ≠ t + 1)]
              by_cases hit : i = t
              · subst hit
                exact hαt
              · exact hnα i (by omega)
          · -- the fan is stuck: every `b`-edge at `x` is a fan edge
            have hall : ∀ w, G.Adj x w → c s(x, w) = some b → ∃ i ≤ t, w = ys i := by
              intro w hxw hcw
              by_contra hcon
              apply hnew
              refine ⟨w, hxw, hcw, ?_⟩
              intro i hi hwi
              exact hcon ⟨i, hi, hwi⟩
            have hbfull : cnt G c x b = f x := le_antisymm (hc x b) (not_lt.1 hbx)
            have hαb : α ≠ b := by
              intro h
              rw [h] at hα
              exact hbx hα
            have hlt : cnt G c x α < cnt G c x b := by omega
            have hex : ∃ j, j < t ∧ bs j = b := by
              have hpos : 0 < cnt G c x b := by omega
              unfold cnt at hpos
              obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
              rw [Finset.mem_filter] at hw
              obtain ⟨i, hi, hwi⟩ := hall w (by simpa using hw.1) hw.2
              rcases Nat.eq_zero_or_pos i with hi0 | hipos
              · subst hi0
                rw [hwi, h0] at hw
                exact absurd hw.2 (by simp)
              · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
                refine ⟨i', by omega, ?_⟩
                have h1 := hcol i' (by omega)
                rw [← hwi, hw.2] at h1
                exact (Option.some.inj h1).symm
            obtain ⟨j, ⟨hjt, hbj⟩, hjmin⟩ : ∃ j, (j < t ∧ bs j = b) ∧
                ∀ i < j, ¬ (i < t ∧ bs i = b) :=
              ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
            have hej : c s(x, ys (j + 1)) = some b := by rw [hcol j hjt, hbj]
            obtain ⟨D, z, hD, hmem, hv', hxb', hother⟩ :=
              swap_exists G f c hc hαb (hadj (j + 1) (by omega)) hej hlt
            have hn0 : swapOn c D α b s(x, ys 0) = none := (swapOn_none c D α b _).2 h0
            have hkeep : ∀ e, c e ≠ none → swapOn c D α b e ≠ none :=
              fun e he h => he ((swapOn_none c D α b e).1 h)
            have hbsα : ∀ i < t, bs i ≠ α := by
              intro i hi h
              have h1 := hfree i hi
              rw [h] at h1
              exact hnα i hi h1
            have hnotD : ∀ i < t, bs i ≠ b → s(x, ys (i + 1)) ∉ D := by
              intro i hi hne hin
              rcases hD _ hin with h | h
              · rw [hcol i hi] at h
                exact hbsα i hi (Option.some.inj h)
              · rw [hcol i hi] at h
                exact hne (Option.some.inj h)
            have hxβ : cnt G (swapOn c D α b) x b < f x := lt_of_lt_of_le hxb' (hc x b)
            by_cases hj1 : cnt G (swapOn c D α b) (ys j) b < f (ys j)
            · obtain ⟨c₃, h1, h2, h3⟩ :=
                shift_color G f x ys bs j (swapOn c D α b) hv'
                  (fun i hi => hadj i (by omega))
                  (fun i hi k hk => hinj i (by omega) k (by omega)) hn0
                  (fun i hi => by
                    have hne : bs i ≠ b := fun h => hjmin i hi ⟨by omega, h⟩
                    rw [swapOn_notMem c α b (hnotD i (by omega) hne)]
                    exact hcol i (by omega))
                  (fun i hi => by
                    have hne : bs i ≠ b := fun h => hjmin i hi ⟨by omega, h⟩
                    rw [cnt_swap_other G c D (hbsα i (by omega)) hne (ys i)]
                    exact hfree i (by omega))
                  b hxβ hj1
              exact ⟨c₃, h1, by rw [← hy0]; exact h2, fun e he => h3 e (hkeep e he)⟩
            · have hzj : ys j = z := by
                by_contra hne
                have h1 := hother (ys j) (hadj j (by omega)).ne' hne b
                have h2 := hfree j hjt
                rw [hbj] at h2
                omega
              have hαj : cnt G (swapOn c D α b) (ys j) α < f (ys j) := by
                have h2 := cnt_swap_right G c D hαb (ys j)
                have h3 := cnt_swap_left G c D hαb (ys j)
                have h4 := hfree j hjt
                rw [hbj] at h4
                have h5 := hc (ys j) α
                omega
              obtain ⟨t', hjt', ht't, ht'min, hbt'⟩ : ∃ t', j < t' ∧ t' ≤ t ∧
                  (∀ i, j < i → i < t' → bs i = b → s(x, ys (i + 1)) ∉ D) ∧
                  cnt G c (ys t') b < f (ys t') := by
                by_cases hex2 : ∃ i, j < i ∧ i < t ∧ bs i = b ∧ s(x, ys (i + 1)) ∈ D
                · refine ⟨Nat.find hex2, (Nat.find_spec hex2).1, le_of_lt (Nat.find_spec hex2).2.1,
                    ?_, ?_⟩
                  · intro i h1 h2 h3 hin
                    exact Nat.find_min hex2 h2
                      ⟨h1, lt_trans h2 (Nat.find_spec hex2).2.1, h3, hin⟩
                  · have h1 := hfree _ (Nat.find_spec hex2).2.1
                    rw [(Nat.find_spec hex2).2.2.1] at h1
                    exact h1
                · refine ⟨t, hjt, le_rfl, ?_, hb⟩
                  intro i h1 h2 h3 hin
                  exact hex2 ⟨i, h1, h2, h3, hin⟩
              have hzne : ∀ i ≤ t, i ≠ j → ys i ≠ z := by
                intro i hi hij h
                rw [← hzj] at h
                exact hij (hinj i hi j (by omega) h)
              obtain ⟨c₃, h1, h2, h3⟩ :=
                shift_color G f x ys (Function.update bs j α) t' (swapOn c D α b) hv'
                  (fun i hi => hadj i (by omega))
                  (fun i hi k hk => hinj i (by omega) k (by omega)) hn0
                  (fun i hi => by
                    by_cases hij : i = j
                    · subst hij
                      rw [Function.update_self]
                      exact swapOn_mem_right c hαb hmem hej
                    · rw [Function.update_of_ne hij]
                      have hnD : s(x, ys (i + 1)) ∉ D := by
                        by_cases hbi : bs i = b
                        · have hji : j < i := by
                            by_contra hcon
                            exact hjmin i (by omega) ⟨by omega, hbi⟩
                          exact ht'min i hji hi hbi
                        · exact hnotD i (by omega) hbi
                      rw [swapOn_notMem c α b hnD]
                      exact hcol i (by omega))
                  (fun i hi => by
                    by_cases hij : i = j
                    · subst hij
                      rw [Function.update_self]
                      exact hαj
                    · rw [Function.update_of_ne hij,
                        hother (ys i) (hadj i (by omega)).ne' (hzne i (by omega) hij) (bs i)]
                      exact hfree i (by omega))
                  b hxβ (by
                    rw [hother (ys t') (hadj t' ht't).ne' (hzne t' ht't (by omega)) b]
                    exact hbt')
              exact ⟨c₃, h1, by rw [← hy0]; exact h2, fun e he => h3 e (hkeep e he)⟩
  exact fan (G.degree x) 0 (fun _ => y₀) (fun _ => α) (by omega) rfl
    (fun i hi => hxy) (fun i hi j hj _ => by omega)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun i hi => absurd hi (Nat.not_lt_zero i))

/-- Capacity version of Vizing's theorem for simple graphs (Hakimi and Kariv, 1986):
if `deg v < q * f v` for every vertex, the edges can be coloured with `q` colours so that
every colour is used at most `f v` times at `v`. -/
theorem hakimi_kariv (f : V → ℕ) (hslack : ∀ v, G.degree v < q * f v) :
    ∃ c : Sym2 V → Fin q, ∀ v i,
      ((G.neighborFinset v).filter fun w => c s(v, w) = i).card ≤ f v := by
  have step : ∀ (n : ℕ) (c : Sym2 V → Option (Fin q)), Valid G f c →
      (G.edgeFinset.filter fun e => c e = none).card ≤ n →
      ∃ c' : Sym2 V → Option (Fin q), Valid G f c' ∧ ∀ e ∈ G.edgeFinset, c' e ≠ none := by
    intro n
    induction n with
    | zero =>
      intro c hc hcard
      refine ⟨c, hc, ?_⟩
      intro e he hnone
      have hmem : e ∈ G.edgeFinset.filter fun e => c e = none :=
        Finset.mem_filter.2 ⟨he, hnone⟩
      have hpos := Finset.card_pos.2 ⟨e, hmem⟩
      omega
    | succ n ih =>
      intro c hc hcard
      by_cases hall : ∀ e ∈ G.edgeFinset, c e ≠ none
      · exact ⟨c, hc, hall⟩
      · simp only [not_forall, not_not] at hall
        obtain ⟨e, he, hnone⟩ := hall
        induction e using Sym2.inductionOn with
        | hf x y =>
          have hxy : G.Adj x y := by simpa using he
          obtain ⟨c', hv', hne', hkeep⟩ := extend G f hslack c hc hxy hnone
          apply ih c' hv'
          have hsub : (G.edgeFinset.filter fun e => c' e = none) ⊂
              (G.edgeFinset.filter fun e => c e = none) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨s(x, y), Finset.mem_filter.2 ⟨he, hnone⟩,
                fun h => hne' (Finset.mem_filter.1 h).2⟩
            · intro e' he'
              rw [Finset.mem_filter] at he' ⊢
              exact ⟨he'.1, by_contra fun h => hkeep e' h he'.2⟩
          have hlt := Finset.card_lt_card hsub
          omega
  have hvalid0 : Valid G f (fun _ : Sym2 V => (none : Option (Fin q))) := by
    intro v i
    unfold cnt
    simp
  obtain ⟨c, hv, hfull⟩ := step _ _ hvalid0 le_rfl
  by_cases hq : q = 0
  · subst hq
    refine ⟨fun e => False.elim (by have h := hslack (Quot.out e).1; simp at h), ?_⟩
    intro v
    have h := hslack v
    simp at h
  · have hne : NeZero q := ⟨hq⟩
    refine ⟨fun e => (c e).getD 0, ?_⟩
    intro v i
    refine le_trans (le_of_eq ?_) (hv v i)
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro w hw
    have hadj : G.Adj v w := by simpa using hw
    have hne2 := hfull s(v, w) (by simpa using hadj)
    cases hcw : c s(v, w) with
    | none => exact absurd hcw hne2
    | some j => simp [hcw]

end OMA.HK

theorem A1Anc.rootMain : type_of% @OMA.S_arxiv_2309_16624.main := by
  intro k n hk G _ hdeg
  have hslack : ∀ v, G.degree v < (k + 1) * (G.degree v / k) := by
    intro v
    have h1 := hdeg v
    have hkpos : 0 < k := by omega
    have h2 : k ≤ G.degree v / k := by
      rw [Nat.le_div_iff_mul_le hkpos]
      nlinarith
    have h3 := Nat.div_add_mod (G.degree v) k
    have h4 := Nat.mod_lt (G.degree v) hkpos
    nlinarith
  obtain ⟨c, hc⟩ := OMA.HK.hakimi_kariv G (fun v => G.degree v / k) hslack
  refine ⟨c, ?_⟩
  unfold OMA.S_arxiv_2309_16624.IsMajorityEdgeColouring
  intro v i
  calc k * ((G.neighborFinset v).filter fun w => c s(v, w) = i).card
      ≤ k * (G.degree v / k) := Nat.mul_le_mul_left k (hc v i)
    _ ≤ G.degree v := Nat.mul_div_le _ _

theorem OMA.solution : OMA.R_arxiv_2309_16624_R1.H2 := by
  intro k n hk _ G _ hdeg
  exact A1Anc.rootMain k n (by omega) G hdeg
