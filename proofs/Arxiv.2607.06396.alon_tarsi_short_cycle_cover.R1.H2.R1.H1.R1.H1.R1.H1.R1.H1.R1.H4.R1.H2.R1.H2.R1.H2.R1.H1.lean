import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
The (5,11) case. Credit to @chaselario, PR #267359, for the matching,
cycle indexing, local colour and gluing arguments for (5,9), adapted here.
Source: https://github.com/lefttosolve2/open-math-agents/pull/267359

Orient the three chords along their shorter arcs. Start at a chord whose
tail has the smallest forward gap to the next tail. There are 179 possible
ordered tuples (ties allowed). Of these, 18 have a cyclic cut of size at
most three, 160 admit a three-leaf star of compatible pairs, and the last
admits a triangle. Any three positions in the pentagon contain neighbours.
Each certificate below gives explicit cyclic edge and matching colours.
-/

open SimpleGraph Finset

namespace Hendecagon
variable {V : Type} {F : SimpleGraph V}

/-- Delete the two perfect matchings separately. Each complement is
even, and disjointness of the matchings makes their complements cover. -/
lemma fromMatchings [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (t : Fin 3 → V → V)
    (had : ∀ k x, G.Adj x (t k x)) (hinv : ∀ k, Function.Involutive (t k))
    (hneq : ∀ x, t 0 x ≠ t 1 x) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v∈·)).card) ∧
      (∀ v, Even (T.filter (v∈·)).card) := by
  classical
  let M (k) := univ.image fun x => s(x, t k x)
  let R (k) := G.edgeFinset \ M k
  have incident (k) {e : Sym2 V} {x : V} (he : e ∈ M k) (hx : x ∈ e) :
      e = s(x,t k x) := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · rfl
    · rw [hinv k, Sym2.eq_swap]
  have even (k x) : Even ((R k).filter (x∈·)).card := by
    have he : s(x,t k x) ∈ G.incidenceFinset x := by
      rw [G.incidenceFinset_eq_filter]
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr (had k x), by simp⟩
    have eq : (R k).filter (x∈·) = (G.incidenceFinset x).erase s(x,t k x) := by
      ext e
      rw [G.incidenceFinset_eq_filter, mem_erase, mem_filter, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨ha, hn⟩, hx⟩
        exact ⟨fun h => hn (mem_image.mpr ⟨x,mem_univ _,h.symm⟩),ha,hx⟩
      · rintro ⟨hne, ha, hx⟩
        exact ⟨⟨ha,fun h => hne (incident k h hx)⟩,hx⟩
    rw [eq, card_erase_of_mem he, G.card_incidenceFinset_eq_degree, hreg]
    exact ⟨1,rfl⟩
  refine ⟨R 0, R 1, sdiff_subset, sdiff_subset, ?_, even 0, even 1⟩
  refine Subset.antisymm (union_subset sdiff_subset sdiff_subset) ?_
  intro e he
  by_cases h : e ∈ M 0
  · apply mem_union_right
    refine mem_sdiff.mpr ⟨he, fun hm => ?_⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    have eq := incident 1 hm (show x ∈ s(x,t 0 x) by simp)
    rcases Sym2.eq_iff.mp eq with heq | heq
    · exact hneq x heq.2
    · exact (had 1 x).ne heq.1
  · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)

/-- A local colouring chooses one of the two cycle neighbours or the
mate. Agreement across each edge makes each colour an involution. -/
lemma paint [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (m p n : V → V)
    (hm : Function.Involutive m) (hp : ∀ x, p (n x) = x) (hn : ∀ x, n (p x) = x)
    (am : ∀ x, G.Adj x (m x)) (an : ∀ x, G.Adj x (n x))
    (ne : ∀ x, n x ≠ p x ∧ n x ≠ m x ∧ p x ≠ m x)
    (c b : V → Fin 3) (hb : ∀ x, b (m x) = b x)
    (hcol : ∀ x, c x ≠ c (p x) ∧ c x ≠ b x ∧ c (p x) ≠ b x) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v∈·)).card) ∧
      (∀ v, Even (T.filter (v∈·)).card) := by
  let t (k : Fin 3) (x : V) := if c x = k then n x else if c (p x) = k then p x else m x
  have fwd (x) : t (c x) x = n x := by simp [t]
  have back (x) : t (c (p x)) x = p x := by simp [t,(hcol x).1]
  have cross (x) : t (b x) x = m x := by simp [t,(hcol x).2.1,(hcol x).2.2]
  have cases3 (x) (k : Fin 3) : k = c x ∨ k = c (p x) ∨ k = b x := by
    have enum : ∀ a b c k : Fin 3, a ≠ b → a ≠ c → b ≠ c → k = a ∨ k = b ∨ k = c := by decide
    exact enum _ _ _ _ (hcol x).1 (hcol x).2.1 (hcol x).2.2
  apply fromMatchings G hreg t
  · intro k x
    rcases cases3 x k with rfl | rfl | rfl
    · rw [fwd]; exact an x
    · rw [back]; simpa only [hn] using (an (p x)).symm
    · rw [cross]; exact am x
  · intro k x
    rcases cases3 x k with rfl | rfl | rfl
    · rw [fwd]; simpa only [hp] using back (n x)
    · rw [back, fwd, hn]
    · rw [cross]; simpa only [hb] using (cross (m x)).trans (hm x)
  · intro x
    have aux (i j : Fin 3) (h : i ≠ j) : t i x ≠ t j x := by
      obtain ⟨h₁,h₂,h₃⟩ := ne x
      rcases cases3 x i with rfl | rfl | rfl <;>
        rcases cases3 x j with rfl | rfl | rfl <;>
        first | exact (h rfl).elim | (simp only [fwd,back,cross]; grind)
    exact aux 0 1 (by decide)
/-- At the five terminals the common colour is zero. The centre carries
one and its chosen partner carries two. -/
def port {n : ℕ} (q r k : Fin n) : Fin 3 :=
  if k = q then 1 else if k = r then 2 else 0

def free (d i j l z k : Fin 11) : Prop :=
  k ≠ 0 ∧ k ≠ d ∧ k ≠ i ∧ k ≠ j ∧ k ≠ l ∧ k ≠ z

def admissible {n : ℕ} [NeZero n] (c b : Fin n → Fin 3) : Prop :=
  ∀ k, c k ≠ c (k-1) ∧ c k ≠ b k ∧ c (k-1) ≠ b k

def permits (d i j l z q r : Fin 11) : Prop :=
  free d i j l z r ∧ ∃ c b : Fin 11 → Fin 3, admissible c b ∧ b 0 = b d ∧ b i = b j ∧ b l = b z ∧
      ∀ k, free d i j l z k → b k = port q r k

def good (d i j l z : Fin 11) : Prop :=
  (∃ q a b c : Fin 11, free d i j l z q ∧
    (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c) ∧
    permits d i j l z q a ∧ permits d i j l z q b ∧ permits d i j l z q c) ∨
  (∃ q a b : Fin 11, free d i j l z q ∧ (a ≠ b ∧ q ≠ a ∧ q ≠ b) ∧
    permits d i j l z q a ∧ permits d i j l z q b ∧ permits d i j l z a b)

def link (d i j l z x y : Fin 11) : Prop :=
  (x=0 ∧ y=d) ∨ (x=d ∧ y=0) ∨ (x=i ∧ y=j) ∨ (x=j ∧ y=i) ∨ (x=l ∧ y=z) ∨ (x=z ∧ y=l)

def trapped (d i j l z : Fin 11) : Prop :=
  ∃ a b e r : Fin 11, (b=4 ∨ b=6) ∧ (r=3 ∨ r=4 ∨ r=5) ∧ r ≤ b ∧
    link d i j l z a (a+r) ∧
    ∀ x, x ≤ b → x ≠ e → ∃ y, y ≤ b ∧ link d i j l z (a+x) (a+y)

def step (i j : Fin 11) : Prop := i+3=j ∨ i+4=j ∨ i+5=j
def normed (i l : Fin 11) : Prop :=
  i < l ∧ 2*i.val ≤ l.val ∧ i.val + l.val ≤ 11

def first (d i j : Fin 11) : Prop :=
  i ≠ 0 ∧ i ≠ d ∧ j ≠ 0 ∧ j ≠ d ∧ step i j ∧ i.val ≤ 3
def lastPair (d i j l z : Fin 11) : Prop :=
  normed i l ∧
  l ≠ 0 ∧ l ≠ d ∧ l ≠ i ∧ l ≠ j ∧ z ≠ 0 ∧ z ≠ d ∧ z ≠ i ∧ z ≠ j ∧ step l z

lemma pentagon (x y : Fin 5) (h : x+1 = y ∨ y+1 = x) :
    ∃ c, admissible c (port x y) := by
  rcases h with h|h
  · refine ⟨fun k => (![0,1,2,1,2] : Fin 5 → Fin 3) (k-x), ?_⟩
    subst y
    revert x
    unfold admissible
    decide
  · refine ⟨fun k => (![2,1,2,1,0] : Fin 5 → Fin 3) (k-x), ?_⟩
    subst x
    revert y
    unfold admissible
    decide

/-- At most two other pentagon positions fail to be neighbours. -/
lemma partner (q a b c : Fin 5) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c) :
    (q+1 = a ∨ a+1 = q) ∨ (q+1 = b ∨ b+1 = q) ∨ (q+1 = c ∨ c+1 = q) := by
  revert q a b c
  decide

private lemma pat_3_1_4_2_5 : good 3 1 4 2 5 ∨ trapped 3 1 4 2 5 := by
  refine .inr ⟨0, 4, 2, 3, ?_⟩
  unfold link; decide

private lemma pat_3_1_4_2_6 : good 3 1 4 2 6 ∨ trapped 3 1 4 2 6 := by
  refine .inr ⟨0, 4, 2, 3, ?_⟩
  unfold link; decide

private lemma pat_3_1_4_2_7 : good 3 1 4 2 7 ∨ trapped 3 1 4 2 7 := by
  left; left
  refine ⟨8, 5, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,0,2,1,2], ![0,2,1,0,2,2,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,0,2,1,0], ![1,0,2,1,0,0,0,2,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_5_2_6 : good 3 1 5 2 6 ∨ trapped 3 1 5 2 6 := by
  refine .inr ⟨0, 6, 4, 3, ?_⟩
  unfold link; decide

private lemma pat_3_1_5_2_7 : good 3 1 5 2 7 ∨ trapped 3 1 5 2 7 := by
  left; left
  refine ⟨4, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,1,2,0,1,0,1,2,1,2], ![0,2,2,0,1,2,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,2,1,0,1,2,1], ![0,1,2,0,1,1,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_2_5 : good 3 1 6 2 5 ∨ trapped 3 1 6 2 5 := by
  refine .inr ⟨0, 6, 4, 3, ?_⟩
  unfold link; decide

private lemma pat_3_1_6_2_7 : good 3 1 6 2 7 ∨ trapped 3 1 6 2 7 := by
  left; left
  refine ⟨8, 5, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,1,2,1,0,1,0,2,1,2], ![0,2,2,0,0,2,2,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,0,2,1,0], ![1,0,2,1,0,0,0,2,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_5_4_7 : good 3 1 5 4 7 ∨ trapped 3 1 5 4 7 := by
  left; left
  refine ⟨2, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,0,1,2,1], ![0,1,1,0,2,1,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,0], ![2,0,1,2,0,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_5_4_8 : good 3 1 5 4 8 ∨ trapped 3 1 5 4 8 := by
  left; left
  refine ⟨2, 6, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,0,1,2,1], ![0,1,1,0,2,1,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,1,0,1,2], ![0,2,1,0,2,2,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_5_4_9 : good 3 1 5 4 9 ∨ trapped 3 1 5 4 9 := by
  left; left
  refine ⟨2, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,1,0,1,2], ![0,2,1,0,2,2,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,2,1,0,1], ![0,1,1,0,2,1,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_4_7 : good 3 1 6 4 7 ∨ trapped 3 1 6 4 7 := by
  left; left
  refine ⟨8, 5, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,0,2,1,2], ![0,0,0,0,1,2,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,0,2,1,0], ![1,0,0,1,1,0,0,1,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_4_8 : good 3 1 6 4 8 ∨ trapped 3 1 6 4 8 := by
  left; left
  refine ⟨2, 5, 7, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,1,2,1,2], ![1,1,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,0], ![2,0,1,2,0,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_4_9 : good 3 1 6 4 9 ∨ trapped 3 1 6 4 9 := by
  left; left
  refine ⟨2, 5, 7, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,1,2,1,2], ![1,1,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,0], ![2,0,1,2,0,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_5_8 : good 3 1 4 5 8 ∨ trapped 3 1 4 5 8 := by
  left; left
  refine ⟨2, 7, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,0,2,1,0,2,1,2], ![0,2,1,0,2,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,2,1,2,0,1,2], ![0,2,1,0,2,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,0,2,1,2,1,2,1,0], ![1,1,1,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_5_9 : good 3 1 4 5 9 ∨ trapped 3 1 4 5 9 := by
  left; left
  refine ⟨6, 7, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,0,1,2,1,2], ![0,0,0,0,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,0,2,1,0,2,1], ![0,0,0,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,0,2,1,2,0,1], ![0,0,0,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_5_10 : good 3 1 4 5 10 ∨ trapped 3 1 4 5 10 := by
  refine .inr ⟨0, 4, 2, 3, ?_⟩
  unfold link; decide

private lemma pat_3_1_6_5_8 : good 3 1 6 5 8 ∨ trapped 3 1 6 5 8 := by
  left; left
  refine ⟨2, 7, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,0,1,2,0,1,2], ![0,2,1,0,0,1,2,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,0], ![2,0,1,2,0,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_5_9 : good 3 1 6 5 9 ∨ trapped 3 1 6 5 9 := by
  left; left
  refine ⟨2, 7, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,0,1], ![0,1,1,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_5_10 : good 3 1 6 5 10 ∨ trapped 3 1 6 5 10 := by
  left; left
  refine ⟨2, 4, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,0,1,0,2,1,2,1,0], ![1,1,1,1,2,2,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,0,1,2,1,0,2], ![0,2,1,0,0,1,2,0,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_6_9 : good 3 1 4 6 9 ∨ trapped 3 1 4 6 9 := by
  left; left
  refine ⟨5, 2, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,0,2,1,2,1,2,1], ![0,1,2,0,1,1,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,0,2,1,0,2,1], ![0,0,0,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,0,2,1,2,0,1], ![0,0,0,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_6_10 : good 3 1 4 6 10 ∨ trapped 3 1 4 6 10 := by
  left; left
  refine ⟨7, 2, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,1,0,1,2,0,2,1,2,0], ![2,2,2,2,2,0,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,0,2,1,0,2], ![0,0,0,0,0,0,1,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_5_6_9 : good 3 1 5 6 9 ∨ trapped 3 1 5 6 9 := by
  left; left
  refine ⟨2, 4, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,2,1,2,1], ![0,1,1,0,2,1,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,0,1], ![0,1,1,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_5_6_10 : good 3 1 5 6 10 ∨ trapped 3 1 5 6 10 := by
  left; left
  refine ⟨2, 4, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,2,1,2,1], ![0,1,1,0,2,1,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,0,1,2,1,0], ![2,0,1,2,0,0,2,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,0,1], ![0,1,1,0,0,1,2,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_7_10 : good 3 1 4 7 10 ∨ trapped 3 1 4 7 10 := by
  left; left
  refine ⟨2, 5, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,1,2,1,2], ![0,2,1,0,2,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,0,2,1,0,2,1,2,0], ![1,1,1,1,1,0,2,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,0,2,1,2,0,1,2,0], ![1,1,1,1,1,0,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_5_7_10 : good 3 1 5 7 10 ∨ trapped 3 1 5 7 10 := by
  left; left
  refine ⟨2, 4, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,2,1,2,1], ![0,1,1,0,2,1,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,0,1,2,0], ![2,0,1,2,0,0,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_7_10 : good 3 1 6 7 10 ∨ trapped 3 1 6 7 10 := by
  left; left
  refine ⟨2, 4, 5, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,0,1,2,0,2,1,2,0], ![1,1,1,1,2,0,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,1,2,1,2], ![1,1,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,0,1,2,0], ![2,0,1,2,0,0,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_8_2 : good 3 1 4 8 2 ∨ trapped 3 1 4 8 2 := by
  left; left
  refine ⟨5, 6, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,2,1,2,0,1,2,1,2,1], ![0,0,0,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,2,1,0,1,2,1], ![0,1,2,0,1,1,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,2,1,2,0,1,2], ![0,2,1,0,2,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_5_8_2 : good 3 1 5 8 2 ∨ trapped 3 1 5 8 2 := by
  left; left
  refine ⟨4, 6, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,0,1,2,1,2,1], ![2,1,0,2,1,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,2,1,0,1,2,1], ![0,1,2,0,1,1,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,1,2,0,1,2,1,0,1,2], ![0,2,2,0,1,2,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_8_2 : good 3 1 6 8 2 ∨ trapped 3 1 6 8 2 := by
  left; left
  refine ⟨4, 5, 7, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,2], ![0,0,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,0,1,2,1,2], ![1,2,0,1,1,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_9_2 : good 3 1 4 9 2 ∨ trapped 3 1 4 9 2 := by
  refine .inr ⟨0, 4, 2, 3, ?_⟩
  unfold link; decide

private lemma pat_3_1_5_9_2 : good 3 1 5 9 2 ∨ trapped 3 1 5 9 2 := by
  left; left
  refine ⟨4, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,0,1,2,1,2,1], ![2,1,0,2,1,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,1,2,0,1,2,1,0,1,2], ![0,2,2,0,1,2,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,2,1,2,1,0,1], ![0,1,2,0,1,1,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_9_2 : good 3 1 6 9 2 ∨ trapped 3 1 6 9 2 := by
  left; left
  refine ⟨4, 5, 7, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,2], ![0,0,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,0,1,2,1,2], ![1,2,0,1,1,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_4_10_2 : good 3 1 4 10 2 ∨ trapped 3 1 4 10 2 := by
  refine .inr ⟨0, 4, 2, 3, ?_⟩
  unfold link; decide

private lemma pat_3_1_5_10_2 : good 3 1 5 10 2 ∨ trapped 3 1 5 10 2 := by
  refine .inr ⟨10, 4, 2, 3, ?_⟩
  unfold link; decide

private lemma pat_3_1_5_10_4 : good 3 1 5 10 4 ∨ trapped 3 1 5 10 4 := by
  refine .inr ⟨10, 6, 3, 5, ?_⟩
  unfold link; decide

private lemma pat_3_1_6_10_2 : good 3 1 6 10 2 ∨ trapped 3 1 6 10 2 := by
  left; left
  refine ⟨7, 4, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,0,2,1,2,1], ![2,1,0,2,2,0,1,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,0,2,1,0,1], ![0,1,2,0,0,0,1,1,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_1_6_10_4 : good 3 1 6 10 4 ∨ trapped 3 1 6 10 4 := by
  left; left
  refine ⟨7, 2, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,0,2,1,2,1], ![0,1,2,0,0,0,1,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,0,2,1,0,2], ![1,2,0,1,1,0,2,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_4_7 : good 3 2 5 4 7 ∨ trapped 3 2 5 4 7 := by
  left; left
  refine ⟨8, 1, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,1,2,0,1,2,0,2,1,2], ![0,2,2,0,1,2,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,0,2,1,0], ![1,0,0,1,1,0,0,1,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_4_8 : good 3 2 5 4 8 ∨ trapped 3 2 5 4 8 := by
  left; left
  refine ⟨1, 6, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,0,1,2,1], ![0,1,1,0,2,1,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,0,2,1,2,0,1,2], ![1,1,1,1,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_4_9 : good 3 2 5 4 9 ∨ trapped 3 2 5 4 9 := by
  left; left
  refine ⟨1, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,1,2,1,0,2,1], ![0,1,2,0,1,2,0,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,2,1,0,1], ![0,1,1,0,2,1,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_4_7 : good 3 2 6 4 7 ∨ trapped 3 2 6 4 7 := by
  left; left
  refine ⟨1, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,2,1,2,1], ![0,1,2,0,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,0,1,2,1], ![2,1,0,2,1,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,0,1,2,0,1,2,1,0], ![1,1,1,1,2,0,1,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_4_8 : good 3 2 6 4 8 ∨ trapped 3 2 6 4 8 := by
  left; left
  refine ⟨5, 1, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,0,2,1,2,1,2], ![0,2,1,0,0,1,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,0,2,1,0,2,1,2], ![0,0,0,0,1,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,0,2,1,2,0,1,2], ![0,0,0,0,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_4_9 : good 3 2 6 4 9 ∨ trapped 3 2 6 4 9 := by
  left; left
  refine ⟨1, 5, 7, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,2,1,2,1], ![0,1,2,0,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,2,0,1,2,1,2], ![1,1,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,0,2,1], ![2,1,0,2,1,0,0,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_4_8 : good 3 2 7 4 8 ∨ trapped 3 2 7 4 8 := by
  left; left
  refine ⟨1, 5, 6, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,0,1,2,0,1,2,1], ![0,1,1,0,2,2,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,0,2,1,2,0,2,1,0], ![1,1,1,1,1,0,0,1,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_4_9 : good 3 2 7 4 9 ∨ trapped 3 2 7 4 9 := by
  left; left
  refine ⟨1, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,0,1], ![2,1,0,2,1,0,0,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_5_8 : good 3 2 6 5 8 ∨ trapped 3 2 6 5 8 := by
  left; left
  refine ⟨1, 4, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,2,1,2,1], ![2,1,0,2,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,0,1,2,1], ![0,1,2,0,0,2,2,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,1,0,1,2], ![1,1,1,1,0,2,1,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_5_9 : good 3 2 6 5 9 ∨ trapped 3 2 6 5 9 := by
  left; left
  refine ⟨1, 4, 7, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,2,1,2,1], ![2,1,0,2,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,2,0,1,2,1,2], ![1,1,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_5_10 : good 3 2 6 5 10 ∨ trapped 3 2 6 5 10 := by
  left; left
  refine ⟨1, 4, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,0,1,0,2,1,2,1,0], ![1,1,1,1,2,2,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,2,0,1,2,1,2], ![1,1,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,2,1,0,1], ![0,1,2,0,0,2,2,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_5_8 : good 3 2 7 5 8 ∨ trapped 3 2 7 5 8 := by
  left; left
  refine ⟨4, 1, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,1,2,0,2,1,0,2,1,2], ![0,2,2,0,1,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,0,2,1,2,0,1,2], ![0,0,0,0,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_5_9 : good 3 2 7 5 9 ∨ trapped 3 2 7 5 9 := by
  left; left
  refine ⟨1, 4, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,2,1,2,1], ![2,1,0,2,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_5_10 : good 3 2 7 5 10 ∨ trapped 3 2 7 5 10 := by
  left; left
  refine ⟨1, 4, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,2,1,2,1], ![2,1,0,2,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_6_9 : good 3 2 5 6 9 ∨ trapped 3 2 5 6 9 := by
  left; left
  refine ⟨1, 4, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,2,1,2,1], ![0,1,1,0,2,1,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,0,1], ![0,1,1,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_6_10 : good 3 2 5 6 10 ∨ trapped 3 2 5 6 10 := by
  left; left
  refine ⟨7, 4, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,0,1,2,0,2,1,2,0], ![2,0,0,2,2,0,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,0,2,1,0,2], ![0,0,0,0,0,0,1,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_6_9 : good 3 2 7 6 9 ∨ trapped 3 2 7 6 9 := by
  left; left
  refine ⟨1, 4, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,2,1,2,1], ![2,1,0,2,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,0,1], ![0,1,1,0,0,0,2,1,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_6_10 : good 3 2 7 6 10 ∨ trapped 3 2 7 6 10 := by
  left; left
  refine ⟨1, 4, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,0,1,2,0,2,1,2,0], ![1,1,1,1,2,0,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,0,1], ![0,1,1,0,0,0,2,1,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_7_10 : good 3 2 5 7 10 ∨ trapped 3 2 5 7 10 := by
  left; left
  refine ⟨4, 1, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,1,2,0,1,2,1,2,1,2], ![0,2,2,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,0,2,1,2,0], ![1,0,0,1,1,0,2,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,0,1,2,0], ![1,0,0,1,1,0,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_7_1 : good 3 2 5 7 1 ∨ trapped 3 2 5 7 1 := by
  left; left
  refine ⟨4, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,0,1,0,2,1,2,1], ![0,1,2,0,1,2,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,1,2,0,1,2,1], ![0,1,2,0,1,2,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_7_10 : good 3 2 6 7 10 ∨ trapped 3 2 6 7 10 := by
  left; left
  refine ⟨1, 4, 5, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,0,1,2,0,2,1,2,0], ![1,1,1,1,2,0,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,2,1,2,1], ![0,1,2,0,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,2,0,2,1,0,2], ![1,1,1,1,0,0,1,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_7_1 : good 3 2 6 7 1 ∨ trapped 3 2 6 7 1 := by
  left; left
  refine ⟨4, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,2], ![0,0,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,0,1,2,1], ![2,1,0,2,1,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_8_1 : good 3 2 5 8 1 ∨ trapped 3 2 5 8 1 := by
  left; left
  refine ⟨4, 7, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,2,0,2,1,0,2,1,2], ![1,1,1,1,1,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,1,2,0,1,2,1,0,1,2], ![0,2,2,0,1,2,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_8_1 : good 3 2 6 8 1 ∨ trapped 3 2 6 8 1 := by
  left; left
  refine ⟨4, 5, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,2], ![0,0,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_8_1 : good 3 2 7 8 1 ∨ trapped 3 2 7 8 1 := by
  left; left
  refine ⟨4, 5, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,2], ![0,0,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_5_9_1 : good 3 2 5 9 1 ∨ trapped 3 2 5 9 1 := by
  left; left
  refine ⟨6, 7, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,0,1,2,1,2], ![0,0,0,0,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,0,1], ![0,1,1,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_6_9_1 : good 3 2 6 9 1 ∨ trapped 3 2 6 9 1 := by
  left; left
  refine ⟨4, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,2], ![0,0,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_3_2_7_9_1 : good 3 2 7 9 1 ∨ trapped 3 2 7 9 1 := by
  left; left
  refine ⟨4, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,2], ![0,0,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_2_6 : good 4 1 5 2 6 ∨ trapped 4 1 5 2 6 := by
  refine .inr ⟨0, 6, 3, 4, ?_⟩
  unfold link; decide

private lemma pat_4_1_5_2_7 : good 4 1 5 2 7 ∨ trapped 4 1 5 2 7 := by
  left; left
  refine ⟨3, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,0,2,0,1,0,1,2,1,2], ![1,2,2,1,1,2,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,0,1,2,1], ![0,0,2,1,0,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_2_5 : good 4 1 6 2 5 ∨ trapped 4 1 6 2 5 := by
  refine .inr ⟨0, 6, 3, 4, ?_⟩
  unfold link; decide

private lemma pat_4_1_6_2_7 : good 4 1 6 2 7 ∨ trapped 4 1 6 2 7 := by
  left; left
  refine ⟨3, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,0,2,0,1,0,1,2,1,2], ![1,2,2,1,1,2,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,0,1,2,1], ![0,0,2,1,0,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_3_6 : good 4 1 5 3 6 ∨ trapped 4 1 5 3 6 := by
  refine .inr ⟨0, 6, 2, 4, ?_⟩
  unfold link; decide

private lemma pat_4_1_5_3_7 : good 4 1 5 3 7 ∨ trapped 4 1 5 3 7 := by
  left; left
  refine ⟨2, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,0,1,2,1,2], ![0,0,1,2,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,1,0,2,1,0,1,2,1], ![2,1,1,2,2,1,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,1,2,1,0], ![2,2,1,0,2,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_3_8 : good 4 1 5 3 8 ∨ trapped 4 1 5 3 8 := by
  left; left
  refine ⟨2, 6, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,0,2,1,2], ![0,0,1,1,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_3_7 : good 4 1 6 3 7 ∨ trapped 4 1 6 3 7 := by
  left; right
  refine ⟨8, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,0,2,1,0], ![1,0,0,1,1,0,0,1,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,1,2,0,1], ![0,0,0,0,0,0,0,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_3_8 : good 4 1 6 3 8 ∨ trapped 4 1 6 3 8 := by
  left; left
  refine ⟨7, 2, 5, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,0,1,2,1,2,0,1,2,1], ![0,0,2,2,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,1,0,1,0,2,1,2,1], ![2,2,0,0,2,2,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,0,2,0,1,2], ![1,2,0,1,1,0,2,1,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_5_8 : good 4 1 6 5 8 ∨ trapped 4 1 6 5 8 := by
  left; left
  refine ⟨2, 3, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,0,1,2,0,1,2], ![0,2,1,0,0,1,2,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_5_9 : good 4 1 6 5 9 ∨ trapped 4 1 6 5 9 := by
  left; left
  refine ⟨2, 3, 7, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_5_10 : good 4 1 6 5 10 ∨ trapped 4 1 6 5 10 := by
  left; left
  refine ⟨2, 3, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,0,1,2,1,0,2], ![0,2,1,0,0,1,2,0,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_6_9 : good 4 1 5 6 9 ∨ trapped 4 1 5 6 9 := by
  left; left
  refine ⟨2, 3, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,0,1], ![0,1,1,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_6_10 : good 4 1 5 6 10 ∨ trapped 4 1 5 6 10 := by
  left; left
  refine ⟨2, 3, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,0,1,2,1,0], ![2,2,1,0,2,2,2,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,0,1], ![0,1,1,0,0,1,2,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_7_10 : good 4 1 5 7 10 ∨ trapped 4 1 5 7 10 := by
  left; left
  refine ⟨2, 3, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,0,1,2,0], ![2,2,1,0,2,2,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_7_10 : good 4 1 6 7 10 ∨ trapped 4 1 6 7 10 := by
  left; left
  refine ⟨2, 3, 5, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,0,2,1,2,0], ![2,2,1,0,2,2,2,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,2,1,0,2], ![0,2,1,0,0,0,2,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_8_2 : good 4 1 5 8 2 ∨ trapped 4 1 5 8 2 := by
  left; left
  refine ⟨3, 6, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,1,2,1,2,1], ![2,2,0,1,2,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,0,2,1,2], ![0,0,1,1,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_8_2 : good 4 1 6 8 2 ∨ trapped 4 1 6 8 2 := by
  left; left
  refine ⟨3, 5, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,1,2,1,2,1], ![2,2,0,1,2,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,0,2,1,2], ![0,0,1,1,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_9_2 : good 4 1 5 9 2 ∨ trapped 4 1 5 9 2 := by
  left; left
  refine ⟨3, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,1,2,1,2,1], ![2,2,0,1,2,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,0,2,0,1,2,1,0,1,2], ![1,2,2,1,1,2,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,2,1,0,1], ![0,0,2,1,0,0,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_9_3 : good 4 1 5 9 3 ∨ trapped 4 1 5 9 3 := by
  left; left
  refine ⟨2, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,0,1,2], ![0,0,1,2,0,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,1,0,2,1,2,1,0,1], ![2,1,1,2,2,1,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_9_2 : good 4 1 6 9 2 ∨ trapped 4 1 6 9 2 := by
  left; left
  refine ⟨3, 5, 7, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,1,2,1,2,1], ![2,2,0,1,2,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,0,1,2,1,2], ![1,2,0,1,1,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,2,1,0,1], ![0,0,2,1,0,0,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_9_3 : good 4 1 6 9 3 ∨ trapped 4 1 6 9 3 := by
  left; left
  refine ⟨7, 2, 5, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,0,2,1,2,1], ![0,1,2,0,0,0,1,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,1,0,1,0,2,1,2,1], ![2,2,0,0,2,2,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_5_10_2 : good 4 1 5 10 2 ∨ trapped 4 1 5 10 2 := by
  refine .inr ⟨10, 6, 4, 3, ?_⟩
  unfold link; decide

private lemma pat_4_1_5_10_3 : good 4 1 5 10 3 ∨ trapped 4 1 5 10 3 := by
  refine .inr ⟨10, 6, 3, 4, ?_⟩
  unfold link; decide

private lemma pat_4_1_6_10_2 : good 4 1 6 10 2 ∨ trapped 4 1 6 10 2 := by
  left; left
  refine ⟨3, 5, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,0,2,0,1,2,1,2,1,0], ![1,0,2,1,1,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,0,1,2,1,2], ![1,2,0,1,1,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,1,0,2], ![0,0,1,1,0,0,0,0,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_1_6_10_3 : good 4 1 6 10 3 ∨ trapped 4 1 6 10 3 := by
  left; left
  refine ⟨2, 5, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,0,1,2,1,2,1,0], ![2,0,1,2,2,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,1,0,2], ![0,0,1,1,0,0,0,0,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_6_5_8 : good 4 2 6 5 8 ∨ trapped 4 2 6 5 8 := by
  left; left
  refine ⟨1, 3, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,0,1,2,1], ![0,1,2,0,0,2,2,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,2,1,2,0,1,2], ![1,1,0,0,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_6_5_9 : good 4 2 6 5 9 ∨ trapped 4 2 6 5 9 := by
  left; left
  refine ⟨1, 3, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,0,1], ![0,1,1,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_6_5_10 : good 4 2 6 5 10 ∨ trapped 4 2 6 5 10 := by
  left; left
  refine ⟨1, 3, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,1,0,1,2,1,0], ![1,1,2,0,1,2,2,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,2,1,0,1], ![0,1,2,0,0,2,2,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_7_5_8 : good 4 2 7 5 8 ∨ trapped 4 2 7 5 8 := by
  left; left
  refine ⟨1, 3, 6, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,2,1,2,0,1,2], ![1,1,0,0,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_7_5_9 : good 4 2 7 5 9 ∨ trapped 4 2 7 5 9 := by
  left; left
  refine ⟨1, 3, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_7_5_10 : good 4 2 7 5 10 ∨ trapped 4 2 7 5 10 := by
  left; left
  refine ⟨1, 3, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_5_6_9 : good 4 2 5 6 9 ∨ trapped 4 2 5 6 9 := by
  left; left
  refine ⟨1, 3, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,0,2,1], ![0,1,1,0,0,1,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,0,1], ![0,1,1,0,0,1,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_5_6_10 : good 4 2 5 6 10 ∨ trapped 4 2 5 6 10 := by
  left; left
  refine ⟨1, 3, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,1,0,1,2,1,0], ![1,1,2,0,1,2,2,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,0,1], ![0,1,1,0,0,1,2,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_7_6_9 : good 4 2 7 6 9 ∨ trapped 4 2 7 6 9 := by
  left; left
  refine ⟨1, 3, 5, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_7_6_10 : good 4 2 7 6 10 ∨ trapped 4 2 7 6 10 := by
  left; left
  refine ⟨1, 3, 5, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_5_7_10 : good 4 2 5 7 10 ∨ trapped 4 2 5 7 10 := by
  left; left
  refine ⟨1, 3, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,1,2,0,1,2,0], ![1,1,2,0,1,2,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_5_7_1 : good 4 2 5 7 1 ∨ trapped 4 2 5 7 1 := by
  left; left
  refine ⟨3, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,0,2,1,0,1,2,1,2,1], ![0,0,2,1,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,1,2,1,0,1,2,1], ![2,2,0,1,2,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_6_7_10 : good 4 2 6 7 10 ∨ trapped 4 2 6 7 10 := by
  left; left
  refine ⟨3, 1, 5, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,0,1,2,1,2,1,2,1], ![2,2,0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,2], ![0,0,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,0,1,2,0], ![1,0,0,1,1,0,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_6_7_1 : good 4 2 6 7 1 ∨ trapped 4 2 6 7 1 := by
  left; left
  refine ⟨3, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,2], ![0,0,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,1,2,1,0,1,2,1], ![2,2,0,1,2,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_5_8_1 : good 4 2 5 8 1 ∨ trapped 4 2 5 8 1 := by
  left; left
  refine ⟨3, 6, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,0,2,1,0,1,2,1,2,1], ![0,0,2,1,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,0,2,1,0,2,1,2], ![1,1,1,1,1,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_6_8_1 : good 4 2 6 8 1 ∨ trapped 4 2 6 8 1 := by
  left; left
  refine ⟨3, 5, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,2], ![0,0,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,0,1,2,1,2], ![0,0,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_7_8_1 : good 4 2 7 8 1 ∨ trapped 4 2 7 8 1 := by
  left; left
  refine ⟨3, 5, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,2,0,1,2,0,2,1,2], ![1,1,1,1,1,2,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_5_9_1 : good 4 2 5 9 1 ∨ trapped 4 2 5 9 1 := by
  left; left
  refine ⟨3, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,0,2,1,0,1,2,1,2,1], ![0,0,2,1,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,2,1,0], ![1,0,0,1,1,0,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_5_9_3 : good 4 2 5 9 3 ∨ trapped 4 2 5 9 3 := by
  left; left
  refine ⟨1, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1,2,1], ![0,1,1,0,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,0,1,2], ![1,1,0,2,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,1,2,1,2,1,0], ![1,1,2,0,1,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_6_9_1 : good 4 2 6 9 1 ∨ trapped 4 2 6 9 1 := by
  left; left
  refine ⟨3, 5, 7, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,2], ![0,0,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,0,1,2,1,2], ![0,0,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,2,1,0,1,2], ![1,2,0,1,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_6_9_3 : good 4 2 6 9 3 ∨ trapped 4 2 6 9 3 := by
  left; left
  refine ⟨1, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,2,1,2,1], ![0,1,2,0,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,0,1,2], ![1,1,0,2,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,2,1,0,1], ![2,1,0,2,2,0,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_7_9_1 : good 4 2 7 9 1 ∨ trapped 4 2 7 9 1 := by
  left; left
  refine ⟨6, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,1,0,2,1,2,1,2], ![0,0,0,0,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,0,1,0,2,1], ![0,1,2,0,0,0,1,2,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,0,1,2,0,1], ![0,1,2,0,0,0,1,2,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_2_7_9_3 : good 4 2 7 9 3 ∨ trapped 4 2 7 9 3 := by
  left; left
  refine ⟨1, 5, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_7_6_9 : good 4 3 7 6 9 ∨ trapped 4 3 7 6 9 := by
  left; left
  refine ⟨1, 2, 5, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,0,1,0,1,2], ![1,1,0,2,1,0,2,2,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_7_6_10 : good 4 3 7 6 10 ∨ trapped 4 3 7 6 10 := by
  left; left
  refine ⟨1, 2, 5, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,0,1,2,1], ![2,1,0,2,2,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_8_6_9 : good 4 3 8 6 9 ∨ trapped 4 3 8 6 9 := by
  left; left
  refine ⟨1, 2, 5, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,0,1,0,1,2], ![1,1,0,2,1,0,2,2,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_8_6_10 : good 4 3 8 6 10 ∨ trapped 4 3 8 6 10 := by
  left; left
  refine ⟨1, 2, 5, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,0,1,2,1], ![2,1,0,2,2,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_6_7_10 : good 4 3 6 7 10 ∨ trapped 4 3 6 7 10 := by
  left; left
  refine ⟨1, 2, 5, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,0,2,1,0,2], ![1,1,0,2,1,0,2,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_6_7_1 : good 4 3 6 7 1 ∨ trapped 4 3 6 7 1 := by
  left; left
  refine ⟨2, 5, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,2], ![0,0,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,0,1,2,0,1,2,1,0], ![2,2,1,1,2,0,1,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_8_7_10 : good 4 3 8 7 10 ∨ trapped 4 3 8 7 10 := by
  left; left
  refine ⟨1, 2, 5, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,0,1,2], ![1,1,0,2,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_8_7_1 : good 4 3 8 7 1 ∨ trapped 4 3 8 7 1 := by
  left; left
  refine ⟨2, 5, 6, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,2,0,1,2,0,2,1,2], ![1,1,1,1,1,2,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_6_8_1 : good 4 3 6 8 1 ∨ trapped 4 3 6 8 1 := by
  left; left
  refine ⟨2, 5, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,2], ![0,0,1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,0,1,2,1,2], ![0,0,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,0,1,2], ![0,2,1,0,0,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_6_8_2 : good 4 3 6 8 2 ∨ trapped 4 3 6 8 2 := by
  left; left
  refine ⟨5, 1, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,1,0,2,1,2,1,2,1], ![2,2,0,0,2,1,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,0,1,0,2,1,2], ![0,0,1,2,0,1,2,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,0,1,2,0,1,2], ![0,0,1,2,0,1,2,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_7_8_1 : good 4 3 7 8 1 ∨ trapped 4 3 7 8 1 := by
  left; left
  refine ⟨2, 5, 6, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,2,0,1,2,0,2,1,2], ![1,1,1,1,1,2,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,0,1,2,1,2], ![0,0,1,2,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,0,1,2], ![0,2,1,0,0,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_4_3_7_8_2 : good 4 3 7 8 2 ∨ trapped 4 3 7 8 2 := by
  left; left
  refine ⟨1, 5, 6, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,1,2], ![1,1,0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,0,1,2,1,2], ![1,1,0,2,1,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,0,2,1,2,0,2,1,0], ![1,1,1,1,1,0,0,1,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_2_6 : good 5 1 4 2 6 ∨ trapped 5 1 4 2 6 := by
  refine .inr ⟨0, 6, 3, 5, ?_⟩
  unfold link; decide

private lemma pat_5_1_4_2_7 : good 5 1 4 2 7 ∨ trapped 5 1 4 2 7 := by
  left; left
  refine ⟨8, 3, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,0,2,1,2], ![0,0,1,2,0,0,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,2,1,0,2,1,0], ![1,1,2,0,1,1,0,2,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_2_7 : good 5 1 6 2 7 ∨ trapped 5 1 6 2 7 := by
  left; left
  refine ⟨8, 3, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,0,2,1,2], ![0,0,1,2,0,0,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,0,2,1,0], ![1,1,1,0,0,1,1,1,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_3_6 : good 5 1 4 3 6 ∨ trapped 5 1 4 3 6 := by
  refine .inr ⟨0, 6, 2, 5, ?_⟩
  unfold link; decide

private lemma pat_5_1_4_3_7 : good 5 1 4 3 7 ∨ trapped 5 1 4 3 7 := by
  left; left
  refine ⟨2, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,0,1,2,1,2], ![0,0,1,2,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,0,2,1,2,0,1,2,1], ![0,1,1,1,1,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,1,2,1,0], ![2,2,1,0,2,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_3_8 : good 5 1 4 3 8 ∨ trapped 5 1 4 3 8 := by
  left; left
  refine ⟨2, 7, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,0,2,1,2], ![0,0,1,1,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,1,2,1,0], ![2,2,1,0,2,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_3_7 : good 5 1 6 3 7 ∨ trapped 5 1 6 3 7 := by
  left; left
  refine ⟨2, 4, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,0,1,2,0,2,1,2,1], ![0,1,1,1,2,0,1,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,0,1,2,1], ![2,1,1,1,0,2,1,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,1,0], ![1,1,1,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_3_8 : good 5 1 6 3 8 ∨ trapped 5 1 6 3 8 := by
  left; left
  refine ⟨2, 7, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,0,2,1,2], ![0,0,1,1,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,1,0], ![1,1,1,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_4_7 : good 5 1 6 4 7 ∨ trapped 5 1 6 4 7 := by
  left; left
  refine ⟨8, 3, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,0,1,2,1,0,2,1,2], ![0,0,0,2,2,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,0,2,1,0,2,1,0], ![1,0,0,0,2,1,0,2,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_4_8 : good 5 1 6 4 8 ∨ trapped 5 1 6 4 8 := by
  left; left
  refine ⟨2, 3, 7, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,1,0], ![1,1,1,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_4_9 : good 5 1 6 4 9 ∨ trapped 5 1 6 4 9 := by
  left; left
  refine ⟨2, 3, 7, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,1,0], ![1,1,1,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_6_9 : good 5 1 4 6 9 ∨ trapped 5 1 4 6 9 := by
  left; left
  refine ⟨3, 2, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,2,1,2,1], ![0,0,2,1,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,2,1,0,2,1], ![2,2,0,1,2,2,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,2,1,2,0,1], ![2,2,0,1,2,2,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_6_10 : good 5 1 4 6 10 ∨ trapped 5 1 4 6 10 := by
  left; left
  refine ⟨7, 2, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,0,2,0,2,1,2,0], ![1,1,2,0,1,1,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,0,2,1,0,2], ![0,0,0,0,0,0,1,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_7_10 : good 5 1 4 7 10 ∨ trapped 5 1 4 7 10 := by
  left; left
  refine ⟨2, 3, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,0,2,1,2,0], ![2,2,1,0,2,2,2,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,0,1,2,0], ![2,2,1,0,2,2,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_7_10 : good 5 1 6 7 10 ∨ trapped 5 1 6 7 10 := by
  left; left
  refine ⟨2, 3, 4, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,0,2,1,2,0], ![1,1,1,0,2,1,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,0,1,2,0], ![1,1,1,0,0,1,1,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_8_2 : good 5 1 4 8 2 ∨ trapped 5 1 4 8 2 := by
  left; left
  refine ⟨3, 6, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,1,2,1,2,1], ![2,2,0,1,2,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,0,2,1,2], ![0,0,1,1,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_8_2 : good 5 1 6 8 2 ∨ trapped 5 1 6 8 2 := by
  left; left
  refine ⟨3, 4, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,2,0,1,2,1,2,1,2,1], ![0,0,0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,0,2,1,2], ![0,0,1,1,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_9_2 : good 5 1 4 9 2 ∨ trapped 5 1 4 9 2 := by
  left; left
  refine ⟨3, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,1,2,1,2,1], ![2,2,0,1,2,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,0,2,1,2,1,0,2,1], ![0,1,1,1,1,0,0,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,2,1,0,1], ![0,0,2,1,0,0,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_9_3 : good 5 1 4 9 3 ∨ trapped 5 1 4 9 3 := by
  left; left
  refine ⟨6, 7, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,0,1,2,1,2], ![0,0,0,0,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,0,2,1,0,1,2], ![1,1,0,2,1,1,1,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,0,2,1,2,1,0], ![1,0,0,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_9_2 : good 5 1 6 9 2 ∨ trapped 5 1 6 9 2 := by
  left; left
  refine ⟨3, 4, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,2,0,1,2,1,2,1,2,1], ![0,0,0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,1,0,2,1], ![2,1,1,1,0,2,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,2,1,0,1], ![0,0,2,1,0,0,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_9_3 : good 5 1 6 9 3 ∨ trapped 5 1 6 9 3 := by
  left; left
  refine ⟨2, 7, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,0,1,2], ![0,0,1,2,0,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,1,0], ![1,1,1,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_4_10_2 : good 5 1 4 10 2 ∨ trapped 5 1 4 10 2 := by
  refine .inr ⟨10, 6, 4, 3, ?_⟩
  unfold link; decide

private lemma pat_5_1_4_10_3 : good 5 1 4 10 3 ∨ trapped 5 1 4 10 3 := by
  refine .inr ⟨10, 6, 3, 4, ?_⟩
  unfold link; decide

private lemma pat_5_1_6_10_2 : good 5 1 6 10 2 ∨ trapped 5 1 6 10 2 := by
  left; left
  refine ⟨7, 4, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,1,0,1,0,2,1,2,1], ![2,2,0,0,2,2,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,0,2,1,0,1], ![0,1,2,0,0,0,1,1,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_10_3 : good 5 1 6 10 3 ∨ trapped 5 1 6 10 3 := by
  left; left
  refine ⟨2, 4, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,0,1,2,1,2,1,0], ![2,0,1,2,2,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2,1,2], ![0,2,1,0,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,1,0,2], ![0,0,1,1,0,0,0,0,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_1_6_10_4 : good 5 1 6 10 4 ∨ trapped 5 1 6 10 4 := by
  left; left
  refine ⟨7, 2, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,0,2,1,2,1], ![0,1,2,0,0,0,1,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,2,0,2,1,0,2], ![1,1,0,0,1,1,1,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_6_4_7 : good 5 2 6 4 7 ∨ trapped 5 2 6 4 7 := by
  left; left
  refine ⟨1, 3, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,0,2,1,0,2,1,2,1], ![0,1,2,2,1,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,0,1,2,1], ![2,1,0,0,1,2,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,1,0], ![1,1,1,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_6_4_8 : good 5 2 6 4 8 ∨ trapped 5 2 6 4 8 := by
  left; left
  refine ⟨1, 3, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,1,2,0,2,1,2,1,2], ![1,1,1,2,0,1,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,2,1,0,2,1,2], ![1,1,0,0,1,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,2,1,2,0,1,2], ![1,1,0,0,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_6_4_9 : good 5 2 6 4 9 ∨ trapped 5 2 6 4 9 := by
  left; left
  refine ⟨1, 3, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,1,2,0,2,1,2,1,2], ![1,1,1,2,0,1,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,0,2,1], ![2,1,0,0,1,2,0,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,1,2,1,0], ![1,1,1,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_7_4_8 : good 5 2 7 4 8 ∨ trapped 5 2 7 4 8 := by
  left; left
  refine ⟨1, 3, 6, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,0,1,2,1,0,1,2,1], ![0,1,2,2,2,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,2,1,2,0,1,2], ![1,1,0,0,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_7_4_9 : good 5 2 7 4 9 ∨ trapped 5 2 7 4 9 := by
  left; left
  refine ⟨1, 6, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2,0,1], ![2,1,0,0,1,2,0,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_7_6_9 : good 5 2 7 6 9 ∨ trapped 5 2 7 6 9 := by
  left; left
  refine ⟨3, 4, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,2,0,1,2,1,2,1,2,1], ![0,0,0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,0,1,2,1], ![0,0,2,1,0,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,0,1,2,0,1], ![0,0,2,1,0,0,1,2,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_7_6_10 : good 5 2 7 6 10 ∨ trapped 5 2 7 6 10 := by
  left; left
  refine ⟨1, 4, 8, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,0,2,1,2,0], ![1,1,1,0,2,1,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,0,1], ![0,1,1,0,0,0,2,1,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_6_7_10 : good 5 2 6 7 10 ∨ trapped 5 2 6 7 10 := by
  left; left
  refine ⟨1, 3, 4, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,1,2,0,2,1,2,1,2], ![1,1,1,2,0,1,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,0,2,1,2,0], ![1,1,1,0,2,1,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,2,0,1,2,0], ![1,1,1,0,0,1,1,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_6_7_1 : good 5 2 6 7 1 ∨ trapped 5 2 6 7 1 := by
  left; left
  refine ⟨3, 4, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,2,0,1,2,1,2,1,2,1], ![0,0,0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,0,1,2,1], ![2,1,1,1,0,2,1,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,0], ![2,0,1,1,0,2,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_6_8_1 : good 5 2 6 8 1 ∨ trapped 5 2 6 8 1 := by
  left; left
  refine ⟨3, 4, 7, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,2,0,1,2,1,2,1,2,1], ![0,0,0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,0,1,2,1,2], ![0,0,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,0], ![2,0,1,1,0,2,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_7_8_1 : good 5 2 7 8 1 ∨ trapped 5 2 7 8 1 := by
  left; left
  refine ⟨4, 3, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,0,2,1,2,1,2,1,2], ![0,0,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,2,1,2,0,1,2], ![1,1,0,0,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,2,1,0,2,1,0], ![1,1,2,0,1,1,0,2,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_6_9_1 : good 5 2 6 9 1 ∨ trapped 5 2 6 9 1 := by
  left; left
  refine ⟨3, 4, 7, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,2,0,1,2,1,2,1,2,1], ![0,0,0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,0,1,2,1,2], ![0,0,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,1,0,2,1], ![2,1,1,1,0,2,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_6_9_3 : good 5 2 6 9 3 ∨ trapped 5 2 6 9 3 := by
  left; left
  refine ⟨8, 1, 4, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,0,2,1,0,1,2,0,2,1], ![2,2,2,1,0,2,2,0,1,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,0,1,2,1,2,0,1,2], ![0,0,0,2,2,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,1,0,2,1,2], ![0,0,0,0,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_7_9_1 : good 5 2 7 9 1 ∨ trapped 5 2 7 9 1 := by
  left; left
  refine ⟨4, 3, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,0,2,1,2,1,2,1,2], ![0,0,0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,0,2,1], ![2,1,0,0,1,2,0,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,0], ![2,0,0,0,1,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_2_7_9_3 : good 5 2 7 9 3 ∨ trapped 5 2 7 9 3 := by
  left; left
  refine ⟨6, 1, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,1,2,1,2,0,1,2,1,2], ![0,2,2,0,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,0,1,0,2,1], ![0,0,2,1,0,0,1,2,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,0,1,2,0,1], ![0,0,2,1,0,0,1,2,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_7_6_9 : good 5 3 7 6 9 ∨ trapped 5 3 7 6 9 := by
  left; left
  refine ⟨1, 2, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,1,0,2,1,0,2,1], ![2,1,0,0,0,2,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,1,0,2,1,2,0,1], ![2,1,0,0,0,2,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_7_6_10 : good 5 3 7 6 10 ∨ trapped 5 3 7 6 10 := by
  left; left
  refine ⟨2, 1, 4, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,2,1,2], ![0,2,1,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,0,1,0,1,2,1,0], ![2,0,1,2,2,2,2,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,0,1,2,0], ![2,0,1,1,0,2,1,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_8_6_9 : good 5 3 8 6 9 ∨ trapped 5 3 8 6 9 := by
  left; left
  refine ⟨1, 2, 4, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,1,0,2,1,0,2,1], ![2,1,0,2,2,2,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,1,0,2,1,2,0,1], ![2,1,0,0,0,2,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_8_6_10 : good 5 3 8 6 10 ∨ trapped 5 3 8 6 10 := by
  left; left
  refine ⟨2, 1, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,2,1,2], ![0,2,1,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,0,2,1,2], ![0,0,1,1,0,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_6_7_10 : good 5 3 6 7 10 ∨ trapped 5 3 6 7 10 := by
  left; left
  refine ⟨2, 1, 4, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,2,1,2], ![0,2,1,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,0,1,0,2,1,2,0], ![2,0,1,2,2,2,2,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,0,1,2,0], ![2,0,1,1,0,2,1,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_6_7_1 : good 5 3 6 7 1 ∨ trapped 5 3 6 7 1 := by
  left; left
  refine ⟨2, 4, 8, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,0,1,2,0,2,1,2,1], ![0,1,1,1,2,0,1,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1,2,1], ![0,1,1,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,0], ![2,0,1,1,0,2,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_8_7_10 : good 5 3 8 7 10 ∨ trapped 5 3 8 7 10 := by
  left; left
  refine ⟨2, 1, 4, 6, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,2,1,2], ![0,2,1,0,0,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,0,1,2,0,1,2,0], ![2,0,1,2,2,2,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,1,0,2,1,0], ![2,0,1,1,0,2,2,2,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_8_7_1 : good 5 3 8 7 1 ∨ trapped 5 3 8 7 1 := by
  left; left
  refine ⟨2, 4, 6, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,0,1,2,1,0,2,1,2], ![0,2,1,1,2,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1,2,1], ![0,1,1,0,0,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,1,2,0,1,2], ![0,0,1,1,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_6_8_1 : good 5 3 6 8 1 ∨ trapped 5 3 6 8 1 := by
  left; left
  refine ⟨2, 7, 9, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,0,1,2,1,2], ![0,0,1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,0,1,2], ![0,2,1,0,0,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2,1,0], ![2,0,1,1,0,2,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_6_8_2 : good 5 3 6 8 2 ∨ trapped 5 3 6 8 2 := by
  left; left
  refine ⟨1, 4, 7, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,0,1,2,1,2,1], ![2,1,0,2,2,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,0,1,2,1], ![0,1,2,0,0,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,1,2,0,1,2,0,1,2], ![1,1,1,2,0,1,2,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_7_8_1 : good 5 3 7 8 1 ∨ trapped 5 3 7 8 1 := by
  left; left
  refine ⟨2, 4, 6, 9, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,1,0,2,1,0,2,1,2], ![1,1,1,2,2,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,0,1,2,1,2], ![0,0,1,2,0,0,2,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,0,1,2], ![0,2,1,0,0,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma pat_5_3_7_8_2 : good 5 3 7 8 2 ∨ trapped 5 3 7 8 2 := by
  left; left
  refine ⟨4, 1, 6, 10, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,0,2,1,2,0,2,1,2], ![0,2,1,1,1,0,0,1,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,0,2,1,2,1], ![0,0,0,1,1,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2,1,0], ![2,0,0,0,1,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma tail_3_1_4 (l z : Fin 11) (h : lastPair 3 1 4 l z) : good 3 1 4 l z ∨ trapped 3 1 4 l z := by
  have cases : ∀ l z : Fin 11, lastPair 3 1 4 l z → (l=2 ∧ z=5) ∨ (l=2 ∧ z=6) ∨ (l=2 ∧ z=7) ∨ (l=5 ∧ z=8) ∨ (l=5 ∧ z=9) ∨ (l=5 ∧ z=10) ∨ (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=8 ∧ z=2) ∨ (l=9 ∧ z=2) ∨ (l=10 ∧ z=2) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_3_1_4_2_5
  · exact pat_3_1_4_2_6
  · exact pat_3_1_4_2_7
  · exact pat_3_1_4_5_8
  · exact pat_3_1_4_5_9
  · exact pat_3_1_4_5_10
  · exact pat_3_1_4_6_9
  · exact pat_3_1_4_6_10
  · exact pat_3_1_4_7_10
  · exact pat_3_1_4_8_2
  · exact pat_3_1_4_9_2
  · exact pat_3_1_4_10_2

private lemma tail_3_1_5 (l z : Fin 11) (h : lastPair 3 1 5 l z) : good 3 1 5 l z ∨ trapped 3 1 5 l z := by
  have cases : ∀ l z : Fin 11, lastPair 3 1 5 l z → (l=2 ∧ z=6) ∨ (l=2 ∧ z=7) ∨ (l=4 ∧ z=7) ∨ (l=4 ∧ z=8) ∨ (l=4 ∧ z=9) ∨ (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=8 ∧ z=2) ∨ (l=9 ∧ z=2) ∨ (l=10 ∧ z=2) ∨ (l=10 ∧ z=4) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_3_1_5_2_6
  · exact pat_3_1_5_2_7
  · exact pat_3_1_5_4_7
  · exact pat_3_1_5_4_8
  · exact pat_3_1_5_4_9
  · exact pat_3_1_5_6_9
  · exact pat_3_1_5_6_10
  · exact pat_3_1_5_7_10
  · exact pat_3_1_5_8_2
  · exact pat_3_1_5_9_2
  · exact pat_3_1_5_10_2
  · exact pat_3_1_5_10_4

private lemma tail_3_1_6 (l z : Fin 11) (h : lastPair 3 1 6 l z) : good 3 1 6 l z ∨ trapped 3 1 6 l z := by
  have cases : ∀ l z : Fin 11, lastPair 3 1 6 l z → (l=2 ∧ z=5) ∨ (l=2 ∧ z=7) ∨ (l=4 ∧ z=7) ∨ (l=4 ∧ z=8) ∨ (l=4 ∧ z=9) ∨ (l=5 ∧ z=8) ∨ (l=5 ∧ z=9) ∨ (l=5 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=8 ∧ z=2) ∨ (l=9 ∧ z=2) ∨ (l=10 ∧ z=2) ∨ (l=10 ∧ z=4) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_3_1_6_2_5
  · exact pat_3_1_6_2_7
  · exact pat_3_1_6_4_7
  · exact pat_3_1_6_4_8
  · exact pat_3_1_6_4_9
  · exact pat_3_1_6_5_8
  · exact pat_3_1_6_5_9
  · exact pat_3_1_6_5_10
  · exact pat_3_1_6_7_10
  · exact pat_3_1_6_8_2
  · exact pat_3_1_6_9_2
  · exact pat_3_1_6_10_2
  · exact pat_3_1_6_10_4

private lemma tail_3_2_5 (l z : Fin 11) (h : lastPair 3 2 5 l z) : good 3 2 5 l z ∨ trapped 3 2 5 l z := by
  have cases : ∀ l z : Fin 11, lastPair 3 2 5 l z → (l=4 ∧ z=7) ∨ (l=4 ∧ z=8) ∨ (l=4 ∧ z=9) ∨ (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) ∨ (l=8 ∧ z=1) ∨ (l=9 ∧ z=1) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_3_2_5_4_7
  · exact pat_3_2_5_4_8
  · exact pat_3_2_5_4_9
  · exact pat_3_2_5_6_9
  · exact pat_3_2_5_6_10
  · exact pat_3_2_5_7_10
  · exact pat_3_2_5_7_1
  · exact pat_3_2_5_8_1
  · exact pat_3_2_5_9_1

private lemma tail_3_2_6 (l z : Fin 11) (h : lastPair 3 2 6 l z) : good 3 2 6 l z ∨ trapped 3 2 6 l z := by
  have cases : ∀ l z : Fin 11, lastPair 3 2 6 l z → (l=4 ∧ z=7) ∨ (l=4 ∧ z=8) ∨ (l=4 ∧ z=9) ∨ (l=5 ∧ z=8) ∨ (l=5 ∧ z=9) ∨ (l=5 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) ∨ (l=8 ∧ z=1) ∨ (l=9 ∧ z=1) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_3_2_6_4_7
  · exact pat_3_2_6_4_8
  · exact pat_3_2_6_4_9
  · exact pat_3_2_6_5_8
  · exact pat_3_2_6_5_9
  · exact pat_3_2_6_5_10
  · exact pat_3_2_6_7_10
  · exact pat_3_2_6_7_1
  · exact pat_3_2_6_8_1
  · exact pat_3_2_6_9_1

private lemma tail_3_2_7 (l z : Fin 11) (h : lastPair 3 2 7 l z) : good 3 2 7 l z ∨ trapped 3 2 7 l z := by
  have cases : ∀ l z : Fin 11, lastPair 3 2 7 l z → (l=4 ∧ z=8) ∨ (l=4 ∧ z=9) ∨ (l=5 ∧ z=8) ∨ (l=5 ∧ z=9) ∨ (l=5 ∧ z=10) ∨ (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=8 ∧ z=1) ∨ (l=9 ∧ z=1) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_3_2_7_4_8
  · exact pat_3_2_7_4_9
  · exact pat_3_2_7_5_8
  · exact pat_3_2_7_5_9
  · exact pat_3_2_7_5_10
  · exact pat_3_2_7_6_9
  · exact pat_3_2_7_6_10
  · exact pat_3_2_7_8_1
  · exact pat_3_2_7_9_1

private lemma head_3 (i j l z : Fin 11) (h : first 3 i j) (g : lastPair 3 i j l z) : good 3 i j l z ∨ trapped 3 i j l z := by
  have cases : ∀ i j : Fin 11, first 3 i j → (i=1 ∧ j=4) ∨ (i=1 ∧ j=5) ∨ (i=1 ∧ j=6) ∨ (i=2 ∧ j=5) ∨ (i=2 ∧ j=6) ∨ (i=2 ∧ j=7) := by
    unfold first step; decide
  rcases cases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact tail_3_1_4 l z g
  · exact tail_3_1_5 l z g
  · exact tail_3_1_6 l z g
  · exact tail_3_2_5 l z g
  · exact tail_3_2_6 l z g
  · exact tail_3_2_7 l z g

private lemma tail_4_1_5 (l z : Fin 11) (h : lastPair 4 1 5 l z) : good 4 1 5 l z ∨ trapped 4 1 5 l z := by
  have cases : ∀ l z : Fin 11, lastPair 4 1 5 l z → (l=2 ∧ z=6) ∨ (l=2 ∧ z=7) ∨ (l=3 ∧ z=6) ∨ (l=3 ∧ z=7) ∨ (l=3 ∧ z=8) ∨ (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=8 ∧ z=2) ∨ (l=9 ∧ z=2) ∨ (l=9 ∧ z=3) ∨ (l=10 ∧ z=2) ∨ (l=10 ∧ z=3) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_4_1_5_2_6
  · exact pat_4_1_5_2_7
  · exact pat_4_1_5_3_6
  · exact pat_4_1_5_3_7
  · exact pat_4_1_5_3_8
  · exact pat_4_1_5_6_9
  · exact pat_4_1_5_6_10
  · exact pat_4_1_5_7_10
  · exact pat_4_1_5_8_2
  · exact pat_4_1_5_9_2
  · exact pat_4_1_5_9_3
  · exact pat_4_1_5_10_2
  · exact pat_4_1_5_10_3

private lemma tail_4_1_6 (l z : Fin 11) (h : lastPair 4 1 6 l z) : good 4 1 6 l z ∨ trapped 4 1 6 l z := by
  have cases : ∀ l z : Fin 11, lastPair 4 1 6 l z → (l=2 ∧ z=5) ∨ (l=2 ∧ z=7) ∨ (l=3 ∧ z=7) ∨ (l=3 ∧ z=8) ∨ (l=5 ∧ z=8) ∨ (l=5 ∧ z=9) ∨ (l=5 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=8 ∧ z=2) ∨ (l=9 ∧ z=2) ∨ (l=9 ∧ z=3) ∨ (l=10 ∧ z=2) ∨ (l=10 ∧ z=3) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_4_1_6_2_5
  · exact pat_4_1_6_2_7
  · exact pat_4_1_6_3_7
  · exact pat_4_1_6_3_8
  · exact pat_4_1_6_5_8
  · exact pat_4_1_6_5_9
  · exact pat_4_1_6_5_10
  · exact pat_4_1_6_7_10
  · exact pat_4_1_6_8_2
  · exact pat_4_1_6_9_2
  · exact pat_4_1_6_9_3
  · exact pat_4_1_6_10_2
  · exact pat_4_1_6_10_3

private lemma tail_4_2_5 (l z : Fin 11) (h : lastPair 4 2 5 l z) : good 4 2 5 l z ∨ trapped 4 2 5 l z := by
  have cases : ∀ l z : Fin 11, lastPair 4 2 5 l z → (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) ∨ (l=8 ∧ z=1) ∨ (l=9 ∧ z=1) ∨ (l=9 ∧ z=3) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_4_2_5_6_9
  · exact pat_4_2_5_6_10
  · exact pat_4_2_5_7_10
  · exact pat_4_2_5_7_1
  · exact pat_4_2_5_8_1
  · exact pat_4_2_5_9_1
  · exact pat_4_2_5_9_3

private lemma tail_4_2_6 (l z : Fin 11) (h : lastPair 4 2 6 l z) : good 4 2 6 l z ∨ trapped 4 2 6 l z := by
  have cases : ∀ l z : Fin 11, lastPair 4 2 6 l z → (l=5 ∧ z=8) ∨ (l=5 ∧ z=9) ∨ (l=5 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) ∨ (l=8 ∧ z=1) ∨ (l=9 ∧ z=1) ∨ (l=9 ∧ z=3) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_4_2_6_5_8
  · exact pat_4_2_6_5_9
  · exact pat_4_2_6_5_10
  · exact pat_4_2_6_7_10
  · exact pat_4_2_6_7_1
  · exact pat_4_2_6_8_1
  · exact pat_4_2_6_9_1
  · exact pat_4_2_6_9_3

private lemma tail_4_2_7 (l z : Fin 11) (h : lastPair 4 2 7 l z) : good 4 2 7 l z ∨ trapped 4 2 7 l z := by
  have cases : ∀ l z : Fin 11, lastPair 4 2 7 l z → (l=5 ∧ z=8) ∨ (l=5 ∧ z=9) ∨ (l=5 ∧ z=10) ∨ (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=8 ∧ z=1) ∨ (l=9 ∧ z=1) ∨ (l=9 ∧ z=3) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_4_2_7_5_8
  · exact pat_4_2_7_5_9
  · exact pat_4_2_7_5_10
  · exact pat_4_2_7_6_9
  · exact pat_4_2_7_6_10
  · exact pat_4_2_7_8_1
  · exact pat_4_2_7_9_1
  · exact pat_4_2_7_9_3

private lemma tail_4_3_6 (l z : Fin 11) (h : lastPair 4 3 6 l z) : good 4 3 6 l z ∨ trapped 4 3 6 l z := by
  have cases : ∀ l z : Fin 11, lastPair 4 3 6 l z → (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) ∨ (l=8 ∧ z=1) ∨ (l=8 ∧ z=2) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_4_3_6_7_10
  · exact pat_4_3_6_7_1
  · exact pat_4_3_6_8_1
  · exact pat_4_3_6_8_2

private lemma tail_4_3_7 (l z : Fin 11) (h : lastPair 4 3 7 l z) : good 4 3 7 l z ∨ trapped 4 3 7 l z := by
  have cases : ∀ l z : Fin 11, lastPair 4 3 7 l z → (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=8 ∧ z=1) ∨ (l=8 ∧ z=2) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_4_3_7_6_9
  · exact pat_4_3_7_6_10
  · exact pat_4_3_7_8_1
  · exact pat_4_3_7_8_2

private lemma tail_4_3_8 (l z : Fin 11) (h : lastPair 4 3 8 l z) : good 4 3 8 l z ∨ trapped 4 3 8 l z := by
  have cases : ∀ l z : Fin 11, lastPair 4 3 8 l z → (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_4_3_8_6_9
  · exact pat_4_3_8_6_10
  · exact pat_4_3_8_7_10
  · exact pat_4_3_8_7_1

private lemma head_4 (i j l z : Fin 11) (h : first 4 i j) (g : lastPair 4 i j l z) : good 4 i j l z ∨ trapped 4 i j l z := by
  have cases : ∀ i j : Fin 11, first 4 i j → (i=1 ∧ j=5) ∨ (i=1 ∧ j=6) ∨ (i=2 ∧ j=5) ∨ (i=2 ∧ j=6) ∨ (i=2 ∧ j=7) ∨ (i=3 ∧ j=6) ∨ (i=3 ∧ j=7) ∨ (i=3 ∧ j=8) := by
    unfold first step; decide
  rcases cases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact tail_4_1_5 l z g
  · exact tail_4_1_6 l z g
  · exact tail_4_2_5 l z g
  · exact tail_4_2_6 l z g
  · exact tail_4_2_7 l z g
  · exact tail_4_3_6 l z g
  · exact tail_4_3_7 l z g
  · exact tail_4_3_8 l z g

private lemma tail_5_1_4 (l z : Fin 11) (h : lastPair 5 1 4 l z) : good 5 1 4 l z ∨ trapped 5 1 4 l z := by
  have cases : ∀ l z : Fin 11, lastPair 5 1 4 l z → (l=2 ∧ z=6) ∨ (l=2 ∧ z=7) ∨ (l=3 ∧ z=6) ∨ (l=3 ∧ z=7) ∨ (l=3 ∧ z=8) ∨ (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=8 ∧ z=2) ∨ (l=9 ∧ z=2) ∨ (l=9 ∧ z=3) ∨ (l=10 ∧ z=2) ∨ (l=10 ∧ z=3) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_5_1_4_2_6
  · exact pat_5_1_4_2_7
  · exact pat_5_1_4_3_6
  · exact pat_5_1_4_3_7
  · exact pat_5_1_4_3_8
  · exact pat_5_1_4_6_9
  · exact pat_5_1_4_6_10
  · exact pat_5_1_4_7_10
  · exact pat_5_1_4_8_2
  · exact pat_5_1_4_9_2
  · exact pat_5_1_4_9_3
  · exact pat_5_1_4_10_2
  · exact pat_5_1_4_10_3

private lemma tail_5_1_6 (l z : Fin 11) (h : lastPair 5 1 6 l z) : good 5 1 6 l z ∨ trapped 5 1 6 l z := by
  have cases : ∀ l z : Fin 11, lastPair 5 1 6 l z → (l=2 ∧ z=7) ∨ (l=3 ∧ z=7) ∨ (l=3 ∧ z=8) ∨ (l=4 ∧ z=7) ∨ (l=4 ∧ z=8) ∨ (l=4 ∧ z=9) ∨ (l=7 ∧ z=10) ∨ (l=8 ∧ z=2) ∨ (l=9 ∧ z=2) ∨ (l=9 ∧ z=3) ∨ (l=10 ∧ z=2) ∨ (l=10 ∧ z=3) ∨ (l=10 ∧ z=4) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_5_1_6_2_7
  · exact pat_5_1_6_3_7
  · exact pat_5_1_6_3_8
  · exact pat_5_1_6_4_7
  · exact pat_5_1_6_4_8
  · exact pat_5_1_6_4_9
  · exact pat_5_1_6_7_10
  · exact pat_5_1_6_8_2
  · exact pat_5_1_6_9_2
  · exact pat_5_1_6_9_3
  · exact pat_5_1_6_10_2
  · exact pat_5_1_6_10_3
  · exact pat_5_1_6_10_4

private lemma tail_5_2_6 (l z : Fin 11) (h : lastPair 5 2 6 l z) : good 5 2 6 l z ∨ trapped 5 2 6 l z := by
  have cases : ∀ l z : Fin 11, lastPair 5 2 6 l z → (l=4 ∧ z=7) ∨ (l=4 ∧ z=8) ∨ (l=4 ∧ z=9) ∨ (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) ∨ (l=8 ∧ z=1) ∨ (l=9 ∧ z=1) ∨ (l=9 ∧ z=3) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_5_2_6_4_7
  · exact pat_5_2_6_4_8
  · exact pat_5_2_6_4_9
  · exact pat_5_2_6_7_10
  · exact pat_5_2_6_7_1
  · exact pat_5_2_6_8_1
  · exact pat_5_2_6_9_1
  · exact pat_5_2_6_9_3

private lemma tail_5_2_7 (l z : Fin 11) (h : lastPair 5 2 7 l z) : good 5 2 7 l z ∨ trapped 5 2 7 l z := by
  have cases : ∀ l z : Fin 11, lastPair 5 2 7 l z → (l=4 ∧ z=8) ∨ (l=4 ∧ z=9) ∨ (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=8 ∧ z=1) ∨ (l=9 ∧ z=1) ∨ (l=9 ∧ z=3) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_5_2_7_4_8
  · exact pat_5_2_7_4_9
  · exact pat_5_2_7_6_9
  · exact pat_5_2_7_6_10
  · exact pat_5_2_7_8_1
  · exact pat_5_2_7_9_1
  · exact pat_5_2_7_9_3

private lemma tail_5_3_6 (l z : Fin 11) (h : lastPair 5 3 6 l z) : good 5 3 6 l z ∨ trapped 5 3 6 l z := by
  have cases : ∀ l z : Fin 11, lastPair 5 3 6 l z → (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) ∨ (l=8 ∧ z=1) ∨ (l=8 ∧ z=2) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_5_3_6_7_10
  · exact pat_5_3_6_7_1
  · exact pat_5_3_6_8_1
  · exact pat_5_3_6_8_2

private lemma tail_5_3_7 (l z : Fin 11) (h : lastPair 5 3 7 l z) : good 5 3 7 l z ∨ trapped 5 3 7 l z := by
  have cases : ∀ l z : Fin 11, lastPair 5 3 7 l z → (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=8 ∧ z=1) ∨ (l=8 ∧ z=2) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_5_3_7_6_9
  · exact pat_5_3_7_6_10
  · exact pat_5_3_7_8_1
  · exact pat_5_3_7_8_2

private lemma tail_5_3_8 (l z : Fin 11) (h : lastPair 5 3 8 l z) : good 5 3 8 l z ∨ trapped 5 3 8 l z := by
  have cases : ∀ l z : Fin 11, lastPair 5 3 8 l z → (l=6 ∧ z=9) ∨ (l=6 ∧ z=10) ∨ (l=7 ∧ z=10) ∨ (l=7 ∧ z=1) := by
    unfold lastPair normed step; decide
  rcases cases l z h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pat_5_3_8_6_9
  · exact pat_5_3_8_6_10
  · exact pat_5_3_8_7_10
  · exact pat_5_3_8_7_1

private lemma head_5 (i j l z : Fin 11) (h : first 5 i j) (g : lastPair 5 i j l z) : good 5 i j l z ∨ trapped 5 i j l z := by
  have cases : ∀ i j : Fin 11, first 5 i j → (i=1 ∧ j=4) ∨ (i=1 ∧ j=6) ∨ (i=2 ∧ j=6) ∨ (i=2 ∧ j=7) ∨ (i=3 ∧ j=6) ∨ (i=3 ∧ j=7) ∨ (i=3 ∧ j=8) := by
    unfold first step; decide
  rcases cases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact tail_5_1_4 l z g
  · exact tail_5_1_6 l z g
  · exact tail_5_2_6 l z g
  · exact tail_5_2_7 l z g
  · exact tail_5_3_6 l z g
  · exact tail_5_3_7 l z g
  · exact tail_5_3_8 l z g

lemma indexCycle {n : ℕ} [NeZero n] {x : V} {p : F.Walk x x}
    (hp : p.IsCycle) (hl : p.length = n) :
    ∃ u : Fin n → V, Function.Injective u ∧
      (∀ i, F.Adj (u i) (u (i+1))) ∧ Set.range u = p.toSubgraph.verts := by
  let u : Fin n → V := fun i => p.getVert i.val
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length - 1 by omega)
      (show j.val ≤ p.length - 1 by omega) hij)
  · intro i
    have ha := p.adj_getVert_succ (i := i.val) (by omega)
    change F.Adj (p.getVert i.val) (p.getVert (i+1).val)
    rcases lt_or_eq_of_le (show i.val+1 ≤ n by omega) with h | h
    · rw [Fin.val_add_one_of_lt' h]
      exact ha
    · have ht : (i+1).val = 0 := by simp [Fin.add_def, h]
      rw [ht, p.getVert_zero]
      rw [h.trans hl.symm, p.getVert_length] at ha
      exact ha
  · ext v
    rw [p.mem_verts_toSubgraph]
    constructor
    · rintro ⟨i, rfl⟩
      exact p.getVert_mem_support _
    · intro hv
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rcases hk.eq_or_lt with rfl | h
      · exact ⟨0, by simp [u]⟩
      · exact ⟨⟨k, by omega⟩, rfl⟩

/-- A matching within a cycle cannot join vertices at distances zero,
one, or two. This excludes pentagon chords, and limits the possible
eleven-cycle chords up to a rotation. -/
lemma far [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3) (hFG : F ≤ G)
    {n : ℕ} [NeZero n] {u : Fin n → V} (ha : ∀ i, F.Adj (u i) (u (i+1)))
    {i j : Fin n} (hg : G.Adj (u i) (u j)) (hf : ¬F.Adj (u i) (u j)) :
    ¬ (i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i) := by
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact hg.ne rfl
  · exact hf (ha i)
  · exact hf (ha j).symm
  · exact htri _ (is3Clique_triple_iff.mpr ⟨hFG (ha i), hg, hFG (ha (i+1))⟩)
  · exact htri _ (is3Clique_triple_iff.mpr ⟨hFG (ha j), hg.symm, hFG (ha (j+1))⟩)

def Inside (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S

def Cut (G : SimpleGraph V) : Prop :=
  ∀ S, Inside G S → Inside G Sᶜ →
    4 ≤ ({e : Sym2 V | ∃ a b, e = s(a,b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b} : Set (Sym2 V)).ncard

lemma shift (v : Fin 11 → V) (hv : Function.Injective v)
    (av : ∀ i, F.Adj (v i) (v (i+1))) (a : Fin 11) :
    let w := fun k => v (a+k)
    Function.Injective w ∧ (∀ i, F.Adj (w i) (w (i+1))) ∧ Set.range w = Set.range v := by
  refine ⟨fun _ _ h => add_left_cancel (hv h), ?_, ?_⟩
  · intro i; simpa only [add_assoc] using av (a+i)
  · ext x
    constructor
    · rintro ⟨k,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨k,rfl⟩; exact ⟨k-a,by simp⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
lemma crossing [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hc : Cut G)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 5 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    {d i j l z : Fin 11} (h0 : m (v 0) = v d) (h1 : m (v i) = v j)
    (h2 : m (v l) = v z) (trap : trapped d i j l z) : False := by
  classical
  obtain ⟨a,b,e,r,hb,hr,hle,hlink,inside⟩ := trap
  have follows (x y) (p : link d i j l z x y) : m (v x) = v y := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h0
    · rw [← h0,hm]
    · exact h1
    · rw [← h1,hm]
    · exact h2
    · rw [← h2,hm]
  let w := fun k => v (a+k)
  obtain ⟨hw,aw,rw'⟩ := shift v hv av a
  change Function.Injective w at hw
  change ∀ i, F.Adj (w i) (w (i+1)) at aw
  change Set.range w = Set.range v at rw'
  rw [← rw'] at hd
  have endEdge : m (w 0) = w r := by simpa [w] using follows _ _ hlink
  have stays (x) (hx : x ≤ b) (he : x ≠ e) : ∃ y, y ≤ b ∧ m (w x) = w y := by
    obtain ⟨y,hy,hxy⟩ := inside x hx he
    exact ⟨y,hy,follows _ _ hxy⟩
  have hFG : F ≤ G := fun _ _ h => (hG _ _).mpr (Or.inl h)
  have hw' (i : Fin 11) : F.Adj (w i) (w (i-1)) := by
    simpa only [sub_add_cancel] using (aw (i-1)).symm
  have localAdj (i : Fin 11) (y : V) (hy : G.Adj (w i) y) :
      y = w (i-1) ∨ y = w (i+1) ∨ y = m (w i) := by
    have p : w (i-1) ≠ m (w i) := fun h => hno _ (h ▸ hw' i)
    have n : w (i+1) ≠ m (w i) := fun h => hno _ (h ▸ aw i)
    have pn : w (i-1) ≠ w (i+1) := hw.ne ((by decide : ∀ j : Fin 11, j-1 ≠ j+1) i)
    have eq : ({w (i-1),w (i+1),m (w i)} : Finset V) = G.neighborFinset (w i) := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rw [mem_neighborFinset,hG]
        rcases hz with rfl|rfl|rfl
        · exact Or.inl (hw' i)
        · exact Or.inl (aw i)
        · exact Or.inr rfl
      · simp [hreg,p,n,pn]
    have ht := (G.mem_neighborFinset (w i) y).mpr hy
    rw [← eq] at ht
    simpa only [mem_insert,mem_singleton] using ht

  let S : Set V := {x | ∃ t : Fin 11, t ≤ b ∧ w t = x}
  have mem (t : Fin 11) (ht : t ≤ b) : w t ∈ S := ⟨t,ht,rfl⟩
  have close : G.Adj (w r) (w 0) := ((hG _ _).mpr (Or.inr endEdge)).symm
  have inn : Inside G S := by
    rcases hr with rfl|rfl|rfl
    · let path : G.Walk (w 0) (w 0) := .cons (hFG (aw 0)) (.cons (hFG (aw 1)) (.cons (hFG (aw 2)) (.cons close .nil)))
      refine ⟨_,path,?_,?_⟩
      · simp [path,Walk.cons_isCycle_iff,Walk.isPath_def,hw.eq_iff]
      · intro x hx
        simp only [Walk.mem_verts_toSubgraph,path,Walk.support_cons,Walk.support_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> apply mem <;> exact le_trans (by decide) hle
    · let path : G.Walk (w 0) (w 0) := .cons (hFG (aw 0)) (.cons (hFG (aw 1)) (.cons (hFG (aw 2)) (.cons (hFG (aw 3)) (.cons close .nil))))
      refine ⟨_,path,?_,?_⟩
      · simp [path,Walk.cons_isCycle_iff,Walk.isPath_def,hw.eq_iff]
      · intro x hx
        simp only [Walk.mem_verts_toSubgraph,path,Walk.support_cons,Walk.support_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> apply mem <;> exact le_trans (by decide) hle
    · let path : G.Walk (w 0) (w 0) := .cons (hFG (aw 0)) (.cons (hFG (aw 1)) (.cons (hFG (aw 2)) (.cons (hFG (aw 3)) (.cons (hFG (aw 4)) (.cons close .nil)))))
      refine ⟨_,path,?_,?_⟩
      · simp [path,Walk.cons_isCycle_iff,Walk.isPath_def,hw.eq_iff]
      · intro x hx
        simp only [Walk.mem_verts_toSubgraph,path,Walk.support_cons,Walk.support_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply mem <;> exact le_trans (by decide) hle
  have out : Inside G Sᶜ := by
    let path : G.Walk (u 0) (u 0) := .cons (hFG (au 0)) (.cons (hFG (au 1))
      (.cons (hFG (au 2)) (.cons (hFG (au 3)) (.cons (hFG (au 4)) .nil))))
    refine ⟨_,path,?_,?_⟩
    · simp [path,Walk.cons_isCycle_iff,Walk.isPath_def,hu.eq_iff]
    · intro x hx h
      refine Set.disjoint_left.mp hd (show x ∈ Set.range u from ?_) (show x ∈ Set.range w from ?_)
      · simp only [Walk.mem_verts_toSubgraph,path,Walk.support_cons,Walk.support_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
      · obtain ⟨t,_,ht⟩ := h
        exact ⟨t,ht⟩
  let B := ({s(w 0,w (0-1)),s(w e,m (w e)),s(w b,w (b+1))} : Set (Sym2 V))
  have bound : B.ncard ≤ 3 := by
    apply (Set.ncard_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (Set.ncard_insert_le _ _).trans
    simp
  have bad : 4 ≤ 3 := by
    apply (hc S inn out).trans
    apply le_trans _ bound
    refine Set.ncard_le_ncard ?_ (Set.toFinite B)
    rintro e ⟨x,y,rfl,hx,hy,ha⟩
    obtain ⟨t,ht,rfl⟩ := hx
    rcases localAdj t y ha with rfl|rfl|rfl
    · by_cases he : t = 0
      · subst t; exact Or.inl rfl
      · exact (hy (mem _ ((by decide : ∀ t b : Fin 11, t ≤ b → t ≠ 0 → t-1 ≤ b) t b ht he))).elim
    · by_cases he : t = b
      · subst t; exact Or.inr (Or.inr rfl)
      · exact (hy (mem _ ((by decide : ∀ t b : Fin 11, t ≤ b → t ≠ b → t+1 ≤ b) t b ht he))).elim
    · by_cases he : t = e
      · subst t; exact Or.inr (Or.inl rfl)
      obtain ⟨y,hy',e'⟩ := stays t ht he
      exact (hy ⟨y,hy',e'.symm⟩).elim
  omega

lemma chord [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 5 → V) (v : Fin 11 → V) (hv : Function.Injective v)
    (av : ∀ i, F.Adj (v i) (v (i+1))) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (B : Finset (Fin 11)) (small : B.card ≤ 4)
    (closed : ∀ i ∈ B, ∃ j ∈ B, m (v i) = v j) :
    ∃ i j, i ∉ B ∧ j ∉ B ∧ (i+3 = j ∨ i+4 = j ∨ i+5 = j) ∧ m (v i) = v j := by
  classical
  have hex : ∃ i j, i ∉ B ∧ m (v i) = v j := by
    by_contra! none
    let T := univ \ B
    have h (i : T) : ∃ j, u j = m (v i) := by
      rcases parts (m (v i)) with hu|⟨j,hj⟩
      · exact hu
      · exact (none _ j (mem_sdiff.mp i.property).2 hj.symm).elim
    choose f hf using h
    have hi : Function.Injective f := by
      intro i j eq
      apply Subtype.ext
      exact hv (hm.injective (by rw [← hf,← hf,eq]))
    have hcard := Fintype.card_le_of_injective f hi
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    unfold T at hcard
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨i,j,hi,hij⟩ := hex
  have rev : m (v j) = v i := by rw [← hij,hm]
  have hj : j ∉ B := by
    intro h
    obtain ⟨t,ht,he⟩ := closed j h
    exact hi (hv (he.symm.trans rev) ▸ ht)
  have sep := far htri (show F ≤ G from fun _ _ h => (hG _ _).mpr (.inl h))
    av ((hG _ _).mpr (.inr hij)) (by rw [← hij]; exact hno _)
  have dist : ∀ i j : Fin 11,
      ¬ (i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i) →
      (i+3 = j ∨ i+4 = j ∨ i+5 = j) ∨ (j+3 = i ∨ j+4 = i ∨ j+5 = i) := by decide
  rcases dist i j sep with step|step
  · exact ⟨i,j,hi,hj,step,hij⟩
  · exact ⟨j,i,hj,hi,step,rev⟩


lemma step_asymm : ∀ i j : Fin 11, step i j → ¬ step j i := by
  unfold step; decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
lemma selectStart (x y z : Fin 11) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (y-x ≠ 0 ∧ normed (y-x) (z-x)) ∨ (z-x ≠ 0 ∧ normed (z-x) (y-x)) ∨
    (x-y ≠ 0 ∧ normed (x-y) (z-y)) ∨ (z-y ≠ 0 ∧ normed (z-y) (x-y)) ∨
    (x-z ≠ 0 ∧ normed (x-z) (y-z)) ∨ (y-z ≠ 0 ∧ normed (y-z) (x-z)) := by
  revert x y z
  unfold normed
  decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
lemma arrange [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hc : Cut G) (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 5 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) :
    ∃ (w : Fin 11 → V) (d i j l z : Fin 11), Function.Injective w ∧
      (∀ k, F.Adj (w k) (w (k+1))) ∧ Set.range w = Set.range v ∧
      m (w 0) = w d ∧ m (w i) = w j ∧ m (w l) = w z ∧
      step 0 d ∧ first d i j ∧ lastPair d i j l z ∧ good d i j l z := by
  obtain ⟨x,x',_,_,sx,mx⟩ := chord htri m hm hno hG u v hv av parts ∅ (by simp) (by simp)
  have cl₁ : ∀ k ∈ ({x,x'} : Finset (Fin 11)), ∃ r ∈ ({x,x'} : Finset (Fin 11)), m (v k) = v r := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ⟨x',by simp,mx⟩
    · exact ⟨_,mem_insert_self ..,by rw [← mx,hm]⟩
  obtain ⟨y,y',hy,_,sy,my⟩ := chord htri m hm hno hG u v hv av parts {x,x'}
    (by simpa using (show ({x,x'} : Finset (Fin 11)).card ≤ 4 from
      (card_insert_le _ _).trans (by simp))) cl₁
  let B : Finset (Fin 11) := {y,y',x,x'}
  have four : B.card ≤ 4 := by
    unfold B
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) 1)) 1)
  have cl₂ : ∀ k ∈ B, ∃ r ∈ B, m (v k) = v r := by
    intro k hk
    simp only [B,mem_insert,mem_singleton] at hk
    rcases hk with h|h|h|h <;> subst k
    · exact ⟨y',by simp [B],my⟩
    · exact ⟨y,by simp [B],by rw [← my,hm]⟩
    · exact ⟨x',by simp [B],mx⟩
    · exact ⟨x,by simp [B],by rw [← mx,hm]⟩
  obtain ⟨z,z',hz,_,sz,mz⟩ := chord htri m hm hno hG u v hv av parts B four cl₂
  simp only [B,mem_insert,mem_singleton,not_or] at hy hz
  let start (a : Fin 11) := ∃ b, step a b ∧ m (v a) = v b
  have X : start x := ⟨x',sx,mx⟩
  have Y : start y := ⟨y',sy,my⟩
  have Z : start z := ⟨z',sz,mz⟩
  obtain ⟨a,b,c,⟨a',sa,ma⟩,⟨b',sb,mb⟩,⟨c',sc,mc⟩,nz,nm⟩ :
      ∃ a b c, start a ∧ start b ∧ start c ∧ b-a ≠ 0 ∧ normed (b-a) (c-a) := by
    rcases selectStart x y z (Ne.symm hy.1) (Ne.symm hz.2.2.1) (Ne.symm hz.1) with h|h|h|h|h|h
    · exact ⟨x,y,z,X,Y,Z,h⟩
    · exact ⟨x,z,y,X,Z,Y,h⟩
    · exact ⟨y,x,z,Y,X,Z,h⟩
    · exact ⟨y,z,x,Y,Z,X,h⟩
    · exact ⟨z,x,y,Z,X,Y,h⟩
    · exact ⟨z,y,x,Z,Y,X,h⟩
  let w := fun k => v (a+k)
  obtain ⟨hw,aw,rw'⟩ := shift v hv av a
  change Function.Injective w at hw
  change ∀ i, F.Adj (w i) (w (i+1)) at aw
  change Set.range w = Set.range v at rw'
  have move (t t' : Fin 11) (ht : step t t') (he : m (v t) = v t') :
      step (t-a) (t'-a) ∧ m (w (t-a)) = w (t'-a) := by
    refine ⟨?_,by simpa [w] using he⟩
    unfold step at *
    rcases ht with rfl|rfl|rfl
    · left; abel
    · right; left; abel
    · right; right; abel
  obtain ⟨s0,h0⟩ := move a a' sa ma
  rw [sub_self] at s0 h0
  obtain ⟨s1,h1⟩ := move b b' sb mb
  obtain ⟨s2,h2⟩ := move c c' sc mc
  have diff {p q r s : Fin 11} (hp : step p q) (hr : step r s)
      (mp : m (w p) = w q) (mr : m (w r) = w s) (ne : r ≠ p) :
      r ≠ q ∧ s ≠ p ∧ s ≠ q := by
    have hh : r ≠ q := by
      rintro rfl
      have es : s = p := hw (by rw [← mr,← mp,hm])
      subst s
      exact step_asymm _ _ hp hr
    refine ⟨hh,fun es => hh (hw ?_), fun es => ne (hw (hm.injective ?_))⟩
    · rw [← mp,← es,← mr,hm]
    · rw [mp,mr,es]
  have lt := nm.1
  have nz' : c-a ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) lt)
  obtain ⟨id',j0,jd⟩ := diff s0 s1 h0 h1 nz
  obtain ⟨ld,z0,zd⟩ := diff s0 s2 h0 h2 nz'
  obtain ⟨lj,zi,zj⟩ := diff s1 s2 h1 h2 (ne_of_gt lt)
  have hfirst : first (a'-a) (b-a) (b'-a) := ⟨nz,id',j0,jd,s1,by
    obtain ⟨_,h,h'⟩ := nm
    omega⟩
  have hlast : lastPair (a'-a) (b-a) (b'-a) (c-a) (c'-a) :=
    ⟨nm,nz',ld,ne_of_gt lt,lj,z0,zd,zi,zj,s2⟩
  refine ⟨w,_,_,_,_,_,hw,aw,rw',h0,h1,h2,s0,hfirst,hlast,?_⟩
  have classify (d i j l z : Fin 11) (hd : step 0 d) (hi : first d i j) (hl : lastPair d i j l z) :
      good d i j l z ∨ trapped d i j l z := by
    simp only [step,zero_add] at hd
    rcases hd with rfl|rfl|rfl
    · exact head_3 _ _ _ _ hi hl
    · exact head_4 _ _ _ _ hi hl
    · exact head_5 _ _ _ _ hi hl
  rcases classify _ _ _ _ _ s0 hfirst hlast with good'|bad
  · exact good'
  · exact (crossing hreg hc m hm hno hG u w hu hw au aw (by rw [rw']; exact hd) h0 h1 h2 bad).elim

lemma spokes [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 5 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (hd : Disjoint (Set.range u) (Set.range v))
    (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    {d i j l z : Fin 11} (h0 : m (v 0) = v d) (h1 : m (v i) = v j) (h2 : m (v l) = v z)
    (s0 : step 0 d) (s1 : first d i j) (s2 : lastPair d i j l z) :
    (∀ t, ∃ k, m (u t) = v k) ∧
    ∃ f : Fin 11 → Fin 5, (∀ k, free d i j l z k → m (v k) = u (f k)) ∧
      ∀ a b, free d i j l z a → free d i j l z b → a ≠ b → f a ≠ f b := by
  classical
  let T := univ \ ({0,d,i,j,l,z} : Finset (Fin 11))
  have hT (k) : k ∈ T ↔ free d i j l z k := by
    simp [T,free,not_or]
  have five : T.card = 5 := by
    have neq : ∀ a b : Fin 11, step a b → a ≠ b := by unfold step; decide
    obtain ⟨i0,id',j0,jd,ij,_⟩ := s1
    obtain ⟨_,l0,ld,li,lj,z0,zd,zi,zj,lz⟩ := s2
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [neq _ _ s0,i0.symm,id'.symm,j0.symm,jd.symm,neq _ _ ij,
      l0.symm,ld.symm,li.symm,lj.symm,z0.symm,zd.symm,zi.symm,zj.symm,neq _ _ lz]
  have hex (t) : ∃ k : T, m (u t) = v k := by
    rcases parts (m (u t)) with ⟨k,hk⟩|⟨k,hk⟩
    · have hf := hno (u t)
      rw [← hk] at hf
      have sep := far htri (show F ≤ G from fun _ _ h => (hG _ _).mpr (.inl h))
        au ((hG _ _).mpr (.inr hk.symm)) hf
      have small : ∀ x y : Fin 5, x = y ∨ x+1 = y ∨ y+1 = x ∨ x+1+1 = y ∨ y+1+1 = x := by decide
      exact (sep (small t k)).elim
    · have escape (r : Fin 11) (e : m (v r) = v k) : False :=
        Set.disjoint_left.mp hd ⟨t,hm.injective (hk.symm.trans e.symm)⟩ ⟨r,rfl⟩
      refine ⟨⟨k,(hT k).mpr ?_⟩,hk.symm⟩
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rintro rfl
      · exact escape d (by rw [← h0,hm])
      · exact escape 0 h0
      · exact escape _ (by rw [← h1,hm])
      · exact escape _ h1
      · exact escape _ (by rw [← h2,hm])
      · exact escape _ h2
  choose g hg using hex
  have inj : Function.Injective g := by
    intro a b e
    exact hu (hm.injective (by rw [hg,hg,e]))
  have sur : Function.Surjective g := by
    exact ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj, by rw [Fintype.card_fin,Fintype.card_coe,five]⟩).2
  have exist (k) (h : free d i j l z k) : ∃ t, m (v k) = u t := by
    obtain ⟨t,ht⟩ := sur ⟨k,(hT k).mpr h⟩
    have e := hg t
    rw [ht] at e
    change m (u t) = v k at e
    exact ⟨t, by rw [← e,hm]⟩
  choose! f hf using exist
  refine ⟨fun t => ⟨_,hg t⟩,f,hf,?_⟩
  intro a b ha hb ne he
  exact ne (hv (hm.injective (by rw [hf a ha,hf b hb,he])))

lemma triangle (q a b : Fin 5) (h : a ≠ b ∧ q ≠ a ∧ q ≠ b) :
    (q+1 = a ∨ a+1 = q) ∨ (q+1 = b ∨ b+1 = q) ∨ (a+1 = b ∨ b+1 = a) := by
  revert q a b
  decide

lemma glue {d i j l z : Fin 11} (cert : good d i j l z)
    (f : Fin 11 → Fin 5)
    (inj : ∀ a b, free d i j l z a → free d i j l z b → a ≠ b → f a ≠ f b) :
    ∃ (c b : Fin 5 → Fin 3) (e t : Fin 11 → Fin 3), admissible c b ∧ admissible e t ∧
      t 0 = t d ∧ t i = t j ∧ t l = t z ∧ ∀ k, free d i j l z k → t k = b (f k) := by
  obtain ⟨q,r,hq,hr,adj⟩ :
      ∃ q r, free d i j l z q ∧ permits d i j l z q r ∧ (f q+1 = f r ∨ f r+1 = f q) := by
    rcases cert with ⟨q,a,b,c,hq,⟨hab,hac,hbc,hqa,hqb,hqc⟩,ha,hb,hc⟩ |
        ⟨q,a,b,hq,⟨hab,hqa,hqb⟩,ha,hb,hc⟩
    · have near := partner (f q) (f a) (f b) (f c)
        ⟨inj a b ha.1 hb.1 hab,inj a c ha.1 hc.1 hac,inj b c hb.1 hc.1 hbc,
          inj q a hq ha.1 hqa,inj q b hq hb.1 hqb,inj q c hq hc.1 hqc⟩
      rcases near with h|h|h
      · exact ⟨q,a,hq,ha,h⟩
      · exact ⟨q,b,hq,hb,h⟩
      · exact ⟨q,c,hq,hc,h⟩
    · have near := triangle (f q) (f a) (f b)
        ⟨inj a b ha.1 hb.1 hab,inj q a hq ha.1 hqa,inj q b hq hb.1 hqb⟩
      rcases near with h|h|h
      · exact ⟨q,a,hq,ha,h⟩
      · exact ⟨q,b,hq,hb,h⟩
      · exact ⟨a,b,ha.1,hc,h⟩
  obtain ⟨e,he⟩ := pentagon (f q) (f r) adj
  obtain ⟨hr,w,t,hw,h0,h1,h2,hk⟩ := hr
  refine ⟨e,port (f q) (f r),w,t,he,hw,h0,h1,h2,?_⟩
  intro k hs
  rw [hk k hs]
  have agree (s) (hl : free d i j l z s) : f k = f s ↔ k = s :=
    ⟨fun he => Classical.byContradiction fun hn => inj k s hs hl hn he,congrArg f⟩
  simp only [port,agree q hq,agree r hr]


lemma combine {α : Type} (u : Fin 5 → V) (v : Fin 11 → V)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : Disjoint (Set.range u) (Set.range v))
    (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (a : Fin 5 → α) (b : Fin 11 → α) :
    ∃ f : V → α, (∀ i, f (u i) = a i) ∧ ∀ i, f (v i) = b i := by
  have h : Function.Bijective (Fin.append u v) := by
    refine ⟨Fin.append_injective_iff.mpr ⟨hu,hv,?_⟩,?_⟩
    · intro i j e
      exact Set.disjoint_left.mp hd ⟨i,e⟩ ⟨j,rfl⟩
    · intro x
      rcases parts x with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact ⟨Fin.castAdd 11 i,Fin.append_left ..⟩
      · exact ⟨Fin.natAdd 5 j,Fin.append_right ..⟩
  let e := Equiv.ofBijective (Fin.append u v) h
  refine ⟨fun x => Fin.append a b (e.symm x),?_,?_⟩
  · intro i
    have eq : e (Fin.castAdd 11 i) = u i := Fin.append_left ..
    dsimp only
    rw [← eq,e.symm_apply_apply,Fin.append_left]
  · intro i
    have eq : e (Fin.natAdd 5 i) = v i := Fin.append_right ..
    dsimp only
    rw [← eq,e.symm_apply_apply,Fin.append_right]

/-- Use the two compatible local patterns to colour every edge. -/
lemma realize [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 5 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    {d i j l z : Fin 11} (h0 : m (v 0) = v d) (h1 : m (v i) = v j) (h2 : m (v l) = v z)
    (s0 : step 0 d) (s1 : first d i j) (s2 : lastPair d i j l z)
    (good : good d i j l z) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ x, Even (S.filter (x∈·)).card) ∧
      (∀ x, Even (T.filter (x∈·)).card) := by
  obtain ⟨cross,f,hf,inj⟩ := spokes htri m hm hno hG u v hu hv au hd parts h0 h1 h2 s0 s1 s2
  obtain ⟨cu,bu,cv,bv,pu,pv,r0,r1,r2,ok⟩ := glue good f inj
  obtain ⟨c,cu',cv'⟩ := combine u v hu hv hd parts cu cv
  obtain ⟨b,bu',bv'⟩ := combine u v hu hv hd parts bu bv
  obtain ⟨n,nu,nv⟩ := combine u v hu hv hd parts (fun k => u (k+1)) (fun k => v (k+1))
  obtain ⟨p,pu',pv'⟩ := combine u v hu hv hd parts (fun k => u (k-1)) (fun k => v (k-1))
  have color (k) : b (m (v k)) = b (v k) := by
    by_cases h : free d i j l z k
    · rw [hf k h,bu',bv',ok k h]
    unfold free at h
    push Not at h
    by_cases hk : k = 0
    · rw [hk,h0,bv',bv',r0]
    by_cases hkd : k = d
    · have hd' : m (v d) = v 0 := by rw [← h0,hm]
      rw [hkd,hd',bv',bv',r0]
    by_cases hki : k = i
    · rw [hki,h1,bv',bv',r1]
    have hj : m (v j) = v i := by rw [← h1,hm]
    by_cases hkj : k = j
    · rw [hkj,hj,bv',bv',r1]
    by_cases hkl : k = l
    · rw [hkl,h2,bv',bv',r2]
    have hz : m (v z) = v l := by rw [← h2,hm]
    rw [h hk hkd hki hkj hkl,hz,bv',bv',r2]
  have pn (x) : p (n x) = x := by
    rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp only [nu,nv,pu',pv',add_sub_cancel_right]
  have np (x) : n (p x) = x := by
    rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp only [nu,nv,pu',pv',sub_add_cancel]
  have ad (x) : F.Adj x (n x) := by
    rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [nu]; exact au k
    · rw [nv]; exact av k
  apply paint G hreg m p n hm pn np (fun x => (hG _ _).mpr (.inr rfl))
    (fun x => (hG _ _).mpr (.inl (ad x))) _ c b
  · intro x
    rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩
    · obtain ⟨l,hl⟩ := cross k
      have h := color l
      rw [← hl,hm] at h
      exact h.symm
    · exact color k
  · intro x
    rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [pu',cu',cu',bu']; exact pu k
    · rw [pv',cv',cv',bv']; exact pv k
  · intro x
    have ap : F.Adj x (p x) := by simpa only [np] using (ad (p x)).symm
    refine ⟨?_,fun e => hno _ (e ▸ ad x),fun e => hno _ (e ▸ ap)⟩
    rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [nu,pu']; exact hu.ne ((by decide : ∀ k : Fin 5, k+1 ≠ k-1) k)
    · rw [nv,pv']; exact hv.ne ((by decide : ∀ k : Fin 11, k+1 ≠ k-1) k)

end Hendecagon


theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V inst dec G F hdec m rs hcyc hdis hspan _ hm _ hno hG htri hreg hcut hbad hrs
  obtain ⟨p, q, rfl⟩ : ∃ p q, rs = [p,q] := by
    obtain _ | ⟨p, _ | ⟨q, _ | ⟨r,t⟩⟩⟩ := rs <;> simp_all
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hrs
  obtain ⟨u, hu, au, ru⟩ := Hendecagon.indexCycle (n := 5) (hcyc p (by simp)) hrs.1
  obtain ⟨v, hv, av, rv⟩ := Hendecagon.indexCycle (n := 11) (hcyc q (by simp)) hrs.2
  have parts (x : V) : x ∈ Set.range u ∨ x ∈ Set.range v := by
    rw [ru,rv]
    obtain ⟨r,hr,hx⟩ := hspan x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact .inl hx
    · exact .inr hx
  have hd : Disjoint (Set.range u) (Set.range v) := by
    rw [ru,rv]
    exact (List.pairwise_cons.mp hdis).1 q (by simp)
  obtain ⟨w,d,i,j,l,z,hw,aw,rw',h0,h1,h2,s0,s1,s2,good⟩ :=
    Hendecagon.arrange hreg hcut htri m hm hno hG u v hu hv au av hd parts
  rw [← rw'] at parts hd
  exact (hbad (Hendecagon.realize hreg htri m hm hno hG u w hu hw au aw hd parts h0 h1 h2 s0 s1 s2 good)).elim
