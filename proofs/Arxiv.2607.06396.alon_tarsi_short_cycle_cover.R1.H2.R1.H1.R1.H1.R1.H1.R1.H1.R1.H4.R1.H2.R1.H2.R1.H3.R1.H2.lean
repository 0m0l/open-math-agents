import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-
The (7,11) case. Based on my proofs in PRs 299227 and 299263,
adapting @chaselario PR 267359 for the local colouring and cycle arguments.
With five spokes the free positions on a chorded heptagon meet both
the star and the triangle test on the longer cycle. With seven spokes,
orient the two chords by short arcs and rotate at the smaller forward
gap. Check the orders avoiding compatible consecutive images separately.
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

def Near (x y : Fin 7) : Prop :=
  (x = 1 ∧ y = 2) ∨
  (x = 1 ∧ y = 4) ∨
  (x = 2 ∧ y = 1) ∨
  (x = 2 ∧ y = 6) ∨
  (x = 4 ∧ y = 1) ∨
  (x = 4 ∧ y = 5) ∨
  (x = 4 ∧ y = 6) ∨
  (x = 5 ∧ y = 4) ∨
  (x = 5 ∧ y = 6) ∨
  (x = 6 ∧ y = 2) ∨
  (x = 6 ∧ y = 4) ∨
  (x = 6 ∧ y = 5)

lemma certNear (x y : Fin 7) (h : Near x y) :
    ∃ c b : Fin 7 → Fin 3, admissible c b ∧ b 0 = b 3 ∧
      ∀ k, k ≠ 0 → k ≠ 3 → b k = port x y k := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨![2,0,1,2,1,2,1], ![0,1,2,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![0,2,1,0,1,2,1], ![2,1,0,2,2,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,0,2,1,2,1,2], ![0,2,1,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,0,1,2,1,0], ![2,0,1,2,0,0,2], by unfold admissible; decide⟩
  · exact ⟨![0,1,2,0,2,1,2], ![1,2,0,1,1,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,0,1,2], ![0,0,0,0,1,2,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,0,2,1,0], ![1,0,0,1,1,0,2], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,0,2,1], ![0,0,0,0,2,1,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,0,1], ![0,0,0,0,0,1,2], by unfold admissible; decide⟩
  · exact ⟨![2,1,0,2,1,2,0], ![1,0,2,1,0,0,1], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,0,1,2,0], ![1,0,0,1,2,0,1], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,0,2], ![0,0,0,0,0,2,1], by unfold admissible; decide⟩

def Along (x y : Fin 7) : Prop :=
  (x = 0 ∧ y = 1) ∨
  (x = 0 ∧ y = 6) ∨
  (x = 1 ∧ y = 0) ∨
  (x = 1 ∧ y = 2) ∨
  (x = 2 ∧ y = 1) ∨
  (x = 2 ∧ y = 3) ∨
  (x = 3 ∧ y = 2) ∨
  (x = 3 ∧ y = 4) ∨
  (x = 4 ∧ y = 3) ∨
  (x = 4 ∧ y = 5) ∨
  (x = 5 ∧ y = 4) ∨
  (x = 5 ∧ y = 6) ∨
  (x = 6 ∧ y = 0) ∨
  (x = 6 ∧ y = 5)

lemma certAlong (x y : Fin 7) (h : Along x y) :
    ∃ c, admissible c (port x y) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨![0,1,2,1,2,1,2], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,1,0], by unfold admissible; decide⟩
  · exact ⟨![0,2,1,2,1,2,1], by unfold admissible; decide⟩
  · exact ⟨![2,0,1,2,1,2,1], by unfold admissible; decide⟩
  · exact ⟨![1,0,2,1,2,1,2], by unfold admissible; decide⟩
  · exact ⟨![1,2,0,1,2,1,2], by unfold admissible; decide⟩
  · exact ⟨![2,1,0,2,1,2,1], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,0,1,2,1], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,0,2,1,2], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,0,1,2], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,0,2,1], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,0,1], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,2,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,0,2], by unfold admissible; decide⟩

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
    (u : Fin 7 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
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
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply mem <;> exact le_trans (by decide) hle
    · let path : G.Walk (w 0) (w 0) := .cons (hFG (aw 0)) (.cons (hFG (aw 1)) (.cons (hFG (aw 2)) (.cons (hFG (aw 3)) (.cons (hFG (aw 4)) (.cons close .nil)))))
      refine ⟨_,path,?_,?_⟩
      · simp [path,Walk.cons_isCycle_iff,Walk.isPath_def,hw.eq_iff]
      · intro x hx
        simp only [Walk.mem_verts_toSubgraph,path,Walk.support_cons,Walk.support_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply mem <;> exact le_trans (by decide) hle
  have out : Inside G Sᶜ := by
    let path : G.Walk (u 0) (u 0) := .cons (hFG (au 0)) (.cons (hFG (au 1))
      (.cons (hFG (au 2)) (.cons (hFG (au 3)) (.cons (hFG (au 4)) (.cons (hFG (au 5)) (.cons (hFG (au 6)) .nil))))))
    refine ⟨_,path,?_,?_⟩
    · simp [path,Walk.cons_isCycle_iff,Walk.isPath_def,hu.eq_iff]
    · intro x hx h
      refine Set.disjoint_left.mp hd (show x ∈ Set.range u from ?_) (show x ∈ Set.range w from ?_)
      · simp only [Walk.mem_verts_toSubgraph,path,Walk.support_cons,Walk.support_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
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

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma many [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hc : Cut G)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 11 → V) (hu : Function.Injective u) (_hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (_av : ∀ i, F.Adj (v i) (v (i+1)))
    (_hd : Disjoint (Set.range u) (Set.range v))
    (inn : Inside G (Set.range u)) (out : Inside G (Set.range u)ᶜ)
    (h0 : m (u 0) = u 3) (a b : Fin 7) (ha : a ≠ 0 ∧ a ≠ 3)
    (hab : m (u a) = u b) : False := by
  classical
  have hu' (i : Fin 7) : F.Adj (u i) (u (i-1)) := by
    simpa only [sub_add_cancel] using (au (i-1)).symm
  have localAdj (i : Fin 7) (y : V) (hy : G.Adj (u i) y) :
      y = u (i-1) ∨ y = u (i+1) ∨ y = m (u i) := by
    have p : u (i-1) ≠ m (u i) := fun h => hno _ (h ▸ hu' i)
    have n : u (i+1) ≠ m (u i) := fun h => hno _ (h ▸ au i)
    have pn : u (i-1) ≠ u (i+1) := hu.ne ((by decide : ∀ j : Fin 7, j-1 ≠ j+1) i)
    have eq : ({u (i-1),u (i+1),m (u i)} : Finset V) = G.neighborFinset (u i) := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rw [mem_neighborFinset,hG]
        rcases hz with rfl|rfl|rfl
        · exact Or.inl (hu' i)
        · exact Or.inl (au i)
        · exact Or.inr rfl
      · simp [hreg,p,n,pn]
    have ht := (G.mem_neighborFinset (u i) y).mpr hy
    rw [← eq] at ht
    simpa only [mem_insert,mem_singleton] using ht
  have h3 : m (u 3) = u 0 := by rw [← h0,hm]
  have hb : m (u b) = u a := by rw [← hab,hm]
  have ba : b ≠ a := fun e => ((hG _ _).mpr (.inr hab)).ne (congrArg u e.symm)
  have b0 : b ≠ 0 := fun e => ha.2 (hu (hm.injective (hab.trans ((congrArg u e).trans h3.symm))))
  have b3 : b ≠ 3 := fun e => ha.1 (hu (hm.injective (hab.trans ((congrArg u e).trans h0.symm))))
  let T := univ \ ({0,3,a,b} : Finset (Fin 7))
  have small : T.card ≤ 3 := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [ha.1.symm,ha.2.symm,b0.symm,b3.symm,ba.symm]
  let g := fun k => s(u k,m (u k))
  have bad : 4 ≤ 3 := by
    apply (hc _ inn out).trans
    apply le_trans _ (show (↑(T.image g) : Set (Sym2 V)).ncard ≤ 3 by
      rw [Set.ncard_coe_finset]; exact card_image_le.trans small)
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro e ⟨x,y,rfl,⟨k,rfl⟩,hy,hxy⟩
    rcases localAdj k y hxy with rfl|rfl|rfl
    · exact (hy ⟨_,rfl⟩).elim
    · exact (hy ⟨_,rfl⟩).elim
    refine mem_image.mpr ⟨k,?_,rfl⟩
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact hy ⟨_,h0.symm⟩
    · exact hy ⟨_,h3.symm⟩
    · exact hy ⟨_,hab.symm⟩
    · exact hy ⟨_,hb.symm⟩
  omega

lemma chord [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 11 → V) (hv : Function.Injective v)
    (av : ∀ i, F.Adj (v i) (v (i+1))) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (A : Finset (Fin 7)) (exc : ∀ i ∈ A, ∃ j, m (u i) = u j)
    (hd : Disjoint (Set.range u) (Set.range v))
    (B : Finset (Fin 11)) (small : B.card ≤ A.card + 2)
    (closed : ∀ i ∈ B, ∃ j ∈ B, m (v i) = v j) :
    ∃ i j, i ∉ B ∧ j ∉ B ∧ (i+3 = j ∨ i+4 = j ∨ i+5 = j) ∧ m (v i) = v j := by
  classical
  have hex : ∃ i j, i ∉ B ∧ m (v i) = v j := by
    by_contra! none
    let T := univ \ B
    have h (i : T) : ∃ j : ↥(univ \ A), u j = m (v i) := by
      rcases parts (m (v i)) with hu|⟨j,hj⟩
      · obtain ⟨j,hj⟩ := hu
        refine ⟨⟨j,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩,hj⟩
        intro he
        obtain ⟨l,hl⟩ := exc j he
        rw [hj,hm] at hl
        exact Set.disjoint_left.mp hd ⟨l,hl.symm⟩ ⟨i,rfl⟩
      · exact (none _ j (mem_sdiff.mp i.property).2 hj.symm).elim
    choose f hf using h
    have hi : Function.Injective f := by
      intro i j eq
      apply Subtype.ext
      exact hv (hm.injective (by rw [← hf,← hf,eq]))
    have hcard := Fintype.card_le_of_injective f hi
    rw [Fintype.card_coe, Fintype.card_coe,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin] at hcard
    have asize : A.card ≤ 7 := by simpa using card_le_univ A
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

lemma shiftU (v : Fin 7 → V) (hv : Function.Injective v)
    (av : ∀ i, F.Adj (v i) (v (i+1))) (a : Fin 7) :
    let w := fun k => v (a+k)
    Function.Injective w ∧ (∀ i, F.Adj (w i) (w (i+1))) ∧ Set.range w = Set.range v := by
  refine ⟨fun _ _ h => add_left_cancel (hv h), ?_, ?_⟩
  · intro i; simpa only [add_assoc] using av (a+i)
  · ext x
    constructor
    · rintro ⟨k,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨k,rfl⟩; exact ⟨k-a,by simp⟩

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
    (u : Fin 7 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (ha : m (u 0) = u 3) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) :
    ∃ (w : Fin 11 → V) (d i j l z : Fin 11), Function.Injective w ∧
      (∀ k, F.Adj (w k) (w (k+1))) ∧ Set.range w = Set.range v ∧
      m (w 0) = w d ∧ m (w i) = w j ∧ m (w l) = w z ∧
      step 0 d ∧ first d i j ∧ lastPair d i j l z ∧ good d i j l z := by
  let A : Finset (Fin 7) := {0,3}
  have exc : ∀ i ∈ A, ∃ j, m (u i) = u j := by
    intro i hi
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨3,ha⟩
    · exact ⟨0,by rw [← ha,hm]⟩
  have asz : A.card = 2 := by unfold A; decide
  obtain ⟨x,x',_,_,sx,mx⟩ := chord htri m hm hno hG u v hv av parts A exc hd ∅ (by simp) (by simp)
  have cl₁ : ∀ k ∈ ({x,x'} : Finset (Fin 11)), ∃ r ∈ ({x,x'} : Finset (Fin 11)), m (v k) = v r := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ⟨x',by simp,mx⟩
    · exact ⟨_,mem_insert_self ..,by rw [← mx,hm]⟩
  obtain ⟨y,y',hy,_,sy,my⟩ := chord htri m hm hno hG u v hv av parts A exc hd {x,x'}
    (by rw [asz]; simpa using (show ({x,x'} : Finset (Fin 11)).card ≤ 4 from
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
  obtain ⟨z,z',hz,_,sz,mz⟩ := chord htri m hm hno hG u v hv av parts A exc hd B (by omega) cl₂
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

lemma spokes
    (m : V → V) (hm : Function.Involutive m)
    (u : Fin 7 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
     (hd : Disjoint (Set.range u) (Set.range v))
    (cross : ∀ a, a ≠ 0 ∧ a ≠ 3 → ∃ k, m (u a) = v k)
    {d i j l z : Fin 11} (h0 : m (v 0) = v d) (h1 : m (v i) = v j) (h2 : m (v l) = v z)
    (s0 : step 0 d) (s1 : first d i j) (s2 : lastPair d i j l z) :
    ∃ f : Fin 11 → Fin 7, (∀ k, free d i j l z k → (f k ≠ 0 ∧ f k ≠ 3) ∧ m (v k) = u (f k)) ∧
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

  let A := univ \ ({0,3} : Finset (Fin 7))
  have hex (t : A) : ∃ k : T, m (u t) = v k := by
    obtain ⟨k,hk⟩ := cross t (by simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp t.property).2)
    have escape (r : Fin 11) (e : m (v r) = v k) : False :=
      Set.disjoint_left.mp hd ⟨t,hm.injective (hk.trans e.symm)⟩ ⟨r,rfl⟩
    refine ⟨⟨k,(hT k).mpr ?_⟩,hk⟩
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
    apply Subtype.ext
    exact hu (hm.injective (by rw [hg,hg,e]))
  have sur : Function.Surjective g := by
    exact ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj, by rw [Fintype.card_coe,Fintype.card_coe,five]; decide⟩).2
  have exist (k) (h : free d i j l z k) : ∃ t, (t ≠ 0 ∧ t ≠ 3) ∧ m (v k) = u t := by
    obtain ⟨t,ht⟩ := sur ⟨k,(hT k).mpr h⟩
    have e := hg t
    rw [ht] at e
    change m (u t) = v k at e
    exact ⟨t,by simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp t.property).2, by rw [← e,hm]⟩
  choose! f hf using exist
  refine ⟨f,hf,?_⟩
  intro a b ha hb ne he
  exact ne (hv (hm.injective (by rw [(hf a ha).2,(hf b hb).2,he])))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma partner (q a b c : Fin 7)
    (out : (q ≠ 0 ∧ q ≠ 3) ∧ (a ≠ 0 ∧ a ≠ 3) ∧ (b ≠ 0 ∧ b ≠ 3) ∧ (c ≠ 0 ∧ c ≠ 3))
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c) :
    Near q a ∨ Near q b ∨ Near q c := by
  revert q a b c
  unfold Near
  decide

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma triangle (q a b : Fin 7)
    (out : (q ≠ 0 ∧ q ≠ 3) ∧ (a ≠ 0 ∧ a ≠ 3) ∧ (b ≠ 0 ∧ b ≠ 3))
    (h : a ≠ b ∧ q ≠ a ∧ q ≠ b) : Near q a ∨ Near q b ∨ Near a b := by
  revert q a b
  unfold Near
  decide

lemma glue {d i j l z : Fin 11} (cert : good d i j l z)
    (f : Fin 11 → Fin 7)
    (out : ∀ k, free d i j l z k → f k ≠ 0 ∧ f k ≠ 3)
    (inj : ∀ a b, free d i j l z a → free d i j l z b → a ≠ b → f a ≠ f b) :
    ∃ (c b : Fin 7 → Fin 3) (e t : Fin 11 → Fin 3), admissible c b ∧ admissible e t ∧
      b 0 = b 3 ∧ t 0 = t d ∧ t i = t j ∧ t l = t z ∧ ∀ k, free d i j l z k → t k = b (f k) := by
  obtain ⟨q,r,hq,hr,adj⟩ :
      ∃ q r, free d i j l z q ∧ permits d i j l z q r ∧ Near (f q) (f r) := by
    rcases cert with ⟨q,a,b,c,hq,⟨hab,hac,hbc,hqa,hqb,hqc⟩,ha,hb,hc⟩ |
        ⟨q,a,b,hq,⟨hab,hqa,hqb⟩,ha,hb,hc⟩
    · have near := partner (f q) (f a) (f b) (f c)
        ⟨out q hq,out a ha.1,out b hb.1,out c hc.1⟩
        ⟨inj a b ha.1 hb.1 hab,inj a c ha.1 hc.1 hac,inj b c hb.1 hc.1 hbc,
          inj q a hq ha.1 hqa,inj q b hq hb.1 hqb,inj q c hq hc.1 hqc⟩
      rcases near with h|h|h
      · exact ⟨q,a,hq,ha,h⟩
      · exact ⟨q,b,hq,hb,h⟩
      · exact ⟨q,c,hq,hc,h⟩
    · have near := triangle (f q) (f a) (f b)
        ⟨out q hq,out a ha.1,out b hb.1⟩
        ⟨inj a b ha.1 hb.1 hab,inj q a hq ha.1 hqa,inj q b hq hb.1 hqb⟩
      rcases near with h|h|h
      · exact ⟨q,a,hq,ha,h⟩
      · exact ⟨q,b,hq,hb,h⟩
      · exact ⟨a,b,ha.1,hc,h⟩
  obtain ⟨e,bm,he,eq,ol⟩ := certNear (f q) (f r) adj
  obtain ⟨hr,w,t,hw,h0,h1,h2,hk⟩ := hr
  refine ⟨e,bm,w,t,he,hw,eq,h0,h1,h2,?_⟩
  intro k hs
  rw [hk k hs,ol _ (out k hs).1 (out k hs).2]
  have agree (l') (hl : free d i j l z l') : f k = f l' ↔ k = l' :=
    ⟨fun he => Classical.byContradiction fun hn => inj k l' hs hl hn he,congrArg f⟩
  simp only [port,agree q hq,agree r hr]


lemma combine {α : Type} (u : Fin 7 → V) (v : Fin 11 → V)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : Disjoint (Set.range u) (Set.range v))
    (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (a : Fin 7 → α) (b : Fin 11 → α) :
    ∃ f : V → α, (∀ i, f (u i) = a i) ∧ ∀ i, f (v i) = b i := by
  have h : Function.Bijective (Fin.append u v) := by
    refine ⟨Fin.append_injective_iff.mpr ⟨hu,hv,?_⟩,?_⟩
    · intro i j e
      exact Set.disjoint_left.mp hd ⟨i,e⟩ ⟨j,rfl⟩
    · intro x
      rcases parts x with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact ⟨Fin.castAdd 11 i,Fin.append_left ..⟩
      · exact ⟨Fin.natAdd 7 j,Fin.append_right ..⟩
  let e := Equiv.ofBijective (Fin.append u v) h
  refine ⟨fun x => Fin.append a b (e.symm x),?_,?_⟩
  · intro i
    have eq : e (Fin.castAdd 11 i) = u i := Fin.append_left ..
    dsimp only
    rw [← eq,e.symm_apply_apply,Fin.append_left]
  · intro i
    have eq : e (Fin.natAdd 7 i) = v i := Fin.append_right ..
    dsimp only
    rw [← eq,e.symm_apply_apply,Fin.append_right]

lemma realize [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (cu bu : Fin 7 → Fin 3) (cv bv : Fin 11 → Fin 3)
    (pu : admissible cu bu) (pv : admissible cv bv)
    (ok : ∀ b : V → Fin 3, (∀ i, b (u i) = bu i) → (∀ j, b (v j) = bv j) →
      ∀ x, b (m x) = b x) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ x, Even (S.filter (x∈·)).card) ∧
      (∀ x, Even (T.filter (x∈·)).card) := by
  obtain ⟨c,cu',cv'⟩ := combine u v hu hv hd parts cu cv
  obtain ⟨b,bu',bv'⟩ := combine u v hu hv hd parts bu bv
  obtain ⟨n,nu,nv⟩ := combine u v hu hv hd parts (fun k => u (k+1)) (fun k => v (k+1))
  obtain ⟨p,pu',pv'⟩ := combine u v hu hv hd parts (fun k => u (k-1)) (fun k => v (k-1))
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
  · exact ok b bu' bv'
  · intro x
    rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [pu',cu',cu',bu']; exact pu k
    · rw [pv',cv',cv',bv']; exact pv k
  · intro x
    have ap : F.Adj x (p x) := by simpa only [np] using (ad (p x)).symm
    refine ⟨?_,fun e => hno _ (e ▸ ad x),fun e => hno _ (e ▸ ap)⟩
    rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [nu,pu']; exact hu.ne ((by decide : ∀ k : Fin 7, k+1 ≠ k-1) k)
    · rw [nv,pv']; exact hv.ne ((by decide : ∀ k : Fin 11, k+1 ≠ k-1) k)


lemma cycle7 {G : SimpleGraph V} (hFG : F ≤ G) (u : Fin 7 → V)
    (hu : Function.Injective u) (au : ∀ i, F.Adj (u i) (u (i+1))) :
    Inside G (Set.range u) := by
  let w : G.Walk (u 0) (u 0) := (.cons (hFG (au 0)) (.cons (hFG (au 1)) (.cons (hFG (au 2)) (.cons (hFG (au 3)) (.cons (hFG (au 4)) (.cons (hFG (au 5)) (.cons (hFG (au 6)) .nil)))))))
  refine ⟨_,w,?_,?_⟩
  · simp [w,Walk.cons_isCycle_iff,Walk.isPath_def,hu.eq_iff]
  · intro x hx
    simp only [Walk.mem_verts_toSubgraph,w,Walk.support_cons,Walk.support_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩


lemma cycle11 {G : SimpleGraph V} (hFG : F ≤ G) (u : Fin 11 → V)
    (hu : Function.Injective u) (au : ∀ i, F.Adj (u i) (u (i+1))) :
    Inside G (Set.range u) := by
  let w : G.Walk (u 0) (u 0) := (.cons (hFG (au 0)) (.cons (hFG (au 1)) (.cons (hFG (au 2)) (.cons (hFG (au 3)) (.cons (hFG (au 4)) (.cons (hFG (au 5)) (.cons (hFG (au 6)) (.cons (hFG (au 7)) (.cons (hFG (au 8)) (.cons (hFG (au 9)) (.cons (hFG (au 10)) .nil)))))))))))
  refine ⟨_,w,?_,?_⟩
  · simp [w,Walk.cons_isCycle_iff,Walk.isPath_def,hu.eq_iff]
  · intro x hx
    simp only [Walk.mem_verts_toSubgraph,w,Walk.support_cons,Walk.support_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma fiveLinks [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hc : Cut G) (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (ha : m (u 0) = u 3) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ x, Even (S.filter (x∈·)).card) ∧
      (∀ x, Even (T.filter (x∈·)).card) := by
  have hFG : F ≤ G := fun _ _ h => (hG _ _).mpr (.inl h)
  have inn := cycle7 hFG u hu au
  have out : Inside G (Set.range u)ᶜ := by
    obtain ⟨x,p,hp,hx⟩ := cycle11 hFG v hv av
    exact ⟨x,p,hp,fun _ hy hy' => Set.disjoint_left.mp hd hy' (hx hy)⟩
  have cross (k : Fin 7) (hk : k ≠ 0 ∧ k ≠ 3) : ∃ j, m (u k) = v j := by
    rcases parts (m (u k)) with ⟨j,hj⟩|⟨j,hj⟩
    · exact (many hreg hc m hm hno hG u v hu hv au av hd inn out ha k j hk hj.symm).elim
    · exact ⟨j,hj.symm⟩
  obtain ⟨w,d,i,j,l,z,hw,aw,rw',h0,h1,h2,s0,s1,s2,good⟩ :=
    arrange hreg hc htri m hm hno hG u v hu hv au av hd ha parts
  rw [← rw'] at parts hd
  have cr (k : Fin 7) (hk : k ≠ 0 ∧ k ≠ 3) : ∃ j, m (u k) = w j := by
    have e : m (u k) ∈ Set.range w := by
      rw [rw']
      obtain ⟨j,hj⟩ := cross k hk
      exact ⟨j,hj.symm⟩
    obtain ⟨j,hj⟩ := e
    exact ⟨j,hj.symm⟩
  obtain ⟨f,hf,inj⟩ := spokes m hm u w hu hw hd cr h0 h1 h2 s0 s1 s2
  obtain ⟨cu,bu,cv,bv,pu,pv,ra,r0,r1,r2,ok⟩ := glue good f (fun k hk => (hf k hk).1) inj
  apply realize hreg m hm hno hG u w hu hw au aw hd parts cu bu cv bv pu pv
  intro b bu' bv'
  have color (k) : b (m (w k)) = b (w k) := by
    by_cases h : free d i j l z k
    · rw [(hf k h).2,bu',bv',ok k h]
    unfold free at h
    push Not at h
    by_cases hk : k = 0
    · rw [hk,h0,bv',bv',r0]
    by_cases hkd : k = d
    · have hd' : m (w d) = w 0 := by rw [← h0,hm]
      rw [hkd,hd',bv',bv',r0]
    by_cases hki : k = i
    · rw [hki,h1,bv',bv',r1]
    have hj : m (w j) = w i := by rw [← h1,hm]
    by_cases hkj : k = j
    · rw [hkj,hj,bv',bv',r1]
    by_cases hkl : k = l
    · rw [hkl,h2,bv',bv',r2]
    have hz : m (w z) = w l := by rw [← h2,hm]
    rw [h hk hkd hki hkj hkl,hz,bv',bv',r2]
  intro x
  rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩
  · by_cases hk : k = 0
    · rw [hk,ha,bu',bu',ra]
    by_cases hk' : k = 3
    · rw [hk',show m (u 3) = u 0 by rw [← ha,hm],bu',bu',ra]
    obtain ⟨l,hl⟩ := cr k ⟨hk,hk'⟩
    have h := color l
    rw [← hl,hm] at h
    exact h.symm
  · exact color k

def Off (d i j x : Fin 11) : Prop := x ≠ 0 ∧ x ≠ d ∧ x ≠ i ∧ x ≠ j
def Works (d i j : Fin 11) (f : Fin 7 → Fin 11) : Prop :=
  ∃ (c b : Fin 7 → Fin 3) (e t : Fin 11 → Fin 3),
    admissible c b ∧ admissible e t ∧ t 0 = t d ∧ t i = t j ∧ ∀ k, t (f k) = b k
def Plan (d i j : Fin 11) : Prop :=
  ∃ a : Fin 11, Off d i j a ∧ ∀ f : Fin 7 → Fin 11, Function.Injective f →
    (∀ k, Off d i j (f k)) → f 0 = a → Works d i j f
lemma easyPair {d i j : Fin 11} (f : Fin 7 → Fin 11) (inj : Function.Injective f)
    (out : ∀ k, Off d i j (f k)) (k : Fin 7)
    (h : ∃ e t : Fin 11 → Fin 3, admissible e t ∧ t 0 = t d ∧ t i = t j ∧
        ∀ x, Off d i j x → t x = port (f k) (f (k+1)) x) : Works d i j f := by
  obtain ⟨e,t,he,r,s,ok⟩ := h
  have hu : ∀ x : Fin 7, Along x (x+1) := by unfold Along; decide
  obtain ⟨c,hc⟩ := certAlong _ _ (hu k)
  refine ⟨c,port k (k+1),e,t,hc,he,r,s,?_⟩
  intro a
  rw [ok _ (out a)]
  simp only [port,inj.eq_iff]

private def N3_1_4 : Fin 11 → List (Fin 11) := ![[],[],[6,7,8,9],[],[],[7,8,9,10],[2,8,9,10],[2,5,9,10],[2,5,6,10],[2,5,6,7],[5,6,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_1_4 : Plan 3 1 4 := by
  refine ⟨2, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_1_4 (f k)
  · have cover : ∀ b ∈ N3_1_4 2, ∀ c ∈ N3_1_4 b, c ≠ 2 →
        ∀ e ∈ N3_1_4 c, e ≠ 2 → e ≠ b →
        ∀ g ∈ N3_1_4 e, g ≠ 2 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_1_4 g, h ≠ 2 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_1_4 h, r ≠ 2 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        2 ∈ N3_1_4 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[6,8,5,10,7,9],[6,8,10,5,7,9],[6,8,10,5,9,7],[6,8,10,7,5,9],[6,9,5,7,10,8],[6,9,5,8,10,7],[6,9,7,5,10,8],[6,9,7,10,5,8],[6,10,7,9,5,8],[6,10,8,5,7,9],[6,10,8,5,9,7],[7,5,8,10,6,9],[7,5,9,6,10,8],[7,5,10,8,6,9],[7,9,5,8,10,6],[7,9,5,10,6,8],[7,9,5,10,8,6],[7,9,6,10,5,8],[7,10,5,8,6,9],[7,10,5,9,6,8],[7,10,6,8,5,9],[7,10,6,9,5,8],[7,10,8,5,9,6],[8,5,7,10,6,9],[8,5,9,6,10,7],[8,5,9,7,10,6],[8,5,10,6,9,7],[8,5,10,7,9,6],[8,6,9,5,10,7],[8,6,10,5,7,9],[8,6,10,5,9,7],[8,6,10,7,5,9],[8,10,5,7,9,6],[8,10,6,9,5,7],[8,10,7,5,9,6],[9,5,7,10,6,8],[9,5,7,10,8,6],[9,5,8,6,10,7],[9,6,8,5,10,7],[9,6,8,10,5,7],[9,6,10,7,5,8],[9,6,10,8,5,7],[9,7,5,8,10,6],[9,7,5,10,6,8],[9,7,5,10,8,6],[9,7,10,5,8,6]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_1_4 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![2,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,1,2,1,2,0,2,0,1,2],![0,0,0,0,0,0,1,1,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,1,0,2,0,2],![0,0,0,0,0,0,0,2,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,1,2,1,0,1],![0,1,2,0,0,2,2],![1,2,1,2,1,0,2,1,0,1,2],![0,0,0,0,0,2,1,0,2,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,0,1,2,1],![0,1,1,1,2,0,0],![1,2,1,2,1,2,0,2,1,0,2],![0,0,0,0,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,1,0,2,0,2],![0,0,0,0,0,0,0,2,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,2,1,2,0,2,1,2,0,1],![0,0,0,0,0,1,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![2,1,2,1,2,0,2,1,2,0,1],![0,0,0,0,0,1,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,2,1,2,0,1],![0,0,0,0,0,1,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,1,2,1,0,2,1,2,0,2],![0,0,0,0,0,2,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,1,2,1,0,2,1,2,0,2],![0,0,0,0,0,2,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,1,2,1,0,2,1,0,1,2],![0,0,0,0,0,2,1,0,2,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,2,1,0,2],![0,0,0,0,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,2,1,2,1,0,1,2,0,1],![0,0,0,0,0,0,2,2,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![2,1,2,1,2,0,2,1,2,0,1],![0,0,0,0,0,1,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,2,1,2,0,2,1,2,0,1],![0,0,0,0,0,1,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,0,2,1,0,2],![0,0,0,0,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,0,2,1,2,0,2],![0,0,0,0,0,2,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,1,2,1,0,2,1,2,0,2],![0,0,0,0,0,2,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,1,2,1,0,2,1,2,0,2],![0,0,0,0,0,2,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,0,2,1,0,2],![0,0,0,0,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,2,0,1,2,1],![0,0,0,0,0,1,1,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,0,1,2,1],![0,1,1,1,2,0,0],![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,0,2,0,2,1,2],![0,0,0,0,0,2,1,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,1,2,1,0,1],![0,1,2,0,0,2,2],![2,1,2,1,2,1,0,1,2,0,1],![0,0,0,0,0,0,2,2,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,1,2,1,0,2,0,2,1,2],![0,0,0,0,0,2,1,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,2,0,1,2,1],![0,0,0,0,0,1,1,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,1,2,1,0,2,0,2,1],![0,0,0,0,0,0,2,1,1,1,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 1 4 x → Off 3 1 4 y → x ≠ y → y ∉ N3_1_4 x →
        (x,y) ∈ ([(2,5),(2,10),(5,2),(5,6),(6,5),(6,7),(7,6),(7,8),(8,7),(8,9),(9,8),(9,10),(10,2),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![1,0,2,1,0,1,2,1,2,1,2],![0,2,1,0,2,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,0,2,1,2,1,2,1,0],![1,1,1,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,0,2,1,2,1,2,1],![0,1,2,0,1,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,1],![0,0,0,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,2,1,2],![0,0,0,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,0],![1,0,2,1,0,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_1_5 : Fin 11 → List (Fin 11) := ![[],[],[7,8,9],[],[7,8,9],[],[8,9,10],[2,4,9,10],[2,4,6,10],[2,4,6,7],[6,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_1_5 : Plan 3 1 5 := by
  refine ⟨2, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_1_5 (f k)
  · have cover : ∀ b ∈ N3_1_5 2, ∀ c ∈ N3_1_5 b, c ≠ 2 →
        ∀ e ∈ N3_1_5 c, e ≠ 2 → e ≠ b →
        ∀ g ∈ N3_1_5 e, g ≠ 2 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_1_5 g, h ≠ 2 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_1_5 h, r ≠ 2 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        2 ∈ N3_1_5 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[7,4,8,10,6,9],[7,4,9,6,10,8],[7,10,6,8,4,9],[7,10,6,9,4,8],[8,4,7,10,6,9],[8,4,9,6,10,7],[8,6,10,7,4,9],[8,10,6,9,4,7],[9,4,7,10,6,8],[9,4,8,6,10,7],[9,6,10,7,4,8],[9,6,10,8,4,7]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_1_5 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![2,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,0,2,0,1,2,0,2,1],![2,1,0,2,1,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![0,2,1,0,2,0,2,1,2,0,1],![2,1,0,2,1,1,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![0,1,2,0,1,0,2,1,0,1,2],![1,2,0,1,2,2,1,0,2,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![0,2,1,0,2,0,2,1,0,2,1],![2,1,0,2,1,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,2,1,0,2],![0,0,0,0,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,1,2,0,1,0,2,1,2,0,2],![1,2,0,1,2,2,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,1,2,0,2,1,2,0],![1,0,0,1,2,0,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,2,0,2,1,0,2,1,2,0],![1,0,0,1,1,0,2,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,2,0,1,2,1,0,1,2,0],![1,0,0,1,2,0,0,2,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 1 5 x → Off 3 1 5 y → x ≠ y → y ∉ N3_1_5 x →
        (x,y) ∈ ([(2,4),(2,6),(2,10),(4,2),(4,6),(4,10),(6,2),(6,4),(6,7),(7,6),(7,8),(8,7),(8,9),(9,8),(9,10),(10,2),(10,4),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,2,1,0,2,1,2,1,2,1],![0,1,1,0,2,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,0,1,2,1,2,1],![0,1,1,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,0],![2,0,1,2,0,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,0,2,1,2,1,2,1],![0,1,2,0,1,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,0,1,2,1,2,1],![2,1,0,2,1,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,1,2,1,0,2,1,2,1,2],![0,2,2,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,0,2,1,2,1,2],![1,2,0,1,2,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,0],![1,0,2,1,0,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,0],![1,0,0,1,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_1_6 : Fin 11 → List (Fin 11) := ![[],[],[4,8,9],[],[2,8,9],[7,8,9,10],[],[5,9,10],[2,4,5,10],[2,4,5,7],[5,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_1_6 : Plan 3 1 6 := by
  refine ⟨2, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_1_6 (f k)
  · have cover : ∀ b ∈ N3_1_6 2, ∀ c ∈ N3_1_6 b, c ≠ 2 →
        ∀ e ∈ N3_1_6 c, e ≠ 2 → e ≠ b →
        ∀ g ∈ N3_1_6 e, g ≠ 2 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_1_6 g, h ≠ 2 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_1_6 h, r ≠ 2 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        2 ∈ N3_1_6 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[4,8,5,10,7,9],[4,8,10,5,7,9],[4,8,10,7,5,9],[4,9,5,7,10,8],[4,9,7,5,10,8],[4,9,7,10,5,8],[8,5,10,7,9,4],[8,10,5,7,9,4],[8,10,7,5,9,4],[9,5,7,10,8,4],[9,7,5,10,8,4],[9,7,10,5,8,4]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_1_6 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![2,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,1,2,0,2,1,0,2,0,1,2],![1,2,0,1,1,0,2,1,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,1,0,2,0,2],![0,0,0,0,0,0,0,2,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,1,2,0,2,1,2,0,1,2],![0,0,0,0,1,1,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,1,2,1,0,2,0],![1,0,0,1,1,0,0,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,1,0,2,0,2,1,0,2,1],![2,1,0,2,1,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,0,2,1,2,1,0,2],![0,0,0,0,1,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,0,2,1,2,1,0,2],![0,0,0,0,1,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,1,2,0,2,1,0,2,1,0,2],![1,2,0,1,1,0,2,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,0,2,0,2,0,1,2,1],![2,1,0,2,1,1,1,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,0,2,0,2,0,1,2,1],![2,1,0,2,1,1,1,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 1 6 x → Off 3 1 6 y → x ≠ y → y ∉ N3_1_6 x →
        (x,y) ∈ ([(2,5),(2,7),(2,10),(4,5),(4,7),(4,10),(5,2),(5,4),(7,2),(7,4),(7,8),(8,7),(8,9),(9,8),(9,10),(10,2),(10,4),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![0,2,0,2,1,0,2,1,2,1,2],![1,1,1,1,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,0,1,2,1,2],![0,2,1,0,0,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,0],![2,0,1,2,0,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,1,2],![0,0,0,0,1,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,0,1,2,1,2],![1,2,0,1,1,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,0,1,2,0,1,2,1,2,1],![2,2,2,2,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,1],![0,0,0,0,2,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,1,2,0,2,1,2,1],![0,1,2,0,0,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,2,0,2,1,2,1],![2,1,0,2,2,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,0],![1,0,2,1,0,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,0],![1,0,0,1,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_2_5 : Fin 11 → List (Fin 11) := ![[],[7,8,9,10],[],[],[6,7,8,9],[],[4,8,9],[1,4,9,10],[1,4,6,10],[1,4,6,7],[1,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_2_5 : Plan 3 2 5 := by
  refine ⟨6, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_2_5 (f k)
  · have cover : ∀ b ∈ N3_2_5 6, ∀ c ∈ N3_2_5 b, c ≠ 6 →
        ∀ e ∈ N3_2_5 c, e ≠ 6 → e ≠ b →
        ∀ g ∈ N3_2_5 e, g ≠ 6 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_2_5 g, h ≠ 6 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_2_5 h, r ≠ 6 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        6 ∈ N3_2_5 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[4,7,9,1,10,8],[4,7,10,8,1,9],[4,8,1,10,7,9],[4,8,10,1,7,9],[4,8,10,7,1,9],[4,9,1,7,10,8],[4,9,7,1,10,8],[4,9,7,10,1,8],[8,1,10,7,4,9],[8,1,10,7,9,4],[8,4,7,10,1,9],[8,10,1,7,4,9],[8,10,1,7,9,4],[8,10,1,9,7,4],[8,10,7,1,9,4],[9,1,7,10,8,4],[9,1,8,10,7,4],[9,1,10,7,4,8],[9,4,7,1,10,8],[9,4,7,10,1,8],[9,7,1,10,8,4],[9,7,10,1,8,4]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_2_5 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![6,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![2,0,1,2,0,1,2,0,1,2,1],![0,1,2,0,1,2,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,1,0,2,0,2],![0,0,0,0,0,0,0,2,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,0,2,0,2,1,2,0,1,2],![1,1,1,1,1,1,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,1,2,1,0,2,0],![1,0,0,1,1,0,0,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,0,1,2,0,1,2,1,0,2,1],![0,1,2,0,1,2,0,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![2,0,1,2,0,1,2,1,2,0,1],![0,1,2,0,1,2,0,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,0,2,0,2,1,2,1,0,2],![1,1,1,1,1,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,0,2,0,2,1,2,0,1,2],![1,1,1,1,1,1,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,0,1,2,0,1,2,1,2,0,2],![0,2,2,0,1,2,0,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,0,2,0,2,1,2,1,0,2],![1,1,1,1,1,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,1,2,1,0,1],![0,1,2,0,0,2,2],![2,1,2,0,1,2,1,0,2,1,0],![1,0,0,1,2,0,0,2,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,1,2,1,2,0,2,0],![1,0,0,1,2,0,0,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,1,2,0,1,2,0,1,2,1],![0,1,2,0,1,2,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,2,0,1,2,1,0,2,1,0],![1,0,0,1,2,0,0,2,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,1,2,0,1,2,0,2,1,2],![0,2,2,0,1,2,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,1,2,0,1,2,0,1,2,1],![0,1,2,0,1,2,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 2 5 x → Off 3 2 5 y → x ≠ y → y ∉ N3_2_5 x →
        (x,y) ∈ ([(1,4),(1,6),(4,1),(4,10),(6,1),(6,7),(6,10),(7,6),(7,8),(8,7),(8,9),(9,8),(9,10),(10,4),(10,6),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,2,1,0,2,1,2,1,2,1],![0,1,1,0,2,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,0,1,2,1,2,1],![0,1,1,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,1,2,0,1,2,1,2,1,2],![0,2,2,0,1,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,0,2,1,2,1,2],![0,2,1,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,0,2,1,2,1,0],![1,0,2,1,0,2,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,0],![1,0,0,1,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,0,1,2,1,2,0],![1,0,2,1,0,2,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_2_6 : Fin 11 → List (Fin 11) := ![[],[8,9,10],[],[],[7,8,9],[7,8,9],[],[4,5,9,10],[1,4,5,10],[1,4,5,7],[1,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_2_6 : Plan 3 2 6 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_2_6 (f k)
  · have cover : ∀ b ∈ N3_2_6 1, ∀ c ∈ N3_2_6 b, c ≠ 1 →
        ∀ e ∈ N3_2_6 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N3_2_6 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_2_6 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_2_6 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N3_2_6 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[8,4,9,5,7,10],[8,5,9,4,7,10],[9,4,7,5,8,10],[9,4,8,5,7,10],[9,5,7,4,8,10],[9,5,8,4,7,10],[10,7,4,8,5,9],[10,7,4,9,5,8],[10,7,5,8,4,9],[10,7,5,9,4,8],[10,8,4,7,5,9],[10,8,5,7,4,9]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_2_6 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,0,1,2,0,2,0,2,1,0],![2,0,1,2,0,1,1,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,1,2,0,2,0,2,1,0],![2,0,1,2,0,1,1,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,1,2,0,2,0,2,1,0],![2,0,1,2,0,1,1,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,0,2,1,2,0,1,2],![0,0,0,0,1,1,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,1,2,0,1,2,1,0,1,2],![0,0,0,0,1,2,0,0,2,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,0,2,1,2,0,1,2],![0,0,0,0,1,1,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,1,2,0,1,2,0,2,1,2],![0,0,0,0,1,2,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,1,2,0,1,2,0,2,1,2],![0,0,0,0,1,2,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,0,2,1,2,0,2,1],![0,0,0,0,2,1,0,0,1,1,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 2 6 x → Off 3 2 6 y → x ≠ y → y ∉ N3_2_6 x →
        (x,y) ∈ ([(1,4),(1,5),(1,7),(4,1),(4,5),(4,10),(5,1),(5,4),(5,10),(7,1),(7,8),(8,7),(8,9),(9,8),(9,10),(10,4),(10,5),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![0,2,1,0,1,2,1,2,1,2,1],![2,1,0,2,2,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,1,0,1,2,1,2,1],![0,1,2,0,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,0,2,1,2,0,1,2,1,2],![1,1,1,1,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,1,2],![0,0,0,0,1,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,0,2,1,2,1,2],![0,2,1,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,1],![0,0,0,0,2,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,0,2,1,2,1,0],![2,0,1,2,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,0,1,2,1,0,2,1,2,1],![2,2,2,2,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,0],![1,0,0,1,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,0,1,2,1,2,0],![1,0,2,1,0,2,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_2_7 : Fin 11 → List (Fin 11) := ![[],[5,9,10],[],[],[6,8,9],[1,8,9,10],[4,8,9],[],[4,5,6],[1,4,5,6],[1,5]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_2_7 : Plan 3 2 7 := by
  refine ⟨10, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_2_7 (f k)
  · have cover : ∀ b ∈ N3_2_7 10, ∀ c ∈ N3_2_7 b, c ≠ 10 →
        ∀ e ∈ N3_2_7 c, e ≠ 10 → e ≠ b →
        ∀ g ∈ N3_2_7 e, g ≠ 10 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_2_7 g, h ≠ 10 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_2_7 h, r ≠ 10 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        10 ∈ N3_2_7 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[1,9,4,6,8,5],[1,9,6,4,8,5],[5,8,4,6,9,1],[5,8,6,4,9,1]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_2_7 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![10,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![2,1,2,1,0,2,1,2,0,2,1],![0,0,0,0,2,1,0,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![0,2,1,0,1,2,1,2,0,2,1],![2,1,0,2,2,0,0,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,0,2,1,2,0,2,0,1,2],![1,1,1,1,0,0,1,1,1,2,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 2 7 x → Off 3 2 7 y → x ≠ y → y ∉ N3_2_7 x →
        (x,y) ∈ ([(1,4),(1,6),(1,8),(4,1),(4,5),(4,10),(5,4),(5,6),(6,1),(6,5),(6,10),(8,1),(8,9),(8,10),(9,8),(9,10),(10,4),(10,6),(10,8),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![0,2,1,0,1,2,1,2,1,2,1],![2,1,0,2,2,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,1,0,2,1,2,1],![0,1,1,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,1,2,0,1,2,1],![0,1,1,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,1,2],![0,0,0,0,1,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,1],![0,0,0,0,2,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,1],![0,0,0,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,1,2,1,2,0,1,2,1,2],![0,2,2,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,2,1,2],![0,0,0,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,0,1,2,1,0],![1,0,2,1,0,0,1,2,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,0,2,1,2],![0,2,1,0,0,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,0,2,1,0],![1,0,2,1,0,0,0,2,1,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,0],![1,0,0,1,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,0,2,1,2,0],![2,0,1,2,0,0,2,1,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,0,1,2,0],![1,0,2,1,0,0,0,2,2,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_4_7 : Fin 11 → List (Fin 11) := ![[],[5,9,10],[5,6,8,9],[],[],[1,2,9,10],[2,8,9],[],[2,6],[1,2,5,6],[1,5]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_4_7 : Plan 3 4 7 := by
  refine ⟨8, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_4_7 (f k)
  · have cover : ∀ b ∈ N3_4_7 8, ∀ c ∈ N3_4_7 b, c ≠ 8 →
        ∀ e ∈ N3_4_7 c, e ≠ 8 → e ≠ b →
        ∀ g ∈ N3_4_7 e, g ≠ 8 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_4_7 g, h ≠ 8 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_4_7 h, r ≠ 8 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        8 ∈ N3_4_7 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[2,5,10,1,9,6],[6,9,1,10,5,2]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_4_7 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![8,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![0,1,2,0,2,1,0,2,1,0,2],![1,2,0,1,1,0,2,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![2,1,2,1,2,0,2,1,2,0,1],![0,0,0,0,0,1,1,0,0,1,2],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 4 7 x → Off 3 4 7 y → x ≠ y → y ∉ N3_4_7 x →
        (x,y) ∈ ([(1,2),(1,6),(1,8),(2,1),(2,10),(5,6),(5,8),(6,1),(6,5),(6,10),(8,1),(8,5),(8,9),(8,10),(9,8),(9,10),(10,2),(10,6),(10,8),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,0,2,1,2,1],![2,1,0,2,1,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,2,0,1,2,1],![2,1,0,2,1,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,0],![2,0,1,2,0,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,1],![0,0,0,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,0,1,2,1],![0,0,0,0,2,1,0,2,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,2,0,1,2,1,2],![1,2,0,1,2,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,2,1,2],![0,0,0,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,0,1,2,1,0],![1,0,0,1,2,0,1,2,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,0,2,1,2],![1,2,0,1,1,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,0,2,1,2],![0,0,0,0,1,2,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,0],![1,0,2,1,0,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,0,2,1,2,0],![1,0,0,1,1,0,2,1,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_4_8 : Fin 11 → List (Fin 11) := ![[],[5,6,9,10],[5,6,7,9],[],[],[1,2,10],[1,2,9,10],[2,9],[],[1,2,6,7],[1,5,6]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_4_8 : Plan 3 4 8 := by
  refine ⟨7, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_4_8 (f k)
  · have cover : ∀ b ∈ N3_4_8 7, ∀ c ∈ N3_4_8 b, c ≠ 7 →
        ∀ e ∈ N3_4_8 c, e ≠ 7 → e ≠ b →
        ∀ g ∈ N3_4_8 e, g ≠ 7 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_4_8 g, h ≠ 7 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_4_8 h, r ≠ 7 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        7 ∈ N3_4_8 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[2,5,1,10,6,9],[2,5,10,1,6,9],[2,5,10,6,1,9],[2,6,10,5,1,9],[9,1,5,10,6,2],[9,1,6,10,5,2],[9,6,1,10,5,2],[9,6,10,1,5,2]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_4_8 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![7,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,0,2,0,1,2,0,2,1],![2,1,0,2,1,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,0,1,2,0,2,0],![1,0,0,1,1,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,0,2,0,2,1,2,0,1,2],![1,1,1,1,1,1,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![0,2,0,2,1,0,2,1,2,1,2],![1,1,1,1,0,2,1,0,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,1,2,0,1,2,1,2,1],![0,1,1,0,0,1,2,0,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,0,2,1,0,2,1,2,1,0],![1,0,2,1,0,2,1,0,0,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,0,2,1,0,2,1,2,1,2],![1,1,1,1,0,2,1,0,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,0,1,2,0,2,1,2,1,0],![2,0,1,2,0,1,1,0,0,0,2],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 4 8 x → Off 3 4 8 y → x ≠ y → y ∉ N3_4_8 x →
        (x,y) ∈ ([(1,2),(1,7),(2,1),(2,10),(5,6),(5,7),(5,9),(6,5),(6,7),(7,1),(7,5),(7,6),(7,10),(9,5),(9,10),(10,2),(10,7),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,2,1,0,1,2,1],![2,1,0,2,2,0,0,2,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,0],![2,0,1,2,0,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,1],![0,0,0,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,2,1,0,2,1,2],![0,0,0,0,1,1,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,2,1,2,0,1,2],![0,0,0,0,1,1,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,2,1,2],![0,0,0,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,0,2,1,2],![1,2,0,1,1,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,0,2,1,2],![0,0,0,0,1,2,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,1,2,1,0,2,1],![0,0,0,0,2,2,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,0],![1,0,2,1,0,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,0,1,2,0],![1,0,0,1,2,0,0,2,2,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_4_9 : Fin 11 → List (Fin 11) := ![[],[5,6,7],[5,6,7,8],[],[],[1,2,7,8],[1,2,8,10],[1,2,5,10],[2,5,6],[],[6,7]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_4_9 : Plan 3 4 9 := by
  refine ⟨10, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_4_9 (f k)
  · have cover : ∀ b ∈ N3_4_9 10, ∀ c ∈ N3_4_9 b, c ≠ 10 →
        ∀ e ∈ N3_4_9 c, e ≠ 10 → e ≠ b →
        ∀ g ∈ N3_4_9 e, g ≠ 10 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_4_9 g, h ≠ 10 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_4_9 h, r ≠ 10 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        10 ∈ N3_4_9 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[6,1,5,8,2,7],[6,2,8,5,1,7],[6,8,2,5,1,7],[7,1,5,2,8,6],[7,1,5,8,2,6],[7,2,8,5,1,6]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_4_9 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![10,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,1,2,0,2,1,2,0,2,1],![0,1,2,0,1,1,0,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,2,1,2,0,2,1,2],![0,2,1,0,0,0,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,2,1,2,0,2,1,2],![0,2,1,0,0,0,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,0,2,0,2,1,0,2,1],![2,1,0,2,1,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,1,2,0,2,1,2,0,2,1],![0,1,2,0,1,1,0,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![0,2,1,0,2,0,1,2,0,2,1],![2,1,0,2,1,1,2,0,1,1,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 4 9 x → Off 3 4 9 y → x ≠ y → y ∉ N3_4_9 x →
        (x,y) ∈ ([(1,2),(1,8),(1,10),(2,1),(2,10),(5,6),(5,10),(6,5),(6,7),(7,6),(7,8),(8,1),(8,7),(8,10),(10,1),(10,2),(10,5),(10,8)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,2,1,0,2,1],![2,1,0,2,1,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,2,1,2,0,1],![2,1,0,2,1,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,0],![2,0,1,2,0,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,1],![0,0,0,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,0,1],![0,0,0,0,2,1,0,0,0,2,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,2,1,2],![0,0,0,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,2,1,2,0,1,2],![1,2,0,1,2,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,0,1,0],![1,0,0,1,2,0,0,0,1,2,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,0,2],![1,2,0,1,1,0,0,0,0,1,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,0],![1,0,2,1,0,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,0,2],![0,0,0,0,1,2,0,0,0,1,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,0,2,0],![1,0,0,1,1,0,0,0,2,1,1],by unfold admissible Off port; decide⟩

private def N3_5_8 : Fin 11 → List (Fin 11) := ![[],[6,7,9,10],[4,6,7,9],[],[2,6],[],[1,2,4,10],[1,2,9,10],[],[1,2,7],[1,6,7]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_5_8 : Plan 3 5 8 := by
  refine ⟨4, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_5_8 (f k)
  · have cover : ∀ b ∈ N3_5_8 4, ∀ c ∈ N3_5_8 b, c ≠ 4 →
        ∀ e ∈ N3_5_8 c, e ≠ 4 → e ≠ b →
        ∀ g ∈ N3_5_8 e, g ≠ 4 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_5_8 g, h ≠ 4 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_5_8 h, r ≠ 4 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        4 ∈ N3_5_8 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[2,7,9,1,10,6],[2,9,1,7,10,6],[2,9,7,1,10,6],[2,9,7,10,1,6],[6,1,10,7,9,2],[6,10,1,7,9,2],[6,10,1,9,7,2],[6,10,7,1,9,2]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_5_8 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![4,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,2,0,2,0,1],![0,0,0,0,0,1,1,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,0,1,2,0,1,2,0,2,0],![2,0,1,2,0,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,2,0,2,0,1],![0,0,0,0,0,1,1,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,0,2,1,2,0,1,2,0,2,1],![0,1,1,0,0,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,0,2,1,2,1,2,1,0,2],![1,1,1,1,0,0,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,0,2,1,2,1,2,1,0,2],![1,1,1,1,0,0,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,0,2,1,2,0,2,1,2,0],![1,0,2,1,0,0,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,0,2,1,0,2,1,0,2,0],![1,0,2,1,0,2,1,0,2,1,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 5 8 x → Off 3 5 8 y → x ≠ y → y ∉ N3_5_8 x →
        (x,y) ∈ ([(1,2),(1,4),(2,1),(2,10),(4,1),(4,7),(4,9),(4,10),(6,7),(6,9),(7,4),(7,6),(9,4),(9,6),(9,10),(10,2),(10,4),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,2,1,2,1,2,1],![2,1,0,2,2,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,0],![2,0,1,2,0,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,2,1,0,2,1,2],![0,0,0,0,1,1,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,2,1,2,0,1,2],![0,0,0,0,1,1,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,0,1,2],![0,0,0,0,0,2,1,0,2,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,1,2,0,1,2,1],![0,0,0,0,2,2,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,0,2,1],![0,0,0,0,2,1,0,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,0],![1,0,2,1,0,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,0],![1,0,0,1,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_5_9 : Fin 11 → List (Fin 11) := ![[],[6,7,8,10],[4,6,7,8],[],[2,6,7],[],[1,2,4],[1,2,4,10],[1,2,10],[],[1,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_5_9 : Plan 3 5 9 := by
  refine ⟨4, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_5_9 (f k)
  · have cover : ∀ b ∈ N3_5_9 4, ∀ c ∈ N3_5_9 b, c ≠ 4 →
        ∀ e ∈ N3_5_9 c, e ≠ 4 → e ≠ b →
        ∀ g ∈ N3_5_9 e, g ≠ 4 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_5_9 g, h ≠ 4 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_5_9 h, r ≠ 4 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        4 ∈ N3_5_9 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[2,6,1,8,10,7],[2,7,10,8,1,6],[2,8,10,7,1,6],[6,1,7,10,8,2],[6,1,8,10,7,2],[6,1,10,8,2,7],[6,2,8,1,10,7],[6,2,8,10,1,7],[7,1,10,8,2,6],[7,2,8,10,1,6],[7,10,1,8,2,6],[7,10,8,1,6,2]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_5_9 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![4,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![1,2,0,1,2,0,2,1,0,2,0],![2,0,1,2,0,1,1,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,0,2,1,2,1,0,2,1,2,1],![0,1,1,0,0,0,2,1,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,0,2,1,2,0,1,2,0,2,1],![0,1,1,0,0,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,1,2,1,2,0,1,2,1],![0,1,1,0,0,0,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,0,2,1,2,1,0,2,1,0],![1,0,2,1,0,0,0,2,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,0,2,1,2,1,0,1,2,0],![1,0,2,1,0,0,0,2,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,2,1,2,0,2,1,0],![2,0,1,2,0,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,2,1,2,0,2,1,2],![0,2,1,0,0,0,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,1,2,0,1,2,0,2,0],![2,0,1,2,0,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![2,0,2,1,2,0,2,1,0,2,1],![0,1,1,0,0,1,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,0,2,1,2,0,1,2,0,2,1],![0,1,1,0,0,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,0,1,2,1,0,1,2,0,1,2],![0,2,2,0,0,2,2,0,1,2,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 5 9 x → Off 3 5 9 y → x ≠ y → y ∉ N3_5_9 x →
        (x,y) ∈ ([(1,2),(1,4),(2,1),(2,10),(4,1),(4,8),(4,10),(6,7),(6,8),(6,10),(7,6),(7,8),(8,4),(8,6),(8,7),(10,2),(10,4),(10,6)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,2,1,2,1,2,1],![2,1,0,2,2,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,0],![2,0,1,2,0,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,0,1,2],![0,0,0,0,1,2,0,0,2,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,0,1],![0,0,0,0,0,1,1,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,0,2,1],![0,0,0,0,2,1,0,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,0],![1,0,2,1,0,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,0],![1,0,0,1,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,1,2,1,0,2],![0,0,0,0,0,2,2,0,0,2,1],by unfold admissible Off port; decide⟩

private def N3_5_10 : Fin 11 → List (Fin 11) := ![[],[6,7,8,9],[7,8,9],[],[7,8],[],[1,8,9],[1,2,4,9],[1,2,4,6],[1,2,6,7],[]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case3_5_10 : Plan 3 5 10 := by
  refine ⟨4, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N3_5_10 (f k)
  · have cover : ∀ b ∈ N3_5_10 4, ∀ c ∈ N3_5_10 b, c ≠ 4 →
        ∀ e ∈ N3_5_10 c, e ≠ 4 → e ≠ b →
        ∀ g ∈ N3_5_10 e, g ≠ 4 → g ≠ b → g ≠ c →
        ∀ h ∈ N3_5_10 g, h ≠ 4 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N3_5_10 h, r ≠ 4 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        4 ∈ N3_5_10 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[7,1,6,9,2,8],[7,2,9,1,6,8],[7,2,9,6,1,8],[8,1,6,9,2,7],[8,2,9,6,1,7],[8,6,1,9,2,7]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N3_5_10 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![4,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,1,2,0,2,1,0,2,0],![2,0,1,2,0,1,1,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,2,0,1,2,0,2,0],![2,0,1,2,0,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,0,2,1,2,0,2,1,2,0,2],![0,2,1,0,0,1,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,1,2,1,2,0,2,1,2,1],![0,1,2,0,0,0,1,1,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,0,2,1,2,0,2,1,2,0,2],![0,2,1,0,0,1,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,1,2,1,2,0,2,1,2,1],![0,1,2,0,0,0,1,1,0,0,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 3 5 10 x → Off 3 5 10 y → x ≠ y → y ∉ N3_5_10 x →
        (x,y) ∈ ([(1,2),(1,4),(2,1),(2,4),(2,6),(4,1),(4,2),(4,6),(4,9),(6,2),(6,4),(6,7),(7,6),(7,8),(8,7),(8,9),(9,4),(9,8)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,2,1,2,1,2,1],![2,1,0,2,2,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,0,2,1,2,1,2,0],![2,0,1,2,2,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,0,1,2,1,2,0],![2,0,1,2,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,0,2,1,2,1,2,0],![1,0,2,1,1,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,0,1,2,1,2,0],![1,0,0,1,1,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,2,1,2,1,0,2],![0,0,0,0,1,1,0,0,0,2,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,0,2,1,2,1,0],![1,0,2,1,0,2,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,0,2,1,2,1,0],![1,0,0,1,2,2,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,1,2,1,2,0,1],![0,0,0,0,2,2,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩

private def N4_1_5 : Fin 11 → List (Fin 11) := ![[],[],[7,8,9],[7,8,9],[],[],[8,9,10],[2,3,9,10],[2,3,6,10],[2,3,6,7],[6,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_1_5 : Plan 4 1 5 := by
  refine ⟨2, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_1_5 (f k)
  · have cover : ∀ b ∈ N4_1_5 2, ∀ c ∈ N4_1_5 b, c ≠ 2 →
        ∀ e ∈ N4_1_5 c, e ≠ 2 → e ≠ b →
        ∀ g ∈ N4_1_5 e, g ≠ 2 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_1_5 g, h ≠ 2 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_1_5 h, r ≠ 2 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        2 ∈ N4_1_5 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[7,3,8,10,6,9],[7,3,9,6,10,8],[7,10,6,8,3,9],[7,10,6,9,3,8],[8,3,7,10,6,9],[8,3,9,6,10,7],[8,6,10,7,3,9],[8,10,6,9,3,7],[9,3,7,10,6,8],[9,3,8,6,10,7],[9,6,10,7,3,8],[9,6,10,8,3,7]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_1_5 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![2,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,1,2,0,1,0,1,2,0,2,1],![2,2,0,1,2,2,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![0,1,2,0,1,0,2,1,2,0,1],![2,2,0,1,2,2,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![0,2,1,0,2,0,2,1,0,1,2],![1,1,0,2,1,1,1,0,2,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![0,1,2,0,1,0,2,1,0,2,1],![2,2,0,1,2,2,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,2,1,0,2],![0,0,0,0,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,0,2,0,2,1,2,0,2],![1,1,0,2,1,1,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,0,1,2,0,2,1,2,0],![2,0,0,2,2,0,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,2,0,2,1,0,2,1,2,0],![1,0,0,1,1,0,2,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,1,0,1,2,1,0,1,2,0],![2,0,0,2,2,0,0,2,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 1 5 x → Off 4 1 5 y → x ≠ y → y ∉ N4_1_5 x →
        (x,y) ∈ ([(2,3),(2,6),(2,10),(3,2),(3,6),(3,10),(6,2),(6,3),(6,7),(7,6),(7,8),(8,7),(8,9),(9,8),(9,10),(10,2),(10,3),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,0,1,2,1,2,1],![0,1,1,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,0,1,2,1,2,1,0],![2,2,1,0,2,2,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,0,1,2,1,2,1],![2,2,0,1,2,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,1,2,1,0,2,1,2,1,2],![0,2,2,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,0,2,1,2,1,2],![1,1,0,2,1,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,0,2,1,2,1,2,0],![1,1,2,0,1,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,2,1,2,0],![2,0,0,2,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_1_6 : Fin 11 → List (Fin 11) := ![[],[],[5,8,9,10],[8,9],[],[2,8,9,10],[],[9,10],[2,3,5,10],[2,3,5,7],[2,5,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_1_6 : Plan 4 1 6 := by
  refine ⟨3, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_1_6 (f k)
  · have cover : ∀ b ∈ N4_1_6 3, ∀ c ∈ N4_1_6 b, c ≠ 3 →
        ∀ e ∈ N4_1_6 c, e ≠ 3 → e ≠ b →
        ∀ g ∈ N4_1_6 e, g ≠ 3 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_1_6 g, h ≠ 3 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_1_6 h, r ≠ 3 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        3 ∈ N4_1_6 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[8,2,5,10,7,9],[8,5,2,10,7,9],[9,7,10,2,5,8],[9,7,10,5,2,8]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_1_6 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![3,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![0,2,1,2,0,2,0,2,1,0,2],![1,1,0,0,1,1,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,0,2,1,2,1,0,2,1,0,2],![0,2,1,0,0,0,2,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,0,2,1,0,1,0,2,1,2,0],![2,2,1,0,2,2,2,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,1,2,0,2,0,2,1,2,0],![1,1,2,0,1,1,1,1,0,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 1 6 x → Off 4 1 6 y → x ≠ y → y ∉ N4_1_6 x →
        (x,y) ∈ ([(2,3),(2,7),(3,2),(3,5),(3,7),(3,10),(5,3),(5,7),(7,2),(7,3),(7,5),(7,8),(8,7),(8,9),(9,8),(9,10),(10,3),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,0,1,2,1,2],![0,2,1,0,0,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,0,1,2,1,2,1],![2,2,0,1,2,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,0,1,2,1,2],![1,2,0,1,1,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,0,2,1,2,1,2],![1,1,0,2,1,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,2,0,1,2,1,2],![1,1,0,0,1,1,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,1,2,0,2,1,2,1],![0,1,2,0,0,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,2,0,2,1,2,1],![2,1,0,2,2,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,1,0,2,1,2,1],![2,2,0,0,2,2,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,2,1,2,0],![2,0,0,2,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_2_5 : Fin 11 → List (Fin 11) := ![[],[7,8,9],[],[7,8,9],[],[],[8,9,10],[1,3,9,10],[1,3,6,10],[1,3,6,7],[6,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_2_5 : Plan 4 2 5 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_2_5 (f k)
  · have cover : ∀ b ∈ N4_2_5 1, ∀ c ∈ N4_2_5 b, c ≠ 1 →
        ∀ e ∈ N4_2_5 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N4_2_5 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_2_5 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_2_5 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N4_2_5 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[7,3,8,10,6,9],[7,3,9,6,10,8],[7,10,6,8,3,9],[7,10,6,9,3,8],[8,3,7,10,6,9],[8,3,9,6,10,7],[8,6,10,7,3,9],[8,10,6,9,3,7],[9,3,7,10,6,8],[9,3,8,6,10,7],[9,6,10,7,3,8],[9,6,10,8,3,7]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_2_5 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,1,0,1,2,0,2,1],![0,0,2,1,0,2,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,0,2,1,0,2,1,2,0,1],![0,0,2,1,0,2,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,0,1,2,0,2,1,0,1,2],![0,0,1,2,0,1,1,0,2,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,0,2,1,0,2,1,0,2,1],![0,0,2,1,0,2,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,2,1,0,2],![0,0,0,0,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,2,0,2,1,2,0,2],![0,0,1,2,0,1,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,0,1,2,0,2,1,2,0],![2,0,0,2,2,0,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,2,0,2,1,0,2,1,2,0],![1,0,0,1,1,0,2,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,1,0,1,2,1,0,1,2,0],![2,0,0,2,2,0,0,2,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 2 5 x → Off 4 2 5 y → x ≠ y → y ∉ N4_2_5 x →
        (x,y) ∈ ([(1,3),(1,6),(1,10),(3,1),(3,6),(3,10),(6,1),(6,3),(6,7),(7,6),(7,8),(8,7),(8,9),(9,8),(9,10),(10,1),(10,3),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![0,2,1,0,2,1,2,1,2,1,2],![1,1,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,0,1,2,1,2,1],![0,1,1,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,0,1,2,1,2,1,0],![1,1,2,0,1,2,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,0,1,2,1,2,1],![0,0,2,1,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,0,2,1,2,1,2],![0,2,1,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,0,2,1,2,1,2],![0,0,1,2,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,0,2,1,2,1,2,0],![2,2,1,0,2,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,2,1,2,0],![2,0,0,2,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_2_6 : Fin 11 → List (Fin 11) := ![[],[7,8,9,10],[],[8,9],[],[7,8,9,10],[],[1,5,9,10],[1,3,5,10],[1,3,5,7],[1,5,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_2_6 : Plan 4 2 6 := by
  refine ⟨3, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_2_6 (f k)
  · have cover : ∀ b ∈ N4_2_6 3, ∀ c ∈ N4_2_6 b, c ≠ 3 →
        ∀ e ∈ N4_2_6 c, e ≠ 3 → e ≠ b →
        ∀ g ∈ N4_2_6 e, g ≠ 3 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_2_6 g, h ≠ 3 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_2_6 h, r ≠ 3 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        3 ∈ N4_2_6 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[8,1,7,10,5,9],[8,1,10,5,7,9],[8,1,10,7,5,9],[8,5,7,10,1,9],[8,5,10,1,7,9],[8,5,10,7,1,9],[8,10,1,7,5,9],[8,10,5,7,1,9],[9,1,7,5,10,8],[9,1,7,10,5,8],[9,1,10,7,5,8],[9,5,7,1,10,8],[9,5,7,10,1,8],[9,5,10,7,1,8],[9,7,1,10,5,8],[9,7,5,10,1,8]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_2_6 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![3,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,1,2,0,1,0,2,1,2,0],![1,1,2,0,1,2,2,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,0,1,2],![0,0,1,2,2,2,0],![2,0,1,2,0,1,0,1,2,1,0],![1,1,2,0,1,2,2,2,0,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,1,2,1,2,0,2],![1,1,0,0,1,2,0,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,0,2,1,0,2,0,2,1,2,0],![2,2,1,0,2,1,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,0,1,2],![0,0,1,2,2,2,0],![1,0,2,1,0,2,0,1,2,1,0],![2,2,1,0,2,1,1,2,0,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,2,0,2,1,2,0,2],![0,2,1,0,0,1,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,1,2,1,2,0,2],![1,1,0,0,1,2,0,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,2,0,2,1,2,0,2],![0,2,1,0,0,1,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,0,1,2],![0,0,1,2,2,2,0],![2,0,1,2,0,1,0,1,2,1,0],![1,1,2,0,1,2,2,2,0,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,1,2,0,2,1,2],![1,1,0,0,1,2,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,1,2,0,1,0,2,1,2,0],![1,1,2,0,1,2,2,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,0,1,2],![0,0,1,2,2,2,0],![1,0,2,1,0,2,0,1,2,1,0],![2,2,1,0,2,1,1,2,0,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,2,0,2,0,2,1,2],![0,2,1,0,0,1,1,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,0,2,1,0,2,0,2,1,2,0],![2,2,1,0,2,1,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,1,2,0,2,1,2],![1,1,0,0,1,2,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,2,0,2,0,2,1,2],![0,2,1,0,0,1,1,1,1,0,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 2 6 x → Off 4 2 6 y → x ≠ y → y ∉ N4_2_6 x →
        (x,y) ∈ ([(1,3),(1,5),(3,1),(3,5),(3,7),(3,10),(5,1),(5,3),(7,3),(7,8),(8,7),(8,9),(9,8),(9,10),(10,3),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![0,2,1,0,2,1,2,1,2,1,2],![1,1,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,1,0,1,2,1,2,1],![0,1,2,0,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,0,2,1,2,1,2],![0,0,1,1,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,2,0,1,2,1,2],![0,0,1,1,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,0,2,1,2,1,2],![0,2,1,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,0,2,1,2,1,2],![0,0,1,2,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,1,2,1,0,2,1,2,1],![0,0,2,2,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,2,1,2,0],![2,0,0,2,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_2_7 : Fin 11 → List (Fin 11) := ![[],[9,10],[],[5,6,9],[],[3,8,9,10],[3,8,9,10],[],[5,6,10],[1,3,5,6],[1,5,6,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_2_7 : Plan 4 2 7 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_2_7 (f k)
  · have cover : ∀ b ∈ N4_2_7 1, ∀ c ∈ N4_2_7 b, c ≠ 1 →
        ∀ e ∈ N4_2_7 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N4_2_7 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_2_7 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_2_7 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N4_2_7 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[9,3,5,8,6,10],[9,3,6,8,5,10],[9,5,3,6,8,10],[9,6,3,5,8,10],[10,5,8,6,3,9],[10,6,8,5,3,9],[10,8,5,3,6,9],[10,8,6,3,5,9]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_2_7 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,0,1,2,1,2,0],![1,0,0,1,1,1,2,0,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,0,2,1,0,2,0,2,1,2],![0,0,1,1,0,2,1,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,0,2,1,0,1,2,0],![1,0,2,1,1,1,0,2,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,0,2,0,2,1,0,2,1,0],![1,0,2,1,1,1,0,2,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,2,0,2,0,1,2],![0,0,1,1,0,0,1,1,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,0,1,2,0,2,0,2,1,2],![0,0,1,2,0,1,1,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,0,2,1,0,2,0,2,1,2],![0,0,1,1,0,2,1,1,1,0,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 2 7 x → Off 4 2 7 y → x ≠ y → y ∉ N4_2_7 x →
        (x,y) ∈ ([(1,3),(1,5),(1,6),(1,8),(3,1),(3,8),(3,10),(5,1),(5,6),(6,1),(6,5),(8,1),(8,3),(8,9),(9,8),(9,10),(10,3),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![0,2,1,0,2,1,2,1,2,1,2],![1,1,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,1,2,1,2,1,2],![1,1,0,0,1,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,1,0,2,1,2,1],![0,1,1,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,1,2,0,1,2,1],![0,1,1,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,0,1,2,1],![0,0,2,1,0,0,0,2,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,2,1,2,1,2,1],![2,2,0,0,2,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,1],![0,0,0,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,1,2,1,2,0,1,2,1,2],![0,2,2,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,2,1,2],![0,0,0,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,0,2,1,2],![0,2,1,0,0,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,0,2,1,2],![0,0,1,2,0,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,2,1,2,0],![2,0,0,2,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_3_6 : Fin 11 → List (Fin 11) := ![[],[8,9,10],[8,9,10],[],[],[7,8,9],[],[5,9,10],[1,2,5,10],[1,2,5,7],[1,2,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_3_6 : Plan 4 3 6 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_3_6 (f k)
  · have cover : ∀ b ∈ N4_3_6 1, ∀ c ∈ N4_3_6 b, c ≠ 1 →
        ∀ e ∈ N4_3_6 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N4_3_6 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_3_6 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_3_6 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N4_3_6 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[8,2,9,5,7,10],[8,2,10,7,5,9],[8,5,7,9,2,10],[8,5,7,10,2,9],[9,2,8,5,7,10],[9,2,10,7,5,8],[9,5,7,10,2,8],[9,7,5,8,2,10],[10,2,8,5,7,9],[10,2,9,7,5,8],[10,7,5,8,2,9],[10,7,5,9,2,8]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_3_6 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,2,1,2,0,1,2,0,2],![0,0,1,1,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,2,1,0,2,1,2,0,2],![0,0,1,1,0,2,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,0,2,1,2,0,2,1,0,1],![0,0,2,1,0,0,1,1,0,2,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,2,0,2,1,0,2],![0,0,1,1,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,0,2,0,2,1,0],![1,0,0,1,1,1,1,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,0,2,0,1,2,0],![1,0,0,1,1,1,1,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,0,2,0,2,0,2,1,2,0],![1,0,2,1,1,1,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,0,2,0,2,1,2,0],![1,0,2,1,1,1,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,0,1,2,0,1,0,2,1,2],![0,0,1,2,0,1,2,2,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,0,1,2,0,1,2,0,1,2],![0,0,1,2,0,1,2,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,1,2,0,1,2,0,1,2],![0,0,1,2,0,1,2,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,0,2,1,0,2,0,2,1,2],![0,0,1,1,0,2,1,1,1,0,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 3 6 x → Off 4 3 6 y → x ≠ y → y ∉ N4_3_6 x →
        (x,y) ∈ ([(1,2),(1,5),(1,7),(2,1),(2,5),(2,7),(5,1),(5,2),(5,10),(7,1),(7,2),(7,8),(8,7),(8,9),(9,8),(9,10),(10,5),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,1,2,1,2,1,2],![1,1,0,0,1,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,0,1,2,1,2],![1,1,0,2,1,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,0,2,1,2,1,2],![0,0,1,1,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,2,0,1,2,1,2],![0,0,1,1,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,0,2,1,2,1,2],![1,2,0,1,1,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,1,2,0,1,2,1,2,1],![0,0,2,2,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,0,2,1,2,1,0],![1,0,0,1,1,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,2,0,2,1,2,1],![2,2,0,1,2,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,0,2,1,2,1],![0,0,2,1,0,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,0,1,2,1,2,0],![2,0,0,2,2,2,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_3_7 : Fin 11 → List (Fin 11) := ![[],[9,10],[5,8,9,10],[],[],[2,8,9,10],[8,9],[],[2,5,6],[1,2,5,6],[1,2,5]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_3_7 : Plan 4 3 7 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_3_7 (f k)
  · have cover : ∀ b ∈ N4_3_7 1, ∀ c ∈ N4_3_7 b, c ≠ 1 →
        ∀ e ∈ N4_3_7 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N4_3_7 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_3_7 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_3_7 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N4_3_7 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[9,6,8,2,5,10],[9,6,8,5,2,10],[10,2,5,8,6,9],[10,5,2,8,6,9]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_3_7 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,1,0,2,1,0,2,1,0],![2,0,1,2,2,1,0,2,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,1,0,2,1,0,2,1,0],![2,0,1,2,2,1,0,2,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,0,1,2,0,1,0,2,1,2],![0,0,1,2,0,1,2,2,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,2,0,2,0,1,2],![0,0,1,1,0,0,1,1,1,2,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 3 7 x → Off 4 3 7 y → x ≠ y → y ∉ N4_3_7 x →
        (x,y) ∈ ([(1,2),(1,5),(1,6),(1,8),(2,1),(2,6),(5,1),(5,6),(6,1),(6,2),(6,5),(6,10),(8,1),(8,9),(8,10),(9,8),(9,10),(10,6),(10,8),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,1,2,1,2,1,2],![1,1,0,0,1,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,0,1,2,1,2],![1,1,0,2,1,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,2,1,0,1,2,1],![2,1,0,2,2,0,0,2,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,0,1,2,1,2],![0,0,1,2,0,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,2,1,2,1,2,1],![2,2,0,0,2,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,1],![0,0,0,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,2,0,2,1,2,1],![2,2,0,1,2,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,0,2,1,2,1],![0,0,2,1,0,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,2,1,2],![0,0,0,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,0,1,2,1,0],![2,0,0,2,2,0,1,2,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,0,2,1,2],![1,2,0,1,1,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,0,2,1,2,0],![1,0,0,1,1,0,2,1,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_3_8 : Fin 11 → List (Fin 11) := ![[],[6,10],[5,6,10],[],[],[2,7,9,10],[1,2,9,10],[5,9],[],[5,6,7],[1,2,5,6]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_3_8 : Plan 4 3 8 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_3_8 (f k)
  · have cover : ∀ b ∈ N4_3_8 1, ∀ c ∈ N4_3_8 b, c ≠ 1 →
        ∀ e ∈ N4_3_8 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N4_3_8 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_3_8 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_3_8 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N4_3_8 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[6,9,7,5,2,10],[10,2,5,7,9,6]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_3_8 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,0,2,0,1,2,0,2,1,0],![1,0,2,1,1,2,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,2,0,2,1,0,1,2],![0,0,1,2,0,1,1,0,2,2,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 3 8 x → Off 4 3 8 y → x ≠ y → y ∉ N4_3_8 x →
        (x,y) ∈ ([(1,2),(1,5),(1,7),(1,9),(2,1),(2,7),(2,9),(5,1),(5,6),(6,5),(6,7),(7,1),(7,2),(7,6),(7,10),(9,1),(9,2),(9,10),(10,7),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,1,2,1,2,1,2],![1,1,0,0,1,2,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,2,1,0,1,2,1],![2,1,0,2,2,0,0,2,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,2,1,0,1,2],![1,1,0,2,1,0,0,0,2,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,2,1,0,2,1,2],![0,0,1,1,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,2,1,2,0,1,2],![0,0,1,1,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,2,1,2,1,2,1],![2,2,0,0,2,1,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,1],![0,0,0,0,0,1,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,2,1,2],![0,0,0,0,0,2,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,0,2,1,2],![1,2,0,1,1,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,1,2,1,2,0,1,2,1],![0,0,2,2,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,2,1,2,0,2,1],![2,2,0,1,2,0,0,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,0,2,1],![0,0,2,1,0,0,0,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,0,1,2,0],![2,0,0,2,2,0,0,2,2,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_5_8 : Fin 11 → List (Fin 11) := ![[],[6,10],[6,7,9,10],[6,7,9],[],[],[1,2,3,10],[2,3,9,10],[],[2,3,7],[1,2,6,7]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_5_8 : Plan 4 5 8 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_5_8 (f k)
  · have cover : ∀ b ∈ N4_5_8 1, ∀ c ∈ N4_5_8 b, c ≠ 1 →
        ∀ e ∈ N4_5_8 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N4_5_8 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_5_8 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_5_8 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N4_5_8 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[6,2,9,3,7,10],[6,3,7,9,2,10],[6,3,9,2,7,10],[6,3,9,7,2,10],[10,2,7,9,3,6],[10,2,9,7,3,6],[10,7,2,9,3,6],[10,7,3,9,2,6]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_5_8 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![1,2,0,1,2,0,2,0,2,1,2],![0,0,1,2,0,1,1,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,0,1,2,0,1,2,0],![1,0,2,1,1,2,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,0,2,0,2,1,0],![1,0,0,1,1,1,1,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,0,2,1,2,0,2,0],![1,0,2,1,1,1,0,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,2,0,2,0,2,1,2],![0,0,1,2,0,1,1,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,0,2,1,0,2,1,0,1,2],![0,0,1,1,0,2,1,0,2,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,0,1,2,0,1,2,0,1,2],![0,0,1,2,0,1,2,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,1,2,0,2,1,2,1],![0,0,2,1,0,0,1,1,0,0,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 5 8 x → Off 4 5 8 y → x ≠ y → y ∉ N4_5_8 x →
        (x,y) ∈ ([(1,2),(1,3),(1,7),(1,9),(2,1),(2,3),(3,1),(3,2),(3,10),(6,7),(6,9),(7,1),(7,6),(9,1),(9,6),(9,10),(10,3),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,2,1,2,1,2],![1,1,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,2,1,0,2,1,2],![1,1,0,0,1,1,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,2,1,2,0,1,2],![1,1,0,0,1,1,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,2,1,0,1,2],![0,0,0,0,0,2,1,0,2,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,1,2,0,1,2,1],![2,2,0,0,2,2,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,2,1,2,0,2,1],![2,2,0,0,2,1,0,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,2,1,2,0],![2,0,0,2,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_5_9 : Fin 11 → List (Fin 11) := ![[],[6,7,10],[6,7,8,10],[6,7,8],[],[],[1,2,3],[1,2,3,10],[2,3,10],[],[1,2,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_5_9 : Plan 4 5 9 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_5_9 (f k)
  · have cover : ∀ b ∈ N4_5_9 1, ∀ c ∈ N4_5_9 b, c ≠ 1 →
        ∀ e ∈ N4_5_9 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N4_5_9 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_5_9 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_5_9 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N4_5_9 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[6,2,7,3,8,10],[6,2,8,3,7,10],[6,2,10,8,3,7],[6,3,7,2,8,10],[6,3,8,2,7,10],[6,3,8,2,10,7],[6,3,8,10,2,7],[7,2,6,3,8,10],[7,2,10,8,3,6],[7,3,6,2,8,10],[7,3,8,10,2,6],[7,10,2,8,3,6],[10,7,2,8,3,6],[10,7,3,8,2,6],[10,8,2,6,3,7],[10,8,2,7,3,6],[10,8,3,6,2,7],[10,8,3,7,2,6]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_5_9 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,1,0,1,2,1,0,1,2,0],![2,0,0,2,2,0,0,2,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,1,2,0],![1,0,0,1,1,0,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,0,2,1,2,1,0,2,1,2],![0,0,1,1,0,0,0,2,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,2,1,0],![1,0,0,1,1,0,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,0,2,0,2,1,2,0,2,0],![1,0,2,1,1,1,0,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,1,0,1,0,2,1,0,1,0],![2,0,0,2,2,2,1,0,2,2,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,0,1,2,0,2,0],![1,0,0,1,1,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,0,2,1,0,2,0],![1,0,0,1,1,1,1,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,0,2,0,2,1,2,0,2,0],![1,0,2,1,1,1,0,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,0,1,2,0,1,2],![0,0,1,1,0,2,2,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,0,1,2,0,1,2],![0,0,1,1,0,2,2,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,0,1,2,0,1,2],![0,0,1,1,0,2,2,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,2,0,1,2,1,2],![0,0,1,1,0,0,1,2,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,0,1,2,1,0,1,2,1,2],![0,0,1,2,0,0,2,2,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,2,0,1,2,1,2],![0,0,1,1,0,0,1,2,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,1,0,1,2,1],![0,1,2,2,2,0,0],![1,2,1,0,1,2,1,0,1,2,0],![2,0,0,2,2,0,0,2,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 5 9 x → Off 4 5 9 y → x ≠ y → y ∉ N4_5_9 x →
        (x,y) ∈ ([(1,2),(1,3),(1,8),(2,1),(2,3),(3,1),(3,2),(3,10),(6,7),(6,8),(6,10),(7,6),(7,8),(8,1),(8,6),(8,7),(10,3),(10,6)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,2,1,2,1,2],![1,1,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,1,2,1,0,1,2],![1,1,0,0,1,2,0,0,2,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,1,0],![1,0,0,1,1,0,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,0,2,1],![0,0,0,0,0,1,1,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,0,1],![0,0,0,0,0,1,1,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,2,1,2,0,2,1],![2,2,0,0,2,1,0,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,0,2,1],![0,0,0,0,0,1,2,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,2,1,2,0],![2,0,0,2,2,0,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,0,1,2,1,0,2],![0,0,0,0,0,2,2,0,0,2,1],by unfold admissible Off port; decide⟩

private def N4_5_10 : Fin 11 → List (Fin 11) := ![[],[6,7,8],[6,7,8,9],[7,8,9],[],[],[1,2,8,9],[1,2,3,9],[1,2,3,6],[2,3,6,7],[]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case4_5_10 : Plan 4 5 10 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N4_5_10 (f k)
  · have cover : ∀ b ∈ N4_5_10 1, ∀ c ∈ N4_5_10 b, c ≠ 1 →
        ∀ e ∈ N4_5_10 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N4_5_10 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N4_5_10 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N4_5_10 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N4_5_10 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[6,2,7,9,3,8],[6,2,8,3,9,7],[6,2,9,7,3,8],[6,8,2,9,3,7],[6,8,3,9,2,7],[6,9,2,7,3,8],[6,9,2,8,3,7],[6,9,3,7,2,8],[6,9,3,8,2,7],[7,2,6,9,3,8],[7,2,8,3,9,6],[7,2,9,3,8,6],[7,3,8,2,9,6],[7,3,9,2,6,8],[7,3,9,2,8,6],[7,3,9,6,2,8],[7,9,3,8,2,6],[8,2,6,9,3,7],[8,2,7,3,9,6],[8,3,7,2,9,6],[8,3,7,9,2,6],[8,3,9,6,2,7],[8,3,9,7,2,6],[8,6,2,9,3,7]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N4_5_10 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,2,1,2,0,2,1,2],![0,0,1,2,0,0,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,0,2,1,2,1,2,0,1,2],![0,0,1,1,0,0,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,0,2,1,2,0,2,0],![2,0,1,2,2,1,0,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,2,1,2,0,2,1,2],![0,0,1,2,0,0,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,0,1,2,0,2,1,0],![1,0,2,1,1,2,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,0,1,0,2,1,0,1,2,0],![2,0,1,2,2,1,0,2,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,2,1,0,2,1,2],![0,0,1,1,0,0,0,2,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,1,0,2,1,2,1,0,1,2,1],![0,0,2,1,0,0,0,2,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,1,2,1,0,2,1,2],![0,0,1,1,0,0,0,2,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,0,2,1,0,2,0],![1,0,0,1,1,1,1,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,0,1,2,0,2,0],![1,0,0,1,1,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,0,1,2,0,2,0],![1,0,0,1,1,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,2,0,2,1,2,1,2,0,1,2],![0,0,1,1,0,0,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,0,1,2,0,2,0],![1,0,0,1,1,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,0,2,1,0,2,0],![1,0,0,1,1,1,1,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,1,2,1,2,0,2,1],![0,0,2,1,0,0,0,0,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,1,0,2,1,2,0,1],![0,0,2,1,0,2,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,0,2,0,2,1,2,0],![2,0,1,2,2,1,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![1,2,0,1,0,2,1,2,0,2,0],![2,0,1,2,2,1,0,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,0,1,2,0,2,0],![1,0,0,1,1,1,2,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,1,2,0,2,1,2,1],![0,0,2,1,0,0,1,1,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,1,0,2,1,0,2,1,2,0,1],![0,0,2,1,0,2,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,0,2,1,0,2,1,2,0,1],![0,0,2,1,0,2,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,0,2,0,2,1,2,0],![2,0,1,2,2,1,1,1,0,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 4 5 10 x → Off 4 5 10 y → x ≠ y → y ∉ N4_5_10 x →
        (x,y) ∈ ([(1,2),(1,3),(1,9),(2,1),(2,3),(3,1),(3,2),(3,6),(6,3),(6,7),(7,6),(7,8),(8,7),(8,9),(9,1),(9,8)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,1,2,1,2,1,2],![1,1,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,2,1,2,1,0,2],![1,1,0,0,1,1,0,0,0,2,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,1,2,1,2,1,2],![1,2,0,1,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,0,1,2,1,2,0],![1,0,0,1,1,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,0,2,1,2,1,0],![2,0,0,2,2,2,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,1,2,1,2,0,1],![2,2,0,0,2,2,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩

private def N5_1_4 : Fin 11 → List (Fin 11) := ![[],[],[6,7,8,9],[7,8,9,10],[],[],[2,8,9],[2,3,9,10],[2,3,6,10],[2,3,6,7],[3,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_1_4 : Plan 5 1 4 := by
  refine ⟨6, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_1_4 (f k)
  · have cover : ∀ b ∈ N5_1_4 6, ∀ c ∈ N5_1_4 b, c ≠ 6 →
        ∀ e ∈ N5_1_4 c, e ≠ 6 → e ≠ b →
        ∀ g ∈ N5_1_4 e, g ≠ 6 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_1_4 g, h ≠ 6 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_1_4 h, r ≠ 6 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        6 ∈ N5_1_4 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[2,7,9,3,10,8],[2,7,10,8,3,9],[2,8,3,10,7,9],[2,8,10,3,7,9],[2,8,10,7,3,9],[2,9,3,7,10,8],[2,9,7,3,10,8],[2,9,7,10,3,8],[8,2,7,10,3,9],[8,3,10,7,2,9],[8,3,10,7,9,2],[8,10,3,7,2,9],[8,10,3,7,9,2],[8,10,3,9,7,2],[8,10,7,3,9,2],[9,2,7,3,10,8],[9,2,7,10,3,8],[9,3,7,10,8,2],[9,3,8,10,7,2],[9,3,10,7,2,8],[9,7,3,10,8,2],[9,7,10,3,8,2]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_1_4 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![6,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![2,0,2,0,2,1,2,0,1,2,1],![0,1,1,1,1,0,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![1,0,2,1,0,1,2,0,2,1,0],![2,2,1,0,2,2,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,1,0,2,0,2],![0,0,0,0,0,0,0,2,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,0,2,1,2,1,2,0,1,2],![0,0,1,1,0,0,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,0,2,1,0,1,2,1,0,2,0],![2,2,1,0,2,2,0,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,0,2,0,2,1,2,1,0,2,1],![0,1,1,1,1,0,0,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,0,2,1,2,1,2,0,1,2],![0,0,1,1,0,0,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![2,0,2,0,2,1,2,1,2,0,1],![0,1,1,1,1,0,0,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,2,1,2,1,2,1,0,2],![0,0,1,1,0,0,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,0,1,2,1,2,1,2,0,2],![0,0,1,2,0,0,0,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,2,1,2,1,2,1,0,2],![0,0,1,1,0,0,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,1,2,1,0,1],![0,1,2,0,0,2,2],![2,0,1,2,0,2,1,0,2,1,0],![1,1,2,0,1,1,0,2,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,0,1,2,0,2,1,2,0,2,0],![1,1,2,0,1,1,0,0,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,0,1,2,0,2,1,0],![2,2,1,0,2,2,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,1,2,1,2,0,2,1,2],![0,0,1,2,0,0,0,1,1,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,0,2,1,2,0,1,2,1],![0,1,1,1,1,0,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![2,0,1,2,0,2,1,0,2,1,0],![1,1,2,0,1,1,0,2,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,0,2,1,0,1,2,0,1,2,0],![2,2,1,0,2,2,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,0,2,1,2,0,1,2,1],![0,1,1,1,1,0,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,0,1,2,0,1,2,0],![2,2,1,0,2,2,0,1,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 1 4 x → Off 5 1 4 y → x ≠ y → y ∉ N5_1_4 x →
        (x,y) ∈ ([(2,3),(2,10),(3,2),(3,6),(6,3),(6,7),(6,10),(7,6),(7,8),(8,7),(8,9),(9,8),(9,10),(10,2),(10,6),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,0,1,2,1,2,1,0],![2,2,1,0,2,2,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,1,0,1,2,1,2,1],![2,2,0,1,2,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,2,0,2,1,2,1,2],![1,1,0,2,1,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,1,0],![1,0,0,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,0,2,1,2,1,2,0],![1,1,2,0,1,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,0],![1,0,0,0,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_1_6 : Fin 11 → List (Fin 11) := ![[],[],[4,8,9],[7,8,9,10],[2,8,9],[],[],[3,9,10],[2,3,4,10],[2,3,4,7],[3,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_1_6 : Plan 5 1 6 := by
  refine ⟨2, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_1_6 (f k)
  · have cover : ∀ b ∈ N5_1_6 2, ∀ c ∈ N5_1_6 b, c ≠ 2 →
        ∀ e ∈ N5_1_6 c, e ≠ 2 → e ≠ b →
        ∀ g ∈ N5_1_6 e, g ≠ 2 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_1_6 g, h ≠ 2 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_1_6 h, r ≠ 2 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        2 ∈ N5_1_6 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[4,8,3,10,7,9],[4,8,10,3,7,9],[4,8,10,7,3,9],[4,9,3,7,10,8],[4,9,7,3,10,8],[4,9,7,10,3,8],[8,3,10,7,9,4],[8,10,3,7,9,4],[8,10,7,3,9,4],[9,3,7,10,8,4],[9,7,3,10,8,4],[9,7,10,3,8,4]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_1_6 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![2,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,1,2,0,2,0,2,0,1,2],![1,1,0,0,1,1,1,1,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,1,0,2,0,2],![0,0,0,0,0,0,0,2,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,1,2,0,2,0,1,2,0,1,2],![1,2,0,1,1,1,2,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,1,2,0,1,2,1,0,2,0],![2,0,0,0,1,2,0,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,1,2,1,0,2,1],![0,0,0,1,1,0,0,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,1,2,0,2,0,1,2,1,0,2],![1,2,0,1,1,1,2,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,1,2,0,2,0,1,2,1,0,2],![1,2,0,1,1,1,2,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,2,0,2,1,0,2],![1,1,0,0,1,1,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,1,2,1],![0,0,0,1,1,0,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,1,2,0,1,2,1],![0,0,0,1,1,0,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,0,1,2,0,1,2,0],![2,0,0,0,1,2,0,1,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 1 6 x → Off 5 1 6 y → x ≠ y → y ∉ N5_1_6 x →
        (x,y) ∈ ([(2,3),(2,7),(2,10),(3,2),(3,4),(4,3),(4,7),(4,10),(7,2),(7,4),(7,8),(8,7),(8,9),(9,8),(9,10),(10,2),(10,4),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,0,1,2,1,2],![0,2,1,0,0,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,0,2,1,2,1,0],![1,1,1,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,1],![0,0,0,1,2,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,2,1,2,1,2,1,2],![0,0,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,2,0,1,2,1,2],![1,1,0,0,1,1,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,1,0],![2,0,0,0,1,2,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,1,2,1,2,0,2,1,2,1],![0,1,2,0,0,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,1,0,2,1,2,1],![2,2,0,0,2,2,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,1,2,1,0,1,2,1,2,0],![2,2,2,0,0,2,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,0],![1,0,0,0,2,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_2_6 : Fin 11 → List (Fin 11) := ![[],[4,7,8,9],[],[8,9],[1,7,8,9],[],[],[1,4,9,10],[1,3,4,10],[1,3,4,7],[7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_2_6 : Plan 5 2 6 := by
  refine ⟨3, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_2_6 (f k)
  · have cover : ∀ b ∈ N5_2_6 3, ∀ c ∈ N5_2_6 b, c ≠ 3 →
        ∀ e ∈ N5_2_6 c, e ≠ 3 → e ≠ b →
        ∀ g ∈ N5_2_6 e, g ≠ 3 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_2_6 g, h ≠ 3 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_2_6 h, r ≠ 3 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        3 ∈ N5_2_6 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[8,10,7,1,4,9],[8,10,7,4,1,9],[9,1,4,7,10,8],[9,4,1,7,10,8]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_2_6 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![3,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,2,1,0,2,0,2,1,2,0],![1,1,1,0,2,1,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![1,0,1,2,0,1,0,2,1,2,0],![2,2,2,0,1,2,2,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,1,2,0,1,2,0,1,2,0],![2,0,0,0,1,2,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,0,2,1,2,0,2,0,1,2,0],![1,1,1,0,0,1,1,1,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 2 6 x → Off 5 2 6 y → x ≠ y → y ∉ N5_2_6 x →
        (x,y) ∈ ([(1,3),(1,10),(3,1),(3,4),(3,7),(3,10),(4,3),(4,10),(7,3),(7,8),(8,7),(8,9),(9,8),(9,10),(10,1),(10,3),(10,4),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![0,2,0,1,2,0,2,1,2,1,2],![1,1,1,2,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,0,2,1,2,1,0],![1,1,1,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,0,2,1,0,1,2,1,2,1],![2,2,2,1,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,1],![0,0,0,1,2,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,2,0,1,2,1,2],![0,0,1,1,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,0,2,1,2,1,0],![2,0,1,1,0,2,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,2,1,2,1,2,1,2],![0,0,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,1,0],![2,0,0,0,1,2,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,1,2,1,0,2,1,2,1],![0,0,2,2,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,1,2,1,0,1,2,1,2,0],![2,2,2,0,0,2,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,1,2,0,1,2,1,2,0],![1,0,2,2,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,0],![1,0,0,0,2,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_2_7 : Fin 11 → List (Fin 11) := ![[],[3,4,9,10],[],[1,6,9,10],[1,6,8,9],[],[3,4,8,9],[],[4,6,10],[1,3,4,6],[1,3,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_2_7 : Plan 5 2 7 := by
  refine ⟨8, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_2_7 (f k)
  · have cover : ∀ b ∈ N5_2_7 8, ∀ c ∈ N5_2_7 b, c ≠ 8 →
        ∀ e ∈ N5_2_7 c, e ≠ 8 → e ≠ b →
        ∀ g ∈ N5_2_7 e, g ≠ 8 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_2_7 g, h ≠ 8 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_2_7 h, r ≠ 8 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        8 ∈ N5_2_7 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[4,1,9,6,3,10],[4,1,10,3,9,6],[4,6,3,9,1,10],[4,6,9,1,3,10],[4,6,9,3,1,10],[4,9,1,10,3,6],[4,9,6,3,1,10],[6,3,9,4,1,10],[6,3,10,1,9,4],[6,4,1,9,3,10],[6,4,9,1,3,10],[6,4,9,3,1,10],[6,9,3,10,1,4],[6,9,4,1,3,10],[10,1,3,6,9,4],[10,1,3,9,4,6],[10,1,3,9,6,4],[10,1,4,9,3,6],[10,1,9,3,6,4],[10,3,1,4,9,6],[10,3,1,9,4,6],[10,3,1,9,6,4],[10,3,6,9,1,4],[10,3,9,1,4,6]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_2_7 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![8,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,0,2,1,2,0,1,2,0,1],![0,0,2,1,0,0,1,2,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,0,1,2,1,0,2,1,0,2],![0,0,1,2,0,0,2,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,0,1,2,0,2,0,1,2,1,0],![1,1,2,0,1,1,1,2,0,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,0,2,1,2,0,2,1,0,2],![0,0,1,1,0,0,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,1,2,1,2,0,1,2,0,2],![0,2,2,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![2,1,2,0,2,1,2,1,2,0,1],![0,0,0,1,1,0,0,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,1,2,1,2,0,1,2,0,2],![0,2,2,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![0,2,1,2,0,1,2,1,2,0,1],![2,1,0,0,1,2,0,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![0,1,2,1,0,2,1,2,1,0,2],![1,2,0,0,2,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,0,2,1,2,1,0],![1,0,0,1,1,1,1,0,0,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,0,2,1,2,1,2,0,2],![0,0,0,2,1,0,0,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![0,2,1,2,0,2,1,2,1,0,2],![1,1,0,0,1,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![2,0,1,2,1,2,0,1,2,0,1],![0,1,2,0,0,0,1,2,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,0,2,1,2,1,2,0,2],![0,0,0,2,1,0,0,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,1,2,1,0,1],![0,1,2,0,0,2,2],![0,1,2,1,0,2,1,2,1,0,2],![1,2,0,0,2,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,0,1,2,0,2,1,2,1],![0,1,1,1,2,0,1,1,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,0,2,1,0,2,1,2,1],![0,1,1,1,1,0,2,1,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,0,2,0,2,1,2,1,2],![1,1,0,2,1,1,1,0,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,0,2,1,0,2,0,2,1,2,0],![1,1,1,0,2,1,1,1,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,1,2,1,0,1],![0,1,2,0,0,2,2],![1,2,0,1,2,1,0,2,1,0,2],![0,0,1,2,0,0,2,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,0,1,2,0,2,1,2,1],![0,1,1,1,2,0,1,1,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,0,2,1,0,2,1,2,1],![0,1,1,1,1,0,2,1,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,1,2,0,2,0,2,1,2,1,2],![1,2,0,1,1,1,1,0,0,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,0,1,2,1,2,0],![1,0,0,1,1,1,2,0,0,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 2 7 x → Off 5 2 7 y → x ≠ y → y ∉ N5_2_7 x →
        (x,y) ∈ ([(1,6),(1,8),(3,4),(3,8),(4,3),(4,10),(6,1),(6,10),(8,1),(8,3),(8,9),(9,8),(9,10),(10,4),(10,6),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,2,1,2,1,0,2,1,2,1],![0,1,1,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,0,2,1,2,1,2,0,1,2,1],![0,1,1,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,1,2,1],![0,0,0,1,2,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,0,1,2,1],![0,0,2,1,0,0,0,2,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,2,1,2,1,2,1,2],![0,0,0,2,1,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,1,0],![2,0,0,0,1,2,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,1,2,1,2,0,1,2,1,2],![0,2,2,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,1,0],![1,0,0,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,0,2,1,2],![0,2,1,0,0,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,0,2,1,2],![0,0,1,2,0,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,0],![1,0,0,0,2,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,0],![1,0,0,0,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_3_6 : Fin 11 → List (Fin 11) := ![[],[7,8,9,10],[4,8,9],[],[2,8,9],[],[],[1,9,10],[1,2,4,10],[1,2,4,7],[1,7,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_3_6 : Plan 5 3 6 := by
  refine ⟨2, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_3_6 (f k)
  · have cover : ∀ b ∈ N5_3_6 2, ∀ c ∈ N5_3_6 b, c ≠ 2 →
        ∀ e ∈ N5_3_6 c, e ≠ 2 → e ≠ b →
        ∀ g ∈ N5_3_6 e, g ≠ 2 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_3_6 g, h ≠ 2 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_3_6 h, r ≠ 2 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        2 ∈ N5_3_6 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[4,8,1,10,7,9],[4,8,10,1,7,9],[4,8,10,7,1,9],[4,9,1,7,10,8],[4,9,7,1,10,8],[4,9,7,10,1,8],[8,1,10,7,9,4],[8,10,1,7,9,4],[8,10,7,1,9,4],[9,1,7,10,8,4],[9,7,1,10,8,4],[9,7,10,1,8,4]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_3_6 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![2,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,1,0,2,1,0,2,0,1,2],![0,0,0,2,1,0,2,1,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,1,0,2,0,2],![0,0,0,0,0,0,0,2,1,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,1,2,0,2,1,2,0,1,2],![1,1,0,0,1,1,0,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,0,2,1,0,2,0],![1,0,0,1,1,1,1,0,2,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,1,2,0,2,0,1],![0,0,0,0,0,0,0,1,1,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,1,2,0,1,2,1,0,2,1],![2,1,0,0,1,2,0,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,2,1,2,1,0,2],![1,1,0,0,1,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,2,1,2,1,0,2],![1,1,0,0,1,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,0,2,1,0,2,1,0,2],![0,0,0,2,1,0,2,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,1,2,0,1,2,1],![2,1,0,0,1,2,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,1,2,0,1,2,1],![2,1,0,0,1,2,0,1,2,0,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,0,2,0,2,0,1,2,0],![1,0,0,1,1,1,1,1,2,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 3 6 x → Off 5 3 6 y → x ≠ y → y ∉ N5_3_6 x →
        (x,y) ∈ ([(1,2),(1,4),(2,1),(2,7),(2,10),(4,1),(4,7),(4,10),(7,2),(7,4),(7,8),(8,7),(8,9),(9,8),(9,10),(10,2),(10,4),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,0,1,0,1,2,1,2,1],![2,1,0,2,2,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,2,0,1,2,1,2],![0,0,1,1,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,0,2,1,2,1,0],![2,0,1,1,0,2,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,0,2,0,2,1,2,1,2],![1,2,0,1,1,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,2,1,0,1,2,1,2],![0,0,0,2,1,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,0,2,1,2,1,0],![1,0,0,1,1,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,0,2,1,2,1],![0,0,2,1,0,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,0,2,1,2,1],![0,0,0,1,2,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,1,2,0,1,2,1,2,0],![1,0,2,2,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,0],![1,0,0,0,2,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_3_7 : Fin 11 → List (Fin 11) := ![[],[4,8,9,10],[4,8,9,10],[],[1,2,9],[],[8,9],[],[1,2,6,10],[1,2,4,6],[1,2,8]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_3_7 : Plan 5 3 7 := by
  refine ⟨6, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_3_7 (f k)
  · have cover : ∀ b ∈ N5_3_7 6, ∀ c ∈ N5_3_7 b, c ≠ 6 →
        ∀ e ∈ N5_3_7 c, e ≠ 6 → e ≠ b →
        ∀ g ∈ N5_3_7 e, g ≠ 6 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_3_7 g, h ≠ 6 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_3_7 h, r ≠ 6 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        6 ∈ N5_3_7 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[8,1,10,2,4,9],[8,2,10,1,4,9],[8,10,1,4,2,9],[8,10,2,4,1,9],[9,1,4,2,10,8],[9,2,4,1,10,8],[9,4,1,10,2,8],[9,4,2,10,1,8]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_3_7 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![6,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,2,1,0,2,1,2,1,2,0],![1,1,1,0,2,1,0,0,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![0,2,1,2,0,2,1,2,1,0,2],![1,1,0,0,1,1,0,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,1,2,0,2,1,2,1,2,0],![1,1,2,0,1,1,0,0,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,1,2,1,2,1,2,0,2],![0,2,1,0,0,0,0,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![1,2,0,2,0,1,2,0,1,2,0],![2,0,1,1,1,2,0,1,2,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,2,0,1,2,0,2,1,0],![2,0,1,1,1,2,0,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,0,1,2],![0,0,1,1,1,2,0],![2,0,1,2,0,2,1,2,1,2,0],![1,1,2,0,1,1,0,0,0,0,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,0,2,0,2,1,2,0,2,1,2],![0,2,1,1,1,0,0,1,1,0,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 3 7 x → Off 5 3 7 y → x ≠ y → y ∉ N5_3_7 x →
        (x,y) ∈ ([(1,2),(1,6),(2,1),(2,6),(4,6),(4,8),(4,10),(6,1),(6,2),(6,4),(6,10),(8,4),(8,9),(9,8),(9,10),(10,4),(10,6),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,1,0,1,2,1,2,1],![2,1,0,0,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,0,1,2,1,2],![0,0,1,2,0,0,2,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,0,2,1,2,1],![0,0,0,1,1,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,0,1,2,1],![0,0,0,1,1,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,1,0],![2,0,0,0,1,2,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,2,0,2,1,2,1,2],![1,2,0,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,0,2,1,2,1],![0,0,2,1,0,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,0,2,1,2,1],![0,0,0,1,2,0,1,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,1,0],![1,0,0,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,0,2,1,2],![0,0,0,2,2,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,0],![1,0,0,0,2,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,0],![1,0,0,0,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_3_8 : Fin 11 → List (Fin 11) := ![[],[4,7,9,10],[4,6,10],[],[1,2,6,7],[],[2,4,9],[1,4,9,10],[],[1,6,7],[1,2,7]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_3_8 : Plan 5 3 8 := by
  refine ⟨2, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_3_8 (f k)
  · have cover : ∀ b ∈ N5_3_8 2, ∀ c ∈ N5_3_8 b, c ≠ 2 →
        ∀ e ∈ N5_3_8 c, e ≠ 2 → e ≠ b →
        ∀ g ∈ N5_3_8 e, g ≠ 2 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_3_8 g, h ≠ 2 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_3_8 h, r ≠ 2 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        2 ∈ N5_3_8 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[4,1,10,7,9,6],[4,6,9,1,7,10],[4,6,9,7,1,10],[4,7,10,1,9,6],[6,4,1,9,7,10],[6,4,7,9,1,10],[6,9,1,4,7,10],[6,9,1,10,7,4],[6,9,7,4,1,10],[6,9,7,10,1,4],[10,1,4,7,9,6],[10,1,7,9,6,4],[10,1,9,7,4,6],[10,7,1,9,6,4],[10,7,4,1,9,6],[10,7,9,1,4,6]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_3_8 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![2,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![0,2,1,2,1,0,2,1,2,0,1],![2,1,0,0,0,2,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,1,2,1,2,0,1,2,0,2],![0,0,0,0,0,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,1,2,1,2,0,2,1,2,0,2],![1,2,0,0,0,1,1,0,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![0,1,2,1,2,0,1,2,1,0,2],![1,2,0,0,0,1,2,0,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,2,0,2,0,2,1,0],![1,0,0,1,1,1,1,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![0,2,1,0,2,0,2,1,0,1,2],![1,1,0,2,1,1,1,0,2,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,0,2,1],![0,1,1,0,2,1,0],![2,1,2,0,1,2,0,2,0,2,1],![0,0,0,1,2,0,1,1,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![2,1,2,0,1,2,0,2,0,2,1],![0,0,0,1,2,0,1,1,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,1,2,1,0,2,1,2,0,1],![2,1,0,0,0,2,1,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![0,2,1,0,1,0,2,1,0,2,1],![2,1,0,2,2,2,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,0,2,0,2,1],![0,0,0,1,1,0,2,1,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,1,2,0,2,0,2,1],![0,0,0,1,2,0,1,1,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![2,1,2,0,2,1,0,2,0,2,1],![0,0,0,1,1,0,2,1,1,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,2,0,1],![0,0,0,1,1,1,2],![0,2,1,0,1,0,2,1,0,2,1],![2,1,0,2,2,2,1,0,2,1,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![0,1,2,0,2,0,1,2,0,1,2],![1,2,0,1,1,1,2,0,1,2,0],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![0,1,2,0,1,0,1,2,0,2,1],![2,2,0,1,2,2,2,0,1,1,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 3 8 x → Off 5 3 8 y → x ≠ y → y ∉ N5_3_8 x →
        (x,y) ∈ ([(1,2),(1,6),(2,1),(2,7),(2,9),(4,9),(4,10),(6,1),(6,7),(6,10),(7,2),(7,6),(9,2),(9,4),(9,10),(10,4),(10,6),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,1,0,1,2,1,2,1],![2,1,0,0,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,2,1,0,2,1,2],![0,0,1,1,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,2,1,2,1,2,0,1,2],![0,0,1,1,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,2,1,2,1,0,1,2],![0,0,0,2,1,0,0,0,2,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,2,1,0],![2,0,0,0,1,2,0,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,2,0,2,1,2,1,2],![1,2,0,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,1,0],![1,0,0,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,1,2,1,2,0,1,2,1],![0,0,2,2,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,0,2,1],![0,0,2,1,0,0,0,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,2,0,2,1],![0,0,0,1,2,0,0,0,1,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,1,2,0],![1,0,0,0,2,1,0,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,0],![1,0,0,0,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_4_7 : Fin 11 → List (Fin 11) := ![[],[3,9,10],[6,8,9,10],[1,9,10],[],[],[2,8,9],[],[2,6],[1,2,3,6],[1,2,3]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_4_7 : Plan 5 4 7 := by
  refine ⟨8, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_4_7 (f k)
  · have cover : ∀ b ∈ N5_4_7 8, ∀ c ∈ N5_4_7 b, c ≠ 8 →
        ∀ e ∈ N5_4_7 c, e ≠ 8 → e ≠ b →
        ∀ g ∈ N5_4_7 e, g ≠ 8 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_4_7 g, h ≠ 8 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_4_7 h, r ≠ 8 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        8 ∈ N5_4_7 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[2,10,1,3,9,6],[2,10,3,1,9,6],[6,9,1,3,10,2],[6,9,3,1,10,2]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_4_7 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![8,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H|H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![0,2,1,2,0,2,0,2,1,0,2],![1,1,0,0,1,1,1,1,0,2,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,1,0,1,2,0,1,2,0,2],![0,0,0,2,2,0,1,2,0,1,1],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,0,2,1,2,1,2,1,2,0,1],![0,1,1,0,0,0,0,0,0,1,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,1,2,0,2],![0,0,1,2,0,1,1],![1,2,0,1,2,1,2,1,2,0,2],![0,0,1,2,0,0,0,0,0,1,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 4 7 x → Off 5 4 7 y → x ≠ y → y ∉ N5_4_7 x →
        (x,y) ∈ ([(1,2),(1,6),(1,8),(2,1),(2,3),(3,2),(3,6),(3,8),(6,1),(6,3),(6,10),(8,1),(8,3),(8,9),(8,10),(9,8),(9,10),(10,6),(10,8),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,1,0,1,2,1,2,1],![2,1,0,0,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,1,2,0,1,2,1],![2,1,0,0,1,2,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,0,2,1,2,1],![0,0,0,1,1,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,0,1,2,1],![0,0,0,1,1,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,2,0,2,1,2,1,2],![1,2,0,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,0,1,2,1,2],![0,0,0,2,2,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,1,0],![1,0,0,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,2,1,0,2,1,2],![1,2,0,0,2,1,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,2,1,2,0,2,1,2],![0,0,0,2,1,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,0,1,2],![0,0,0,0,0,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,0,2,1,0],![1,0,0,0,2,1,0,2,1,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,0,2,1],![0,0,0,0,0,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,0],![1,0,0,0,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,0,1,2,0],![1,0,0,0,2,1,0,2,2,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_4_8 : Fin 11 → List (Fin 11) := ![[],[3,10],[6,7,9,10],[1,6,9,10],[],[],[2,3,9],[2,9],[],[2,3,6,7],[1,2,3]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_4_8 : Plan 5 4 8 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_4_8 (f k)
  · have cover : ∀ b ∈ N5_4_8 1, ∀ c ∈ N5_4_8 b, c ≠ 1 →
        ∀ e ∈ N5_4_8 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N5_4_8 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_4_8 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_4_8 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N5_4_8 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[3,6,9,7,2,10],[10,2,7,9,6,3]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_4_8 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,0,2,1,2,0,1],![0,1,1,0,0,1,2],![1,2,0,2,1,0,2,1,2,1,0],![2,0,1,1,0,2,1,0,0,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![2,1,2,0,1,0,1],![0,0,0,1,2,2,2],![1,2,1,0,2,1,0,2,0,1,2],![0,0,0,2,1,0,2,1,1,2,0],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 4 8 x → Off 5 4 8 y → x ≠ y → y ∉ N5_4_8 x →
        (x,y) ∈ ([(1,2),(1,6),(1,7),(1,9),(2,1),(2,3),(3,2),(3,7),(6,1),(6,7),(6,10),(7,1),(7,3),(7,6),(7,10),(9,1),(9,10),(10,6),(10,7),(10,9)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,1,0,1,2,1,2,1],![2,1,0,0,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,2,1,0,2,1,2],![1,1,0,0,1,1,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,2,1,2,0,1,2],![1,1,0,0,1,1,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,1,2,1,0,1,2,1],![0,0,0,1,2,0,0,2,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,2,0,2,1,2,1,2],![1,2,0,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,1,0],![1,0,0,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,1,2,0,1,2,1],![2,2,0,0,2,2,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,2,1,2,0,2,1,2],![0,0,0,2,1,0,0,1,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,0,2,1,0],![2,0,0,0,1,2,0,1,1,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,1,2,1,0,2,1],![2,2,0,0,2,2,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,1,2,0,1],![0,0,0,0,0,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,0],![1,0,0,0,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,0,1,2,0],![1,0,0,0,2,1,0,2,2,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,2,1,0,2],![0,0,0,0,0,0,0,0,0,2,1],by unfold admissible Off port; decide⟩

private def N5_4_9 : Fin 11 → List (Fin 11) := ![[],[3,7],[6,7,8,10],[1,6,7],[],[],[2,3,8],[1,2,3,10],[2,6],[],[2,7]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma case5_4_9 : Plan 5 4 9 := by
  refine ⟨1, by unfold Off; decide, ?_⟩
  intro f inj out h0
  by_cases bad : ∀ k, f (k+1) ∈ N5_4_9 (f k)
  · have cover : ∀ b ∈ N5_4_9 1, ∀ c ∈ N5_4_9 b, c ≠ 1 →
        ∀ e ∈ N5_4_9 c, e ≠ 1 → e ≠ b →
        ∀ g ∈ N5_4_9 e, g ≠ 1 → g ≠ b → g ≠ c →
        ∀ h ∈ N5_4_9 g, h ≠ 1 → h ≠ b → h ≠ c → h ≠ e →
        ∀ r ∈ N5_4_9 h, r ≠ 1 → r ≠ b → r ≠ c → r ≠ e → r ≠ g →
        1 ∈ N5_4_9 r → ([b,c,e,g,h,r] : List (Fin 11)) ∈ [[3,6,8,2,10,7],[7,10,2,8,6,3]] := by decide
    have H := cover (f 1) (h0 ▸ bad 0) (f 2) (bad 1) (h0 ▸ inj.ne (by decide : (2 : Fin 7) ≠ 0))
      (f 3) (bad 2) (h0 ▸ inj.ne (by decide : (3 : Fin 7) ≠ 0)) (inj.ne (by decide))
      (f 4) (bad 3) (h0 ▸ inj.ne (by decide : (4 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 5) (bad 4) (h0 ▸ inj.ne (by decide : (5 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (f 6) (bad 5) (h0 ▸ inj.ne (by decide : (6 : Fin 7) ≠ 0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (h0 ▸ (show f 0 ∈ N5_4_9 (f 6) from bad 6))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have push (b c e g h r : Fin 11) (he : [f 1,f 2,f 3,f 4,f 5,f 6] = [b,c,e,g,h,r]) :
        f = ![1,b,c,e,g,h,r] := by
      simp only [List.cons.injEq,and_true] at he
      obtain ⟨u,v,w,x,y,z⟩ := he
      funext k
      fin_cases k <;> first | exact h0 | exact u | exact v | exact w | exact x | exact y | exact z
    rcases H with H|H
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![2,1,2,1,2,0,2,0,2,1,0],![1,0,0,0,0,1,1,1,1,0,2],by unfold admissible; decide⟩
    · rw [push _ _ _ _ _ _ H]; exact ⟨![1,2,0,2,1,0,2],![0,0,1,1,0,2,1],![1,2,0,2,1,0,1,2,1,2,0],![2,0,1,1,0,2,2,0,0,0,1],by unfold admissible; decide⟩
  · push Not at bad
    obtain ⟨k,hk⟩ := bad
    have avail : ∀ x y : Fin 11, Off 5 4 9 x → Off 5 4 9 y → x ≠ y → y ∉ N5_4_9 x →
        (x,y) ∈ ([(1,2),(1,6),(1,8),(1,10),(2,1),(2,3),(3,2),(3,8),(3,10),(6,1),(6,7),(6,10),(7,6),(7,8),(8,1),(8,3),(8,7),(8,10),(10,1),(10,3),(10,6),(10,8)] : List (Fin 11 × Fin 11)) := by
      unfold Off
      decide
    apply easyPair f inj out k
    generalize hx : f k = x
    generalize hy : f (k+1) = y
    have B := avail (f k) (f (k+1)) (out _) (out _) (inj.ne ((by decide : ∀ i : Fin 7, i ≠ i+1) k)) hk
    rw [hx,hy] at B
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at B
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨![2,0,1,2,1,2,1,2,1,2,1],![0,1,2,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,1,0,1,2,1,2,1],![2,1,0,0,0,2,2,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,1,2,1,0,2,1],![2,1,0,0,1,2,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,2,1,2,0,1,2,1,2,0,1],![2,1,0,0,1,2,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![1,0,2,1,2,1,2,1,2,1,2],![0,2,1,0,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,0,1,2,1,2,1,2,1,2],![0,0,1,2,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,0,2,1,2,1,2,1,2,1],![0,0,2,1,0,0,0,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,0,2,1],![0,0,0,1,1,0,0,0,2,1,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,0,2,1,2,1,2,0,1],![0,0,0,1,1,0,0,0,0,1,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,2,0,2,1,2,1,2],![1,2,0,0,0,1,1,0,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,0,1,2,1,2],![0,0,0,0,0,0,1,2,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,2,1,2,1,0],![1,0,0,0,0,1,1,0,0,0,2],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,0,2,1,2,1],![0,0,0,0,0,0,2,1,0,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,1,2,0,1,2,1],![0,0,0,0,0,0,0,1,2,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,2,1,2,0,1,2],![1,2,0,0,2,1,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,1,2,1,2,0,1,2],![0,0,0,2,2,0,0,0,1,2,0],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,1,2,1,0,2,1,2],![0,0,0,0,0,0,0,2,1,0,0],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,0,2,1,2,0,1,0],![1,0,0,0,2,1,0,0,1,2,2],by unfold admissible Off port; decide⟩
    · exact ⟨![0,1,2,1,0,2,1,2,1,0,2],![1,2,0,0,2,1,0,0,0,2,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,0,2,1,2,1,2,0,2],![0,0,0,2,1,0,0,0,0,1,1],by unfold admissible Off port; decide⟩
    · exact ⟨![2,1,2,1,2,0,1,2,1,2,0],![1,0,0,0,0,1,2,0,0,0,1],by unfold admissible Off port; decide⟩
    · exact ⟨![1,2,1,2,0,1,2,1,0,2,0],![2,0,0,0,1,2,0,0,2,1,1],by unfold admissible Off port; decide⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma getPlan (d i j : Fin 11) (sd : step 0 d) (ni : i ≠ 0) (id' : i ≠ d)
    (j0 : j ≠ 0) (jd : j ≠ d) (ij : step i j) (lim : i.val ≤ 5) : Plan d i j := by
  simp only [step,zero_add] at sd
  rcases sd with rfl|rfl|rfl
  · have C : ∀ i j : Fin 11, i ≠ 0 → i ≠ 3 → j ≠ 0 → j ≠ 3 →
        step i j → i.val ≤ 5 → (i,j) ∈ ([(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10)] : List (Fin 11 × Fin 11)) := by
      unfold step
      decide
    have H := C i j ni id' j0 jd ij lim
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact case3_1_4
    · exact case3_1_5
    · exact case3_1_6
    · exact case3_2_5
    · exact case3_2_6
    · exact case3_2_7
    · exact case3_4_7
    · exact case3_4_8
    · exact case3_4_9
    · exact case3_5_8
    · exact case3_5_9
    · exact case3_5_10
  · have C : ∀ i j : Fin 11, i ≠ 0 → i ≠ 4 → j ≠ 0 → j ≠ 4 →
        step i j → i.val ≤ 5 → (i,j) ∈ ([(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(5,8),(5,9),(5,10)] : List (Fin 11 × Fin 11)) := by
      unfold step
      decide
    have H := C i j ni id' j0 jd ij lim
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact case4_1_5
    · exact case4_1_6
    · exact case4_2_5
    · exact case4_2_6
    · exact case4_2_7
    · exact case4_3_6
    · exact case4_3_7
    · exact case4_3_8
    · exact case4_5_8
    · exact case4_5_9
    · exact case4_5_10
  · have C : ∀ i j : Fin 11, i ≠ 0 → i ≠ 5 → j ≠ 0 → j ≠ 5 →
        step i j → i.val ≤ 5 → (i,j) ∈ ([(1,4),(1,6),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9)] : List (Fin 11 × Fin 11)) := by
      unfold step
      decide
    have H := C i j ni id' j0 jd ij lim
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact case5_1_4
    · exact case5_1_6
    · exact case5_2_6
    · exact case5_2_7
    · exact case5_3_6
    · exact case5_3_7
    · exact case5_3_8
    · exact case5_4_7
    · exact case5_4_8
    · exact case5_4_9

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma sevenLinks [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 11 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (cross : ∀ i, ∃ j, m (u i) = v j) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ x, Even (S.filter (x∈·)).card) ∧
      (∀ x, Even (T.filter (x∈·)).card) := by
  obtain ⟨x,x',_,_,sx,mx⟩ := chord htri m hm hno hG u v hv av parts ∅ (by simp) hd ∅ (by simp) (by simp)
  have cl₁ : ∀ k ∈ ({x,x'} : Finset (Fin 11)), ∃ r ∈ ({x,x'} : Finset (Fin 11)), m (v k) = v r := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ⟨x',by simp,mx⟩
    · exact ⟨_,mem_insert_self ..,by rw [← mx,hm]⟩
  obtain ⟨y,y',hy,_,sy,my⟩ := chord htri m hm hno hG u v hv av parts ∅ (by simp) hd {x,x'}
    (by simpa using (show ({x,x'} : Finset (Fin 11)).card ≤ 2 from
      (card_insert_le _ _).trans (by simp))) cl₁

  simp only [mem_insert,mem_singleton,not_or] at hy
  let start (a : Fin 11) := ∃ b, step a b ∧ m (v a) = v b
  have X : start x := ⟨x',sx,mx⟩
  have Y : start y := ⟨y',sy,my⟩
  have either : ∀ x y : Fin 11, x ≠ y →
      (y-x ≠ 0 ∧ (y-x).val ≤ 5) ∨ (x-y ≠ 0 ∧ (x-y).val ≤ 5) := by decide
  obtain ⟨a,b,⟨a',sa,ma⟩,⟨b',sb,mb⟩,nz,nm⟩ :
      ∃ a b, start a ∧ start b ∧ b-a ≠ 0 ∧ (b-a).val ≤ 5 := by
    rcases either x y (Ne.symm hy.1) with h|h
    · exact ⟨x,y,X,Y,h⟩
    · exact ⟨y,x,Y,X,h⟩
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
  obtain ⟨id',j0,jd⟩ := diff s0 s1 h0 h1 nz
  generalize a'-a = d at *
  generalize b-a = i at *
  generalize b'-a = j at *
  obtain ⟨r,hr,hplan⟩ := getPlan d i j s0 nz id' j0 jd s1 nm
  rw [← rw'] at parts hd
  let T := univ \ ({0,d,i,j} : Finset (Fin 11))
  have card : T.card = 7 := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have neq : ∀ a b : Fin 11, step a b → a ≠ b := by unfold step; decide
    simp [neq _ _ s0,nz.symm,id'.symm,j0.symm,jd.symm,neq _ _ s1]
  have hex (k) : ∃ l : T, m (u k) = w l := by
    have e : m (u k) ∈ Set.range w := by
      rw [rw']
      obtain ⟨p,hj⟩ := cross k
      exact ⟨p,hj.symm⟩
    obtain ⟨p,hj⟩ := e
    refine ⟨⟨p,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩,hj.symm⟩
    have escape (r : Fin 11) (eq : m (w r) = w p) : False :=
      Set.disjoint_left.mp hd ⟨k,hm.injective (hj.symm.trans eq.symm)⟩ ⟨r,rfl⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact escape d (by rw [← h0,hm])
    · exact escape 0 h0
    · exact escape j (by rw [← h1,hm])
    · exact escape i h1
  choose g hg using hex
  have inj : Function.Injective g := fun x y e => hu (hm.injective (by rw [hg,hg,e]))
  have sur : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj, by rw [Fintype.card_fin,Fintype.card_coe,card]⟩).2
  obtain ⟨a,ha⟩ := sur ⟨r,mem_sdiff.mpr ⟨mem_univ _,by simpa only [Off, ne_eq, mem_insert,mem_singleton,not_or] using hr⟩⟩
  let z := fun k => u (a+k)
  obtain ⟨hz,az,rz⟩ := shiftU u hu au a
  change Set.range z = Set.range u at rz
  rw [← rz] at parts hd
  let f := fun k => (g (a+k)).val
  have hf : Function.Injective f := fun _ _ e => add_left_cancel (inj (Subtype.ext e))
  have f0 : f 0 = r := by simp [f,ha]
  have out (k) : Off d i j (f k) := by
    simpa only [Off,mem_insert,mem_singleton,not_or] using (mem_sdiff.mp (g (a+k)).property).2
  obtain ⟨cu,bu,cv,bv,pu,pv,r0,r1,ok⟩ := hplan f hf out f0
  apply realize hreg m hm hno hG z w hz hw az aw hd parts cu bu cv bv pu pv
  intro b bu' bv'
  have color (k) : b (m (z k)) = b (z k) := by
    rw [show m (z k) = w (f k) from hg _,bu',bv',ok]
  intro x
  rcases parts x with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact color k
  by_cases hk : k = 0
  · rw [hk,h0,bv',bv',r0]
  by_cases hk' : k = d
  · rw [hk',show m (w d) = w 0 by rw [← h0,hm],bv',bv',r0]
  by_cases hki : k = i
  · rw [hki,h1,bv',bv',r1]
  by_cases hkj : k = j
  · rw [hkj,show m (w j) = w i by rw [← h1,hm],bv',bv',r1]
  obtain ⟨l,hl⟩ := sur ⟨k,mem_sdiff.mpr ⟨mem_univ _,by simp [hk,hk',hki,hkj]⟩⟩
  have e : m (z (l-a)) = w k := by
    unfold z
    rw [add_sub_cancel, hg,hl]
  have h := color (l-a)
  rw [e] at h
  rw [← e,hm,e]
  exact h.symm
end Hendecagon

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro V inst dec G F hdec m rs hcyc hdis hspan _ hm _ hno hG htri hreg hcut hbad hrs
  obtain ⟨p, q, rfl⟩ : ∃ p q, rs = [p,q] := by
    obtain _ | ⟨p, _ | ⟨q, _ | ⟨r,t⟩⟩⟩ := rs <;> simp_all
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hrs
  obtain ⟨u, hu, au, ru⟩ := Hendecagon.indexCycle (n := 7) (hcyc p (by simp)) hrs.1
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
  exfalso
  apply hbad
  by_cases h : ∃ a b, m (u a) = u b
  · obtain ⟨a,b,hab⟩ := h
    have sep := Hendecagon.far htri (show F ≤ G from fun _ _ he => (hG _ _).mpr (.inl he))
      au ((hG _ _).mpr (.inr hab)) (by rw [← hab]; exact hno _)
    have dist : ∀ i j : Fin 7,
        ¬ (i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i) →
        i+3 = j ∨ j+3 = i := by decide
    obtain ⟨k,hk⟩ : ∃ k, m (u k) = u (k+3) := by
      rcases dist a b sep with e|e
      · exact ⟨a,by rw [e,hab]⟩
      · exact ⟨b,by rw [e,← hab,hm]⟩
    obtain ⟨hz,az,rz⟩ := Hendecagon.shiftU u hu au k
    rw [← rz] at parts hd
    exact Hendecagon.fiveLinks hreg hcut htri m hm hno hG (fun i => u (k+i)) v hz hv az av
      hd (by simpa using hk) parts
  · push Not at h
    apply Hendecagon.sevenLinks hreg htri m hm hno hG u v hu hv au av hd _ parts
    intro k
    rcases parts (m (u k)) with ⟨j,hj⟩|⟨j,hj⟩
    · exact (h _ _ hj.symm).elim
    · exact ⟨j,hj.symm⟩
