import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-
The 7,9 case. Adapted from @chaselario's 5,9 case, PR #267359,
https://github.com/lefttosolve2/open-math-agents/pull/267359
including the conversion to even subgraphs, cycle indexing, nonagon stars,
and the small cut. We handle the heptagon separately with five and seven
spokes. In the latter case rotate to send 0 to 1. Adjacent compatible
pairs give immediate colourings. The remaining 22 and 24 cyclic orders
are checked by explicit edge colours.
-/

open SimpleGraph Finset

namespace Nonagon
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

def free (d i j k : Fin 9) : Prop := k ≠ 0 ∧ k ≠ d ∧ k ≠ i ∧ k ≠ j

def admissible {n : ℕ} [NeZero n] (c b : Fin n → Fin 3) : Prop :=
  ∀ k, c k ≠ c (k-1) ∧ c k ≠ b k ∧ c (k-1) ≠ b k

def permits (d i j q r : Fin 9) : Prop :=
  free d i j r ∧ ∃ c b : Fin 9 → Fin 3, admissible c b ∧ b 0 = b d ∧ b i = b j ∧
      ∀ k, free d i j k → b k = port q r k

def star (d i j : Fin 9) : Prop :=
  ∃ q a b c : Fin 9, free d i j q ∧
    (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c) ∧
    permits d i j q a ∧ permits d i j q b ∧ permits d i j q c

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

def Easy3 (x y : Fin 9) : Prop :=
  (x = 1 ∧ y = 2) ∨
  (x = 1 ∧ y = 4) ∨
  (x = 2 ∧ y = 1) ∨
  (x = 2 ∧ y = 8) ∨
  (x = 4 ∧ y = 1) ∨
  (x = 4 ∧ y = 5) ∨
  (x = 4 ∧ y = 8) ∨
  (x = 5 ∧ y = 4) ∨
  (x = 5 ∧ y = 6) ∨
  (x = 6 ∧ y = 5) ∨
  (x = 6 ∧ y = 7) ∨
  (x = 7 ∧ y = 6) ∨
  (x = 7 ∧ y = 8) ∨
  (x = 8 ∧ y = 2) ∨
  (x = 8 ∧ y = 4) ∨
  (x = 8 ∧ y = 7)

lemma certEasy3 (x y : Fin 9) (h : Easy3 x y) :
    ∃ c b : Fin 9 → Fin 3, admissible c b ∧ b 0 = b 3 ∧
      ∀ k, k ≠ 0 → k ≠ 3 → b k = port x y k := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨![2,0,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![0,2,1,0,1,2,1,2,1], ![2,1,0,2,2,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,0,2,1,2,1,2,1,2], ![0,2,1,0,0,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,0,1,2,1,2,1,0], ![2,0,1,2,0,0,0,0,2], by unfold admissible; decide⟩
  · exact ⟨![0,1,2,0,2,1,2,1,2], ![1,2,0,1,1,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,0,1,2,1,2], ![0,0,0,0,1,2,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,0,2,1,2,1,0], ![1,0,0,1,1,0,0,0,2], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,0,2,1,2,1], ![0,0,0,0,2,1,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,1,2,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,0,2,1,2], ![0,0,0,0,0,2,1,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,1,2,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,1,0,2,1], ![0,0,0,0,0,0,2,1,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,1,2,0,1], ![0,0,0,0,0,0,0,1,2], by unfold admissible; decide⟩
  · exact ⟨![2,1,0,2,1,2,1,2,0], ![1,0,2,1,0,0,0,0,1], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,0,1,2,1,2,0], ![1,0,0,1,2,0,0,0,1], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,2,1,0,2], ![0,0,0,0,0,0,0,2,1], by unfold admissible; decide⟩

def Easy4 (x y : Fin 9) : Prop :=
  (x = 1 ∧ y = 2) ∨
  (x = 1 ∧ y = 3) ∨
  (x = 1 ∧ y = 5) ∨
  (x = 2 ∧ y = 1) ∨
  (x = 2 ∧ y = 3) ∨
  (x = 3 ∧ y = 1) ∨
  (x = 3 ∧ y = 2) ∨
  (x = 3 ∧ y = 8) ∨
  (x = 5 ∧ y = 1) ∨
  (x = 5 ∧ y = 6) ∨
  (x = 6 ∧ y = 5) ∨
  (x = 6 ∧ y = 7) ∨
  (x = 7 ∧ y = 6) ∨
  (x = 7 ∧ y = 8) ∨
  (x = 8 ∧ y = 3) ∨
  (x = 8 ∧ y = 7)

lemma certEasy4 (x y : Fin 9) (h : Easy4 x y) :
    ∃ c b : Fin 9 → Fin 3, admissible c b ∧ b 0 = b 4 ∧
      ∀ k, k ≠ 0 → k ≠ 4 → b k = port x y k := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨![2,0,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![0,2,1,0,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![0,2,1,2,0,1,2,1,2], ![1,1,0,0,1,2,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,0,2,1,2,1,2,1,2], ![0,2,1,0,0,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,0,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![0,1,2,0,2,1,2,1,2], ![1,2,0,1,1,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,0,2,1,2,1,2,1], ![0,0,2,1,0,0,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,0,2,1,2,1,0], ![1,0,0,1,1,0,0,0,2], by unfold admissible; decide⟩
  · exact ⟨![0,1,2,1,0,2,1,2,1], ![2,2,0,0,2,1,0,0,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,1,2,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,0,2,1,2], ![0,0,0,0,0,2,1,0,0], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,1,2,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,1,0,2,1], ![0,0,0,0,0,0,2,1,0], by unfold admissible; decide⟩
  · exact ⟨![2,1,2,1,2,1,2,0,1], ![0,0,0,0,0,0,0,1,2], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,0,1,2,1,2,0], ![2,0,0,2,2,0,0,0,1], by unfold admissible; decide⟩
  · exact ⟨![1,2,1,2,1,2,1,0,2], ![0,0,0,0,0,0,0,2,1], by unfold admissible; decide⟩


local instance instEasy3 (x y : Fin 9) : Decidable (Easy3 x y) := by unfold Easy3; infer_instance

local instance instEasy4 (x y : Fin 9) : Decidable (Easy4 x y) := by unfold Easy4; infer_instance

def Works (d : Fin 9) (f : Fin 7 → Fin 9) : Prop :=
  ∃ (c b : Fin 7 → Fin 3) (e t : Fin 9 → Fin 3),
    admissible c b ∧ admissible e t ∧ t 0 = t d ∧ ∀ k, t (f k) = b k

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
private lemma hard3_5 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 3) (h0 : f 0 = 1) (h1 : f 1 = 5)
    (bad : ∀ k, ¬ Easy3 (f k) (f (k+1))) : Works 3 f := by
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → ¬ Easy3 5 x → x = 2 ∨ x = 7 ∨ x = 8 := by decide
  have step := rule (f 2) (out 2).1 (out 2).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h1]; exact bad 1)
  rcases step with h2|h2|h2
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 6 ∨ x = 7 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → x = 6 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 4 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 4 → x ≠ 7 → ¬ Easy3 7 x → False := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 6 → ¬ Easy3 6 x → x = 4 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 4 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → False := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 7 → ¬ Easy3 7 x → x = 4 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      have h4 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → x = 6 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      have h5 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 2 → x ≠ 7 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → ¬ Easy3 x 1 → x = 8 := by decide
      have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
      have h6 := step
      have eq : f = ![1,5,2,7,4,6,8] := by
        funext k
        fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
      rw [eq]
      exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![1,2,0,1,2,1,0,2,0], ![2,0,1,2,0,0,2,1,1], by unfold admissible; decide⟩
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → ¬ Easy3 7 x → x = 2 ∨ x = 4 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 2 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → ¬ Easy3 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,5,7,2,4,6,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![1,2,0,1,2,1,0,2,0], ![2,0,1,2,0,0,2,1,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 2 → x ≠ 6 → ¬ Easy3 6 x → x = 4 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → x = 2 ∨ x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 4 → x ≠ 2 → ¬ Easy3 2 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 4 → x ≠ 2 → x ≠ 6 → ¬ Easy3 6 x → ¬ Easy3 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,5,7,4,2,6,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,2,0,2,1,0,2,0], ![1,0,0,1,1,0,2,1,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → x = 2 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 4 → x ≠ 6 → x ≠ 2 → ¬ Easy3 2 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 7 → x ≠ 4 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 8 → ¬ Easy3 8 x → x = 6 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    have h3 := step
    have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 8 → x ≠ 6 → ¬ Easy3 6 x → x = 2 ∨ x = 4 := by decide
    have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
    rcases step with h4|h4
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 7 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      rcases step with h5|h5
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,5,8,6,2,4,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,2,0,1,2,0,2,0], ![1,0,0,1,2,0,1,1,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → x = 2 ∨ x = 7 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      rcases step with h5|h5
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 4 → x ≠ 2 → ¬ Easy3 2 x → ¬ Easy3 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,5,8,6,4,2,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,0,2,1,2,0,2,0], ![1,0,2,1,0,0,1,1,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 4 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
private lemma hard3_6 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 3) (h0 : f 0 = 1) (h1 : f 1 = 6)
    (bad : ∀ k, ¬ Easy3 (f k) (f (k+1))) : Works 3 f := by
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → ¬ Easy3 6 x → x = 2 ∨ x = 4 ∨ x = 8 := by decide
  have step := rule (f 2) (out 2).1 (out 2).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h1]; exact bad 1)
  rcases step with h2|h2|h2
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 5 ∨ x = 7 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      have h4 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 4 → x ≠ 7 → ¬ Easy3 7 x → x = 5 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      have h5 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 4 → x ≠ 7 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → x = 8 := by decide
      have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
      have h6 := step
      have eq : f = ![1,6,2,4,7,5,8] := by
        funext k
        fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
      rw [eq]
      exact ⟨![1,2,0,1,2,0,2], ![0,0,1,2,0,1,1], ![1,2,0,1,0,2,1,2,0], ![2,0,1,2,2,1,0,0,1], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → ¬ Easy3 5 x → x = 7 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 7 → ¬ Easy3 7 x → x = 4 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 8 → ¬ Easy3 8 x → False := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → ¬ Easy3 7 x → x = 4 ∨ x = 5 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → False := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 5 → ¬ Easy3 5 x → x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 5 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → x = 2 ∨ x = 7 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 2 → ¬ Easy3 2 x → x = 5 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 2 → x ≠ 5 → ¬ Easy3 5 x → x = 7 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 2 → x ≠ 5 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 2 → x ≠ 5 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 2 → x ≠ 7 → ¬ Easy3 7 x → x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 2 → x ≠ 7 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,6,4,2,7,5,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,1,2,0,2], ![0,0,1,2,0,1,1], ![2,1,0,2,0,2,1,2,0], ![1,0,2,1,1,1,0,0,1], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 7 → ¬ Easy3 7 x → x = 2 ∨ x = 5 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 7 → x ≠ 2 → ¬ Easy3 2 x → x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 7 → x ≠ 2 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,6,4,7,2,5,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![1,2,1,2,0,1,2,0,2], ![0,0,0,0,1,2,0,1,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 7 → x ≠ 5 → ¬ Easy3 5 x → x = 2 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 7 → x ≠ 5 → x ≠ 2 → ¬ Easy3 2 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 4 → x ≠ 7 → x ≠ 5 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → x = 5 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    have h3 := step
    have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → ¬ Easy3 5 x → x = 2 ∨ x = 7 := by decide
    have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
    rcases step with h4|h4
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 7 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      rcases step with h5|h5
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,6,8,5,2,4,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,0,1,2], ![0,0,1,1,1,2,0], ![1,2,0,1,0,2,1,2,0], ![2,0,1,2,2,1,0,0,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 7 → ¬ Easy3 7 x → x = 2 ∨ x = 4 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      rcases step with h5|h5
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 2 → ¬ Easy3 2 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
private lemma hard3_7 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 3) (h0 : f 0 = 1) (h1 : f 1 = 7)
    (bad : ∀ k, ¬ Easy3 (f k) (f (k+1))) : Works 3 f := by
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → ¬ Easy3 7 x → x = 2 ∨ x = 4 ∨ x = 5 := by decide
  have step := rule (f 2) (out 2).1 (out 2).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h1]; exact bad 1)
  rcases step with h2|h2|h2
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 5 ∨ x = 6 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      have h4 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → x = 8 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      have h5 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 4 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → x = 5 := by decide
      have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
      have h6 := step
      have eq : f = ![1,7,2,4,6,8,5] := by
        funext k
        fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
      rw [eq]
      exact ⟨![1,2,0,1,2,0,2], ![0,0,1,2,0,1,1], ![1,2,0,1,0,2,1,2,0], ![2,0,1,2,2,1,0,0,1], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 5 → ¬ Easy3 5 x → x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      have h4 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 5 → x ≠ 8 → ¬ Easy3 8 x → x = 6 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      have h5 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 5 → x ≠ 8 → x ≠ 6 → ¬ Easy3 6 x → ¬ Easy3 x 1 → False := by decide
      have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
      exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → ¬ Easy3 6 x → x = 4 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → False := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 8 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → x = 2 ∨ x = 6 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 2 → ¬ Easy3 2 x → x = 5 ∨ x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 2 → x ≠ 5 → ¬ Easy3 5 x → x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 2 → x ≠ 5 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → x = 6 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,7,4,2,5,8,6] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,1,2,0,2,0,1], ![0,0,0,1,1,1,2], ![1,2,0,1,2,0,1,2,0], ![2,0,1,2,0,1,2,0,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 2 → x ≠ 6 → ¬ Easy3 6 x → x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 2 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → x = 5 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,7,4,2,6,8,5] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,1,2,0,2], ![0,0,1,2,0,1,1], ![2,1,0,2,0,2,1,2,0], ![1,0,2,1,1,1,0,0,1], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → x = 2 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 6 → x ≠ 2 → ¬ Easy3 2 x → x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 6 → x ≠ 2 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,7,4,6,2,5,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,1,2,0,2,0,1], ![0,0,0,1,1,1,2], ![1,2,0,1,2,0,2,1,0], ![2,0,1,2,0,1,1,0,2], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 4 → x ≠ 6 → x ≠ 8 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → ¬ Easy3 5 x → x = 2 ∨ x = 8 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → ¬ Easy3 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,7,5,2,4,6,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![1,2,0,1,2,0,1,2,0], ![2,0,1,2,0,1,2,0,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 6 → ¬ Easy3 6 x → x = 4 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 8 → ¬ Easy3 8 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → ¬ Easy3 8 x → x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      have h4 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → x ≠ 6 → ¬ Easy3 6 x → x = 2 ∨ x = 4 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      rcases step with h5|h5
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 2 → ¬ Easy3 2 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
private lemma hard3_8 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 3) (h0 : f 0 = 1) (h1 : f 1 = 8)
    (bad : ∀ k, ¬ Easy3 (f k) (f (k+1))) : Works 3 f := by
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → ¬ Easy3 8 x → x = 5 ∨ x = 6 := by decide
  have step := rule (f 2) (out 2).1 (out 2).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h1]; exact bad 1)
  rcases step with h2|h2
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → ¬ Easy3 5 x → x = 2 ∨ x = 7 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 6 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → x = 6 ∨ x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 4 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 6 → ¬ Easy3 6 x → x = 4 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,5,2,6,4,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,0,2,1,2,0,1], ![0,1,1,0,0,1,2], ![1,2,1,2,0,2,1,0,2], ![0,0,0,0,1,1,0,2,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 7 → ¬ Easy3 7 x → x = 4 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → x = 6 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,5,2,7,4,6] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,0,2,1,2,0,1], ![0,1,1,0,0,1,2], ![2,1,2,0,2,0,1,2,0], ![1,0,0,1,1,1,2,0,1], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → ¬ Easy3 7 x → x = 2 ∨ x = 4 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → x = 6 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,8,5,7,2,4,6] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,2,1,0,2,0,2,1], ![0,0,0,0,2,1,1,1,0], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 2 → x ≠ 6 → ¬ Easy3 6 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → x = 2 ∨ x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 4 → x ≠ 2 → ¬ Easy3 2 x → ¬ Easy3 x 1 → x = 6 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,8,5,7,4,2,6] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![2,0,2,1,2,0,1], ![0,1,1,0,0,1,2], ![1,2,0,1,2,0,1,2,0], ![2,0,1,2,0,1,2,0,1], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 4 → x ≠ 6 → ¬ Easy3 6 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → ¬ Easy3 6 x → x = 2 ∨ x = 4 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → ¬ Easy3 2 x → x = 4 ∨ x = 5 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 4 → ¬ Easy3 4 x → x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 4 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → x = 5 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,6,2,4,7,5] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,0,2,1,2,0,1], ![0,1,1,0,0,1,2], ![1,2,1,2,1,0,2,0,2], ![0,0,0,0,0,2,1,1,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 5 → ¬ Easy3 5 x → x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 7 → ¬ Easy3 7 x → x = 4 ∨ x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 4 → ¬ Easy3 4 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 4 → ¬ Easy3 4 x → x = 2 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 4 → x ≠ 2 → ¬ Easy3 2 x → x = 5 ∨ x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 4 → x ≠ 2 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → x = 7 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,8,6,4,2,5,7] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,1,2,0,2], ![0,0,1,2,0,1,1], ![2,1,2,1,0,2,0,2,1], ![0,0,0,0,2,1,1,1,0], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 4 → x ≠ 2 → x ≠ 7 → ¬ Easy3 7 x → ¬ Easy3 x 1 → x = 5 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,8,6,4,2,7,5] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![1,2,1,2,0,2,0,1,2], ![0,0,0,0,1,1,1,2,0], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 4 → x ≠ 7 → ¬ Easy3 7 x → x = 2 ∨ x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 4 → x ≠ 7 → x ≠ 2 → ¬ Easy3 2 x → ¬ Easy3 x 1 → x = 5 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,8,6,4,7,2,5] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![2,0,1,2,1,0,1], ![0,1,2,0,0,2,2], ![2,1,0,2,1,0,1,2,0], ![1,0,2,1,0,2,2,0,1], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 4 → x ≠ 7 → x ≠ 5 → ¬ Easy3 5 x → ¬ Easy3 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma solve3 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 3) (h0 : f 0 = 1) : Works 3 f := by
  by_cases h : ∃ k, Easy3 (f k) (f (k+1))
  · obtain ⟨k,hk⟩ := h
    obtain ⟨e,t,he,r,ok⟩ := certEasy3 _ _ hk
    have hu : ∀ x : Fin 7, Along x (x+1) := by unfold Along; decide
    obtain ⟨c,hc⟩ := certAlong _ _ (hu k)
    refine ⟨c,port k (k+1),e,t,hc,he,r,?_⟩
    intro a
    rw [ok _ (out a).1 (out a).2]
    simp only [port,inj.eq_iff]
  push Not at h
  have bad := h
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 3 → x ≠ 1 → ¬ Easy3 1 x → x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by decide
  have step := rule (f 1) (out 1).1 (out 1).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h0]; exact bad 0)
  rcases step with h1|h1|h1|h1
  · exact hard3_5 f inj out h0 h1 bad
  · exact hard3_6 f inj out h0 h1 bad
  · exact hard3_7 f inj out h0 h1 bad
  · exact hard3_8 f inj out h0 h1 bad

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
private lemma hard4_6 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 4) (h0 : f 0 = 1) (h1 : f 1 = 6)
    (bad : ∀ k, ¬ Easy4 (f k) (f (k+1))) : Works 4 f := by
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → ¬ Easy4 6 x → x = 2 ∨ x = 3 ∨ x = 8 := by decide
  have step := rule (f 2) (out 2).1 (out 2).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h1]; exact bad 1)
  rcases step with h2|h2|h2
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → ¬ Easy4 2 x → x = 5 ∨ x = 7 ∨ x = 8 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → ¬ Easy4 5 x → x = 3 ∨ x = 7 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 3 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 8 → ¬ Easy4 8 x → False := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → ¬ Easy4 7 x → x = 3 ∨ x = 5 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 3 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,6,2,7,3,5,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,0,2,1,0,2,1], ![0,1,1,0,2,1,0], ![1,2,0,1,2,0,2,1,2], ![0,0,1,2,0,1,1,0,0], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 5 → ¬ Easy4 5 x → x = 3 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 5 → x ≠ 8 → ¬ Easy4 8 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 8 → ¬ Easy4 8 x → x = 5 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      have h4 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 8 → x ≠ 5 → ¬ Easy4 5 x → x = 3 ∨ x = 7 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      rcases step with h5|h5
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 8 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,6,2,8,5,3,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![1,2,0,1,2,1,2,0,2], ![0,0,1,2,0,0,0,1,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 2 → x ≠ 8 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → ¬ Easy4 3 x → x = 5 ∨ x = 7 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 5 → ¬ Easy4 5 x → x = 2 ∨ x = 7 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 2 → ¬ Easy4 2 x → x = 7 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 2 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 2 → x ≠ 8 → ¬ Easy4 8 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → x = 2 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,6,3,5,7,2,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,0,2,0,2,1,2,0], ![1,0,2,1,1,1,0,0,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 8 → ¬ Easy4 8 x → x = 2 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 8 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,6,3,5,8,2,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,0,1,2], ![0,0,1,1,1,2,0], ![2,1,0,2,0,2,1,2,0], ![1,0,2,1,1,1,0,0,1], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 7 → ¬ Easy4 7 x → x = 2 ∨ x = 5 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 7 → x ≠ 2 → ¬ Easy4 2 x → x = 5 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 7 → x ≠ 2 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → x = 8 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,6,3,7,2,5,8] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![2,0,2,1,2,0,1], ![0,1,1,0,0,1,2], ![2,1,2,0,2,0,2,1,0], ![1,0,0,1,1,1,1,0,2], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 7 → x ≠ 2 → x ≠ 8 → ¬ Easy4 8 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 7 → x ≠ 5 → ¬ Easy4 5 x → x = 2 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 7 → x ≠ 5 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → x = 8 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,6,3,7,5,2,8] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,1,2,0,2], ![0,0,1,2,0,1,1], ![1,2,0,2,1,2,1,0,2], ![0,0,1,1,0,0,0,2,1], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 3 → x ≠ 7 → x ≠ 5 → x ≠ 8 → ¬ Easy4 8 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → ¬ Easy4 8 x → x = 2 ∨ x = 5 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 2 → ¬ Easy4 2 x → x = 5 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 2 → x ≠ 5 → ¬ Easy4 5 x → x = 3 ∨ x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 2 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → x = 7 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,6,8,2,5,3,7] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![1,2,0,1,2,1,2,0,2], ![0,0,1,2,0,0,0,1,1], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 2 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 2 → x ≠ 7 → ¬ Easy4 7 x → x = 3 ∨ x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 2 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 2 → x ≠ 7 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → ¬ Easy4 5 x → x = 2 ∨ x = 3 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 2 → ¬ Easy4 2 x → x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 3 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → x = 2 ∨ x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 6 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
private lemma hard4_7 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 4) (h0 : f 0 = 1) (h1 : f 1 = 7)
    (bad : ∀ k, ¬ Easy4 (f k) (f (k+1))) : Works 4 f := by
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → ¬ Easy4 7 x → x = 2 ∨ x = 3 ∨ x = 5 := by decide
  have step := rule (f 2) (out 2).1 (out 2).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h1]; exact bad 1)
  rcases step with h2|h2|h2
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → ¬ Easy4 2 x → x = 5 ∨ x = 6 ∨ x = 8 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 5 → ¬ Easy4 5 x → x = 3 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 5 → x ≠ 3 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,7,2,5,3,6,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,1,2,0,2,0,1], ![0,0,0,1,1,1,2], ![2,1,2,0,2,0,2,1,0], ![1,0,0,1,1,1,1,0,2], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 5 → x ≠ 8 → ¬ Easy4 8 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 5 → x ≠ 8 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → ¬ Easy4 6 x → x = 3 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 3 → ¬ Easy4 3 x → x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 3 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,7,2,6,3,5,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,1,2,0,2,0,1], ![0,0,0,1,1,1,2], ![2,1,2,0,2,0,2,1,0], ![1,0,0,1,1,1,1,0,2], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 8 → ¬ Easy4 8 x → x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 6 → x ≠ 8 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 8 → ¬ Easy4 8 x → x = 5 ∨ x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 8 → x ≠ 5 → ¬ Easy4 5 x → x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 8 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → x = 6 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,7,2,8,5,3,6] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,1,2,0,2,0,1], ![0,0,0,1,1,1,2], ![2,1,2,0,2,0,1,2,0], ![1,0,0,1,1,1,2,0,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 8 → x ≠ 6 → ¬ Easy4 6 x → x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 2 → x ≠ 8 → x ≠ 6 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → x = 5 ∨ x = 6 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 5 → ¬ Easy4 5 x → x = 2 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 5 → x ≠ 2 → ¬ Easy4 2 x → x = 6 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 5 → x ≠ 2 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → x = 8 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,7,3,5,2,6,8] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,2,0,2,0,1,2,0], ![1,0,0,1,1,1,2,0,1], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 5 → x ≠ 2 → x ≠ 8 → ¬ Easy4 8 x → ¬ Easy4 x 1 → x = 6 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,7,3,5,2,8,6] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,2,0,2,0,2,1,0], ![1,0,0,1,1,1,1,0,2], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 5 → x ≠ 8 → ¬ Easy4 8 x → x = 2 ∨ x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 5 → x ≠ 8 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → x = 6 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,7,3,5,8,2,6] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,0,1,2], ![0,0,1,1,1,2,0], ![2,1,0,2,0,2,1,2,0], ![1,0,2,1,1,1,0,0,1], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 5 → x ≠ 8 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 6 → ¬ Easy4 6 x → x = 2 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 6 → x ≠ 2 → ¬ Easy4 2 x → x = 5 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 6 → x ≠ 2 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → x = 8 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,7,3,6,2,5,8] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,0,1,2], ![0,0,1,1,1,2,0], ![1,2,0,2,1,0,2,1,2], ![0,0,1,1,0,2,1,0,0], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 6 → x ≠ 2 → x ≠ 8 → ¬ Easy4 8 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 6 → x ≠ 8 → ¬ Easy4 8 x → x = 2 ∨ x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 6 → x ≠ 8 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 3 → x ≠ 6 → x ≠ 8 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → ¬ Easy4 5 x → x = 2 ∨ x = 3 ∨ x = 8 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → ¬ Easy4 2 x → x = 6 ∨ x = 8 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 6 → ¬ Easy4 6 x → x = 3 ∨ x = 8 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 8 → ¬ Easy4 8 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 8 → ¬ Easy4 8 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 2 → x ≠ 8 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      have h4 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 3 → x ≠ 6 → ¬ Easy4 6 x → x = 2 ∨ x = 8 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      rcases step with h5|h5
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 3 → x ≠ 6 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → x = 8 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,7,5,3,6,2,8] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,0,2,0,2,1,2,0], ![1,0,2,1,1,1,0,0,1], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 3 → x ≠ 6 → x ≠ 8 → ¬ Easy4 8 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → ¬ Easy4 8 x → x = 2 ∨ x = 6 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → x ≠ 2 → ¬ Easy4 2 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → x ≠ 2 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → x ≠ 6 → ¬ Easy4 6 x → x = 2 ∨ x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 7 → x ≠ 5 → x ≠ 8 → x ≠ 6 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
private lemma hard4_8 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 4) (h0 : f 0 = 1) (h1 : f 1 = 8)
    (bad : ∀ k, ¬ Easy4 (f k) (f (k+1))) : Works 4 f := by
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → ¬ Easy4 8 x → x = 2 ∨ x = 5 ∨ x = 6 := by decide
  have step := rule (f 2) (out 2).1 (out 2).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h1]; exact bad 1)
  rcases step with h2|h2|h2
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → ¬ Easy4 2 x → x = 5 ∨ x = 6 ∨ x = 7 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 5 → ¬ Easy4 5 x → x = 3 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → x = 6 ∨ x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 5 → x ≠ 3 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 5 → x ≠ 3 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 5 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → x = 6 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,2,5,7,3,6] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![1,2,0,1,2,0,2,1,2], ![0,0,1,2,0,1,1,0,0], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 6 → ¬ Easy4 6 x → x = 3 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      have h4 := step
      have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 6 → x ≠ 3 → ¬ Easy4 3 x → x = 5 ∨ x = 7 := by decide
      have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
      rcases step with h5|h5
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 6 → x ≠ 3 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,2,6,3,5,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,2,0,1,2], ![0,0,1,1,1,2,0], ![1,2,0,2,1,0,2,1,2], ![0,0,1,1,0,2,1,0,0], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 6 → x ≠ 3 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 7 → ¬ Easy4 7 x → x = 3 ∨ x = 5 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → x = 5 ∨ x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 7 → x ≠ 3 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 7 → x ≠ 3 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 7 → x ≠ 5 → ¬ Easy4 5 x → x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 2 → x ≠ 7 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → x = 6 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,2,7,5,3,6] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,1,2,0,2], ![0,0,1,2,0,1,1], ![1,2,0,2,1,2,0,1,2], ![0,0,1,1,0,0,1,2,0], by unfold admissible; decide⟩
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → ¬ Easy4 5 x → x = 2 ∨ x = 3 ∨ x = 7 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → ¬ Easy4 2 x → x = 6 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 6 → ¬ Easy4 6 x → x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 6 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,5,2,6,3,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,1,2,0,2,0,1], ![0,0,0,1,1,1,2], ![1,2,0,2,1,2,0,1,2], ![0,0,1,1,0,0,1,2,0], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 7 → ¬ Easy4 7 x → x = 3 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 2 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → x = 6 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,5,2,7,3,6] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,1,2,0,1,0,1], ![0,0,0,1,2,2,2], ![1,2,0,1,2,1,0,1,2], ![0,0,1,2,0,0,2,2,0], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → x = 6 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 3 → x ≠ 6 → ¬ Easy4 6 x → x = 2 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 3 → x ≠ 6 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → x = 7 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,5,3,6,2,7] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![2,1,2,0,2,0,1], ![0,0,0,1,1,1,2], ![1,2,0,2,1,2,0,1,2], ![0,0,1,1,0,0,1,2,0], by unfold admissible; decide⟩
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 3 → x ≠ 7 → ¬ Easy4 7 x → x = 2 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 3 → x ≠ 7 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → x = 6 := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        have h6 := step
        have eq : f = ![1,8,5,3,7,2,6] := by
          funext k
          fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
        rw [eq]
        exact ⟨![1,2,0,1,2,0,2], ![0,0,1,2,0,1,1], ![1,2,0,1,2,0,2,1,2], ![0,0,1,2,0,1,1,0,0], by unfold admissible; decide⟩
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → x = 2 ∨ x = 3 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 2 → ¬ Easy4 2 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 2 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → x = 6 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        have h5 := step
        have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 5 → x ≠ 7 → x ≠ 3 → x ≠ 6 → ¬ Easy4 6 x → ¬ Easy4 x 1 → False := by decide
        have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
        exact step.elim
  · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → ¬ Easy4 6 x → x = 2 ∨ x = 3 := by decide
    have step := rule (f 3) (out 3).1 (out 3).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h2]; exact bad 2)
    rcases step with h3|h3
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → ¬ Easy4 2 x → x = 5 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 5 → ¬ Easy4 5 x → x = 3 ∨ x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → x = 7 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,8,6,2,5,3,7] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,0,1,2], ![0,0,1,1,1,2,0], ![1,2,0,1,2,0,2,1,2], ![0,0,1,2,0,1,1,0,0], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 7 → ¬ Easy4 7 x → x = 3 ∨ x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 3 → ¬ Easy4 3 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 2 → x ≠ 7 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
    · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 3 → ¬ Easy4 3 x → x = 5 ∨ x = 7 := by decide
      have step := rule (f 4) (out 4).1 (out 4).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h3]; exact bad 3)
      rcases step with h4|h4
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 3 → x ≠ 5 → ¬ Easy4 5 x → x = 2 ∨ x = 7 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → x = 7 := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          have h6 := step
          have eq : f = ![1,8,6,3,5,2,7] := by
            funext k
            fin_cases k <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
          rw [eq]
          exact ⟨![1,2,0,2,1,0,2], ![0,0,1,1,0,2,1], ![2,1,0,2,1,2,0,2,1], ![0,0,2,1,0,0,1,1,0], by unfold admissible; decide⟩
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 3 → x ≠ 5 → x ≠ 7 → ¬ Easy4 7 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
      · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 3 → x ≠ 7 → ¬ Easy4 7 x → x = 2 ∨ x = 5 := by decide
        have step := rule (f 5) (out 5).1 (out 5).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h4]; exact bad 4)
        rcases step with h5|h5
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 3 → x ≠ 7 → x ≠ 2 → ¬ Easy4 2 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim
        · have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 8 → x ≠ 6 → x ≠ 3 → x ≠ 7 → x ≠ 5 → ¬ Easy4 5 x → ¬ Easy4 x 1 → False := by decide
          have step := rule (f 6) (out 6).1 (out 6).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h1]; exact inj.ne (by decide)) (by rw [← h2]; exact inj.ne (by decide)) (by rw [← h3]; exact inj.ne (by decide)) (by rw [← h4]; exact inj.ne (by decide)) (by rw [← h5]; exact inj.ne (by decide)) (by rw [← h5]; exact bad 5) (by rw [← h0]; exact bad 6)
          exact step.elim

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma solve4 (f : Fin 7 → Fin 9) (inj : Function.Injective f)
    (out : ∀ k, f k ≠ 0 ∧ f k ≠ 4) (h0 : f 0 = 1) : Works 4 f := by
  by_cases h : ∃ k, Easy4 (f k) (f (k+1))
  · obtain ⟨k,hk⟩ := h
    obtain ⟨e,t,he,r,ok⟩ := certEasy4 _ _ hk
    have hu : ∀ x : Fin 7, Along x (x+1) := by unfold Along; decide
    obtain ⟨c,hc⟩ := certAlong _ _ (hu k)
    refine ⟨c,port k (k+1),e,t,hc,he,r,?_⟩
    intro a
    rw [ok _ (out a).1 (out a).2]
    simp only [port,inj.eq_iff]
  push Not at h
  have bad := h
  have rule : ∀ x : Fin 9, x ≠ 0 → x ≠ 4 → x ≠ 1 → ¬ Easy4 1 x → x = 6 ∨ x = 7 ∨ x = 8 := by decide
  have step := rule (f 1) (out 1).1 (out 1).2 (by rw [← h0]; exact inj.ne (by decide)) (by rw [← h0]; exact bad 0)
  rcases step with h1|h1|h1
  · exact hard4_6 f inj out h0 h1 bad
  · exact hard4_7 f inj out h0 h1 bad
  · exact hard4_8 f inj out h0 h1 bad

private lemma star315 : star 3 1 5 := by
  refine ⟨2, 4, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,2,1,0,2,1,2,1], ![0,1,1,0,2,1,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1], ![0,1,1,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,0], ![2,0,1,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star325 : star 3 2 5 := by
  refine ⟨6, 1, 7, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,1,2,1,0,2,1,2], ![0,2,2,0,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,1,2,0,1,2], ![0,0,0,0,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,0,2,1,0,2,1,0], ![1,0,2,1,0,2,1,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star326 : star 3 2 6 := by
  refine ⟨1, 4, 5, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,2,1], ![2,1,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,0,1,2,1], ![0,1,2,0,0,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,0,2,1,2,0,1,2], ![1,1,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star347 : star 3 4 7 := by
  refine ⟨1, 2, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,0,2,1], ![2,1,0,2,1,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,0,1], ![2,1,0,2,1,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star348 : star 3 4 8 := by
  refine ⟨5, 2, 6, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,0,2,0,2,1,2,0], ![1,0,2,1,1,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,1,2,0,1,2,1], ![0,0,0,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,1,2,0,2,1,0,2], ![0,0,0,0,1,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star358 : star 3 5 8 := by
  refine ⟨2, 1, 4, 6, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,2,1,2], ![0,2,1,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,0,2,1,2,0], ![2,0,1,2,2,1,0,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,0,1,2,0], ![2,0,1,2,0,1,2,0,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star361 : star 3 6 1 := by
  refine ⟨2, 5, 7, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,0,2,1,0,2,1,2], ![1,1,1,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,2,1,0,1,2], ![0,2,1,0,0,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,0], ![2,0,1,2,0,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star371 : star 3 7 1 := by
  refine ⟨4, 5, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,1,2,0,1,2,1,2], ![0,0,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,0,1,2], ![1,2,0,1,1,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,1,2,0,2,1,2,1,0], ![1,0,0,1,1,0,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star372 : star 3 7 2 := by
  refine ⟨1, 4, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,2,1], ![2,1,0,2,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1], ![0,1,1,0,0,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1], ![0,1,1,0,0,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star415 : star 4 1 5 := by
  refine ⟨2, 3, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1], ![0,1,1,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,0,2,1,0,1,2,1,0], ![2,2,1,0,2,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star425 : star 4 2 5 := by
  refine ⟨1, 3, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,0,1,2,1], ![0,1,1,0,0,1,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,0,1,2,1,0], ![1,1,2,0,1,2,0,0,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star426 : star 4 2 6 := by
  refine ⟨3, 1, 5, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,1,2,0,1,2,1,2,1], ![2,2,0,1,2,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,0,2,1,2], ![0,0,1,1,0,2,1,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![1,2,0,2,1,2,0,1,2], ![0,0,1,1,0,0,1,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star436 : star 4 3 6 := by
  refine ⟨1, 2, 5, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2], ![1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,0,1,2], ![1,1,0,2,1,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star437 : star 4 3 7 := by
  refine ⟨1, 2, 5, 6, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2], ![1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,0,1,2], ![1,1,0,2,1,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star458 : star 4 5 8 := by
  refine ⟨1, 2, 3, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,2,1,0,2], ![1,1,0,0,1,1,0,2,1], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star461 : star 4 6 1 := by
  refine ⟨3, 2, 5, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,1,0,2,1,2,1,2,1], ![0,0,2,1,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,1,0,1,2,1], ![2,2,0,1,2,2,2,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,1,2,0,2,1,0,1,2], ![1,2,0,1,1,0,2,2,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star471 : star 4 7 1 := by
  refine ⟨2, 3, 6, 8, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![1,2,0,1,2,1,2,1,2], ![0,0,1,2,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1], ![0,1,1,0,0,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,2,0,1], ![0,1,1,0,0,0,0,1,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star472 : star 4 7 2 := by
  refine ⟨1, 3, 5, 6, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2], ![1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,2,1,2,1,0,2,1], ![0,1,1,0,0,0,2,1,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star482 : star 4 8 2 := by
  refine ⟨1, 3, 5, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![0,2,1,0,2,1,2,1,2], ![1,1,0,2,1,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2], ![1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,0,1], ![0,1,2,0,0,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

private lemma star483 : star 4 8 3 := by
  refine ⟨1, 2, 5, 7, ?_, by decide, ?_, ?_, ?_⟩
  · unfold free; decide
  · refine ⟨?_, ![2,0,1,2,1,2,1,2,1], ![0,1,2,0,0,0,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,2,0,1,2,1,2], ![1,1,0,0,1,2,0,0,0], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide
  · refine ⟨?_, ![0,2,1,0,1,2,1,0,1], ![2,1,0,2,2,0,0,2,2], ?_⟩
    · unfold free; decide
    · unfold admissible free; decide

/- The exceptional pair of crossing short chords produces a cyclic
three-edge cut. Each other placement admits three choices at one port. -/
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
lemma classify (d i j : Fin 9) (hd : d = 3 ∨ d = 4) (hi : i ≠ 0 ∧ i ≠ d)
    (hj : j ≠ 0 ∧ j ≠ d) (hs : i + 3 = j ∨ i + 4 = j) :
    star d i j ∨ (d = 3 ∧ i = 1 ∧ j = 4) ∨ (d = 3 ∧ i = 8 ∧ j = 2) := by
  have cases : (d = 3 ∧ i = 1 ∧ j = 5) ∨
      (d = 3 ∧ i = 2 ∧ j = 5) ∨
      (d = 3 ∧ i = 2 ∧ j = 6) ∨
      (d = 3 ∧ i = 4 ∧ j = 7) ∨
      (d = 3 ∧ i = 4 ∧ j = 8) ∨
      (d = 3 ∧ i = 5 ∧ j = 8) ∨
      (d = 3 ∧ i = 6 ∧ j = 1) ∨
      (d = 3 ∧ i = 7 ∧ j = 1) ∨
      (d = 3 ∧ i = 7 ∧ j = 2) ∨
      (d = 4 ∧ i = 1 ∧ j = 5) ∨
      (d = 4 ∧ i = 2 ∧ j = 5) ∨
      (d = 4 ∧ i = 2 ∧ j = 6) ∨
      (d = 4 ∧ i = 3 ∧ j = 6) ∨
      (d = 4 ∧ i = 3 ∧ j = 7) ∨
      (d = 4 ∧ i = 5 ∧ j = 8) ∨
      (d = 4 ∧ i = 6 ∧ j = 1) ∨
      (d = 4 ∧ i = 7 ∧ j = 1) ∨
      (d = 4 ∧ i = 7 ∧ j = 2) ∨
      (d = 4 ∧ i = 8 ∧ j = 2) ∨
      (d = 4 ∧ i = 8 ∧ j = 3) ∨
      (d = 3 ∧ i = 1 ∧ j = 4) ∨
      (d = 3 ∧ i = 8 ∧ j = 2) := by
    revert d i j; decide
  rcases cases with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · exact .inl star315
  · exact .inl star325
  · exact .inl star326
  · exact .inl star347
  · exact .inl star348
  · exact .inl star358
  · exact .inl star361
  · exact .inl star371
  · exact .inl star372
  · exact .inl star415
  · exact .inl star425
  · exact .inl star426
  · exact .inl star436
  · exact .inl star437
  · exact .inl star458
  · exact .inl star461
  · exact .inl star471
  · exact .inl star472
  · exact .inl star482
  · exact .inl star483
  · exact .inr (.inl ⟨rfl,rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl,rfl⟩)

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
nonagon chords up to a rotation. -/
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

/-- The two consecutive distance-three chords trap a cycle in a set of
five vertices. Its only exits are the two end edges and the middle mate. -/
lemma crossing [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hc : Cut G)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 9 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (h0 : m (v 0) = v 3) (h1 : m (v 1) = v 4) : False := by
  classical
  have hFG : F ≤ G := fun _ _ h => (hG _ _).mpr (Or.inl h)
  have hv' (i : Fin 9) : F.Adj (v i) (v (i-1)) := by
    simpa only [sub_add_cancel] using (av (i-1)).symm
  have localAdj (i : Fin 9) (y : V) (hy : G.Adj (v i) y) :
      y = v (i-1) ∨ y = v (i+1) ∨ y = m (v i) := by
    have p : v (i-1) ≠ m (v i) := fun h => hno _ (h ▸ hv' i)
    have n : v (i+1) ≠ m (v i) := fun h => hno _ (h ▸ av i)
    have pn : v (i-1) ≠ v (i+1) := hv.ne ((by decide : ∀ j : Fin 9, j-1 ≠ j+1) i)
    have eq : ({v (i-1),v (i+1),m (v i)} : Finset V) = G.neighborFinset (v i) := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rw [mem_neighborFinset,hG]
        rcases hz with rfl|rfl|rfl
        · exact Or.inl (hv' i)
        · exact Or.inl (av i)
        · exact Or.inr rfl
      · simp [hreg,p,n,pn]
    have ht := (G.mem_neighborFinset (v i) y).mpr hy
    rw [← eq] at ht
    simpa only [mem_insert,mem_singleton] using ht
  let S : Set V := {v 0,v 1,v 2,v 3,v 4}
  have h03 : G.Adj (v 3) (v 0) := ((hG _ _).mpr (Or.inr h0)).symm
  have inn : Inside G S := by
    let w : G.Walk (v 0) (v 0) :=
      .cons (hFG (av 0)) (.cons (hFG (av 1)) (.cons (hFG (av 2)) (.cons h03 .nil)))
    refine ⟨_,w,?_,?_⟩
    · simp [w,Walk.cons_isCycle_iff,Walk.isPath_def,hv.eq_iff]
    · intro x hx
      simp only [Walk.mem_verts_toSubgraph,w,Walk.support_cons,Walk.support_nil,List.mem_cons,
        List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [S]
  have out : Inside G Sᶜ := by
    let w : G.Walk (u 0) (u 0) := .cons (hFG (au 0)) (.cons (hFG (au 1))
      (.cons (hFG (au 2)) (.cons (hFG (au 3)) (.cons (hFG (au 4)) (.cons (hFG (au 5)) (.cons (hFG (au 6)) .nil))))))
    refine ⟨_,w,?_,?_⟩
    · simp [w,Walk.cons_isCycle_iff,Walk.isPath_def,hu.eq_iff]
    · intro x hx h
      refine Set.disjoint_left.mp hd (show x ∈ Set.range u from ?_) (show x ∈ Set.range v from ?_)
      · simp only [Walk.mem_verts_toSubgraph,w,Walk.support_cons,Walk.support_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
      · simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  let B := ({s(v 0,v 8),s(v 2,m (v 2)),s(v 4,v 5)} : Set (Sym2 V))
  have bound : B.ncard ≤ 3 := by
    apply (Set.ncard_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (Set.ncard_insert_le _ _).trans
    simp
  have h3 : m (v 3) = v 0 := by rw [← h0,hm]
  have h4 : m (v 4) = v 1 := by rw [← h1,hm]
  have bad : 4 ≤ 3 := by
    apply (hc S inn out).trans
    apply le_trans _ bound
    refine Set.ncard_le_ncard ?_ (Set.toFinite B)
    rintro e ⟨x,y,rfl,hx,hy,ha⟩
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · rcases localAdj 0 y ha with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact (hy (Or.inr (Or.inl rfl))).elim
      · exact (hy (Or.inr (Or.inr (Or.inr (Or.inl h0))))).elim
    · rcases localAdj 1 y ha with rfl|rfl|rfl
      · exact (hy (Or.inl rfl)).elim
      · exact (hy (Or.inr (Or.inr (Or.inl rfl)))).elim
      · exact (hy (Or.inr (Or.inr (Or.inr (Or.inr h1))))).elim
    · rcases localAdj 2 y ha with rfl|rfl|rfl
      · exact (hy (Or.inr (Or.inl rfl))).elim
      · exact (hy (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
      · exact Or.inr (Or.inl rfl)
    · rcases localAdj 3 y ha with rfl|rfl|rfl
      · exact (hy (Or.inr (Or.inr (Or.inl rfl)))).elim
      · exact (hy (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
      · exact (hy (Or.inl h3)).elim
    · rcases localAdj 4 y ha with rfl|rfl|rfl
      · exact (hy (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
      · exact Or.inr (Or.inr rfl)
      · exact (hy (Or.inr (Or.inl h4))).elim
  omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma many [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hc : Cut G)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 9 → V) (hu : Function.Injective u) (_hv : Function.Injective v)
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
    (u : Fin 7 → V) (v : Fin 9 → V) (hv : Function.Injective v)
    (av : ∀ i, F.Adj (v i) (v (i+1))) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (A : Finset (Fin 7)) (exc : ∀ i ∈ A, ∃ j, m (u i) = u j)
    (hd : Disjoint (Set.range u) (Set.range v))
    (B : Finset (Fin 9)) (small : B.card ≤ A.card)
    (closed : ∀ i ∈ B, ∃ j ∈ B, m (v i) = v j) :
    ∃ i j, i ∉ B ∧ j ∉ B ∧ (i+3 = j ∨ i+4 = j) ∧ m (v i) = v j := by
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
  have dist : ∀ i j : Fin 9,
      ¬ (i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i) →
      (i+3 = j ∨ i+4 = j) ∨ (j+3 = i ∨ j+4 = i) := by decide
  rcases dist i j sep with step|step
  · exact ⟨i,j,hi,hj,step,hij⟩
  · exact ⟨j,i,hj,hi,step,rev⟩

lemma shift (v : Fin 9 → V) (hv : Function.Injective v)
    (av : ∀ i, F.Adj (v i) (v (i+1))) (a : Fin 9) :
    let w := fun k => v (a+k)
    Function.Injective w ∧ (∀ i, F.Adj (w i) (w (i+1))) ∧ Set.range w = Set.range v := by
  refine ⟨fun _ _ h => add_left_cancel (hv h), ?_, ?_⟩
  · intro i; simpa only [add_assoc] using av (a+i)
  · ext x
    constructor
    · rintro ⟨k,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨k,rfl⟩; exact ⟨k-a,by simp⟩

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

lemma arrange [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hc : Cut G) (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 9 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (ha : m (u 0) = u 3) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) :
    ∃ (w : Fin 9 → V) (d i j : Fin 9), Function.Injective w ∧
      (∀ k, F.Adj (w k) (w (k+1))) ∧ Set.range w = Set.range v ∧
      m (w 0) = w d ∧ m (w i) = w j ∧ (d ≠ 0 ∧ i ≠ 0 ∧ i ≠ d ∧ j ≠ 0 ∧ j ≠ d ∧ i ≠ j) ∧
      star d i j := by
  obtain ⟨a,b,_,_,hs,he⟩ := chord htri m hm hno hG u v hv av parts ∅ (by simp) hd ∅ (by simp) (by simp)
  let w := fun k => v (a+k)
  obtain ⟨hw,aw,rw'⟩ := shift v hv av a
  have step : ∃ d : Fin 9, (d = 3 ∨ d = 4) ∧ m (w 0) = w d := by
    rcases hs with rfl|rfl
    · exact ⟨3,.inl rfl,by simpa [w] using he⟩
    · exact ⟨4,.inr rfl,by simpa [w] using he⟩
  obtain ⟨d,hds,h0⟩ := step
  have hclosed : ∀ l ∈ ({0,d} : Finset (Fin 9)), ∃ r ∈ ({0,d} : Finset (Fin 9)), m (w l) = w r := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact ⟨d,by simp,h0⟩
    · exact ⟨0,by simp,by rw [← h0,hm]⟩
  change Set.range w = Set.range v at rw'
  rw [← rw'] at parts hd
  obtain ⟨i,j,hi,hj,hij,h1⟩ := chord htri m hm hno hG u w hw aw parts {0,3}
    (by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact ⟨_,ha⟩
      · exact ⟨0,by rw [← ha,hm]⟩) hd {0,d}
    (by rcases hds with rfl|rfl <;> decide) hclosed
  simp only [mem_insert,mem_singleton,not_or] at hi hj
  have hn : i ≠ j := (by decide : ∀ a b : Fin 9, a+3 = b ∨ a+4 = b → a ≠ b) i j hij
  refine ⟨w,d,i,j,hw,aw,rw',h0,h1,⟨by rcases hds with rfl|rfl <;> decide,
    hi.1,hi.2,hj.1,hj.2,hn⟩,?_⟩
  rcases classify d i j hds hi hj hij with good|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact good
  · exact (crossing hreg hc m hm hno hG u w hu hw au aw hd h0 h1).elim
  · obtain ⟨hz,az,rz⟩ := shift w hw aw 8
    exact (crossing hreg hc m hm hno hG u (fun k => w (8+k)) hu hz au az
      (by rw [rz]; exact hd) h1 h0).elim


lemma spokes
    (m : V → V) (hm : Function.Involutive m)
    (u : Fin 7 → V) (v : Fin 9 → V) (hu : Function.Injective u) (hv : Function.Injective v)
     (hd : Disjoint (Set.range u) (Set.range v))
    (cross : ∀ a, a ≠ 0 ∧ a ≠ 3 → ∃ k, m (u a) = v k)
    {d i j : Fin 9} (h0 : m (v 0) = v d) (h1 : m (v i) = v j)
    (hne : d ≠ 0 ∧ i ≠ 0 ∧ i ≠ d ∧ j ≠ 0 ∧ j ≠ d ∧ i ≠ j) :
    ∃ f : Fin 9 → Fin 7, (∀ k, free d i j k → (f k ≠ 0 ∧ f k ≠ 3) ∧ m (v k) = u (f k)) ∧
      ∀ a b, free d i j a → free d i j b → a ≠ b → f a ≠ f b := by
  classical
  let T := univ \ ({0,d,i,j} : Finset (Fin 9))
  have hT (k) : k ∈ T ↔ free d i j k := by
    simp [T,free,not_or]
  have five : T.card = 5 := by
    obtain ⟨a,b,c,e,f,g⟩ := hne
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm e, Ne.symm f, g]

  let A := univ \ ({0,3} : Finset (Fin 7))
  have hex (t : A) : ∃ k : T, m (u t) = v k := by
    obtain ⟨k,hk⟩ := cross t (by simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp t.property).2)
    have escape (r : Fin 9) (e : m (v r) = v k) : False :=
      Set.disjoint_left.mp hd ⟨t,hm.injective (hk.trans e.symm)⟩ ⟨r,rfl⟩
    refine ⟨⟨k,(hT k).mpr ?_⟩,hk⟩
    refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl
    · exact escape d (by rw [← h0,hm])
    · exact escape 0 h0
    · exact escape _ (by rw [← h1,hm])
    · exact escape _ h1
  choose g hg using hex
  have inj : Function.Injective g := by
    intro a b e
    apply Subtype.ext
    exact hu (hm.injective (by rw [hg,hg,e]))
  have sur : Function.Surjective g := by
    exact ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj, by rw [Fintype.card_coe,Fintype.card_coe,five]; decide⟩).2
  have exist (k) (h : free d i j k) : ∃ t, (t ≠ 0 ∧ t ≠ 3) ∧ m (v k) = u t := by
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

lemma glue {d i j : Fin 9} (good : star d i j)
    (f : Fin 9 → Fin 7)
    (out : ∀ k, free d i j k → f k ≠ 0 ∧ f k ≠ 3)
    (inj : ∀ a b, free d i j a → free d i j b → a ≠ b → f a ≠ f b) :
    ∃ (c b : Fin 7 → Fin 3) (e t : Fin 9 → Fin 3), admissible c b ∧ admissible e t ∧
      b 0 = b 3 ∧ t 0 = t d ∧ t i = t j ∧ ∀ k, free d i j k → t k = b (f k) := by
  obtain ⟨q,a,b,c,hq,⟨hab,hac,hbc,hqa,hqb,hqc⟩,ha,hb,hc⟩ := good
  have near := partner (f q) (f a) (f b) (f c)
    ⟨out q hq,out a ha.1,out b hb.1,out c hc.1⟩
    ⟨inj a b ha.1 hb.1 hab,inj a c ha.1 hc.1 hac,inj b c hb.1 hc.1 hbc,
      inj q a hq ha.1 hqa,inj q b hq hb.1 hqb,inj q c hq hc.1 hqc⟩
  obtain ⟨r,hr,adj⟩ : ∃ r, permits d i j q r ∧ Near (f q) (f r) := by
    rcases near with h|h|h
    · exact ⟨a,ha,h⟩
    · exact ⟨b,hb,h⟩
    · exact ⟨c,hc,h⟩
  obtain ⟨e,l,he,eq,ol⟩ := certNear (f q) (f r) adj
  obtain ⟨hr,w,t,hw,h0,h1,hk⟩ := hr
  refine ⟨e,l,w,t,he,hw,eq,h0,h1,?_⟩
  intro k hs
  rw [hk k hs,ol _ (out k hs).1 (out k hs).2]
  have agree (l) (hl : free d i j l) : f k = f l ↔ k = l :=
    ⟨fun he => Classical.byContradiction fun hn => inj k l hs hl hn he,congrArg f⟩
  simp only [port,agree q hq,agree r hr]


lemma combine {α : Type} (u : Fin 7 → V) (v : Fin 9 → V)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : Disjoint (Set.range u) (Set.range v))
    (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (a : Fin 7 → α) (b : Fin 9 → α) :
    ∃ f : V → α, (∀ i, f (u i) = a i) ∧ ∀ i, f (v i) = b i := by
  have h : Function.Bijective (Fin.append u v) := by
    refine ⟨Fin.append_injective_iff.mpr ⟨hu,hv,?_⟩,?_⟩
    · intro i j e
      exact Set.disjoint_left.mp hd ⟨i,e⟩ ⟨j,rfl⟩
    · intro x
      rcases parts x with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact ⟨Fin.castAdd 9 i,Fin.append_left ..⟩
      · exact ⟨Fin.natAdd 7 j,Fin.append_right ..⟩
  let e := Equiv.ofBijective (Fin.append u v) h
  refine ⟨fun x => Fin.append a b (e.symm x),?_,?_⟩
  · intro i
    have eq : e (Fin.castAdd 9 i) = u i := Fin.append_left ..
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
    (u : Fin 7 → V) (v : Fin 9 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v)
    (cu bu : Fin 7 → Fin 3) (cv bv : Fin 9 → Fin 3)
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
    · rw [nv,pv']; exact hv.ne ((by decide : ∀ k : Fin 9, k+1 ≠ k-1) k)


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


lemma cycle9 {G : SimpleGraph V} (hFG : F ≤ G) (u : Fin 9 → V)
    (hu : Function.Injective u) (au : ∀ i, F.Adj (u i) (u (i+1))) :
    Inside G (Set.range u) := by
  let w : G.Walk (u 0) (u 0) := (.cons (hFG (au 0)) (.cons (hFG (au 1)) (.cons (hFG (au 2)) (.cons (hFG (au 3)) (.cons (hFG (au 4)) (.cons (hFG (au 5)) (.cons (hFG (au 6)) (.cons (hFG (au 7)) (.cons (hFG (au 8)) .nil)))))))))
  refine ⟨_,w,?_,?_⟩
  · simp [w,Walk.cons_isCycle_iff,Walk.isPath_def,hu.eq_iff]
  · intro x hx
    simp only [Walk.mem_verts_toSubgraph,w,Walk.support_cons,Walk.support_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma fiveLinks [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (hc : Cut G) (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 9 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (ha : m (u 0) = u 3) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ x, Even (S.filter (x∈·)).card) ∧
      (∀ x, Even (T.filter (x∈·)).card) := by
  have hFG : F ≤ G := fun _ _ h => (hG _ _).mpr (.inl h)
  have inn := cycle7 hFG u hu au
  have out : Inside G (Set.range u)ᶜ := by
    obtain ⟨x,p,hp,hx⟩ := cycle9 hFG v hv av
    exact ⟨x,p,hp,fun _ hy hy' => Set.disjoint_left.mp hd hy' (hx hy)⟩
  have cross (k : Fin 7) (hk : k ≠ 0 ∧ k ≠ 3) : ∃ j, m (u k) = v j := by
    rcases parts (m (u k)) with ⟨j,hj⟩|⟨j,hj⟩
    · exact (many hreg hc m hm hno hG u v hu hv au av hd inn out ha k j hk hj.symm).elim
    · exact ⟨j,hj.symm⟩
  obtain ⟨w,d,i,j,hw,aw,rw',h0,h1,ne,good⟩ :=
    arrange hreg hc htri m hm hno hG u v hu hv au av hd ha parts
  rw [← rw'] at parts hd
  have cr (k : Fin 7) (hk : k ≠ 0 ∧ k ≠ 3) : ∃ j, m (u k) = w j := by
    have e : m (u k) ∈ Set.range w := by
      rw [rw']
      obtain ⟨j,hj⟩ := cross k hk
      exact ⟨j,hj.symm⟩
    obtain ⟨j,hj⟩ := e
    exact ⟨j,hj.symm⟩
  obtain ⟨f,hf,inj⟩ := spokes m hm u w hu hw hd cr h0 h1 ne
  obtain ⟨cu,bu,cv,bv,pu,pv,ra,r0,r1,ok⟩ := glue good f (fun k hk => (hf k hk).1) inj
  apply realize hreg m hm hno hG u w hu hw au aw hd parts cu bu cv bv pu pv
  intro b bu' bv'
  have color (k) : b (m (w k)) = b (w k) := by
    by_cases h : free d i j k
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
    rw [h hk hkd hki,hj,bv',bv',r1]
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

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
lemma sevenLinks [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u : Fin 7 → V) (v : Fin 9 → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (au : ∀ i, F.Adj (u i) (u (i+1))) (av : ∀ i, F.Adj (v i) (v (i+1)))
    (hd : Disjoint (Set.range u) (Set.range v))
    (cross : ∀ i, ∃ j, m (u i) = v j) (parts : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ x, Even (S.filter (x∈·)).card) ∧
      (∀ x, Even (T.filter (x∈·)).card) := by
  obtain ⟨a,b,_,_,hs,he⟩ := chord htri m hm hno hG u v hv av parts ∅ (by simp) hd ∅ (by simp) (by simp)
  let w := fun k => v (a+k)
  obtain ⟨hw,aw,rw'⟩ := shift v hv av a
  have step : ∃ d : Fin 9, (d = 3 ∨ d = 4) ∧ m (w 0) = w d := by
    rcases hs with rfl|rfl
    · exact ⟨3,.inl rfl,by simpa [w] using he⟩
    · exact ⟨4,.inr rfl,by simpa [w] using he⟩
  obtain ⟨d,hds,h0⟩ := step
  change Set.range w = Set.range v at rw'
  rw [← rw'] at parts hd
  let T := univ \ ({0,d} : Finset (Fin 9))
  have card : T.card = 7 := by
    unfold T
    rcases hds with rfl|rfl <;> decide
  have hex (k) : ∃ l : T, m (u k) = w l := by
    have e : m (u k) ∈ Set.range w := by
      rw [rw']
      obtain ⟨j,hj⟩ := cross k
      exact ⟨j,hj.symm⟩
    obtain ⟨j,hj⟩ := e
    refine ⟨⟨j,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩,hj.symm⟩
    have escape (r : Fin 9) (eq : m (w r) = w j) : False :=
      Set.disjoint_left.mp hd ⟨k,hm.injective (hj.symm.trans eq.symm)⟩ ⟨r,rfl⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact escape d (by rw [← h0,hm])
    · exact escape 0 h0
  choose g hg using hex
  have inj : Function.Injective g := fun x y e => hu (hm.injective (by rw [hg,hg,e]))
  have sur : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj, by rw [Fintype.card_fin,Fintype.card_coe,card]⟩).2
  obtain ⟨a,ha⟩ := sur ⟨1,by unfold T; rcases hds with rfl|rfl <;> decide⟩
  let z := fun k => u (a+k)
  obtain ⟨hz,az,rz⟩ := shiftU u hu au a
  change Set.range z = Set.range u at rz
  rw [← rz] at parts hd
  let f := fun k => (g (a+k)).val
  have hf : Function.Injective f := fun _ _ e => add_left_cancel (inj (Subtype.ext e))
  have f0 : f 0 = 1 := by simp [f,ha]
  have out (k) : f k ≠ 0 ∧ f k ≠ d := by
    simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp (g (a+k)).property).2
  have sol : Works d f := by
    rcases hds with rfl|rfl
    · exact solve3 f hf out f0
    · exact solve4 f hf out f0
  obtain ⟨cu,bu,cv,bv,pu,pv,r0,ok⟩ := sol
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
  obtain ⟨l,hl⟩ := sur ⟨k,mem_sdiff.mpr ⟨mem_univ _,by simp [hk,hk']⟩⟩
  have e : m (z (l-a)) = w k := by
    unfold z
    rw [add_sub_cancel, hg,hl]
  have h := color (l-a)
  rw [e] at h
  rw [← e,hm,e]
  exact h.symm
end Nonagon

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V inst dec G F hdec m rs hcyc hdis hspan _ hm _ hno hG htri hreg hcut hbad hrs
  obtain ⟨p, q, rfl⟩ : ∃ p q, rs = [p,q] := by
    obtain _ | ⟨p, _ | ⟨q, _ | ⟨r,t⟩⟩⟩ := rs <;> simp_all
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hrs
  obtain ⟨u, hu, au, ru⟩ := Nonagon.indexCycle (n := 7) (hcyc p (by simp)) hrs.1
  obtain ⟨v, hv, av, rv⟩ := Nonagon.indexCycle (n := 9) (hcyc q (by simp)) hrs.2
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
    have sep := Nonagon.far htri (show F ≤ G from fun _ _ he => (hG _ _).mpr (.inl he))
      au ((hG _ _).mpr (.inr hab)) (by rw [← hab]; exact hno _)
    have dist : ∀ i j : Fin 7,
        ¬ (i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i) →
        i+3 = j ∨ j+3 = i := by decide
    obtain ⟨k,hk⟩ : ∃ k, m (u k) = u (k+3) := by
      rcases dist a b sep with e|e
      · exact ⟨a,by rw [e,hab]⟩
      · exact ⟨b,by rw [e,← hab,hm]⟩
    obtain ⟨hz,az,rz⟩ := Nonagon.shiftU u hu au k
    rw [← rz] at parts hd
    exact Nonagon.fiveLinks hreg hcut htri m hm hno hG (fun i => u (k+i)) v hz hv az av
      hd (by simpa using hk) parts
  · push Not at h
    apply Nonagon.sevenLinks hreg htri m hm hno hG u v hu hv au av hd _ parts
    intro k
    rcases parts (m (u k)) with ⟨j,hj⟩|⟨j,hj⟩
    · exact (h _ _ hj.symm).elim
    · exact ⟨j,hj.symm⟩
