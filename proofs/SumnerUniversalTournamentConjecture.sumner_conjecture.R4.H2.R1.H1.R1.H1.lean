import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Proof of step SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H1.R1.H1.
Credit: @Stefano299. The rooted greedy embedding `emb` and the leaf matching below follow the
merged proof of this step (itself adapted from the merged proof of R1.H2, near-regular tournaments).

**Theorem.** Let `G` be a tournament on `2n - 2` vertices in which every vertex has out-degree and
in-degree at least `n - 3`, and let `D` be an oriented tree on `n` vertices with at least 5 leaves.
Then `D` embeds in `G`. The step only uses the out-degree band `[n - 3, n]` and `k ≥ 5` leaves.

**Proof.** Let `L` be the leaves (`k = #L`); every leaf `l` has a unique neighbour, its parent
`par l`, which is not a leaf. The type of a leaf is whether it is an out-leaf of its parent. Pick a
leaf `l₀`, sharing parent and type with another leaf if some two leaves do. By averaging there is a
vertex `x` with at least `n - 1` neighbours of the type of `l₀`; embed the tree `D - L` greedily
(minimum semi-degree `n - 3`) with `par l₀ ↦ x`. Every parent image has at least `k - 2` free
neighbours of the right type, and `x` has at least `k`. Match the leaves to free vertices by
Hall's theorem: a set `S` of leaves containing a leaf of the slot of `l₀` has at least `k ≥ #S`
candidates; any other `S` with `#S ≤ k - 2` is fine; and if `#S = k - 1` with fewer than `#S`
candidates, then every parent image of a leaf of `S` beats (or is beaten by) every other image,
and two leaves of `S` of the same type, which have distinct parents, give two vertices that beat
each other.
-/

namespace ProofWork.SumnerAlmostRegular

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

lemma emb {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hirr : ∀ v, ¬ G.Adj v v) {d : ℕ} (hdeg : ∀ v, d ≤ #{u | G.Adj v u} ∧ d ≤ #{u | G.Adj u v}) :
    ∀ m ≤ d, ∀ {W : Type} [Fintype W] (D : Digraph W), Fintype.card W = m + 1 → IsOrientedTree D →
      ∀ r v0, ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  classical
  intro m
  induction m with
  | zero =>
    rintro - W _ D hW ⟨T, -, hO⟩ r v0
    have h := Fintype.card_le_one_iff.1 hW.le
    exact ⟨⟨fun _ => v0, fun {a b} e => (T.ne_of_adj (hO.1 a b e) (h a b)).elim⟩, fun a b _ => h a b, rfl⟩
  | succ m ih =>
    rintro hm W _ D hW ⟨T, hT, hO⟩ r v0
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨l1, l2, h12, h1, h2⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨l, hr, hl⟩ : ∃ l, r ≠ l ∧ T.degree l = 1 :=
      if h : r = l1 then ⟨l2, h ▸ h12, h2⟩ else ⟨l1, h, h1⟩
    obtain ⟨p, hp, hu⟩ := degree_eq_one_iff_existsUnique_adj.1 hl
    have hS : Fintype.card ({l}ᶜ : Set W) = m + 1 := by rw [Fintype.card_compl_set]; simp [hW]
    obtain ⟨f, hf, hfr⟩ := ih (by omega) (⟨fun a b => D.Adj a.1 b.1⟩ : Digraph ({l}ᶜ : Set W)) hS
      ⟨_, ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩,
        fun a b => hO.1 a b, fun a b => hO.2 a b⟩ ⟨r, hr⟩ v0
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card
      (s := (univ.image f).erase (f ⟨p, hp.ne'⟩))
      (t := {u | if D.Adj l p then G.Adj u (f ⟨p, hp.ne'⟩) else G.Adj (f ⟨p, hp.ne'⟩) u}) (by
        have := card_image_le (s := univ) (f := f)
        have := hdeg (f ⟨p, hp.ne'⟩)
        rw [card_univ, hS] at *
        rw [card_erase_of_mem (mem_image_of_mem f (mem_univ _))]
        by_cases h : D.Adj l p <;> simp [h] <;> omega)
    simp only [mem_filter, mem_univ, true_and] at hz
    have h3 : ∀ w, f w ≠ z := fun w e => hz' (mem_erase.2 ⟨by rintro rfl; simp [hirr] at hz,
      e ▸ mem_image_of_mem f (mem_univ w)⟩)
    refine ⟨⟨fun w => if h : w = l then z else f ⟨w, h⟩, fun {a b} e => ?_⟩, fun a b e => ?_,
      by simp [hr, hfr]⟩
    · by_cases ha : a = l
      · subst ha
        obtain rfl := hu b (hO.1 _ _ e)
        simpa [hp.ne', e] using hz
      by_cases hb : b = l
      · subst hb
        obtain rfl := hu a (hO.1 _ _ e).symm
        simpa [ha, (hO.2 _ _ hp.symm).1 e] using hz
      simpa [ha, hb] using f.map_adj' (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) e
    · by_cases ha : a = l <;> by_cases hb : b = l <;> simp [ha, hb, hf.eq_iff] at e ⊢
      exacts [(h3 _ e.symm).elim, (h3 _ e).elim, congrArg Subtype.val e]

lemma exv {V : Type} [Fintype V] (h0 : Nonempty V) (R : V → V → Prop) [DecidableRel R] (k : ℕ)
    (h : ∀ x, #{y | R x y} + #{y | R y x} = 2 * k + 1) : ∃ x, k + 1 ≤ #{y | R x y} := by
  by_contra h'
  push Not at h'
  have := sum_lt_sum_of_nonempty univ_nonempty fun x (_ : x ∈ univ) =>
    (by have := h x; have := h' x; omega : #{y | R x y} < #{y | R y x})
  simp only [card_filter] at this
  rw [sum_comm] at this
  exact lt_irrefl _ this

end ProofWork.SumnerAlmostRegular

open Finset SimpleGraph ProofWork.SumnerAlmostRegular in
theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1.H1 := by
  intro n hn ih W _ _ D _ hW hD hk _ hint V _ _ G _ hV hG _ _ _ hb
  obtain ⟨T, hT, hO⟩ := hD
  have hasD : ∀ u v, D.Adj u v → ¬D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).1 h
  have hasG : ∀ u v, G.Adj u v → ¬G.Adj v u := fun u v h => (hG.2 u v fun e => hG.1 u (e ▸ h)).1 h
  have hio : ∀ x, #{y | G.Adj x y} + #{y | G.Adj y x} = 2 * n - 3 := fun x => by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ => hasG x y), ← filter_or,
      show ({y | G.Adj x y ∨ G.Adj y x} : Finset V) = univ.erase x by
        ext y
        by_cases h : y = x
        · simp [h, hG.1]
        · simpa [h] using or_iff_not_imp_left.2 (hG.2 y x h).2,
      card_erase_of_mem (mem_univ x), card_univ, hV]
    omega
  have hdeg : ∀ v, n - 3 ≤ #{u | G.Adj v u} ∧ n - 3 ≤ #{u | G.Adj u v} := fun v => by
    have := hb v; have := hio v; omega
  set L : Finset W := {w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  have : ∀ l ∈ L, ∃ p, ∀ z, (D.Adj l z ∨ D.Adj z l ↔ z = p) := fun l hl => by
    obtain ⟨p, hp⟩ := card_eq_one.1 (mem_filter.1 hl).2
    exact ⟨p, fun z => by simpa using Finset.ext_iff.1 hp z⟩
  choose! par hpar using this
  have hpL : ∀ l ∈ L, par l ∉ L := by
    intro l hl hp
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card (s := {l, par l}) (t := univ)
      (by rw [card_univ, hW]; have := card_le_two (a := l) (b := par l); omega)
    obtain ⟨d, -, h1, h2⟩ := (hT.connected.preconnected l w).some.exists_boundary_dart {l, par l}
      (by simp) (by simpa using hw)
    have h3 := or_iff_not_imp_right.2 (hO.2 _ _ d.adj).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1 h2
    rcases h1 with h1 | h1 <;> rw [h1] at h3
    · exact h2.2 ((hpar l hl _).1 h3)
    · exact h2.1 (((hpar _ hp _).1 h3).trans ((hpar _ hp l).1 ((hpar l hl _).2 rfl).symm).symm)
  obtain ⟨l0, hl0, hJ⟩ : ∃ l0 ∈ L, (∃ l2 ∈ L, par l0 = par l2 ∧
      (D.Adj (par l0) l0 ↔ D.Adj (par l2) l2) ∧ l0 ≠ l2) ∨
      ∀ l1 ∈ L, ∀ l2 ∈ L, par l1 = par l2 → (D.Adj (par l1) l1 ↔ D.Adj (par l2) l2) → l1 = l2 := by
    by_cases h : ∀ l1 ∈ L, ∀ l2 ∈ L, par l1 = par l2 → (D.Adj (par l1) l1 ↔ D.Adj (par l2) l2) → l1 = l2
    · obtain ⟨l0, h0⟩ := card_pos.1 (by omega : 0 < #L)
      exact ⟨l0, h0, .inr h⟩
    · push Not at h
      obtain ⟨l0, h0, h⟩ := h
      exact ⟨l0, h0, .inl h⟩
  obtain ⟨x, hx⟩ := exv (Fintype.card_pos_iff.1 (by omega))
    (fun u v => if D.Adj (par l0) l0 then G.Adj u v else G.Adj v u) (n - 2)
    fun x => by have := hio x; by_cases o : D.Adj (par l0) l0 <;> simp [o] <;> omega
  have hc : ∀ l : L, par l ∈ Lᶜ := fun l => mem_compl.2 (hpL l l.2)
  have : Nonempty (Lᶜ : Finset W) := ⟨⟨_, hc ⟨l0, hl0⟩⟩⟩
  obtain ⟨DA, hle, hDA⟩ :=
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.exists_orientedTree_of_acyclic
    (⟨fun a b => D.Adj a.1 b.1⟩ : Digraph (Lᶜ : Finset W)) (hT.isAcyclic.induce (Lᶜ : Finset W))
    ⟨fun a b => hO.1 a b, fun a b => hO.2 a b⟩
  obtain ⟨f, hf, hfx⟩ := emb hG.1 hdeg (#Lᶜ - 1) (by rw [card_compl, hW]; omega) DA
    (by rw [Fintype.card_coe, card_compl, hW]; omega) hDA ⟨par l0, hc ⟨l0, hl0⟩⟩ x
  let t : L → Finset V := fun l => {y | (∀ a, f a ≠ y) ∧
    if D.Adj (par l) l then G.Adj (f ⟨par l, hc l⟩) y else G.Adj y (f ⟨par l, hc l⟩)}
  have hK : ∀ l : L, ∀ S : Finset (Lᶜ : Finset W), (∀ b ∈ S, ¬(if D.Adj (par l) l then G.Adj (f ⟨par l, hc l⟩) (f b)
      else G.Adj (f b) (f ⟨par l, hc l⟩))) → #{y | if D.Adj (par l) l then G.Adj (f ⟨par l, hc l⟩) y
      else G.Adj y (f ⟨par l, hc l⟩)} + #S ≤ #(t l) + (n - #L) := by
    intro l S hS
    have h1 := card_le_card (s := {y | if D.Adj (par l) l then G.Adj (f ⟨par l, hc l⟩) y
      else G.Adj y (f ⟨par l, hc l⟩)}) (t := t l ∪ Sᶜ.image f) fun y hy => by
      simp only [t, mem_union, mem_filter, mem_univ, true_and, mem_image, mem_compl] at hy ⊢
      by_cases h : ∀ a, f a ≠ y
      · exact .inl ⟨h, hy⟩
      push Not at h
      obtain ⟨a, rfl⟩ := h
      exact .inr ⟨a, fun ha => hS a ha hy, rfl⟩
    have h2 := card_union_le (t l) (Sᶜ.image f)
    have h3 := card_image_le (s := Sᶜ) (f := f)
    have h4 := card_le_univ S
    simp only [card_compl, Fintype.card_coe, hW] at h3 h4
    omega
  have hR : ∀ l : L, n - 3 ≤ #{y | if D.Adj (par l) l then G.Adj (f ⟨par l, hc l⟩) y
      else G.Adj y (f ⟨par l, hc l⟩)} := fun l => by
    have := hdeg (f ⟨par l, hc l⟩); by_cases o : D.Adj (par l) l <;> simp [o] <;> omega
  have hgd : ∀ l : L, par l = par l0 → (D.Adj (par l) l ↔ D.Adj (par l0) l0) → #L ≤ #(t l) := by
    intro l hp ho
    have e : ∀ h, f ⟨par l, h⟩ = x := hp ▸ fun _ => hfx
    have := hK l {⟨par l, hc l⟩} (by simp [hG.1])
    rw [e, card_singleton] at this
    by_cases o : D.Adj (par l0) l0 <;> simp [o, ho] at this hx <;> omega
  obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    have hsL : #s ≤ #L := by simpa using card_le_univ s
    by_cases hgood : ∃ l ∈ s, par l = par l0 ∧ (D.Adj (par l) l ↔ D.Adj (par l0) l0)
    · obtain ⟨l, hl, hp, ho⟩ := hgood
      exact hsL.trans ((hgd l hp ho).trans (card_le_card (subset_biUnion_of_mem t hl)))
    have hl0s : (⟨l0, hl0⟩ : L) ∉ s := fun h => hgood ⟨_, h, rfl, Iff.rfl⟩
    have hs1 : #s < #L := by simpa using card_lt_univ_of_notMem hl0s
    by_cases hsmall : #s + 2 ≤ #L
    · have h1 := hK l {⟨par l, hc l⟩} (by simp [hG.1])
      rw [card_singleton] at h1
      have := card_le_card (subset_biUnion_of_mem t hl)
      have := hR l
      omega
    rcases hJ with ⟨l2, h2, hp, ho, hne⟩ | hJ
    · have h3 : (⟨l2, h2⟩ : L) ∉ s := fun h => hgood ⟨_, h, hp.symm, ho.symm⟩
      have h4 : (⟨l0, hl0⟩ : L) ∉ insert ⟨l2, h2⟩ s := by simp [hne, hl0s]
      have := card_le_univ (insert (⟨l0, hl0⟩ : L) (insert ⟨l2, h2⟩ s))
      rw [card_insert_of_notMem h4, card_insert_of_notMem h3, Fintype.card_coe] at this
      omega
    by_contra hlt
    push Not at hlt
    have key : ∀ l ∈ s, ∀ l' : L, par l ≠ par l' → if D.Adj (par l) l then
        G.Adj (f ⟨par l, hc l⟩) (f ⟨par l', hc l'⟩) else G.Adj (f ⟨par l', hc l'⟩) (f ⟨par l, hc l⟩) := by
      intro l hl l' hp
      by_contra h
      have h1 := hK l {⟨par l, hc l⟩, ⟨par l', hc l'⟩} (by simpa [hG.1] using h)
      rw [card_pair (show (⟨par l, hc l⟩ : (Lᶜ : Finset W)) ≠ ⟨par l', hc l'⟩ by simpa using hp)] at h1
      have := card_le_card (subset_biUnion_of_mem t hl)
      have := hR l
      omega
    obtain ⟨l1, h1, l2, h2, hne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := s)
      (t := (univ : Finset Bool)) (f := fun l : L => decide (D.Adj (par l) l)) (by simp; omega) fun _ _ => mem_univ _
    have hp : par l1 ≠ par l2 := fun h => hne (Subtype.ext (hJ _ l1.2 _ l2.2 h (by simpa using e)))
    have k1 := key l1 h1 l2 hp
    have k2 := key l2 h2 l1 hp.symm
    have := hasG (f ⟨par l1, hc l1⟩) (f ⟨par l2, hc l2⟩)
    simp only [decide_eq_decide] at e
    split_ifs at k1 k2 <;> tauto
  have hP : ∀ l a, f a ≠ g l := fun l => (mem_filter.1 (hgt l)).2.1
  refine ⟨⟨fun w => if h : w ∈ L then g ⟨w, h⟩ else f ⟨w, mem_compl.2 h⟩, fun {u v} e => ?_⟩,
    fun u v e => ?_⟩
  · by_cases hu : u ∈ L
    · obtain rfl := (hpar u hu v).1 (.inl e)
      simpa [hu, hpL u hu, hasD _ _ e] using (mem_filter.1 (hgt ⟨u, hu⟩)).2.2
    by_cases hv : v ∈ L
    · obtain rfl := (hpar v hv u).1 (.inr e)
      simpa [hu, hv, e] using (mem_filter.1 (hgt ⟨v, hv⟩)).2.2
    simpa [hu, hv] using f.map_adj' (hle ⟨u, mem_compl.2 hu⟩ ⟨v, mem_compl.2 hv⟩ e)
  · by_cases hu : u ∈ L <;> by_cases hv : v ∈ L <;> simp [hu, hv] at e
    exacts [congrArg Subtype.val (hg e), (hP _ _ e.symm).elim, (hP _ _ e).elim,
      congrArg Subtype.val (hf e)]
