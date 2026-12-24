import FormalConjectures.ErdosProblems.«568»

/-!
# A sparse packing reduction for Erdős 568

The red and blue graphs are complementary. Work with an edge budget measured
by the sum of degrees. Induct on the maximum size of a red clique, passing to
one red neighbourhood if it is sufficiently large. Otherwise use a large
part of small internal maximum degree. Delete low degree vertices from the
target and restore them after embedding the core. The tree bound is unused.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos568_erdos_568_R2

/-- A defective colouring bound. A largest part in a partition into b colours
minimising the number of monochromatic edges satisfies this. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (R : SimpleGraph W) [DecidableRel R.Adj] (b m : ℕ),
    0 < b → (∀ x, R.degree x ≤ b * m) →
    ∃ s : Finset W, Fintype.card W ≤ b * s.card ∧
      ∀ x ∈ s, (s.filter (R.Adj x)).card ≤ m

/-- The remaining sparse packing problem. The same threshold t bounds the
relative red degree and the minimum degree of the target from opposite sides.
It can be chosen as large as desired before the edge budget is specified. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∃ a > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ a * (n : ℝ) ^ 2) →
    ∀ L : ℕ, ∃ t ≥ L, ∀ (m : ℕ) (U W : Type) [Fintype U] [Fintype W]
        (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj],
      (∑ x, H.degree x) ≤ m → (∀ x, t ≤ H.degree x) →
      (t + 1) * m ≤ Fintype.card W → (∀ x, R.degree x ≤ m) →
      G.IsContained R ∨ H.IsContained Rᶜ

variable {V U W : Type} [Fintype V] [Fintype U] [Fintype W]

omit [Fintype U] in
lemma restrict_degree (H : SimpleGraph U) [DecidableRel H.Adj]
    (s : Finset U) (x : (s : Set U)) :
    (H.induce (s : Set U)).degree x = (s.filter (H.Adj x.val)).card := by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨y.property, induce_adj.mp ((mem_neighborFinset _ _ _).mp hy)⟩
  · intro y _ z _ eq
    exact Subtype.ext eq
  · intro y hy
    exact ⟨⟨y, (mem_filter.mp hy).1⟩,
      (mem_neighborFinset _ _ _).mpr (induce_adj.mpr (mem_filter.mp hy).2), rfl⟩

lemma restrict_sum (H : SimpleGraph U) [DecidableRel H.Adj] (s : Finset U) :
    (∑ x, (H.induce (s : Set U)).degree x) ≤ ∑ x, H.degree x := by
  calc
    _ ≤ ∑ x : (s : Set U), H.degree x.val := by
      refine sum_le_sum fun x _ => ?_
      rw [restrict_degree, ← card_neighborFinset_eq_degree]
      exact card_le_card fun y hy => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hy).2
    _ = ∑ x ∈ s, H.degree x := sum_finset_coe (fun x => H.degree x) s
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)

omit [Fintype U] [Fintype W] in
lemma lift_blue (H : SimpleGraph U) (R : SimpleGraph W) (s : Finset W)
    (h : H.IsContained (R.induce (s : Set W))ᶜ) : H.IsContained Rᶜ := by
  obtain ⟨f⟩ := h
  refine ⟨⟨⟨fun x => (f x).val, ?_⟩, ?_⟩⟩
  · intro x y hxy
    obtain ⟨hne, hred⟩ := (compl_adj _ _ _).mp (f.toHom.map_rel' hxy)
    exact (compl_adj _ _ _).mpr ⟨fun he => hne (Subtype.ext he), fun a => hred (induce_adj.mpr a)⟩
  · intro x y he
    exact f.injective' (Subtype.ext he)

omit [Fintype U] in
lemma free_image (R : SimpleGraph W) [DecidableRel R.Adj]
    {t m : ℕ} (hN : (t + 1) * m ≤ Fintype.card W) (hd : ∀ y, R.degree y ≤ m)
    (f : U → W) (s a : Finset U) (hs : s.card < m) (ha : a.card ≤ t) :
    ∃ w : W, w ∉ s.image f ∧ ∀ y ∈ a, ¬ R.Adj (f y) w := by
  let B := a.biUnion fun y => R.neighborFinset (f y)
  have hb : B.card ≤ t * m := by
    calc
      _ ≤ ∑ y ∈ a, (R.neighborFinset (f y)).card := card_biUnion_le
      _ ≤ ∑ _y ∈ a, m := sum_le_sum fun y _ => hd (f y)
      _ = a.card * m := by simp
      _ ≤ _ := Nat.mul_le_mul_right m ha
  have hc : (s.image f ∪ B).card < (univ : Finset W).card := by
    have hi : (s.image f).card ≤ s.card := card_image_le
    rw [card_univ]
    rw [Nat.add_mul, one_mul] at hN
    exact lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨w, fun h => hw (mem_union_left _ h), ?_⟩
  exact fun y hy adj => hw (mem_union_right _ (mem_biUnion.mpr
    ⟨y, hy, (mem_neighborFinset _ _ _).mpr adj⟩))

omit [Fintype U] in
lemma extend_one (H : SimpleGraph U) [DecidableRel H.Adj] (R : SimpleGraph W) [DecidableRel R.Adj]
    {t m : ℕ} (hN : (t + 1) * m ≤ Fintype.card W) (hd : ∀ y, R.degree y ≤ m)
    {s : Finset U} {x : U} (hx : x ∈ s) (hs : s.card ≤ m)
    (hl : (s.filter (H.Adj x)).card < t)
    (f : U → W) (hi : Set.InjOn f (↑(s.erase x) : Set U))
    (he : ∀ u ∈ s.erase x, ∀ v ∈ s.erase x, H.Adj u v → Rᶜ.Adj (f u) (f v)) :
    ∃ g : U → W, Set.InjOn g (↑s : Set U) ∧
      ∀ u ∈ s, ∀ v ∈ s, H.Adj u v → Rᶜ.Adj (g u) (g v) := by
  obtain ⟨w, hw, hw'⟩ := free_image R hN hd f (s.erase x) (s.filter (H.Adj x))
    (lt_of_lt_of_le (card_erase_lt_of_mem hx) hs) hl.le
  let g : U → W := fun y => if y = x then w else f y
  have keep (y : U) (hy : y ≠ x) : g y = f y := if_neg hy
  have fresh (y : U) (hy : y ∈ s) (hne : y ≠ x) : g y ≠ g x := by
    rw [keep y hne, show g x = w from if_pos rfl]
    exact fun e => hw (mem_image.mpr ⟨y, mem_erase.mpr ⟨hne, hy⟩, e⟩)
  have newEdge (y : U) (hy : y ∈ s) (a : H.Adj x y) : Rᶜ.Adj (g y) (g x) := by
    refine (compl_adj _ _ _).mpr ⟨fresh y hy a.ne.symm, ?_⟩
    rw [keep y a.ne.symm, show g x = w from if_pos rfl]
    exact hw' y (mem_filter.mpr ⟨hy, a⟩)
  refine ⟨g, ?_, ?_⟩
  · intro u hu v hv h
    by_cases hux : u = x
    · subst u
      by_contra hne
      exact fresh v hv (Ne.symm hne) h.symm
    by_cases hvx : v = x
    · subst v
      exact (fresh u hu hux h).elim
    rw [keep u hux, keep v hvx] at h
    exact hi (mem_erase.mpr ⟨hux, hu⟩) (mem_erase.mpr ⟨hvx, hv⟩) h
  · intro u hu v hv a
    by_cases hux : u = x
    · subst u
      exact (newEdge v hv a).symm
    by_cases hvx : v = x
    · subst v
      exact newEdge u hu a.symm
    rw [keep u hux, keep v hvx]
    exact he u (mem_erase.mpr ⟨hux, hu⟩) v (mem_erase.mpr ⟨hvx, hv⟩) a

lemma embed_core (H : SimpleGraph U) [DecidableRel H.Adj]
    (R : SimpleGraph W) [DecidableRel R.Adj]
    {t m : ℕ} (hm : 0 < m) (hu : Fintype.card U ≤ m)
    (hN : (t + 1) * m ≤ Fintype.card W) (hd : ∀ y, R.degree y ≤ m)
    (core : ∀ s : Finset U, (∀ x ∈ s, t ≤ (s.filter (H.Adj x)).card) →
        (H.induce (s : Set U)).IsContained Rᶜ) :
    H.IsContained Rᶜ := by
  have hex : 0 < Fintype.card W := lt_of_lt_of_le (by positivity) hN
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hex
  have aux (s : Finset U) : ∃ f : U → W, Set.InjOn f (↑s : Set U) ∧
      ∀ u ∈ s, ∀ v ∈ s, H.Adj u v → Rᶜ.Adj (f u) (f v) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hh : ∀ x ∈ s, t ≤ (s.filter (H.Adj x)).card
      · obtain ⟨g⟩ := core s hh
        let f : U → W := fun u => if hu : u ∈ s then g ⟨u, hu⟩ else w
        have hf (x : U) (hx : x ∈ s) : f x = g ⟨x, hx⟩ := dif_pos hx
        refine ⟨f, ?_, ?_⟩
        · intro x hx y hy he
          rw [hf x hx, hf y hy] at he
          exact congrArg Subtype.val (g.injective' he)
        · intro x hx y hy hxy
          rw [hf x hx, hf y hy]
          exact g.toHom.map_rel' (induce_adj.mpr hxy)
      · push Not at hh
        obtain ⟨x, hx, hl⟩ := hh
        obtain ⟨f, hi, he⟩ := ih (s.erase x) (erase_ssubset hx)
        exact extend_one H R hN hd hx ((card_le_univ s).trans hu) hl f hi he
  obtain ⟨f, hi, he⟩ := aux univ
  exact ⟨⟨⟨f, fun {x y} h => he x (mem_univ x) y (mem_univ y) h⟩,
    fun {x y} eq => hi (mem_univ x) (mem_univ y) eq⟩⟩

lemma shrink_clique (R : SimpleGraph W) [DecidableRel R.Adj] {k : ℕ}
    (hc : ∀ q : Finset W, R.IsClique (q : Set W) → q.card ≤ k + 1) (x : W) :
    ∀ q : Finset (↑(R.neighborFinset x) : Set W),
      (R.induce (↑(R.neighborFinset x) : Set W)).IsClique
        (q : Set (↑(R.neighborFinset x) : Set W)) → q.card ≤ k := by
  intro q hq
  let a : Finset W := q.image Subtype.val
  have adj (z : W) (hz : z ∈ a) : R.Adj x z := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    exact (mem_neighborFinset _ _ _).mp y.property
  have hxa : x ∉ a := fun h => (adj x h).ne rfl
  have hcl : R.IsClique (↑(insert x a) : Set W) := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hu
    · exact adj v ((mem_insert.mp hv).resolve_left huv.symm)
    rcases mem_insert.mp hv with rfl | hv
    · exact (adj u hu).symm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact induce_adj.mp (hq hi hj (fun e => huv (congrArg Subtype.val e)))
  have h := hc _ hcl
  rw [card_insert_of_notMem hxa,
    show a.card = q.card from card_image_of_injective q Subtype.val_injective] at h
  exact Nat.le_of_succ_le_succ h

omit [Fintype W] in
lemma bound_clique (G : SimpleGraph V) (R : SimpleGraph W) (h : ¬ G.IsContained R) :
    ∀ s : Finset W, R.IsClique (s : Set W) → s.card ≤ Fintype.card V := by
  intro s hs
  by_contra! hlt
  have he : Fintype.card V ≤ Fintype.card (s : Set W) := by
    simpa using hlt.le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le he
  apply h
  refine ⟨⟨⟨fun x => (f x).val, ?_⟩, ?_⟩⟩
  · intro x y a
    exact hs (f x).property (f y).property (fun e => a.ne (f.injective (Subtype.ext e)))
  · intro x y eq
    exact f.injective (Subtype.ext eq)

set_option maxHeartbeats 800000 in
/-- A large neighbourhood reduces the clique bound. A small maximum degree
can instead be normalized, after which embedding a high minimum-degree core
is sufficient. This argument does not assume the tree Ramsey bound. -/
lemma uniform (part : H1) (pack : H2) (G : SimpleGraph V)
    (hK : ∃ a > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ a * (n : ℝ) ^ 2)
    (k : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ (m : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj],
      0 < m → Fintype.card U ≤ m → (∑ x, H.degree x) ≤ m →
      b * m ≤ Fintype.card W → ¬ G.IsContained R →
      (∀ q : Finset W, R.IsClique (q : Set W) → q.card ≤ k) → H.IsContained Rᶜ := by
  obtain ⟨t, _, hp⟩ := pack V G hK 3
  induction k with
  | zero =>
    refine ⟨1, Nat.one_pos, ?_⟩
    intro m U W _ _ H R _ _ hm _ _ hw _ hc
    obtain ⟨z⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by simpa using hm) hw)
    have hz : R.IsClique (↑({z} : Finset W) : Set W) := by
      intro u hu v hv hne
      exact (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
    simpa using hc _ hz
  | succ k ih =>
    obtain ⟨b, hb, hbnd⟩ := ih
    refine ⟨b * (t + 1), by positivity, ?_⟩
    intro m U W _ _ H R _ _ hm hu he hw hG hc
    have avoid (s : Finset W) : ¬ G.IsContained (R.induce (s : Set W)) :=
      fun h => hG (h.trans (SimpleGraph.Embedding.induce (s : Set W)).isContained)
    by_cases hd : ∀ x, R.degree x ≤ b * m
    · obtain ⟨s, hs, hsdeg⟩ := part W R b m hb hd
      have hsize : (t + 1) * m ≤ Fintype.card (s : Set W) := by
        rw [show Fintype.card (s : Set W) = s.card by simp]
        exact Nat.le_of_mul_le_mul_left (by rw [← Nat.mul_assoc]; exact hw.trans hs) hb
      have hdeg : ∀ x, (R.induce (s : Set W)).degree x ≤ m := by
        intro x
        rw [restrict_degree]
        exact hsdeg x.val x.property
      apply lift_blue H R s
      refine embed_core H _ hm hu hsize hdeg ?_
      intro q hq
      refine (hp m (q : Set U) (s : Set W) (H.induce (q : Set U)) (R.induce (s : Set W))
        ((restrict_sum H q).trans he) ?_ hsize hdeg).resolve_left (avoid s)
      intro x
      rw [restrict_degree]
      exact hq x.val x.property
    · push Not at hd
      obtain ⟨x, hx⟩ := hd
      let s := R.neighborFinset x
      have hsize : b * m ≤ Fintype.card (s : Set W) := by
        rw [show Fintype.card (s : Set W) = s.card by simp]
        exact hx.le
      apply lift_blue H R s
      exact hbnd m U (s : Set W) H (R.induce (s : Set W)) hm hu he hsize (avoid s)
        (shrink_clique R hc x)

theorem main : H1 → H2 → type_of% @Erdos568.erdos_568 := by
  intro part pack V _ G _ hK
  obtain ⟨b, hb, hu⟩ := uniform part pack G hK (Fintype.card V)
  refine ⟨(b : ℝ) * 2, by positivity, ?_⟩
  intro n H _ hn
  let m := 2 * H.edgeSet.ncard
  have hd : (∑ x, H.degree x) = m := by
    rw [H.sum_degrees_eq_twice_card_edges, edgeFinset_card]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hv : Fintype.card (Fin n) ≤ m := by
    calc
      _ = ∑ _x : Fin n, (1 : ℕ) := by simp
      _ ≤ ∑ x, H.degree x := sum_le_sum fun x _ => hn x
      _ = m := hd
  have hbound : graphRamsey G H ≤ b * m := by
    apply Nat.sInf_le
    intro R
    by_cases hg : G.IsContained R
    · exact Or.inl hg
    right
    by_cases hm : 0 < m
    · exact hu m (Fin n) (Fin (b * m)) H R hm hv hd.le
        (by simp) hg (bound_clique G R hg)
    have hzero : n = 0 := by rw [Fintype.card_fin] at hv; omega
    subst n
    exact ⟨⟨⟨Fin.elim0, fun {x _} _ => Fin.elim0 x⟩, fun {x _} _ => Fin.elim0 x⟩⟩
  calc
    _ ≤ ((b * m : ℕ) : ℝ) := by exact_mod_cast hbound
    _ = _ := by simp [m, mul_assoc]

end OMA.R_Erdos568_erdos_568_R2
