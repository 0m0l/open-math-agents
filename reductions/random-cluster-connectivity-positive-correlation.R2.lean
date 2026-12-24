import OMAStatements.S_random_cluster_connectivity_positive_correlation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-cluster connectivity via complementary edge colorings

Credit: @0thomas

Two integer counting inequalities suffice. Neither contains a cluster
parameter, edge activities, nor a partition function. They are sufficient
conditions and the converse is not asserted.

* Expand twice the covariance numerator using two configurations. Group
  by intersection and union. The product of activities is constant in each
  group, so only edges used once have to be colored.
* Contract common edges. Equal projected edges split into the same-color
  case and two fixed-edge cases. Descent on the number of free labels
  handles all collisions. The proof removes loops, bridges, queried edges
  and unmarked vertices of degree two. It handles constant or identical
  queries unconditionally. Any split with additive ranks is a direct
  product, so it suffices to treat a single nontrivial block. After
  the degree reductions, at most three times the nullity plus one
  edges survive. A piece of two or more edges is also eliminated when
  its span meets the remaining span in one dimension and both queries
  can already be connected in the remainder.
* For a red set R and its blue complement B, put L = n + k(H) - k(R) - k(B).
  Expand the remaining factor q^(-L) in powers of q⁻¹ - 1. The constant
  moment follows by monotonicity on the cube. Orders above the nullity
  vanish, and the two highest rank orders have no negative summands.
* When there is no shared pivot the sum vanishes by a partial color swap.
  Otherwise the constant moment is at least two. This yields an unconditional
  interval up to 1 in correlation_near_one. Inside a block, every
  nonconstant coloring has L positive. Removing one dimension costs at
  most two units of the uniform gap and eliminates another order. This
  suffices for nullity at most one or rank at most three.
* A signed transfer of one free edge proves the complementary-forest
  inequality when there are at least 2r-2 edges, for graphic rank r.
* The remaining small counts are computed by a fold over edges with
  two vertex labellings or by packed truth tables. In the latter proof
  each coloring occupies one bit with a gap large enough to recover
  exact counts by modular reduction. All concrete computations use
  kernel reduction. This gives correlation_small for nullity at most
  three, rank at most five, or at most nine edges.
  The sufficient conditions may also be used block by block in
  correlation_by_blocks, even for arbitrarily many blocks.
  Theorem correlation_small_support allows a support of rank at most
  five with arbitrarily large pieces attached through pairs of vertices.
* At fixed positive activities, a common pivot extends to a two-way
  cut with one excess component. Theorem correlation_near_zero gives
  an explicit sufficient bound in terms of four activity sums. Theorem
  correlation_dichotomy shows that either the two events are independent
  for every positive q or they are strictly positively correlated for
  all sufficiently small positive q.
* Separately, a finite disjoint-set expansion proves a wiring inequality
  and positive correlation for two queries with a common endpoint. This
  allows any edges among the four marked vertices to be restored to
  the graph. In particular correlation_off_terminals tests size and
  nullity after deleting all six potential edges among the marks.
* Theorem correlation_three_piece allows attachment through three
  marks without any extra condition on the piece. Wiring a pair of
  targets decreases the probability of hitting either of them. Each
  of the three resulting inequalities for boundary masses controls
  two of the mixed terms. Theorem correlation_star_core removes arbitrarily
  many vertices having neighbors only among at most three marks,
  as well as all edges among the marks, before using the size tests.
* Theorem correlation_vertex_cover covers all subgraphs of K_{4,n}
  with any extra edges among the four terminals. For partition p of
  the terminals multiply the mass by q^(4 - #blocks(p)). A nonempty
  star then multiplies it by q⁻¹ times the arm activities. There are
  36 tests on pairs of corrected masses. The first is the desired
  covariance. Grouping paired arm subsets by their intersection and
  symmetric difference gives 81 operators. Each of the 2916 images
  dominates a nonnegative combination of the tests for x = q⁻¹ - 1
  nonnegative. Lemma lane_data contains the finite certificate, with
  coefficients checked in radix 2^40 by kernel computation.
  The use of paired terminal partitions was inspired by S. Schubr,
  "Connection Events in Weighted Random Forests and a Conjecture of
  Çiçeksiz and Ravichandran", LO-2026-0651, Section 3. Here gluings
  that create cycles contribute with their full random-cluster weights.
* The nullity moment H1 counts complementary spanning forests. H2 treats
  strictly intermediate orders with binomial multiplicities.
-/

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2

section
variable {α : Type*} [DecidableEq α]

/-- At fixed intersection and union it remains to choose one of two colors
for every edge that occurs exactly once. -/
lemma sum_fiber {E I U : Finset α} (hi : I ⊆ U) (hu : U ⊆ E)
    (F : Finset α × Finset α → ℝ) :
    ∑ p ∈ (E.powerset ×ˢ E.powerset) with (p.1 ∩ p.2, p.1 ∪ p.2) = (I,U), F p =
    ∑ R ∈ (U \ I).powerset, F (I ∪ R, I ∪ ((U \ I) \ R)) := by
  refine sum_bij' (fun p _ => p.1 \ I) (fun R _ => (I ∪ R, I ∪ ((U \ I) \ R)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,B⟩ h
    simp only [mem_filter, mem_product, mem_powerset, Prod.mk.injEq] at h ⊢
    intro x hx
    rw [← h.2.2]
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  · intro R h
    replace h := mem_powerset.mp h
    simp only [mem_filter, mem_product, mem_powerset, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact union_subset (hi.trans hu) (h.trans (sdiff_subset.trans hu))
    · exact union_subset (hi.trans hu) (sdiff_subset.trans (sdiff_subset.trans hu))
    · ext x
      simp only [mem_inter, mem_union, mem_sdiff]
      grind
    · ext x
      have h₁ : x ∈ I → x ∈ U := @hi x
      have h₂ : x ∈ R → x ∈ U \ I := @h x
      simp only [mem_union, mem_sdiff] at h₂ ⊢
      grind
  · rintro ⟨A,B⟩ h
    simp only [mem_filter, mem_product, mem_powerset, Prod.mk.injEq] at h ⊢
    rw [← h.2.1, ← h.2.2]
    constructor <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;> grind
  · intro R h
    ext x
    have h₁ : x ∈ R → x ∈ U \ I := fun hx => mem_powerset.mp h hx
    simp only [mem_sdiff, mem_union] at h₁ ⊢
    grind
  · rintro ⟨A,B⟩ h
    simp only [mem_filter, mem_product, mem_powerset, Prod.mk.injEq] at h
    apply congrArg F
    simp only [Prod.mk.injEq]
    rw [← h.2.1, ← h.2.2]
    constructor <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;> grind

end

section
variable {α : Type*}

/-- Symmetrization using two independent configurations. -/
lemma double_covariance (s : Finset α) (w X Y : α → ℝ) :
    2 * ((∑ t ∈ s, w t * X t * Y t) * (∑ t ∈ s, w t) -
      (∑ t ∈ s, w t * X t) * (∑ t ∈ s, w t * Y t)) =
      ∑ p ∈ s ×ˢ s, w p.1 * w p.2 * (X p.1 - X p.2) * (Y p.1 - Y p.2) := by
  calc
    _ = ((∑ t ∈ s, w t * X t * Y t) * (∑ t ∈ s, w t) -
          (∑ t ∈ s, w t * X t) * (∑ t ∈ s, w t * Y t)) +
        ((∑ t ∈ s, w t) * (∑ t ∈ s, w t * X t * Y t) -
          (∑ t ∈ s, w t * Y t) * (∑ t ∈ s, w t * X t)) := by ring
    _ = _ := by
      simp only [sum_mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_product]
      refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
      ring

/-- An inequality independent of activities suffices for arbitrary nonnegative
activities. No division by a partition function is necessary. -/
lemma unweight [DecidableEq α] (E : Finset α) (z : α → ℝ) (hz : ∀ e ∈ E, 0 ≤ z e)
    (F : Finset α × Finset α → ℝ)
    (h : ∀ I U : Finset α, I ⊆ U → U ⊆ E →
      0 ≤ ∑ R ∈ (U \ I).powerset, F (I ∪ R, I ∪ ((U \ I) \ R))) :
    0 ≤ ∑ p ∈ E.powerset ×ˢ E.powerset,
      ((∏ e ∈ p.1, z e) * ∏ e ∈ p.2, z e) * F p := by
  let s := E.powerset ×ˢ E.powerset
  let cls : Finset α × Finset α → Finset α × Finset α :=
    fun p => (p.1 ∩ p.2, p.1 ∪ p.2)
  have hc : ∀ p ∈ s, cls p ∈ s := by
    rintro ⟨A,B⟩ hAB
    simp only [s, cls, mem_product, mem_powerset] at *
    exact ⟨inter_subset_left.trans hAB.1, union_subset hAB.1 hAB.2⟩
  rw [← sum_fiberwise_of_maps_to hc]
  apply sum_nonneg
  rintro ⟨I,U⟩ hIU
  obtain ⟨hI,hU⟩ := mem_product.mp hIU
  have hi := mem_powerset.mp hI
  have hu := mem_powerset.mp hU
  by_cases hsub : I ⊆ U
  · have hk : 0 ≤ (∏ e ∈ U, z e) * ∏ e ∈ I, z e :=
      mul_nonneg (prod_nonneg fun e he => hz e (hu he)) (prod_nonneg fun e he => hz e (hi he))
    have ht := mul_nonneg hk (h I U hsub hu)
    rw [← sum_fiber hsub hu F, mul_sum] at ht
    refine le_trans ht (le_of_eq ?_)
    refine sum_congr rfl ?_
    rintro ⟨A,B⟩ hp
    have hl := (mem_filter.mp hp).2
    change (A ∩ B, A ∪ B) = (I,U) at hl
    rw [Prod.mk.injEq] at hl
    dsimp only
    rw [← hl.1, ← hl.2, prod_union_inter]
  · have hempty : s.filter (fun p => cls p = (I,U)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨A,B⟩ hp
      have hl := (mem_filter.mp hp).2
      simp only [cls, Prod.mk.injEq] at hl
      apply hsub
      rw [← hl.1, ← hl.2]
      exact inter_subset_left.trans subset_union_left
    rw [hempty, sum_empty]

lemma event_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℝ)
    (z : Sym2 V → ℝ) (P : Finset (Sym2 V) → Prop) :
    partitionSum G q z P =
      ∑ A ∈ G.edgeFinset.powerset, weight q z A * (if P A then (1:ℝ) else 0) := by
  unfold partitionSum
  rw [sum_filter]
  simp only [mul_ite, mul_one, mul_zero]

lemma sufficient {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℝ)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ G.edgeSet, 0 < z e) (a b c d : V)
    (h : ∀ I H : Finset (Sym2 V), Disjoint I H → I ∪ H ⊆ G.edgeFinset →
        let x := fun A => if CE a b A then (1:ℝ) else 0
        let y := fun A => if CE c d A then (1:ℝ) else 0
        0 ≤ ∑ S ∈ H.powerset,
          let R := I ∪ S
          let B := I ∪ (H \ S)
          q ^ (CC R + CC B) * (x R - x B) * (y R - y B)) :
    CorrelationInequality G q z a b c d := by
  let w := weight q z
  let X := fun A => if CE a b A then (1:ℝ) else 0
  let Y := fun A => if CE c d A then (1:ℝ) else 0
  let F : Finset (Sym2 V) × Finset (Sym2 V) → ℝ := fun p =>
    q ^ (CC p.1 + CC p.2) *
      (X p.1 - X p.2) * (Y p.1 - Y p.2)
  have hr := unweight G.edgeFinset z
    (fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le) F
    (fun I U hi hu => h I (U \ I) disjoint_sdiff_self_right (by rw [union_sdiff_of_subset hi]; exact hu))
  have hs : 0 ≤ 2 * ((∑ A ∈ G.edgeFinset.powerset, w A * X A * Y A) *
        (∑ A ∈ G.edgeFinset.powerset, w A) -
      (∑ A ∈ G.edgeFinset.powerset, w A * X A) *
        (∑ A ∈ G.edgeFinset.powerset, w A * Y A)) := by
    rw [double_covariance]
    refine le_trans hr (le_of_eq (sum_congr rfl ?_))
    rintro ⟨R,B⟩ _
    dsimp only [F,w,weight]
    rw [pow_add]
    ring
  have hxy : partitionSum G q z
      (fun A => CE a b A ∧ CE c d A) =
      ∑ A ∈ G.edgeFinset.powerset, w A * X A * Y A := by
    rw [event_sum]
    refine sum_congr rfl fun A _ => ?_
    by_cases h₁ : CE a b A <;>
      by_cases h₂ : CE c d A <;> simp [X, Y, w, h₁, h₂]
  unfold CorrelationInequality
  rw [hxy, event_sum, event_sum, event_sum]
  simp only [if_true, mul_one]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs (by norm_num))

end

section
variable {V W : Type*}

lemma walk_const {A : Finset (Sym2 V)} (f : V → W)
    (hf : ∀ a b, s(a,b) ∈ A → f a = f b)
    {a b : V} (h : CE a b A) : f a = f b := by
  unfold CE at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ adj ih => exact ih.trans (hf _ _ ((SimpleGraph.fromEdgeSet_adj _).mp adj).1)

lemma mem_conn {A : Finset (Sym2 V)} {a b : V} (h : s(a,b) ∈ A) :
    CE a b A := by
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h,hab⟩)

lemma inc_conn {A B : Finset (Sym2 V)} {a b : V}
    (h : A ⊆ B) (ha : CE a b A) : CE a b B :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)) ha

lemma components_onto (A : Finset (Sym2 V)) :
    Function.Surjective (spanningGraph A).connectedComponentMk :=
  fun c => SimpleGraph.ConnectedComponent.ind (fun x => ⟨x,rfl⟩) c

lemma count_bound [Finite V] (A : Finset (Sym2 V)) : CC A ≤ Nat.card V :=
  Nat.card_le_card_of_surjective _ (components_onto A)

/-- Contracting a fixed set of edges preserves every query. Extra edges can
be mapped to loops or have equal images, with no injectivity restriction. -/
lemma contract_event [DecidableEq V] [DecidableEq W] (I A : Finset (Sym2 V)) (p : V → W) (hp : Function.Surjective p)
    (hk : ∀ a b, p a = p b ↔ CE a b I) (a b : V) :
    CE a b (I ∪ A) ↔ CE (p a) (p b) (A.image (Sym2.map p)) := by
  let G := spanningGraph (I ∪ A)
  let Q := spanningGraph (A.image (Sym2.map p))
  constructor
  · intro h
    apply SimpleGraph.ConnectedComponent.exact
    refine walk_const (fun x => Q.connectedComponentMk (p x)) ?_ h
    intro x y he
    rcases mem_union.mp he with hi | ha
    · rw [(hk x y).mpr (mem_conn hi)]
    · apply SimpleGraph.ConnectedComponent.sound
      exact mem_conn (mem_image.mpr ⟨s(x,y), ha, Sym2.map_mk p x y⟩)
  · intro h
    obtain ⟨r, hr⟩ := hp.hasRightInverse
    let g : W → G.ConnectedComponent := fun w => G.connectedComponentMk (r w)
    have hl (x : V) : g (p x) = G.connectedComponentMk x :=
      SimpleGraph.ConnectedComponent.sound
        (inc_conn subset_union_left ((hk _ _).mp (hr (p x))))
    apply SimpleGraph.ConnectedComponent.exact
    change G.connectedComponentMk a = G.connectedComponentMk b
    rw [← hl, ← hl]
    refine walk_const g ?_ h
    intro u v he
    obtain ⟨e, he, heq⟩ := mem_image.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have he' : g (p x) = g (p y) := by
        rw [hl, hl]
        exact SimpleGraph.ConnectedComponent.sound (mem_conn (mem_union_right _ he))
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he'
      · exact he'.symm

lemma count_of_quot [Finite V] [Finite W] (A : Finset (Sym2 V)) (B : Finset (Sym2 W))
    (p : V → W) (hp : Function.Surjective p)
    (h : ∀ a b, CE a b A ↔ CE (p a) (p b) B) :
    CC A = CC B := by
  let f : (spanningGraph A).ConnectedComponent → (spanningGraph B).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun x => (spanningGraph B).connectedComponentMk (p x))
      (fun x y w _ => SimpleGraph.ConnectedComponent.sound ((h x y).mp w.reachable))
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ ?_ c d
    intro x y he
    exact SimpleGraph.ConnectedComponent.sound
      ((h x y).mpr (SimpleGraph.ConnectedComponent.exact he))
  · intro c
    obtain ⟨y,rfl⟩ := components_onto B c
    obtain ⟨x,rfl⟩ := hp y
    exact ⟨(spanningGraph A).connectedComponentMk x, rfl⟩

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma color_insert {e : α} {H : Finset α} (he : e ∉ H) (F : Finset α → Finset α → ℝ) :
    ∑ S ∈ (insert e H).powerset, F S (insert e H \ S) =
      (∑ S ∈ H.powerset, F S (insert e (H \ S))) +
      ∑ S ∈ H.powerset, F (insert e S) (H \ S) := by
  rw [sum_powerset_insert he]
  congr 1
  · exact sum_congr rfl fun S hS => by
      rw [insert_sdiff_of_notMem H (show e ∉ S from fun h => he (mem_powerset.mp hS h))]
  · exact sum_congr rfl fun S _ => by rw [insert_sdiff_insert, sdiff_insert_of_notMem he]

lemma color_injective {H : Finset α} {f : α → β} (hf : Set.InjOn f ↑H)
    (F : Finset β → Finset β → ℝ) :
    (∑ S ∈ H.powerset, F (S.image f) ((H \ S).image f)) =
      ∑ S ∈ (H.image f).powerset, F S (H.image f \ S) := by
  have sub {A B : Finset α} (ha : A ∈ H.powerset) (hb : B ∈ H.powerset)
      (he : A.image f = B.image f) : A ⊆ B := by
    intro x hx
    have him := mem_image_of_mem f hx
    rw [he] at him
    obtain ⟨y,hy,hxy⟩ := mem_image.mp him
    rwa [← hf (mem_powerset.mp hb hy) (mem_powerset.mp ha hx) hxy]
  have hi : Set.InjOn (fun s => s.image f) (↑H.powerset : Set (Finset α)) := by
    intro A hA B hB h
    exact Subset.antisymm (sub hA hB h) (sub hB hA h.symm)
  rw [powerset_image, sum_image hi]
  refine sum_congr rfl fun S hS => ?_
  rw [image_sdiff_of_injOn hf (mem_powerset.mp hS)]

/-- Two edges with the same image have two monochromatic choices,
equivalent to a single edge, and two mixed choices which force the image
into both configurations. -/
lemma color_twins {e g : α} {K : Finset α} {f : α → β}
    (he : e ∉ insert g K) (hg : g ∉ K) (heq : f e = f g)
    (F : Finset β → Finset β → ℝ) :
    (∑ S ∈ (insert e (insert g K)).powerset,
      F (S.image f) (((insert e (insert g K)) \ S).image f)) =
    (∑ S ∈ (insert g K).powerset, F (S.image f) (((insert g K) \ S).image f)) +
    2 * ∑ S ∈ K.powerset, F (insert (f g) (S.image f)) (insert (f g) ((K \ S).image f)) := by
  rw [color_insert he (fun A B => F (A.image f) (B.image f)),
      color_insert hg (fun A B => F (A.image f) ((insert e B).image f)),
      color_insert hg (fun A B => F ((insert e A).image f) (B.image f)),
      color_insert hg (fun A B => F (A.image f) (B.image f))]
  simp only [image_insert, heq, insert_idem]
  ring

end

section
variable {α V : Type*} [DecidableEq α]

/-- Flipping every bit in one of two increasing functions cannot increase
their scalar product. Flip one more bit using the product of increments. -/
lemma flip_bound (H : Finset α) (x y : Finset α → ℝ)
    (hx : Monotone x) (hy : Monotone y) :
    (∑ R ∈ H.powerset, x R * y (H \ R)) ≤ ∑ R ∈ H.powerset, x R * y R := by
  induction H using Finset.induction_on generalizing x y with
  | empty => simp
  | @insert e H he ih =>
    rw [color_insert he (fun A B => x A * y B), sum_powerset_insert he]
    have hi : Monotone (fun A : Finset α => insert e A) :=
      fun _ _ hab => insert_subset_insert e hab
    refine le_trans (add_le_add (ih x _ hx (hy.comp hi)) (ih _ y (hx.comp hi) hy)) ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro R _
    have hr : R ≤ insert e R := subset_insert e R
    have h := mul_nonneg (sub_nonneg.mpr (hx hr)) (sub_nonneg.mpr (hy hr))
    dsimp only [Function.comp_apply]
    linarith

lemma harris (H : Finset α) (x y : Finset α → ℝ) (hx : Monotone x) (hy : Monotone y) :
    0 ≤ ∑ R ∈ H.powerset, (x R - x (H \ R)) * (y R - y (H \ R)) := by
  let f := fun R => x R - x (H \ R)
  have hf : Monotone f :=
    fun _ _ hab => sub_le_sub (hx hab) (hx (sdiff_subset_sdiff (Subset.refl _) hab))
  have h := sub_nonneg.mpr (flip_bound H f y hf hy)
  rwa [← sum_sub_distrib, show
    (fun R => f R * y R - f R * y (H \ R)) = fun R => f R * (y R - y (H \ R)) from
    funext fun _ => (mul_sub _ _ _).symm] at h

lemma monotone_conn (a b : V) :
    Monotone fun A => if CE a b A then (1:ℝ) else 0 := by
  intro A B h
  by_cases ha : CE a b A
  · simp [ha,inc_conn h ha]
  · simp [ha]
    split <;> norm_num

end

section
universe u
variable {V : Type u} {W : Type*} [Finite V] [DecidableEq V]

omit [DecidableEq V] in
lemma count_class (A : Finset (Sym2 V)) (p : V → W) (hp : Function.Surjective p)
    (h : ∀ a b, p a = p b ↔ CE a b A) :
    CC A = Nat.card W := by
  let f : (spanningGraph A).ConnectedComponent → W :=
    SimpleGraph.ConnectedComponent.lift p (fun x y w _ => (h x y).mpr w.reachable)
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ ?_ c d
    intro x y he
    exact SimpleGraph.ConnectedComponent.sound ((h x y).mp he)
  · intro c
    obtain ⟨x,rfl⟩ := hp c
    exact ⟨(spanningGraph A).connectedComponentMk x, rfl⟩

omit [DecidableEq V] in
lemma count_empty : CC (∅ : Finset (Sym2 V)) = Nat.card V := by
  refine count_class ∅ id Function.surjective_id ?_
  intro a b
  constructor
  · intro h
    change a = b at h
    subst b
    exact SimpleGraph.Reachable.rfl
  · exact walk_const id (by simp)

lemma count_insert (A : Finset (Sym2 V)) (a b : V) :
    CC (insert s(a,b) A) + (if CE a b A then 0 else 1) =
      CC A := by
  let C := (spanningGraph A).ConnectedComponent
  let p : V → C := (spanningGraph A).connectedComponentMk
  have hp : Function.Surjective p := components_onto A
  have he (x y : V) : p x = p y ↔ CE x y A :=
    SimpleGraph.ConnectedComponent.eq
  let B := insert s(a,b) A
  have hi : A ⊆ B := subset_insert _ _
  have ext_conn {x y : V} (h : p x = p y) : CE x y B :=
    inc_conn hi ((he _ _).mp h)
  have extend {T : Type u} (f : C → T) (hf : f (p a) = f (p b)) {x y : V}
      (h : CE x y B) : f (p x) = f (p y) := by
    refine walk_const (fun v => f (p v)) ?_ h
    intro v w hmem
    rcases mem_insert.mp hmem with heq | hm
    · rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hf
      · exact hf.symm
    · exact congrArg f ((he _ _).mpr (mem_conn hm))
  by_cases hab : CE a b A
  · rw [if_pos hab, add_zero]
    refine count_class B p hp ?_
    exact fun _ _ => ⟨ext_conn,extend id ((he _ _).mpr hab)⟩
  · rw [if_neg hab]
    have hn : p a ≠ p b := fun h => hab ((he _ _).mp h)
    let T := {z : C // z ≠ p b}
    let f : C → T := fun z => if h : z = p b then ⟨p a, hn⟩ else ⟨z,h⟩
    have hfab : f (p a) = f (p b) := by simp [f,hn]
    have fs : Function.Surjective f := by
      intro z
      refine ⟨z.1, ?_⟩
      simp only [f,dif_neg z.2]
      rfl
    have hpath (x v : V) (hx : (f (p x)).1 = p v) : CE x v B := by
      by_cases h : p x = p b
      · simp only [f,dif_pos h] at hx
        have hba : CE a b B := mem_conn (mem_insert_self _ _)
        exact SimpleGraph.Reachable.trans (ext_conn h)
          (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hba) (ext_conn hx))
      · simp only [f,dif_neg h] at hx
        exact ext_conn hx
    have hc : CC B = Nat.card T := by
      apply count_class B (f ∘ p) (fs.comp hp)
      intro x y
      refine ⟨fun h => ?_,extend f hfab⟩
      obtain ⟨v,hv⟩ := hp (f (p y)).1
      change f (p x) = f (p y) at h
      exact SimpleGraph.Reachable.trans (hpath x v (by rw [h,hv]))
        (SimpleGraph.Reachable.symm (hpath y v hv.symm))
    rw [hc]
    let : Finite C := Finite.of_surjective _ hp
    let : Fintype C := Fintype.ofFinite C
    let : Nonempty C := ⟨p a⟩
    have hs : Fintype.card {z : C // z = p b} = 1 := by simp
    have ht : Nat.card T = Nat.card C - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun z : C => z = p b), hs]
    exact ht ▸ Nat.sub_add_cancel (Nat.card_pos (α := C))

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma count_anti {A B : Finset (Sym2 V)} (hab : A ⊆ B) :
    CC B ≤ CC A := by
  suffices h : ∀ R : Finset (Sym2 V), CC (R ∪ A) ≤ CC A by
    simpa only [sdiff_union_of_subset hab] using h (B \ A)
  intro R
  induction R using Finset.induction_on with
  | empty => simp
  | @insert e R _ ih =>
    rw [insert_union]
    induction e using Sym2.ind with
    | _ a b => exact le_trans (Nat.le.intro (count_insert (R ∪ A) a b)) ih

/-- Subadditivity of graphic rank, or nonnegativity of the dimension of
the intersection of the red and blue edge spans. -/
lemma rank_union (R B : Finset (Sym2 V)) :
    CC R + CC B ≤ Nat.card V + CC (R ∪ B) := by
  induction R using Finset.induction_on with
  | empty => rw [count_empty, empty_union]
  | @insert e R _ ih =>
    rw [insert_union]
    induction e using Sym2.ind with
    | _ a b =>
      have hr := count_insert R a b
      have hb := count_insert (R ∪ B) a b
      by_cases h : CE a b R
      · rw [if_pos h] at hr
        rw [if_pos (inc_conn subset_union_left h)] at hb
        omega
      · rw [if_neg h] at hr
        split at hb <;> omega

lemma rank_size (R : Finset (Sym2 V)) :
    Nat.card V ≤ R.card + CC R := by
  induction R using Finset.induction_on with
  | empty => simp [count_empty]
  | @insert e R he ih =>
    rw [card_insert_of_notMem he]
    induction e using Sym2.ind with
    | _ a b =>
      have h := count_insert R a b
      split at h <;> omega

/-- The order of the necessary moments is bounded by both graphic rank
and nullity. Forests have no moments to check beyond order zero. -/
lemma moment_bounds {H R : Finset (Sym2 V)} (h : R ∈ H.powerset) :
    let B := H \ R
    let d := Nat.card V + CC H - (CC R + CC B)
    CC R + CC B ≤ Nat.card V + CC H ∧
    d ≤ H.card + CC H - Nat.card V ∧
    d ≤ Nat.card V - CC H := by
  have hr := mem_powerset.mp h
  have h₀ := rank_union (H \ R) R
  rw [sdiff_union_of_subset hr] at h₀
  have h₁ := count_anti hr
  have h₂ := count_anti (show H \ R ⊆ H from sdiff_subset)
  have h₃ := rank_size R
  have h₄ := rank_size (H \ R)
  have h₅ := card_sdiff_add_card_eq_card hr
  dsimp only
  omega

end

section
variable {α V : Type*} [DecidableEq α] [Finite V] [DecidableEq V]

lemma nullity_mono {A B : Finset (Sym2 V)} (hab : A ⊆ B) :
    A.card + CC A ≤ B.card + CC B := by
  suffices h : ∀ R : Finset (Sym2 V), Disjoint R A →
      A.card + CC A ≤ (R ∪ A).card + CC (R ∪ A) by
    simpa only [sdiff_union_of_subset hab] using h (B \ A) disjoint_sdiff_self_left
  intro R
  induction R using Finset.induction_on with
  | empty => simp
  | @insert e R he ih =>
    intro hd
    rw [disjoint_insert_left] at hd
    specialize ih hd.2
    rw [insert_union, card_insert_of_notMem (show e ∉ R ∪ A by simp only
      [mem_union,he,hd.1,or_self,not_false_eq_true])]
    induction e using Sym2.ind with
    | _ u v =>
      have h := count_insert (R ∪ A) u v
      split at h <;> omega

/-- Deleting some labels and fixing some of their images cannot increase
the number of free edges minus the maximum rank gain. -/
lemma label_nullity {K H : Finset α} (hk : K ⊆ H) (f : α → Sym2 V)
    {I : Finset (Sym2 V)} (hi : I ⊆ (H \ K).image f) :
    K.card + CC (I ∪ K.image f) + Nat.card V ≤
      H.card + CC (H.image f) + CC I := by
  have h₁ := nullity_mono
    (union_subset (hi.trans (image_mono f sdiff_subset)) (image_mono f hk))
  have h₂ := rank_size I
  have h₃ : (H.image f).card ≤ ((H \ K).image f).card + (K.image f \ I).card := by
    have hu : H.image f ⊆ (H \ K).image f ∪ (K.image f \ I) := by
      intro e he
      by_cases h : e ∈ I
      · exact mem_union_left _ (hi h)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      by_cases hx' : x ∈ K
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem f hx',h⟩)
      · exact mem_union_left _ (mem_image_of_mem f (mem_sdiff.mpr ⟨hx,hx'⟩))
    exact (card_le_card hu).trans (card_union_le _ _)
  have h₄ : ((H \ K).image f).card ≤ (H \ K).card := card_image_le
  have h₅ := card_sdiff_add_card_eq_card hk
  have h₆ : (I ∪ K.image f).card = I.card + (K.image f \ I).card := by
    have he : I ∪ K.image f = I ∪ (K.image f \ I) := by
      ext x
      simp only [mem_union,mem_sdiff]
      grind
    rw [he,card_union_of_disjoint disjoint_sdiff_self_right]
  omega

end

section
variable {α V : Type*}

lemma expand_weight (q : ℝ) (hq : 0 < q) (k N : ℕ) (hk : k ≤ N) :
    q ^ k = q ^ N * ∑ j ∈ range (N + 1), (q⁻¹ - 1) ^ j * ((N-k).choose j : ℝ) := by
  have he : (q⁻¹) ^ (N-k) =
      ∑ j ∈ range (N + 1), (q⁻¹ - 1) ^ j * ((N-k).choose j : ℝ) := by
    calc
      _ = (q⁻¹ - 1 + 1) ^ (N-k) := by rw [sub_add_cancel]
      _ = ∑ j ∈ range (N-k+1), (q⁻¹ - 1) ^ j * ((N-k).choose j : ℝ) := by
        rw [add_pow]
        simp only [one_pow, mul_one]
      _ = _ := by
        apply sum_subset (range_mono (by omega))
        intro j _ hj
        rw [mem_range] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega : N-k < j)]
        simp
  rw [← he, inv_pow]
  rw [← pow_mul_pow_sub q hk, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), mul_one]

lemma nonneg_from_moments (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (A : Finset α)
    (K : α → ℕ) (D : α → ℝ) (N : ℕ) (hK : ∀ s ∈ A, K s ≤ N)
    (h : ∀ j : ℕ, 0 ≤ ∑ s ∈ A, ((N-K s).choose j : ℝ) * D s) :
    0 ≤ ∑ s ∈ A, q ^ K s * D s := by
  calc
    _ ≤ q ^ N * ∑ j ∈ range (N+1),
        (q⁻¹ - 1) ^ j * ∑ s ∈ A, ((N-K s).choose j : ℝ) * D s := by
      exact mul_nonneg (pow_nonneg hq.le _) (sum_nonneg fun j _ =>
        mul_nonneg (pow_nonneg (sub_nonneg.mpr ((one_le_inv₀ hq).mpr hq')) _) (h j))
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      rw [expand_weight q hq _ N (hK s hs)]
      simp only [mul_sum, sum_mul, mul_assoc]

variable [Finite V] [DecidableEq V]

lemma eq_count_conn {A H : Finset (Sym2 V)} (ha : A ⊆ H)
    (hk : CC A = CC H) (a b : V) :
    CE a b A ↔ CE a b H := by
  refine ⟨inc_conn ha,fun hh => ?_⟩
  have h := count_anti (insert_subset_insert s(a,b) ha)
  have h₁ := count_insert A a b
  have h₂ := count_insert H a b
  rw [if_pos hh] at h₂
  by_contra hn
  rw [if_neg hn] at h₁
  omega

lemma sum_moment (H : Finset (Sym2 V)) (a b c d : V) (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (hyp : ∀ j : ℕ, 0 < j → j ≤ H.card + CC H - Nat.card V →
        j + 2 ≤ Nat.card V - CC H →
        let x := fun A => if CE a b A then (1:ℝ) else 0
        let y := fun A => if CE c d A then (1:ℝ) else 0
        0 ≤ ∑ R ∈ H.powerset,
          let B := H \ R
          let r := Nat.card V + CC H - (CC R + CC B)
          (r.choose j : ℝ) * ((x R - x B) * (y R - y B))) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B) := by
  let x := fun A => if CE a b A then (1:ℝ) else 0
  let y := fun A => if CE c d A then (1:ℝ) else 0
  let N := Nat.card V + CC H
  let K := fun R : Finset (Sym2 V) => CC R + CC (H \ R)
  let D := fun R => (x R - x (H \ R)) * (y R - y (H \ R))
  simp only [mul_assoc]
  refine nonneg_from_moments q hq hq' H.powerset K D N (fun _ hs => (moment_bounds hs).1) ?_
  intro j
  by_cases hj : j = 0
  · subst j
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact harris H x y (monotone_conn a b) (monotone_conn c d)
  by_cases hb : j ≤ H.card + CC H - Nat.card V ∧ j + 2 ≤ Nat.card V - CC H
  · exact hyp j (Nat.pos_of_ne_zero hj) hb.1 hb.2
  refine sum_nonneg fun R hr => ?_
  by_cases ht : N - K R < j
  · rw [Nat.choose_eq_zero_of_lt ht]
    simp
  apply mul_nonneg (Nat.cast_nonneg _)
  have hk := (moment_bounds hr).2
  have h₁ := mem_powerset.mp hr
  have h₂ : H \ R ⊆ H := sdiff_subset
  have hu : CC R = CC H ∨ CC (H \ R) = CC H := by
    have := count_anti h₁
    have := count_anti h₂
    dsimp only [N,K] at ht
    omega
  have hx := monotone_conn a b
  have hy := monotone_conn c d
  dsimp only [D]
  rcases hu with hu | hu
  · have hxr : x R = x H := by simp only [x, eq_count_conn h₁ hu]
    have hyr : y R = y H := by simp only [y, eq_count_conn h₁ hu]
    rw [hxr,hyr]
    exact mul_nonneg (sub_nonneg.mpr (hx h₂)) (sub_nonneg.mpr (hy h₂))
  · have hxb : x (H \ R) = x H := by simp only [x, eq_count_conn h₂ hu]
    have hyb : y (H \ R) = y H := by simp only [y, eq_count_conn h₂ hu]
    rw [hxb,hyb]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx h₁)) (sub_nonpos.mpr (hy h₁))

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

/-- At fixed colors of the other edges, adding a queried edge and summing
over its two colors never decreases the signed contribution. -/
lemma direct_step (a b : V) (q : ℝ) (hq : 0 ≤ q) (y : Finset (Sym2 V) → ℝ)
    (hy : Monotone y) (R B : Finset (Sym2 V)) :
    let e := s(a,b)
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
      q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    F R B ≤ F R (insert e B) + F (insert e R) B := by
  intro e x F
  have hx (A : Finset (Sym2 V)) : x (insert e A) = 1 :=
    if_pos (mem_conn (mem_insert_self _ _))
  have hl (A : Finset (Sym2 V)) : x A ≤ 1 := by unfold x; split <;> norm_num
  have h₀ :
      q ^ (CC R + CC (insert e B)) * (x R - 1) +
      q ^ (CC (insert e R) + CC B) * (1 - x B) =
      q ^ (CC R + CC B) * (x R - x B) := by
    have hr := count_insert R a b
    have hb := count_insert B a b
    by_cases h₁ : CE a b R <;> by_cases h₂ : CE a b B <;>
      simp only [x, e, h₁, h₂, ↓reduceIte, sub_self, mul_zero, add_zero, zero_add,
        sub_zero,zero_sub, mul_one, mul_neg] at hr hb ⊢
    · rw [hr]
    · rw [hb]
    · have h : CC R + CC (insert s(a,b) B) =
          CC (insert s(a,b) R) + CC B := by omega
      rw [h, neg_add_cancel]
  unfold F
  rw [hx, hx, ← h₀, add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonpos_left
      (sub_le_sub_left (hy (subset_insert e B)) _)
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq _) (sub_nonpos.mpr (hl R)))
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hy (subset_insert e R)) _)
      (mul_nonneg (pow_nonneg hq _) (sub_nonneg.mpr (hl B)))

lemma erase_direct (H : Finset (Sym2 V)) (a b : V) (q : ℝ) (hq : 0 ≤ q)
    (y : Finset (Sym2 V) → ℝ) (hy : Monotone y) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
      q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    let E := H.erase s(a,b)
    (∑ R ∈ E.powerset, F R (E \ R)) ≤ ∑ R ∈ H.powerset, F R (H \ R) := by
  intro x F E
  by_cases h : s(a,b) ∈ H
  · have hh : insert s(a,b) E = H := insert_erase h
    calc
      _ ≤ (∑ R ∈ E.powerset, F R (insert s(a,b) (E \ R))) +
          ∑ R ∈ E.powerset, F (insert s(a,b) R) (E \ R) := by
        rw [← sum_add_distrib]
        exact sum_le_sum fun R _ => direct_step a b q hq y hy R _
      _ = _ := by rw [← color_insert (notMem_erase _ _) F, hh]
  · have : E = H := erase_eq_of_notMem h
    rw [this]

lemma remove_queries (H : Finset (Sym2 V)) (a b c d : V) (q : ℝ) (hq : 0 ≤ q) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
      q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    let E := (H.erase s(a,b)).erase s(c,d)
    (∑ R ∈ E.powerset, F R (E \ R)) ≤ ∑ R ∈ H.powerset, F R (H \ R) := by
  intro x y F E
  have hF (R B : Finset (Sym2 V)) : F R B =
      q ^ (CC R + CC B) * (y R - y B) * (x R - x B) :=
    mul_right_comm _ _ _
  calc
    _ ≤ ∑ R ∈ (H.erase s(a,b)).powerset, F R (H.erase s(a,b) \ R) := by
      simp only [hF]
      exact erase_direct (H.erase s(a,b)) c d q hq x (monotone_conn a b)
    _ ≤ _ := erase_direct H a b q hq y (monotone_conn c d)

/-- If insertion has a constant rank increment, the defect of the
deletion-contraction bound is a sum of two cross-products of increments. -/
lemma rank_fixed_step (e : Sym2 V) (q : ℝ) (hq : 0 ≤ q) (r : ℕ)
    (x y : Finset (Sym2 V) → ℝ) (hx : Monotone x) (hy : Monotone y)
    (R B : Finset (Sym2 V))
    (hr : CC (insert e R) + r = CC R)
    (hb : CC (insert e B) + r = CC B) :
    let F (A D : Finset (Sym2 V)) :=
      q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    F R B + (q ^ r)^2 * F (insert e R) (insert e B) ≤
      q ^ r * (F R (insert e B) + F (insert e R) B) := by
  intro F
  have hr' : R ≤ insert e R := subset_insert _ _
  have hb' : B ≤ insert e B := subset_insert _ _
  have h := mul_nonneg (pow_nonneg hq (CC R + CC B))
    (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hx hr')) (sub_nonneg.mpr (hy hb')))
      (mul_nonneg (sub_nonneg.mpr (hx hb')) (sub_nonneg.mpr (hy hr'))))
  apply sub_nonneg.mp
  refine le_trans h (le_of_eq ?_)
  unfold F
  rw [← hr, ← hb]
  simp only [pow_add]
  ring

lemma rank_fixed_edge (e : Sym2 V) (K : Finset (Sym2 V)) (he : e ∉ K)
    (q : ℝ) (hq : 0 < q) (r : ℕ)
    (hr : ∀ S ⊆ K, CC (insert e S) + r = CC S)
    (x y : Finset (Sym2 V) → ℝ) (hx : Monotone x) (hy : Monotone y) :
    let F (A D : Finset (Sym2 V)) :=
      q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    0 ≤ (∑ R ∈ K.powerset, F R (K \ R)) →
    0 ≤ (∑ R ∈ K.powerset, F (insert e R) (insert e (K \ R))) →
    0 ≤ ∑ R ∈ (insert e K).powerset, F R (insert e K \ R) := by
  intro F h₀ h₁
  apply nonneg_of_mul_nonneg_right _ (pow_pos hq r)
  apply le_trans (add_nonneg h₀ (mul_nonneg (sq_nonneg (q ^ r)) h₁))
  rw [color_insert he F, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun R hR => rank_fixed_step e q hq.le r x y hx hy R (K \ R)
    (hr _ (mem_powerset.mp hR)) (hr _ sdiff_subset)

/-- Either a loop or a bridge has a fixed rank increment. -/
lemma special_edge {H : Finset (Sym2 V)} {u v : V}
    (h : ¬ (u ≠ v ∧ CE u v (H.erase s(u,v)))) :
    ∃ r : ℕ, ∀ S ⊆ H.erase s(u,v), CC (insert s(u,v) S) + r = CC S := by
  by_cases huv : u = v
  · subst v
    refine ⟨0,fun S _ => ?_⟩
    have hc : CE u u S := SimpleGraph.Reachable.rfl
    simpa only [if_pos hc] using count_insert S u u
  · refine ⟨1,fun S hs => ?_⟩
    have hc : ¬ CE u v S := fun hc => h ⟨huv,inc_conn hs hc⟩
    simpa only [if_neg hc] using count_insert S u v

end

section
variable {α V : Type*} [DecidableEq α]

/-- An isolated vertex and any distinct vertex are in different components. -/
lemma missing_endpoint {K : Finset (Sym2 V)} {v w : V} (hv : ∀ t, s(v,t) ∉ K) (hw : v ≠ w) :
    ¬ CE v w K := by
  intro hc
  have eq := walk_const (fun t => v = t) (by
    intro x y he
    have hx : v ≠ x := fun h => hv y (by rwa [h])
    have hy : v ≠ y := fun h => hv x (by rwa [h,Sym2.eq_swap])
    simp [hx,hy]) hc
  exact hw (eq.mp rfl)

lemma pendant [DecidableEq V] {K : Finset (Sym2 V)} {v w a b : V}
    (hv : ∀ t, s(v,t) ∉ K) (ha : v ≠ a) (hb : v ≠ b) :
    CE a b (insert s(v,w) K) ↔ CE a b K := by
  refine ⟨fun hc => ?_, inc_conn (subset_insert _ _)⟩
  let p := (spanningGraph K).connectedComponentMk
  let g (t : V) := if v = t then p w else p t
  have hw : g v = g w := by simp [g]
  have h : g a = g b := by
    refine walk_const g ?_ hc
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hw
      · exact hw.symm
    · have hx : v ≠ x := fun h => hv y (by rwa [h])
      have hy : v ≠ y := fun h => hv x (by rwa [h,Sym2.eq_swap])
      simp only [g,if_neg hx,if_neg hy]
      exact SimpleGraph.ConnectedComponent.sound (mem_conn he)
  simp only [g,if_neg ha,if_neg hb] at h
  exact SimpleGraph.ConnectedComponent.exact h

lemma two_in_series {e g : α} {K : Finset α}
    (he : e ∉ insert g K) (hg : g ∉ K) (q : ℝ) (hq : 0 < q)
    (F : Finset α → Finset α → ℝ)
    (hl : ∀ f, f = e ∨ f = g → ∀ A ⊆ K, ∀ B, q * F (insert f A) B = F A B)
    (hr : ∀ f, f = e ∨ f = g → ∀ B ⊆ K, ∀ A, q * F A (insert f B) = F A B)
    (h₀ : 0 ≤ ∑ R ∈ K.powerset, F R (K \ R))
    (h₁ : 0 ≤ ∑ R ∈ (insert g K).powerset, F (insert e R) (insert e (insert g K \ R))) :
    0 ≤ ∑ R ∈ (insert e (insert g K)).powerset, F R (insert e (insert g K) \ R) := by
  apply nonneg_of_mul_nonneg_right _ (pow_pos hq 2)
  apply le_trans (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₀)
    (mul_nonneg (pow_nonneg hq.le 3) h₁))
  apply le_of_eq
  rw [color_insert hg (fun A B => F (insert e A) (insert e B)), color_insert he F,
      color_insert hg (fun A B => F A (insert e B)),
      color_insert hg (fun A B => F (insert e A) B)]
  simp only [mul_sum, ← sum_add_distrib, mul_add]
  apply sum_congr rfl
  intro R hR
  have hs := mem_powerset.mp hR
  have hb : K \ R ⊆ K := sdiff_subset
  have hA := hl e (Or.inl rfl) R hs (insert e (insert g (K \ R)))
  have hB := hr e (Or.inl rfl) (K \ R) hb (insert e (insert g R))
  have hC := hl g (Or.inr rfl) R hs (insert e (K \ R))
  have hD := hl e (Or.inl rfl) R hs (insert g (K \ R))
  have hE := hr e (Or.inl rfl) (K \ R) hb R
  have hF := hr g (Or.inr rfl) (K \ R) hb R
  have hc : q^2 * F (insert g R) (insert e (K \ R)) = F R (K \ R) := by
    rw [sq,mul_assoc,hC,hE]
  have hd : q^2 * F (insert e R) (insert g (K \ R)) = F R (K \ R) := by
    rw [sq,mul_assoc,hD,hF]
  rw [hc,hd,← hA,← hB]
  ring

end

section
variable {V : Type*} [DecidableEq V] [Finite V]

/-- At every unmarked vertex of degree two either both incident edges
have the same color, which contracts one of them, or the two colors
receive pendant edges, which can both be removed. -/
lemma remove_degree_two (q : ℝ) (hq : 0 < q) (H : Finset (Sym2 V)) (a b c d : V)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
      q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    (∀ K : Finset (Sym2 V), K ⊂ H → ∀ I ⊆ H \ K,
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
    ((∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      0 ≤ ∑ R ∈ H.powerset, F R (H \ R)) →
    0 ≤ ∑ R ∈ H.powerset, F R (H \ R) := by
  intro x y F small core
  by_cases hh : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H
  · exact core hh
  push Not at hh
  obtain ⟨v,ha,hb',hc,hd,u,w,huw,hu,hw,hn⟩ := hh
  let e := s(v,u)
  let g := s(v,w)
  let K := (H.erase e).erase g
  have he : e ∈ H := hu
  have hg : g ∈ H := hw
  have heq : g ≠ e := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h <;> grind
  have hg' : g ∈ H.erase e := mem_erase.mpr ⟨heq,hg⟩
  have hK : insert g K = H.erase e := insert_erase hg'
  have hE : insert e (insert g K) = H := by rw [hK, insert_erase he]
  have h₀ := small K (ssubset_trans (erase_ssubset hg') (erase_ssubset he)) ∅ (empty_subset _)
  have h₁ := small (H.erase e) (erase_ssubset he) {e}
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨he,notMem_erase _ _⟩))
  simp only [empty_union] at h₀
  simp only [singleton_union,← hK] at h₁
  have hv : ∀ t, s(v,t) ∉ K := by
    intro t ht
    obtain ⟨htw,ht⟩ := mem_erase.mp ht
    obtain ⟨htu,ht⟩ := mem_erase.mp ht
    exact hn t (fun h => htu (by rw [h])) (fun h => htw (by rw [h])) ht
  have fact (f : Sym2 V) (hf : f = e ∨ f = g) (A : Finset (Sym2 V)) (hA : A ⊆ K) :
      CC (insert f A) + 1 = CC A ∧
      x (insert f A) = x A ∧ y (insert f A) = y A := by
    have hp : ∃ t, f = s(v,t) ∧ v ≠ t := by
      rcases hf with rfl | rfl
      · exact ⟨u,rfl,(hb _ _ hu).1⟩
      · exact ⟨w,rfl,(hb _ _ hw).1⟩
    obtain ⟨t,rfl,ht⟩ := hp
    have hi : ∀ p, s(v,p) ∉ A := fun p h => hv p (hA h)
    refine ⟨?_,?_,?_⟩
    · simpa only [if_neg (missing_endpoint hi ht)] using count_insert A v t
    · simp only [x,pendant hi ha hb']
    · simp only [y,pendant hi hc hd]
  rw [← hE]
  refine two_in_series (show e ∉ insert g K by rw [hK]; exact notMem_erase _ _)
    (notMem_erase _ _) q hq F ?_ ?_ h₀ h₁
  · intro f hf A hA B
    obtain ⟨hk,hx,hy⟩ := fact f hf A hA
    unfold F
    rw [hx,hy,← hk]
    simp only [pow_add,pow_one]
    ring
  · intro f hf B hB A
    obtain ⟨hk,hx,hy⟩ := fact f hf B hB
    unfold F
    rw [hx,hy,← hk]
    simp only [pow_add,pow_one]
    ring

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma color_descend (H : Finset α) (f : α → β) (F : Finset β → Finset β → ℝ)
    (base : (∀ L : Finset β, L ⊂ H.image f → ∀ I ⊆ H.image f \ L,
      0 ≤ ∑ S ∈ L.powerset, F (I ∪ S) (I ∪ (L \ S))) →
      0 ≤ ∑ S ∈ (H.image f).powerset, F S (H.image f \ S))
    (small : ∀ K : Finset α, K ⊂ H → ∀ I ⊆ (H \ K).image f,
      0 ≤ ∑ S ∈ K.powerset, F (I ∪ S.image f) (I ∪ (K \ S).image f)) :
    0 ≤ ∑ S ∈ H.powerset, F (S.image f) ((H \ S).image f) := by
  by_cases hi : Set.InjOn f ↑H
  · rw [color_injective hi F]
    apply base
    intro L hL I hI
    let K := H.filter (fun x => f x ∈ L)
    have hK : K ⊆ H := filter_subset _ _
    have hiK : Set.InjOn f ↑K := hi.mono (Finset.coe_subset.mpr hK)
    have he : K.image f = L := by
      ext y
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hx).2
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (hL.1 hy)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
    have hs : K ⊂ H := Finset.ssubset_iff_subset_ne.mpr
      ⟨hK,fun h => hL.2 (by rw [← h,he])⟩
    have hsubI : I ⊆ (H \ K).image f := by
      rw [image_sdiff_of_injOn hi hK, he]
      exact hI
    have ht := small K hs I hsubI
    rw [color_injective hiK (fun A B => F (I ∪ A) (I ∪ B)), he] at ht
    exact ht
  · unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨e, he, g, hg, heq, hne⟩ := hi
    have hs : g ∈ H.erase e := mem_erase.mpr ⟨Ne.symm hne,hg⟩
    let K := (H.erase e).erase g
    have hk : insert g K = H.erase e := insert_erase hs
    have h₁ : insert g K ⊂ H := hk.symm ▸ erase_ssubset he
    have h₂ : K ⊂ H := ssubset_trans (erase_ssubset hs) (erase_ssubset he)
    have h₃ : e ∉ insert g K := hk.symm ▸ notMem_erase e H
    have h₄ : insert e (insert g K) = H := by rw [hk, insert_erase he]
    have hm := small _ h₁ ∅ (empty_subset _)
    have hd := small _ h₂ {f g} (singleton_subset_iff.mpr
      (mem_image_of_mem f (mem_sdiff.mpr ⟨hg,notMem_erase _ _⟩)))
    simp only [empty_union] at hm
    simp only [singleton_union] at hd
    rw [← h₄, color_twins h₃ (notMem_erase _ _) heq F]
    exact add_nonneg hm (mul_nonneg (by norm_num) hd)

end

section
variable {α V W : Type*} [DecidableEq α]

lemma number_classes [Finite V] (I : Finset (Sym2 V)) :
    ∃ (n : ℕ) (p : V → Fin n), Function.Surjective p ∧
        ∀ x y, p x = p y ↔ CE x y I := by
  let C := (spanningGraph I).ConnectedComponent
  let : Finite C := Finite.of_surjective _ (components_onto I)
  let : Fintype C := Fintype.ofFinite C
  let e := Fintype.equivFin C
  exact ⟨_,e ∘ (spanningGraph I).connectedComponentMk, e.surjective.comp (components_onto I),
    fun _ _ => e.injective.eq_iff.trans SimpleGraph.ConnectedComponent.eq⟩

lemma project_sign [DecidableEq V] [DecidableEq W] [Finite V] [Finite W] (q : ℝ) (H : Finset α)
    (f : α → Sym2 V) (I : Finset (Sym2 V)) (a b c d : V)
    (p : V → W) (hp : Function.Surjective p)
    (hk : ∀ a b, p a = p b ↔ CE a b I) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let u := fun A => if CE (p a) (p b) A then (1:ℝ) else 0
    let v := fun A => if CE (p c) (p d) A then (1:ℝ) else 0
    let g := Sym2.map p ∘ f
    (∑ S ∈ H.powerset,
      let R := I ∪ S.image f
      let B := I ∪ (H \ S).image f
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B)) =
    ∑ S ∈ H.powerset,
      let R := S.image g
      let B := (H \ S).image g
      q ^ (CC R + CC B) * (u R - u B) * (v R - v B) := by
  intro x y u v g
  have ev (S : Finset α) (a b : V) :
      CE a b (I ∪ S.image f) ↔ CE (p a) (p b) (S.image g) := by
    rw [contract_event I _ p hp hk, image_image]
  have cc (S : Finset α) :
      CC (I ∪ S.image f) = CC (S.image g) :=
    count_of_quot _ _ p hp (ev S)
  refine sum_congr rfl fun S _ => ?_
  dsimp only [x,y,u,v]
  simp only [ev,cc]

/-- Induct on the number of free labels. Contract every fixed edge and
number the resulting vertices at each step of the induction. -/
lemma finite_descent (q : ℝ) (M Z Y : ℕ)
    (core : ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      H.card ≤ M → H.card + CC H ≤ n + Z → n ≤ CC H + Y →
      let x := fun A => if CE a b A then (1:ℝ) else 0
      let y := fun A => if CE c d A then (1:ℝ) else 0
      let F (A D : Finset (Sym2 (Fin n))) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
      (∀ K : Finset (Sym2 (Fin n)), K ⊂ H → ∀ I ⊆ H \ K,
        0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
      0 ≤ ∑ R ∈ H.powerset, F R (H \ R))
    (H : Finset α) (bound : H.card ≤ M) (n : ℕ) (f : α → Sym2 (Fin n)) (I : Finset (Sym2 (Fin n)))
    (hc : H.card + CC (I ∪ H.image f) ≤ CC I + Z)
    (hr : CC I ≤ CC (I ∪ H.image f) + Y)
    (a b c d : Fin n) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    0 ≤ ∑ S ∈ H.powerset,
      let R := I ∪ S.image f
      let B := I ∪ (H \ S).image f
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B) := by
  induction H using Finset.strongInductionOn generalizing n with
  | _ H ih =>
    obtain ⟨m,p,hp,hk⟩ := number_classes I
    let g := Sym2.map p ∘ f
    let x := fun A => if CE (p a) (p b) A then (1:ℝ) else 0
    let y := fun A => if CE (p c) (p d) A then (1:ℝ) else 0
    let F (R B : Finset (Sym2 (Fin m))) :=
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B)
    have eq : CC (I ∪ H.image f) = CC (H.image g) := by
      apply count_of_quot _ _ p hp
      intro u v
      rw [contract_event I _ p hp hk, image_image]
    have hi : CC I = m := (count_class _ p hp hk).trans (Nat.card_fin m)
    rw [eq,hi] at hc hr
    have hm : (H.image g).card + CC (H.image g) ≤ m + Z :=
      le_trans (Nat.add_le_add_right card_image_le _) hc
    have h := color_descend H g F
      (core m _ (p a) (p b) (p c) (p d) (card_image_le.trans bound) hm hr)
      (fun K hK J hJ => ih K hK ((card_le_card hK.1).trans bound) m g J (by
        have hn := label_nullity hK.1 g hJ
        rw [Nat.card_fin] at hn
        omega) (by
        have h₁ := count_bound J
        rw [Nat.card_fin] at h₁
        have h₂ := count_anti (union_subset (hJ.trans (image_mono g sdiff_subset)) (image_mono g hK.1))
        omega) (p a) (p b) (p c) (p d))
    exact le_trans h (le_of_eq (project_sign q H f I a b c d p hp hk).symm)

lemma colored_bounds (q : ℝ) (M Z Y : ℕ)
    (core : ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      H.card ≤ M → H.card + CC H ≤ n + Z → n ≤ CC H + Y →
      let x := fun A => if CE a b A then (1:ℝ) else 0
      let y := fun A => if CE c d A then (1:ℝ) else 0
      let F (A D : Finset (Sym2 (Fin n))) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
      (∀ K : Finset (Sym2 (Fin n)), K ⊂ H → ∀ I ⊆ H \ K,
        0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
      0 ≤ ∑ R ∈ H.powerset, F R (H \ R))
    [Finite V] [DecidableEq V] (I H : Finset (Sym2 V)) (hcard : H.card ≤ M)
    (cycles : H.card + CC (I ∪ H) ≤ CC I + Z)
    (hr : CC I ≤ CC (I ∪ H) + Y)
    (a b c d : V) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    0 ≤ ∑ R ∈ H.powerset, F (I ∪ R) (I ∪ (H \ R)) := by
  obtain ⟨n,p,hp,hk⟩ := number_classes I
  have eq : CC (I ∪ H) = CC (H.image (Sym2.map p ∘ id)) := by
    apply count_of_quot _ _ p hp
    intro u v
    rw [contract_event I _ p hp hk, Function.comp_id]
  have hi : CC I = n := (count_class _ p hp hk).trans (Nat.card_fin n)
  have hs := finite_descent q M Z Y core H hcard n (Sym2.map p ∘ id) ∅ (by
    rw [empty_union,count_empty,Nat.card_fin,← eq]
    omega) (by
    rw [empty_union,count_empty,Nat.card_fin,← eq]
    omega) (p a) (p b) (p c) (p d)
  simp only [empty_union] at hs
  have hf := le_trans hs (le_of_eq (project_sign q H id I a b c d p hp hk).symm)
  simpa only [image_id] using hf

lemma principal (q : ℝ) (M Z Y : ℕ)
    (core : ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      H.card ≤ M → H.card + CC H ≤ n + Z → n ≤ CC H + Y →
      let x := fun A => if CE a b A then (1:ℝ) else 0
      let y := fun A => if CE c d A then (1:ℝ) else 0
      let F (A D : Finset (Sym2 (Fin n))) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
      (∀ K : Finset (Sym2 (Fin n)), K ⊂ H → ∀ I ⊆ H \ K,
        0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
      0 ≤ ∑ R ∈ H.powerset, F R (H \ R))
    [Fintype V] (G : SimpleGraph V) (bound : G.edgeFinset.card ≤ M)
    (cycles : G.edgeFinset.card + CC G.edgeFinset ≤ Nat.card V + Z)
    (hr : Nat.card V ≤ CC G.edgeFinset + Y)
    (z : Sym2 V → ℝ)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (a b c d : V) :
    CorrelationInequality G q z a b c d := by
  apply sufficient G q z hz a b c d
  intro I H hd hh
  have size := nullity_mono hh
  rw [card_union_of_disjoint hd] at size
  have ci := rank_size I
  have hcard : H.card ≤ M := (card_le_card (subset_union_right.trans hh)).trans bound
  refine colored_bounds q M Z Y core I H hcard (by omega) ?_ a b c d
  have := count_bound I
  have := count_anti hh
  omega

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

omit [Finite V] [DecidableEq V] in
lemma equal_query {a b c d : V} (he : s(a,b) = s(c,d)) (A : Finset (Sym2 V)) :
    CE a b A ↔ CE c d A := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact ⟨SimpleGraph.Reachable.symm,SimpleGraph.Reachable.symm⟩

lemma core_case (q : ℝ) (hq : 0 < q) (H : Finset (Sym2 V)) (a b c d : V) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
      q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    (a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      CE a b H → CE c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      0 ≤ ∑ R ∈ H.powerset, F R (H \ R)) →
    (∀ K : Finset (Sym2 V), K ⊂ H → ∀ I ⊆ H \ K,
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
    0 ≤ ∑ R ∈ H.powerset, F R (H \ R) := by
  intro x y F core small
  by_cases hab : a = b
  · have hx (R : Finset (Sym2 V)) : x R = 1 :=
      if_pos (hab ▸ (show CE a a R from SimpleGraph.Reachable.rfl))
    simp only [F,hx,sub_self,mul_zero,zero_mul,sum_const_zero,le_refl]
  by_cases hcd : c = d
  · have hy (R : Finset (Sym2 V)) : y R = 1 :=
      if_pos (hcd ▸ (show CE c c R from SimpleGraph.Reachable.rfl))
    simp only [F,hy,sub_self,mul_zero,sum_const_zero,le_refl]
  by_cases he : s(a,b) = s(c,d)
  · have hxy (R : Finset (Sym2 V)) : x R = y R := by simp only [x,y,equal_query he]
    apply sum_nonneg
    intro R _
    unfold F
    rw [hxy,hxy,mul_assoc]
    exact mul_nonneg (pow_nonneg hq.le _) (mul_self_nonneg _)
  by_cases hx : CE a b H
  swap
  · have ht (R : Finset (Sym2 V)) (hr : R ⊆ H) : x R = 0 :=
      if_neg (fun h => hx (inc_conn hr h))
    apply sum_nonneg
    intro R hr
    simp only [F,ht R (mem_powerset.mp hr),ht _ (show H \ R ⊆ H from sdiff_subset),
      sub_self,mul_zero,zero_mul,le_refl]
  by_cases hy : CE c d H
  swap
  · have ht (R : Finset (Sym2 V)) (hr : R ⊆ H) : y R = 0 :=
      if_neg (fun h => hy (inc_conn hr h))
    apply sum_nonneg
    intro R hr
    simp only [F,ht R (mem_powerset.mp hr),ht _ (show H \ R ⊆ H from sdiff_subset),
      sub_self,mul_zero,le_refl]
  by_cases hm : s(a,b) ∉ H ∧ s(c,d) ∉ H
  swap
  · let E := (H.erase s(a,b)).erase s(c,d)
    have hs : E ⊂ H := by
      apply (Finset.ssubset_iff_of_subset (show E ⊆ H from
        (erase_subset _ _).trans (erase_subset _ _))).mpr
      by_cases h : s(a,b) ∈ H
      · exact ⟨_,h,fun hin => notMem_erase _ _ (mem_erase.mp hin).2⟩
      · exact ⟨s(c,d),Classical.byContradiction fun hn => hm ⟨h,hn⟩,notMem_erase _ _⟩
    have h := small E hs ∅ (empty_subset _)
    simp only [empty_union] at h
    exact h.trans (remove_queries H a b c d q hq.le)
  by_cases hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))
  · exact remove_degree_two q hq H a b c d hb small (core hab hcd he hm.1 hm.2 hx hy hb)
  push Not at hb
  obtain ⟨u,v,huv,hb⟩ := hb
  obtain ⟨r, hr⟩ := special_edge (H := H) (u := u) (v := v) (fun h => hb h.1 h.2)
  have h₀ := small _ (erase_ssubset huv) ∅ (empty_subset _)
  have h₁ := small _ (erase_ssubset huv) {s(u,v)}
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huv,notMem_erase _ _⟩))
  simp only [empty_union] at h₀
  simp only [singleton_union] at h₁
  have h := rank_fixed_edge s(u,v) _ (notMem_erase _ H) q hq r hr x y
    (monotone_conn a b) (monotone_conn c d) h₀ h₁
  rwa [insert_erase huv] at h

lemma redundant_insert {A B : Finset (Sym2 V)} (e : Sym2 V) (hab : A ⊆ B)
    (h : CC (insert e A) = CC A) :
    CC (insert e B) = CC B := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) A from mem_insert_self _ _)
    have ht := (eq_count_conn (subset_insert _ _) h.symm u v).mpr hu
    simpa only [if_pos (inc_conn hab ht), Nat.add_zero] using count_insert B u v

/-- An edge pivotal for a query in A is redundant in every extension of A
that already connects the query. -/
lemma pivot_exchange {A B : Finset (Sym2 V)} (e : Sym2 V) (hab : A ⊆ B)
    {a b : V} (ha : ¬ CE a b A)
    (he : CE a b (insert e A)) (hb : CE a b B) :
    CC (insert e B) = CC B := by
  have ha' := count_insert A a b
  have he' := count_insert (insert e A) a b
  have hb' := count_insert B a b
  rw [if_neg ha] at ha'
  rw [if_pos he, Nat.add_zero, insert_comm] at he'
  rw [if_pos hb, Nat.add_zero] at hb'
  have lo : CC A ≤ CC (insert e A) + 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      have h := count_insert A u v
      split at h <;> omega
  have hi := count_anti (subset_insert e (insert s(a,b) A))
  have hr := redundant_insert e (insert_subset_insert s(a,b) hab) (by omega)
  have hc := count_anti (subset_insert e B)
  have hd := count_anti (insert_subset_insert e (subset_insert s(a,b) B))
  omega

lemma extend_closed {A B : Finset (Sym2 V)}
    (h : ∀ e ∈ A, CC (insert e B) = CC B) {a b : V}
    (ha : CE a b A) : CE a b B := by
  apply SimpleGraph.ConnectedComponent.exact
  refine walk_const (spanningGraph B).connectedComponentMk ?_ ha
  intro u v huv
  apply SimpleGraph.ConnectedComponent.sound
  exact (eq_count_conn (subset_insert _ _) (h _ huv).symm u v).mpr
    (mem_conn (mem_insert_self _ _))

end

section
variable {V : Type*} [DecidableEq V]

lemma find_change {S T : Finset (Sym2 V)} {c d : V}
    (hs : CE c d S) (ht : ¬ CE c d T) :
    ∃ f ∈ S, f ∉ T ∧ ∃ A ⊆ S.erase f, ¬ CE c d A ∧
      CE c d (insert f A) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hn : ¬ S ⊆ T := fun h => ht (inc_conn h hs)
    simp only [Finset.subset_iff] at hn
    push Not at hn
    obtain ⟨f,hf,hf'⟩ := hn
    by_cases h : CE c d (S.erase f)
    · obtain ⟨g,hg,hg',A,hA,h₁,h₂⟩ := ih _ (erase_ssubset hf) h
      exact ⟨g,(mem_erase.mp hg).2,hg',A,
        hA.trans (erase_subset_erase _ (erase_subset _ _)),h₁,h₂⟩
    · exact ⟨f,hf,hf',S.erase f,Subset.refl _,h,by rwa [insert_erase hf]⟩

variable [Finite V]

/-- If an edge can change both queries, possibly at different sets,
there is an edge changing both queries at one and the same set. -/
lemma shared_change {H : Finset (Sym2 V)} {a b c d : V} {e : Sym2 V}
    (he : e ∈ H)
    (hx : ∃ S ⊆ H, ¬ CE a b S ∧ CE a b (insert e S))
    (hy : ∃ T ⊆ H, ¬ CE c d T ∧ CE c d (insert e T)) :
    ∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U) := by
  obtain ⟨T,ht,ht₀,ht₁⟩ := hy
  let P := H.powerset.filter fun S =>
    ¬ CE a b S ∧ CE a b (insert e S)
  have hn : P.Nonempty := by
    obtain ⟨S,hs,h⟩ := hx
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,h⟩⟩
  let dist := fun S : Finset (Sym2 V) => (S \ T).card + (T \ S).card
  obtain ⟨S,hs,hmin⟩ := exists_min_image P dist hn
  obtain ⟨hs',hs₀,hs₁⟩ := mem_filter.mp hs
  have hsH := mem_powerset.mp hs'
  have hb : CE c d (insert e S) := by
    refine extend_closed ?_ ht₁
    intro f hf
    rcases mem_insert.mp hf with h | hf
    · rw [h,insert_idem]
    by_cases hfs : f ∈ S
    · rw [insert_eq_of_mem (mem_insert_of_mem hfs)]
    have hp : CE a b (insert f S) := by
      by_contra hno
      have hh := hmin (insert f S) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset (ht hf) hsH),hno,
          inc_conn (insert_subset_insert e (subset_insert f S)) hs₁⟩)
      simp only [dist,insert_sdiff_of_mem S hf,sdiff_insert] at hh
      have := card_erase_lt_of_mem (mem_sdiff.mpr ⟨hf,hfs⟩)
      omega
    exact pivot_exchange f (subset_insert _ _) hs₀ hp hs₁
  by_cases hys : CE c d S
  swap
  · exact ⟨e,he,S,hsH,hs₀,hys,hs₁,hb⟩
  obtain ⟨f,hf,hft,A,hA,h₀,h₁⟩ := find_change hys ht₀
  let U := insert e (S.erase f)
  have hu : U ⊆ H := insert_subset he ((erase_subset _ _).trans hsH)
  have eq : insert f U = insert e S := by unfold U; rw [insert_comm, insert_erase hf]
  have hx₀ : ¬ CE a b U := by
    intro he'
    have hh := hmin (S.erase f) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsH),
        fun h => hs₀ (inc_conn (erase_subset _ _) h),he'⟩)
    have hdiff : T \ S.erase f = T \ S := by
      ext g
      simp only [mem_sdiff,mem_erase]
      grind
    simp only [dist,erase_sdiff_comm,hdiff] at hh
    have := card_erase_lt_of_mem (mem_sdiff.mpr ⟨hf,hft⟩)
    omega
  have hx₁ : CE a b (insert f U) := eq.symm ▸ hs₁
  have hy₀ : ¬ CE c d U := by
    intro hy'
    have hred := pivot_exchange f (hA.trans (subset_insert _ _)) h₀ h₁ hy'
    exact hx₀ ((eq_count_conn (subset_insert _ _) hred.symm a b).mpr hx₁)
  exact ⟨f,hsH hf,U,hu,hx₀,hy₀,hx₁,eq.symm ▸ hb⟩

end

section
variable {V : Type*} [DecidableEq V]

lemma supported {A B H : Finset (Sym2 V)} {a b : V} (ha : A ⊆ H)
    (h : ∀ f ∈ A, (∃ S ⊆ H, ¬ CE a b S ∧
        CE a b (insert f S)) → f ∈ B) :
    CE a b A → CE a b B := by
  intro hc
  by_contra hn
  obtain ⟨f,hf,hf',S,hs,h₀,h₁⟩ := find_change hc hn
  exact hf' (h f hf ⟨S,hs.trans ((erase_subset _ _).trans ha),h₀,h₁⟩)

variable [Finite V]

lemma reverse_change {S : Finset (Sym2 V)} {a b u v : V}
    (h₀ : ¬ CE a b S) (h₁ : CE a b (insert s(u,v) S)) :
    ¬ CE u v S ∧ CE u v (insert s(a,b) S) := by
  constructor
  · intro hu
    have hc := count_insert S u v
    rw [if_pos hu, Nat.add_zero] at hc
    exact h₀ ((eq_count_conn (subset_insert _ _) hc.symm a b).mpr h₁)
  · have hc := pivot_exchange s(u,v) (subset_insert s(a,b) S) h₀ h₁
      (mem_conn (mem_insert_self _ _))
    exact (eq_count_conn (subset_insert _ _) hc.symm u v).mpr
      (mem_conn (mem_insert_self _ _))

/-- The support of a pair query contains the entire support of each
endpoint query of an edge in it. -/
lemma support_closed {H : Finset (Sym2 V)} {a b u v : V} (he : s(u,v) ∈ H)
    (hx : ∃ S ⊆ H, ¬ CE a b S ∧ CE a b (insert s(u,v) S))
    {f : Sym2 V}
    (hy : ∃ T ⊆ H, ¬ CE u v T ∧ CE u v (insert f T)) :
    ∃ U ⊆ H, ¬ CE a b U ∧ CE a b (insert f U) := by
  induction f using Sym2.ind with
  | _ p q =>
    obtain ⟨T,ht,ht₀,ht₁⟩ := hy
    obtain ⟨g,_,U,hu,hx₀,hy₀,hx₁,hy₁⟩ :=
      shared_change he hx ⟨T,ht,reverse_change ht₀ ht₁⟩
    have hc := pivot_exchange g (subset_insert s(p,q) U) hy₀ hy₁
      (mem_conn (mem_insert_self _ _))
    exact ⟨U,hu,hx₀,(eq_count_conn (subset_insert _ _) hc.symm a b).mpr
      (inc_conn (insert_subset_insert _ (subset_insert _ _)) hx₁)⟩

lemma count_split {P H : Finset (Sym2 V)} (hp : P ⊆ H)
    (h : ∀ u v, s(u,v) ∈ P → ∀ f ∈ H,
      (∃ S ⊆ H, ¬ CE u v S ∧ CE u v (insert f S)) → f ∈ P)
    {A B : Finset (Sym2 V)} (ha : A ⊆ P) (hb : B ⊆ H) (hd : Disjoint P B) :
    CC (A ∪ B) + Nat.card V = CC A + CC B := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union,count_empty,add_comm]
  | @insert e A _ ih =>
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv,ha⟩ := insert_subset_iff.mp ha
      specialize ih ha
      have hh := union_subset (ha.trans hp) hb
      have ht : CE u v (A ∪ B) ↔ CE u v A := by
        refine ⟨supported hh ?_,inc_conn subset_union_left⟩
        intro f hf hs
        exact (mem_union.mp hf).resolve_right (Finset.disjoint_left.mp hd (h u v huv f (hh hf) hs))
      have h₁ := count_insert (A ∪ B) u v
      have h₂ := count_insert A u v
      rw [insert_union]
      simp only [ht] at h₁
      omega

end

section
variable {V : Type*} [DecidableEq V] [Finite V]

lemma cancel_swap {α : Type*} [DecidableEq α] (H P : Finset α) (hp : P ⊆ H)
    (x y : Finset α → ℝ) (k : Finset α → ℕ) (n : ℕ) (w : ℕ → ℝ)
    (hx : ∀ R ⊆ H, x R = x (R ∩ P)) (hy : ∀ R ⊆ H, y R = y (R \ P))
    (hk : ∀ R ⊆ H, k R + n = k (R ∩ P) + k (R \ P)) :
    ∑ R ∈ H.powerset, w (k R + k (H \ R)) * (x R - x (H \ R)) * (y R - y (H \ R)) = 0 := by
  let f (R : Finset α) := (R \ P) ∪ (P \ R)
  let F (R : Finset α) := w (k R + k (H \ R)) * (x R - x (H \ R)) * (y R - y (H \ R))
  have hm (R : Finset α) (h : R ∈ H.powerset) : f R ∈ H.powerset :=
    mem_powerset.mpr (union_subset (sdiff_subset.trans (mem_powerset.mp h)) (sdiff_subset.trans hp))
  have hf (R : Finset α) : f (f R) = R := by
    ext e
    simp only [f,mem_union,mem_sdiff]
    grind
  have neg (R : Finset α) (h : R ∈ H.powerset) : F R + F (f R) = 0 := by
    have hr := mem_powerset.mp h
    have hs := mem_powerset.mp (hm R h)
    have hb : H \ R ⊆ H := sdiff_subset
    have ht : H \ f R ⊆ H := sdiff_subset
    have a₁ : f R ∩ P = (H \ R) ∩ P := by
      ext e
      have := @hp e
      simp only [f,mem_inter,mem_union,mem_sdiff]
      grind
    have a₂ : f R \ P = R \ P := by
      ext e
      simp only [f,mem_union,mem_sdiff]
      grind
    have a₃ : (H \ f R) ∩ P = R ∩ P := by
      ext e
      have := @hp e
      simp only [f,mem_inter,mem_union,mem_sdiff]
      grind
    have a₄ : (H \ f R) \ P = (H \ R) \ P := by
      ext e
      simp only [f,mem_union,mem_sdiff]
      grind
    have ck : k (f R) + k (H \ f R) = k R + k (H \ R) := by
      have ha := hk R hr
      have hb' := hk _ hb
      have hc := hk _ hs
      have hd := hk _ ht
      rw [a₁,a₂] at hc
      rw [a₃,a₄] at hd
      omega
    unfold F
    rw [ck,hx R hr,hx _ hb,hx _ hs,hx _ ht,hy R hr,hy _ hb,hy _ hs,hy _ ht,a₁,a₂,a₃,a₄]
    ring
  refine sum_involution (fun R _ => f R) neg ?_ hm (fun R _ => hf R)
  intro R h hn he
  have h' := neg R h
  change f R = R at he
  rw [he] at h'
  exact hn (by linarith)

/-- In the absence of a common pivot, swapping just the support of the
first query reverses the sign and preserves the sum of component counts.
This works for any function of that count. -/
lemma no_pivot_zero (H : Finset (Sym2 V)) (a b c d : V)
    (hn : ¬ (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U))) (w : ℕ → ℝ) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    ∑ R ∈ H.powerset, w (CC R + CC (H \ R)) *
      (x R - x (H \ R)) * (y R - y (H \ R)) = 0 := by
  intro x y
  let P := H.filter fun e => ∃ S ⊆ H, ¬ CE a b S ∧
    CE a b (insert e S)
  have hp : P ⊆ H := filter_subset _ _
  apply cancel_swap H P hp x y CC (Nat.card V) w
  · intro R hr
    have hc : CE a b R ↔ CE a b (R ∩ P) :=
      ⟨supported hr fun e he hx => mem_inter.mpr ⟨he,mem_filter.mpr ⟨hr he,hx⟩⟩,
       inc_conn inter_subset_left⟩
    simp only [x,hc]
  · intro R hr
    have hc : CE c d R ↔ CE c d (R \ P) :=
      ⟨supported hr fun e he hy => mem_sdiff.mpr
        ⟨he,fun h => hn (shared_change (hr he) (mem_filter.mp h).2 hy)⟩,inc_conn sdiff_subset⟩
    simp only [y,hc]
  · intro R hr
    have hb : R \ P ⊆ H := sdiff_subset.trans hr
    have hh := count_split hp
      (fun _ _ he _ hf h => mem_filter.mpr
        ⟨hf,support_closed (hp he) (mem_filter.mp he).2 h⟩)
      (show R ∩ P ⊆ P from inter_subset_right) hb disjoint_sdiff_self_right
    have he : (R ∩ P) ∪ (R \ P) = R := by
      ext e
      simp only [mem_union,mem_inter,mem_sdiff]
      grind
    rwa [he] at hh

end

section
variable {α V : Type*} [DecidableEq α]

lemma twice_flip (H : Finset α) (x y : Finset α → ℝ) :
    (∑ R ∈ H.powerset, (x R - x (H \ R)) * (y R - y (H \ R))) =
      2 * ((∑ R ∈ H.powerset, x R * y R) - ∑ R ∈ H.powerset, x R * y (H \ R)) := by
  let F (A B : Finset α) := x A * y A - x A * y B
  have he : (∑ R ∈ H.powerset, F R (H \ R)) = ∑ R ∈ H.powerset, F (H \ R) R := by
    refine sum_bij' (fun R _ => H \ R) (fun R _ => H \ R)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro R hr
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hr)]
  rw [← sum_sub_distrib, two_mul]
  change _ = (∑ R ∈ H.powerset, F R (H \ R)) + ∑ R ∈ H.powerset, F R (H \ R)
  conv_rhs => rhs; rw [he]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold F; ring

lemma strict_flip {e : α} {K : Finset α} (he : e ∉ K) (x y : Finset α → ℝ)
    (hx : Monotone x) (hy : Monotone y) {S : Finset α} (hs : S ⊆ K)
    (h₁ : x S = 0) (h₂ : y S = 0) (h₃ : x (insert e S) = 1) (h₄ : y (insert e S) = 1) :
    2 ≤ ∑ R ∈ (insert e K).powerset,
      (x R - x (insert e K \ R)) * (y R - y (insert e K \ R)) := by
  rw [twice_flip, color_insert he (fun A B => x A * y B), sum_powerset_insert he]
  let g (R : Finset α) := insert e R
  have hi : Monotone g := fun _ _ hab => insert_subset_insert e hab
  have hf := add_le_add (flip_bound K x _ hx (hy.comp hi)) (flip_bound K _ y (hx.comp hi) hy)
  have hc : 1 ≤ ∑ R ∈ K.powerset, (x (g R) - x R) * (y (g R) - y R) := by
    have hg (R : Finset α) : R ≤ g R := subset_insert _ _
    have ht := single_le_sum (f := fun R => (x (g R) - x R) * (y (g R) - y R))
      (fun R _ => mul_nonneg (sub_nonneg.mpr (hx (hg R))) (sub_nonneg.mpr (hy (hg R))))
      (mem_powerset.mpr hs)
    simpa only [g, h₁, h₂, h₃, h₄, sub_zero, one_mul] using ht
  simp only [sub_mul, mul_sub, sum_sub_distrib, g] at hc
  dsimp only [Function.comp_apply,g] at hf
  linarith

variable [DecidableEq V]

lemma uniform_gap (H : Finset (Sym2 V)) (a b c d : V)
    (h : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U)) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    2 ≤ ∑ R ∈ H.powerset, (x R - x (H \ R)) * (y R - y (H \ R)) := by
  obtain ⟨e,he,S,hs,h₁,h₂,h₃,h₄⟩ := h
  have hn : e ∉ S := fun h => h₁ (by rwa [insert_eq_of_mem h] at h₃)
  have ht := strict_flip (notMem_erase e H) _ _ (monotone_conn a b) (monotone_conn c d)
    (subset_erase.mpr ⟨hs,hn⟩) (if_neg h₁) (if_neg h₂) (if_pos h₃) (if_pos h₄)
  rwa [insert_erase he] at ht

end

section
variable {α V : Type*}

lemma signed_min (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (N k r : ℕ) (D : ℝ)
    (hk : k ≤ N) (hd : -1 ≤ D ∧ D ≤ 1) (hneg : D < 0 → N ≤ k + r) :
    q ^ N * ((1 + q ^ r) * D - (1 - q ^ r)) ≤ 2 * q ^ r * (q ^ k * D) := by
  by_cases h : D < 0
  · have h₁ := mul_le_mul_of_nonpos_right (pow_le_pow_of_le_one hq hq' (hneg h)) h.le
    rw [pow_add] at h₁
    have h₂ := mul_nonneg (pow_nonneg hq N)
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := r) hq hq')) (by linarith [hd.1] : 0 ≤ D + 1))
    linarith only [h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq' hk)
      (mul_nonneg (pow_nonneg hq r) (le_of_not_gt h))
    have h₂ := mul_nonneg (pow_nonneg hq N)
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := r) hq hq')) (sub_nonneg.mpr hd.2))
    linarith only [h₁,h₂]

lemma signed_gap (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (N r : ℕ)
    (s : Finset α) (K : α → ℕ) (D : α → ℝ)
    (hw : (s.card : ℝ) - 2 ≤ ((s.card : ℝ) + 2) * q ^ r)
    (hk : ∀ a ∈ s, K a ≤ N) (hd : ∀ a ∈ s, -1 ≤ D a ∧ D a ≤ 1)
    (hn : ∀ a ∈ s, D a < 0 → N ≤ K a + r) (hg : 2 ≤ ∑ a ∈ s, D a) :
    0 ≤ ∑ a ∈ s, q ^ K a * D a := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos hq r))
  have hs := sum_le_sum (s := s) fun a ha =>
    signed_min q hq.le hq' N (K a) r (D a) (hk a ha) (hd a ha) (hn a ha)
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hs
  apply le_trans _ hs
  apply mul_nonneg (pow_nonneg hq.le _)
  have := mul_le_mul_of_nonneg_left hg (add_nonneg zero_le_one (pow_nonneg hq.le r))
  linarith

variable [DecidableEq V] [Finite V]

/-- A uniform interval of cluster parameters up to 1, independent of all
activities. A negative summand costs two units of rank, one in each color. -/
lemma window_sign (m r : ℕ) (H : Finset (Sym2 V)) (hm : H.card ≤ m)
    (a b c d : V) (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (bnd : (m - 2) / 2 ≤ r ∨ H.card + CC H ≤ Nat.card V + r ∨
      Nat.card V ≤ CC H + r + 2)
    (hw : (2:ℝ)^m - 2 ≤ (2^m + 2) * q ^ r) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B) := by
  intro x y
  by_cases hp : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U)
  swap
  · exact le_of_eq (no_pivot_zero H a b c d hp (fun k => q ^ k)).symm
  let N := Nat.card V + CC H
  let K := fun R : Finset (Sym2 V) => CC R + CC (H \ R)
  let D := fun R => (x R - x (H \ R)) * (y R - y (H \ R))
  have hw' : (H.powerset.card : ℝ) - 2 ≤ ((H.powerset.card : ℝ) + 2) * q ^ r := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
    have h₁ := mul_nonneg (sub_nonneg.mpr h₀)
      (sub_nonneg.mpr (pow_le_one₀ (n := r) hq.le hq'))
    linarith only [hw,h₁]
  simp only [mul_assoc]
  refine signed_gap q hq hq' N r H.powerset K D hw'
    (fun _ hr => (moment_bounds hr).1) ?_ ?_ (uniform_gap H a b c d hp)
  · intro R _
    dsimp only [D,x,y]
    split_ifs <;> norm_num
  · intro R hr h
    have h₁ := mem_powerset.mp hr
    have h₂ : H \ R ⊆ H := sdiff_subset
    have h₃ : CC H < CC R := by
      by_contra! hle
      have he := eq_count_conn h₁ (le_antisymm hle (count_anti h₁))
      have hx : x R = x H := by simp only [x,he]
      have hy : y R = y H := by simp only [y,he]
      dsimp only [D] at h
      rw [hx,hy] at h
      exact h.not_ge (mul_nonneg (sub_nonneg.mpr (monotone_conn a b h₂))
        (sub_nonneg.mpr (monotone_conn c d h₂)))
    have h₄ : CC H < CC (H \ R) := by
      by_contra! hle
      have he := eq_count_conn h₂ (le_antisymm hle (count_anti h₂))
      have hx : x (H \ R) = x H := by simp only [x,he]
      have hy : y (H \ R) = y H := by simp only [y,he]
      dsimp only [D] at h
      rw [hx,hy] at h
      exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (monotone_conn a b h₁))
        (sub_nonpos.mpr (monotone_conn c d h₁)))
    have h₅ := rank_size R
    have h₆ := rank_size (H \ R)
    have h₇ := card_sdiff_add_card_eq_card h₁
    dsimp only [N,K]
    omega

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

/-- Adding a set of edges to a larger configuration cannot merge more classes. -/
lemma rank_gain {A B : Finset (Sym2 V)} (hab : A ⊆ B) (C : Finset (Sym2 V)) :
    CC B + CC (C ∪ A) ≤
      CC A + CC (C ∪ B) := by
  induction C using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert e C _ ih =>
    rw [insert_union, insert_union]
    induction e using Sym2.ind with
    | _ a b =>
      have hr := count_insert (C ∪ A) a b
      have hb := count_insert (C ∪ B) a b
      by_cases h : CE a b (C ∪ A)
      · rw [if_pos h] at hr
        rw [if_pos (inc_conn (union_subset_union (Subset.refl C) hab) h)] at hb
        omega
      · rw [if_neg h] at hr
        split at hb <;> omega

/-- Equality in subadditivity of rank persists on every pair of subsets. -/
lemma modular_subset {P Q : Finset (Sym2 V)}
    (h : Nat.card V + CC (P ∪ Q) = CC P + CC Q)
    {A B : Finset (Sym2 V)} (ha : A ⊆ P) (hb : B ⊆ Q) :
    Nat.card V + CC (A ∪ B) = CC A + CC B := by
  have h₁ := rank_gain ha B
  rw [union_comm B A, union_comm B P] at h₁
  have h₂ := rank_gain hb P
  have h₃ := rank_union A B
  omega

lemma modular_square {P Q : Finset (Sym2 V)}
    (h : Nat.card V + CC (P ∪ Q) = CC P + CC Q)
    {A B : Finset (Sym2 V)} (ha : A ⊆ P) (hb : B ⊆ Q) :
    CC (A ∪ B) + CC (P ∪ Q) =
      CC (Q ∪ A) + CC (P ∪ B) := by
  rw [union_comm Q A]
  have h₁ := modular_subset h ha (Subset.refl Q)
  have h₂ := modular_subset h (Subset.refl P) hb
  have h₃ := modular_subset h ha hb
  omega

/-- A connection across a direct sum is the conjunction of the two
connections obtained by wiring the other summand. -/
lemma modular_conn {P Q : Finset (Sym2 V)}
    (h : Nat.card V + CC (P ∪ Q) = CC P + CC Q)
    {A B : Finset (Sym2 V)} (ha : A ⊆ P) (hb : B ⊆ Q) (a b : V) :
    CE a b (A ∪ B) ↔
      CE a b (Q ∪ A) ∧ CE a b (P ∪ B) := by
  constructor
  · intro hx
    refine ⟨inc_conn (union_subset subset_union_right (hb.trans subset_union_left)) hx,
      inc_conn (union_subset_union ha (Subset.refl B)) hx⟩
  rintro ⟨h₁,h₂⟩
  by_contra hn
  have hm := modular_square h ha hb
  have h₀ := count_insert (A ∪ B) a b
  have h₃ := count_insert (Q ∪ A) a b
  have h₄ := count_insert (P ∪ B) a b
  have h₅ := count_insert (P ∪ Q) a b
  have h₆ := rank_gain (insert_subset_insert s(a,b) (union_subset_union ha (Subset.refl B))) Q
  have e₁ : Q ∪ insert s(a,b) (A ∪ B) = insert s(a,b) (Q ∪ A) := by
    ext x
    have := @hb x
    simp only [mem_insert,mem_union]
    grind
  have e₂ : Q ∪ insert s(a,b) (P ∪ B) = insert s(a,b) (P ∪ Q) := by
    ext x
    have := @hb x
    simp only [mem_insert,mem_union]
    grind
  rw [e₁,e₂] at h₆
  rw [if_neg hn] at h₀
  rw [if_pos h₁] at h₃
  rw [if_pos h₂] at h₄
  split at h₅ <;> omega

end

section
variable {α : Type*} [DecidableEq α]

lemma color_order (H : Finset α) (w x y : Finset α → ℝ)
    (hw : ∀ R ⊆ H, w (H \ R) = w R) :
    (0 ≤ ∑ R ∈ H.powerset, w R * (x R - x (H \ R)) * (y R - y (H \ R))) ↔
      (∑ R ∈ H.powerset, w R * x R * y (H \ R)) ≤
        ∑ R ∈ H.powerset, w R * x R * y R := by
  let F (R : Finset α) := w R * x R * y R - w R * x R * y (H \ R)
  have he : (∑ R ∈ H.powerset, F R) = ∑ R ∈ H.powerset, F (H \ R) := by
    refine sum_bij' (fun R _ => H \ R) (fun R _ => H \ R)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro R hr
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hr)]
  have he' : (∑ R ∈ H.powerset, w R * (x R - x (H \ R)) * (y R - y (H \ R))) =
      (∑ R ∈ H.powerset, F R) + ∑ R ∈ H.powerset, F R := by
    conv_rhs => rhs; rw [he]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun R hr => ?_
    unfold F
    rw [hw R (mem_powerset.mp hr), Finset.sdiff_sdiff_eq_self (mem_powerset.mp hr)]
    ring
  rw [he']
  simp only [F,sum_sub_distrib]
  constructor <;> intro h <;> linarith

lemma separate_sum {P Q : Finset α} (hd : Disjoint P Q) (w : Finset α → ℝ) :
    (∑ R ∈ (P ∪ Q).powerset, w R) =
      ∑ A ∈ P.powerset, ∑ B ∈ Q.powerset, w (A ∪ B) := by
  rw [← sum_product P.powerset Q.powerset (fun p => w (p.1 ∪ p.2))]
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun R _ => (R ∩ P, R ∩ Q)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,B⟩ h
    simp only [mem_product,mem_powerset] at h ⊢
    exact union_subset_union h.1 h.2
  · intro R _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨A,B⟩ h
    simp only [mem_product,mem_powerset] at h
    apply Prod.ext <;> change _ ∩ _ = _ <;> ext x <;>
      have ha := @h.1 x <;> have hb := @h.2 x <;> have hd' := @Finset.disjoint_left.mp hd x <;>
      simp only [mem_inter,mem_union] <;> grind
  · intro R h
    ext x
    have hs := mem_powerset.mp h
    have := @hs x
    simp only [mem_union,mem_inter] at this ⊢
    grind
  · exact fun _ _ => rfl

lemma split_sum {P Q : Finset α} (hd : Disjoint P Q) (w f g : Finset α → ℝ)
    (c : ℝ) (h : ∀ A ⊆ P, ∀ B ⊆ Q, c * w (A ∪ B) = f A * g B) :
    c * (∑ R ∈ (P ∪ Q).powerset, w R) =
      (∑ A ∈ P.powerset, f A) * ∑ B ∈ Q.powerset, g B := by
  rw [separate_sum hd,mul_sum,sum_mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [mul_sum]
  exact sum_congr rfl fun B hb => h A (mem_powerset.mp ha) B (mem_powerset.mp hb)

lemma color_compl {P Q A B : Finset α} (hd : Disjoint P Q) (ha : A ⊆ P) (hb : B ⊆ Q) :
    (P ∪ Q) \ (A ∪ B) = (P \ A) ∪ (Q \ B) := by
  ext x
  have ha' := @ha x
  have hb' := @hb x
  have hd' := @Finset.disjoint_left.mp hd x
  simp only [mem_sdiff,mem_union]
  grind

end

section
variable {α V : Type*} [DecidableEq α]

/-- Multiplication of two complementary-coloring inequalities. -/
lemma product_order {P Q : Finset α} (hd : Disjoint P Q)
    (w f g : Finset α → ℝ) (c : ℝ) (hc : 0 < c)
    (hw : ∀ A ⊆ P, ∀ B ⊆ Q, c * w (A ∪ B) = f A * g B)
    (hf : ∀ A, 0 ≤ f A) (hg : ∀ B, 0 ≤ g B)
    (x y : Finset α → ℝ) (hx : ∀ R, 0 ≤ x R) (hy : ∀ R, 0 ≤ y R)
    (ex : ∀ A ⊆ P, ∀ B ⊆ Q, x (A ∪ B) = x (Q ∪ A) * x (P ∪ B))
    (ey : ∀ A ⊆ P, ∀ B ⊆ Q, y (A ∪ B) = y (Q ∪ A) * y (P ∪ B))
    (hp : (∑ A ∈ P.powerset, f A * x (Q ∪ A) * y (Q ∪ (P \ A))) ≤
        ∑ A ∈ P.powerset, f A * x (Q ∪ A) * y (Q ∪ A))
    (hq : (∑ B ∈ Q.powerset, g B * x (P ∪ B) * y (P ∪ (Q \ B))) ≤
        ∑ B ∈ Q.powerset, g B * x (P ∪ B) * y (P ∪ B)) :
    (∑ R ∈ (P ∪ Q).powerset, w R * x R * y ((P ∪ Q) \ R)) ≤
      ∑ R ∈ (P ∪ Q).powerset, w R * x R * y R := by
  apply le_of_mul_le_mul_left _ hc
  rw [split_sum hd _ (fun A => f A * x (Q ∪ A) * y (Q ∪ (P \ A)))
        (fun B => g B * x (P ∪ B) * y (P ∪ (Q \ B))) c ?_,
      split_sum hd _ (fun A => f A * x (Q ∪ A) * y (Q ∪ A))
        (fun B => g B * x (P ∪ B) * y (P ∪ B)) c ?_]
  · exact mul_le_mul hp hq
      (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hg _) (hx _)) (hy _))
      (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hf _) (hx _)) (hy _))
  all_goals
    intro A ha B hb
    rw [← mul_assoc, ← mul_assoc, hw A ha B hb, ex A ha B hb]
    first
    | rw [color_compl hd ha hb, ey _ sdiff_subset _ sdiff_subset]
    | rw [ey A ha B hb]
    ring

variable [Finite V] [DecidableEq V]

/-- Multiplication across a direct sum when each side has
some edges common to both colors. -/
lemma common_product {P Q I : Finset (Sym2 V)} (hd : Disjoint P Q)
    (hk : ∀ A ⊆ P, ∀ B ⊆ Q, CC (I ∪ (A ∪ B)) + CC (I ∪ (P ∪ Q)) =
      CC (I ∪ (Q ∪ A)) + CC (I ∪ (P ∪ B)))
    (he : ∀ A ⊆ P, ∀ B ⊆ Q, ∀ a b, CE a b (I ∪ (A ∪ B)) ↔
      CE a b (I ∪ (Q ∪ A)) ∧ CE a b (I ∪ (P ∪ B)))
    (a b c d : V) (q : ℝ) (hq : 0 < q) :
    let x := fun A => if CE a b (I ∪ A) then (1:ℝ) else 0
    let y := fun A => if CE c d (I ∪ A) then (1:ℝ) else 0
    let F (A B : Finset (Sym2 V)) :=
        q ^ (CC (I ∪ A) + CC (I ∪ B)) * (x A - x B) * (y A - y B)
    0 ≤ (∑ A ∈ P.powerset, F (Q ∪ A) (Q ∪ (P \ A))) →
    0 ≤ (∑ B ∈ Q.powerset, F (P ∪ B) (P ∪ (Q \ B))) →
    0 ≤ ∑ R ∈ (P ∪ Q).powerset, F R ((P ∪ Q) \ R) := by
  intro x y F hp ht
  let w (E J A : Finset (Sym2 V)) :=
    q ^ (CC (I ∪ (J ∪ A)) + CC (I ∪ (J ∪ (E \ A))))
  have sym (E J A : Finset (Sym2 V)) (ha : A ⊆ E) : w E J (E \ A) = w E J A := by
    unfold w
    rw [Finset.sdiff_sdiff_eq_self ha,add_comm]
  have hw (R : Finset (Sym2 V)) (hr : R ⊆ P ∪ Q) :
      q ^ (CC (I ∪ ((P ∪ Q) \ R)) +
        CC (I ∪ ((P ∪ Q) \ ((P ∪ Q) \ R)))) =
      q ^ (CC (I ∪ R) + CC (I ∪ ((P ∪ Q) \ R))) := by
    rw [Finset.sdiff_sdiff_eq_self hr, add_comm]
  apply (color_order _ _ x y hw).mpr
  refine product_order hd _ (w P Q) (w Q P) _ (pow_pos hq
      (CC (I ∪ (P ∪ Q)) + CC (I ∪ (P ∪ Q)))) ?_
      (fun _ => pow_nonneg hq.le _) (fun _ => pow_nonneg hq.le _) x y ?_ ?_ ?_ ?_
      ((color_order _ _ (fun A => x (Q ∪ A)) (fun A => y (Q ∪ A)) (sym P Q)).mp hp)
      ((color_order _ _ (fun B => x (P ∪ B)) (fun B => y (P ∪ B)) (sym Q P)).mp ht)
  · intro A ha B hb
    dsimp only [w]
    rw [color_compl hd ha hb,← pow_add, ← pow_add]
    have h₁ := hk A ha B hb
    have h₂ := hk _ (show P \ A ⊆ P from sdiff_subset) _ (show Q \ B ⊆ Q from sdiff_subset)
    congr 1
    omega
  · intro R
    dsimp only [x]
    split <;> norm_num
  · intro R
    dsimp only [y]
    split <;> norm_num
  · intro A ha B hb
    dsimp only [x]
    rw [he A ha B hb]
    split_ifs <;> simp_all only [mul_zero,zero_mul,one_mul] <;> grind
  · intro A ha B hb
    dsimp only [y]
    rw [he A ha B hb]
    split_ifs <;> simp_all only [mul_zero,zero_mul,one_mul] <;> grind

lemma wire_sum {P Q : Finset (Sym2 V)} (hd : Disjoint P Q)
    (h : Nat.card V + CC (P ∪ Q) = CC P + CC Q)
    {K L : Finset (Sym2 V)} (hk : K ⊆ P) (hl : L ⊆ Q)
    (a b c d : V) (q : ℝ) (hq : 0 < q) :
    let F (R B : Finset (Sym2 V)) :=
      let x := fun A => if CE a b A then (1:ℝ) else 0
      let y := fun A => if CE c d A then (1:ℝ) else 0
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B)
    let G (E : Finset (Sym2 V)) :=
      let I := (P ∪ Q) \ E
      ∑ R ∈ E.powerset, F (I ∪ R) (I ∪ (E \ R))
    0 ≤ G K → 0 ≤ G L → 0 ≤ G (K ∪ L) := by
  intro F G hK hL
  let I := (P ∪ Q) \ (K ∪ L)
  have he : I ∪ (K ∪ L) = P ∪ Q := sdiff_union_of_subset (union_subset_union hk hl)
  have h₁ : I ∪ L = (P ∪ Q) \ K := by
    ext x
    have hx := @hl x
    have hy := @hk x
    have hz := @Finset.disjoint_left.mp hd x
    simp only [I,mem_union,mem_sdiff]
    grind
  have h₂ : I ∪ K = (P ∪ Q) \ L := by
    ext x
    have hx := @hl x
    have hy := @hk x
    have hz := @Finset.disjoint_left.mp hd x
    simp only [I,mem_union,mem_sdiff]
    grind
  have h₃ (A B : Finset (Sym2 V)) :
      I ∪ (A ∪ B) = ((P \ K) ∪ A) ∪ ((Q \ L) ∪ B) := by
    ext x
    have hx := @hl x
    have hy := @hk x
    have hz := @Finset.disjoint_left.mp hd x
    simp only [I,mem_union,mem_sdiff]
    grind
  have h₄ (A : Finset (Sym2 V)) : I ∪ (L ∪ A) = Q ∪ ((P \ K) ∪ A) := by
    ext x
    have hx := @hl x
    have hy := @hk x
    have hz := @Finset.disjoint_left.mp hd x
    simp only [I,mem_union,mem_sdiff]
    grind
  have h₅ (B : Finset (Sym2 V)) : I ∪ (K ∪ B) = P ∪ ((Q \ L) ∪ B) := by
    ext x
    have hx := @hl x
    have hy := @hk x
    have hz := @Finset.disjoint_left.mp hd x
    simp only [I,mem_union,mem_sdiff]
    grind
  refine common_product (I := I) (hd.mono hk hl) ?_ ?_ a b c d q hq ?_ ?_
  · intro A ha B hb
    rw [he,h₄,h₅,h₃]
    exact modular_square h (union_subset sdiff_subset (ha.trans hk)) (union_subset sdiff_subset (hb.trans hl))
  · intro A ha B hb z w
    rw [h₄,h₅,h₃]
    exact modular_conn h (union_subset sdiff_subset (ha.trans hk)) (union_subset sdiff_subset (hb.trans hl)) z w
  · simpa only [← union_assoc,h₁] using hK
  · simpa only [← union_assoc,h₂] using hL

lemma modular_sign {P Q : Finset (Sym2 V)} (hd : Disjoint P Q)
    (h : Nat.card V + CC (P ∪ Q) = CC P + CC Q)
    (a b c d : V) (q : ℝ) (hq : 0 < q) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A B : Finset (Sym2 V)) :=
        q ^ (CC A + CC B) * (x A - x B) * (y A - y B)
    0 ≤ (∑ A ∈ P.powerset, F (Q ∪ A) (Q ∪ (P \ A))) →
    0 ≤ (∑ B ∈ Q.powerset, F (P ∪ B) (P ∪ (Q \ B))) →
    0 ≤ ∑ R ∈ (P ∪ Q).powerset, F R ((P ∪ Q) \ R) := by
  have h₀ : (P ∪ Q) \ P = Q := by
    ext x
    have := @Finset.disjoint_left.mp hd x
    simp only [mem_sdiff,mem_union]
    grind
  have h₁ : (P ∪ Q) \ Q = P := by
    ext x
    have := @Finset.disjoint_left.mp hd x
    simp only [mem_sdiff,mem_union]
    grind
  simpa only [h₀,h₁,Finset.sdiff_self,empty_union] using
    wire_sum hd h (Subset.refl P) (Subset.refl Q) a b c d q hq

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

/-- It suffices to treat the case in which every nontrivial split of
the edges has positive intersection dimension. -/
lemma split_case (q : ℝ) (hq : 0 < q) (H : Finset (Sym2 V)) (a b c d : V) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A B : Finset (Sym2 V)) :=
        q ^ (CC A + CC B) * (x A - x B) * (y A - y B)
    ((∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) → 0 ≤ ∑ R ∈ H.powerset, F R (H \ R)) →
    (∀ K : Finset (Sym2 V), K ⊂ H → ∀ I ⊆ H \ K,
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
    0 ≤ ∑ R ∈ H.powerset, F R (H \ R) := by
  intro x y F core small
  by_cases hh : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
      Nat.card V + CC H
  · exact core hh
  push Not at hh
  obtain ⟨P,hp,hne,he⟩ := hh
  let Q := H \ P
  have hu : P ∪ Q = H := by rw [union_comm,sdiff_union_of_subset hp.1]
  have hd : Disjoint P Q := disjoint_sdiff_self_right
  have hm : Nat.card V + CC (P ∪ Q) = CC P + CC Q := by
    refine le_antisymm ?_ (rank_union _ _)
    rw [hu]
    exact he
  have hs : Q ⊂ H := by
    obtain ⟨e,he⟩ := hne
    exact (Finset.ssubset_iff_of_subset sdiff_subset).mpr
      ⟨e,hp.1 he,fun h => (mem_sdiff.mp h).2 he⟩
  have h₁ := small P hp Q (Subset.refl _)
  have h₂ := small Q hs P (by rw [Finset.sdiff_sdiff_eq_self hp.1])
  have ht := modular_sign hd hm a b c d q hq h₁ h₂
  rw [hu] at ht
  exact ht

end

section
variable {α V : Type*} [DecidableEq α]

/-- On every nonconstant coloring, remove one dimension before taking
factorial moments. The two constant colorings cost at most two units of
the uniform gap, so Pascal's rule recovers all the original moments. -/
lemma peel_dimension (H : Finset α) (L : Finset α → ℕ) (D : Finset α → ℝ)
    (hl : ∀ R ⊂ H, R.Nonempty → 0 < L R)
    (hd : ∀ R, D R ≤ 1) (hg : 2 ≤ ∑ R ∈ H.powerset, D R)
    (j : ℕ)
    (h₁ : 0 < j → 0 ≤ ∑ R ∈ H.powerset, ((L R - 1).choose j : ℝ) * D R)
    (h₂ : 0 ≤ ∑ R ∈ H.powerset, ((L R - 1).choose (j+1) : ℝ) * D R) :
    0 ≤ ∑ R ∈ H.powerset, ((L R).choose (j+1) : ℝ) * D R := by
  by_cases hj : j = 0
  · subst j
    have hu : 0 ≤ ∑ R ∈ H.powerset, (D R - (if R = ∅ then (1:ℝ) else 0) -
        (if R = H then (1:ℝ) else 0)) := by
      rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',sum_ite_eq']
      simp only [mem_powerset,empty_subset,subset_refl,if_true]
      linarith
    apply le_trans (add_nonneg hu h₂)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro R hr
    simp only [Nat.zero_add,Nat.choose_one_right]
    by_cases h : L R = 0
    · have h' : R = ∅ ∨ R = H := by
        by_contra! hne
        exact (hl R (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hr,hne.2⟩)
          hne.1).ne' h
      rw [h]
      simp only [Nat.zero_sub,Nat.cast_zero,zero_mul,add_zero]
      split_ifs <;> first | linarith [hd R] | grind
    · have h₃ : (L R : ℝ) = ((L R - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show L R = L R - 1 + 1 by omega)
      rw [h₃]
      split_ifs <;> linarith
  apply le_trans (add_nonneg (h₁ (Nat.pos_of_ne_zero hj)) h₂)
  rw [← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun R _ => ?_)
  rw [← add_mul,← Nat.cast_add]
  cases L R with
  | zero =>
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
  | succ n => rw [Nat.succ_sub_one, Nat.choose_succ_succ]

variable [Finite V] [DecidableEq V]

lemma shifted_sign (H : Finset (Sym2 V)) (a b c d : V) (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H)
    (hp : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U))
    (hyp : ∀ j : ℕ, 0 < j → j + 1 ≤ H.card + CC H - Nat.card V →
        j + 3 ≤ Nat.card V - CC H →
        let x := fun A => if CE a b A then (1:ℝ) else 0
        let y := fun A => if CE c d A then (1:ℝ) else 0
        0 ≤ ∑ R ∈ H.powerset,
          let B := H \ R
          let L := Nat.card V + CC H - (CC R + CC B)
          ((L - 1).choose j : ℝ) * ((x R - x B) * (y R - y B))) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B) := by
  intro x y
  let L (R : Finset (Sym2 V)) := Nat.card V + CC H -
    (CC R + CC (H \ R))
  let D (R : Finset (Sym2 V)) := (x R - x (H \ R)) * (y R - y (H \ R))
  refine sum_moment H a b c d q hq hq' ?_
  intro j hj hj' hr
  cases j with
  | zero => omega
  | succ j =>
    apply peel_dimension H L D (fun R hR hne => Nat.sub_pos_of_lt (hs R hR hne)) ?_
      (uniform_gap H a b c d hp) j (fun hj => hyp j hj hj' hr)
    · by_cases hb : j + 2 ≤ H.card + CC H - Nat.card V ∧
          j + 4 ≤ Nat.card V - CC H
      · exact hyp (j+1) (by omega) hb.1 hb.2
      apply sum_nonneg
      intro R hR
      by_cases hl : L R - 1 < j + 1
      · rw [Nat.choose_eq_zero_of_lt hl]
        simp
      apply mul_nonneg (Nat.cast_nonneg _)
      have hk := (moment_bounds hR).2
      have h₁ := mem_powerset.mp hR
      have h₂ : H \ R ⊆ H := sdiff_subset
      have hu : CC R = CC H ∨ CC (H \ R) = CC H := by
        have := count_anti h₁
        have := count_anti h₂
        dsimp only [L] at hl
        omega
      have hx := monotone_conn a b
      have hy := monotone_conn c d
      unfold D
      rcases hu with hu | hu
      · have hxr : x R = x H := by simp only [x, eq_count_conn h₁ hu]
        have hyr : y R = y H := by simp only [y, eq_count_conn h₁ hu]
        rw [hxr,hyr]
        exact mul_nonneg (sub_nonneg.mpr (hx h₂)) (sub_nonneg.mpr (hy h₂))
      · have hxb : x (H \ R) = x H := by simp only [x, eq_count_conn h₂ hu]
        have hyb : y (H \ R) = y H := by simp only [y, eq_count_conn h₂ hu]
        rw [hxb,hyb]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx h₁)) (sub_nonpos.mpr (hy h₁))
    · intro R
      dsimp only [D,x,y]
      split_ifs <;> norm_num

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At least one class is used by the active vertices in addition to
all the isolated classes. -/
lemma rank_support (H : Finset (Sym2 V)) (S : Finset V) (hs : S.Nonempty)
    (hu : ∀ v, v ∉ S → ∀ w, s(v,w) ∉ H) :
    Nat.card V + 1 ≤ CC H + S.card := by
  obtain ⟨v,hv⟩ := hs
  let T := univ \ S
  let C := (spanningGraph H).ConnectedComponent
  let p : V → C := (spanningGraph H).connectedComponentMk
  have hp : Function.Surjective p := components_onto H
  let : Finite C := Finite.of_surjective _ hp
  let : Fintype C := Fintype.ofFinite C
  have ht (x : V) (hx : x ∈ T) (y : V) (he : p x = p y) : x = y := by
    by_contra hn
    exact missing_endpoint (hu x (mem_sdiff.mp hx).2) hn
      (SimpleGraph.ConnectedComponent.exact he)
  have hi : (T.image p).card = T.card := card_image_iff.mpr (fun x hx y _ h => ht x hx y h)
  have hn : p v ∉ T.image p := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact (mem_sdiff.mp hx).2 ((ht x hx v he).symm ▸ hv)
  have h := card_le_univ (insert (p v) (T.image p))
  rw [card_insert_of_notMem hn,hi] at h
  have ht' : T.card + S.card = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ S)
  have hc : CC H = Fintype.card C := Nat.card_eq_fintype_card
  omega

omit [Fintype V] in
lemma degree_sum (H : Finset (Sym2 V)) (S : Finset V) :
    (∑ v ∈ S, (H.filter (fun e => v ∈ e)).card) ≤ H.card * 2 := by
  have hf (v : V) : (H.filter (fun e => v ∈ e)).card =
      ∑ e ∈ H, if v ∈ e then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
  simp only [hf]
  rw [sum_comm]
  apply le_trans (b := ∑ _e ∈ H, (2:ℕ))
  · apply sum_le_sum
    intro e _
    rw [sum_boole,Nat.cast_id]
    induction e using Sym2.ind with
    | _ a b =>
      have hs : S.filter (fun v => v ∈ s(a,b)) ⊆ {a,b} := by
        intro v hv
        simpa only [mem_insert, mem_singleton, Sym2.mem_iff] using (mem_filter.mp hv).2
      have := card_le_card hs
      exact this.trans ((card_insert_le a {b}).trans (by simp))
  · simp [sum_const]

lemma degree_lower (H : Finset (Sym2 V)) (a b c d : V)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hd : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) :
    let S := univ.filter (fun v => ∃ w, s(v,w) ∈ H)
    let T : Finset V := {a,b,c,d}
    ∀ v ∈ S, 3 ≤ (H.filter (fun e => v ∈ e)).card + if v ∈ T then 1 else 0 := by
  intro S T v hv
  obtain ⟨u,hu⟩ := (mem_filter.mp hv).2
  have hu' := hb v u hu
  have he : ∃ w, s(v,w) ∈ H.erase s(v,u) := by
    by_contra! hne
    exact missing_endpoint hne hu'.1 hu'.2
  obtain ⟨w,hw⟩ := he
  obtain ⟨hne,hw⟩ := mem_erase.mp hw
  have huw : u ≠ w := fun h => hne (by rw [h])
  have ma : s(v,u) ∈ H.filter (fun e => v ∈ e) := mem_filter.mpr ⟨hu, by simp⟩
  have mb : s(v,w) ∈ H.filter (fun e => v ∈ e) := mem_filter.mpr ⟨hw, by simp⟩
  split
  · have h := one_lt_card.mpr ⟨_,ma,_,mb,Ne.symm hne⟩
    omega
  · rename_i h
    simp only [T,mem_insert,mem_singleton,not_or] at h
    obtain ⟨t,htu,htw,ht⟩ := hd v h.1 h.2.1 h.2.2.1 h.2.2.2 u w huw hu hw
    have mc : s(v,t) ∈ H.filter (fun e => v ∈ e) := mem_filter.mpr ⟨ht, by simp⟩
    have h₁ : s(v,u) ≠ s(v,t) := by simp only [Ne,Sym2.eq_iff]; grind
    have h₂ : s(v,w) ≠ s(v,t) := by simp only [Ne,Sym2.eq_iff]; grind
    have h₃ := two_lt_card.mpr ⟨_,ma,_,mb,_,mc,Ne.symm hne,h₁,h₂⟩
    omega

lemma core_bound (H : Finset (Sym2 V)) (a b c d : V) (hn : H.Nonempty)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hd : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) :
    H.card ≤ 3 * (H.card + CC H - Nat.card V) + 1 := by
  let S := univ.filter (fun v => ∃ w, s(v,w) ∈ H)
  let T : Finset V := {a,b,c,d}
  have hs : S.Nonempty := by
    obtain ⟨e,he⟩ := hn
    induction e using Sym2.ind with
    | _ x y => exact ⟨x,mem_filter.mpr ⟨mem_univ _,y,he⟩⟩
  have hm := rank_support H S hs (fun v hv w hw => hv (mem_filter.mpr ⟨mem_univ _,w,hw⟩))
  have ht : T.card ≤ 4 := (card_insert_le a _).trans (Nat.add_le_add_right
    ((card_insert_le b _).trans (Nat.add_le_add_right
      ((card_insert_le c _).trans (by simp)) _)) _)
  have hd' : (∑ _v ∈ S, (3:ℕ)) ≤
      ∑ v ∈ S, ((H.filter (fun e => v ∈ e)).card + if v ∈ T then 1 else 0) := by
    exact sum_le_sum (degree_lower H a b c d hb hd)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at hd'
  have hf : (S.filter fun v => v ∈ T).card ≤ T.card :=
    card_le_card (fun _ hv => (mem_filter.mp hv).2)
  have hh := degree_sum H S
  omega

end

section
variable {V : Type*}

lemma oriented_ends : ∃ u v : Sym2 V → V, ∀ e, s(u e,v e) = e := by
  have h (e : Sym2 V) : ∃ p : V × V, s(p.1,p.2) = e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨(a,b),rfl⟩
  let f := fun e => Classical.choose (h e)
  exact ⟨fun e => (f e).1,fun e => (f e).2,fun e => Classical.choose_spec (h e)⟩

lemma conn_equiv {K : Finset (Sym2 V)} {a b : V} (h : CE a b K) (x : V) :
    CE x a K ↔ CE x b K :=
  ⟨fun hc => SimpleGraph.Reachable.trans hc h,
   fun hc => SimpleGraph.Reachable.trans hc (SimpleGraph.Reachable.symm h)⟩

variable [DecidableEq V]

lemma meets_end {K : Finset (Sym2 V)} {a b u v : V} (hn : ¬ CE a b K)
    (h : CE a b (insert s(u,v) K)) :
    CE a u K ∨ CE a v K := by
  by_contra! hne
  have he := walk_const (fun t => CE a t K) (by
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hne.1,hne.2]
    · exact propext (conn_equiv (mem_conn he) a)) h
  exact hn (he.mp SimpleGraph.Reachable.rfl)

lemma cut_coefficient {K : Finset (Sym2 V)} {c d u v : V}
    (h : CE c d (insert s(u,v) K)) :
    let p (x y : V) := if CE x y K then (1:ℤ) else 0
    p u c - p u d = if CE c d K then 0 else p c u - p c v := by
  intro p
  by_cases hc : CE c d K
  · have he : p u c = p u d := by simp only [p,conn_equiv hc u]
    rw [if_pos hc,he,sub_self]
  rw [if_neg hc]
  have hc' : ¬ CE d c K := fun h => hc (SimpleGraph.Reachable.symm h)
  have h₁ := meets_end hc h
  have h₂ := meets_end hc' (SimpleGraph.Reachable.symm h)
  have h₃ : CE u d K ↔ CE c v K := by
    constructor
    · intro hd
      exact h₁.resolve_left fun he => hc (SimpleGraph.Reachable.trans he hd)
    · intro hv
      exact SimpleGraph.Reachable.symm (h₂.resolve_right fun he =>
        hc (SimpleGraph.Reachable.trans hv (SimpleGraph.Reachable.symm he)))
  have h₄ : CE u c K ↔ CE c u K :=
    ⟨SimpleGraph.Reachable.symm,SimpleGraph.Reachable.symm⟩
  simp only [p,h₃,h₄]

variable [Finite V]

lemma forest_erase {T : Finset (Sym2 V)} (ht : T.card + CC T = Nat.card V)
    {e : Sym2 V} (_he : e ∈ T) :
    (T.erase e).card + CC (T.erase e) = Nat.card V := by
  have h₁ := nullity_mono (erase_subset e T)
  have h₂ := rank_size (T.erase e)
  omega

lemma forest_separates {T : Finset (Sym2 V)} (ht : T.card + CC T = Nat.card V)
    {u v : V} (he : s(u,v) ∈ T) : ¬ CE u v (T.erase s(u,v)) := by
  intro h
  have h₁ := count_insert (T.erase s(u,v)) u v
  rw [if_pos h,insert_erase he] at h₁
  have h₂ := rank_size (T.erase s(u,v))
  have h₃ := card_erase_lt_of_mem he
  omega

/-- On a forest, the drop of a potential from c to d is the sum of its
drops along the signed path. The path signs are computed entirely by
reachability in the single-edge deletions. -/
lemma forest_path_sum (u v : Sym2 V → V) (hu : ∀ e, s(u e,v e) = e)
    {T : Finset (Sym2 V)} (ht : T.card + CC T = Nat.card V)
    {c d : V} (hc : CE c d T) (ψ : V → ℤ) :
    let p (K : Finset (Sym2 V)) (x : V) := if CE c x K then (1:ℤ) else 0
    let J (K : Finset (Sym2 V)) (e : Sym2 V) :=
      if CE c d K then (0:ℤ) else p K (u e) - p K (v e)
    (∑ e ∈ T, J (T.erase e) e * (ψ (u e) - ψ (v e))) = ψ c - ψ d := by
  intro p J
  let g (e : Sym2 V) (a : V) := if CE (u e) a (T.erase e) then (1:ℤ) else 0
  let F (a : V) := ψ a - ∑ e ∈ T, g e a * (ψ (u e) - ψ (v e))
  have hf (a b : V) (he : s(a,b) ∈ T) : F a = F b := by
    unfold F
    apply sub_eq_sub_iff_sub_eq_sub.mpr
    rw [← sum_sub_distrib, sum_eq_single_of_mem s(a,b) he]
    · have h₁ : g s(a,b) (u s(a,b)) = 1 := if_pos SimpleGraph.Reachable.rfl
      have h₂ : g s(a,b) (v s(a,b)) = 0 := by
        unfold g
        apply if_neg
        have h := forest_separates ht (show s(u s(a,b),v s(a,b)) ∈ T by rw [hu]; exact he)
        rwa [hu] at h
      rcases Sym2.eq_iff.mp (hu s(a,b)) with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [ha] at h₁
        rw [hb] at h₂
        rw [ha,hb,h₁,h₂,one_mul,zero_mul,sub_zero]
      · rw [ha] at h₁
        rw [hb] at h₂
        rw [ha,hb,h₁,h₂,one_mul,zero_mul,zero_sub,neg_sub]
    · intro e _ hn
      have h : CE a b (T.erase e) := mem_conn (mem_erase.mpr ⟨hn.symm,he⟩)
      simp only [g,conn_equiv h,sub_self]
  have hs := sub_eq_sub_iff_sub_eq_sub.mp (walk_const F hf hc)
  rw [hs, ← sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  have h := cut_coefficient (K := T.erase e) (u := u e) (v := v e) (c := c) (d := d)
    (by rw [hu,insert_erase he]; exact hc)
  rw [← sub_mul]
  exact congrArg (fun z => z * (ψ (u e) - ψ (v e))) h.symm

end

section
variable {α V : Type*} [DecidableEq α]

/-- Every oriented edge of the coloring cube occurs once at each end. -/
lemma sum_transfers (H : Finset α) (F : Finset α → Finset α → α → ℤ) :
    (∑ R ∈ H.powerset, ∑ e ∈ R, F (R.erase e) (H \ R) e) =
      ∑ R ∈ H.powerset, ∑ e ∈ H \ R, F R ((H \ R).erase e) e := by
  have step (e : α) (he : e ∈ H) :
      (∑ R ∈ H.powerset, if e ∈ R then F (R.erase e) (H \ R) e else 0) =
       ∑ R ∈ H.powerset, if e ∈ H \ R then F R ((H \ R).erase e) e else 0 := by
    let K := H.erase e
    have hn : e ∉ K := notMem_erase _ _
    conv_lhs => arg 1; rw [← insert_erase he]
    conv_rhs => arg 1; rw [← insert_erase he]
    rw [sum_powerset_insert hn,sum_powerset_insert hn,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun R hr => ?_
    have hne : e ∉ R := fun h => hn (mem_powerset.mp hr h)
    have h₁ : H \ insert e R = (H \ R).erase e := by
      ext f
      simp only [mem_sdiff,mem_insert,mem_erase]
      grind
    rw [if_neg hne,if_pos (mem_insert_self _ _),erase_insert hne,h₁,
      if_pos (mem_sdiff.mpr ⟨he,hne⟩),if_neg (notMem_erase _ _),zero_add,add_zero]
  have h := sum_congr rfl step
  rw [sum_comm,sum_comm (s := H)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun R hr => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hr)]
  · refine sum_congr rfl fun R _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset]

variable [DecidableEq V] [Finite V]

lemma nonzero_cut {u v : Sym2 V → V} (hu : ∀ e, s(u e,v e) = e)
    {c d : V} {J : Finset (Sym2 V) → Sym2 V → ℤ}
    (hj : ∀ K e, J K e = if K.card + CC K = Nat.card V ∧
        ¬ CE c d K then
        (if CE c (u e) K then 1 else 0) -
        (if CE c (v e) K then 1 else 0) else 0)
    {K : Finset (Sym2 V)} {e : Sym2 V} (h : J K e ≠ 0) :
    K.card + CC K = Nat.card V ∧ ¬ CE c d K ∧
      (insert e K).card + CC (insert e K) = Nat.card V := by
  rw [hj] at h
  split at h
  swap
  · contradiction
  rename_i h₀
  refine ⟨h₀.1,h₀.2,?_⟩
  have hi : ¬ CE (u e) (v e) K := by
    intro ht
    apply h
    rw [conn_equiv ht c,sub_self]
  have h₁ := count_insert K (u e) (v e)
  rw [if_neg hi,hu] at h₁
  have h₂ := card_insert_le e K
  have h₃ := rank_size (insert e K)
  omega

lemma forest_transfer {u v : Sym2 V → V} (hu : ∀ e, s(u e,v e) = e)
    {c d : V} {J : Finset (Sym2 V) → Sym2 V → ℤ}
    (hj : ∀ K e, J K e = if K.card + CC K = Nat.card V ∧
        ¬ CE c d K then
        (if CE c (u e) K then 1 else 0) -
        (if CE c (v e) K then 1 else 0) else 0)
    {T B : Finset (Sym2 V)} (ht : T.card + CC T = Nat.card V)
    (hb : B.card + CC B = Nat.card V)
    (hc : CE c d T) (hn : ¬ CE c d B) :
    (∑ e ∈ T, J (T.erase e) e * J B e) = 1 := by
  let ψ := fun a => if CE c a B then (1:ℤ) else 0
  have h := forest_path_sum u v hu ht hc ψ
  rw [show ψ c = 1 from if_pos SimpleGraph.Reachable.rfl,
      show ψ d = 0 from if_neg hn,sub_zero] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro e he
  dsimp only [ψ]
  rw [hj B,if_pos ⟨hb,hn⟩,hj]
  by_cases h₁ : CE c d (T.erase e)
  · rw [if_neg (fun h => h.2 h₁),if_pos h₁]
  · rw [if_pos ⟨forest_erase ht he,h₁⟩,if_neg h₁]

end

section
variable {V : Type*} [DecidableEq V] [Finite V]

/-- At a pair of forests with at least one path from c to d, the
net signed transfer across the coloring cube equals the difference
of the two connectivity indicators. Nonforests carry no transfer. -/
lemma forest_net {u v : Sym2 V → V} (hu : ∀ e, s(u e,v e) = e)
    {c d : V} {J : Finset (Sym2 V) → Sym2 V → ℤ}
    (hj : ∀ K e, J K e = if K.card + CC K = Nat.card V ∧
        ¬ CE c d K then
        (if CE c (u e) K then 1 else 0) -
        (if CE c (v e) K then 1 else 0) else 0)
    (T B : Finset (Sym2 V))
    (hs : T.card + CC T = Nat.card V → B.card + CC B = Nat.card V →
      CE c d T ∨ CE c d B) :
    (∑ e ∈ T, J (T.erase e) e * J B e) - (∑ e ∈ B, J (B.erase e) e * J T e) =
      if T.card + CC T = Nat.card V ∧ B.card + CC B = Nat.card V
      then (if CE c d T then (1:ℤ) else 0) -
        (if CE c d B then (1:ℤ) else 0) else 0 := by
  have zero (A D : Finset (Sym2 V))
      (h : ¬ (A.card + CC A = Nat.card V ∧ D.card + CC D = Nat.card V ∧
          ¬ CE c d D)) :
      (∑ e ∈ A, J (A.erase e) e * J D e) = 0 := by
    refine sum_eq_zero fun e he => ?_
    by_cases h₁ : J (A.erase e) e = 0
    · rw [h₁,zero_mul]
    by_cases h₂ : J D e = 0
    · rw [h₂,mul_zero]
    have ha := (nonzero_cut hu hj h₁).2.2
    rw [insert_erase he] at ha
    have hd := nonzero_cut hu hj h₂
    exact (h ⟨ha,hd.1,hd.2.1⟩).elim
  split
  · rename_i h
    specialize hs h.1 h.2
    by_cases ht : CE c d T
    · rw [zero B T (fun h => h.2.2 ht),if_pos ht]
      by_cases hb : CE c d B
      · rw [zero T B (fun h => h.2.2 hb),if_pos hb,sub_self,sub_self]
      · rw [forest_transfer hu hj h.1 h.2 ht hb,if_neg hb]
    · have hb := hs.resolve_left ht
      rw [zero T B (fun h => h.2.2 hb),forest_transfer hu hj h.2 h.1 hb ht,if_neg ht,if_pos hb]
  · rename_i h
    rw [zero T B (fun ho => h ⟨ho.1,ho.2.1⟩),zero B T (fun ho => h ⟨ho.2.1,ho.1⟩),sub_self]

lemma forced_slack {u v : Sym2 V → V} (hu : ∀ e, s(u e,v e) = e)
    {c d : V} {J : Finset (Sym2 V) → Sym2 V → ℤ}
    (hj : ∀ K e, J K e = if K.card + CC K = Nat.card V ∧
        ¬ CE c d K then
        (if CE c (u e) K then 1 else 0) -
        (if CE c (v e) K then 1 else 0) else 0)
    (R B : Finset (Sym2 V)) (x : Sym2 V)
    (hs : (insert x R).card + CC (insert x R) = Nat.card V →
      B.card + CC B = Nat.card V →
      CE c d (insert x R) ∨ CE c d B) :
    let y (K : Finset (Sym2 V)) := if CE c d K then (1:ℤ) else 0
    J R x * J B x ≤
      if (insert x R).card + CC (insert x R) = Nat.card V ∧
        B.card + CC B = Nat.card V then y (insert x R) - y R else 0 := by
  intro y
  have hz : (0:ℤ) ≤ if (insert x R).card + CC (insert x R) = Nat.card V ∧
        B.card + CC B = Nat.card V then y (insert x R) - y R else 0 := by
    split
    · have h := inc_conn (subset_insert x R) (a := c) (b := d)
      unfold y
      split_ifs <;> first | norm_num; done | grind
    · exact le_rfl
  by_cases h₁ : J R x = 0
  · rwa [h₁,zero_mul]
  by_cases h₂ : J B x = 0
  · rwa [h₂,mul_zero]
  have hr := nonzero_cut hu hj h₁
  have hb := nonzero_cut hu hj h₂
  rw [if_pos ⟨hr.2.2,hb.1⟩]
  have ht := (hs hr.2.2 hb.1).resolve_right hb.2.1
  unfold y
  rw [if_pos ht,if_neg hr.2.1,sub_zero]
  simp only [hj,hr.1,hr.2.1,hb.1,hb.2.1,not_false_eq_true,and_self,if_true]
  split_ifs <;> norm_num

/-- Force an extra edge x into the first forest but measure the
connection before inserting x. Transfers of all free edges cancel
exactly. The omitted transfer across x is paid for by the change
in the connection indicator on adding x. -/
lemma pinned_total (H : Finset (Sym2 V)) (c d : V) {x : Sym2 V} (hx : x ∉ H)
    (hs : ∀ R ⊆ H, (insert x R).card + CC (insert x R) = Nat.card V →
      (H \ R).card + CC (H \ R) = Nat.card V →
      CE c d (insert x R) ∨ CE c d (H \ R)) :
    let y (K : Finset (Sym2 V)) := if CE c d K then (1:ℤ) else 0
    (∑ R ∈ H.powerset, if (insert x R).card + CC (insert x R) = Nat.card V ∧
        (H \ R).card + CC (H \ R) = Nat.card V then y R - y (H \ R) else 0) ≤ 0 := by
  intro y
  obtain ⟨u,v,hu⟩ := oriented_ends (V := V)
  let J (K : Finset (Sym2 V)) (e : Sym2 V) : ℤ :=
    if K.card + CC K = Nat.card V ∧ ¬ CE c d K then
        (if CE c (u e) K then 1 else 0) -
        (if CE c (v e) K then 1 else 0) else 0
  let F (A B : Finset (Sym2 V)) (e : Sym2 V) := J (insert x A) e * J B e
  have he : (∑ R ∈ H.powerset, ((∑ e ∈ R, F (R.erase e) (H \ R) e) -
      ∑ e ∈ H \ R, F R ((H \ R).erase e) e)) = 0 := by
    rw [sum_sub_distrib,sum_transfers H F,sub_self]
  refine le_trans (sum_le_sum ?_) (le_of_eq he)
  intro R hr
  have hR := mem_powerset.mp hr
  have hn : x ∉ R := fun h => hx (hR h)
  let B := H \ R
  let T := insert x R
  have ht := forest_net hu (c := c) (d := d) (J := J) (fun _ _ => rfl) T B (hs R hR)
  have hc := forced_slack hu (c := c) (d := d) (J := J) (fun _ _ => rfl) R B x (hs R hR)
  have h₁ : (∑ e ∈ T, J (T.erase e) e * J B e) =
      J R x * J B x + ∑ e ∈ R, F (R.erase e) B e := by
    unfold T
    rw [sum_insert hn,erase_insert hn]
    congr 1
    refine sum_congr rfl fun e he => ?_
    have hne : x ≠ e := fun h => hn (h ▸ he)
    rw [erase_insert_of_ne hne]
  have h₂ : (∑ e ∈ B, J (B.erase e) e * J T e) = ∑ e ∈ B, F R (B.erase e) e :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [h₁,h₂] at ht
  change _ ≤ (∑ e ∈ R, F (R.erase e) B e) - ∑ e ∈ B, F R (B.erase e) e
  dsimp only [T,B,y] at ht hc ⊢
  by_cases hv : T.card + CC T = Nat.card V ∧ B.card + CC B = Nat.card V
  · dsimp only [T,B] at hv
    rw [if_pos hv] at ht hc ⊢
    omega
  · dsimp only [T,B] at hv
    rw [if_neg hv] at ht hc ⊢
    omega

lemma forest_extend (R : Finset (Sym2 V)) (a b : V) (hn : s(a,b) ∉ R) :
    (insert s(a,b) R).card + CC (insert s(a,b) R) = Nat.card V ↔
      R.card + CC R = Nat.card V ∧ ¬ CE a b R := by
  have h := count_insert R a b
  have h₁ := rank_size R
  rw [card_insert_of_notMem hn]
  by_cases hx : CE a b R
  · rw [if_pos hx] at h
    simp only [hx,not_true_eq_false,and_false,iff_false]
    omega
  · rw [if_neg hx] at h
    simp only [hx,not_false_eq_true,and_true]
    omega

/-- A sufficient condition for the complementary forest count. It
allows the first pair to be used as a single extra, forced edge. -/
lemma pinned_moment (H : Finset (Sym2 V)) (a b c d : V) (hx : s(a,b) ∉ H)
    (hs : ∀ R ⊆ H, (insert s(a,b) R).card + CC (insert s(a,b) R) = Nat.card V →
      (H \ R).card + CC (H \ R) = Nat.card V →
      CE c d (insert s(a,b) R) ∨ CE c d (H \ R)) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = Nat.card V ∧ (H \ R).card + CC (H \ R) = Nat.card V,
      (x R - x (H \ R)) * (y R - y (H \ R)) := by
  intro x y
  let G (R B : Finset (Sym2 V)) :=
    if (insert s(a,b) R).card + CC (insert s(a,b) R) = Nat.card V ∧
        B.card + CC B = Nat.card V then y R - y B else 0
  have ht : (∑ R ∈ H.powerset, G R (H \ R)) ≤ 0 := pinned_total H c d hx hs
  have hc : (∑ R ∈ H.powerset, G (H \ R) R) = ∑ R ∈ H.powerset, G R (H \ R) := by
    refine sum_bij' (fun R _ => H \ R) (fun R _ => H \ R)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro R hr
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hr)]
  have he : 0 ≤ ∑ R ∈ H.powerset, -(G R (H \ R) + G (H \ R) R) := by
    rw [sum_neg_distrib,sum_add_distrib,hc]
    omega
  rw [sum_filter]
  refine le_trans he (le_of_eq (sum_congr rfl ?_))
  intro R hr
  have h₁ : s(a,b) ∉ R := fun h => hx (mem_powerset.mp hr h)
  have h₂ : s(a,b) ∉ H \ R := fun h => hx (mem_sdiff.mp h).1
  unfold G
  simp only [forest_extend R a b h₁,forest_extend (H \ R) a b h₂]
  by_cases hf : R.card + CC R = Nat.card V ∧
      (H \ R).card + CC (H \ R) = Nat.card V
  · simp only [hf.1,hf.2,true_and,and_true,if_true,x]
    by_cases hr : CE a b R <;> by_cases hb : CE a b (H \ R) <;>
      simp only [hr,hb,not_false_eq_true,not_true_eq_false,if_true,if_false] <;> ring
  · rw [if_neg hf]
    rw [if_neg (fun h => hf ⟨h.1.1,h.2⟩),if_neg (fun h => hf ⟨h.2,h.1.1⟩)]
    simp

/-- At the tight edge count a complementary pair of forests together
with one more edge can have at most one unit of total rank deficit.
At least one color must span. -/
lemma tight_moment (H : Finset (Sym2 V)) (a b c d : V) (hx : s(a,b) ∉ H)
    (hh : CE a b H) (hy : CE c d H)
    (hm : 2 * Nat.card V ≤ H.card + 2 * CC H + 2) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = Nat.card V ∧ (H \ R).card + CC (H \ R) = Nat.card V,
      (x R - x (H \ R)) * (y R - y (H \ R)) := by
  apply pinned_moment H a b c d hx
  intro R hr ht hb
  have hc := card_sdiff_add_card_eq_card hr
  rw [card_insert_of_notMem (show s(a,b) ∉ R from fun h => hx (hr h))] at ht
  by_contra! h
  have h₁ : CC H < CC (insert s(a,b) R) := by
    by_contra! hle
    have hu := insert_subset_insert s(a,b) hr
    have hm := count_anti hu
    have hi := count_insert H a b
    rw [if_pos hh] at hi
    have hy' := inc_conn (subset_insert s(a,b) H) hy
    exact h.1 ((eq_count_conn hu (by omega) _ _).mpr hy')
  have h₂ : CC H < CC (H \ R) := by
    by_contra! hle
    exact h.2 ((eq_count_conn sdiff_subset (le_antisymm hle (count_anti sdiff_subset)) _ _).mpr hy)
  omega

end

section
variable {V : Type*} [DecidableEq V]

lemma conn_add_edge (H : Finset (Sym2 V)) (a b u v : V) :
    CE a b (insert s(u,v) H) ↔
      CE a b H ∨
      CE a u H ∧ CE b v H ∨
      CE a v H ∧ CE b u H := by
  constructor
  · intro h
    by_cases hn : CE a b H
    · exact Or.inl hn
    have hn' : ¬ CE b a H := fun he => hn (SimpleGraph.Reachable.symm he)
    have h₁ := meets_end hn h
    have h₂ := meets_end hn' (SimpleGraph.Reachable.symm h)
    rcases h₁ with ha | ha <;> rcases h₂ with hb | hb
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
    · exact Or.inr (Or.inl ⟨ha,hb⟩)
    · exact Or.inr (Or.inr ⟨ha,hb⟩)
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
  · have hs : H ⊆ insert s(u,v) H := subset_insert _ _
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) H from mem_insert_self _ _)
    rintro (h | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact inc_conn hs h
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans hu (SimpleGraph.Reachable.symm (inc_conn hs hb)))
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hu)
          (SimpleGraph.Reachable.symm (inc_conn hs hb)))

lemma label_insert {m : ℕ} (f : Fin m → V) (p : Fin m → ℕ)
    (H : Finset (Sym2 V)) (e : Fin m × Fin m)
    (hp : ∀ i j, CE (f i) (f j) H ↔ p i = p j) :
    let p' (i : Fin m) := if p i = p e.1 then p e.2 else p i
    ∀ i j, CE (f i) (f j) (insert s(f e.1,f e.2) H) ↔ p' i = p' j := by
  intro p' i j
  simp only [p',conn_add_edge,hp]
  split_ifs <;> grind

omit [DecidableEq V] in
lemma label_empty {m : ℕ} (f : Fin m → V) (hf : Function.Injective f) :
    ∀ i j, CE (f i) (f j) ∅ ↔ i.val = j.val := by
  intro i j
  constructor
  · exact fun h => congrArg Fin.val (hf (walk_const id (by simp) h))
  · intro h
    rw [Fin.ext h]
    exact SimpleGraph.Reachable.rfl

lemma sum_two_colors {e : Sym2 V} {H : Finset (Sym2 V)} (he : e ∉ H) (F : Finset (Sym2 V) → Finset (Sym2 V) → ℤ) :
    ∑ S ∈ (insert e H).powerset, F S (insert e H \ S) =
      (∑ S ∈ H.powerset, F S (insert e (H \ S))) +
      ∑ S ∈ H.powerset, F (insert e S) (H \ S) := by
  rw [sum_powerset_insert he]
  congr 1
  · exact sum_congr rfl fun S hS => by
      rw [insert_sdiff_of_notMem H (show e ∉ S from fun h => he (mem_powerset.mp hS h))]
  · exact sum_congr rfl fun S _ => by rw [insert_sdiff_insert,sdiff_insert_of_notMem he]

end

section
variable {V : Type*} [DecidableEq V] [Finite V]

/-- A finite evaluator whose only data are two maps of component labels
and the sum of the two graphic ranks. This correctness lemma connects
the kernel calculation to the original reachability definition. -/
lemma rank_scan {m : ℕ} (f : Fin m → V) (w : ℕ → ℤ) (i₁ i₂ i₃ i₄ : Fin m)
    (es : List (Fin m × Fin m)) :
  let edge (e : Fin m × Fin m) := s(f e.1,f e.2)
  let join (p : Fin m → ℕ) (e : Fin m × Fin m) (i : Fin m) :=
    if p i = p e.1 then p e.2 else p i
  let gain (p : Fin m → ℕ) (e : Fin m × Fin m) :=
    if p e.1 = p e.2 then 0 else 1
  let finish (r b : Fin m → ℕ) (t : ℕ) :=
    w t * (((if r i₁ = r i₂ then (1:ℤ) else 0) - (if b i₁ = b i₂ then 1 else 0)) *
      ((if r i₃ = r i₄ then (1:ℤ) else 0) - (if b i₃ = b i₄ then 1 else 0)))
  let step (e : Fin m × Fin m) (g : (Fin m → ℕ) → (Fin m → ℕ) → ℕ → ℤ)
      (r b : Fin m → ℕ) (t : ℕ) :=
    g (join r e) b (t + gain r e) + g r (join b e) (t + gain b e)
  let x (A : Finset (Sym2 V)) := if CE (f i₁) (f i₂) A then (1:ℤ) else 0
  let y (A : Finset (Sym2 V)) := if CE (f i₃) (f i₄) A then (1:ℤ) else 0
  let t (A B : Finset (Sym2 V)) := 2 * Nat.card V - (CC A + CC B)
  let F (A B : Finset (Sym2 V)) := w (t A B) * ((x A - x B) * (y A - y B))
  (es.map edge).Nodup →
  ∀ (R B : Finset (Sym2 V)) (r b : Fin m → ℕ),
    (∀ i j, CE (f i) (f j) R ↔ r i = r j) →
    (∀ i j, CE (f i) (f j) B ↔ b i = b j) →
    let H := (es.map edge).toFinset
    (∑ A ∈ H.powerset, F (R ∪ A) (B ∪ (H \ A))) = es.foldr step finish r b (t R B) := by
  intro edge join gain finish step x y t F
  induction es with
  | nil =>
    intro _ R B r b hr hb H
    simp [H,F,x,y,finish,hr,hb]
  | cons e es ih =>
    intro hn R B r b hr hb H
    have hi := List.nodup_cons.mp (show edge e :: es.map edge |>.Nodup from hn)
    let K := (es.map edge).toFinset
    have he : edge e ∉ K := fun h => hi.1 (List.mem_toFinset.mp h)
    have hK : H = insert (edge e) K := List.toFinset_cons
    have h₁ := count_insert R (f e.1) (f e.2)
    have h₂ := count_insert B (f e.1) (f e.2)
    simp only [hr] at h₁
    simp only [hb] at h₂
    have rt : t (insert (edge e) R) B = t R B + gain r e := by
      have := count_bound R
      have := count_bound B
      dsimp only [t,edge,gain]
      omega
    have bt : t R (insert (edge e) B) = t R B + gain b e := by
      have := count_bound R
      have := count_bound B
      dsimp only [t,edge,gain]
      omega
    have cr := ih hi.2 (insert (edge e) R) B (join r e) b (label_insert f r R e hr) hb
    have cb := ih hi.2 R (insert (edge e) B) r (join b e) hr (label_insert f b B e hb)
    change (∑ A ∈ K.powerset, F (insert (edge e) R ∪ A) (B ∪ (K \ A))) = _ at cr
    change (∑ A ∈ K.powerset, F (R ∪ A) (insert (edge e) B ∪ (K \ A))) = _ at cb
    rw [rt] at cr
    rw [bt] at cb
    rw [hK,sum_two_colors he (fun A C => F (R ∪ A) (B ∪ C)), List.foldr_cons]
    simp only [union_insert,insert_union] at cr cb ⊢
    rw [cr,cb,add_comm]

lemma scan_empty {m : ℕ} (f : Fin m → V) (hf : Function.Injective f) (w : ℕ → ℤ)
    (i₁ i₂ i₃ i₄ : Fin m) (es : List (Fin m × Fin m)) :
  let edge (e : Fin m × Fin m) := s(f e.1,f e.2)
  let join (p : Fin m → ℕ) (e : Fin m × Fin m) (i : Fin m) :=
    if p i = p e.1 then p e.2 else p i
  let gain (p : Fin m → ℕ) (e : Fin m × Fin m) :=
    if p e.1 = p e.2 then 0 else 1
  let finish (r b : Fin m → ℕ) (t : ℕ) :=
    w t * (((if r i₁ = r i₂ then (1:ℤ) else 0) - (if b i₁ = b i₂ then 1 else 0)) *
      ((if r i₃ = r i₄ then (1:ℤ) else 0) - (if b i₃ = b i₄ then 1 else 0)))
  let step (e : Fin m × Fin m) (g : (Fin m → ℕ) → (Fin m → ℕ) → ℕ → ℤ)
      (r b : Fin m → ℕ) (t : ℕ) :=
    g (join r e) b (t + gain r e) + g r (join b e) (t + gain b e)
  let x (A : Finset (Sym2 V)) := if CE (f i₁) (f i₂) A then (1:ℤ) else 0
  let y (A : Finset (Sym2 V)) := if CE (f i₃) (f i₄) A then (1:ℤ) else 0
  (es.map edge).Nodup →
  let H := (es.map edge).toFinset
  (∑ A ∈ H.powerset, w (2 * Nat.card V - (CC A + CC (H \ A))) *
      ((x A - x (H \ A)) * (y A - y (H \ A)))) = es.foldr step finish Fin.val Fin.val 0 := by
  intro edge join gain finish step x y hn H
  have h := rank_scan f w i₁ i₂ i₃ i₄ es hn ∅ ∅ Fin.val Fin.val (label_empty f hf) (label_empty f hf)
  simpa only [empty_union,count_empty,two_mul,Nat.sub_self] using h

end

section
variable {V : Type*} [DecidableEq V]

lemma marked_list {α : Type*} (L : List α) (test : α → Bool) :
    (((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd) = L.filter test := by
  rw [List.filter_map, List.map_map]
  exact List.map_id _

lemma small_edges {m : ℕ} (H : Finset (Sym2 V)) (f : Fin m → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (i₁ i₂ i₃ i₄ : Fin m) (hx : s(f i₁,f i₂) ∉ H) (hy : s(f i₃,f i₄) ∉ H)
    (L : List (Fin m × Fin m)) (hn : L.Nodup)
    (hl : ∀ i j : Fin m, (i,j) ∈ L ↔ i < j ∧ (i,j) ≠ (i₁,i₂) ∧ (i,j) ≠ (i₃,i₄)) :
    let edge (e : Fin m × Fin m) := s(f e.1,f e.2)
    let es := L.filter fun e => decide (edge e ∈ H)
    (es.map edge).Nodup ∧ (es.map edge).toFinset = H ∧
      ∀ i : Fin m, (es.filter fun e => decide (i = e.1 ∨ i = e.2)).length =
        (H.filter fun e => f i ∈ e).card := by
  intro edge es
  have hd : (es.map edge).Nodup := by
    refine List.Nodup.map_on ?_ (List.Nodup.filter _ hn)
    rintro ⟨i,j⟩ h₁ ⟨k,l⟩ h₂ h
    have hij := ((hl i j).mp (List.mem_filter.mp h₁).1).1
    have hkl := ((hl k l).mp (List.mem_filter.mp h₂).1).1
    change s(f i,f j) = s(f k,f l) at h
    rcases Sym2.eq_iff.mp h with ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [hf h,hf h']
    · rw [hf h,hf h'] at hij
      exact (lt_asymm hij hkl).elim
  have he : (es.map edge).toFinset = H := by
    have inc (i j : Fin m) (hlt : i < j) (h : s(f i,f j) ∈ H) : s(f i,f j) ∈ (es.map edge).toFinset := by
      have h₁ : (i,j) ≠ (i₁,i₂) := by
        intro he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact hx h
      have h₂ : (i,j) ≠ (i₃,i₄) := by
        intro he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact hy h
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr
        ⟨(hl i j).mpr ⟨hlt,h₁,h₂⟩,decide_eq_true h⟩,rfl⟩)
    ext e
    constructor
    · intro he
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact of_decide_eq_true (List.mem_filter.mp ht).2
    · induction e using Sym2.ind with
      | _ a b =>
        intro h
        obtain ⟨hne,i,j,rfl,rfl⟩ := hu a b h
        rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (he ▸ rfl)) with hlt | hlt
        · exact inc i j hlt h
        · rw [Sym2.eq_swap] at h ⊢
          exact inc j i hlt h
  refine ⟨hd,he,?_⟩
  intro i
  let p : Sym2 V → Bool := fun e => decide (f i ∈ e)
  have hc := List.toFinset_card_of_nodup (List.Nodup.filter p hd)
  rw [List.toFinset_filter,he,List.filter_map,List.length_map] at hc
  simpa only [p,Function.comp_def,edge,Sym2.mem_iff,hf.eq_iff,decide_eq_true_eq] using hc.symm

end

section
/- At rank four only the first shifted moment can have negative terms.
The queries can be disjoint or have one vertex in common. -/
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma check_five_23 :
  ∀ b02 b03 b04 b12 b13 b14 b24 b34 : Bool,
  let ps : List (Bool × (Fin 5 × Fin 5)) := [
      (b02, (0,2)),
      (b03, (0,3)),
      (b04, (0,4)),
      (b12, (1,2)),
      (b13, (1,3)),
      (b14, (1,4)),
      (b24, (2,4)),
      (b34, (3,4))]
  let es := (ps.filter Prod.fst).map Prod.snd
  let w (t : ℕ) : ℤ := ((t - 5).choose 1 : ℤ)
  let join (p : Fin 5 → ℕ) (e : Fin 5 × Fin 5) (i : Fin 5) :=
    if p i = p e.1 then p e.2 else p i
  let gain (p : Fin 5 → ℕ) (e : Fin 5 × Fin 5) :=
    if p e.1 = p e.2 then 0 else 1
  let finish (r b : Fin 5 → ℕ) (t : ℕ) :=
    w t * (((if r 0 = r 1 then (1:ℤ) else 0) - (if b 0 = b 1 then 1 else 0)) *
      ((if r 2 = r 3 then (1:ℤ) else 0) - (if b 2 = b 3 then 1 else 0)))
  let step (e : Fin 5 × Fin 5) (g : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℕ → ℤ)
      (r b : Fin 5 → ℕ) (t : ℕ) :=
    g (join r e) b (t + gain r e) + g r (join b e) (t + gain b e)
  0 ≤ es.foldr step finish Fin.val Fin.val 0 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma check_five_02 :
  ∀ b03 b04 b12 b13 b14 b23 b24 b34 : Bool,
  let ps : List (Bool × (Fin 5 × Fin 5)) := [
      (b03, (0,3)),
      (b04, (0,4)),
      (b12, (1,2)),
      (b13, (1,3)),
      (b14, (1,4)),
      (b23, (2,3)),
      (b24, (2,4)),
      (b34, (3,4))]
  let es := (ps.filter Prod.fst).map Prod.snd
  let w (t : ℕ) : ℤ := ((t - 5).choose 1 : ℤ)
  let join (p : Fin 5 → ℕ) (e : Fin 5 × Fin 5) (i : Fin 5) :=
    if p i = p e.1 then p e.2 else p i
  let gain (p : Fin 5 → ℕ) (e : Fin 5 × Fin 5) :=
    if p e.1 = p e.2 then 0 else 1
  let finish (r b : Fin 5 → ℕ) (t : ℕ) :=
    w t * (((if r 0 = r 1 then (1:ℤ) else 0) - (if b 0 = b 1 then 1 else 0)) *
      ((if r 0 = r 2 then (1:ℤ) else 0) - (if b 0 = b 2 then 1 else 0)))
  let step (e : Fin 5 × Fin 5) (g : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℕ → ℤ)
      (r b : Fin 5 → ℕ) (t : ℕ) :=
    g (join r e) b (t + gain r e) + g r (join b e) (t + gain b e)
  0 ≤ es.foldr step finish Fin.val Fin.val 0 := by
  decide +kernel

/- The six active vertices in the last nullity-two case consist of
  four degree-two terminals and two degree-three vertices. Exhaust
  the thirteen possible edges other than the two queries. -/
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma boundary_check :
  ∀ b02 b03 b04 b05 b12 b13 b14 b15 b24 b25 b34 b35 b45 : Bool,
  let ps : List (Bool × (Fin 6 × Fin 6)) := [
      (b02, (0,2)),
      (b03, (0,3)),
      (b04, (0,4)),
      (b05, (0,5)),
      (b12, (1,2)),
      (b13, (1,3)),
      (b14, (1,4)),
      (b15, (1,5)),
      (b24, (2,4)),
      (b25, (2,5)),
      (b34, (3,4)),
      (b35, (3,5)),
      (b45, (4,5))]
  let es := (ps.filter Prod.fst).map Prod.snd
  (∀ i : Fin 6, (es.filter fun e => decide (i = e.1 ∨ i = e.2)).length =
      if i.val < 4 then 2 else 3) →
  let w (t : ℕ) : ℤ := if t = 7 then 1 else 0
  let join (p : Fin 6 → ℕ) (e : Fin 6 × Fin 6) (i : Fin 6) :=
    if p i = p e.1 then p e.2 else p i
  let gain (p : Fin 6 → ℕ) (e : Fin 6 × Fin 6) :=
    if p e.1 = p e.2 then 0 else 1
  let finish (r b : Fin 6 → ℕ) (t : ℕ) :=
    w t * (((if r 0 = r 1 then (1:ℤ) else 0) - (if b 0 = b 1 then 1 else 0)) *
      ((if r 2 = r 3 then (1:ℤ) else 0) - (if b 2 = b 3 then 1 else 0)))
  let step (e : Fin 6 × Fin 6) (g : (Fin 6 → ℕ) → (Fin 6 → ℕ) → ℕ → ℤ)
      (r b : Fin 6 → ℕ) (t : ℕ) :=
    g (join r e) b (t + gain r e) + g r (join b e) (t + gain b e)
  0 ≤ es.foldr step finish Fin.val Fin.val 0 := by
  decide +kernel

end

section
variable {V : Type*} [DecidableEq V] [Finite V]

lemma scanned_5_23 (H : Finset (Sym2 V)) (f : Fin 5 → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (hx : s(f 0,f 1) ∉ H) (hy : s(f 2,f 3) ∉ H) :
  let w (t : ℕ) : ℤ := ((t - 5).choose 1 : ℤ)
  let x (A : Finset (Sym2 V)) := if CE (f 0) (f 1) A then (1:ℤ) else 0
  let y (A : Finset (Sym2 V)) := if CE (f 2) (f 3) A then (1:ℤ) else 0
  0 ≤ ∑ A ∈ H.powerset, w (2 * Nat.card V - (CC A + CC (H \ A))) *
      ((x A - x (H \ A)) * (y A - y (H \ A))) := by
  intro w x y
  let edge (e : Fin 5 × Fin 5) := s(f e.1,f e.2)
  let L : List (Fin 5 × Fin 5) := [(0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,4), (3,4)]
  let test (e : Fin 5 × Fin 5) := decide (edge e ∈ H)
  let es := L.filter test
  obtain ⟨hn,he,_⟩ := small_edges H f hf hu 0 1 2 3 hx hy L
    (by unfold L; decide +kernel) (by unfold L; decide +kernel)
  have heq := scan_empty f hf w 0 1 2 3 es hn
  change (es.map edge).toFinset = H at he
  dsimp only at heq
  rw [← he]
  refine le_trans ?_ (le_of_eq heq.symm)
  rw [show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm]
  exact check_five_23
    (test (0,2)) (test (0,3)) (test (0,4)) (test (1,2)) (test (1,3)) (test (1,4)) (test (2,4)) (test (3,4))

lemma scanned_5_02 (H : Finset (Sym2 V)) (f : Fin 5 → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (hx : s(f 0,f 1) ∉ H) (hy : s(f 0,f 2) ∉ H) :
  let w (t : ℕ) : ℤ := ((t - 5).choose 1 : ℤ)
  let x (A : Finset (Sym2 V)) := if CE (f 0) (f 1) A then (1:ℤ) else 0
  let y (A : Finset (Sym2 V)) := if CE (f 0) (f 2) A then (1:ℤ) else 0
  0 ≤ ∑ A ∈ H.powerset, w (2 * Nat.card V - (CC A + CC (H \ A))) *
      ((x A - x (H \ A)) * (y A - y (H \ A))) := by
  intro w x y
  let edge (e : Fin 5 × Fin 5) := s(f e.1,f e.2)
  let L : List (Fin 5 × Fin 5) := [(0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
  let test (e : Fin 5 × Fin 5) := decide (edge e ∈ H)
  let es := L.filter test
  obtain ⟨hn,he,_⟩ := small_edges H f hf hu 0 1 0 2 hx hy L
    (by unfold L; decide +kernel) (by unfold L; decide +kernel)
  have heq := scan_empty f hf w 0 1 0 2 es hn
  change (es.map edge).toFinset = H at he
  dsimp only at heq
  rw [← he]
  refine le_trans ?_ (le_of_eq heq.symm)
  rw [show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm]
  exact check_five_02
    (test (0,3)) (test (0,4)) (test (1,2)) (test (1,3)) (test (1,4)) (test (2,3)) (test (2,4)) (test (3,4))

lemma scanned_6_23 (H : Finset (Sym2 V)) (f : Fin 6 → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (hx : s(f 0,f 1) ∉ H) (hy : s(f 2,f 3) ∉ H)
    (hd : ∀ i : Fin 6, (H.filter fun e => f i ∈ e).card = if i.val < 4 then 2 else 3) :
  let w (t : ℕ) : ℤ := if t = 7 then 1 else 0
  let x (A : Finset (Sym2 V)) := if CE (f 0) (f 1) A then (1:ℤ) else 0
  let y (A : Finset (Sym2 V)) := if CE (f 2) (f 3) A then (1:ℤ) else 0
  0 ≤ ∑ A ∈ H.powerset, w (2 * Nat.card V - (CC A + CC (H \ A))) *
      ((x A - x (H \ A)) * (y A - y (H \ A))) := by
  intro w x y
  let edge (e : Fin 6 × Fin 6) := s(f e.1,f e.2)
  let L : List (Fin 6 × Fin 6) := [(0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,4), (2,5), (3,4), (3,5), (4,5)]
  let test (e : Fin 6 × Fin 6) := decide (edge e ∈ H)
  let es := L.filter test
  obtain ⟨hn,he,hh⟩ := small_edges H f hf hu 0 1 2 3 hx hy L
    (by unfold L; decide +kernel) (by unfold L; decide +kernel)
  have heq := scan_empty f hf w 0 1 2 3 es hn
  change (es.map edge).toFinset = H at he
  dsimp only at heq
  rw [← he]
  refine le_trans ?_ (le_of_eq heq.symm)
  rw [show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm]
  apply boundary_check
    (test (0,2)) (test (0,3)) (test (0,4)) (test (0,5)) (test (1,2)) (test (1,3)) (test (1,4)) (test (1,5)) (test (2,4)) (test (2,5)) (test (3,4)) (test (3,5)) (test (4,5))
  intro i
  have ht := (hh i).trans (hd i)
  change (es.filter fun e => decide (i = e.1 ∨ i = e.2)).length = _ at ht
  rw [show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm] at ht
  exact ht

end

section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Every active vertex belongs to the same component of an
indecomposable nonempty edge set. -/
lemma active_component (H : Finset (Sym2 V))
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) {a b : V} (hab : a ≠ b) (ha : CE a b H)
    (u v : V) (hu : s(u,v) ∈ H) : CE a u H := by
  let P := H.filter fun e => ∃ S ⊆ H, ¬ CE a b S ∧
    CE a b (insert e S)
  have hp : P ⊆ H := filter_subset _ _
  have hx : CE a b P :=
    supported (Subset.refl H) (fun _ he h => mem_filter.mpr ⟨he,h⟩) ha
  have hn : P.Nonempty := by
    by_contra! h
    rw [h] at hx
    exact hab (walk_const id (by simp) hx)
  have he : P = H := by
    by_contra he
    have hh := count_split hp
      (fun _ _ he _ hf h => mem_filter.mpr
        ⟨hf,support_closed (hp he) (mem_filter.mp he).2 h⟩)
      (Subset.refl P) (show H \ P ⊆ H from sdiff_subset) disjoint_sdiff_self_right
    rw [union_comm,sdiff_union_of_subset hp] at hh
    have h := hs P (Finset.ssubset_iff_subset_ne.mpr ⟨hp,he⟩) hn
    omega
  have hu' : s(u,v) ∈ P := he.symm ▸ hu
  obtain ⟨S,hS,h₀,h₁⟩ := (mem_filter.mp hu').2
  rcases meets_end h₀ h₁ with h | h
  · exact inc_conn hS h
  · exact SimpleGraph.Reachable.trans (inc_conn hS h) (SimpleGraph.Reachable.symm (mem_conn hu))

lemma active_size (H : Finset (Sym2 V))
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) {a b : V} (hab : a ≠ b) (ha : CE a b H) :
    let S := univ.filter (fun v => ∃ w, s(v,w) ∈ H)
    S.card = Nat.card V - CC H + 1 := by
  intro S
  have hav : a ∈ S := mem_filter.mpr ⟨mem_univ _, by
    by_contra! h
    exact missing_endpoint h hab ha⟩
  have h₀ := rank_support H S ⟨a,hav⟩
    (fun v hv w hw => hv (mem_filter.mpr ⟨mem_univ _,w,hw⟩))
  let C := (spanningGraph H).ConnectedComponent
  let p : V → C := (spanningGraph H).connectedComponentMk
  have hp : Function.Surjective p := components_onto H
  let : Finite C := Finite.of_surjective _ hp
  let : Fintype C := Fintype.ofFinite C
  have hcov : univ ⊆ insert (p a) ((univ \ S).image p) := by
    intro z _
    obtain ⟨u,rfl⟩ := hp z
    by_cases h : u ∈ S
    · obtain ⟨v,hv⟩ := (mem_filter.mp h).2
      exact mem_insert.mpr (Or.inl (SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Reachable.symm (active_component H hs hab ha _ _ hv))))
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  have h₁ := (card_le_card hcov).trans (card_insert_le _ _)
  have h₂ : ((univ \ S).image p).card ≤ (univ \ S).card := card_image_le
  have h₃ := card_sdiff_add_card_eq_card (subset_univ S)
  have h₄ : CC H = Fintype.card C := Nat.card_eq_fintype_card
  have h₅ := count_bound H
  rw [card_univ] at h₁ h₃
  rw [Nat.card_eq_fintype_card] at h₀ h₅ ⊢
  omega

end

section
variable {V : Type*} [DecidableEq V]

lemma cover_injective {m : ℕ} (S : Finset V) (hs : S.card = m) (f : Fin m → V)
    (h : ∀ a ∈ S, ∃ i, f i = a) : Function.Injective f := by
  have hc : S ⊆ univ.image f := fun a ha => by
    obtain ⟨i,hi⟩ := h a ha
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have hm := card_le_card hc
  rw [hs] at hm
  have he : (univ.image f).card = (univ : Finset (Fin m)).card :=
    le_antisymm card_image_le (by rwa [card_univ,Fintype.card_fin])
  exact fun _ _ h => card_image_iff.mp he (mem_univ _) (mem_univ _) h

lemma covers_edges [Fintype V] {m : ℕ} (H : Finset (Sym2 V))
    (hb : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ CE a b (H.erase s(a,b)))
    (f : Fin m → V) :
    let S := univ.filter (fun v => ∃ w, s(v,w) ∈ H)
    (∀ a ∈ S, ∃ i, f i = a) →
    ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b := by
  intro S hs a b he
  obtain ⟨i,hi⟩ := hs a (mem_filter.mpr ⟨mem_univ _,b,he⟩)
  obtain ⟨j,hj⟩ := hs b (mem_filter.mpr ⟨mem_univ _,a,by rwa [Sym2.eq_swap]⟩)
  exact ⟨(hb a b he).1,i,j,hi,hj⟩

omit [DecidableEq V] in
lemma active_mark {H : Finset (Sym2 V)} {a b : V} (hab : a ≠ b) (ha : CE a b H) :
    ∃ w, s(a,w) ∈ H := by
  by_contra! h
  exact missing_endpoint h hab ha

lemma number_three (S : Finset V) (hs : S.card = 5) {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ t ∈ S, ∃ i, f i = t) ∧
        f 0 = a ∧ f 1 = b ∧ f 2 = c := by
  let T : Finset V := {a,b,c}
  have ht : T ⊆ S := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have he : T.card = 3 := by
    unfold T
    rw [card_insert_of_notMem (by simp [hab,hac]),card_insert_of_notMem (by simp [hbc])]
    simp
  obtain ⟨u,v,_,hu⟩ := card_eq_two.mp (show (S \ T).card = 2 by
    rw [card_sdiff_of_subset ht,hs,he])
  let f (i : Fin 5) := if i.val = 0 then a else if i.val = 1 then b else
    if i.val = 2 then c else if i.val = 3 then u else v
  have h (t : V) (ht' : t ∈ S) : ∃ i, f i = t := by
    have hh := ht'
    rw [← sdiff_union_of_subset ht,hu] at hh
    simp only [T,mem_union,mem_insert,mem_singleton] at hh
    rcases hh with (rfl | rfl) | (rfl | rfl | rfl)
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  exact ⟨f,cover_injective S hs f h,h,rfl,rfl,rfl⟩

lemma number_four (S : Finset V) (hs : S.card = 5) {a b c d : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ t ∈ S, ∃ i, f i = t) ∧
        f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  let T : Finset V := {a,b,c,d}
  have ht : T ⊆ S := insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have he : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (by simp [hab,hac,had]),card_insert_of_notMem (by simp [hbc,hbd]),
      card_insert_of_notMem (by simp [hcd])]
    simp
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (S \ T).card = 1 by
    rw [card_sdiff_of_subset ht,hs,he])
  let f (i : Fin 5) := if i.val = 0 then a else if i.val = 1 then b else
    if i.val = 2 then c else if i.val = 3 then d else v
  have h (t : V) (ht' : t ∈ S) : ∃ i, f i = t := by
    have hh := ht'
    rw [← sdiff_union_of_subset ht,hv] at hh
    simp only [T,mem_union,mem_insert,mem_singleton] at hh
    rcases hh with rfl | (rfl | rfl | rfl | rfl)
    · exact ⟨4,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  exact ⟨f,cover_injective S hs f h,h,rfl,rfl,rfl,rfl⟩

end

section
variable {V : Type*} [DecidableEq V] [Fintype V]

lemma rank_four_moment (H : Finset (Sym2 V)) (a b c d : V)
    (hab : a ≠ b) (hcd : c ≠ d) (he : s(a,b) ≠ s(c,d))
    (hx : s(a,b) ∉ H) (hy : s(c,d) ∉ H)
    (h₁ : CE a b H) (h₂ : CE c d H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) (hr : Nat.card V - CC H = 4) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      let L := Nat.card V + CC H - (CC R + CC B)
      ((L - 1).choose 1 : ℤ) * ((x R - x B) * (y R - y B)) := by
  intro x y
  let S := univ.filter fun v => ∃ w, s(v,w) ∈ H
  have hn : S.card = 5 := (active_size H hs hab h₁).trans (by rw [hr])
  have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _,active_mark hab h₁⟩
  have hb' : b ∈ S := mem_filter.mpr ⟨mem_univ _,active_mark hab.symm (SimpleGraph.Reachable.symm h₁)⟩
  have hc : c ∈ S := mem_filter.mpr ⟨mem_univ _,active_mark hcd h₂⟩
  have hd : d ∈ S := mem_filter.mpr ⟨mem_univ _,active_mark hcd.symm (SimpleGraph.Reachable.symm h₂)⟩
  have hn' : ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ t ∈ S, ∃ i, f i = t) ∧
      s(f 0,f 1) = s(a,b) ∧ (s(f 2,f 3) = s(c,d) ∨ s(f 0,f 2) = s(c,d)) := by
    have common {p q r : V} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : s(p,q) = s(a,b))
        (hpr : s(p,r) = s(c,d)) (h : p ≠ q) (h' : p ≠ r) :
        ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ t ∈ S, ∃ i, f i = t) ∧
          s(f 0,f 1) = s(a,b) ∧ (s(f 2,f 3) = s(c,d) ∨ s(f 0,f 2) = s(c,d)) := by
      have hqr : q ≠ r := fun h => he (hpq.symm.trans (by rwa [h]))
      obtain ⟨f,hf,hu,h₀,h₁,h₂⟩ := number_three S hn hp hq hr h h' hqr
      exact ⟨f,hf,hu,by rw [h₀,h₁,hpq],Or.inr (by rw [h₀,h₂,hpr])⟩
    by_cases hac : a = c
    · subst c
      exact common ha hb' hd rfl rfl hab hcd
    by_cases had : a = d
    · subst d
      exact common ha hb' hc rfl (Sym2.eq_swap) hab hcd.symm
    by_cases hbc : b = c
    · subst c
      exact common hb' ha hd (Sym2.eq_swap) rfl hab.symm hcd
    by_cases hbd : b = d
    · subst d
      exact common hb' ha hc (Sym2.eq_swap) (Sym2.eq_swap) hab.symm hcd.symm
    obtain ⟨f,hf,hu,h₀,h₁,h₂,h₃⟩ := number_four S hn ha hb' hc hd hab hac had hbc hbd hcd
    exact ⟨f,hf,hu,by rw [h₀,h₁],Or.inl (by rw [h₂,h₃])⟩
  obtain ⟨f,hf,hu,hx',hy'⟩ := hn'
  have hu' := covers_edges H hb f hu
  have hx'' : s(f 0,f 1) ∉ H := by rwa [hx']
  have hk (R : Finset (Sym2 V)) :
      Nat.card V + CC H - (CC R + CC (H \ R)) - 1 =
      2 * Nat.card V - (CC R + CC (H \ R)) - 5 := by omega
  rcases hy' with hy' | hy'
  · have h := scanned_5_23 H f hf hu' hx'' (by rwa [hy'])
    simpa only [x,y,hk,equal_query hx',equal_query hy'] using h
  · have h := scanned_5_02 H f hf hu' hx'' (by rwa [hy'])
    simpa only [x,y,hk,equal_query hx',equal_query hy'] using h

lemma six_map (H : Finset (Sym2 V)) (a b c d : V)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hd : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) (hm : H.card = 7) :
    let S := univ.filter (fun v => ∃ w, s(v,w) ∈ H)
    S.card = 6 →
    ∃ f : Fin 6 → V, Function.Injective f ∧ (∀ t ∈ S, ∃ i, f i = t) ∧
        f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧
        ∀ i : Fin 6, (H.filter fun e => f i ∈ e).card = if i.val < 4 then 2 else 3 := by
  intro S hs
  let T : Finset V := {a,b,c,d}
  have ht : T.card ≤ 4 := (card_insert_le a _).trans (Nat.add_le_add_right
    ((card_insert_le b _).trans (Nat.add_le_add_right
      ((card_insert_le c _).trans (by simp)) _)) _)
  let g (v : V) := (H.filter fun e => v ∈ e).card + if v ∈ T then 1 else 0
  have hd' : ∀ v ∈ S, 3 ≤ g v := degree_lower H a b c d hb hd
  have he : (∑ _v ∈ S, (3:ℕ)) ≤ ∑ v ∈ S, g v := sum_le_sum hd'
  have hf : (S.filter fun v => v ∈ T).card ≤ T.card :=
    card_le_card (fun _ hv => (mem_filter.mp hv).2)
  have hh := degree_sum H S
  have h₀ : (∑ _v ∈ S, (3:ℕ)) = ∑ v ∈ S, g v := by
    unfold g at he ⊢
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at he ⊢
    omega
  have hg := (sum_eq_sum_iff_of_le hd').mp h₀
  unfold g at h₀
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at h₀
  have hsub : T ⊆ S := by
    have hh' : S.filter (fun v => v ∈ T) ⊆ T := fun _ hv => (mem_filter.mp hv).2
    have e := eq_of_subset_of_card_le hh' (by omega)
    rw [← e]
    exact filter_subset _ _
  obtain ⟨u,v,_,hu⟩ := card_eq_two.mp (show (S \ T).card = 2 by
    rw [card_sdiff_of_subset hsub]
    omega)
  have hu' : u ∉ T := (mem_sdiff.mp (show u ∈ S \ T by rw [hu]; simp)).2
  have hv' : v ∉ T := (mem_sdiff.mp (show v ∈ S \ T by rw [hu]; simp)).2
  let f (i : Fin 6) := if i.val = 0 then a else if i.val = 1 then b else
    if i.val = 2 then c else if i.val = 3 then d else if i.val = 4 then u else v
  have h (t : V) (ht' : t ∈ S) : ∃ i, f i = t := by
    have h' := ht'
    rw [← sdiff_union_of_subset hsub,hu] at h'
    simp only [T,mem_union,mem_insert,mem_singleton] at h'
    rcases h' with (rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  refine ⟨f,cover_injective S hs f h,h,rfl,rfl,rfl,rfl,?_⟩
  intro i
  have hfi : f i ∈ T ↔ i.val < 4 := by
    unfold f
    split_ifs <;> first | simp [hu',hv']; omega | simp [T]; omega
  have hi : f i ∈ S := by
    rw [← sdiff_union_of_subset hsub,hu]
    unfold f
    split_ifs <;> simp [T]
  have hw := hg (f i) hi
  unfold g at hw
  simp only [hfi] at hw
  split <;> split at hw <;> omega

lemma seven_edge_moment (H : Finset (Sym2 V)) (a b c d : V)
    (hab : a ≠ b) (hx : s(a,b) ∉ H) (hy : s(c,d) ∉ H) (h₁ : CE a b H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hd : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) (hr : Nat.card V - CC H = 5)
    (hm : H.card = 7) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = Nat.card V ∧ (H \ R).card + CC (H \ R) = Nat.card V,
      (x R - x (H \ R)) * (y R - y (H \ R)) := by
  intro x y
  obtain ⟨f,hf,hcov,h₀,h₁',h₂,h₃,hdeg⟩ := six_map H a b c d hb hd hm
    ((active_size H hs hab h₁).trans (by rw [hr]))
  have h := scanned_6_23 H f hf (covers_edges H hb f hcov)
    (by rwa [h₀,h₁']) (by rwa [h₂,h₃]) hdeg
  dsimp only at h
  simp only [h₀,h₁',h₂,h₃] at h
  rw [sum_filter]
  apply le_trans h
  refine le_of_eq (sum_congr rfl fun R hR => ?_)
  have ha := rank_size R
  have hb' := rank_size (H \ R)
  have hc := card_sdiff_add_card_eq_card (mem_powerset.mp hR)
  have he : 2 * Nat.card V - (CC R + CC (H \ R)) = 7 ↔
      R.card + CC R = Nat.card V ∧ (H \ R).card + CC (H \ R) = Nat.card V := by
    omega
  simp only [he,x,y,ite_mul,one_mul,zero_mul]

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma summand_trans {P T U : Finset (Sym2 V)} (hp : P ⊆ T) (ht : T ⊆ U)
    (hu : Nat.card V + CC U = CC T + CC (U \ T))
    (h : Nat.card V + CC T = CC P + CC (T \ P)) :
    Nat.card V + CC U = CC P + CC (U \ P) := by
  have he : T ∪ (U \ T) = U := by rw [union_comm,sdiff_union_of_subset ht]
  have hf : (T \ P) ∪ (U \ T) = U \ P := by
    ext x
    have := @ht x
    have := @hp x
    simp only [mem_sdiff,mem_union]
    grind
  have hm := modular_subset (P := T) (Q := U \ T) (by rwa [he])
    (show T \ P ⊆ T from sdiff_subset) (Subset.refl _)
  rw [hf] at hm
  omega

/-- Decompose the union U of the replicas. The set K of edges occurring
once can be a proper subset of the block T under consideration. All edges
of U outside K are fixed in both colors at that stage of the induction. -/
lemma summand_sign (U : Finset (Sym2 V)) (a b c d : V) (q : ℝ) (hq : 0 < q) :
    let F (R B : Finset (Sym2 V)) :=
      let x := fun A => if CE a b A then (1:ℝ) else 0
      let y := fun A => if CE c d A then (1:ℝ) else 0
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B)
    let G (E : Finset (Sym2 V)) :=
      let I := U \ E
      ∑ R ∈ E.powerset, F (I ∪ R) (I ∪ (E \ R))
    (∀ T ⊆ U, (∀ P ⊂ T, P.Nonempty → CC P + CC (T \ P) <
        Nat.card V + CC T) →
      ∀ K ⊆ T,
      K.card + CC U ≤ CC (U \ K) + (T.card + CC T - Nat.card V) →
      CC (U \ K) ≤ CC U + (Nat.card V - CC T) →
      0 ≤ G K) → ∀ K ⊆ U, 0 ≤ G K := by
  intro F G base
  suffices hh : ∀ T ⊆ U, Nat.card V + CC U =
      CC T + CC (U \ T) → ∀ K ⊆ T, 0 ≤ G K by
    exact hh U (Subset.refl U) (by rw [Finset.sdiff_self,count_empty,add_comm])
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht hu K hk
    by_cases hs : ∀ P ⊂ T, P.Nonempty → CC P + CC (T \ P) <
        Nat.card V + CC T
    · have h₀ : U \ T ⊆ U \ K := sdiff_subset_sdiff (Subset.refl U) hk
      have h₁ := count_anti h₀
      have h₂ := nullity_mono h₀
      have h₃ := card_sdiff_add_card_eq_card ht
      have h₄ := card_sdiff_add_card_eq_card (hk.trans ht)
      exact base T ht hs K hk (by omega) (by omega)
    push Not at hs
    obtain ⟨P,hp,hne,he⟩ := hs
    let Q := T \ P
    have hq' : Q ⊂ T := by
      obtain ⟨e,he⟩ := hne
      exact (Finset.ssubset_iff_of_subset sdiff_subset).mpr
        ⟨e,hp.1 he,fun h => (mem_sdiff.mp h).2 he⟩
    have hm : Nat.card V + CC T = CC P + CC Q := by
      refine le_antisymm he ?_
      simpa only [Q, union_comm P,sdiff_union_of_subset hp.1] using rank_union P Q
    have hP := summand_trans hp.1 ht hu hm
    have hQ := summand_trans hq'.1 ht hu (by
      rw [show T \ Q = P from Finset.sdiff_sdiff_eq_self hp.1,add_comm (CC Q)]
      exact hm)
    have h₁ := ih P hp (hp.1.trans ht) hP (K ∩ P) inter_subset_right
    have h₂ := ih Q hq' (hq'.1.trans ht) hQ (K \ P) (sdiff_subset_sdiff hk (Subset.refl P))
    have hu' : P ∪ (U \ P) = U := by rw [union_comm,sdiff_union_of_subset (hp.1.trans ht)]
    have hk' : (K ∩ P) ∪ (K \ P) = K := by
      ext e
      simp only [mem_union,mem_inter,mem_sdiff]
      grind
    have hi := wire_sum (P := P) (Q := U \ P) disjoint_sdiff_self_right
      (by rwa [hu']) (show K ∩ P ⊆ P from inter_subset_right)
      (sdiff_subset_sdiff (hk.trans ht) (Subset.refl P)) a b c d q hq
    rw [hu'] at hi
    have hj := hi h₁ h₂
    change 0 ≤ G ((K ∩ P) ∪ (K \ P)) at hj
    rwa [hk'] at hj

end

section
variable {α V : Type*} [DecidableEq α]

lemma factor_sums {E P Q : Finset α} (hd : Disjoint P Q) (he : P ∪ Q = E)
    (w X Y : Finset α → ℝ) (s : ℝ) (hs : 0 < s)
    (hw : ∀ A ⊆ P, ∀ B ⊆ Q, s * w (A ∪ B) = w A * w B)
    (hx : ∀ A ⊆ P, ∀ B ⊆ Q, X (A ∪ B) = X A)
    (hy : ∀ A ⊆ P, ∀ B ⊆ Q, Y (A ∪ B) = Y B) :
    (∑ A ∈ E.powerset, w A * X A) * (∑ A ∈ E.powerset, w A * Y A) =
      (∑ A ∈ E.powerset, w A * X A * Y A) * ∑ A ∈ E.powerset, w A := by
  subst E
  have hc : s * s ≠ 0 := (mul_pos hs hs).ne'
  apply mul_left_cancel₀ hc
  rw [mul_mul_mul_comm s s, mul_mul_mul_comm s s,
    split_sum hd _ (fun A => w A * X A) w s ?_,
    split_sum hd _ w (fun B => w B * Y B) s ?_,
    split_sum hd _ (fun A => w A * X A) (fun B => w B * Y B) s ?_,
    split_sum hd w w w s hw]
  · ring
  all_goals
    intro A ha B hb
    simp only [← mul_assoc, hw A ha B hb, hx A ha B hb, hy A ha B hb]
    <;> ring

/-- If there is no edge pivotal for both queries at one configuration,
the two queries are independent at every positive cluster parameter. -/
theorem independence [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)
    (hq : 0 < q) (a b c d : V)
    (hn : ¬ (∃ f ∈ G.edgeFinset, ∃ U ⊆ G.edgeFinset, ¬ CE a b U ∧
       ¬ CE c d U ∧ CE a b (insert f U) ∧
       CE c d (insert f U))) :
    partitionSum G q z (CE a b) * partitionSum G q z (CE c d) =
      partitionSum G q z (fun A => CE a b A ∧ CE c d A) *
        partitionSum G q z (fun _ => True) := by
  let H := G.edgeFinset
  let P := H.filter fun e => ∃ S ⊆ H, ¬ CE a b S ∧ CE a b (insert e S)
  let Q := H \ P
  have hp : P ⊆ H := filter_subset _ _
  have hq' : Q ⊆ H := sdiff_subset
  have hd : Disjoint P Q := disjoint_sdiff_self_right
  let x := fun A => if CE a b A then (1:ℝ) else 0
  let y := fun A => if CE c d A then (1:ℝ) else 0
  have hw (A) (ha : A ⊆ P) (B) (hb : B ⊆ Q) :
      q ^ Nat.card V * weight q z (A ∪ B) = weight q z A * weight q z B := by
    have hc := count_split hp
      (fun _ _ he _ hf h => mem_filter.mpr
        ⟨hf,support_closed (hp he) (mem_filter.mp he).2 h⟩)
      ha (hb.trans hq') (hd.mono_right hb)
    unfold weight
    rw [prod_union (hd.mono ha hb),← mul_assoc,← pow_add,add_comm (Nat.card V),hc,pow_add]
    ring
  have hx (A) (ha : A ⊆ P) (B) (hb : B ⊆ Q) : x (A ∪ B) = x A := by
    have hh := union_subset (ha.trans hp) (hb.trans hq')
    have he : CE a b (A ∪ B) ↔ CE a b A := by
      refine ⟨supported hh ?_,inc_conn subset_union_left⟩
      intro f hf hs
      exact (mem_union.mp hf).resolve_right (fun h => (mem_sdiff.mp (hb h)).2
        (mem_filter.mpr ⟨hh hf,hs⟩))
    simp only [x,he]
  have hy (A) (ha : A ⊆ P) (B) (hb : B ⊆ Q) : y (A ∪ B) = y B := by
    have hh := union_subset (ha.trans hp) (hb.trans hq')
    have he : CE c d (A ∪ B) ↔ CE c d B := by
      refine ⟨supported hh ?_,inc_conn subset_union_right⟩
      intro f hf hs
      exact (mem_union.mp hf).resolve_left (fun h => hn
        (shared_change (hh hf) (mem_filter.mp (ha h)).2 hs))
    simp only [y,he]
  have hxy : partitionSum G q z
      (fun A => CE a b A ∧ CE c d A) =
      ∑ A ∈ H.powerset, weight q z A * x A * y A := by
    rw [event_sum]
    refine sum_congr rfl fun A _ => ?_
    by_cases h₁ : CE a b A <;>
      by_cases h₂ : CE c d A <;> simp [x,y,h₁,h₂]
  rw [hxy,event_sum,event_sum,event_sum]
  simp only [if_true,mul_one]
  exact factor_sums hd (union_sdiff_of_subset hp) (weight q z) x y _ (pow_pos hq _) hw hx hy

end

section
variable {V : Type*} [DecidableEq V] [Finite V]

/-- Extend a simultaneous pivot to a cut with just one excess component. -/
lemma common_cut {H : Finset (Sym2 V)} {a b c d : V}
    (hp : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
       CE a b (insert f U) ∧ CE c d (insert f U)) :
    CE a b H ∧ CE c d H ∧
      ∃ S ⊆ H, CC S = CC H + 1 ∧
        ¬ CE a b S ∧ ¬ CE c d S := by
  obtain ⟨e,he,U,hu,hx,hy,hx',hy'⟩ := hp
  refine ⟨inc_conn (insert_subset he hu) hx',inc_conn (insert_subset he hu) hy',?_⟩
  let T := H.powerset.filter fun S =>
    U ⊆ S ∧ ¬ CE a b S ∧ ¬ CE c d S
  have ht : T.Nonempty :=
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hu,Subset.refl U,hx,hy⟩⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image T Finset.card ht
  obtain ⟨hs',hu',ha,hb⟩ := mem_filter.mp hs
  have hsH := mem_powerset.mp hs'
  have h₁ := inc_conn (insert_subset_insert e hu') hx'
  have h₂ := inc_conn (insert_subset_insert e hu') hy'
  have h₃ : CC (insert e S) = CC H := by
    refine count_of_quot _ _ id Function.surjective_id fun u v =>
      ⟨inc_conn (insert_subset he hsH),extend_closed ?_⟩
    intro f hf
    by_cases h : CE a b (insert f S)
    · exact pivot_exchange f (subset_insert _ _) ha h h₁
    by_cases h' : CE c d (insert f S)
    · exact pivot_exchange f (subset_insert _ _) hb h' h₂
    have hc := hmax (insert f S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf hsH),
      hu'.trans (subset_insert _ _),h,h'⟩)
    have hm : f ∈ S := by
      by_contra hn
      rw [card_insert_of_notMem hn] at hc
      omega
    rw [insert_eq_of_mem (mem_insert_of_mem hm)]
  refine ⟨S,hsH,?_,ha,hb⟩
  have hne : CC S ≠ CC (insert e S) :=
    fun h => ha ((eq_count_conn (subset_insert _ _) h _ _).mpr h₁)
  have he' : CC S ≤ CC (insert e S) + 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      have h := count_insert S u v
      split at h <;> omega
  have := count_anti (subset_insert e S)
  omega

end

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)

lemma mass_split (X Y : Finset (Sym2 V) → Prop) :
    partitionSum G q z X = partitionSum G q z (fun A => X A ∧ Y A) +
      partitionSum G q z (fun A => X A ∧ ¬ Y A) := by
  rw [event_sum,event_sum,event_sum,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases hx : X A <;> by_cases hy : Y A <;> simp [hx,hy]

lemma mass_det (X Y : Finset (Sym2 V) → Prop) :
    let Z := partitionSum G q z
    Z (fun A => X A ∧ Y A) * Z (fun _ => True) - Z X * Z Y =
      Z (fun A => X A ∧ Y A) * Z (fun A => ¬ X A ∧ ¬ Y A) -
       Z (fun A => X A ∧ ¬ Y A) * Z (fun A => ¬ X A ∧ Y A) := by
  intro Z
  have h₀ : Z (fun _ => True) = Z X + Z (fun A => ¬ X A) := by
    simpa only [true_and] using mass_split G q z (fun _ => True) X
  have h₁ : Z Y = Z (fun A => X A ∧ Y A) + Z (fun A => ¬ X A ∧ Y A) := by
    rw [show (fun A => X A ∧ Y A) = (fun A => Y A ∧ X A) from funext fun _ => propext and_comm,
      show (fun A => ¬ X A ∧ Y A) = (fun A => Y A ∧ ¬ X A) from funext fun _ => propext and_comm]
    exact mass_split G q z Y X
  rw [h₀,h₁]
  unfold Z
  rw [mass_split G q z X Y,mass_split G q z (fun A => ¬ X A) Y]
  ring

lemma mass_mul (N : ℕ) (X : Finset (Sym2 V) → Prop) :
    q ^ N * partitionSum G 1 z X =
      ∑ A ∈ G.edgeFinset.powerset.filter X, q ^ N * ∏ e ∈ A, z e := by
  simp only [partitionSum,weight,one_pow,one_mul,mul_sum]

lemma mass_lower (hq : 0 < q) (hz : ∀ e ∈ G.edgeSet, 0 < z e) (N : ℕ)
    (X : Finset (Sym2 V) → Prop) :
    q ^ N * partitionSum G 1 z (fun A => X A ∧ CC A = N) ≤
      partitionSum G q z X := by
  rw [mass_mul,partitionSum]
  rw [sum_filter,sum_filter]
  refine sum_le_sum fun A h => ?_
  have hA := mem_powerset.mp h
  have hw : 0 ≤ weight q z A := mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun e he =>
    (hz _ (SimpleGraph.mem_edgeFinset.mp (hA he))).le)
  by_cases hx : X A
  · rw [if_pos hx]
    split
    · rename_i h
      unfold weight
      rw [h.2]
    · exact hw
  · simp [hx]

lemma mass_upper (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e) (N : ℕ)
    (X : Finset (Sym2 V) → Prop) (h : ∀ A ⊆ G.edgeFinset, X A → N ≤ CC A) :
    partitionSum G q z X ≤ q ^ N * partitionSum G 1 z X := by
  rw [mass_mul,partitionSum]
  refine sum_le_sum fun A hA => ?_
  have hS := mem_powerset.mp (mem_filter.mp hA).1
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq.le hq' (h A hS (mem_filter.mp hA).2))
    (prod_nonneg fun e he => (hz _ (SimpleGraph.mem_edgeFinset.mp (hS he))).le)

lemma mass_nonneg (hq : 0 < q) (hz : ∀ e ∈ G.edgeSet, 0 < z e) (X : Finset (Sym2 V) → Prop) :
    0 ≤ partitionSum G q z X := by
  refine sum_nonneg fun A h => ?_
  have hA := mem_powerset.mp (mem_filter.mp h).1
  exact mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun e he =>
    (hz _ (SimpleGraph.mem_edgeFinset.mp (hA he))).le)

lemma mass_pos (hq : 0 < q) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (X : Finset (Sym2 V) → Prop) {A : Finset (Sym2 V)} (ha : A ⊆ G.edgeFinset) (hx : X A) :
    0 < partitionSum G q z X := by
  have hm : A ∈ G.edgeFinset.powerset.filter X := mem_filter.mpr ⟨mem_powerset.mpr ha,hx⟩
  refine sum_pos (fun B h => ?_) ⟨A,hm⟩
  have hB := mem_powerset.mp (mem_filter.mp h).1
  exact mul_pos (pow_pos hq _) (prod_pos fun e he =>
    hz _ (SimpleGraph.mem_edgeFinset.mp (hB he)))

/-- The leading cut term dominates the possible negative contribution
up to a factor q. The bound involves only activity sums at parameter one. -/
lemma cut_estimate (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V) (ha : CE a b G.edgeFinset)
    (hc : CE c d G.edgeFinset) :
    let k := CC G.edgeFinset
    let X := CE a b
    let Y := CE c d
    let W := partitionSum G 1 z
    let Z := partitionSum G q z
    q ^ (k + (k + 1)) *
        (W (fun A => (X A ∧ Y A) ∧ CC A = k) *
         W (fun A => (¬ X A ∧ ¬ Y A) ∧ CC A = k + 1) -
         q * (W (fun A => X A ∧ ¬ Y A) * W (fun A => ¬ X A ∧ Y A))) ≤
      Z (fun A => X A ∧ Y A) * Z (fun _ => True) - Z X * Z Y := by
  intro k X Y W Z
  rw [mass_det G q z X Y,mul_sub]
  apply sub_le_sub
  · rw [pow_add,mul_mul_mul_comm]
    exact mul_le_mul (mass_lower G q z hq hz k _) (mass_lower G q z hq hz (k+1) _)
      (mul_nonneg (pow_nonneg hq.le _) (mass_nonneg G 1 z one_pos hz _))
      (mass_nonneg G q z hq hz _)
  · rw [← mul_assoc,← pow_succ,show (k + (k + 1)) + 1 = k + 1 + (k + 1) by omega,
      pow_add,mul_mul_mul_comm]
    refine mul_le_mul (mass_upper G q z hq hq' hz (k+1) _ ?_)
      (mass_upper G q z hq hq' hz (k+1) _ ?_) (mass_nonneg G q z hq hz _)
      (mul_nonneg (pow_nonneg hq.le _) (mass_nonneg G 1 z one_pos hz _))
    · intro A hA h
      have hh := count_anti hA
      by_contra! hle
      exact h.2 ((eq_count_conn hA (by unfold k at hle; omega) c d).mpr hc)
    · intro A hA h
      have hh := count_anti hA
      by_contra! hle
      exact h.1 ((eq_count_conn hA (by unfold k at hle; omega) a b).mpr ha)

theorem correlation_near_zero (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (hw : let k := CC G.edgeFinset
          let X := CE a b
          let Y := CE c d
          let W := partitionSum G 1 z
          q * (W (fun A => X A ∧ ¬ Y A) * W (fun A => ¬ X A ∧ Y A)) ≤
            W (fun A => (X A ∧ Y A) ∧ CC A = k) *
            W (fun A => (¬ X A ∧ ¬ Y A) ∧ CC A = k + 1)) :
    CorrelationInequality G q z a b c d := by
  by_cases hp : ∃ f ∈ G.edgeFinset, ∃ U ⊆ G.edgeFinset, ¬ CE a b U ∧
       ¬ CE c d U ∧ CE a b (insert f U) ∧
       CE c d (insert f U)
  · obtain ⟨ha,hc,_⟩ := common_cut hp
    exact sub_nonneg.mp (le_trans (mul_nonneg (pow_nonneg hq.le _) (sub_nonneg.mpr hw))
      (cut_estimate G q z hq hq' hz a b c d ha hc))
  · exact le_of_eq (independence G q z hq a b c d hp)

end

section
variable {V : Type*} [Fintype V]

/-- At fixed positive activities, either there is independence at every
positive parameter, or there is strict positivity on an interval at zero. -/
theorem correlation_dichotomy (G : SimpleGraph V) (z : Sym2 V → ℝ)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (a b c d : V) :
    let X := CE a b
    let Y := CE c d
    let Z := fun q => partitionSum G q z
    (∀ q : ℝ, 0 < q → Z q X * Z q Y =
      Z q (fun A => X A ∧ Y A) * Z q (fun _ => True)) ∨
    (∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ, 0 < q → q ≤ ε →
      Z q X * Z q Y < Z q (fun A => X A ∧ Y A) * Z q (fun _ => True)) := by
  intro X Y Z
  by_cases hp : ∃ f ∈ G.edgeFinset, ∃ U ⊆ G.edgeFinset, ¬ CE a b U ∧
       ¬ CE c d U ∧ CE a b (insert f U) ∧
       CE c d (insert f U)
  swap
  · exact Or.inl fun q hq => independence G q z hq a b c d hp
  right
  obtain ⟨ha,hc,S,hs,hk,hx,hy⟩ := common_cut hp
  let k := CC G.edgeFinset
  let W := Z 1
  let A := W (fun R => (X R ∧ Y R) ∧ CC R = k)
  let B := W (fun R => (¬ X R ∧ ¬ Y R) ∧ CC R = k + 1)
  let C := W (fun R => X R ∧ ¬ Y R) * W (fun R => ¬ X R ∧ Y R)
  have hA : 0 < A := mass_pos G 1 z one_pos hz _ (Subset.refl _) ⟨⟨ha,hc⟩,rfl⟩
  have hB : 0 < B := mass_pos G 1 z one_pos hz _ hs ⟨⟨hx,hy⟩,hk⟩
  have hC : 0 < C + 1 := add_pos_of_nonneg_of_pos
    (mul_nonneg (mass_nonneg G 1 z one_pos hz _) (mass_nonneg G 1 z one_pos hz _)) one_pos
  refine ⟨min 1 (A * B / (C + 1)), lt_min one_pos (div_pos (mul_pos hA hB) hC), ?_⟩
  intro q hq hε
  have ht := le_min_iff.mp hε
  have hp : q * C < A * B := lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (lt_add_one C) hq) ((le_div_iff₀ hC).mp ht.2)
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (pow_pos hq _) (sub_pos.mpr hp))
    (cut_estimate G q z hq ht.1 hz a b c d ha hc))

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

/-- At a one-dimensional interface, a subset with the full interaction
rank has exactly the same effect on the other side as the whole piece. -/
lemma interface_count {P Q A B : Finset (Sym2 V)}
    (ha : A ⊆ P) (hb : B ⊆ Q)
    (h : CC (A ∪ Q) + CC P = CC (P ∪ Q) + CC A) :
    CC (A ∪ B) + CC P = CC (P ∪ B) + CC A := by
  have h₁ := rank_gain ha B
  rw [union_comm B A, union_comm B P] at h₁
  have h₂ := rank_gain (union_subset_union ha (Subset.refl B)) Q
  rw [union_left_comm Q A B,union_left_comm Q P B,union_eq_left.mpr hb] at h₂
  omega

lemma interface_connection {P Q A B : Finset (Sym2 V)}
    (ha : A ⊆ P) (hb : B ⊆ Q)
    (h : CC (A ∪ Q) + CC P = CC (P ∪ Q) + CC A)
    {a b : V} (hx : CE a b Q) :
    CE a b (A ∪ B) ↔ CE a b (P ∪ B) := by
  have h₁ := interface_count ha hb h
  have h₂ : CC (A ∪ insert s(a,b) Q) + CC P =
      CC (P ∪ insert s(a,b) Q) + CC A := by
    have h₃ := count_insert (A ∪ Q) a b
    have h₄ := count_insert (P ∪ Q) a b
    rw [if_pos (inc_conn subset_union_right hx)] at h₃ h₄
    rw [union_insert,union_insert]
    omega
  have h₃ := interface_count ha (insert_subset_insert s(a,b) hb) h₂
  rw [union_insert,union_insert] at h₃
  have h₄ := count_insert (A ∪ B) a b
  have h₅ := count_insert (P ∪ B) a b
  split at h₄ <;> split at h₅ <;> first | omega | tauto

lemma interface_same {P Q A C : Finset (Sym2 V)}
    (ha : A ⊆ P) (hc : C ⊆ P)
    (hline : Nat.card V + CC (P ∪ Q) ≤ CC P + CC Q + 1)
    (he : CC (A ∪ Q) + CC C = CC (C ∪ Q) + CC A)
    {B : Finset (Sym2 V)} (hb : B ⊆ Q) {a b : V} (hx : CE a b Q) :
    CC (A ∪ B) + CC C = CC (C ∪ B) + CC A ∧
    (CE a b (A ∪ B) ↔ CE a b (C ∪ B)) := by
  by_cases h : Nat.card V + CC (A ∪ Q) = CC A + CC Q
  · have h₁ : CC ((∅ : Finset (Sym2 V)) ∪ Q) + CC A =
        CC (A ∪ Q) + CC (∅ : Finset (Sym2 V)) := by
      rw [empty_union,count_empty]
      omega
    have h₂ : CC ((∅ : Finset (Sym2 V)) ∪ Q) + CC C =
        CC (C ∪ Q) + CC (∅ : Finset (Sym2 V)) := by omega
    have h₃ := interface_count (empty_subset _) hb h₁
    have h₄ := interface_count (empty_subset _) hb h₂
    exact ⟨by omega, (interface_connection (empty_subset _) hb h₁ hx).symm.trans
      (interface_connection (empty_subset _) hb h₂ hx)⟩
  have h₀ := rank_union A Q
  have h₁ := rank_gain ha Q
  rw [union_comm Q A,union_comm Q P] at h₁
  have h₂ : CC (A ∪ Q) + CC P = CC (P ∪ Q) + CC A :=
    by omega
  have h₃ : CC (C ∪ Q) + CC P = CC (P ∪ Q) + CC C :=
    by omega
  have h₄ := interface_count ha hb h₂
  have h₅ := interface_count hc hb h₃
  exact ⟨by omega, (interface_connection ha hb h₂ hx).trans
    (interface_connection hc hb h₃ hx).symm⟩

lemma interface_binary {P Q : Finset (Sym2 V)}
    (hline : Nat.card V + CC (P ∪ Q) ≤ CC P + CC Q + 1)
    {A : Finset (Sym2 V)} (ha : A ⊆ P) :
    Nat.card V + CC (A ∪ Q) = CC A + CC Q ∨
    Nat.card V + CC (A ∪ Q) = CC A + CC Q + 1 := by
  have h₀ := rank_union A Q
  have h₁ := rank_gain ha Q
  rw [union_comm Q A,union_comm Q P] at h₁
  omega

/-- A single extra edge realizes both possible interactions, with the
same background edges present in either case. -/
lemma interface_switch {P Q : Finset (Sym2 V)}
    (hline : Nat.card V + CC (P ∪ Q) = CC P + CC Q + 1) :
    ∃ e ∈ P, ∃ I ⊆ P.erase e,
      Nat.card V + CC (I ∪ Q) = CC I + CC Q ∧
      Nat.card V + CC (insert e I ∪ Q) = CC (insert e I) + CC Q + 1 := by
  induction P using Finset.induction_on with
  | empty => rw [empty_union,count_empty] at hline; omega
  | @insert e P he ih =>
    rcases interface_binary hline.le (subset_insert e P) with h | h
    · exact ⟨e,mem_insert_self _ _,P,by rw [erase_insert he],h,hline⟩
    obtain ⟨g,hg,I,hi,h₀,h₁⟩ := ih h
    exact ⟨g,mem_insert_of_mem hg,I,hi.trans (erase_subset_erase _ (subset_insert _ _)),h₀,h₁⟩

lemma interface_change {P Q A B C D : Finset (Sym2 V)}
    (hline : Nat.card V + CC (P ∪ Q) ≤ CC P + CC Q + 1)
    (ha : A ⊆ P) (hb : B ⊆ P) (hc : C ⊆ P) (hd : D ⊆ P)
    (h₁ : CC (A ∪ Q) + CC C = CC (C ∪ Q) + CC A)
    (h₂ : CC (B ∪ Q) + CC D = CC (D ∪ Q) + CC B)
    {a b c d : V} (hx : CE a b Q) (hy : CE c d Q)
    (K : Finset (Sym2 V)) (U : Finset (Sym2 V) → Finset (Sym2 V))
    (hU : ∀ R ⊆ K, U R ⊆ Q)
    (q : ℝ) (hq : 0 < q) :
    let x := fun R => if CE a b R then (1:ℝ) else 0
    let y := fun R => if CE c d R then (1:ℝ) else 0
    let F (R S : Finset (Sym2 V)) :=
        q ^ (CC R + CC S) * (x R - x S) * (y R - y S)
    (0 ≤ ∑ R ∈ K.powerset, F (C ∪ U R) (D ∪ U (K \ R))) →
    0 ≤ ∑ R ∈ K.powerset, F (A ∪ U R) (B ∪ U (K \ R)) := by
  intro x y F h
  apply le_of_mul_le_mul_left _ (pow_pos hq (CC C + CC D))
  rw [mul_zero]
  refine le_trans (mul_nonneg (pow_nonneg hq.le (CC A + CC B)) h)
    (le_of_eq ?_)
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun R hr => ?_
  have hR := hU _ (mem_powerset.mp hr)
  have hS := hU (K \ R) sdiff_subset
  obtain ⟨h₃,ex⟩ := interface_same ha hc hline h₁ hR hx
  obtain ⟨h₄,fx⟩ := interface_same hb hd hline h₂ hS hx
  have ey := (interface_same ha hc hline h₁ hR hy).2
  have fy := (interface_same hb hd hline h₂ hS hy).2
  have he : CC A + CC B + (CC (C ∪ U R) + CC (D ∪ U (K \ R))) =
      CC C + CC D + (CC (A ∪ U R) + CC (B ∪ U (K \ R))) := by
    omega
  simp only [F,x,y,ex,ey,fx,fy,← mul_assoc,← pow_add,he]

end

section
variable {α : Type*} [DecidableEq α]

lemma transpose_sum (F : Finset α → Finset α → ℝ) (hf : ∀ A B, F A B = F B A)
    (Q C D : Finset α) :
    (∑ R ∈ Q.powerset, F (C ∪ R) (D ∪ (Q \ R))) =
      ∑ R ∈ Q.powerset, F (D ∪ R) (C ∪ (Q \ R)) := by
  refine sum_bij' (fun R _ => Q \ R) (fun R _ => Q \ R)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro R hr
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hr)]
  exact hf _ _

lemma both_colors (F : Finset α → Finset α → ℝ) (hf : ∀ A B, F A B = F B A)
    {e : α} {Q I : Finset α} (hn : e ∉ Q)
    (h₀ : 0 ≤ ∑ R ∈ Q.powerset, F (I ∪ R) (I ∪ (Q \ R)))
    (h₁ : 0 ≤ ∑ R ∈ Q.powerset, F (insert e I ∪ R) (insert e I ∪ (Q \ R)))
    (h : 0 ≤ ∑ R ∈ (insert e Q).powerset, F (I ∪ R) (I ∪ (insert e Q \ R))) :
    ∀ C D, (C = I ∨ C = insert e I) → (D = I ∨ D = insert e I) →
      0 ≤ ∑ R ∈ Q.powerset, F (C ∪ R) (D ∪ (Q \ R)) := by
  rw [color_insert hn (fun R B => F (I ∪ R) (I ∪ B))] at h
  have hiw (R : Finset α) : I ∪ insert e R = insert e I ∪ R := by rw [union_insert,insert_union]
  simp only [hiw] at h
  have ht := transpose_sum F hf Q I (insert e I)
  rw [ht] at h
  intro C D hc hd'
  rcases hc with rfl | rfl <;> rcases hd' with rfl | rfl
  · exact h₀
  · rw [ht]
    linarith
  · linarith
  · exact h₁

/-- All four fixed boundary conditions follow from smaller free sets.
The two asymmetric conditions coincide by swapping the colors. -/
lemma interface_representatives (F : Finset α → Finset α → ℝ) (hf : ∀ A B, F A B = F B A)
    {P Q : Finset α} (hd : Disjoint P Q) (hm : 2 ≤ P.card)
    (small : ∀ K : Finset α, K ⊂ P ∪ Q → ∀ I ⊆ (P ∪ Q) \ K,
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R)))
    {e : α} (he : e ∈ P) {I : Finset α} (hi : I ⊆ P.erase e) :
    ∀ C D, (C = I ∨ C = insert e I) → (D = I ∨ D = insert e I) →
      0 ≤ ∑ R ∈ Q.powerset, F (C ∪ R) (D ∪ (Q \ R)) := by
  have hn : e ∉ Q := fun h => Finset.disjoint_left.mp hd he h
  have hQ : Q ⊂ P ∪ Q := (Finset.ssubset_iff_of_subset subset_union_right).mpr
    ⟨e,mem_union_left _ he,hn⟩
  have hK : insert e Q ⊂ P ∪ Q := by
    refine (Finset.ssubset_iff_of_subset (insert_subset (mem_union_left _ he) subset_union_right)).mpr ?_
    have hne : (P.erase e).Nonempty := card_pos.mp (by rw [card_erase_of_mem he]; omega)
    obtain ⟨g,hg⟩ := hne
    obtain ⟨hge,hg'⟩ := mem_erase.mp hg
    exact ⟨g,mem_union_left _ hg',fun h =>
      Finset.disjoint_left.mp hd hg' ((mem_insert.mp h).resolve_left hge)⟩
  have hi' : I ⊆ (P ∪ Q) \ insert e Q := by
    intro g hg
    obtain ⟨hge,hg'⟩ := mem_erase.mp (hi hg)
    exact mem_sdiff.mpr ⟨mem_union_left _ hg',fun h =>
      Finset.disjoint_left.mp hd hg' ((mem_insert.mp h).resolve_left hge)⟩
  have hp : P ⊆ (P ∪ Q) \ Q := fun g hg => mem_sdiff.mpr
    ⟨mem_union_left _ hg,fun h => Finset.disjoint_left.mp hd hg h⟩
  have hi₀ := (hi.trans (erase_subset _ _)).trans hp
  have hi₁ := insert_subset (hp he) hi₀
  exact both_colors F hf hn (small _ hQ _ hi₀) (small _ hQ _ hi₁) (small _ hK I hi')

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

/-- Remove a piece of two or more edges when both queries are spanned
on the other side and the overlap of the two graphic spans has dimension
one. The removed piece can have arbitrarily large rank and nullity. -/
lemma interface_sign (q : ℝ) (hq : 0 < q) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card)
    (hline : Nat.card V + CC (P ∪ Q) = CC P + CC Q + 1)
    {a b c d : V} (hx : CE a b Q) (hy : CE c d Q) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    (∀ K : Finset (Sym2 V), K ⊂ P ∪ Q → ∀ I ⊆ (P ∪ Q) \ K,
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
    0 ≤ ∑ R ∈ (P ∪ Q).powerset, F R ((P ∪ Q) \ R) := by
  intro x y F small
  have hf (A B) : F A B = F B A := by
    unfold F
    rw [add_comm (CC A)]
    ring
  obtain ⟨e,he,I,hi,h₀,h₁⟩ := interface_switch hline
  have hc := interface_representatives F hf hd hm small he hi
  have represent {A} (h : A ⊆ P) :
      ∃ C ⊆ P, (C = I ∨ C = insert e I) ∧
        CC (A ∪ Q) + CC C = CC (C ∪ Q) + CC A := by
    have hu := hi.trans (erase_subset _ _)
    rcases interface_binary hline.le h with h | h
    · exact ⟨I,hu,Or.inl rfl,by omega⟩
    · exact ⟨insert e I,insert_subset he hu,Or.inr rfl,by omega⟩
  rw [separate_sum hd]
  refine sum_nonneg fun A hA => ?_
  have ha := mem_powerset.mp hA
  have hb : P \ A ⊆ P := sdiff_subset
  obtain ⟨C,hC,hc',h₂⟩ := represent ha
  obtain ⟨D,hD,hd',h₃⟩ := represent hb
  refine le_trans (interface_change hline.le ha hb hC hD h₂ h₃ hx hy Q id (fun _ h => h) q hq (hc C D hc' hd'))
    (le_of_eq (sum_congr rfl fun B hB => ?_))
  rw [color_compl hd ha (mem_powerset.mp hB)]
  rfl

lemma interface_case (q : ℝ) (hq : 0 < q) (H : Finset (Sym2 V)) (a b c d : V)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    ((∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < Nat.card V + CC H) →
      0 ≤ ∑ R ∈ H.powerset, F R (H \ R)) →
    (∀ K : Finset (Sym2 V), K ⊂ H → ∀ I ⊆ H \ K,
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
    0 ≤ ∑ R ∈ H.powerset, F R (H \ R) := by
  intro x y F core small
  by_cases h : ∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < Nat.card V + CC H
  · exact core h
  push Not at h
  obtain ⟨P,hP,hm,hx,hy,hc⟩ := h
  have hu : P ∪ (H \ P) = H := by rw [union_comm,sdiff_union_of_subset hP.1]
  have hd : Disjoint P (H \ P) := disjoint_sdiff_self_right
  have hline : Nat.card V + CC (P ∪ (H \ P)) =
      CC P + CC (H \ P) + 1 := by
    have := hs P hP (card_pos.mp (by omega))
    rw [hu]
    omega
  have hi := interface_sign q hq hd hm hline hx hy
  rw [hu] at hi
  exact hi small

lemma covered_count (I K : Finset (Sym2 V))
    (h : ∀ u v, s(u,v) ∈ K → CE u v I) :
    CC (I ∪ K) = CC I := by
  induction K using Finset.induction_on with
  | empty => rw [union_empty]
  | @insert e K _ ih =>
    induction e using Sym2.ind with
    | _ u v =>
      have hi := count_insert (I ∪ K) u v
      rw [if_pos (inc_conn subset_union_left (h u v (mem_insert_self _ _))),add_zero] at hi
      rw [union_insert,hi]
      exact ih fun a b ha => h a b (mem_insert_of_mem ha)

lemma covered_rank (Q I K : Finset (Sym2 V))
    (h : ∀ u v, s(u,v) ∈ K → CE u v (I ∪ Q)) :
    CC I ≤ CC (I ∪ K) + (Nat.card V - CC Q) := by
  have he := covered_count (I ∪ Q) K h
  have hc := count_anti (union_subset_union (subset_union_left (s₁ := I) (s₂ := Q)) (Subset.refl K))
  have hr := rank_union I Q
  omega

/-- If the entire interaction with a piece is seen by Q, then a free
edge outside the closure of I ∪ Q cannot change the interaction when
all other edges of that piece are fixed. -/
lemma lone_port {S T Q I : Finset (Sym2 V)} (hq : Q ⊆ T)
    (hi : I ⊆ S) {u v : V} (he : s(u,v) ∈ S)
    (hm : CC (Q ∪ S) + CC T =
          CC (T ∪ S) + CC Q)
    (hn : ¬ CE u v (I ∪ Q)) :
    CC (insert s(u,v) I ∪ T) + CC I =
    CC (I ∪ T) + CC (insert s(u,v) I) := by
  have h₀ := interface_count hq hi hm
  have h₁ := interface_count hq (insert_subset he hi) hm
  rw [union_comm Q I,union_comm T I] at h₀
  rw [union_comm Q,union_comm T,insert_union,insert_union] at h₁
  have h₂ := count_insert I u v
  have h₃ := count_insert (I ∪ Q) u v
  rw [if_neg (fun h => hn (inc_conn subset_union_left h))] at h₂
  rw [if_neg hn] at h₃
  rw [insert_union]
  omega

lemma lone_extend {T I K : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ K)
    (hk : K.card ≤ 1) (hm : CC (insert e I ∪ T) + CC I =
      CC (I ∪ T) + CC (insert e I))
    {A : Finset (Sym2 V)} (ha : A ⊆ K) :
    CC (I ∪ A ∪ T) + CC I =
    CC (I ∪ T) + CC (I ∪ A) := by
  have hK : K = {e} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr he) (by simpa)).symm
  have hA : A = ∅ ∨ A = {e} := by
    rw [hK] at ha
    by_cases h : e ∈ A
    · exact Or.inr (Subset.antisymm ha (singleton_subset_iff.mpr h))
    exact Or.inl (eq_empty_of_forall_notMem fun f hf => by
      have := mem_singleton.mp (ha hf)
      exact h (this ▸ hf))
  rcases hA with rfl | rfl
  · rw [union_empty]
  · rwa [union_singleton]

/-- Replace a fixed assignment in one piece by either a fixed assignment
common to both colors or one extra free edge. A common fixed background
in the rest of the graph is allowed throughout. -/
lemma port_local (q : ℝ) (hq : 0 < q)
    {E S T J K A B : Finset (Sym2 V)}
    (hs : S ⊆ E) (ht : T ⊆ E) (hd : Disjoint S T)
    (hj : J ⊆ T) (hk : K ⊆ T) (ha : A ⊆ S) (hb : B ⊆ S)
    (hline : Nat.card V + CC (S ∪ T) ≤ CC S + CC T + 1)
    {a b c d : V} (hx : CE a b T) (hy : CE c d T)
    {m : ℕ} (hm : K.card < m) (hh : K.card + 1 < m ∨
      CC (A ∪ T) + CC B = CC (B ∪ T) + CC A) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    (∀ L ⊆ E, L.card < m → ∀ M ⊆ E,
      0 ≤ ∑ R ∈ L.powerset, F (M ∪ R) (M ∪ (L \ R))) →
    0 ≤ ∑ R ∈ K.powerset, F (A ∪ (J ∪ R)) (B ∪ (J ∪ (K \ R))) := by
  intro x y F ih
  have hU (R : Finset (Sym2 V)) (hr : R ⊆ K) : J ∪ R ⊆ T := union_subset hj (hr.trans hk)
  by_cases h : CC (A ∪ T) + CC B =
      CC (B ∪ T) + CC A
  · have hi := ih K (hk.trans ht) hm (A ∪ J) (union_subset (ha.trans hs) (hj.trans ht))
    simp only [union_assoc] at hi
    exact interface_change hline ha hb ha ha rfl h.symm hx hy K (fun R => J ∪ R) hU q hq hi
  have h' := hh.resolve_right h
  have h₀ := interface_binary hline ha
  have h₁ := interface_binary hline hb
  have hl : Nat.card V + CC (S ∪ T) = CC S + CC T + 1 := by
    have hu := rank_union S T
    by_contra hn
    have hg : Nat.card V + CC (S ∪ T) = CC S + CC T := by omega
    have h₂ := modular_subset hg ha (Subset.refl T)
    have h₃ := modular_subset hg hb (Subset.refl T)
    omega
  obtain ⟨e,he,I,hi,he₀,he₁⟩ := interface_switch hl
  have hI := hi.trans (erase_subset _ _)
  have heK : e ∉ K := fun hmem => Finset.disjoint_left.mp hd he (hk hmem)
  have hf (C D) : F C D = F D C := by
    unfold F
    rw [add_comm (CC C)]
    ring
  have hJ : I ∪ J ⊆ E := union_subset (hI.trans hs) (hj.trans ht)
  have hc := both_colors F hf heK (ih K (hk.trans ht) hm (I ∪ J) hJ)
    (ih K (hk.trans ht) hm _ (insert_subset (hs he) hJ))
    (ih _ (insert_subset (hs he) (hk.trans ht)) (by rw [card_insert_of_notMem heK]; omega) _ hJ)
  have rep {D : Finset (Sym2 V)} (hD : D ⊆ S) :
      ∃ C ⊆ S, (C ∪ J = I ∪ J ∨ C ∪ J = insert e (I ∪ J)) ∧
        CC (D ∪ T) + CC C = CC (C ∪ T) + CC D := by
    rcases interface_binary hline hD with ht | ht
    · exact ⟨I,hI,Or.inl rfl,by omega⟩
    · exact ⟨insert e I,insert_subset he hI,Or.inr (insert_union _ _ _),by omega⟩
  obtain ⟨C,hC,hc',h₂⟩ := rep ha
  obtain ⟨D,hD,hd',h₃⟩ := rep hb
  have hi := hc _ _ hc' hd'
  simp only [union_assoc] at hi
  exact interface_change hline ha hb hC hD h₂ h₃ hx hy K (fun R => J ∪ R) hU q hq hi

/-- Eliminate pieces successively until the free edges are spanned by
a support Q together with the common edges. The support may include
auxiliary edges. The pieces need not be disjoint or given in advance. -/
lemma outside_rank (q : ℝ) (hq : 0 < q)
    (E Q : Finset (Sym2 V)) {a b c d : V}
    (hx : CE a b Q) (hy : CE c d Q)
    (hattach : ∀ u v, s(u,v) ∈ E → ¬ CE u v Q →
      ∃ S ⊆ E, s(u,v) ∈ S ∧ Q ⊆ E \ S ∧
        Nat.card V + CC (S ∪ (E \ S)) ≤
          CC S + CC (E \ S) + 1 ∧
        CC (Q ∪ S) + CC (E \ S) =
          CC ((E \ S) ∪ S) + CC Q) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F (A D : Finset (Sym2 V)) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
    (∀ K ⊆ E, ∀ I ⊆ E,
      CC I ≤ CC (I ∪ K) + (Nat.card V - CC Q) →
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
    ∀ K ⊆ E, ∀ I ⊆ E,
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R)) := by
  intro x y F base
  suffices all : ∀ m : ℕ, ∀ K ⊆ E, K.card = m → ∀ I ⊆ E,
      0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R)) from
    fun K h => all K.card K h rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K hk hkm I hi
    by_cases h : ∀ u v, s(u,v) ∈ K → CE u v (I ∪ Q)
    · exact base K hk I hi (covered_rank Q I K h)
    push Not at h
    obtain ⟨u,v,hf,hn⟩ := h
    obtain ⟨S,hs,hf',ht,hl,heq⟩ :=
      hattach u v (hk hf) (fun h => hn (inc_conn subset_union_right h))
    let P := K ∩ S
    let L := K \ S
    let M := I ∩ S
    let J := I \ S
    have hP : P ⊆ S := inter_subset_right
    have hM : M ⊆ S := inter_subset_right
    have hL : L ⊆ E \ S := sdiff_subset_sdiff hk (Subset.refl _)
    have hJ : J ⊆ E \ S := sdiff_subset_sdiff hi (Subset.refl _)
    have hpd : Disjoint P L := Disjoint.mono_left hP disjoint_sdiff_self_right
    have hp : P ∪ L = K := by ext; simp [P,L]; tauto
    have hI : M ∪ J = I := by ext; simp [M,J]; tauto
    have hpm : P.card + L.card = m := by rw [← card_union_of_disjoint hpd,hp,hkm]
    have hpf : s(u,v) ∈ P := mem_inter.mpr ⟨hf,hf'⟩
    have hpc : 0 < P.card := card_pos.mpr ⟨_,hpf⟩
    rw [← hp, separate_sum hpd]
    refine sum_nonneg fun A hA => ?_
    have ha := mem_powerset.mp hA
    have h₀ : M ∪ A ⊆ S := union_subset hM (ha.trans hP)
    have h₁ : M ∪ (P \ A) ⊆ S := union_subset hM (sdiff_subset.trans hP)
    have hh : L.card + 1 < m ∨
        CC (M ∪ A ∪ (E \ S)) + CC (M ∪ (P \ A)) =
          CC (M ∪ (P \ A) ∪ (E \ S)) + CC (M ∪ A) := by
      by_cases hw : 1 < P.card
      · exact Or.inl (by omega)
      have h₂ := lone_port ht hM hf' heq
        (fun h => hn (inc_conn (union_subset_union inter_subset_left (Subset.refl Q)) h))
      have h₃ := lone_extend hpf (le_of_not_gt hw) h₂ ha
      have h₄ := lone_extend hpf (le_of_not_gt hw) h₂ (sdiff_subset (s := P) (t := A))
      exact Or.inr (by omega)
    have hsum := port_local q hq hs sdiff_subset disjoint_sdiff_self_right hJ hL h₀ h₁ hl
        (inc_conn ht hx) (inc_conn ht hy) (by omega : L.card < m) hh
        (fun L' hL' hlt => ih _ hlt L' hL' rfl)
    refine le_trans hsum (le_of_eq (sum_congr rfl fun B hB => ?_))
    rw [color_compl hpd ha (mem_powerset.mp hB),← hI,union_union_union_comm M J A B,
      union_union_union_comm M J (P \ A) (L \ B)]

end

section
variable {α : Type*} [DecidableEq α]

/-- A finite form of the sign argument for gases of disjoint sets with
nonpositive activities. No power-series convergence is needed. -/
lemma gas_inequality (F : Finset α → ℝ) (hF : ∀ S, 0 < F S)
    (gas : ∀ a, ∃ c : Finset α → ℝ, (∀ W, a ∈ W → 0 ≤ c W) ∧
      ∀ S, a ∈ S → F (S.erase a) - F S =
        ∑ W ∈ S.powerset with a ∈ W, c W * F (S \ W)) :
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, F T * F (S \ W) ≤ F S * F (T \ W) := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro S hS W hW
    induction W using Finset.induction_on with
    | empty => rw [sdiff_empty,sdiff_empty,mul_comm]
    | @insert a W ha _ =>
      have has := hW (mem_insert_self _ _)
      have hat := hS has
      obtain ⟨c,hc,he⟩ := gas a
      have h₀ : (F (S.erase a) - F S) * F (T.erase a) ≤
          (F (T.erase a) - F T) * F (S.erase a) := by
        rw [he S has,he T hat,sum_mul,sum_mul]
        have hsub : (S.powerset.filter fun R => a ∈ R) ⊆
            (T.powerset.filter fun R => a ∈ R) := by
          intro R hr
          exact mem_filter.mpr ⟨mem_powerset.mpr
            ((mem_powerset.mp (mem_filter.mp hr).1).trans hS),(mem_filter.mp hr).2⟩
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
          (f := fun R => c R * F (T \ R) * F (S.erase a))
          (fun R hr _ => mul_nonneg (mul_nonneg (hc _ (mem_filter.mp hr).2)
            (hF _).le) (hF _).le))
        refine sum_le_sum fun R hr => ?_
        obtain ⟨hR,har⟩ := mem_filter.mp hr
        have h := ih _ (erase_ssubset hat) _ (erase_subset_erase a hS) _
          (erase_subset_erase a (mem_powerset.mp hR))
        have hdiff (U : Finset α) : U.erase a \ R.erase a = U \ R := by
          ext x
          simp only [mem_sdiff,mem_erase]
          grind
        rw [hdiff,hdiff] at h
        rw [mul_assoc,mul_assoc,mul_comm (F (S \ R)),mul_comm (F (T \ R))]
        exact mul_le_mul_of_nonneg_left h (hc R har)
      have h₁ : F T * F (S.erase a) ≤ F S * F (T.erase a) := by linarith
      have h₂ : W ⊆ S.erase a := fun x hx => mem_erase.mpr
        ⟨fun he => ha (he ▸ hx),hW (mem_insert_of_mem hx)⟩
      have h₃ := ih _ (erase_ssubset hat) _ (erase_subset_erase a hS) W h₂
      have hdiff (U : Finset α) : U \ insert a W = U.erase a \ W := by
        ext x
        simp only [mem_sdiff,mem_erase,mem_insert]
        tauto
      rw [hdiff,hdiff]
      apply le_of_mul_le_mul_right _ (hF (T.erase a))
      calc
        _ = F T * (F (T.erase a) * F (S.erase a \ W)) := by ring
        _ ≤ F T * (F (S.erase a) * F (T.erase a \ W)) :=
          mul_le_mul_of_nonneg_left h₃ (hF _).le
        _ = F T * F (S.erase a) * F (T.erase a \ W) := by ring
        _ ≤ F S * F (T.erase a) * F (T.erase a \ W) :=
          mul_le_mul_of_nonneg_right h₁ (hF _).le
        _ = _ := by ring

lemma gas_convolution (F M : Finset α → ℝ) (hF : ∀ S, 0 < F S)
    (hs : ∀ S, F S = ∑ W ∈ S.powerset, M W)
    (hc : ∀ a, ∃ C : Finset α → ℝ, (∀ W, a ∈ W → C W ≤ 0) ∧
      ∀ W, a ∈ W → M W = ∑ T ∈ W.powerset with a ∈ T, C T * M (W \ T)) :
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, F T * F (S \ W) ≤ F S * F (T \ W) := by
  apply gas_inequality F hF
  intro a
  obtain ⟨C,hC,h⟩ := hc a
  refine ⟨fun T => - C T,fun W hw => neg_nonneg.mpr (hC W hw),?_⟩
  intro S _
  have h₀ : F S - F (S.erase a) = ∑ W ∈ S.powerset with a ∈ W, M W := by
    have e : (S.erase a).powerset = S.powerset.filter fun W => a ∉ W := by
      ext W
      simp only [mem_powerset,mem_filter,subset_erase]
    rw [hs,hs,e,sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not S.powerset (fun W => a ∈ W) M).symm
  have h₁ : ∀ W ∈ S.powerset.filter (fun W => a ∈ W),
      M W = ∑ T ∈ S.powerset with a ∈ T, if T ⊆ W then C T * M (W \ T) else 0 := by
    intro W hw
    obtain ⟨hs',ha⟩ := mem_filter.mp hw
    rw [h W ha,← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨fun ht => ⟨⟨ht.1.trans (mem_powerset.mp hs'),ht.2⟩,ht.1⟩,
      fun ht => ⟨ht.2,ht.1.2⟩⟩
  rw [← neg_sub,h₀,sum_congr rfl h₁,sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨hT,ha⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp hT
  rw [← sum_filter,neg_mul,hs,mul_sum]
  congr 1
  refine sum_bij' (fun W _ => W \ T) (fun U _ => U ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro W hw
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp
      (mem_filter.mp (mem_filter.mp hw).1).1) (Subset.refl T))
  · intro U hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset ((mem_powerset.mp hu).trans sdiff_subset) hts),
      mem_union_right _ ha⟩,subset_union_right⟩
  · intro W hw
    exact sdiff_union_of_subset (mem_filter.mp hw).2
  · intro U hu
    have he := mem_powerset.mp hu
    ext x
    have h' := @he x
    simp only [mem_union,mem_sdiff] at h' ⊢
    tauto
  · exact fun _ _ => rfl

lemma edge_sum_insert (E : Finset α) (z : α → ℝ) (F : Finset α → ℝ)
    {e : α} (he : e ∉ E) :
    (∑ A ∈ (insert e E).powerset, F A * ∏ a ∈ A, z a) =
      (∑ A ∈ E.powerset, F A * ∏ a ∈ A, z a) +
      z e * ∑ A ∈ E.powerset, F (insert e A) * ∏ a ∈ A, z a := by
  rw [sum_powerset_insert he,mul_sum]
  congr 1
  refine sum_congr rfl fun A ha => ?_
  rw [prod_insert (fun h => he (mem_powerset.mp ha h))]
  ring

lemma inflate_sum (E : Finset α) (z : α → ℝ) (F : Finset α → ℝ) :
    (∑ D ∈ E.powerset, (∑ A ∈ D.powerset, F A * ∏ e ∈ A, (1 + z e)) * ∏ e ∈ D, z e) =
      (∏ e ∈ E, (1 + z e)) * ∑ A ∈ E.powerset, F A * ∏ e ∈ A, z e := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp
  | @insert e E he ih =>
    rw [edge_sum_insert E z (fun D => ∑ A ∈ D.powerset, F A * ∏ i ∈ A, (1 + z i)) he,
      edge_sum_insert E z F he,prod_insert he,ih]
    have h : (∑ D ∈ E.powerset,
          (∑ A ∈ (insert e D).powerset, F A * ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i) =
        (∏ i ∈ E, (1 + z i)) * ∑ A ∈ E.powerset,
          (F A + (1 + z e) * F (insert e A)) * ∏ i ∈ A, z i := by
      rw [← ih]
      refine sum_congr rfl fun D hd => ?_
      rw [edge_sum_insert D (fun i => 1 + z i) F (e := e) (fun h => he (mem_powerset.mp hd h)),
        mul_sum,← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun A _ => ?_
      ring
    rw [h]
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    ring

end

section
variable {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]

/-- The alternating sign at cluster weight q-1 follows by deletion and
contraction. We allow a fixed background and a shift in the exponent. -/
lemma tutte_signed (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (k : ℕ) (hk : k ≤ CC (I ∪ E.image f)) :
    0 ≤ (-1:ℝ) ^ (CC (I ∪ E.image f) - k) *
      ∑ A ∈ E.powerset, (q-1) ^ (CC (I ∪ A.image f) - k) *
        ∏ e ∈ A, (1 + z e) := by
  induction E using Finset.induction_on generalizing I with
  | empty =>
    simp only [image_empty,union_empty,powerset_empty,sum_singleton,prod_empty,mul_one,← mul_pow]
    exact pow_nonneg (by linarith) _
  | @insert e E he ih =>
    let J := insert (f e) I
    have hJ (A : Finset α) : I ∪ (insert e A).image f = J ∪ A.image f := by
      rw [image_insert,union_insert]
      exact (insert_union _ _ _).symm
    rw [hJ] at hk
    rw [hJ,edge_sum_insert E (fun i => 1 + z i)
      (fun A => (q-1) ^ (CC (I ∪ A.image f) - k)) he]
    simp only [hJ]
    have hz' : ∀ i ∈ E, 0 ≤ z i := fun i hi => hz i (mem_insert_of_mem hi)
    have hze := hz e (mem_insert_self _ _)
    have hi := ih hz' J hk
    obtain ⟨a,b,heq⟩ : ∃ a b, f e = s(a,b) := by
      induction f e using Sym2.ind with
      | _ a b => exact ⟨a,b,rfl⟩
    have hc (A : Finset α) :
        CC (J ∪ A.image f) +
          (if CE a b (I ∪ A.image f) then 0 else 1) =
            CC (I ∪ A.image f) := by
      rw [show J = insert s(a,b) I by rw [← heq],insert_union]
      exact count_insert _ _ _
    by_cases h : CE a b (I ∪ E.image f)
    · have h' := hc E
      rw [if_pos h,add_zero] at h'
      have hi' := ih hz' I (by omega)
      rw [← h'] at hi'
      rw [mul_add,mul_left_comm _ (1 + z e)]
      exact add_nonneg hi' (mul_nonneg (by linarith) hi)
    have hg : (∑ A ∈ E.powerset, (q-1) ^ (CC (I ∪ A.image f) - k) *
        ∏ i ∈ A, (1 + z i)) =
        (q-1) * ∑ A ∈ E.powerset, (q-1) ^ (CC (J ∪ A.image f) - k) *
        ∏ i ∈ A, (1 + z i) := by
      rw [mul_sum]
      refine sum_congr rfl fun A ha => ?_
      have hs := image_subset_image (f := f) (mem_powerset.mp ha)
      have hh := hc A
      rw [if_neg (fun hi => h (inc_conn (union_subset_union (Subset.refl I) hs) hi))] at hh
      have hb := count_anti (union_subset_union (Subset.refl J) hs)
      rw [show CC (I ∪ A.image f) - k =
        CC (J ∪ A.image f) - k + 1 by omega,pow_succ]
      ring
    rw [hg,← add_mul,mul_left_comm]
    exact mul_nonneg (by linarith) hi

end

section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Finite W]

/-- Expand q for each component contained entirely in S as 1 + (q-1).
The selected components are determined by their union. -/
lemma class_expansion (p : V → W) (hp : Function.Surjective p) (S : Finset V) (q : ℝ) :
    q ^ (Nat.card W - (Sᶜ.image p).card) =
      ∑ T ∈ S.powerset with (∀ x y, p x = p y → (x ∈ T ↔ y ∈ T)),
        (q-1) ^ (T.image p).card := by
  let : Fintype W := Fintype.ofFinite W
  let K := (Sᶜ.image p)ᶜ
  have hc : Nat.card W - (Sᶜ.image p).card = K.card := by rw [Nat.card_eq_fintype_card]; exact (card_compl _).symm
  have he : q ^ K.card = ∑ T ∈ K.powerset, (q-1) ^ T.card := by
    simpa only [prod_const,show (1:ℝ) + (q-1) = q by ring] using
      (prod_one_add (f := fun _ => q-1) K)
  rw [hc,he]
  let L := fun T : Finset W => univ.filter (fun x => p x ∈ T)
  have hi (T : Finset W) : (L T).image p = T := by
    ext x
    obtain ⟨y,rfl⟩ := hp x
    constructor
    · intro hy
      obtain ⟨a,ha,he⟩ := mem_image.mp hy
      exact he ▸ (mem_filter.mp ha).2
    · intro hy
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  refine sum_bij' (fun T _ => L T) (fun T _ => T.image p) ?_ ?_ (fun _ _ => hi _) ?_ ?_
  · intro T ht
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro x hx
      have hk : p x ∈ K := mem_powerset.mp ht (mem_filter.mp hx).2
      by_contra hn
      exact mem_compl.mp hk (mem_image_of_mem p (mem_compl.mpr hn))
    · intro x y heq
      simp only [L,mem_filter,heq,mem_univ]
  · intro T ht
    obtain ⟨hT,hs⟩ := mem_filter.mp ht
    refine mem_powerset.mpr fun x hx => mem_compl.mpr ?_
    intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,hzy⟩ := mem_image.mp h
    exact mem_compl.mp hz (mem_powerset.mp hT ((hs z y hzy).mpr hy))
  · intro T ht
    ext x
    simp only [L,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨y,hy,heq⟩ := mem_image.mp h
      exact ((mem_filter.mp ht).2 y x heq).mp hy
    · exact mem_image_of_mem _
  · intros
    rw [hi]

end

section
variable {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
lemma counted_quotient {β γ : Type*} (p : V → β) (g : V → γ)
    (S : Finset V) (h : ∀ x ∈ S, ∀ y ∈ S, p x = p y ↔ g x = g y) :
    (S.image p).card = (S.image g).card := by
  have hp : ∀ b ∈ S.image p, ∃ x ∈ S, p x = b := fun _ hb => mem_image.mp hb
  have hg : ∀ c ∈ S.image g, ∃ x ∈ S, g x = c := fun _ hc => mem_image.mp hc
  choose i hi he using hp
  choose j hj hf using hg
  refine card_bij' (fun b hb => g (i b hb)) (fun c hc => p (j c hc))
    (fun b hb => mem_image_of_mem _ (hi b hb))
    (fun c hc => mem_image_of_mem _ (hj c hc)) ?_ ?_
  · intro b hb
    exact ((h _ (hj _ _) _ (hi b hb)).mpr (hf _ _)).trans (he b hb)
  · intro c hc
    exact ((h _ (hi _ _) _ (hj c hc)).mp (he _ _)).trans (hf c hc)

omit [DecidableEq V] [Fintype V] in
lemma isolated_mark {A : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    {x y : V} (hx : x ∉ S) (h : CE x y A) : x = y := by
  have hh : (x = x) = (y = x) := walk_const (fun t => t = x) (by
    intro u v huv
    obtain ⟨hu,hv⟩ := ha _ _ huv
    exact propext (by grind)) h
  exact (hh.mp rfl).symm

lemma isolated_count {A : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S) :
    (S.image (spanningGraph A).connectedComponentMk).card + Sᶜ.card = CC A := by
  let p := (spanningGraph A).connectedComponentMk
  have hi : Set.InjOn p (↑(Sᶜ) : Set V) := by
    intro x hx y _ hxy
    exact isolated_mark ha (mem_compl.mp hx) (SimpleGraph.ConnectedComponent.exact hxy)
  have hd : Disjoint (S.image p) (Sᶜ.image p) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hz
    have := isolated_mark ha (mem_compl.mp hx) (SimpleGraph.ConnectedComponent.exact hyx.symm)
    exact mem_compl.mp hx (this ▸ hy)
  have hU : (univ.image p).card = CC A := by
    let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
    rw [image_univ_of_surjective (components_onto A),card_univ]
    exact (Nat.card_eq_fintype_card).symm
  have hu : S ∪ Sᶜ = univ := by ext x; simp
  rw [← hU,← hu,image_union,card_union_of_disjoint hd,card_image_of_injOn hi]

omit [Fintype V] in
lemma side_reach {A B : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∉ S ∧ y ∉ S)
    {x y : V} (hx : x ∈ S) (h : CE x y (A ∪ B)) :
    y ∈ S ∧ CE x y A := by
  let p := (spanningGraph A).connectedComponentMk
  let g := fun t => if t ∈ S then some (p t) else none
  have he : g x = g y := walk_const g (by
    intro u v huv
    rcases mem_union.mp huv with h' | h'
    · obtain ⟨hu,hv⟩ := ha _ _ h'
      simp only [g,if_pos hu,if_pos hv]
      exact congrArg some (SimpleGraph.ConnectedComponent.sound (mem_conn h'))
    · obtain ⟨hu,hv⟩ := hb _ _ h'
      simp only [g,if_neg hu,if_neg hv]) h
  by_cases hy : y ∈ S
  · simp only [g,if_pos hx,if_pos hy,Option.some.injEq] at he
    exact ⟨hy, SimpleGraph.ConnectedComponent.exact he⟩
  · simp only [g,if_pos hx,if_neg hy,reduceCtorEq] at he

omit [DecidableEq α] in
lemma local_endpoints (f : α → Sym2 V) {A E : Finset α} {S : Finset V}
    (h : A ⊆ E.filter (fun i => ∀ x ∈ f i, x ∈ S)) :
    ∀ x y, s(x,y) ∈ A.image f → x ∈ S ∧ y ∈ S := by
  intro x y he
  obtain ⟨i,hi,heq⟩ := mem_image.mp he
  have hc := (mem_filter.mp (h hi)).2
  rw [heq] at hc
  exact ⟨hc x (by simp),hc y (by simp)⟩

omit [DecidableEq α] in
lemma localized_disjoint (f : α → Sym2 V) (E : Finset α)
    {S T : Finset V} (hd : Disjoint S T) :
    Disjoint (E.filter fun i => ∀ x ∈ f i, x ∈ S) (E.filter fun i => ∀ x ∈ f i, x ∈ T) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨x,hx⟩ : ∃ x, x ∈ f i := by
    induction f i using Sym2.ind with
    | _ a b => exact ⟨a,by simp⟩
  exact Finset.disjoint_left.mp hd ((mem_filter.mp hi).2 x hx) ((mem_filter.mp hj).2 x hx)

lemma shore_count {A B : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∉ S ∧ y ∉ S) :
    (S.image (spanningGraph (A ∪ B)).connectedComponentMk).card =
      CC A - Sᶜ.card := by
  have he : (S.image (spanningGraph (A ∪ B)).connectedComponentMk).card =
      (S.image (spanningGraph A).connectedComponentMk).card := by
    apply counted_quotient
    intro x hx y _
    rw [SimpleGraph.ConnectedComponent.eq,SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => (side_reach ha hb hx h).2, inc_conn subset_union_left⟩
  rw [he,← isolated_count ha]
  omega

lemma disjoint_count {S T : Finset V} (hd : Disjoint S T)
    {A B : Finset (Sym2 V)}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∈ T ∧ y ∈ T) :
    CC (A ∪ B) - (S ∪ T)ᶜ.card =
      CC A - Sᶜ.card + (CC B - Tᶜ.card) := by
  have ha' (x y) (h : s(x,y) ∈ A) : x ∉ T ∧ y ∉ T :=
    ⟨fun g => Finset.disjoint_left.mp hd (ha _ _ h).1 g,fun g => Finset.disjoint_left.mp hd (ha _ _ h).2 g⟩
  have hb' (x y) (h : s(x,y) ∈ B) : x ∉ S ∧ y ∉ S :=
    ⟨fun g => Finset.disjoint_left.mp hd g (hb _ _ h).1,fun g => Finset.disjoint_left.mp hd g (hb _ _ h).2⟩
  have hc : ∀ x y, s(x,y) ∈ A ∪ B → x ∈ S ∪ T ∧ y ∈ S ∪ T := by
    intro x y h
    rcases mem_union.mp h with h | h
    · exact ⟨mem_union_left _ (ha _ _ h).1,mem_union_left _ (ha _ _ h).2⟩
    · exact ⟨mem_union_right _ (hb _ _ h).1,mem_union_right _ (hb _ _ h).2⟩
  let p := (spanningGraph (A ∪ B)).connectedComponentMk
  have himg : Disjoint (S.image p) (T.image p) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,hyx⟩ := mem_image.mp h'
    exact Finset.disjoint_left.mp hd
      (side_reach ha hb' hx (SimpleGraph.ConnectedComponent.exact hyx.symm)).1 hy
  have h₀ := isolated_count hc
  rw [image_union,card_union_of_disjoint himg] at h₀
  have h₁ := shore_count hb ha'
  rw [union_comm B A] at h₁
  rw [← h₀,← shore_count ha hb',← h₁,Nat.add_sub_cancel]

lemma cut_localize (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (S : Finset V) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    (E.powerset.filter fun A => ∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)) =
      (L S ∪ L Sᶜ).powerset := by
  intro p
  rw [hl,hl]
  ext A
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨ha,h⟩ i hi
    have hc (x y) (hx : x ∈ f i) (hy : y ∈ f i) : x ∈ S ↔ y ∈ S := by
      have hh : CE x y (A.image f) := by
        have hmem := mem_image_of_mem f hi
        generalize f i = e at hmem hx hy
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.mem_iff] at hx hy
          rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
          · exact SimpleGraph.Reachable.rfl
          · exact mem_conn hmem
          · exact SimpleGraph.Reachable.symm (mem_conn hmem)
          · exact SimpleGraph.Reachable.rfl
      exact h x y (SimpleGraph.ConnectedComponent.sound hh)
    by_cases hw : ∀ x ∈ f i, x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨ha hi,hw⟩)
    push Not at hw
    obtain ⟨x,hx,hn⟩ := hw
    exact mem_union_right _ (mem_filter.mpr ⟨ha hi,fun y hy =>
      mem_compl.mpr (fun hm => hn ((hc x y hx hy).mpr hm))⟩)
  · intro ha
    refine ⟨ha.trans (union_subset (filter_subset _ _) (filter_subset _ _)),?_⟩
    intro x y heq
    apply Iff.of_eq
    refine walk_const (A := A.image f) (fun u => u ∈ S) ?_
      (SimpleGraph.ConnectedComponent.exact heq)
    intro u v huv
    obtain ⟨i,hi,he⟩ := mem_image.mp huv
    rcases mem_union.mp (ha hi) with h | h <;> have hh := (mem_filter.mp h).2 <;> rw [he] at hh
    · exact propext ⟨fun _ => hh v (by simp),fun _ => hh u (by simp)⟩
    · have h₀ := mem_compl.mp (hh u (by simp))
      have h₁ := mem_compl.mp (hh v (by simp))
      exact propext (iff_of_false h₀ h₁)

lemma cut_sum (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (S : Finset V) (t : ℝ) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    (∑ A ∈ E.powerset with (∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)),
      t ^ (S.image (p A)).card * ∏ i ∈ A, z i) =
    (∏ i ∈ L Sᶜ, (1 + z i)) * ∑ A ∈ (L S).powerset,
      t ^ (CC (A.image f) - Sᶜ.card) * ∏ i ∈ A, z i := by
  intro p
  have hd : Disjoint (L S) (L Sᶜ) := by
    rw [hl,hl]
    exact localized_disjoint f E (Finset.disjoint_left.mpr fun _ h h' => mem_compl.mp h' h)
  have he := cut_localize f E L hl S
  dsimp only at he
  unfold p
  rw [he,separate_sum hd,prod_one_add,mul_comm,sum_mul_sum]
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  have h₀ := mem_powerset.mp ha
  have h₁ := mem_powerset.mp hb
  have hd' := Disjoint.mono h₀ h₁ hd
  rw [hl] at h₀ h₁
  have h₂ := local_endpoints f h₀
  have h₃ := local_endpoints f h₁
  have h₄ := shore_count (B := B.image f) h₂ (fun x y h =>
      ⟨mem_compl.mp (h₃ x y h).1,mem_compl.mp (h₃ x y h).2⟩)
  rw [image_union,h₄,prod_union hd',mul_assoc]

omit [DecidableEq α] in
lemma gas_scaling (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (hz : ∀ i ∈ E, 0 ≤ z i)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S)) :
    ∃ d : Finset V → ℝ, (∀ S, 0 ≤ d S) ∧
      (∀ S T, Disjoint S T → d (S ∪ T) = d S * d T) ∧
      ∀ S, (∏ i ∈ L Sᶜ, (1 + z i)) =
        (∏ i ∈ E, (1 + z i)) * d S * ∏ i ∈ L S, (1 + z i) := by
  have hedge : ∀ i, ∃ u v, f i = s(u,v) := by
    intro i
    induction f i using Sym2.ind with
    | _ u v => exact ⟨u,v,rfl⟩
  choose u v huv using hedge
  let g (S : Finset V) (i : α) (t : V) := if t ∈ S then (1 + z i)⁻¹ else (1 : ℝ)
  let d (S : Finset V) := ∏ i ∈ E, g S i (u i) * g S i (v i)
  refine ⟨d,?_,?_,?_⟩
  · intro S
    refine prod_nonneg fun i hi => ?_
    have h (a : V) : 0 ≤ g S i a := by
      unfold g
      split
      · exact inv_nonneg.mpr (add_nonneg zero_le_one (hz i hi))
      · exact zero_le_one
    exact mul_nonneg (h _) (h _)
  · intro S T hd
    unfold d
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h (x : V) : g (S ∪ T) i x = g S i x * g T i x := by
      by_cases h : x ∈ S
      · have ht : x ∉ T := fun h' => Finset.disjoint_left.mp hd h h'
        simp [g,h,ht]
      · simp [g,h]
    rw [h,h]
    ring
  · intro S
    unfold d
    rw [hl,hl,prod_filter,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h : 1 + z i ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (hz i hi)).ne'
    have hlocal (T : Finset V) : (∀ x ∈ f i, x ∈ T) ↔ (u i ∈ T ∧ v i ∈ T) := by
      rw [huv]
      simp only [Sym2.mem_iff]
      constructor
      · exact fun g => ⟨g _ (Or.inl rfl),g _ (Or.inr rfl)⟩
      · rintro ⟨ha,hb⟩ x (rfl|rfl) <;> assumption
    simp only [hlocal]
    by_cases hu : u i ∈ S <;> by_cases hv : v i ∈ S <;>
      simp [g,hu,hv,h]

lemma gas_signs (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (d : Finset V → ℝ) (hd : ∀ S, 0 ≤ d S)
    (hm : ∀ S T, Disjoint S T → d (S ∪ T) = d S * d T) :
    let w := fun (S : Finset V) (D : Finset α) =>
      d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
        ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
    (∀ S T, Disjoint S T → ∀ D ⊆ L S, ∀ J ⊆ L T,
      w (S ∪ T) (D ∪ J) = w S D * w T J) ∧
    ∀ a, ∀ S, a ∈ S → ∀ D ⊆ L S, (∀ y ∈ S, CE a y (D.image f)) → w S D ≤ 0 := by
  intro w
  constructor
  · intro S T hst D hD J hJ
    rw [hl] at hD hJ
    have hj := Disjoint.mono hD hJ (localized_disjoint f E hst)
    have h₀ :
        (∑ A ∈ (D ∪ J).powerset, (q-1) ^ (CC (A.image f) - (S ∪ T)ᶜ.card) *
            ∏ i ∈ A, (1 + z i)) =
          (∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
            ∏ i ∈ A, (1 + z i)) *
          ∑ A ∈ J.powerset, (q-1) ^ (CC (A.image f) - Tᶜ.card) *
            ∏ i ∈ A, (1 + z i) := by
      rw [separate_sum hj,sum_mul_sum]
      refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
      have hs := (mem_powerset.mp ha).trans hD
      have ht := (mem_powerset.mp hb).trans hJ
      rw [image_union,disjoint_count hst (local_endpoints f hs) (local_endpoints f ht),
        pow_add,prod_union (Disjoint.mono (mem_powerset.mp ha) (mem_powerset.mp hb) hj)]
      ring
    unfold w
    rw [h₀,hm _ _ hst,prod_union hj]
    ring
  · intro a S ha D hD hc
    rw [hl] at hD
    have hde : D ⊆ E := hD.trans (filter_subset _ _)
    let p := (spanningGraph (D.image f)).connectedComponentMk
    have he : S.image p = {p a} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_image_of_mem _ ha))
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Reachable.symm (hc x hx)))
    have hcnt := isolated_count (local_endpoints f hD)
    rw [he,card_singleton] at hcnt
    have hi := tutte_signed f D z q hq hq' (fun i h => hz i (hde h)) ∅ Sᶜ.card (by
      rw [empty_union]; omega)
    simp only [empty_union,show CC (D.image f) - Sᶜ.card = 1 by omega,
      pow_one,neg_one_mul,neg_nonneg] at hi
    exact mul_nonpos_of_nonneg_of_nonpos (hd S)
      (mul_nonpos_of_nonpos_of_nonneg hi (prod_nonneg fun i h => hz i (hde h)))

lemma gas_expansion (f : α → Sym2 V) (E : Finset α) (z : α → ℝ) (q : ℝ)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (d : Finset V → ℝ)
    (hd : ∀ S, (∏ i ∈ L Sᶜ, (1 + z i)) =
        (∏ i ∈ E, (1 + z i)) * d S * ∏ i ∈ L S, (1 + z i)) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    let w := fun (S : Finset V) (D : Finset α) =>
      d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
        ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
    ∀ U, Z U = (∏ i ∈ E, (1 + z i)) *
      ∑ S ∈ U.powerset, ∑ D ∈ (L S).powerset, w S D := by
  intro p Z w U
  have he (A : Finset α) : q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) =
      ∑ S ∈ U.powerset with (∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)),
        (q-1) ^ (S.image (p A)).card :=
    class_expansion (p A) (components_onto _) U q
  unfold Z
  simp only [he,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  have h := cut_sum f E z L hl S (q-1)
  dsimp only at h
  unfold p w
  rw [h,hd,← mul_sum,inflate_sum]
  ring

lemma gas_fiber (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    {W T : Finset V} (ht : T ⊆ W) {a : V} (ha : a ∈ T) :
    ((L W).powerset.filter fun D => W.filter (fun y => CE a y (D.image f)) = T) =
      (L T ∪ L (W \ T)).powerset.filter (fun D => ∀ y ∈ T, CE a y (D.image f)) := by
  ext D
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨hd,hc⟩
    have hm (x : V) : x ∈ T ↔ x ∈ W ∧ CE a x (D.image f) := by
      conv_lhs => rw [← hc]
      exact mem_filter
    refine ⟨?_,fun y hy => ((hm y).mp hy).2⟩
    intro i hi
    rw [hl,hl]
    rw [hl] at hd
    obtain ⟨he,h⟩ := mem_filter.mp (hd hi)
    have H (x y) (hx : x ∈ f i) (hy : y ∈ f i) : CE x y (D.image f) := by
      have hmem := mem_image_of_mem f hi
      generalize f i = e at hmem hx hy
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.mem_iff] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact SimpleGraph.Reachable.rfl
        · exact mem_conn hmem
        · exact SimpleGraph.Reachable.symm (mem_conn hmem)
        · exact SimpleGraph.Reachable.rfl
    by_cases hw : ∀ x ∈ f i, x ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hw⟩)
    push Not at hw
    obtain ⟨x,hx,hn⟩ := hw
    refine mem_union_right _ (mem_filter.mpr ⟨he,fun y hy => mem_sdiff.mpr ⟨h y hy,?_⟩⟩)
    intro hyt
    exact hn ((hm x).mpr ⟨h x hx,SimpleGraph.Reachable.trans ((hm y).mp hyt).2 (H _ _ hy hx)⟩)
  · rintro ⟨hd,hc⟩
    have hmono (S U : Finset V) (hs : S ⊆ U) : L S ⊆ L U := by
      rw [hl,hl]
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,fun v hv => hs ((mem_filter.mp hi).2 v hv)⟩
    refine ⟨hd.trans (union_subset (hmono _ _ ht) (hmono _ _ sdiff_subset)),?_⟩
    have hsub : W \ T ⊆ Tᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
    have h₀ : D ∈ (L T ∪ L Tᶜ).powerset := mem_powerset.mpr (hd.trans
      (union_subset_union (Subset.refl _) (hmono _ _ hsub)))
    have hh := cut_localize f E L hl T
    dsimp only at hh
    rw [← hh] at h₀
    ext y
    rw [mem_filter]
    exact ⟨fun h => ((mem_filter.mp h₀).2 a y
        (SimpleGraph.ConnectedComponent.sound h.2)).mp ha,
      fun h => ⟨ht h,hc y h⟩⟩

lemma gas_collect (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (w : Finset V → Finset α → ℝ)
    (hw : (∀ S T, Disjoint S T → ∀ D ⊆ L S, ∀ J ⊆ L T,
      w (S ∪ T) (D ∪ J) = w S D * w T J) ∧
    ∀ a, ∀ S, a ∈ S → ∀ D ⊆ L S, (∀ y ∈ S, CE a y (D.image f)) → w S D ≤ 0) :
    let M := fun S => ∑ D ∈ (L S).powerset, w S D
    ∀ a, ∃ C : Finset V → ℝ, (∀ W, a ∈ W → C W ≤ 0) ∧
      ∀ W, a ∈ W → M W = ∑ T ∈ W.powerset with a ∈ T, C T * M (W \ T) := by
  intro M a
  let C := fun S => ∑ D ∈ (L S).powerset with (∀ y ∈ S, CE a y (D.image f)), w S D
  refine ⟨C,?_,?_⟩
  · intro W ha
    refine sum_nonpos fun D hd => ?_
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact hw.2 a W ha D (mem_powerset.mp hd) h
  intro W ha
  let g := fun D : Finset α => W.filter (fun y => CE a y (D.image f))
  have hg (D : Finset α) (_ : D ∈ (L W).powerset) :
      g D ∈ W.powerset.filter fun T => a ∈ T := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      mem_filter.mpr ⟨ha,SimpleGraph.Reachable.rfl⟩⟩
  unfold C M
  rw [← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨ht,hat⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp ht
  have hd : Disjoint T (W \ T) := disjoint_sdiff_self_right
  have hd' : Disjoint (L T) (L (W \ T)) := by
    rw [hl,hl]
    exact localized_disjoint f E hd
  unfold g
  rw [gas_fiber f E L hl ht' hat,sum_filter,separate_sum hd',sum_filter,sum_mul_sum]
  refine sum_congr rfl fun D hD => sum_congr rfl fun J hJ => ?_
  have h₀ := mem_powerset.mp hD
  have h₁ := mem_powerset.mp hJ
  have h₂ := hw.1 _ _ hd _ h₀ _ h₁
  rw [union_comm T,sdiff_union_of_subset ht'] at h₂
  rw [hl] at h₀ h₁
  have h₃ := local_endpoints f h₀
  have h₄ := local_endpoints f h₁
  have h₅ (x y) (h : s(x,y) ∈ J.image f) : x ∉ T ∧ y ∉ T :=
    ⟨(mem_sdiff.mp (h₄ x y h).1).2,(mem_sdiff.mp (h₄ x y h).2).2⟩
  have he : (∀ y ∈ T, CE a y (D.image f ∪ J.image f)) ↔
      (∀ y ∈ T, CE a y (D.image f)) :=
    ⟨fun h y hy => (side_reach h₃ h₅ hat (h y hy)).2,
      fun h y hy => inc_conn subset_union_left (h y hy)⟩
  rw [← image_union] at he
  rw [ite_mul,zero_mul]
  exact if_congr he h₂ rfl

/-- Wiring a larger set has diminishing returns. This finite proof of
the incident-edge inequality is inspired by the negative-activity
expansion of Bencs, Borbényi and Csikvári, arXiv:2612.19358, Section 4.
Each edge has its own weight. Repeated and degenerate labels are allowed. -/
lemma wiring_inequality (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, Z T * Z (S \ W) ≤ Z S * Z (T \ W) := by
  intro p Z
  let L := fun S : Finset V => E.filter (fun i => ∀ x ∈ f i, x ∈ S)
  obtain ⟨d,hd,hm,hw⟩ := gas_scaling f E z hz L (fun _ => rfl)
  let w := fun (S : Finset V) (D : Finset α) =>
    d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
      ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
  let M := fun S => ∑ D ∈ (L S).powerset, w S D
  let F := fun S : Finset V => ∑ T ∈ S.powerset, M T
  let P := ∏ i ∈ E, (1 + z i)
  have he (S) : Z S = P * F S := gas_expansion f E z q L (fun _ => rfl) d hw S
  have hp : 0 < P := prod_pos fun i hi => add_pos_of_pos_of_nonneg zero_lt_one (hz i hi)
  have hf (S : Finset V) : 0 < F S := by
    apply pos_of_mul_pos_right _ hp.le
    rw [← he]
    unfold Z
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  have hc := gas_convolution F M hf (fun _ => rfl) (gas_collect f E L (fun _ => rfl) w
    (gas_signs f E z q hq hq' hz L (fun _ => rfl) d hd hm))
  intro T S hs W hw'
  rw [he,he,he,he,mul_mul_mul_comm P (F T),mul_mul_mul_comm P (F S)]
  exact mul_le_mul_of_nonneg_left (hc T S hs W hw') (mul_nonneg hp.le hp.le)

omit [Fintype V] in
lemma star_reach (A : Finset (Sym2 V)) (a : V) (S : Finset V) (b : V) :
    let p := (spanningGraph A).connectedComponentMk
    CE a b (A ∪ S.image (fun v => s(a,v))) ↔ p b ∈ (insert a S).image p := by
  intro p
  let W := (insert a S).image p
  have ha : p a ∈ W := mem_image_of_mem _ (mem_insert_self _ _)
  constructor
  · intro h
    have hc : (p a ∈ W) = (p b ∈ W) := walk_const (fun t => p t ∈ W) (by
      intro u v huv
      rcases mem_union.mp huv with h' | h'
      · have he : p u = p v := SimpleGraph.ConnectedComponent.sound (mem_conn h')
        rw [he]
      obtain ⟨i,hi,he⟩ := mem_image.mp h'
      have hi' : p i ∈ W := mem_image_of_mem _ (mem_insert_of_mem hi)
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact propext (by tauto)) h
    exact hc.mp ha
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have h₀ : CE a i (A ∪ S.image (fun v => s(a,v))) := by
      rcases mem_insert.mp hi with rfl | hi
      · exact SimpleGraph.Reachable.rfl
      · exact mem_conn (mem_union_right _ (mem_image_of_mem (fun v => s(a,v)) hi))
    exact SimpleGraph.Reachable.trans h₀ (inc_conn subset_union_left
      (SimpleGraph.ConnectedComponent.exact he))

lemma star_count (A : Finset (Sym2 V)) (a : V) (S : Finset V) :
    let p := (spanningGraph A).connectedComponentMk
    CC (A ∪ S.image (fun v => s(a,v))) =
      CC A - ((insert a S).image p).card + 1 := by
  intro p
  have hb (T : Finset V) : (T.image p).card ≤ CC A := by
    let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
    exact (card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm
  induction S using Finset.induction_on with
  | empty =>
    have := hb {a}
    simp only [image_singleton,card_singleton] at this
    simp only [image_empty,union_empty,insert_empty_eq,image_singleton,card_singleton]
    omega
  | @insert b S _ ih =>
    rw [image_insert,union_insert,insert_comm a b,image_insert]
    have hi := count_insert (A ∪ S.image (fun v => s(a,v))) a b
    have he := star_reach A a S b
    by_cases h : p b ∈ (insert a S).image p
    · rw [if_pos (he.mpr h)] at hi
      rw [insert_eq_of_mem h]
      omega
    · rw [if_neg (fun hw => h (he.mp hw))] at hi
      rw [card_insert_of_notMem h]
      have h' := hb (insert b (insert a S))
      rw [image_insert,card_insert_of_notMem h] at h'
      omega

lemma wiring_arbitrary (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    ∀ T, ∀ S ⊆ T, ∀ W, Z T * Z (S \ W) ≤ Z S * Z (T \ W) := by
  intro p Z T S hs W
  have hm {A B : Finset V} (h : A ⊆ B) : Z B ≤ Z A := by
    refine sum_le_sum fun R hr => mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun i hi => hz i (mem_powerset.mp hr hi))
    have hi : Bᶜ ⊆ Aᶜ := fun x hx => mem_compl.mpr (fun ha => mem_compl.mp hx (h ha))
    have hc := card_le_card (image_subset_image (f := p R) hi)
    exact pow_le_pow_of_le_one hq.le hq' (by omega)
  have hh : Z T * Z (S \ (S ∩ W)) ≤ Z S * Z (T \ (S ∩ W)) :=
    wiring_inequality f E z q hq hq' hz T S hs _ inter_subset_left
  rw [show S \ (S ∩ W) = S \ W by ext x; simp only [mem_sdiff,mem_inter]; tauto] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (hm ?_) ?_)
  · intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).2⟩
  · exact sum_nonneg fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))

/-- The two edges being forced have one common endpoint. -/
lemma incident_force (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c : V) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A.image f) * ∏ i ∈ A, z i
    Z ∅ * Z {s(a,b),s(a,c)} ≤ Z {s(a,b)} * Z {s(a,c)} := by
  intro Z
  let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
  let F := fun U : Finset V => ∑ A ∈ E.powerset,
    q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
  have he (S : Finset V) :
      Z (S.image (fun v => s(a,v))) = q * F (insert a S)ᶜ := by
    unfold F Z
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [union_comm,star_count,compl_compl,pow_succ]
    unfold p
    ring
  have ht : ({a,b} : Finset V)ᶜ ⊆ ({a} : Finset V)ᶜ := by
    intro x hx
    exact mem_compl.mpr fun h => mem_compl.mp hx (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
  have h : F {a}ᶜ * F ({a,b}ᶜ \ {c}) ≤ F {a,b}ᶜ * F ({a}ᶜ \ {c}) :=
    wiring_arbitrary f E z q hq hq' hz _ _ ht {c}
  have hw (U : Finset V) : Uᶜ \ {c} = (insert c U)ᶜ := by
    ext x; simp only [mem_compl,mem_sdiff,mem_insert,mem_singleton]; tauto
  rw [hw,hw,insert_comm c a,Finset.pair_comm c b,Finset.pair_comm c a] at h
  have h₀ := he ∅
  have h₁ := he {b}
  have h₂ := he {c}
  have h₃ := he {b,c}
  simp only [image_empty,image_insert,image_singleton,insert_empty_eq] at h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃,mul_mul_mul_comm q (F {a}ᶜ),mul_mul_mul_comm q (F {a,b}ᶜ)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hq.le hq.le)

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma incident_background (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b u v : V) (hu : CE a u I) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    Z I * Z (insert s(a,b) (insert s(u,v) I)) ≤
      Z (insert s(a,b) I) * Z (insert s(u,v) I) := by
  intro Z
  obtain ⟨n,p,hp,hk⟩ := number_classes I
  let f := Sym2.map p
  let W := fun J : Finset (Sym2 (Fin n)) => ∑ A ∈ E.powerset,
      q ^ CC (J ∪ A.image f) * ∏ i ∈ A, z i
  have he (J : Finset (Sym2 V)) : Z (J ∪ I) = W (J.image f) := by
    refine sum_congr rfl fun A _ => ?_
    have h : CC (J ∪ I ∪ A) = CC (J.image f ∪ A.image f) := by
      rw [union_comm J I,union_assoc,← image_union]
      exact count_of_quot _ _ p hp (contract_event I _ p hp hk)
    rw [h]
  have h₀ := he ∅
  have h₁ := he {s(a,b)}
  have h₂ := he {s(u,v)}
  have h₃ := he {s(a,b),s(u,v)}
  have hpu := ((hk _ _).mpr hu).symm
  simp only [empty_union,image_empty,insert_union,singleton_union,image_insert,
    image_singleton,f,Sym2.map_mk,hpu] at h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃]
  exact incident_force f E z q hq hq' hz (p a) (p b) (p v)

lemma mass_wiring (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (I : Finset (Sym2 V)) (a b : V) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    let M := fun (I : Finset (Sym2 V)) (a b : V) => ∑ A ∈ E.powerset,
      if CE a b (I ∪ A) then q ^ CC (I ∪ A) * ∏ i ∈ A, z i else 0
    (1-q) * M I a b = Z I - q * Z (insert s(a,b) I) := by
  intro Z M
  unfold Z M
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  have h := count_insert (I ∪ A) a b
  rw [insert_union]
  by_cases hc : CE a b (I ∪ A)
  · rw [if_pos hc,add_zero] at h
    rw [if_pos hc,h]
    ring
  · rw [if_neg hc] at h
    rw [if_neg hc,← h,pow_succ]
    ring

/-- Forcing an edge at an endpoint of a query can only increase its
connection probability, even if an arbitrary set is already forced. -/
lemma incident_mono (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b u v : V) (hu : CE a u I) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    let M := fun (I : Finset (Sym2 V)) (a b : V) => ∑ A ∈ E.powerset,
      if CE a b (I ∪ A) then q ^ CC (I ∪ A) * ∏ i ∈ A, z i else 0
    M I a b * Z (insert s(u,v) I) ≤ M (insert s(u,v) I) a b * Z I := by
  intro Z M
  have h : Z I * Z (insert s(a,b) (insert s(u,v) I)) ≤
      Z (insert s(a,b) I) * Z (insert s(u,v) I) :=
    incident_background E z q hq hq'.le hz I a b u v hu
  have hm (J) : (1-q) * M J a b = Z J - q * Z (insert s(a,b) J) := mass_wiring E z q J a b
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq')
  rw [← mul_assoc,← mul_assoc,hm,hm]
  linarith only [mul_le_mul_of_nonneg_left h hq.le]

lemma mix_aligned {x y w p X Y W P r : ℝ} (hp : 0 < p) (hP : 0 < P) (hr : 0 ≤ r)
    (h : x*y ≤ w*p) (H : X*Y ≤ W*P) (hx : x*P ≤ X*p) (hy : y*P ≤ Y*p) :
    (x + r*X) * (y + r*Y) ≤ (w + r*W) * (p + r*P) := by
  have hh : x*Y + X*y ≤ w*P + W*p := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hP)
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h (sq_nonneg P),mul_le_mul_of_nonneg_left H (sq_nonneg p)]
  linarith only [h,mul_le_mul_of_nonneg_left hh hr,mul_le_mul_of_nonneg_left H (sq_nonneg r)]

lemma edge_peel (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b c d : V) (e : Sym2 V) (he : e ∉ E) (hw : 0 ≤ z e)
    (h₁ : ∃ u v, e = s(u,v) ∧ CE a u I)
    (h₂ : ∃ u v, e = s(u,v) ∧ CE c u I) :
    let μ := fun (H I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let M := fun (H I : Finset (Sym2 V)) (a b c d : V) =>
      μ H I (CE a b) * μ H I (CE c d) ≤
        μ H I (fun A => CE a b A ∧ CE c d A) * μ H I (fun _ => True)
    M E I a b c d → M E (insert e I) a b c d → M (insert e E) I a b c d := by
  intro μ M h₀ h
  have hi (X : Finset (Sym2 V) → Prop) :
      μ (insert e E) I X = μ E I X + z e * μ E (insert e I) X := by
    unfold μ
    rw [edge_sum_insert E z (fun A => if X (I ∪ A) then q ^ CC (I ∪ A) else 0) he]
    simp only [union_insert,insert_union]
  have hp (J : Finset (Sym2 V)) : 0 < μ E J (fun _ => True) := by
    unfold μ
    simp only [if_pos trivial]
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  have hm (x y : V) (hx : ∃ u v, e = s(u,v) ∧ CE x u I) :
      μ E I (CE x y) * μ E (insert e I) (fun _ => True) ≤
        μ E (insert e I) (CE x y) * μ E I (fun _ => True) := by
    obtain ⟨u,v,rfl,hu⟩ := hx
    simpa only [μ,if_pos trivial,ite_mul,zero_mul] using incident_mono E z q hq hq' hz I x y u v hu
  unfold M
  simp only [hi]
  exact mix_aligned (hp _) (hp _) hw h₀ h (hm a b h₁) (hm c d h₂)

omit [Finite V] in
lemma no_exit (I E : Finset (Sym2 V)) (a : V)
    (hn : ¬ ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I)
    {A : Finset (Sym2 V)} (ha : A ⊆ E) {b : V}
    (h : CE a b (I ∪ A)) : CE a b I := by
  have he : CE a a I = CE a b I := walk_const (CE a · I)
    (by
      intro u v huv
      rcases mem_union.mp huv with hi | hw
      · have hv := mem_conn hi
        exact propext ⟨fun hu => SimpleGraph.Reachable.trans hu hv,fun hu =>
          SimpleGraph.Reachable.trans hu (SimpleGraph.Reachable.symm hv)⟩
      exact propext (iff_of_false (fun hu => hn ⟨_,ha hw,u,v,rfl,hu⟩)
          (fun hv => hn ⟨_,ha hw,v,u,Sym2.eq_swap,hv⟩))) h
  exact he.mp SimpleGraph.Reachable.rfl

/-- Two queried connections starting in the same fixed component
are positively correlated. There are no size or sparsity assumptions. -/
lemma common_terminal (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b c d : V) (hac : CE a c I) :
    let μ := fun (H I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let M := fun (H I : Finset (Sym2 V)) (a b c d : V) =>
      μ H I (CE a b) * μ H I (CE c d) ≤
        μ H I (fun A => CE a b A ∧ CE c d A) * μ H I (fun _ => True)
    M E I a b c d := by
  intro μ M
  induction E using Finset.strongInductionOn generalizing I with
  | _ E ih =>
    by_cases h : ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I
    · obtain ⟨e,he,u,v,heq,hu⟩ := h
      have hh := erase_ssubset he
      have hz' : ∀ i ∈ E.erase e, 0 ≤ z i := fun i h => hz i (hh.1 h)
      have hcu := SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hac) hu
      have hp := edge_peel (E.erase e) z q hq hq' hz' I a b c d e (notMem_erase _ _) (hz e he)
        ⟨u,v,heq,hu⟩ ⟨u,v,heq,hcu⟩ (ih _ hh hz' I hac)
        (ih _ hh hz' (insert e I) (inc_conn (subset_insert _ _) hac))
      rw [insert_erase he] at hp
      exact hp
    have hc (X : Finset (Sym2 V) → Prop) : μ E I (fun A => CE a b A ∧ X A) =
        if CE a b I then μ E I X else 0 := by
      by_cases hw : CE a b I
      · rw [if_pos hw]
        refine sum_congr rfl fun A _ => ?_
        simp only [inc_conn (subset_union_left (s₁ := I) (s₂ := A)) hw,true_and]
      rw [if_neg hw]
      refine sum_eq_zero fun A ha => ?_
      have hn : ¬ CE a b (I ∪ A) :=
        fun h' => hw (no_exit I E a h (mem_powerset.mp ha) h')
      simp only [hn,false_and,if_neg (not_false),zero_mul]
    have ht := hc (fun _ => True)
    simp only [and_true] at ht
    unfold M
    rw [ht,hc]
    split <;> simp [mul_comm]

lemma empty_pins (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (a b c d : V) :
    let μ := fun (H I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let M := fun (H I : Finset (Sym2 V)) (a b c d : V) =>
      μ H I (CE a b) * μ H I (CE c d) ≤
        μ H I (fun A => CE a b A ∧ CE c d A) * μ H I (fun _ => True)
    let F := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let N := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      F H (CE a b) * F H (CE c d) ≤
        F H (fun A => CE a b A ∧ CE c d A) * F H (fun _ => True)
    M E ∅ a b c d ↔ N E a b c d := by
  intro μ M F N
  have he (X : Finset (Sym2 V) → Prop) : μ E ∅ X = F E X := by
    unfold μ F
    simp only [empty_union]
  unfold M N
  rw [he,he,he (fun A => CE a b A ∧ CE c d A),he (fun _ => True)]

lemma free_common (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b d : V) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b a d := by
  intro μ M
  exact (empty_pins E z q a b a d).mp (common_terminal E z q hq hq' hz ∅ a b a d
    SimpleGraph.Reachable.rfl)

lemma cross_edge (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c d : V) (he : s(a,c) ∉ E) (hw : 0 ≤ z s(a,c)) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d → M (insert s(a,c) E) a b c d := by
  intro μ M h
  have hc : CE a c {s(a,c)} := mem_conn (mem_singleton_self _)
  have hh := edge_peel E z q hq hq' hz ∅ a b c d s(a,c) he hw
    ⟨a,c,rfl,SimpleGraph.Reachable.rfl⟩ ⟨c,a,Sym2.eq_swap,SimpleGraph.Reachable.rfl⟩
    ((empty_pins E z q a b c d).mpr h) (common_terminal E z q hq hq' hz _ a b c d hc)
  exact (empty_pins _ z q a b c d).mp hh

omit [DecidableEq V] in
lemma same_pair (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    {a b c d u v s' t : V} (hx : s(a,b) = s(u,v)) (hy : s(c,d) = s(s',t)) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d ↔ M E u v s' t := by
  intro μ M
  have he : CE a b = CE u v := funext fun _ => propext (equal_query hx _)
  have he' : CE c d = CE s' t := funext fun _ => propext (equal_query hy _)
  unfold M
  rw [he,he']

omit [DecidableEq V] in
lemma swap_pair (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (a b c d : V) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d ↔ M E c d a b := by
  intro μ M
  unfold M
  rw [mul_comm (μ E (CE a b))]
  simp only [and_comm]

lemma direct_mix {A B C Z M N q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (hb : B ≤ Z) (hg : B*C ≤ A*Z) (hN : q*N + (1-q)*B = Z)
    (hM : C ≤ q*M + (1-q)*A) :
    (B + r*N) * (C + r*M) ≤ (A + r*M) * (Z + r*N) := by
  apply le_of_mul_le_mul_left _ hq
  have hh : q*(B*C - A*Z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hg)
  have he : r*(A-C)*(q*N+(1-q)*B-Z) = 0 := by rw [hN,sub_self,mul_zero]
  linarith only [hh,he,mul_nonpos_of_nonneg_of_nonpos hr hh,
    mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hb)) (sub_nonneg.mpr hM)]

lemma direct_edge (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c d : V) (he : s(a,b) ∉ E) (hw : 0 ≤ z s(a,b)) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d → M (insert s(a,b) E) a b c d := by
  intro μ M h
  let e := s(a,b)
  let X := CE a b
  let Y := CE c d
  let J := fun A => X A ∧ Y A
  let T := fun _ : Finset (Sym2 V) => True
  let ν := fun P : Finset (Sym2 V) → Prop => ∑ A ∈ E.powerset,
    (if P (insert e A) then q ^ CC (insert e A) else 0) * ∏ i ∈ A, z i
  have hu (P) : μ (insert e E) P = μ E P + z e * ν P :=
    edge_sum_insert E z (fun A => if P A then q ^ CC A else 0) he
  have hx (A) : X (insert e A) := mem_conn (mem_insert_self _ _)
  have hv : ν X = ν T := by
    refine sum_congr rfl fun A _ => ?_
    rw [if_pos (hx A),if_pos (show T (insert e A) from trivial)]
  have hj : ν J = ν Y := by
    refine sum_congr rfl fun A _ => ?_
    have ht : J (insert e A) ↔ Y (insert e A) := and_iff_right (hx A)
    by_cases h : Y (insert e A)
    · rw [if_pos (ht.mpr h),if_pos h]
    · rw [if_neg (mt ht.mp h),if_neg h]
  have hc : μ E X ≤ μ E T := by
    refine sum_le_sum fun A ha => mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun i hi => hz i (mem_powerset.mp ha hi))
    rw [if_pos (show T A from trivial)]
    split
    · exact le_rfl
    · exact pow_nonneg hq.le _
  have hn : q * ν T + (1-q) * μ E X = μ E T := by
    unfold μ ν
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [if_pos (show T A from trivial),if_pos (show T (insert e A) from trivial)]
    have hi := count_insert A a b
    unfold e X
    by_cases h : CE a b A
    · rw [if_pos h,add_zero] at hi
      rw [if_pos h,hi]
      ring
    · rw [if_neg h] at hi
      rw [if_neg h,← hi,pow_succ]
      ring
  have hm : μ E Y ≤ q * ν Y + (1-q) * μ E J := by
    unfold μ ν
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun A ha => ?_
    have hi := count_insert A a b
    have hw' : 0 ≤ ∏ i ∈ A, z i := prod_nonneg fun i hi => hz i (mem_powerset.mp ha hi)
    by_cases hy : Y A
    · have hy' : Y (insert e A) := inc_conn (subset_insert _ _) hy
      rw [if_pos hy,if_pos hy']
      by_cases h : CE a b A
      · rw [if_pos h,add_zero] at hi
        rw [if_pos (show J A from ⟨h,hy⟩)]
        unfold e
        rw [hi]
        exact le_of_eq (by ring)
      · rw [if_neg h] at hi
        rw [if_neg (show ¬J A from fun hh => h hh.1)]
        unfold e
        rw [← hi,pow_succ]
        exact le_of_eq (by ring)
    rw [if_neg hy,if_neg (show ¬J A from fun hh => hy hh.2),zero_mul,mul_zero,add_zero]
    refine mul_nonneg hq.le (mul_nonneg ?_ hw')
    split
    · exact pow_nonneg hq.le _
    · exact le_rfl
  change μ (insert e E) X * μ (insert e E) Y ≤ μ (insert e E) J * μ (insert e E) T
  rw [hu X,hu Y,hu J,hu T,hv,hj]
  exact direct_mix hq hw hc h hn hm

lemma add_terminal (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c d : V) {e : Sym2 V} (he : e ∉ E) (hw : 0 ≤ z e)
    (ht : e ∈ ({s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)} : Finset (Sym2 V))) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d → M (insert e E) a b c d := by
  intro μ M h
  have hc (u v w t : V) (hx : s(a,b) = s(u,v)) (hy : s(c,d) = s(w,t)) (h' : e = s(u,w)) :
      M (insert e E) a b c d := by
    subst e
    exact (same_pair _ z q hx hy).mpr
      (cross_edge E z q hq hq' hz u v w t he hw ((same_pair _ z q hx hy).mp h))
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | h' | h' | h' | h'
  · exact direct_edge E z q hq hz a b c d he hw h
  · exact (swap_pair _ z q a b c d).mpr
      (direct_edge E z q hq hz c d a b he hw ((swap_pair E z q a b c d).mp h))
  · exact hc a b c d rfl rfl h'
  · exact hc a b d c rfl Sym2.eq_swap h'
  · exact hc b a c d Sym2.eq_swap rfl h'
  · exact hc b a d c Sym2.eq_swap Sym2.eq_swap h'

lemma restore_terminals (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c d : V) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    ∀ K ⊆ ({s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)} : Finset (Sym2 V)), M (E \ K) a b c d → M E a b c d := by
  intro μ M K
  induction K using Finset.induction_on with
  | empty => simp
  | @insert e K he ih =>
    intro hk h
    apply ih ((subset_insert _ _).trans hk)
    rw [sdiff_insert] at h
    by_cases hw : e ∈ E \ K
    · have hp := add_terminal ((E \ K).erase e) z q hq hq'
        (fun i hi => hz i (mem_sdiff.mp (mem_erase.mp hi).2).1)
        a b c d (notMem_erase _ _) (hz e (mem_sdiff.mp hw).1) (hk (mem_insert_self _ _)) h
      rw [insert_erase hw] at hp
      exact hp
    · rwa [erase_eq_of_notMem hw] at h

end

section
lemma graph_corr_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (a b c d : V) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    CorrelationInequality G q z a b c d ↔ M G.edgeFinset a b c d := by
  intro μ M
  have he (P : Finset (Sym2 V) → Prop) : partitionSum G q z P = μ G.edgeFinset P := by
    unfold partitionSum μ
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : P A
    · rw [if_pos h,if_pos h]
      rfl
    · rw [if_neg h,if_neg h,zero_mul]
  unfold CorrelationInequality M
  rw [he,he,he (fun A => CE a b A ∧ CE c d A),he (fun _ => True)]

/-- Unconditional three-vertex case at arbitrary positive activities. -/
theorem correlation_common {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b d : V) : CorrelationInequality G q z a b a d := by
  exact (graph_corr_iff _ _ _ _ _ _ _).mpr (free_common _ z q hq hq'
    (fun i hi => (hz i (SimpleGraph.mem_edgeFinset.mp hi)).le) a b d)

/-- Restoring any of the six possible terminal edges preserves the
inequality, including the four edges joining different queries. -/
theorem correlation_restore {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (K : Finset (Sym2 V)) (hk : K ⊆ {s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)})
    (h : CorrelationInequality (G.deleteEdges ↑K) q z a b c d) :
    CorrelationInequality G q z a b c d := by
  have hi := (graph_corr_iff _ _ _ _ _ _ _).mp h
  rw [SimpleGraph.edgeFinset_deleteEdges] at hi
  exact (graph_corr_iff _ _ _ _ _ _ _).mpr (restore_terminals G.edgeFinset z q hq hq'
    (fun i hi => (hz i (SimpleGraph.mem_edgeFinset.mp hi)).le) a b c d K hk hi)

/-- A bound for the mixed term of two different one-pair wirings. -/
lemma port_loss {m S R u v t T : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (h₁ : m ≤ S*T) (h₂ : -m ≤ S*T)
    (hu : R ≤ S*u) (hv : R ≤ S*v) (hvu : u ≤ t) (hvv : v ≤ t) :
    0 ≤ m*(v-u) + T*(S*t-R) := by
  rcases le_total u v with h|h
  · linarith only [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hu ht, mul_le_mul_of_nonneg_left hvv (mul_nonneg hs ht)]
  · linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hv ht, mul_le_mul_of_nonneg_left hvu (mul_nonneg hs ht)]

lemma port_direct_loss {m S R u v t T : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hm : 0 ≤ m) (hm' : m ≤ S*T) (hu : R ≤ S*u) (hv : v ≤ t) (hrt : R ≤ S*t) :
    0 ≤ m*(u-v) + T*(S*t-R) := by
  rcases le_total u v with h|h
  · linarith only [mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hu ht, mul_le_mul_of_nonneg_left hv (mul_nonneg hs ht)]
  · exact add_nonneg (mul_nonneg hm (sub_nonneg.mpr h)) (mul_nonneg ht (sub_nonneg.mpr hrt))

lemma port_terms
    {P A B C T S U V R H K r a b c t : ℝ}
    (hp : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hs : 0 ≤ S) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hr : R ≤ S*r) (ha : R ≤ S*a) (hb : H ≤ U*b) (hc : K ≤ V*c)
    (hrb : r ≤ b) (hrc : r ≤ c) (hbt : b ≤ t) (hct : c ≤ t)
    (hBU : P*U ≤ S*B) (hCV : P*V ≤ S*C) (hAU : A*U ≤ S*T) (hAV : A*V ≤ S*T)
    (hUV : U*C - V*B ≤ S*T) (hVU : V*B - U*C ≤ S*T) :
    0 ≤ S*(P*r)-R*P ∧ 0 ≤ U*(B*b)-H*B ∧ 0 ≤ V*(C*c)-K*C ∧
    0 ≤ S*(A*a)-R*A ∧ 0 ≤ S*(T*t)-R*T ∧
    0 ≤ S*(B*b)+U*(P*r)-R*B-H*P ∧ 0 ≤ S*(C*c)+V*(P*r)-R*C-K*P ∧
    0 ≤ U*(T*t)-H*T ∧ 0 ≤ V*(T*t)-K*T ∧
    0 ≤ U*(A*a)-H*A+(S*(T*t)-R*T) ∧ 0 ≤ V*(A*a)-K*A+(S*(T*t)-R*T) ∧
    0 ≤ U*(C*c)+V*(B*b)-H*C-K*B+(S*(T*t)-R*T) := by
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hrb hs)
  have hr'' := hr.trans (mul_le_mul_of_nonneg_left hrc hs)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hr hp]
  · linarith only [mul_le_mul_of_nonneg_left hb hB]
  · linarith only [mul_le_mul_of_nonneg_left hc hC]
  · linarith only [mul_le_mul_of_nonneg_left ha hA]
  · linarith only [mul_le_mul_of_nonneg_left (hr'.trans (mul_le_mul_of_nonneg_left hbt hs)) hT]
  · linarith only [mul_le_mul_of_nonneg_left hr hB, mul_le_mul_of_nonneg_left hb hp,
      mul_nonneg (sub_nonneg.mpr hBU) (sub_nonneg.mpr hrb)]
  · linarith only [mul_le_mul_of_nonneg_left hr hC, mul_le_mul_of_nonneg_left hc hp,
      mul_nonneg (sub_nonneg.mpr hCV) (sub_nonneg.mpr hrc)]
  · linarith only [mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hbt hu)) hT]
  · linarith only [mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hct hv)) hT]
  · linarith only [port_direct_loss hs hT (mul_nonneg hA hu) hAU ha hbt
      (hr'.trans (mul_le_mul_of_nonneg_left hbt hs)),
      mul_le_mul_of_nonneg_left hb hA]
  · linarith only [port_direct_loss hs hT (mul_nonneg hA hv) hAV ha hct
      (hr''.trans (mul_le_mul_of_nonneg_left hct hs)),
      mul_le_mul_of_nonneg_left hc hA]
  · have h₀ := port_loss hs hT hUV (by linarith only [hVU]) hr' hr'' hbt hct
    linarith only [h₀,mul_le_mul_of_nonneg_left hb hC,mul_le_mul_of_nonneg_left hc hB]

lemma port_order {p u v w i j k l : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u+p)
    (hv : 0 ≤ v+p) (hw : 0 ≤ w+p) (huw : 0 ≤ u+w+p)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hij : i+j ≤ l) (hjk : j+k ≤ l) :
    0 ≤ i*u+j*v+k*w+l*p := by
  rcases le_total i k with h|h
  · linarith only [mul_nonneg hi huw,mul_nonneg hj hv,mul_nonneg (sub_nonneg.mpr h) hw,
      mul_nonneg (sub_nonneg.mpr hjk) hp]
  · linarith only [mul_nonneg hk huw,mul_nonneg hj hv,mul_nonneg (sub_nonneg.mpr h) hu,
      mul_nonneg (sub_nonneg.mpr hij) hp]

set_option maxHeartbeats 1100000 in
/-- Order the two rates b,c. At most two mixed terms consume the same
part of the interval. This needs only the two-product hitting bounds.
See "Two strengthened margins under three-terminal attachments",
GitHub gist c77dc85412d5c822276663fd6b92236f, and desk note 2411643. -/
lemma port_mix
    {P A B C T S U V R H K r a b c t : ℝ}
    (hp : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hs : 0 ≤ S) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hr : R ≤ S*r) (ha : R ≤ S*a) (hb : H ≤ U*b) (hc : K ≤ V*c)
    (hrb : r ≤ b) (hrc : r ≤ c) (hbt : b ≤ t) (hct : c ≤ t)
    (hBU : P*U ≤ S*B) (hCV : P*V ≤ S*C) (hAU : A*U ≤ S*T) (hAV : A*V ≤ S*T)
    (hUV : U*C - V*B ≤ S*T) (hVU : V*B - U*C ≤ S*T)
    {d x y z w : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (htri : x*(y+z) ≤ d*w ∧ y*(x+z) ≤ d*w ∧ z*(x+y) ≤ d*w) :
    (d*R+y*H+z*K) * (d*P+x*A+y*B+z*C+w*T) ≤
      (d*S+y*U+z*V) * (d*(P*r)+x*(A*a)+y*(B*b)+z*(C*c)+w*(T*t)) := by
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉,p₁₀,p₁₁,p₁₂⟩ :=
    port_terms hp hA hB hC hT hs hu hv hr ha hb hc hrb hrc hbt hct hBU hCV hAU hAV hUV hVU
  have hmid : 0 ≤ x*y*(U*(A*a)-H*A)+x*z*(V*(A*a)-K*A)+
      y*z*(U*(C*c)+V*(B*b)-H*C-K*B)+d*w*(S*(T*t)-R*T) := by
    rcases le_total b c with h|h
    · have h' : 0 ≤ U*(A*a)-H*A+(U*(C*c)+V*(B*b)-H*C-K*B)+(S*(T*t)-R*T) := by
        linarith only [port_direct_loss hs hT (mul_nonneg hA hu) hAU ha le_rfl
          (hr.trans (mul_le_mul_of_nonneg_left hrb hs)),
          mul_le_mul_of_nonneg_left hb hA,mul_le_mul_of_nonneg_left hb hC,
          mul_le_mul_of_nonneg_left hc hB,mul_nonneg (sub_nonneg.mpr hVU) (sub_nonneg.mpr h),
          mul_le_mul_of_nonneg_left hct (mul_nonneg hs hT)]
      exact port_order p₅ p₁₀ p₁₁ p₁₂ h' (mul_nonneg hx hy) (mul_nonneg hx hz) (mul_nonneg hy hz)
        (by linarith only [htri.1]) (by linarith only [htri.2.2])
    · have h' : 0 ≤ V*(A*a)-K*A+(U*(C*c)+V*(B*b)-H*C-K*B)+(S*(T*t)-R*T) := by
        linarith only [port_direct_loss hs hT (mul_nonneg hA hv) hAV ha le_rfl
          (hr.trans (mul_le_mul_of_nonneg_left hrc hs)),
          mul_le_mul_of_nonneg_left hc hA,mul_le_mul_of_nonneg_left hb hC,
          mul_le_mul_of_nonneg_left hc hB,mul_nonneg (sub_nonneg.mpr hUV) (sub_nonneg.mpr h),
          mul_le_mul_of_nonneg_left hbt (mul_nonneg hs hT)]
      have hm := port_order p₅ p₁₁ p₁₀ p₁₂ h' (mul_nonneg hx hz) (mul_nonneg hx hy) (mul_nonneg hy hz)
        (l := d*w) (by linarith only [htri.1]) (by linarith only [htri.2.1])
      linarith only [hm]
  linarith only [mul_nonneg (sq_nonneg d) p₁, mul_nonneg (sq_nonneg y) p₂,
    mul_nonneg (sq_nonneg z) p₃, mul_nonneg (mul_nonneg hd hx) p₄,
    hmid, mul_nonneg (mul_nonneg hd hy) p₆,
    mul_nonneg (mul_nonneg hd hz) p₇, mul_nonneg (mul_nonneg hy hw) p₈,
    mul_nonneg (mul_nonneg hz hw) p₉]

lemma port_scale {P A B S U T q : ℝ} (hq : 0 < q)
    (h₁ : q*A = q*P + (1-q)*S) (h₂ : q*T = q*B + (1-q)*U)
    (h : P*U ≤ S*B) : A*U ≤ S*T := by
  apply le_of_mul_le_mul_left _ hq
  linarith only [congrArg (fun r => r*U) h₁,congrArg (fun r => S*r) h₂,
    mul_le_mul_of_nonneg_left h hq.le]

lemma port_difference {B C T S U V q : ℝ} (hq : 0 < q) (ht : 0 ≤ T)
    (h₁ : q*T = q*B + (1-q)*U) (h₂ : q*T = q*C + (1-q)*V)
    (h : U - V ≤ S) : U*C - V*B ≤ S*T := by
  apply le_of_mul_le_mul_left _ hq
  linarith only [congrArg (fun r => r*V) h₁,congrArg (fun r => U*r) h₂,
    mul_le_mul_of_nonneg_left h (mul_nonneg hq.le ht)]

lemma port_raw
    {P A B C T S U V R H K r a b c t q : ℝ} (hq : 0 < q)
    (hp : 0 < P) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hT : 0 < T)
    (hs : 0 ≤ S) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hr : R*P ≤ S*r) (ha : R*A ≤ S*a) (hb : H*B ≤ U*b) (hc : K*C ≤ V*c)
    (hrb : r*B ≤ b*P) (hrc : r*C ≤ c*P) (hbt : b*T ≤ t*B) (hct : c*T ≤ t*C)
    (hBU : P*U ≤ S*B) (hCV : P*V ≤ S*C) (hsu : U - V ≤ S) (hsv : V - U ≤ S)
    (hX : q*A = q*P + (1-q)*S)
    (hY : q*T = q*B + (1-q)*U) (hZ : q*T = q*C + (1-q)*V)
    {d x y z w : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (htri : x*(y+z) ≤ d*w ∧ y*(x+z) ≤ d*w ∧ z*(x+y) ≤ d*w) :
    (d*R+y*H+z*K) * (d*P+x*A+y*B+z*C+w*T) ≤
      (d*S+y*U+z*V) * (d*r+x*a+y*b+z*c+w*t) := by
  have hh {X Y Z W : ℝ} (h : 0 < Y) (he : X*Y ≤ Z*W) : X ≤ Z*(W/Y) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ h).mpr he
  have h := port_mix hp.le hA.le hB.le hC.le hT.le hs hu hv
    (hh hp hr) (hh hA ha) (hh hB hb) (hh hC hc)
    ((div_le_div_iff₀ hp hB).mpr hrb) ((div_le_div_iff₀ hp hC).mpr hrc)
    ((div_le_div_iff₀ hB hT).mpr hbt) ((div_le_div_iff₀ hC hT).mpr hct)
    hBU hCV (port_scale hq hX hY hBU) (port_scale hq hX hZ hCV)
    (port_difference hq hT.le hY hZ hsu) (port_difference hq hT.le hZ hY hsv)
    hd hx hy hz hw htri
  rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hA.ne',mul_div_cancel₀ _ hB.ne',
    mul_div_cancel₀ _ hC.ne',mul_div_cancel₀ _ hT.ne'] at h
  exact h

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma pin_pos (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    (∀ I, 0 < μ I (fun _ => True)) ∧ ∀ I P, 0 ≤ μ I P := by
  intro μ
  have hw (A) (ha : A ∈ E.powerset) : 0 ≤ ∏ i ∈ A, z i :=
    prod_nonneg (fun i hi => hz i (mem_powerset.mp ha hi))
  constructor
  · intro I
    simp only [μ,if_pos trivial]
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (hw A ha)) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  · intro I P
    refine sum_nonneg fun A ha => mul_nonneg ?_ (hw A ha)
    split <;> first | exact pow_nonneg hq.le _ | exact le_rfl

lemma pin_diff (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I (P Q : Finset (Sym2 V) → Prop), μ I (fun A => ¬ P A ∧ Q A) = μ I Q - μ I (fun A => P A ∧ Q A) := by
  intro μ I P Q
  unfold μ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A ha => ?_
  by_cases h : P (I ∪ A) <;> simp [h]

lemma pin_compl (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I (P : Finset (Sym2 V) → Prop), μ I (fun A => ¬ P A) = μ I (fun _ => True) - μ I P := by
  intro μ I P
  unfold μ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A ha => ?_
  by_cases h : P (I ∪ A) <;> simp [h]

lemma pin_force (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) (a b : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I, q * μ (insert s(a,b) I) (fun _ => True) = q * μ I (fun _ => True) +
      (1-q) * μ I (fun A => ¬ CE a b A) := by
  intro μ I
  have h : (1-q)*μ I (CE a b) =
      μ I (fun _ => True) - q*μ (insert s(a,b) I) (fun _ => True) := by
    simpa only [μ,if_pos trivial,ite_mul,zero_mul] using mass_wiring E z q I a b
  rw [show μ I (fun A => ¬ CE a b A) =
      μ I (fun _ => True) - μ I (CE a b) from pin_compl E z q I _]
  linarith

lemma pin_mono (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b u v : V) (I : Finset (Sym2 V))
    (h : CE a u I) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    μ I (CE a b) * μ (insert s(u,v) I) (fun _ => True) ≤
      μ (insert s(u,v) I) (CE a b) * μ I (fun _ => True) := by
  intro μ
  simpa only [μ,if_pos trivial,ite_mul,zero_mul] using incident_mono E z q hq hq' hz I a b u v h

lemma pin_miss (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (a b c d : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE c d
    let Z := fun I => μ I (fun _ => True)
    let S := fun I => μ I (fun A => ¬ X A)
    let R := fun I => μ I (fun A => ¬ X A ∧ Y A)
    let W := fun I => μ I Y
    ∀ I, R I * Z I ≤ S I * W I ↔
      μ I X * μ I Y ≤ μ I (fun A => X A ∧ Y A) * Z I := by
  intro μ X Y Z S R W I
  have he : R I = W I - μ I (fun A => X A ∧ Y A) := pin_diff E z q I X Y
  have he' : S I = Z I - μ I X := pin_compl E z q I X
  rw [he,he']
  unfold W
  constructor <;> intro h <;> linarith only [h]

lemma pin_direct (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c d : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE c d
    let Z := fun I => μ I (fun _ => True)
    let S := fun I => μ I (fun A => ¬ X A)
    let R := fun I => μ I (fun A => ¬ X A ∧ Y A)
    let W := fun I => μ I Y
    ∀ I, R I * Z I ≤ S I * W I →
      R I * Z (insert s(a,b) I) ≤ S I * W (insert s(a,b) I) := by
  intro μ X Y Z S R W I hi
  let J := insert s(a,b) I
  have h₀ : q*Z J = q*Z I + (1-q)*S I := pin_force E z q a b I
  have h₁ : q*W I + (1-q)*R I ≤ q*W J := by
    unfold W R μ
    rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun A ha => ?_
    have h := count_insert (I ∪ A) a b
    have hw : 0 ≤ ∏ i ∈ A, z i := prod_nonneg (fun i hi => hz i (mem_powerset.mp ha hi))
    have hn : 0 ≤ q * ((if Y (J ∪ A) then q ^ CC (J ∪ A) else 0) * ∏ i ∈ A, z i) :=
      mul_nonneg hq.le (mul_nonneg (by split <;> first | exact pow_nonneg hq.le _ | exact le_rfl) hw)
    by_cases hy : Y (I ∪ A)
    · have hy' : Y (J ∪ A) := inc_conn (union_subset_union (subset_insert _ _) (Subset.refl _)) hy
      rw [if_pos hy,if_pos hy']
      by_cases hx : X (I ∪ A)
      · rw [if_pos hx,add_zero] at h
        simp [hx,J,insert_union,h]
      · rw [if_neg hx] at h
        rw [if_pos ⟨hx,hy⟩]
        unfold J
        rw [insert_union]
        rw [← h,pow_succ]
        exact le_of_eq (by ring)
    · rw [if_neg hy,if_neg (fun h => hy h.2),zero_mul,mul_zero,mul_zero,zero_add]
      exact hn
  have hs : 0 ≤ S I := (pin_pos E z q hq hz).2 I (fun A => ¬ X A)
  change R I * Z J ≤ _
  apply le_of_mul_le_mul_left _ hq
  change _ ≤ q * (S I * W J)
  linarith only [mul_le_mul_of_nonneg_left hi hq.le,congrArg (fun r => R I*r) h₀,
    mul_le_mul_of_nonneg_left h₁ hs]

lemma pin_triangle_point (A : Finset (Sym2 V)) (q : ℝ) (hq : 0 < q)
    (a b c : V) :
    let S := fun B => @ite ℝ (¬ CE a b B) (Classical.propDecidable _) (q ^ CC B) 0
    S (insert s(a,c) A) - S (insert s(b,c) A) ≤ S A := by
  intro S
  have hn (B) : 0 ≤ S B := by
    unfold S
    split <;> first | exact pow_nonneg hq.le _ | exact le_rfl
  by_cases hu : CE a b (insert s(a,c) A)
  · have hh : S (insert s(a,c) A) = 0 := if_neg (not_not.mpr hu)
    rw [hh]
    exact le_trans (sub_nonpos.mpr (hn _)) (hn _)
  have he : ¬ CE a b A := fun h => hu (inc_conn (subset_insert _ _) h)
  have hb : ¬ CE b c A := fun h => hu
    (SimpleGraph.Reachable.trans (mem_conn (mem_insert_self _ _))
      (SimpleGraph.Reachable.symm (inc_conn (subset_insert _ _) h)))
  have h₀ := count_insert A a c
  by_cases ha : CE a c A
  · rw [if_pos ha,add_zero] at h₀
    have hh : S (insert s(a,c) A) = S A := by
      unfold S
      rw [if_pos hu,if_pos he,h₀]
    rw [hh]
    exact sub_le_self _ (hn _)
  have hv : ¬ CE a b (insert s(b,c) A) :=
    fun h => ha ((meets_end he h).resolve_left he)
  have h₁ := count_insert A b c
  rw [if_neg ha] at h₀
  rw [if_neg hb] at h₁
  have hh : S (insert s(a,c) A) = S (insert s(b,c) A) := by
    unfold S
    rw [if_pos hu,if_pos hv,show CC (insert s(a,c) A) =
      CC (insert s(b,c) A) by omega]
  rw [hh,sub_self]
  exact hn _

lemma pin_triangle (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ i ∈ E, 0 ≤ z i) (a b c : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let S := fun I => μ I (fun A => ¬ CE a b A)
    S {s(a,c)} - S {s(b,c)} ≤ S ∅ := by
  intro μ S
  unfold S μ
  rw [← sum_sub_distrib]
  refine sum_le_sum fun A ha => ?_
  rw [singleton_union,singleton_union,empty_union,← sub_mul]
  have hw : 0 ≤ ∏ i ∈ A, z i := prod_nonneg (fun i hi => hz i (mem_powerset.mp ha hi))
  have h := pin_triangle_point A q hq a b c
  exact mul_le_mul_of_nonneg_right h hw

lemma pin_redundant (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (I : Finset (Sym2 V)) (a b : V) (h : CE a b I) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    μ (insert s(a,b) I) (fun _ => True) = μ I (fun _ => True) := by
  intro μ
  refine sum_congr rfl fun A ha => ?_
  have hi := count_insert (I ∪ A) a b
  rw [if_pos (inc_conn subset_union_left h),add_zero] at hi
  rw [insert_union,hi]

lemma pin_three (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) (a b c : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let Z := fun I => μ I (fun _ => True)
    Z {s(a,b),s(a,c)} = Z {s(a,c),s(b,c)} := by
  intro μ Z
  have he : CE b c {s(a,b),s(a,c)} := SimpleGraph.Reachable.trans
    (SimpleGraph.Reachable.symm (mem_conn (mem_insert_self _ _)))
    (mem_conn (mem_insert_of_mem (mem_singleton_self _)))
  have ht : CE a b {s(a,c),s(b,c)} := SimpleGraph.Reachable.trans
    (mem_conn (mem_insert_self _ _))
    (SimpleGraph.Reachable.symm (mem_conn (mem_insert_of_mem (mem_singleton_self _))))
  calc
    _ = Z {s(b,c),s(a,b),s(a,c)} := (pin_redundant E z q _ b c he).symm
    _ = Z {s(a,b),s(a,c),s(b,c)} := by
      rw [insert_comm s(b,c) s(a,b),show ({s(b,c),s(a,c)} : Finset (Sym2 V)) =
        {s(a,c),s(b,c)} by ext x; simp [or_comm]]
    _ = _ := pin_redundant E z q _ a b ht

lemma pin_zero (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (I : Finset (Sym2 V)) (a b : V) (h : CE a b I) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    μ I (fun A => ¬ CE a b A) = 0 ∧
    ∀ Y : Finset (Sym2 V) → Prop, μ I (fun A => ¬ CE a b A ∧ Y A) = 0 := by
  intro μ
  have hi (A : Finset (Sym2 V)) : CE a b (I ∪ A) :=
    inc_conn subset_union_left h
  constructor
  · exact sum_eq_zero fun A _ => by simp [hi A]
  · intro Y
    exact sum_eq_zero fun A _ => by simp [hi A]

lemma pin_single (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b c d : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE c d
    let Z := fun I => μ I (fun _ => True)
    let S := fun I => μ I (fun A => ¬ X A)
    let R := fun I => μ I (fun A => ¬ X A ∧ Y A)
    let W := fun I => μ I Y
    let B : Finset (Sym2 V) := {s(a,c)}
    R B * Z B ≤ S B * W B ∧ W ∅ * Z B ≤ W B * Z ∅ ∧ Z ∅ * S B ≤ S ∅ * Z B := by
  intro μ X Y Z S R W B
  have he : CE a c B := mem_conn (mem_singleton_self _)
  have hc : μ B X * μ B Y ≤ μ B (fun A => X A ∧ Y A)*Z B :=
    common_terminal E z q hq hq' hz B a b c d he
  refine ⟨(pin_miss E z q a b c d B).mpr hc,?_,?_⟩
  · have h := pin_mono E z q hq hq' hz c d c a ∅ SimpleGraph.Reachable.rfl
    rw [Sym2.eq_swap (a := c) (b := a)] at h
    exact h
  · have h : μ ∅ X * Z B ≤ μ B X * Z ∅ :=
      pin_mono E z q hq hq' hz a b a c ∅ SimpleGraph.Reachable.rfl
    have hh (I) : S I = Z I - μ I X := pin_compl E z q I X
    rw [hh,hh]
    linarith only [h]

lemma pin_top (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b c d : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE c d
    let Z := fun I => μ I (fun _ => True)
    let S := fun I => μ I (fun A => ¬ X A)
    let _R := fun I => μ I (fun A => ¬ X A ∧ Y A)
    let W := fun I => μ I Y
    let A : Finset (Sym2 V) := {s(a,b)}
    let B : Finset (Sym2 V) := {s(a,c)}
    let C : Finset (Sym2 V) := {s(b,c)}
    let T : Finset (Sym2 V) := {s(a,c),s(b,c)}
    W B * Z T ≤ W T * Z B ∧ W C * Z T ≤ W T * Z C ∧
    q*Z A = q*Z ∅ + (1-q)*S ∅ ∧ q*Z T = q*Z B + (1-q)*S B ∧
    q*Z T = q*Z C + (1-q)*S C := by
  intro μ X Y Z S _R W A B C T
  have he : ({s(b,c),s(a,c)} : Finset (Sym2 V)) = {s(a,c),s(b,c)} := by
    ext x; simp [or_comm]
  refine ⟨?_,?_,pin_force E z q a b ∅,?_,?_⟩
  · have h := pin_mono E z q hq hq' hz c d c b B SimpleGraph.Reachable.rfl
    rw [show insert s(c,b) B = T by unfold B T; rw [Sym2.eq_swap (a:=c) (b:=b)]; exact he] at h
    exact h
  · have h := pin_mono E z q hq hq' hz c d c a C SimpleGraph.Reachable.rfl
    rw [Sym2.eq_swap (a:=c) (b:=a)] at h
    exact h
  · have ht : Z (insert s(a,b) B) = Z T := pin_three E z q a b c
    rw [← ht]
    exact pin_force E z q a b B
  · have ht : Z (insert s(a,b) C) = Z T := by
      have hw : Z {s(b,a),s(b,c)} = Z {s(b,c),s(a,c)} := pin_three E z q b a c
      rw [he,Sym2.eq_swap (a:=b) (b:=a)] at hw
      exact hw
    rw [← ht]
    exact pin_force E z q a b C

lemma pin_bounds (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b c d : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE c d
    let Z := fun I => μ I (fun _ => True)
    let S := fun I => μ I (fun A => ¬ X A)
    let R := fun I => μ I (fun A => ¬ X A ∧ Y A)
    let W := fun I => μ I Y
    let B : Finset (Sym2 V) := {s(a,c)}
    let C : Finset (Sym2 V) := {s(b,c)}
    R C * Z C ≤ S C * W C ∧ W ∅ * Z C ≤ W C * Z ∅ ∧ Z ∅ * S C ≤ S ∅ * Z C ∧
    S C - S B ≤ S ∅ := by
  intro μ X Y Z S R W B C
  have he : CE b a = CE a b := funext fun _ =>
    propext ⟨SimpleGraph.Reachable.symm,SimpleGraph.Reachable.symm⟩
  have h := pin_single E z q hq hq' hz b a c d
  have h' := pin_triangle E z q hq hz b a c
  rw [he] at h h'
  exact ⟨h.1,h.2.1,h.2.2,h'⟩

set_option maxHeartbeats 600000 in
/-- Stability under a three-terminal mixture of forced connections.
Here the two one-edge cross wirings identify a mark of the first
connection with a mark of the second, so their conditional inequalities
follow from the common-terminal case. -/
lemma pin_mixture (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b c d : V)
    {i j k l m : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hm : 0 ≤ m) (htri : j*(k+l) ≤ i*m ∧ k*(j+l) ≤ i*m ∧ l*(j+k) ≤ i*m) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE c d
    let Z := fun I => μ I (fun _ => True)
    let S := fun I => μ I (fun A => ¬ X A)
    let R := fun I => μ I (fun A => ¬ X A ∧ Y A)
    let W := fun I => μ I Y
    let A : Finset (Sym2 V) := {s(a,b)}
    let B : Finset (Sym2 V) := {s(a,c)}
    let C : Finset (Sym2 V) := {s(b,c)}
    let T : Finset (Sym2 V) := {s(a,c),s(b,c)}
    let N := fun P => i*μ ∅ P + j*μ A P + k*μ B P + l*μ C P + m*μ T P
    R ∅ * Z ∅ ≤ S ∅ * W ∅ →
    N (fun F => ¬ X F ∧ Y F) * N (fun _ => True) ≤ N (fun F => ¬ X F) * N Y := by
  intro μ X Y Z S R W A B C T N hr
  have hp (I) : 0 < Z I := (pin_pos E z q hq hz).1 I
  have hs (I) : 0 ≤ S I := (pin_pos E z q hq hz).2 I (fun F => ¬ X F)
  have ha : R ∅ * Z A ≤ S ∅ * W A := pin_direct E z q hq hz a b c d ∅ hr
  obtain ⟨hb,hrb,hBU⟩ := pin_single E z q hq hq' hz a b c d
  obtain ⟨hc,hrc,hCV,hsv⟩ := pin_bounds E z q hq hq' hz a b c d
  obtain ⟨hbt,hct,hX,hY,hZ⟩ := pin_top E z q hq hq' hz a b c d
  have hsu : S B - S C ≤ S ∅ := pin_triangle E z q hq hz a b c
  have hx : X A := mem_conn (mem_singleton_self _)
  have ht : X T := SimpleGraph.Reachable.trans (mem_conn (mem_insert_self _ _))
    (SimpleGraph.Reachable.symm (mem_conn (mem_insert_of_mem (mem_singleton_self _))))
  have he (I) (h : X I) : S I = 0 ∧ R I = 0 :=
    ⟨(pin_zero E z q I a b h).1,(pin_zero E z q I a b h).2 Y⟩
  change (i*R ∅+j*R A+k*R B+l*R C+m*R T)*(i*Z ∅+j*Z A+k*Z B+l*Z C+m*Z T) ≤
    (i*S ∅+j*S A+k*S B+l*S C+m*S T)*(i*W ∅+j*W A+k*W B+l*W C+m*W T)
  rw [(he A hx).1,(he A hx).2,(he T ht).1,(he T ht).2,mul_zero,mul_zero,
    add_zero,add_zero,add_zero,add_zero]
  exact port_raw hq (hp ∅) (hp A) (hp B) (hp C) (hp T) (hs ∅) (hs B) (hs C)
    hr ha hb hc hrb hrc hbt hct hBU hCV hsu hsv hX hY hZ hi hj hk hl hm htri

/-- Replacing a subgraph by another with the same partition on the
exposed vertices preserves every exterior query. The change in component
count is independent of every edge added on the exterior. -/
lemma exterior_replace (O : Finset V) (A I B : Finset (Sym2 V))
    (h : ∀ x ∈ O, ∀ y ∈ O, CE x y A ↔ CE x y I)
    (hb : ∀ x y, s(x,y) ∈ B → x ∈ O ∧ y ∈ O) :
    CC (A ∪ B) + CC I = CC (I ∪ B) + CC A ∧
    ∀ x ∈ O, ∀ y ∈ O, CE x y (A ∪ B) ↔ CE x y (I ∪ B) := by
  induction B using Finset.induction_on with
  | empty => rw [union_empty,union_empty,add_comm]; exact ⟨rfl,h⟩
  | @insert e B _ ih =>
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu,hv⟩ := hb u v (mem_insert_self _ _)
      obtain ⟨hk,he⟩ := ih (fun x y hx => hb x y (mem_insert_of_mem hx))
      rw [union_insert,union_insert]
      constructor
      · have h₀ := count_insert (A ∪ B) u v
        have h₁ := count_insert (I ∪ B) u v
        rw [he u hu v hv] at h₀
        omega
      · intro x hx y hy
        rw [conn_add_edge,conn_add_edge,he x hx y hy,he x hx u hu,he y hy v hv,
          he x hx v hv,he y hy u hu]

omit [Finite V] in
lemma boundary_only (O T : Finset V) (A : Finset (Sym2 V))
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ O → x ∈ T)
    {x y : V} (hx : x ∈ O) (hy : y ∈ O) (hne : x ≠ y) (h : CE x y A) :
    x ∈ T ∧ y ∈ T := by
  have hg (u v : V) (hu : u ∈ O) (hn : u ≠ v) (hw : CE u v A) : u ∈ T := by
    by_contra ht
    apply hn
    have hh : (u = u) = (v = u) := walk_const (fun t => t = u) (by
      intro i j hi
      have h₁ : i ≠ u := fun h' => ht (h' ▸ ha i j hi (h'.symm ▸ hu))
      have h₂ : j ≠ u := fun h' => ht (h' ▸ ha j i (Sym2.eq_swap ▸ hi) (h'.symm ▸ hu))
      simp [h₁,h₂]) hw
    exact (hh.mp rfl).symm
  exact ⟨hg x y hx hne h,hg y x hy (Ne.symm hne) (SimpleGraph.Reachable.symm h)⟩

omit [Finite V] in
lemma boundary_compare (O : Finset V) (a b c : V) (A I : Finset (Sym2 V))
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ O → x ∈ ({a,b,c} : Finset V))
    (hi : ∀ x y, s(x,y) ∈ I → x ∈ O → x ∈ ({a,b,c} : Finset V))
    (h₁ : CE a b A ↔ CE a b I)
    (h₂ : CE a c A ↔ CE a c I)
    (h₃ : CE b c A ↔ CE b c I) :
    ∀ x ∈ O, ∀ y ∈ O, CE x y A ↔ CE x y I := by
  intro x hx y hy
  by_cases h : x = y
  · subst y
    exact iff_of_true SimpleGraph.Reachable.rfl SimpleGraph.Reachable.rfl
  by_cases ht : x ∈ ({a,b,c} : Finset V) ∧ y ∈ ({a,b,c} : Finset V)
  · simp only [mem_insert,mem_singleton] at ht
    rcases ht with ⟨rfl|rfl|rfl,rfl|rfl|rfl⟩ <;>
      first | contradiction | exact h₁ | exact h₂ | exact h₃ |
        (constructor <;> intro hh <;> apply SimpleGraph.Reachable.symm <;>
          first | exact h₁.mp (SimpleGraph.Reachable.symm hh) |
            exact h₂.mp (SimpleGraph.Reachable.symm hh) |
            exact h₃.mp (SimpleGraph.Reachable.symm hh) |
            exact h₁.mpr (SimpleGraph.Reachable.symm hh) |
            exact h₂.mpr (SimpleGraph.Reachable.symm hh) |
            exact h₃.mpr (SimpleGraph.Reachable.symm hh))
  exact iff_of_false (fun hw => ht (boundary_only O _ _ ha hx hy h hw))
    (fun hw => ht (boundary_only O _ _ hi hx hy h hw))

omit [Finite V] [DecidableEq V] in
lemma reach_empty (x y : V) : CE x y ∅ ↔ x = y := by
  refine ⟨fun h => walk_const id (by simp) h,?_⟩
  rintro rfl
  exact SimpleGraph.Reachable.rfl

lemma singleton_port (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    CC {s(a,b)} + 1 = Nat.card V ∧
      CE a b {s(a,b)} ∧
      ¬ CE a c {s(a,b)} ∧ ¬ CE b c {s(a,b)} := by
  have hh := count_insert (∅ : Finset (Sym2 V)) a b
  rw [count_empty,if_neg (mt (reach_empty a b).mp hab),insert_empty_eq] at hh
  refine ⟨hh,mem_conn (mem_singleton_self _),?_,?_⟩ <;>
    rw [← insert_empty_eq,conn_add_edge] <;> simp [reach_empty,hac,hbc,Ne.symm hac,Ne.symm hbc]

lemma triple_port (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let T : Finset (Sym2 V) := {s(a,c),s(b,c)}
    CC T + 2 = Nat.card V ∧
      CE a b T ∧ CE a c T ∧ CE b c T := by
  intro T
  have h₁ : CE a c T := mem_conn (mem_insert_self _ _)
  have h₂ : CE b c T := mem_conn (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨?_,SimpleGraph.Reachable.trans h₁ (SimpleGraph.Reachable.symm h₂),h₁,h₂⟩
  obtain ⟨hk,_,_,hn⟩ := singleton_port b c a hbc (Ne.symm hab) (Ne.symm hac)
  have hh := count_insert {s(b,c)} a c
  have he : ¬ CE a c {s(b,c)} := fun h => hn (SimpleGraph.Reachable.symm h)
  rw [if_neg he] at hh
  unfold T
  omega

omit [Finite V] [DecidableEq V] in
lemma reach_flip (a b : V) (A : Finset (Sym2 V)) :
    CE a b A ↔ CE b a A :=
  ⟨SimpleGraph.Reachable.symm,SimpleGraph.Reachable.symm⟩

lemma boundary_five (O : Finset V) (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (A : Finset (Sym2 V)) (ha : ∀ x y, s(x,y) ∈ A → x ∈ O → x ∈ ({a,b,c} : Finset V)) :
    let X := CE a b
    let Y := CE a c
    let Z := CE b c
    let F := fun (I : Finset (Sym2 V)) (r : ℕ) =>
      CC I + r = Nat.card V ∧ ∀ x ∈ O, ∀ y ∈ O, CE x y A ↔ CE x y I
    (¬ X A ∧ ¬ Y A ∧ ¬ Z A → F ∅ 0) ∧
    (X A ∧ ¬ Y A ∧ ¬ Z A → F {s(a,b)} 1) ∧
    (¬ X A ∧ Y A ∧ ¬ Z A → F {s(a,c)} 1) ∧
    (¬ X A ∧ ¬ Y A ∧ Z A → F {s(b,c)} 1) ∧
    (X A ∧ Y A ∧ Z A → F {s(a,c),s(b,c)} 2) := by
  intro X Y Z F
  have he (u v : V) (hu : u ∈ ({a,b,c} : Finset V)) (hv : v ∈ ({a,b,c} : Finset V))
      (x y : V) (h : s(x,y) ∈ ({s(u,v)} : Finset (Sym2 V))) :
      x ∈ O → x ∈ ({a,b,c} : Finset V) := by
    rcases Sym2.eq_iff.mp (mem_singleton.mp h) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun _ => hu
    · exact fun _ => hv
  have xa : a ∈ ({a,b,c} : Finset V) := by simp
  have xb : b ∈ ({a,b,c} : Finset V) := by simp
  have xc : c ∈ ({a,b,c} : Finset V) := by simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨hx,hy,hz⟩
    exact ⟨count_empty,boundary_compare O a b c A ∅ ha (by simp)
      (iff_of_false hx (mt (reach_empty a b).mp hab))
      (iff_of_false hy (mt (reach_empty a c).mp hac))
      (iff_of_false hz (mt (reach_empty b c).mp hbc))⟩
  · rintro ⟨hx,hy,hz⟩
    obtain ⟨hk,hx',hy',hz'⟩ := singleton_port a b c hab hac hbc
    exact ⟨hk,boundary_compare O a b c A _ ha (he a b xa xb)
      (iff_of_true hx hx') (iff_of_false hy hy') (iff_of_false hz hz')⟩
  · rintro ⟨hx,hy,hz⟩
    obtain ⟨hk,hy',hx',hz'⟩ := singleton_port a c b hac hab (Ne.symm hbc)
    exact ⟨hk,boundary_compare O a b c A _ ha (he a c xa xc)
      (iff_of_false hx hx') (iff_of_true hy hy') (iff_of_false hz (mt (reach_flip b c _).mp hz'))⟩
  · rintro ⟨hx,hy,hz⟩
    obtain ⟨hk,hz',hx',hy'⟩ := singleton_port b c a hbc (Ne.symm hab) (Ne.symm hac)
    exact ⟨hk,boundary_compare O a b c A _ ha (he b c xb xc)
      (iff_of_false hx (mt (reach_flip a b _).mp hx'))
      (iff_of_false hy (mt (reach_flip a c _).mp hy')) (iff_of_true hz hz')⟩
  · rintro ⟨hx,hy,hz⟩
    obtain ⟨hk,hx',hy',hz'⟩ := triple_port a b c hab hac hbc
    refine ⟨hk,boundary_compare O a b c A _ ha ?_
      (iff_of_true hx hx') (iff_of_true hy hy') (iff_of_true hz hz')⟩
    intro x y he'
    rcases mem_insert.mp he' with h | h
    · exact he a c xa xc x y (mem_singleton.mpr h)
    · exact he b c xb xc x y h

lemma exterior_mass (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (O : Finset V) (ho : ∀ x y, s(x,y) ∈ E → x ∈ O ∧ y ∈ O)
    (A I : Finset (Sym2 V)) (r : ℕ) (hd : Disjoint A E)
    (hi : CC I + r = Nat.card V ∧ ∀ x ∈ O, ∀ y ∈ O, CE x y A ↔ CE x y I)
    (F : Finset (Sym2 V) → Prop)
    (hf : ∀ K L, (∀ x ∈ O, ∀ y ∈ O, CE x y K ↔ CE x y L) →
      (F K ↔ F L)) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let g := fun (K : Finset (Sym2 V)) =>
      (if F K then q ^ CC K else 0) * ∏ i ∈ K, z i
    q ^ Nat.card V * (∑ B ∈ E.powerset, g (A ∪ B)) =
      (q ^ CC A * ∏ i ∈ A, z i) * (q^r * μ I F) := by
  intro μ g
  unfold g μ
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun B hb => ?_
  have hb' := mem_powerset.mp hb
  obtain ⟨hk,he⟩ := exterior_replace O A I B hi.2 (fun x y h => ho x y (hb' h))
  have hk' : Nat.card V + CC (A ∪ B) = CC A + r + CC (I ∪ B) := by
    have := hi.1
    omega
  by_cases hw : F (I ∪ B)
  · rw [if_pos ((hf _ _ he).mpr hw),if_pos hw,prod_union (hd.mono_right hb')]
    rw [← mul_assoc,← pow_add,hk',pow_add,pow_add]
    ring
  · rw [if_neg (mt (hf _ _ he).mp hw),if_neg hw]
    ring

omit [Finite V] [DecidableEq V] in
lemma five_patterns (a b c : V) (A : Finset (Sym2 V)) :
    let X := CE a b
    let Y := CE a c
    let Z := CE b c
    (¬ X A ∧ ¬ Y A ∧ ¬ Z A) ∨
    (X A ∧ ¬ Y A ∧ ¬ Z A) ∨
    (¬ X A ∧ Y A ∧ ¬ Z A) ∨
    (¬ X A ∧ ¬ Y A ∧ Z A) ∨
    (X A ∧ Y A ∧ Z A) := by
  intro X Y Z
  have h₁ (x : X A) (y : Y A) : Z A :=
    SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm x) y
  have h₂ (x : X A) (z : Z A) : Y A := SimpleGraph.Reachable.trans x z
  have h₃ (y : Y A) (z : Z A) : X A :=
    SimpleGraph.Reachable.trans y (SimpleGraph.Reachable.symm z)
  tauto

set_option maxHeartbeats 600000 in
/-- The five possible boundary partitions give an exact expansion
on the exterior. The extra factors of q compensate for forcing edges
that join the exposed vertices in the one-pair and all-connected cases. -/
lemma exterior_five (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (O : Finset V) (ho : ∀ x y, s(x,y) ∈ E → x ∈ O ∧ y ∈ O)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : Finset (Sym2 V)) (hd : Disjoint P E)
    (ht : ∀ x y, s(x,y) ∈ P → x ∈ O → x ∈ ({a,b,c} : Finset V))
    (F : Finset (Sym2 V) → Prop)
    (hf : ∀ K L, (∀ x ∈ O, ∀ y ∈ O, CE x y K ↔ CE x y L) →
      (F K ↔ F L)) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let ν := fun (D : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ P.powerset, (if D A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE a c
    let Z := CE b c
    let N₀ := ν (fun A => ¬ X A ∧ ¬ Y A ∧ ¬ Z A)
    let N₁ := ν (fun A => X A ∧ ¬ Y A ∧ ¬ Z A)
    let N₂ := ν (fun A => ¬ X A ∧ Y A ∧ ¬ Z A)
    let N₃ := ν (fun A => ¬ X A ∧ ¬ Y A ∧ Z A)
    let N₄ := ν (fun A => X A ∧ Y A ∧ Z A)
    let g := fun (K : Finset (Sym2 V)) =>
      (if F K then q ^ CC K else 0) * ∏ i ∈ K, z i
    q ^ Nat.card V * (∑ A ∈ (P ∪ E).powerset, g A) =
      N₀*μ ∅ F + (N₁*q)*μ {s(a,b)} F + (N₂*q)*μ {s(a,c)} F +
      (N₃*q)*μ {s(b,c)} F + (N₄*q^2)*μ {s(a,c),s(b,c)} F := by
  intro μ ν X Y Z N₀ N₁ N₂ N₃ N₄ g
  rw [separate_sum hd,mul_sum]
  unfold N₀ N₁ N₂ N₃ N₄ ν
  simp only [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun A ha => ?_
  have h := mem_powerset.mp ha
  have hp := boundary_five O a b c hab hac hbc A (fun x y hw => ht x y (h hw))
  have hg (I : Finset (Sym2 V)) (r : ℕ)
      (hi : CC I + r = Nat.card V ∧ ∀ x ∈ O, ∀ y ∈ O, CE x y A ↔ CE x y I) :
      q ^ Nat.card V * (∑ B ∈ E.powerset, g (A ∪ B)) =
        (q ^ CC A * ∏ i ∈ A, z i) * (q^r * μ I F) :=
    exterior_mass E z q O ho A I r (hd.mono_left h) hi F hf
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hp
  have hw :
    (¬ X A ∧ ¬ Y A ∧ ¬ Z A) ∨
    (X A ∧ ¬ Y A ∧ ¬ Z A) ∨
    (¬ X A ∧ Y A ∧ ¬ Z A) ∨
    (¬ X A ∧ ¬ Y A ∧ Z A) ∨
    (X A ∧ Y A ∧ Z A) := five_patterns a b c A
  rcases hw with e|e|e|e|e
  · rw [hg _ _ (h₀ e)]
    rcases e with ⟨e₁,e₂,e₃⟩
    simp [e₁,e₂,e₃]
  · rw [hg _ _ (h₁ e)]
    rcases e with ⟨e₁,e₂,e₃⟩
    simp [e₁,e₂,e₃]
    ring
  · rw [hg _ _ (h₂ e)]
    rcases e with ⟨e₁,e₂,e₃⟩
    simp [e₁,e₂,e₃]
    ring
  · rw [hg _ _ (h₃ e)]
    rcases e with ⟨e₁,e₂,e₃⟩
    simp [e₁,e₂,e₃]
    ring
  · rw [hg _ _ (h₄ e)]
    rcases e with ⟨e₁,e₂,e₃⟩
    simp [e₁,e₂,e₃]
    ring

lemma hit_mix {A B C D a b c d t : ℝ} (hc : 0 < C) (hd : 0 < D) (ht : 0 ≤ t)
    (hu : A*c ≤ a*C) (hv : B*d ≤ b*D) (he : A*D ≤ B*C) (hy : c*D ≤ d*C) :
    (A+t*B)*(c+t*d) ≤ (a+t*b)*(C+t*D) := by
  have hm : A*d+B*c ≤ a*D+b*C := by
    apply le_of_mul_le_mul_left _ (mul_pos hc hd)
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg D),
      mul_le_mul_of_nonneg_left hv (sq_nonneg C),
      mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hy)]
  linarith only [hu,mul_le_mul_of_nonneg_left hv (sq_nonneg t),mul_le_mul_of_nonneg_left hm ht]

omit [Finite V] in
lemma hit_edge (a b c : V) (I : Finset (Sym2 V)) :
    CE a c (insert s(a,b) I) ↔ CE a c I ∨ CE b c I := by
  rw [conn_add_edge]
  exact ⟨fun h => h.elim Or.inl (fun h => h.elim
    (fun h => Or.inr (SimpleGraph.Reachable.symm h.2))
    (fun h => Or.inl (SimpleGraph.Reachable.symm h.2))),
    fun h => h.elim Or.inl (fun h => Or.inr (Or.inl
      ⟨SimpleGraph.Reachable.rfl,SimpleGraph.Reachable.symm h⟩))⟩

set_option maxHeartbeats 600000 in
/-- Wiring a two-vertex target decreases its hitting probability.
After the no-hit comparison in OpenAI, Self-dual random-cluster
interfaces below one, Section 3 (September 23, 2026). -/
lemma hit_target (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b c : V) :
    let μ := fun (H I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let Z := fun H I => μ H I (fun _ => True)
    let W := fun A => CE a c (insert s(a,b) A)
    Z E I * μ E (insert s(a,b) I) (CE a c) ≤
      μ E I W * Z E (insert s(a,b) I) := by
  intro μ Z W
  induction E using Finset.strongInductionOn generalizing I with
  | _ E ih =>
    let J := insert s(a,b) I
    by_cases h : ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u J
    · obtain ⟨e,he,u,v,rfl,hu⟩ := h
      let F := E.erase s(u,v)
      have hh : F ⊂ E := erase_ssubset he
      have hf : ∀ i ∈ F, 0 ≤ z i := fun i h => hz i (hh.1 h)
      have hp := (pin_pos F z q hq hf).1
      have h₀ := ih F hh hf I
      have h₁ := ih F hh hf (insert s(u,v) I)
      rw [insert_comm s(a,b)] at h₁
      have hy := pin_mono F z q hq hq' hf a c u v J hu
      have he' : Z F I * Z F (insert s(u,v) J) ≤ Z F (insert s(u,v) I) * Z F J := by
        simp only [Z,μ,if_pos trivial,J,insert_comm s(u,v) s(a,b)]
        rw [mul_comm _ (∑ A ∈ F.powerset, q ^ CC (insert s(a,b) I ∪ A) * ∏ i ∈ A, z i)]
        rcases (hit_edge a b u I).mp hu with h|h
        · exact incident_background F z q hq hq'.le hf I a b u v h
        rw [show s(a,b) = s(b,a) from Sym2.eq_swap]
        exact incident_background F z q hq hq'.le hf I b a u v h
      have hs (L) (X : Finset (Sym2 V) → Prop) :
          μ E L X = μ F L X + z s(u,v) * μ F (insert s(u,v) L) X := by
        calc
          _ = μ (insert s(u,v) F) L X := by rw [show insert s(u,v) F = E from insert_erase he]
          _ = _ := by
            unfold μ
            rw [edge_sum_insert F z (fun A => if X (L ∪ A) then q ^ CC (L ∪ A) else 0)
              (notMem_erase _ _)]
            simp only [union_insert,insert_union]
      simp only [Z,hs]
      exact hit_mix (hp _) (hp _) (hz _ he) h₀ h₁ he' hy
    have hc (A) (ha : A ∈ E.powerset) :
        CE a c (J ∪ A) ↔ CE a c J :=
      ⟨no_exit J E a h (mem_powerset.mp ha),inc_conn subset_union_left⟩
    have hc₀ (A) (ha : A ∈ E.powerset) : W (I ∪ A) ↔ CE a c J := by
      simpa only [W, J, insert_union] using hc A ha
    have hw : μ E I W = if CE a c J then Z E I else 0 := by
      split
      · next h' =>
        refine sum_congr rfl fun A ha => ?_
        simp only [if_pos ((hc₀ A ha).mpr h'),if_pos trivial]
      · next h' =>
        refine sum_eq_zero fun A ha => ?_
        simp only [if_neg (mt (hc₀ A ha).mp h'),zero_mul]
    have hw' : μ E J (CE a c) = if CE a c J then Z E J else 0 := by
      split
      · next h' =>
        refine sum_congr rfl fun A ha => ?_
        simp only [if_pos ((hc A ha).mpr h'),if_pos trivial]
      · next h' =>
        refine sum_eq_zero fun A ha => ?_
        simp only [if_neg (mt (hc A ha).mp h'),zero_mul]
    rw [hw,hw']
    split <;> simp [J]

lemma hit_corr (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c : V) :
    let ν := fun (D : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if D A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let H := fun A => CE a c (insert s(a,b) A)
    ν X * ν H ≤ ν (fun A => X A ∧ H A) * ν (fun _ => True) := by
  intro ν X H
  let W := fun (D : Finset (Sym2 V) → Prop) =>
    ∑ A ∈ E.powerset, (if D A then q ^ CC (insert s(a,b) A) else 0) * ∏ i ∈ A, z i
  have he (D) : q * W D = ν D - (1-q) * ν (fun A => X A ∧ D A) := by
    unfold W ν X
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun A ha => ?_
    have ht := count_insert A a b
    by_cases h : CE a b A
    · rw [if_pos h,add_zero] at ht
      rw [ht]
      by_cases hw : D A <;> simp [h,hw]; ring
    rw [if_neg h] at ht
    rw [← ht,pow_succ]
    by_cases hw : D A <;> simp [h,hw]; ring
  have h : ν (fun _ => True) * W H ≤ ν H * W (fun _ => True) := by
    simpa only [ν,W,H,insert_union,empty_union,if_pos trivial] using hit_target E z q hq hq' hz ∅ a b c
  have h' := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_left_comm,he,mul_left_comm q,he] at h'
  simp only [and_true] at h'
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq')
  linarith only [h']

set_option maxHeartbeats 600000 in
lemma hit_triangle (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c : V) :
    let ν := fun (D : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if D A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE a c
    let Z := CE b c
    let d := ν (fun A => ¬ X A ∧ ¬ Y A ∧ ¬ Z A)
    let x := ν (fun A => X A ∧ ¬ Y A ∧ ¬ Z A)
    let y := ν (fun A => ¬ X A ∧ Y A ∧ ¬ Z A)
    let w := ν (fun A => ¬ X A ∧ ¬ Y A ∧ Z A)
    let t := ν (fun A => X A ∧ Y A ∧ Z A)
    x*(y+w) ≤ d*t := by
  intro ν X Y Z d x y w t
  let H := fun A => CE a c (insert s(a,b) A)
  have he : ν X = x+t ∧ ν H = y+w+t ∧ ν (fun A => X A ∧ H A) = t ∧
      ν (fun _ => True) = d+x+y+w+t := by
    unfold d x y w t ν X H Y Z
    simp only [← sum_add_distrib]
    refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩
    all_goals
      intro A _
      rcases five_patterns a b c A with ⟨h,i,j⟩|⟨h,i,j⟩|⟨h,i,j⟩|⟨h,i,j⟩|⟨h,i,j⟩ <;>
        simp [hit_edge,h,i,j]
  have h : ν X * ν H ≤ ν (fun A => X A ∧ H A) * ν (fun _ => True) :=
    hit_corr E z q hq hq' hz a b c
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2] at h
  linarith only [h]

lemma cut_iff (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) (a b c d : V) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d ↔
      μ E (fun F => ¬ CE a b F ∧ CE c d F) * μ E (fun _ => True) ≤
      μ E (fun F => ¬ CE a b F) * μ E (CE c d) := by
  intro μ M
  let τ := fun (D : Finset (Sym2 V) → Prop) =>
    ∑ A ∈ E.powerset, (if D (∅ ∪ A) then q ^ CC (∅ ∪ A) else 0) * ∏ i ∈ A, z i
  have he (D) : μ E D = τ D := by simp only [μ,τ,empty_union]
  unfold M
  rw [he,he,he (fun A => CE a b A ∧ CE c d A),
    he (fun _ => True),he (fun A => ¬ CE a b A ∧ CE c d A),
    he (fun A => ¬ CE a b A)]
  exact (pin_miss E z q a b c d ∅).symm

lemma piece_apply (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b c d : V)
    (P : Finset (Sym2 V)) (hz' : ∀ i ∈ P, 0 ≤ z i) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    let τ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let ν := fun (D : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ P.powerset, (if D A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let X := CE a b
    let Y := CE a c
    let Z := CE b c
    let N₀ := ν (fun A => ¬ X A ∧ ¬ Y A ∧ ¬ Z A)
    let N₁ := ν (fun A => X A ∧ ¬ Y A ∧ ¬ Z A)
    let N₂ := ν (fun A => ¬ X A ∧ Y A ∧ ¬ Z A)
    let N₃ := ν (fun A => ¬ X A ∧ ¬ Y A ∧ Z A)
    let N₄ := ν (fun A => X A ∧ Y A ∧ Z A)
    let N := fun F =>
      N₀*τ ∅ F + (N₁*q)*τ {s(a,b)} F + (N₂*q)*τ {s(a,c)} F +
      (N₃*q)*τ {s(b,c)} F + (N₄*q^2)*τ {s(a,c),s(b,c)} F
    M E a b c d →
    N (fun F => ¬ X F ∧ CE c d F) * N (fun _ => True) ≤
      N (fun F => ¬ X F) * N (CE c d) := by
  intro μ M τ ν X Y Z N₀ N₁ N₂ N₃ N₄ N h
  have hn (D) : 0 ≤ ν D := by
    refine sum_nonneg fun A ha => mul_nonneg ?_
      (prod_nonneg fun i hi => hz' i (mem_powerset.mp ha hi))
    split <;> first | exact pow_nonneg hq.le _ | exact le_rfl
  have hs₀ : 0 ≤ N₀ := hn _
  have hs₁ : 0 ≤ N₁ := hn _
  have hs₂ : 0 ≤ N₂ := hn _
  have hs₃ : 0 ≤ N₃ := hn _
  have hs₄ : 0 ≤ N₄ := hn _
  have hw (i j k : V) :
      ν (fun A => CE i j A ∧ ¬ CE i k A ∧ ¬ CE j k A) *
        (ν (fun A => ¬ CE i j A ∧ CE i k A ∧ ¬ CE j k A) +
        ν (fun A => ¬ CE i j A ∧ ¬ CE i k A ∧ CE j k A)) ≤
      ν (fun A => ¬ CE i j A ∧ ¬ CE i k A ∧ ¬ CE j k A) *
        ν (fun A => CE i j A ∧ CE i k A ∧ CE j k A) :=
    hit_triangle P z q hq hq' hz' i j k
  have h₁ : N₁*(N₂+N₃) ≤ N₀*N₄ := hit_triangle P z q hq hq' hz' a b c
  have h₂ : N₂*(N₁+N₃) ≤ N₀*N₄ := by
    simpa only [N₀,N₁,N₂,N₃,N₄,X,Y,Z,reach_flip c b,and_comm,and_left_comm,and_assoc] using
      hw a c b
  have h₃ : N₃*(N₁+N₂) ≤ N₀*N₄ := by
    simpa only [N₀,N₁,N₂,N₃,N₄,X,Y,Z,reach_flip b a,reach_flip c a,and_comm,and_left_comm,and_assoc] using
      hw b c a
  have hg {a b c : ℝ} (h : a*(b+c) ≤ N₀*N₄) :
      a*q*(b*q+c*q) ≤ N₀*(N₄*q^2) := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg q)]
  have he := (empty_pins E z q a b c d).mpr h
  have hc := (pin_miss E z q a b c d ∅).mpr he
  exact pin_mixture E z q hq hq' hz a b c d hs₀ (mul_nonneg hs₁ hq.le) (mul_nonneg hs₂ hq.le)
    (mul_nonneg hs₃ hq.le) (mul_nonneg hs₄ (sq_nonneg q)) ⟨hg h₁,hg h₂,hg h₃⟩ hc

set_option maxHeartbeats 600000 in
/-- Removing or restoring an arbitrarily large graph attached at three
marks. The five boundary masses automatically obey the hitting bounds. -/
lemma piece_sign (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b c d : V)
    (O : Finset V) (ho : ∀ x y, s(x,y) ∈ E → x ∈ O ∧ y ∈ O)
    (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) (hd' : d ∈ O)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : Finset (Sym2 V)) (hd : Disjoint P E)
    (ht : ∀ x y, s(x,y) ∈ P → x ∈ O → x ∈ ({a,b,c} : Finset V))
    (hz' : ∀ i ∈ P, 0 ≤ z i) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d → M (P ∪ E) a b c d := by
  intro μ M h
  let ν := fun (D : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ P.powerset, (if D A then q ^ CC A else 0) * ∏ i ∈ A, z i
  let X := CE a b
  let Y := CE a c
  let Z := CE b c
  let N₀ := ν (fun A => ¬ X A ∧ ¬ Y A ∧ ¬ Z A)
  let N₁ := ν (fun A => X A ∧ ¬ Y A ∧ ¬ Z A)
  let N₂ := ν (fun A => ¬ X A ∧ Y A ∧ ¬ Z A)
  let N₃ := ν (fun A => ¬ X A ∧ ¬ Y A ∧ Z A)
  let N₄ := ν (fun A => X A ∧ Y A ∧ Z A)
  let τ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
  let N := fun F =>
      N₀*τ ∅ F + (N₁*q)*τ {s(a,b)} F + (N₂*q)*τ {s(a,c)} F +
      (N₃*q)*τ {s(b,c)} F + (N₄*q^2)*τ {s(a,c),s(b,c)} F
  have hm :
    N (fun F => ¬ X F ∧ CE c d F) * N (fun _ => True) ≤
      N (fun F => ¬ X F) * N (CE c d) := piece_apply E z q hq hq' hz a b c d P hz' h
  have he (F : Finset (Sym2 V) → Prop)
    (hf : ∀ K L, (∀ x ∈ O, ∀ y ∈ O, CE x y K ↔ CE x y L) →
      (F K ↔ F L)) :
      q ^ Nat.card V * μ (P ∪ E) F = N F :=
    exterior_five E z q O ho a b c hab hac hbc P hd ht F hf
  let L := CE c d
  let R := fun F => ¬ X F ∧ L F
  let S := fun F => ¬ X F
  have hR : q ^ Nat.card V * μ (P ∪ E) R = N R :=
    he R (fun _ _ h => and_congr (not_congr (h a ha b hb)) (h c hc d hd'))
  have hS : q ^ Nat.card V * μ (P ∪ E) S = N S :=
    he S (fun _ _ h => not_congr (h a ha b hb))
  have hL : q ^ Nat.card V * μ (P ∪ E) L = N L :=
    he L (fun _ _ h => h c hc d hd')
  have hT := he (fun _ => True) (fun _ _ _ => Iff.rfl)
  apply (cut_iff (P ∪ E) z q a b c d).mpr
  change μ (P ∪ E) R * μ (P ∪ E) (fun _ => True) ≤ μ (P ∪ E) S * μ (P ∪ E) L
  have hw := pow_pos hq (Nat.card V)
  apply le_of_mul_le_mul_left _ (mul_pos hw hw)
  rw [mul_mul_mul_comm _ _ (μ _ R),mul_mul_mul_comm _ _ (μ _ S),hR,hT,hS,hL]
  exact hm

end

section
/-- A three-terminal replacement theorem. Let P be a piece for which
every vertex shared with the remainder belongs to the three marks a,b,c
and which avoids the fourth mark d. All edge activities may be different. -/
theorem correlation_three_piece {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : Finset (Sym2 V)) (hp : P ⊆ G.edgeFinset) (O : Finset V)
    (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) (hd' : d ∈ O)
    (ho : ∀ x y, s(x,y) ∈ G.edgeFinset \ P → x ∈ O ∧ y ∈ O)
    (ht : ∀ x y, s(x,y) ∈ P → x ∈ O → x ∈ ({a,b,c} : Finset V)) :
    CorrelationInequality (G.deleteEdges ↑P) q z a b c d →
    CorrelationInequality G q z a b c d := by
  intro h
  have he := (graph_corr_iff _ _ _ _ _ _ _).mp h
  rw [SimpleGraph.edgeFinset_deleteEdges] at he
  apply (graph_corr_iff _ _ _ _ _ _ _).mpr
  have hp' : Disjoint P (G.edgeFinset \ P) :=
    Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hl (e) (hw : e ∈ G.edgeFinset) : 0 ≤ z e := (hz e (SimpleGraph.mem_edgeFinset.mp hw)).le
  have hh := piece_sign (G.edgeFinset \ P) z q hq hq' (fun e h => hl e (mem_sdiff.mp h).1)
    a b c d O ho ha hb hc hd' hab hac hbc P hp' ht (fun e h => hl e (hp h)) he
  rw [union_sdiff_of_subset hp] at hh
  exact hh

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma arm_join (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (v a b c d : V)
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : ∀ x, s(v,x) ∉ E)
    (P : Finset (Sym2 V)) (hz' : ∀ i ∈ P, 0 ≤ z i)
    (hp : P ⊆ {s(v,a),s(v,b),s(v,c)}) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d → M (P ∪ E) a b c d := by
  intro μ M h
  let : Fintype V := Fintype.ofFinite V
  let O := (univ : Finset V).erase v
  have he (x : V) : x ∈ O ↔ x ≠ v := by simp [O]
  have ho (x y) (hw : s(x,y) ∈ E) : x ∈ O ∧ y ∈ O := by
    rw [he,he]
    constructor
    · rintro rfl; exact hv _ hw
    · rintro rfl; exact hv x (Sym2.eq_swap ▸ hw)
  have he' : Disjoint P E := by
    apply Finset.disjoint_left.mpr
    intro e h h'
    have hh := hp h
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl <;> exact hv _ h'
  have ht (x y) (hw : s(x,y) ∈ P) (hx : x ∈ O) : x ∈ ({a,b,c} : Finset V) := by
    have hh := hp hw
    have hn := (he x).mp hx
    simp only [mem_insert,mem_singleton,Sym2.eq_iff] at hh ⊢
    grind
  exact piece_sign E z q hq hq' hz a b c d O ho ((he _).mpr ha) ((he _).mpr hb)
    ((he _).mpr hc) ((he _).mpr hd) hab hac hbc P he' ht hz' h

lemma arm_any (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (v a b c d : V)
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hv : ∀ x, s(v,x) ∉ E)
    (P : Finset (Sym2 V)) (hz' : ∀ i ∈ P, 0 ≤ z i)
    (hp : P ⊆ {s(v,a),s(v,b),s(v,c),s(v,d)})
    (hn : s(v,a) ∉ P ∨ s(v,b) ∉ P ∨ s(v,c) ∉ P ∨ s(v,d) ∉ P) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M E a b c d → M (P ∪ E) a b c d := by
  intro μ M h
  have hh (e) (hw : e ∈ P) : e = s(v,a) ∨ e = s(v,b) ∨ e = s(v,c) ∨ e = s(v,d) := by
    simpa only [mem_insert,mem_singleton] using hp hw
  rcases hn with h₀|h₀|h₀|h₀
  · have h₁ : M E c d b a :=
      (same_pair _ _ _ (u:=c) (v:=d) (s':=b) (t:=a) rfl Sym2.eq_swap).mp
        ((swap_pair E z q a b c d).mp h)
    apply (swap_pair _ z q a b c d).mpr
    apply (same_pair _ _ _ (u:=c) (v:=d) (s':=b) (t:=a) rfl Sym2.eq_swap).mpr
    refine arm_join E z q hq hq' hz v c d b a hc hd hb ha hcd (Ne.symm hbc) (Ne.symm hbd)
      hv P hz' ?_ h₁
    intro e he
    have := hh e he
    simp only [mem_insert,mem_singleton]; grind
  · apply (swap_pair _ z q a b c d).mpr
    refine arm_join E z q hq hq' hz v c d a b hc hd ha hb hcd (Ne.symm hac) (Ne.symm had)
      hv P hz' ?_ ((swap_pair _ z q a b c d).mp h)
    intro e he
    have := hh e he
    simp only [mem_insert,mem_singleton]; grind
  · have hs (F) : M F a b c d ↔ M F a b d c := same_pair _ _ _ rfl Sym2.eq_swap
    apply (hs _).mpr
    refine arm_join E z q hq hq' hz v a b d c ha hb hd hc hab had hbd hv P hz' ?_ ((hs _).mp h)
    intro e he
    have := hh e he
    simp only [mem_insert,mem_singleton]; grind
  · refine arm_join E z q hq hq' hz v a b c d ha hb hc hd hab hac hbc hv P hz' ?_ h
    intro e he
    have := hh e he
    simp only [mem_insert,mem_singleton]; grind

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma arm_induct (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (W : Finset V) (hw : ∀ v ∈ W, v ∉ ({a,b,c,d} : Finset V))
    (harms : ∀ v ∈ W, ∀ u, s(v,u) ∈ E → u ∈ ({a,b,c,d} : Finset V))
    (hmiss : ∀ v ∈ W, ∃ u ∈ ({a,b,c,d} : Finset V), s(v,u) ∉ E) :
    let μ := fun (H : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X A then q ^ CC A else 0) * ∏ i ∈ A, z i
    let M := fun (H : Finset (Sym2 V)) (a b c d : V) =>
      μ H (CE a b) * μ H (CE c d) ≤
        μ H (fun A => CE a b A ∧ CE c d A) * μ H (fun _ => True)
    M (E.filter (fun i => ∀ x ∈ i, x ∉ W)) a b c d → M E a b c d := by
  intro μ M
  induction W using Finset.induction_on with
  | empty => simp
  | @insert v W hv ih =>
    intro h
    apply ih (fun x hx => hw x (mem_insert_of_mem hx))
      (fun x hx => harms x (mem_insert_of_mem hx)) (fun x hx => hmiss x (mem_insert_of_mem hx))
    let F := E.filter (fun i => ∀ x ∈ i, x ∉ insert v W)
    let L := E.filter (fun i => ∀ x ∈ i, x ∉ W)
    let P := L \ F
    have hh := hw v (mem_insert_self _ _)
    have ha : a ≠ v := by rintro rfl; simp at hh
    have hb : b ≠ v := by rintro rfl; simp at hh
    have hc : c ≠ v := by rintro rfl; simp at hh
    have hd : d ≠ v := by rintro rfl; simp at hh
    have hf : F ⊆ L := by
      intro i hi
      obtain ⟨he,h'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨he,fun x hx h₀ => h' x hx (mem_insert_of_mem h₀)⟩
    have hf' : L ⊆ E := filter_subset _ _
    have hp : P ⊆ E := sdiff_subset.trans hf'
    have hm (x) : s(v,x) ∉ F := fun he => (mem_filter.mp he).2 v
      (Sym2.mem_mk_left _ _) (mem_insert_self _ _)
    have h₀ : P ⊆ {s(v,a),s(v,b),s(v,c),s(v,d)} := by
      intro i hi
      obtain ⟨he,hn⟩ := mem_sdiff.mp hi
      obtain ⟨he',hl⟩ := mem_filter.mp he
      have hy : v ∈ i := by
        by_contra hn'
        apply hn
        refine mem_filter.mpr ⟨he',fun x hx h' => ?_⟩
        rcases mem_insert.mp h' with rfl | hw'
        · exact hn' hx
        · exact hl x hx hw'
      obtain ⟨x,rfl⟩ : ∃ x, i = s(v,x) := by
        induction i using Sym2.ind with
        | _ u w =>
          rcases Sym2.mem_iff.mp hy with rfl|rfl
          · exact ⟨w,rfl⟩
          · exact ⟨u,Sym2.eq_swap⟩
      have hx := harms v (mem_insert_self _ _) x he'
      simp only [mem_insert,mem_singleton] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl <;> simp
    have h₁ : s(v,a) ∉ P ∨ s(v,b) ∉ P ∨ s(v,c) ∉ P ∨ s(v,d) ∉ P := by
      obtain ⟨x,hx,hn⟩ := hmiss v (mem_insert_self _ _)
      have hn' : s(v,x) ∉ P := fun hw' => hn (hp hw')
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> tauto
    have hr : M (P ∪ F) a b c d :=
      arm_any F z q hq hq' (fun i hi => hz i (hf' (hf hi))) v a b c d ha hb hc hd
        hab hac had hbc hbd hcd hm P (fun i hi => hz i (hp hi)) h₀ h₁ h
    rw [show P ∪ F = L from sdiff_union_of_subset hf] at hr
    exact hr

end

section
/-- Vertices outside the four marks whose neighbors lie among at most
three of those marks may all be removed before proving correlation. -/
theorem correlation_restore_stars {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (W : Finset V) (hw : ∀ v ∈ W, v ∉ ({a,b,c,d} : Finset V))
    (harms : ∀ v ∈ W, ∀ u, s(v,u) ∈ G.edgeFinset → u ∈ ({a,b,c,d} : Finset V))
    (hmiss : ∀ v ∈ W, ∃ u ∈ ({a,b,c,d} : Finset V), s(v,u) ∉ G.edgeFinset)
    (h : CorrelationInequality
      (G.deleteEdges ↑(G.edgeFinset \ (G.edgeFinset.filter (fun i => ∀ x ∈ i, x ∉ W)))) q z a b c d) :
    CorrelationInequality G q z a b c d := by
  apply (graph_corr_iff _ _ _ _ _ _ _).mpr
  apply arm_induct G.edgeFinset z q hq hq' (fun i hi => (hz i (SimpleGraph.mem_edgeFinset.mp hi)).le)
    a b c d hab hac had hbc hbd hcd W hw harms hmiss
  have he := (graph_corr_iff _ _ _ _ _ _ _).mp h
  have he' : G.edgeFinset \ (G.edgeFinset \ (G.edgeFinset.filter (fun i => ∀ x ∈ i, x ∉ W))) =
      G.edgeFinset.filter (fun i => ∀ x ∈ i, x ∉ W) := by
    ext x; simp
  rw [SimpleGraph.edgeFinset_deleteEdges,he'] at he
  exact he

end

section
variable {α : Type*}

lemma sparse_bits (S : Finset α) (h : α → ℕ)
    (hi : ∀ a ∈ S, ∀ b ∈ S, h a = h b → a = b) (i : ℕ) :
    Nat.testBit (∑ a ∈ S, (2:ℕ) ^ h a) i = true ↔ ∃ a ∈ S, h a = i := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases hn : S.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨a,ha,hm⟩ := exists_max_image S h hn
    have hh := ih (S.erase a) (erase_ssubset ha)
      (fun x hx y hy => hi x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    have ht : (∑ b ∈ S.erase a, (2:ℕ)^h b) < 2 ^ h a := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨b,hb,rfl⟩ := (hh j).mp he
      have hb' := mem_of_mem_erase hb
      exact (mem_erase.mp hb).1 (hi b hb' a ha (le_antisymm (hm _ hb') hj))
    rw [← sum_erase_add _ _ ha,← Nat.or_two_pow_eq_add_of_lt ht,Nat.testBit_or,
      Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,hh]
    simp only [mem_erase]
    grind

lemma unique_mask {S : Finset α} (g : α → ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b)
    {A B : Finset α} (ha : A ⊆ S) (hb : B ⊆ S)
    (he : (∑ a ∈ A, (2:ℕ) ^ g a) = ∑ b ∈ B, (2:ℕ) ^ g b) : A = B := by
  ext x
  have ha' := sparse_bits A g (fun a h₁ b h₂ => h _ (ha h₁) _ (ha h₂)) (g x)
  have hb' := sparse_bits B g (fun a h₁ b h₂ => h _ (hb h₁) _ (hb h₂)) (g x)
  rw [he,hb'] at ha'
  constructor
  · intro hx
    obtain ⟨b,hb',e⟩ := ha'.mpr ⟨x,hx,rfl⟩
    exact h b (hb hb') x (ha hx) e ▸ hb'
  · intro hx
    obtain ⟨a,ha',e⟩ := ha'.mp ⟨x,hx,rfl⟩
    exact h a (ha ha') x (hb hx) e ▸ ha'

lemma packed_range (b n : ℕ) (hb : 1 < b) :
    (b ^ n - 1) / (b - 1) = ∑ i ∈ range n, b ^ i := by
  have hh : (∑ i ∈ range n, b ^ i) * (b-1) + 1 = b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,pow_succ]
      have h : b ^ n * (b-1) + b ^ n = b ^ n * b := by
        simpa [Nat.sub_add_cancel (show 1 ≤ b by omega)] using
          (mul_add (b ^ n) (b-1) 1).symm
      omega
  rw [← hh, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

lemma packed_total (S : Finset α) (h : α → ℕ) (k : ℕ) (hk : 0 < k)
    (hi : ∀ a ∈ S, ∀ b ∈ S, h a = h b → a = b) (hb : ∀ a ∈ S, h a < S.card) :
    let b := 2 ^ k
    (b ^ (2 ^ S.card : ℕ) - 1) / (b - 1) =
      ∑ A ∈ S.powerset, (2:ℕ) ^ (k * ∑ a ∈ A, (2:ℕ) ^ h a) := by
  intro b
  let f (A : Finset α) := ∑ a ∈ A, (2:ℕ) ^ h a
  have hf : Set.InjOn f (↑S.powerset) := fun _ hA _ hB he =>
    unique_mask h hi (mem_powerset.mp hA) (mem_powerset.mp hB) he
  have hh : S.powerset.image f ⊆ range (2 ^ S.card) := by
    intro j hj
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hj
    have ha := mem_powerset.mp hA
    apply mem_range.mpr
    apply Nat.lt_pow_two_of_testBit
    intro i hi'
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨a,ha',rfl⟩ := (sparse_bits A h
      (fun x hx y hy => hi x (ha hx) y (ha hy)) i).mp he
    exact (hb a (ha ha')).not_ge hi'
  have he := eq_of_subset_of_card_le hh (by rw [card_range,card_image_iff.mpr hf,card_powerset])
  rw [packed_range b _ (Nat.one_lt_pow hk.ne' (by decide)), ← he, sum_image hf]
  simp only [f,b,pow_mul]

lemma packed_mod (S : Finset α) (h : α → ℕ) (k : ℕ) (hk : S.card < 2 ^ k - 1) :
    (∑ a ∈ S, (2:ℕ) ^ (k * h a)) % (2 ^ k - 1) = S.card := by
  let b := 2 ^ k
  have hh : b ≡ 1 [MOD b-1] := by
    have he : b = 1 + (b-1) := by have : 0 < b := Nat.pow_pos (by decide); omega
    change b % (b-1) = 1 % (b-1)
    conv_lhs => lhs; rw [he]
    rw [Nat.add_mod_right]
  have hm : (∑ a ∈ S, b ^ h a) ≡ S.card [MOD b-1] := by
    clear hk
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a S ha ih =>
      rw [sum_insert ha,card_insert_of_notMem ha,add_comm S.card]
      exact (show b ^ h a ≡ 1 [MOD b-1] by simpa using hh.pow (h a)).add ih
  rw [← Nat.mod_eq_of_lt hk]
  simpa only [Nat.ModEq,b,pow_mul] using hm

end

section
variable {α : Type*} [DecidableEq α]

lemma input_bits (S : Finset α) (h : α → ℕ) (k : ℕ) (hk : 0 < k)
    (hi : ∀ a ∈ S, ∀ b ∈ S, h a = h b → a = b) (hb : ∀ a ∈ S, h a < S.card)
    (A : Finset α) (ha : A ⊆ S) :
    let b := 2 ^ k
    let full := (b ^ (2 ^ S.card : ℕ) - 1) / (b - 1)
    let w := k * ∑ a ∈ A, (2:ℕ) ^ h a
    full.testBit w = true ∧
    ∀ e ∈ S, (full / (b ^ ((2:ℕ) ^ h e) + 1)).testBit w = true ↔ e ∉ A := by
  intro b full w
  let f (A : Finset α) := k * ∑ a ∈ A, (2:ℕ) ^ h a
  have he : full = ∑ A ∈ S.powerset, (2:ℕ) ^ f A := packed_total S h k hk hi hb
  have hf (C D : Finset α) (hc : C ⊆ S) (hd : D ⊆ S) (h : f C = f D) : C = D :=
    unique_mask _ hi hc hd (Nat.eq_of_mul_eq_mul_left hk h)
  constructor
  · rw [he,sparse_bits _ f
      (fun C hc D hd => hf C D (mem_powerset.mp hc) (mem_powerset.mp hd))]
    exact ⟨A,mem_powerset.mpr ha,rfl⟩
  intro e hm
  let T := S.erase e
  have ht : T ⊆ S := erase_subset _ _
  have hn : e ∉ T := notMem_erase _ _
  have hx : full / (b ^ ((2:ℕ) ^ h e) + 1) = ∑ B ∈ T.powerset, (2:ℕ) ^ f B := by
    have hu : full = (b ^ ((2:ℕ) ^ h e) + 1) * ∑ B ∈ T.powerset, (2:ℕ) ^ f B := by
      rw [he,show S = insert e T from (insert_erase hm).symm,sum_powerset_insert hn,
        add_mul,one_mul,add_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun B hB => ?_
      have heB : e ∉ B := fun h => hn (mem_powerset.mp hB h)
      dsimp only [b,f]
      rw [sum_insert heB,mul_add,pow_add,pow_mul 2 k]
    rw [hu,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  rw [hx,sparse_bits _ f (fun C hc D hd =>
    hf C D ((mem_powerset.mp hc).trans ht) ((mem_powerset.mp hd).trans ht))]
  constructor
  · rintro ⟨B,hB,h⟩
    rw [← hf B A ((mem_powerset.mp hB).trans ht) ha h]
    exact fun he => hn (mem_powerset.mp hB he)
  · intro hnA
    exact ⟨A,mem_powerset.mpr (subset_erase.mpr ⟨ha,hnA⟩),rfl⟩

omit [DecidableEq α] in
lemma output_bits (S : Finset α) (h : α → ℕ) (k : ℕ) (hk : 0 < k)
    (hi : ∀ a ∈ S, ∀ b ∈ S, h a = h b → a = b) (hb : ∀ a ∈ S, h a < S.card)
    (hc : 2 ^ S.card < 2 ^ k - 1) (t : ℕ) :
    let b := 2 ^ k
    let full := (b ^ (2 ^ S.card : ℕ) - 1) / (b - 1)
    let f (A : Finset α) := k * ∑ a ∈ A, (2:ℕ) ^ h a
    (full &&& t) % (b - 1) = (S.powerset.filter fun A => t.testBit (f A)).card := by
  intro b full f
  let T := S.powerset.filter fun A => t.testBit (f A)
  have he : full = ∑ A ∈ S.powerset, (2:ℕ) ^ f A := packed_total S h k hk hi hb
  have hf (C : Finset α) (hc : C ∈ S.powerset) (D : Finset α) (hd : D ∈ S.powerset)
      (h : f C = f D) : C = D :=
    unique_mask _ hi (mem_powerset.mp hc) (mem_powerset.mp hd) (Nat.eq_of_mul_eq_mul_left hk h)
  have ht : full &&& t = ∑ A ∈ T, (2:ℕ) ^ f A := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [he,Nat.testBit_and,Bool.and_eq_true,sparse_bits _ _ hf,sparse_bits _ f
      (fun C hc D hd => hf C (mem_filter.mp hc).1 D (mem_filter.mp hd).1)]
    constructor
    · rintro ⟨⟨A,ha,rfl⟩,h⟩
      exact ⟨A,mem_filter.mpr ⟨ha,h⟩,rfl⟩
    · rintro ⟨A,ha,rfl⟩
      exact ⟨⟨A,(mem_filter.mp ha).1,rfl⟩,(mem_filter.mp ha).2⟩
  rw [ht]
  exact packed_mod T (fun A => ∑ a ∈ A, (2:ℕ)^h a) k
    (lt_of_le_of_lt (card_filter_le _ _) (by rwa [card_powerset]))

end

section
variable {V : Type*} [DecidableEq V] [Finite V] {m : ℕ}

lemma range_packed_step (f : Fin m → V) (E A : Finset (Sym2 V))
    (full u nr : ℕ) (hu : full.testBit u = true)
    (e : Fin m × Fin m) (he : s(f e.1,f e.2) ∉ E)
    (hn : nr.testBit u = true ↔ s(f e.1,f e.2) ∉ A) (z : (Fin m → Fin m → ℕ) × (Fin m → Fin m → ℕ) × (ℕ → ℕ)) :
    let join := fun (e : Fin m × Fin m) (w : ℕ) (g : Fin m → Fin m → ℕ) i j =>
      g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
    let r := z.1
    let b := z.2.1
    let rr := full ^^^ nr
    let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
    let res := (join e rr r,join e nr b,fun j => (if j = 0 then 0 else z.2.2 (j - 1)) ||| (ok &&& z.2.2 j))
    let H := insert s(f e.1,f e.2) E
    (
    let R := E ∩ A
    let B := E \ A
    (∀ i j, (z.1 i j).testBit u = true ↔ CE (f i) (f j) R) ∧
    (∀ i j, (z.2.1 i j).testBit u = true ↔ CE (f i) (f j) B) ∧
    (∀ j, (z.2.2 j).testBit u = true ↔
      E.card + CC R + CC B ≤ 2 * Nat.card V + j)) →
    let R := H ∩ A
    let B := H \ A
    (∀ i j, (res.1 i j).testBit u = true ↔ CE (f i) (f j) R) ∧
    (∀ i j, (res.2.1 i j).testBit u = true ↔ CE (f i) (f j) B) ∧
    (∀ j, (res.2.2 j).testBit u = true ↔
      H.card + CC R + CC B ≤ 2 * Nat.card V + j) := by
  intro join r b rr ok res H hz
  dsimp only at hz
  obtain ⟨hr,hb,ht⟩ := hz
  have hc := card_insert_of_notMem he
  have hh : 2 * Nat.card V ≤ E.card + CC (E ∩ A) + CC (E \ A) := by
    have h₁ := rank_size (E ∩ A)
    have h₂ := rank_size (E \ A)
    have h₃ := card_sdiff_add_card_inter E A
    omega
  intro R B
  by_cases ha : s(f e.1,f e.2) ∈ A
  · have hR : R = insert s(f e.1,f e.2) (E ∩ A) := insert_inter_of_mem ha
    have hB : B = E \ A := insert_sdiff_of_mem E ha
    have h₀ : nr.testBit u = false := Bool.eq_false_iff.mpr (fun h => hn.mp h ha)
    have h₁ := count_insert (E ∩ A) (f e.1) (f e.2)
    rw [hR,hB]
    refine ⟨?_,?_,?_⟩
    · intro i j
      simp [res,join,rr,r,hu,h₀,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,hr,conn_add_edge]
    · intro i j
      simp [res,join,b,h₀,Nat.testBit_or,Nat.testBit_and,hb]
    · have h₂ : ok.testBit u = true ↔ ¬ CE (f e.1) (f e.2) (E ∩ A) := by
        simp [ok,rr,r,hu,h₀,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,← hr]
      intro j
      by_cases hj : j = 0
      · simp only [res,if_pos hj,Nat.zero_or,Nat.testBit_and,Bool.and_eq_true,h₂,ht,H,hc]
        split at h₁ <;> simp_all only [not_true_eq_false,not_false_eq_true,true_and,
          false_and,false_iff] <;> omega
      · simp only [res,if_neg hj,Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true,h₂,ht,H,hc]
        split at h₁ <;> simp_all only [not_true_eq_false,not_false_eq_true,true_and,
          false_and,or_false] <;> omega
  · have hR : R = E ∩ A := insert_inter_of_notMem ha
    have hB : B = insert s(f e.1,f e.2) (E \ A) := insert_sdiff_of_notMem E ha
    have h₀ := hn.mpr ha
    have h₁ := count_insert (E \ A) (f e.1) (f e.2)
    rw [hR,hB]
    refine ⟨?_,?_,?_⟩
    · intro i j
      simp [res,join,rr,r,hu,h₀,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,hr]
    · intro i j
      simp [res,join,b,h₀,Nat.testBit_or,Nat.testBit_and,hb,conn_add_edge]
    · have h₂ : ok.testBit u = true ↔ ¬ CE (f e.1) (f e.2) (E \ A) := by
        simp [ok,rr,b,hu,h₀,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,← hb]
      intro j
      by_cases hj : j = 0
      · simp only [res,if_pos hj,Nat.zero_or,Nat.testBit_and,Bool.and_eq_true,h₂,ht,H,hc]
        split at h₁ <;> simp_all only [not_true_eq_false,not_false_eq_true,true_and,
          false_and,false_iff] <;> omega
      · simp only [res,if_neg hj,Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true,h₂,ht,H,hc]
        split at h₁ <;> simp_all only [not_true_eq_false,not_false_eq_true,true_and,
          false_and,or_false] <;> omega

lemma range_packed_run (f : Fin m → V) (hf : Function.Injective f)
    (A : Finset (Sym2 V)) (full u base : ℕ) (hu : full.testBit u = true)
    (L : List ((Fin m × Fin m) × ℕ)) :
    let edge (p : (Fin m × Fin m) × ℕ) := s(f p.1.1,f p.1.2)
    let zero := fun i j : Fin m => if i = j then full else 0
    let join := fun (e : Fin m × Fin m) (w : ℕ) (g : Fin m → Fin m → ℕ) i j =>
      g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
    let step := fun (state : (Fin m → Fin m → ℕ) × (Fin m → Fin m → ℕ) × (ℕ → ℕ)) (p : (Fin m × Fin m) × ℕ) =>
      let e := p.1
      let r := state.1
      let b := state.2.1
      let nr := full / (base ^ (2 ^ p.2 : ℕ) + 1)
      let rr := full ^^^ nr
      let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
      (join e rr r,join e nr b,fun j => (if j = 0 then 0 else state.2.2 (j - 1)) ||| (ok &&& state.2.2 j))
    (L.map edge).Nodup →
    (∀ p ∈ L, (full / (base ^ (2 ^ p.2 : ℕ) + 1)).testBit u = true ↔ edge p ∉ A) →
    let H := (L.map edge).toFinset
    let res := L.foldl step (zero,zero,fun _ => full)
    let R := H ∩ A
    let B := H \ A
    (∀ i j, (res.1 i j).testBit u = true ↔ CE (f i) (f j) R) ∧
    (∀ i j, (res.2.1 i j).testBit u = true ↔ CE (f i) (f j) B) ∧
    (∀ j, (res.2.2 j).testBit u = true ↔
      H.card + CC R + CC B ≤ 2 * Nat.card V + j) := by
  intro edge zero join step
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _ H res R B
    have hh (i j : Fin m) : (zero i j).testBit u = true ↔ i.val = j.val := by
      by_cases h : i = j
      · simp [zero,h,hu]
      · simp [zero,h,Fin.ext_iff.symm]
    simp only [H,R,B,res,List.foldl_nil,List.map_nil,List.toFinset_nil,
      empty_inter,empty_sdiff,card_empty,count_empty,zero_add,hh,label_empty f hf,hu]
    simp [two_mul]
  | append_singleton L p ih =>
    intro hn hu' H res R B
    have h := List.nodup_append.mp (show (L.map edge ++ [edge p]).Nodup by simpa using hn)
    let E := (L.map edge).toFinset
    have hp : edge p ∉ E := fun he => h.2.2 _ (List.mem_toFinset.mp he) _ (by simp) rfl
    have hx := ih h.1 (fun t ht => hu' t (List.mem_append_left _ ht))
    have hh : H = insert (edge p) E := by simp [H,E,List.toFinset_append,union_comm]
    unfold R B res
    rw [hh,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact range_packed_step f E A full u _ hu p.1 hp (hu' p (by simp)) _ hx

lemma range_packed_list (f : Fin m → V) (hf : Function.Injective f)
    (es : List (Fin m × Fin m)) (k : ℕ) (hk : 0 < k) :
    let edge (e : Fin m × Fin m) := s(f e.1,f e.2)
    let L := es.map edge
    let H := L.toFinset
    let base : ℕ := 2 ^ k
    let full : ℕ := (base ^ (2 ^ H.card : ℕ) - 1) / (base - 1)
    let u (A : Finset (Sym2 V)) := k * ∑ a ∈ A, (2:ℕ) ^ L.idxOf a
    let zero := fun i j : Fin m => if i = j then full else 0
    let join := fun (e : Fin m × Fin m) (w : ℕ) (g : Fin m → Fin m → ℕ) i j =>
      g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
    let step := fun (state : (Fin m → Fin m → ℕ) × (Fin m → Fin m → ℕ) × (ℕ → ℕ)) (p : (Fin m × Fin m) × ℕ) =>
      let e := p.1
      let r := state.1
      let b := state.2.1
      let nr := full / (base ^ (2 ^ p.2 : ℕ) + 1)
      let rr := full ^^^ nr
      let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
      (join e rr r,join e nr b,fun j => (if j = 0 then 0 else state.2.2 (j - 1)) ||| (ok &&& state.2.2 j))
    let res := es.zipIdx.foldl step (zero,zero,fun _ => full)
    L.Nodup → 2 ^ H.card < 2 ^ k - 1 →
    (∀ t : ℕ, (full &&& t) % (base - 1) =
      (H.powerset.filter fun A => t.testBit (u A)).card) ∧
    (∀ A ⊆ H, full.testBit (u A) = true ∧
      (∀ i j, (res.1 i j).testBit (u A) = true ↔ CE (f i) (f j) A) ∧
      (∀ i j, (res.2.1 i j).testBit (u A) = true ↔ CE (f i) (f j) (H \ A)) ∧
      (∀ j, (res.2.2 j).testBit (u A) = true ↔
        H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + j)) := by
  intro edge L H base full u zero join step res hn hc
  have he : H.card = L.length := List.toFinset_card_of_nodup hn
  have hb (a) (ha : a ∈ H) : L.idxOf a < H.card :=
    he.symm ▸ List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp ha)
  have hi (a) (ha : a ∈ H) (b) (hb' : b ∈ H) (h : L.idxOf a = L.idxOf b) : a = b := by
    have h₁ := hb _ ha
    have h₂ := hb _ hb'
    rw [he] at h₁ h₂
    exact (List.getElem_idxOf h₁).symm.trans
      ((List.Nodup.getElem_inj_iff hn).mpr h |>.trans (List.getElem_idxOf h₂))
  refine ⟨output_bits H L.idxOf k hk hi hb hc,?_⟩
  intro A ha
  have hs := input_bits H L.idxOf k hk hi hb A ha
  have he' : (es.zipIdx.map (fun p => s(f p.1.1,f p.1.2))) = L := by
    change es.zipIdx.map (edge ∘ Prod.fst) = es.map edge
    rw [← List.map_map,List.zipIdx_map_fst]
  have hw (p : (Fin m × Fin m) × ℕ) (hp : p ∈ es.zipIdx) :
      (full / (base ^ (2 ^ p.2 : ℕ) + 1)).testBit (u A) = true ↔ edge p.1 ∉ A := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    have hh : i < L.length := by simpa [L] using hi
    have ht := hs.2 L[i] (List.mem_toFinset.mpr (List.getElem_mem hh))
    rw [hn.idxOf_getElem] at ht
    simpa only [List.getElem_zipIdx,List.getElem_map,Nat.zero_add,L] using ht
  have h := range_packed_run f hf A full (u A) base hs.1 es.zipIdx
    (by rw [he']; exact hn) hw
  dsimp only at h
  rw [he',show L.toFinset = H from rfl, inter_eq_right.mpr ha] at h
  exact ⟨hs.1,h⟩

end

section
variable {α : Type*}

lemma packed_diff (S : Finset α) (full base : ℕ) (u : α → ℕ)
    (hc : ∀ t : ℕ, (full &&& t) % (base - 1) = (S.filter fun A => t.testBit (u A)).card)
    (x y z w t : ℕ) (X Y Z W T : α → Prop) [DecidablePred T]
    (h : ∀ A ∈ S, full.testBit (u A) = true ∧
       (x.testBit (u A) = true ↔ X A) ∧ (y.testBit (u A) = true ↔ Y A) ∧
       (z.testBit (u A) = true ↔ Z A) ∧ (w.testBit (u A) = true ↔ W A) ∧
       (t.testBit (u A) = true ↔ T A)) :
    let mask := (x ^^^ y) &&& (z ^^^ w)
    let bad := x ^^^ z
    let count := fun p => (full &&& (mask &&& p)) % (base - 1)
    (count (t &&& (full ^^^ bad)) : ℤ) - (count (t &&& bad) : ℤ) =
     ∑ A ∈ S, (if T A then (1:ℤ) else 0) *
        (((if X A then (1:ℤ) else 0) - (if Y A then (1:ℤ) else 0)) *
          ((if Z A then (1:ℤ) else 0) - (if W A then (1:ℤ) else 0))) := by
  intro mask bad count
  unfold count
  rw [hc,hc,← sum_boole,← sum_boole,← sum_sub_distrib]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨hu,hx,hy,hz,hw,ht⟩ := h A ha
  simp only [mask,bad,Nat.testBit_and,Nat.testBit_xor,hu,← hx,← hy,← hz,← hw,← ht]
  cases x.testBit (u A) <;> cases y.testBit (u A) <;> cases z.testBit (u A) <;>
    cases w.testBit (u A) <;> cases t.testBit (u A) <;> decide

end

section
variable {V : Type*} [DecidableEq V] [Finite V] {m : ℕ}

/-- Use one binary digit in each of the base-2^k positions indexed
by a coloring. One pass over the list tests all colorings. Reduction
modulo 2^k−1 gives an exact cardinality because 2^k−1 exceeds the
number of positions. All instructions here are kernel operations. -/
lemma range_packed_bound (f : Fin m → V) (hf : Function.Injective f)
    (es : List (Fin m × Fin m)) (k : ℕ) (hk : 0 < k) (x y z w : Fin m) (d : ℕ) :
    let edge (e : Fin m × Fin m) := s(f e.1,f e.2)
    let L := es.map edge
    let H := L.toFinset
    let base : ℕ := 2 ^ k
    let full : ℕ := (base ^ (2 ^ H.card : ℕ) - 1) / (base - 1)
    let zero := fun i j : Fin m => if i = j then full else 0
    let join := fun (e : Fin m × Fin m) (w : ℕ) (g : Fin m → Fin m → ℕ) i j =>
      g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
    let step := fun (state : (Fin m → Fin m → ℕ) × (Fin m → Fin m → ℕ) × (ℕ → ℕ)) (p : (Fin m × Fin m) × ℕ) =>
      let e := p.1
      let r := state.1
      let b := state.2.1
      let nr := full / (base ^ (2 ^ p.2 : ℕ) + 1)
      let rr := full ^^^ nr
      let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
      (join e rr r,join e nr b,fun j => (if j = 0 then 0 else state.2.2 (j - 1)) ||| (ok &&& state.2.2 j))
    let res := es.zipIdx.foldl step (zero,zero,fun _ => full)
    let r := res.1
    let b := res.2.1
    let mask := (r x y ^^^ b x y) &&& (r z w ^^^ b z w)
    let bad := r x y ^^^ r z w
    let count := fun p => (full &&& (mask &&& p)) % (base - 1)
    let ok := fun t => count (t &&& bad) ≤ count (t &&& (full ^^^ bad))
    L.Nodup → 2 ^ H.card < 2 ^ k - 1 →
    ok (res.2.2 d) ∧ ok (res.2.2 (d+1)) →
    let X := fun A => if CE (f x) (f y) A then (1:ℤ) else 0
    let Y := fun A => if CE (f z) (f w) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (d + i)
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  intro edge L H base full zero join step res r b mask bad count ok hn hc hok X Y i hi
  let u (A : Finset (Sym2 V)) := k * ∑ a ∈ A, (2:ℕ) ^ L.idxOf a
  obtain ⟨hc',hv⟩ := range_packed_list f hf es k hk hn hc
  let t := res.2.2 (d+i)
  have ht : ok t := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact hok.1
    · exact hok.2
  have ht' : 0 ≤ (count (t &&& (full ^^^ bad)) : ℤ) - (count (t &&& bad) : ℤ) :=
    sub_nonneg.mpr (Int.ofNat_le.mpr ht)
  refine le_trans ht' (le_of_eq ?_)
  refine packed_diff H.powerset full base u hc' (r x y) (b x y) (r z w) (b z w) t
    (CE (f x) (f y)) (fun A => CE (f x) (f y) (H \ A))
    (CE (f z) (f w)) (fun A => CE (f z) (f w) (H \ A))
    (fun A => H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (d + i)) ?_
  intro A hA
  obtain ⟨hf',hr,hb,hw⟩ := hv _ (mem_powerset.mp hA)
  exact ⟨hf',hr x y,hb x y,hr z w,hb z w,hw (d+i)⟩

end

section
variable {α V : Type*}

lemma flags_degree (L : List α) (test p : α → Bool) :
    L.foldr (fun e d => if p e then (test e).toNat + d else d) 0 =
      ((L.filter test).filter p).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldr_cons,ih]
    cases hp : p a <;> cases ht : test a <;>
      simp [hp,ht,Bool.toNat,add_comm]

lemma flags_size (L : List α) (test : α → Bool) :
    L.foldr (fun e d => (test e).toNat + d) 0 = (L.filter test).length := by
  simpa only [if_true,List.filter_true] using flags_degree L test (fun _ => true)

lemma sort_rest (S : Finset V) (w : V → ℕ) :
    ∃ L : List V, L.length = S.card ∧ (∀ t, t ∈ L ↔ t ∈ S) ∧
        ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → w L[i] ≤ w L[j] := by
  let le := fun u v => decide (w u ≤ w v)
  have ht : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have ha : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  refine ⟨S.toList.mergeSort le,by simp,by simp,?_⟩
  intro i j hi hj h
  exact of_decide_eq_true (List.pairwise_iff_getElem.mp (List.pairwise_mergeSort ht ha S.toList) i j hi hj h)

end

section
variable {V : Type*} [DecidableEq V]

/-- Number the marked vertices first and order all other vertices by
their incidences to the marks. Ties need no further normalization. -/
lemma sorted_labels {n : ℕ} (S : Finset V) (hs : S.card = n)
    (T : List V) (ht : T.Nodup) (hu : T.toFinset ⊆ S) (w : V → ℕ) :
    ∃ f : Fin n → V, Function.Injective f ∧ (∀ t ∈ S, ∃ i, f i = t) ∧
      (∀ i : Fin n, ∀ h : i.val < T.length, f i = T[i.val]) ∧
      (∀ i : Fin n, T.length ≤ i.val → f i ∈ S \ T.toFinset) ∧
      ∀ i j : Fin n, T.length ≤ i.val → i.val < j.val → w (f i) ≤ w (f j) := by
  obtain ⟨L,hl,hm,ho⟩ := sort_rest (S \ T.toFinset) w
  have hc : T.length ≤ S.card := T.toFinset_card_of_nodup ht ▸ card_le_card hu
  have he : (T ++ L).length = n := by
    rw [List.length_append,hl,card_sdiff_of_subset hu,List.toFinset_card_of_nodup ht]
    omega
  let f (i : Fin n) := (T ++ L)[i.val]'(by omega)
  have hall (t : V) (h : t ∈ S) : ∃ i, f i = t := by
    have hh : t ∈ T ++ L := by
      by_cases hT : t ∈ T
      · exact List.mem_append_left _ hT
      · exact List.mem_append_right _ ((hm _).mpr
          (mem_sdiff.mpr ⟨h,by simpa using hT⟩))
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hh
    exact ⟨⟨i,by omega⟩,e⟩
  refine ⟨f,cover_injective S hs f hall,hall,?_,?_,?_⟩
  · intro i hi
    exact List.getElem_append_left hi
  · intro i hi
    unfold f
    rw [List.getElem_append_right hi]
    exact (hm _).mp (List.getElem_mem _)
  · intro i j hi hij
    unfold f
    rw [List.getElem_append_right hi,List.getElem_append_right (hi.trans hij.le)]
    exact ho _ _ _ _ (by omega)

end

section
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
lemma core_table_64 :
  ∀ b02 b03 b04 b05 : Bool,
  let d0 := (b02).toNat + (b03).toNat + (b04).toNat + (b05).toNat
  2 ≤ d0 →
  ∀ b12 b13 b14 b15 : Bool,
  let d1 := (b12).toNat + (b13).toNat + (b14).toNat + (b15).toNat
  2 ≤ d1 → d0 ≤ d1 →
  ∀ b24 b25 : Bool,
  let d2 := (b02).toNat + (b12).toNat + (b24).toNat + (b25).toNat
  2 ≤ d2 →
  ∀ b34 b35 : Bool,
  let d3 := (b03).toNat + (b13).toNat + (b34).toNat + (b35).toNat
  2 ≤ d3 → d2 ≤ d3 → d0 + d1 ≤ d2 + d3 →
  b04.toNat * 1 + b14.toNat * 2 + b24.toNat * 4 + b34.toNat * 8 ≤ b05.toNat * 1 + b15.toNat * 2 + b25.toNat * 4 + b35.toNat * 8 →
  ∀ b45 : Bool,
  let d4 := (b04).toNat + (b14).toNat + (b24).toNat + (b34).toNat + (b45).toNat
  3 ≤ d4 →
  let d5 := (b05).toNat + (b15).toNat + (b25).toNat + (b35).toNat + (b45).toNat
  3 ≤ d5 →
  let m := (d0 + d1 + d2 + d3 + d4 + d5) / 2
  8 ≤ m →
  let ps : List (Bool × (Fin 6 × Fin 6)) := [(b02, (0,2)), (b03, (0,3)), (b04, (0,4)), (b05, (0,5)), (b12, (1,2)), (b13, (1,3)), (b14, (1,4)), (b15, (1,5)), (b24, (2,4)), (b25, (2,5)), (b34, (3,4)), (b35, (3,5)), (b45, (4,5))]
  let es := (ps.filter Prod.fst).map Prod.snd
  let base : ℕ := 2 ^ (m+1)
  let full : ℕ := (base ^ (2 ^ m : ℕ) - 1) / (base - 1)
  let zero := fun i j : Fin 6 => if i = j then full else 0
  let join := fun (e : Fin 6 × Fin 6) (w : ℕ) (g : Fin 6 → Fin 6 → ℕ) i j =>
    g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
  let step := fun (state : (Fin 6 → Fin 6 → ℕ) × (Fin 6 → Fin 6 → ℕ) × (ℕ → ℕ)) (p : (Fin 6 × Fin 6) × ℕ) =>
    let e := p.1
    let r := state.1
    let b := state.2.1
    let nr := full / (base ^ (2 ^ p.2 : ℕ) + 1)
    let rr := full ^^^ nr
    let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
    (join e rr r,join e nr b,fun j => (if j = 0 then 0 else state.2.2 (j - 1)) ||| (ok &&& state.2.2 j))
  let res := es.zipIdx.foldl step (zero,zero,fun _ => full)
  let r := res.1
  let b := res.2.1
  let mask := (r 0 1 ^^^ b 0 1) &&& (r 2 3 ^^^ b 2 3)
  let bad := r 0 1 ^^^ r 2 3
  let count := fun p => (full &&& (mask &&& p)) % (base - 1)
  let ok := fun t => count (t &&& bad) ≤ count (t &&& (full ^^^ bad))
  ok (res.2.2 (m-8)) ∧ ok (res.2.2 (m-8+1)) := by
  decide +kernel

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma apply_table_64 (H : Finset (Sym2 V)) (f : Fin 6 → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (hx : s(f 0,f 1) ∉ H) (hy : s(f 2,f 3) ∉ H) (hm : 8 ≤ H.card)
    (hdord : let deg := fun i : Fin 6 => (H.filter fun e => f i ∈ e).card
             deg 0 ≤ deg 1 ∧ deg 2 ≤ deg 3 ∧ deg 0 + deg 1 ≤ deg 2 + deg 3)
    (hd : ∀ i : Fin 6, (if i.val < 4 then 2 else 3) ≤ (H.filter fun e => f i ∈ e).card)
    (hs : let sig := fun j : Fin 6 => (decide (s(f 0,f j) ∈ H)).toNat * 1 + (decide (s(f 1,f j) ∈ H)).toNat * 2 + (decide (s(f 2,f j) ∈ H)).toNat * 4 + (decide (s(f 3,f j) ∈ H)).toNat * 8
          ∀ i j : Fin 6, 4 ≤ i.val → i.val < j.val → sig i ≤ sig j) :
    let X := fun A => if CE (f 0) (f 1) A then (1:ℤ) else 0
    let Y := fun A => if CE (f 2) (f 3) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (H.card - 8 + i)
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  let edge (e : Fin 6 × Fin 6) := s(f e.1,f e.2)
  let L : List (Fin 6 × Fin 6) := [(0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,4), (2,5), (3,4), (3,5), (4,5)]
  let test (e : Fin 6 × Fin 6) := decide (edge e ∈ H)
  let es := L.filter test
  obtain ⟨hn,he,hh⟩ := small_edges H f hf hu 0 1 2 3 hx hy L
    (by unfold L; decide +kernel) (by unfold L; decide +kernel)
  change (es.map edge).Nodup at hn
  change (es.map edge).toFinset = H at he
  have hc : (es.map edge).toFinset.card = H.card := by rw [he]
  have hb : es.length = H.card := by rwa [List.toFinset_card_of_nodup hn,List.length_map] at hc
  have ht := (flags_size L test).trans hb
  let b02 := test (0,2)
  let b03 := test (0,3)
  let b04 := test (0,4)
  let b05 := test (0,5)
  let b12 := test (1,2)
  let b13 := test (1,3)
  let b14 := test (1,4)
  let b15 := test (1,5)
  let b24 := test (2,4)
  let b25 := test (2,5)
  let b34 := test (3,4)
  let b35 := test (3,5)
  let b45 := test (4,5)
  change b02.toNat + (b03.toNat + (b04.toNat + (b05.toNat + (b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b24.toNat + (b25.toNat + (b34.toNat + (b35.toNat + (b45.toNat)))))))))))) = H.card at ht
  let d0 := b02.toNat + b03.toNat + b04.toNat + b05.toNat
  have h0e : d0 = (H.filter fun e => f 0 ∈ e).card := by
    have h := (flags_degree L test (fun e => decide ((0 : Fin 6) = e.1 ∨ (0 : Fin 6) = e.2))).trans (hh 0)
    change b02.toNat + (b03.toNat + (b04.toNat + (b05.toNat))) = _ at h
    simpa only [d0,add_assoc] using h
  have h0 : 2 ≤ d0 := by rw [h0e]; exact hd 0
  let d1 := b12.toNat + b13.toNat + b14.toNat + b15.toNat
  have h1e : d1 = (H.filter fun e => f 1 ∈ e).card := by
    have h := (flags_degree L test (fun e => decide ((1 : Fin 6) = e.1 ∨ (1 : Fin 6) = e.2))).trans (hh 1)
    change b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat))) = _ at h
    simpa only [d1,add_assoc] using h
  have h1 : 2 ≤ d1 := by rw [h1e]; exact hd 1
  let d2 := b02.toNat + b12.toNat + b24.toNat + b25.toNat
  have h2e : d2 = (H.filter fun e => f 2 ∈ e).card := by
    have h := (flags_degree L test (fun e => decide ((2 : Fin 6) = e.1 ∨ (2 : Fin 6) = e.2))).trans (hh 2)
    change b02.toNat + (b12.toNat + (b24.toNat + (b25.toNat))) = _ at h
    simpa only [d2,add_assoc] using h
  have h2 : 2 ≤ d2 := by rw [h2e]; exact hd 2
  let d3 := b03.toNat + b13.toNat + b34.toNat + b35.toNat
  have h3e : d3 = (H.filter fun e => f 3 ∈ e).card := by
    have h := (flags_degree L test (fun e => decide ((3 : Fin 6) = e.1 ∨ (3 : Fin 6) = e.2))).trans (hh 3)
    change b03.toNat + (b13.toNat + (b34.toNat + (b35.toNat))) = _ at h
    simpa only [d3,add_assoc] using h
  have h3 : 2 ≤ d3 := by rw [h3e]; exact hd 3
  let d4 := b04.toNat + b14.toNat + b24.toNat + b34.toNat + b45.toNat
  have h4 : 3 ≤ d4 := by
    have h := (flags_degree L test (fun e => decide ((4 : Fin 6) = e.1 ∨ (4 : Fin 6) = e.2))).trans (hh 4)
    change b04.toNat + (b14.toNat + (b24.toNat + (b34.toNat + (b45.toNat)))) = _ at h
    have h' : 3 ≤ _ := hd 4
    rw [← h] at h'
    simpa only [d4,add_assoc] using h'
  let d5 := b05.toNat + b15.toNat + b25.toNat + b35.toNat + b45.toNat
  have h5 : 3 ≤ d5 := by
    have h := (flags_degree L test (fun e => decide ((5 : Fin 6) = e.1 ∨ (5 : Fin 6) = e.2))).trans (hh 5)
    change b05.toNat + (b15.toNat + (b25.toNat + (b35.toNat + (b45.toNat)))) = _ at h
    have h' : 3 ≤ _ := hd 5
    rw [← h] at h'
    simpa only [d5,add_assoc] using h'
  have sumd : d0 + d1 + d2 + d3 + d4 + d5 = 2 * H.card := by
    dsimp only [d0,d1,d2,d3,d4,d5]
    rw [← ht]
    ring
  have hm' : (d0 + d1 + d2 + d3 + d4 + d5) / 2 = H.card := by omega
  have hp : 2 ^ H.card < 2 ^ (H.card + 1) - 1 := by
    have hg := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ H.card by omega)
    rw [pow_succ]
    omega
  rw [← he]
  refine range_packed_bound f hf es (H.card + 1) (by omega) 0 1 2 3 ((es.map edge).toFinset.card - 8) hn (by rw [hc]; exact hp) ?_
  rw [hc,show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm]
  rw [← hm']
  dsimp only at hdord
  rw [← h0e,← h1e,← h2e,← h3e] at hdord
  exact core_table_64
    b02 b03 b04 b05 h0
    b12 b13 b14 b15 h1 hdord.1
    b24 b25 h2
    b34 b35 h3 hdord.2.1 hdord.2.2
    (hs 4 5 (by decide) (by decide))
    b45 h4
     h5
    (by omega)

end

section
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
lemma core_table_73 :
  ∀ b03 b04 b05 b06 : Bool,
  let d0 := (b03).toNat + (b04).toNat + (b05).toNat + (b06).toNat
  2 ≤ d0 → d0 ≤ 2 →
  ∀ b12 b13 b14 b15 b16 : Bool,
  let d1 := (b12).toNat + (b13).toNat + (b14).toNat + (b15).toNat + (b16).toNat
  2 ≤ d1 → d0 + d1 ≤ 4 →
  ∀ b23 b24 b25 b26 : Bool,
  let d2 := (b12).toNat + (b23).toNat + (b24).toNat + (b25).toNat + (b26).toNat
  2 ≤ d2 → d0 + d1 + d2 ≤ 6 →
  b03.toNat * 1 + b13.toNat * 2 + b23.toNat * 4 ≤ b04.toNat * 1 + b14.toNat * 2 + b24.toNat * 4 →
  b04.toNat * 1 + b14.toNat * 2 + b24.toNat * 4 ≤ b05.toNat * 1 + b15.toNat * 2 + b25.toNat * 4 →
  b05.toNat * 1 + b15.toNat * 2 + b25.toNat * 4 ≤ b06.toNat * 1 + b16.toNat * 2 + b26.toNat * 4 →
  ∀ b34 b35 b36 : Bool,
  let d3 := (b03).toNat + (b13).toNat + (b23).toNat + (b34).toNat + (b35).toNat + (b36).toNat
  3 ≤ d3 → d0 + d1 + d2 + d3 ≤ 9 →
  ∀ b45 b46 : Bool,
  let d4 := (b04).toNat + (b14).toNat + (b24).toNat + (b34).toNat + (b45).toNat + (b46).toNat
  3 ≤ d4 → d0 + d1 + d2 + d3 + d4 ≤ 12 →
  ∀ b56 : Bool,
  let d5 := (b05).toNat + (b15).toNat + (b25).toNat + (b35).toNat + (b45).toNat + (b56).toNat
  3 ≤ d5 → d0 + d1 + d2 + d3 + d4 + d5 ≤ 15 →
  let d6 := (b06).toNat + (b16).toNat + (b26).toNat + (b36).toNat + (b46).toNat + (b56).toNat
  3 ≤ d6 → d0 + d1 + d2 + d3 + d4 + d5 + d6 ≤ 18 →
  d0 + d1 + d2 + d3 + d4 + d5 + d6 = 18 →
  let ps : List (Bool × (Fin 7 × Fin 7)) := [(b03, (0,3)), (b04, (0,4)), (b05, (0,5)), (b06, (0,6)), (b12, (1,2)), (b13, (1,3)), (b14, (1,4)), (b15, (1,5)), (b16, (1,6)), (b23, (2,3)), (b24, (2,4)), (b25, (2,5)), (b26, (2,6)), (b34, (3,4)), (b35, (3,5)), (b36, (3,6)), (b45, (4,5)), (b46, (4,6)), (b56, (5,6))]
  let es := (ps.filter Prod.fst).map Prod.snd
  let base : ℕ := 2 ^ 10
  let full : ℕ := (base ^ (2 ^ 9 : ℕ) - 1) / (base - 1)
  let zero := fun i j : Fin 7 => if i = j then full else 0
  let join := fun (e : Fin 7 × Fin 7) (w : ℕ) (g : Fin 7 → Fin 7 → ℕ) i j =>
    g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
  let step := fun (state : (Fin 7 → Fin 7 → ℕ) × (Fin 7 → Fin 7 → ℕ) × (ℕ → ℕ)) (p : (Fin 7 × Fin 7) × ℕ) =>
    let e := p.1
    let r := state.1
    let b := state.2.1
    let nr := full / (base ^ (2 ^ p.2 : ℕ) + 1)
    let rr := full ^^^ nr
    let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
    (join e rr r,join e nr b,fun j => (if j = 0 then 0 else state.2.2 (j - 1)) ||| (ok &&& state.2.2 j))
  let res := es.zipIdx.foldl step (zero,zero,fun _ => full)
  let r := res.1
  let b := res.2.1
  let mask := (r 0 1 ^^^ b 0 1) &&& (r 0 2 ^^^ b 0 2)
  let bad := r 0 1 ^^^ r 0 2
  let count := fun p => (full &&& (mask &&& p)) % (base - 1)
  let ok := fun t => count (t &&& bad) ≤ count (t &&& (full ^^^ bad))
  ok (res.2.2 0) ∧ ok (res.2.2 1) := by
  decide +kernel

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma apply_table_73 (H : Finset (Sym2 V)) (f : Fin 7 → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (hx : s(f 0,f 1) ∉ H) (hy : s(f 0,f 2) ∉ H) (hm : H.card = 9)
    (hd : ∀ i : Fin 7, (if i.val < 3 then 2 else 3) ≤ (H.filter fun e => f i ∈ e).card)
    (hs : let sig := fun j : Fin 7 => (decide (s(f 0,f j) ∈ H)).toNat * 1 + (decide (s(f 1,f j) ∈ H)).toNat * 2 + (decide (s(f 2,f j) ∈ H)).toNat * 4
          ∀ i j : Fin 7, 3 ≤ i.val → i.val < j.val → sig i ≤ sig j) :
    let X := fun A => if CE (f 0) (f 1) A then (1:ℤ) else 0
    let Y := fun A => if CE (f 0) (f 2) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (0 + i)
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  let edge (e : Fin 7 × Fin 7) := s(f e.1,f e.2)
  let L : List (Fin 7 × Fin 7) := [(0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]
  let test (e : Fin 7 × Fin 7) := decide (edge e ∈ H)
  let es := L.filter test
  obtain ⟨hn,he,hh⟩ := small_edges H f hf hu 0 1 0 2 hx hy L
    (by unfold L; decide +kernel) (by unfold L; decide +kernel)
  change (es.map edge).Nodup at hn
  change (es.map edge).toFinset = H at he
  have hc : (es.map edge).toFinset.card = 9 := he ▸ hm
  have hb : es.length = 9 := by rwa [List.toFinset_card_of_nodup hn,List.length_map] at hc
  have ht := (flags_size L test).trans hb
  let b03 := test (0,3)
  let b04 := test (0,4)
  let b05 := test (0,5)
  let b06 := test (0,6)
  let b12 := test (1,2)
  let b13 := test (1,3)
  let b14 := test (1,4)
  let b15 := test (1,5)
  let b16 := test (1,6)
  let b23 := test (2,3)
  let b24 := test (2,4)
  let b25 := test (2,5)
  let b26 := test (2,6)
  let b34 := test (3,4)
  let b35 := test (3,5)
  let b36 := test (3,6)
  let b45 := test (4,5)
  let b46 := test (4,6)
  let b56 := test (5,6)
  change b03.toNat + (b04.toNat + (b05.toNat + (b06.toNat + (b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b16.toNat + (b23.toNat + (b24.toNat + (b25.toNat + (b26.toNat + (b34.toNat + (b35.toNat + (b36.toNat + (b45.toNat + (b46.toNat + (b56.toNat)))))))))))))))))) = 9 at ht
  let d0 := b03.toNat + b04.toNat + b05.toNat + b06.toNat
  have h0 : 2 ≤ d0 := by
    have h := (flags_degree L test (fun e => decide ((0 : Fin 7) = e.1 ∨ (0 : Fin 7) = e.2))).trans (hh 0)
    change b03.toNat + (b04.toNat + (b05.toNat + (b06.toNat))) = _ at h
    have h' : 2 ≤ _ := hd 0
    rw [← h] at h'
    simpa only [d0,add_assoc] using h'
  let d1 := b12.toNat + b13.toNat + b14.toNat + b15.toNat + b16.toNat
  have h1 : 2 ≤ d1 := by
    have h := (flags_degree L test (fun e => decide ((1 : Fin 7) = e.1 ∨ (1 : Fin 7) = e.2))).trans (hh 1)
    change b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b16.toNat)))) = _ at h
    have h' : 2 ≤ _ := hd 1
    rw [← h] at h'
    simpa only [d1,add_assoc] using h'
  let d2 := b12.toNat + b23.toNat + b24.toNat + b25.toNat + b26.toNat
  have h2 : 2 ≤ d2 := by
    have h := (flags_degree L test (fun e => decide ((2 : Fin 7) = e.1 ∨ (2 : Fin 7) = e.2))).trans (hh 2)
    change b12.toNat + (b23.toNat + (b24.toNat + (b25.toNat + (b26.toNat)))) = _ at h
    have h' : 2 ≤ _ := hd 2
    rw [← h] at h'
    simpa only [d2,add_assoc] using h'
  let d3 := b03.toNat + b13.toNat + b23.toNat + b34.toNat + b35.toNat + b36.toNat
  have h3 : 3 ≤ d3 := by
    have h := (flags_degree L test (fun e => decide ((3 : Fin 7) = e.1 ∨ (3 : Fin 7) = e.2))).trans (hh 3)
    change b03.toNat + (b13.toNat + (b23.toNat + (b34.toNat + (b35.toNat + (b36.toNat))))) = _ at h
    have h' : 3 ≤ _ := hd 3
    rw [← h] at h'
    simpa only [d3,add_assoc] using h'
  let d4 := b04.toNat + b14.toNat + b24.toNat + b34.toNat + b45.toNat + b46.toNat
  have h4 : 3 ≤ d4 := by
    have h := (flags_degree L test (fun e => decide ((4 : Fin 7) = e.1 ∨ (4 : Fin 7) = e.2))).trans (hh 4)
    change b04.toNat + (b14.toNat + (b24.toNat + (b34.toNat + (b45.toNat + (b46.toNat))))) = _ at h
    have h' : 3 ≤ _ := hd 4
    rw [← h] at h'
    simpa only [d4,add_assoc] using h'
  let d5 := b05.toNat + b15.toNat + b25.toNat + b35.toNat + b45.toNat + b56.toNat
  have h5 : 3 ≤ d5 := by
    have h := (flags_degree L test (fun e => decide ((5 : Fin 7) = e.1 ∨ (5 : Fin 7) = e.2))).trans (hh 5)
    change b05.toNat + (b15.toNat + (b25.toNat + (b35.toNat + (b45.toNat + (b56.toNat))))) = _ at h
    have h' : 3 ≤ _ := hd 5
    rw [← h] at h'
    simpa only [d5,add_assoc] using h'
  let d6 := b06.toNat + b16.toNat + b26.toNat + b36.toNat + b46.toNat + b56.toNat
  have h6 : 3 ≤ d6 := by
    have h := (flags_degree L test (fun e => decide ((6 : Fin 7) = e.1 ∨ (6 : Fin 7) = e.2))).trans (hh 6)
    change b06.toNat + (b16.toNat + (b26.toNat + (b36.toNat + (b46.toNat + (b56.toNat))))) = _ at h
    have h' : 3 ≤ _ := hd 6
    rw [← h] at h'
    simpa only [d6,add_assoc] using h'
  have sumd : d0 + d1 + d2 + d3 + d4 + d5 + d6 = 18 := by
    dsimp only [d0,d1,d2,d3,d4,d5,d6]
    change _ = 2 * 9
    rw [← ht]
    ring
  rw [← he]
  refine range_packed_bound f hf es 10 (by decide) 0 1 0 2 0 hn (by rw [hc]; decide) ?_
  rw [hc,show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm]
  exact core_table_73
    b03 b04 b05 b06 h0 (by omega)
    b12 b13 b14 b15 b16 h1 (by omega)
    b23 b24 b25 b26 h2 (by omega)
    (hs 3 4 (by decide) (by decide))
    (hs 4 5 (by decide) (by decide))
    (hs 5 6 (by decide) (by decide))
    b34 b35 b36 h3 (by omega)
    b45 b46 h4 (by omega)
    b56 h5 (by omega)
     h6 (by omega)
    sumd

end

section
/-- Two upper tails suffice when the negative summands have
overlap at most three. -/
lemma rank_five_weights {α : Type*} (S : Finset α) (L : α → ℕ) (D : α → ℤ)
    (h₂ : 0 ≤ ∑ t ∈ S, (if 2 ≤ L t then (1:ℤ) else 0) * D t)
    (h₃ : 0 ≤ ∑ t ∈ S, (if 3 ≤ L t then (1:ℤ) else 0) * D t)
    (h₄ : ∀ t ∈ S, 4 ≤ L t → 0 ≤ D t)
    (j : ℕ) (hj : 0 < j) (hj' : j ≤ 2) :
    0 ≤ ∑ t ∈ S, ((L t - 1).choose j : ℤ) * D t := by
  have hh (t) (ht : t ∈ S) (h : 4 ≤ L t) (p : ℤ)
      (hp : p ≤ ((2:ℕ).choose j : ℤ)) : p * D t ≤ ((L t - 1).choose j : ℤ) * D t :=
    mul_le_mul_of_nonneg_right (hp.trans (Int.ofNat_le.mpr
      (Nat.choose_le_choose j (show 2 ≤ L t - 1 by omega)))) (h₄ t ht h)
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · have hs := add_nonneg h₂ h₃
    rw [← sum_add_distrib] at hs
    refine le_trans hs (sum_le_sum fun t ht => ?_)
    rw [← add_mul]
    by_cases h : 4 ≤ L t
    · refine hh t ht h _ ?_
      rw [if_pos (show 2 ≤ L t by omega),if_pos (show 3 ≤ L t by omega)]
      decide
    · rw [Nat.choose_one_right]
      refine le_of_eq (congrArg (fun a : ℤ => a * D t) ?_)
      split_ifs <;> omega
  · refine le_trans h₃ (sum_le_sum fun t ht => ?_)
    by_cases h : 4 ≤ L t
    · refine hh t ht h _ ?_
      rw [if_pos (show 3 ≤ L t by omega)]
      decide
    · by_cases h' : 3 ≤ L t
      · rw [if_pos h',show L t - 1 = 2 by omega,Nat.choose_self,Nat.cast_one]
      · rw [if_neg h',Nat.choose_eq_zero_of_lt (by omega : L t - 1 < 2),Nat.cast_zero]

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma large_overlap_positive (H : Finset (Sym2 V)) (a b c d : V)
    (hr : Nat.card V - CC H = 5)
    (R : Finset (Sym2 V)) (h : R ∈ H.powerset)
    (hl : 4 ≤ Nat.card V + CC H - (CC R + CC (H \ R))) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    0 ≤ (x R - x (H \ R)) * (y R - y (H \ R)) := by
  intro x y
  have h₁ := mem_powerset.mp h
  have h₂ : H \ R ⊆ H := sdiff_subset
  have hu : CC R = CC H ∨ CC (H \ R) = CC H := by
    have := count_anti h₁
    have := count_anti h₂
    omega
  have hx : ∀ A ⊆ H, x A ≤ x H := by
    intro A hA
    have := inc_conn hA (a := a) (b := b)
    unfold x
    split_ifs <;> first | omega | tauto
  have hy : ∀ A ⊆ H, y A ≤ y H := by
    intro A hA
    have := inc_conn hA (a := c) (b := d)
    unfold y
    split_ifs <;> first | omega | tauto
  rcases hu with hu | hu
  · have hxr : x R = x H := by simp only [x,eq_count_conn h₁ hu]
    have hyr : y R = y H := by simp only [y,eq_count_conn h₁ hu]
    rw [hxr,hyr]
    exact mul_nonneg (sub_nonneg.mpr (hx _ h₂)) (sub_nonneg.mpr (hy _ h₂))
  · have hxb : x (H \ R) = x H := by simp only [x,eq_count_conn h₂ hu]
    have hyb : y (H \ R) = y H := by simp only [y,eq_count_conn h₂ hu]
    rw [hxb,hyb]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx _ h₁)) (sub_nonpos.mpr (hy _ h₁))

end

section
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
lemma core_table_63 :
  ∀ b03 b04 b05 : Bool,
  let d0 := (b03).toNat + (b04).toNat + (b05).toNat
  2 ≤ d0 →
  ∀ b12 b13 b14 b15 : Bool,
  let d1 := (b12).toNat + (b13).toNat + (b14).toNat + (b15).toNat
  2 ≤ d1 →
  ∀ b23 b24 b25 : Bool,
  let d2 := (b12).toNat + (b23).toNat + (b24).toNat + (b25).toNat
  2 ≤ d2 →
  b03.toNat * 1 + b13.toNat * 2 + b23.toNat * 4 ≤ b04.toNat * 1 + b14.toNat * 2 + b24.toNat * 4 →
  b04.toNat * 1 + b14.toNat * 2 + b24.toNat * 4 ≤ b05.toNat * 1 + b15.toNat * 2 + b25.toNat * 4 →
  ∀ b34 b35 : Bool,
  let d3 := (b03).toNat + (b13).toNat + (b23).toNat + (b34).toNat + (b35).toNat
  3 ≤ d3 →
  ∀ b45 : Bool,
  let d4 := (b04).toNat + (b14).toNat + (b24).toNat + (b34).toNat + (b45).toNat
  3 ≤ d4 →
  let d5 := (b05).toNat + (b15).toNat + (b25).toNat + (b35).toNat + (b45).toNat
  3 ≤ d5 →
  let m := (d0 + d1 + d2 + d3 + d4 + d5) / 2
  8 ≤ m →
  let ps : List (Bool × (Fin 6 × Fin 6)) := [(b03, (0,3)), (b04, (0,4)), (b05, (0,5)), (b12, (1,2)), (b13, (1,3)), (b14, (1,4)), (b15, (1,5)), (b23, (2,3)), (b24, (2,4)), (b25, (2,5)), (b34, (3,4)), (b35, (3,5)), (b45, (4,5))]
  let es := (ps.filter Prod.fst).map Prod.snd
  let base : ℕ := 2 ^ (m+1)
  let full : ℕ := (base ^ (2 ^ m : ℕ) - 1) / (base - 1)
  let zero := fun i j : Fin 6 => if i = j then full else 0
  let join := fun (e : Fin 6 × Fin 6) (w : ℕ) (g : Fin 6 → Fin 6 → ℕ) i j =>
    g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
  let step := fun (state : (Fin 6 → Fin 6 → ℕ) × (Fin 6 → Fin 6 → ℕ) × (ℕ → ℕ)) (p : (Fin 6 × Fin 6) × ℕ) =>
    let e := p.1
    let r := state.1
    let b := state.2.1
    let nr := full / (base ^ (2 ^ p.2 : ℕ) + 1)
    let rr := full ^^^ nr
    let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
    (join e rr r,join e nr b,fun j => (if j = 0 then 0 else state.2.2 (j - 1)) ||| (ok &&& state.2.2 j))
  let res := es.zipIdx.foldl step (zero,zero,fun _ => full)
  let r := res.1
  let b := res.2.1
  let mask := (r 0 1 ^^^ b 0 1) &&& (r 0 2 ^^^ b 0 2)
  let bad := r 0 1 ^^^ r 0 2
  let count := fun p => (full &&& (mask &&& p)) % (base - 1)
  let ok := fun t => count (t &&& bad) ≤ count (t &&& (full ^^^ bad))
  ok (res.2.2 (m-8)) ∧ ok (res.2.2 (m-8+1)) := by
  decide +kernel

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma apply_table_63 (H : Finset (Sym2 V)) (f : Fin 6 → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (hx : s(f 0,f 1) ∉ H) (hy : s(f 0,f 2) ∉ H) (hm : 8 ≤ H.card)
    (hd : ∀ i : Fin 6, (if i.val < 3 then 2 else 3) ≤ (H.filter fun e => f i ∈ e).card)
    (hs : let sig := fun j : Fin 6 => (decide (s(f 0,f j) ∈ H)).toNat * 1 + (decide (s(f 1,f j) ∈ H)).toNat * 2 + (decide (s(f 2,f j) ∈ H)).toNat * 4
          ∀ i j : Fin 6, 3 ≤ i.val → i.val < j.val → sig i ≤ sig j) :
    let X := fun A => if CE (f 0) (f 1) A then (1:ℤ) else 0
    let Y := fun A => if CE (f 0) (f 2) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (H.card - 8 + i)
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  let edge (e : Fin 6 × Fin 6) := s(f e.1,f e.2)
  let L : List (Fin 6 × Fin 6) := [(0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]
  let test (e : Fin 6 × Fin 6) := decide (edge e ∈ H)
  let es := L.filter test
  obtain ⟨hn,he,hh⟩ := small_edges H f hf hu 0 1 0 2 hx hy L
    (by unfold L; decide +kernel) (by unfold L; decide +kernel)
  change (es.map edge).Nodup at hn
  change (es.map edge).toFinset = H at he
  have hc : (es.map edge).toFinset.card = H.card := by rw [he]
  have hb : es.length = H.card := by rwa [List.toFinset_card_of_nodup hn,List.length_map] at hc
  have ht := (flags_size L test).trans hb
  let b03 := test (0,3)
  let b04 := test (0,4)
  let b05 := test (0,5)
  let b12 := test (1,2)
  let b13 := test (1,3)
  let b14 := test (1,4)
  let b15 := test (1,5)
  let b23 := test (2,3)
  let b24 := test (2,4)
  let b25 := test (2,5)
  let b34 := test (3,4)
  let b35 := test (3,5)
  let b45 := test (4,5)
  change b03.toNat + (b04.toNat + (b05.toNat + (b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b23.toNat + (b24.toNat + (b25.toNat + (b34.toNat + (b35.toNat + (b45.toNat)))))))))))) = H.card at ht
  let d0 := b03.toNat + b04.toNat + b05.toNat
  have h0 : 2 ≤ d0 := by
    have h := (flags_degree L test (fun e => decide ((0 : Fin 6) = e.1 ∨ (0 : Fin 6) = e.2))).trans (hh 0)
    change b03.toNat + (b04.toNat + (b05.toNat)) = _ at h
    have h' : 2 ≤ _ := hd 0
    rw [← h] at h'
    simpa only [d0,add_assoc] using h'
  let d1 := b12.toNat + b13.toNat + b14.toNat + b15.toNat
  have h1 : 2 ≤ d1 := by
    have h := (flags_degree L test (fun e => decide ((1 : Fin 6) = e.1 ∨ (1 : Fin 6) = e.2))).trans (hh 1)
    change b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat))) = _ at h
    have h' : 2 ≤ _ := hd 1
    rw [← h] at h'
    simpa only [d1,add_assoc] using h'
  let d2 := b12.toNat + b23.toNat + b24.toNat + b25.toNat
  have h2 : 2 ≤ d2 := by
    have h := (flags_degree L test (fun e => decide ((2 : Fin 6) = e.1 ∨ (2 : Fin 6) = e.2))).trans (hh 2)
    change b12.toNat + (b23.toNat + (b24.toNat + (b25.toNat))) = _ at h
    have h' : 2 ≤ _ := hd 2
    rw [← h] at h'
    simpa only [d2,add_assoc] using h'
  let d3 := b03.toNat + b13.toNat + b23.toNat + b34.toNat + b35.toNat
  have h3 : 3 ≤ d3 := by
    have h := (flags_degree L test (fun e => decide ((3 : Fin 6) = e.1 ∨ (3 : Fin 6) = e.2))).trans (hh 3)
    change b03.toNat + (b13.toNat + (b23.toNat + (b34.toNat + (b35.toNat)))) = _ at h
    have h' : 3 ≤ _ := hd 3
    rw [← h] at h'
    simpa only [d3,add_assoc] using h'
  let d4 := b04.toNat + b14.toNat + b24.toNat + b34.toNat + b45.toNat
  have h4 : 3 ≤ d4 := by
    have h := (flags_degree L test (fun e => decide ((4 : Fin 6) = e.1 ∨ (4 : Fin 6) = e.2))).trans (hh 4)
    change b04.toNat + (b14.toNat + (b24.toNat + (b34.toNat + (b45.toNat)))) = _ at h
    have h' : 3 ≤ _ := hd 4
    rw [← h] at h'
    simpa only [d4,add_assoc] using h'
  let d5 := b05.toNat + b15.toNat + b25.toNat + b35.toNat + b45.toNat
  have h5 : 3 ≤ d5 := by
    have h := (flags_degree L test (fun e => decide ((5 : Fin 6) = e.1 ∨ (5 : Fin 6) = e.2))).trans (hh 5)
    change b05.toNat + (b15.toNat + (b25.toNat + (b35.toNat + (b45.toNat)))) = _ at h
    have h' : 3 ≤ _ := hd 5
    rw [← h] at h'
    simpa only [d5,add_assoc] using h'
  have sumd : d0 + d1 + d2 + d3 + d4 + d5 = 2 * H.card := by
    dsimp only [d0,d1,d2,d3,d4,d5]
    rw [← ht]
    ring
  have hm' : (d0 + d1 + d2 + d3 + d4 + d5) / 2 = H.card := by omega
  have hp : 2 ^ H.card < 2 ^ (H.card + 1) - 1 := by
    have hg := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ H.card by omega)
    rw [pow_succ]
    omega
  rw [← he]
  refine range_packed_bound f hf es (H.card + 1) (by omega) 0 1 0 2 ((es.map edge).toFinset.card - 8) hn (by rw [hc]; exact hp) ?_
  rw [hc,show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm]
  rw [← hm']
  exact core_table_63
    b03 b04 b05 h0
    b12 b13 b14 b15 h1
    b23 b24 b25 h2
    (hs 3 4 (by decide) (by decide))
    (hs 4 5 (by decide) (by decide))
    b34 b35 h3
    b45 h4
     h5
    (by omega)

end

section
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
lemma core_table_74 :
  ∀ b02 b03 b04 b05 b06 : Bool,
  let d0 := (b02).toNat + (b03).toNat + (b04).toNat + (b05).toNat + (b06).toNat
  2 ≤ d0 → d0 ≤ 3 →
  ∀ b12 b13 b14 b15 b16 : Bool,
  let d1 := (b12).toNat + (b13).toNat + (b14).toNat + (b15).toNat + (b16).toNat
  2 ≤ d1 → d0 + d1 ≤ 5 →
  ∀ b24 b25 b26 : Bool,
  let d2 := (b02).toNat + (b12).toNat + (b24).toNat + (b25).toNat + (b26).toNat
  2 ≤ d2 → d0 + d1 + d2 ≤ 7 →
  ∀ b34 b35 b36 : Bool,
  let d3 := (b03).toNat + (b13).toNat + (b34).toNat + (b35).toNat + (b36).toNat
  2 ≤ d3 → d0 + d1 + d2 + d3 ≤ 9 →
  b04.toNat * 1 + b14.toNat * 2 + b24.toNat * 4 + b34.toNat * 8 ≤ b05.toNat * 1 + b15.toNat * 2 + b25.toNat * 4 + b35.toNat * 8 →
  b05.toNat * 1 + b15.toNat * 2 + b25.toNat * 4 + b35.toNat * 8 ≤ b06.toNat * 1 + b16.toNat * 2 + b26.toNat * 4 + b36.toNat * 8 →
  ∀ b45 b46 : Bool,
  let d4 := (b04).toNat + (b14).toNat + (b24).toNat + (b34).toNat + (b45).toNat + (b46).toNat
  3 ≤ d4 → d0 + d1 + d2 + d3 + d4 ≤ 12 →
  ∀ b56 : Bool,
  let d5 := (b05).toNat + (b15).toNat + (b25).toNat + (b35).toNat + (b45).toNat + (b56).toNat
  3 ≤ d5 → d0 + d1 + d2 + d3 + d4 + d5 ≤ 15 →
  let d6 := (b06).toNat + (b16).toNat + (b26).toNat + (b36).toNat + (b46).toNat + (b56).toNat
  3 ≤ d6 → d0 + d1 + d2 + d3 + d4 + d5 + d6 ≤ 18 →
  d0 + d1 + d2 + d3 + d4 + d5 + d6 = 18 →
  let ps : List (Bool × (Fin 7 × Fin 7)) := [(b02, (0,2)), (b03, (0,3)), (b04, (0,4)), (b05, (0,5)), (b06, (0,6)), (b12, (1,2)), (b13, (1,3)), (b14, (1,4)), (b15, (1,5)), (b16, (1,6)), (b24, (2,4)), (b25, (2,5)), (b26, (2,6)), (b34, (3,4)), (b35, (3,5)), (b36, (3,6)), (b45, (4,5)), (b46, (4,6)), (b56, (5,6))]
  let es := (ps.filter Prod.fst).map Prod.snd
  let base : ℕ := 2 ^ 10
  let full : ℕ := (base ^ (2 ^ 9 : ℕ) - 1) / (base - 1)
  let zero := fun i j : Fin 7 => if i = j then full else 0
  let join := fun (e : Fin 7 × Fin 7) (w : ℕ) (g : Fin 7 → Fin 7 → ℕ) i j =>
    g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
  let step := fun (state : (Fin 7 → Fin 7 → ℕ) × (Fin 7 → Fin 7 → ℕ) × (ℕ → ℕ)) (p : (Fin 7 × Fin 7) × ℕ) =>
    let e := p.1
    let r := state.1
    let b := state.2.1
    let nr := full / (base ^ (2 ^ p.2 : ℕ) + 1)
    let rr := full ^^^ nr
    let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
    (join e rr r,join e nr b,fun j => (if j = 0 then 0 else state.2.2 (j - 1)) ||| (ok &&& state.2.2 j))
  let res := es.zipIdx.foldl step (zero,zero,fun _ => full)
  let r := res.1
  let b := res.2.1
  let mask := (r 0 1 ^^^ b 0 1) &&& (r 2 3 ^^^ b 2 3)
  let bad := r 0 1 ^^^ r 2 3
  let count := fun p => (full &&& (mask &&& p)) % (base - 1)
  let ok := fun t => count (t &&& bad) ≤ count (t &&& (full ^^^ bad))
  ok (res.2.2 0) ∧ ok (res.2.2 1) := by
  decide +kernel

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma apply_table_74 (H : Finset (Sym2 V)) (f : Fin 7 → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (hx : s(f 0,f 1) ∉ H) (hy : s(f 2,f 3) ∉ H) (hm : H.card = 9)
    (hd : ∀ i : Fin 7, (if i.val < 4 then 2 else 3) ≤ (H.filter fun e => f i ∈ e).card)
    (hs : let sig := fun j : Fin 7 => (decide (s(f 0,f j) ∈ H)).toNat * 1 + (decide (s(f 1,f j) ∈ H)).toNat * 2 + (decide (s(f 2,f j) ∈ H)).toNat * 4 + (decide (s(f 3,f j) ∈ H)).toNat * 8
          ∀ i j : Fin 7, 4 ≤ i.val → i.val < j.val → sig i ≤ sig j) :
    let X := fun A => if CE (f 0) (f 1) A then (1:ℤ) else 0
    let Y := fun A => if CE (f 2) (f 3) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (0 + i)
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  let edge (e : Fin 7 × Fin 7) := s(f e.1,f e.2)
  let L : List (Fin 7 × Fin 7) := [(0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]
  let test (e : Fin 7 × Fin 7) := decide (edge e ∈ H)
  let es := L.filter test
  obtain ⟨hn,he,hh⟩ := small_edges H f hf hu 0 1 2 3 hx hy L
    (by unfold L; decide +kernel) (by unfold L; decide +kernel)
  change (es.map edge).Nodup at hn
  change (es.map edge).toFinset = H at he
  have hc : (es.map edge).toFinset.card = 9 := he ▸ hm
  have hb : es.length = 9 := by rwa [List.toFinset_card_of_nodup hn,List.length_map] at hc
  have ht := (flags_size L test).trans hb
  let b02 := test (0,2)
  let b03 := test (0,3)
  let b04 := test (0,4)
  let b05 := test (0,5)
  let b06 := test (0,6)
  let b12 := test (1,2)
  let b13 := test (1,3)
  let b14 := test (1,4)
  let b15 := test (1,5)
  let b16 := test (1,6)
  let b24 := test (2,4)
  let b25 := test (2,5)
  let b26 := test (2,6)
  let b34 := test (3,4)
  let b35 := test (3,5)
  let b36 := test (3,6)
  let b45 := test (4,5)
  let b46 := test (4,6)
  let b56 := test (5,6)
  change b02.toNat + (b03.toNat + (b04.toNat + (b05.toNat + (b06.toNat + (b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b16.toNat + (b24.toNat + (b25.toNat + (b26.toNat + (b34.toNat + (b35.toNat + (b36.toNat + (b45.toNat + (b46.toNat + (b56.toNat)))))))))))))))))) = 9 at ht
  let d0 := b02.toNat + b03.toNat + b04.toNat + b05.toNat + b06.toNat
  have h0 : 2 ≤ d0 := by
    have h := (flags_degree L test (fun e => decide ((0 : Fin 7) = e.1 ∨ (0 : Fin 7) = e.2))).trans (hh 0)
    change b02.toNat + (b03.toNat + (b04.toNat + (b05.toNat + (b06.toNat)))) = _ at h
    have h' : 2 ≤ _ := hd 0
    rw [← h] at h'
    simpa only [d0,add_assoc] using h'
  let d1 := b12.toNat + b13.toNat + b14.toNat + b15.toNat + b16.toNat
  have h1 : 2 ≤ d1 := by
    have h := (flags_degree L test (fun e => decide ((1 : Fin 7) = e.1 ∨ (1 : Fin 7) = e.2))).trans (hh 1)
    change b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b16.toNat)))) = _ at h
    have h' : 2 ≤ _ := hd 1
    rw [← h] at h'
    simpa only [d1,add_assoc] using h'
  let d2 := b02.toNat + b12.toNat + b24.toNat + b25.toNat + b26.toNat
  have h2 : 2 ≤ d2 := by
    have h := (flags_degree L test (fun e => decide ((2 : Fin 7) = e.1 ∨ (2 : Fin 7) = e.2))).trans (hh 2)
    change b02.toNat + (b12.toNat + (b24.toNat + (b25.toNat + (b26.toNat)))) = _ at h
    have h' : 2 ≤ _ := hd 2
    rw [← h] at h'
    simpa only [d2,add_assoc] using h'
  let d3 := b03.toNat + b13.toNat + b34.toNat + b35.toNat + b36.toNat
  have h3 : 2 ≤ d3 := by
    have h := (flags_degree L test (fun e => decide ((3 : Fin 7) = e.1 ∨ (3 : Fin 7) = e.2))).trans (hh 3)
    change b03.toNat + (b13.toNat + (b34.toNat + (b35.toNat + (b36.toNat)))) = _ at h
    have h' : 2 ≤ _ := hd 3
    rw [← h] at h'
    simpa only [d3,add_assoc] using h'
  let d4 := b04.toNat + b14.toNat + b24.toNat + b34.toNat + b45.toNat + b46.toNat
  have h4 : 3 ≤ d4 := by
    have h := (flags_degree L test (fun e => decide ((4 : Fin 7) = e.1 ∨ (4 : Fin 7) = e.2))).trans (hh 4)
    change b04.toNat + (b14.toNat + (b24.toNat + (b34.toNat + (b45.toNat + (b46.toNat))))) = _ at h
    have h' : 3 ≤ _ := hd 4
    rw [← h] at h'
    simpa only [d4,add_assoc] using h'
  let d5 := b05.toNat + b15.toNat + b25.toNat + b35.toNat + b45.toNat + b56.toNat
  have h5 : 3 ≤ d5 := by
    have h := (flags_degree L test (fun e => decide ((5 : Fin 7) = e.1 ∨ (5 : Fin 7) = e.2))).trans (hh 5)
    change b05.toNat + (b15.toNat + (b25.toNat + (b35.toNat + (b45.toNat + (b56.toNat))))) = _ at h
    have h' : 3 ≤ _ := hd 5
    rw [← h] at h'
    simpa only [d5,add_assoc] using h'
  let d6 := b06.toNat + b16.toNat + b26.toNat + b36.toNat + b46.toNat + b56.toNat
  have h6 : 3 ≤ d6 := by
    have h := (flags_degree L test (fun e => decide ((6 : Fin 7) = e.1 ∨ (6 : Fin 7) = e.2))).trans (hh 6)
    change b06.toNat + (b16.toNat + (b26.toNat + (b36.toNat + (b46.toNat + (b56.toNat))))) = _ at h
    have h' : 3 ≤ _ := hd 6
    rw [← h] at h'
    simpa only [d6,add_assoc] using h'
  have sumd : d0 + d1 + d2 + d3 + d4 + d5 + d6 = 18 := by
    dsimp only [d0,d1,d2,d3,d4,d5,d6]
    change _ = 2 * 9
    rw [← ht]
    ring
  rw [← he]
  refine range_packed_bound f hf es 10 (by decide) 0 1 2 3 0 hn (by rw [hc]; decide) ?_
  rw [hc,show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm]
  exact core_table_74
    b02 b03 b04 b05 b06 h0 (by omega)
    b12 b13 b14 b15 b16 h1 (by omega)
    b24 b25 b26 h2 (by omega)
    b34 b35 b36 h3 (by omega)
    (hs 4 5 (by decide) (by decide))
    (hs 5 6 (by decide) (by decide))
    b45 b46 h4 (by omega)
    b56 h5 (by omega)
     h6 (by omega)
    sumd

end

section
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4096 in
lemma core_table_84 :
  ∀ b02 b03 b04 b05 b06 b07 : Bool,
  let d0 := (b02).toNat + (b03).toNat + (b04).toNat + (b05).toNat + (b06).toNat + (b07).toNat
  2 ≤ d0 → d0 ≤ 2 →
  ∀ b12 b13 b14 b15 b16 b17 : Bool,
  let d1 := (b12).toNat + (b13).toNat + (b14).toNat + (b15).toNat + (b16).toNat + (b17).toNat
  2 ≤ d1 → d0 + d1 ≤ 4 →
  ∀ b24 b25 b26 b27 : Bool,
  let d2 := (b02).toNat + (b12).toNat + (b24).toNat + (b25).toNat + (b26).toNat + (b27).toNat
  2 ≤ d2 → d0 + d1 + d2 ≤ 6 →
  ∀ b34 b35 b36 b37 : Bool,
  let d3 := (b03).toNat + (b13).toNat + (b34).toNat + (b35).toNat + (b36).toNat + (b37).toNat
  2 ≤ d3 → d0 + d1 + d2 + d3 ≤ 8 →
  b04.toNat * 1 + b14.toNat * 2 + b24.toNat * 4 + b34.toNat * 8 ≤ b05.toNat * 1 + b15.toNat * 2 + b25.toNat * 4 + b35.toNat * 8 →
  b05.toNat * 1 + b15.toNat * 2 + b25.toNat * 4 + b35.toNat * 8 ≤ b06.toNat * 1 + b16.toNat * 2 + b26.toNat * 4 + b36.toNat * 8 →
  b06.toNat * 1 + b16.toNat * 2 + b26.toNat * 4 + b36.toNat * 8 ≤ b07.toNat * 1 + b17.toNat * 2 + b27.toNat * 4 + b37.toNat * 8 →
  ∀ b45 b46 b47 : Bool,
  let d4 := (b04).toNat + (b14).toNat + (b24).toNat + (b34).toNat + (b45).toNat + (b46).toNat + (b47).toNat
  3 ≤ d4 → d0 + d1 + d2 + d3 + d4 ≤ 11 →
  ∀ b56 b57 : Bool,
  let d5 := (b05).toNat + (b15).toNat + (b25).toNat + (b35).toNat + (b45).toNat + (b56).toNat + (b57).toNat
  3 ≤ d5 → d0 + d1 + d2 + d3 + d4 + d5 ≤ 14 →
  ∀ b67 : Bool,
  let d6 := (b06).toNat + (b16).toNat + (b26).toNat + (b36).toNat + (b46).toNat + (b56).toNat + (b67).toNat
  3 ≤ d6 → d0 + d1 + d2 + d3 + d4 + d5 + d6 ≤ 17 →
  let d7 := (b07).toNat + (b17).toNat + (b27).toNat + (b37).toNat + (b47).toNat + (b57).toNat + (b67).toNat
  3 ≤ d7 → d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 ≤ 20 →
  d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 = 20 →
  let ps : List (Bool × (Fin 8 × Fin 8)) := [(b02, (0,2)), (b03, (0,3)), (b04, (0,4)), (b05, (0,5)), (b06, (0,6)), (b07, (0,7)), (b12, (1,2)), (b13, (1,3)), (b14, (1,4)), (b15, (1,5)), (b16, (1,6)), (b17, (1,7)), (b24, (2,4)), (b25, (2,5)), (b26, (2,6)), (b27, (2,7)), (b34, (3,4)), (b35, (3,5)), (b36, (3,6)), (b37, (3,7)), (b45, (4,5)), (b46, (4,6)), (b47, (4,7)), (b56, (5,6)), (b57, (5,7)), (b67, (6,7))]
  let es := (ps.filter Prod.fst).map Prod.snd
  let base : ℕ := 2 ^ 11
  let full : ℕ := (base ^ (2 ^ 10 : ℕ) - 1) / (base - 1)
  let zero := fun i j : Fin 8 => if i = j then full else 0
  let join := fun (e : Fin 8 × Fin 8) (w : ℕ) (g : Fin 8 → Fin 8 → ℕ) i j =>
    g i j ||| (w &&& ((g i e.1 &&& g j e.2) ||| (g i e.2 &&& g j e.1)))
  let step := fun (state : (Fin 8 → Fin 8 → ℕ) × (Fin 8 → Fin 8 → ℕ) × (ℕ → ℕ)) (p : (Fin 8 × Fin 8) × ℕ) =>
    let e := p.1
    let r := state.1
    let b := state.2.1
    let nr := full / (base ^ (2 ^ p.2 : ℕ) + 1)
    let rr := full ^^^ nr
    let ok := full ^^^ ((rr &&& r e.1 e.2) ||| (nr &&& b e.1 e.2))
    (join e rr r,join e nr b,fun j => (if j = 0 then 0 else state.2.2 (j - 1)) ||| (ok &&& state.2.2 j))
  let res := es.zipIdx.foldl step (zero,zero,fun _ => full)
  let r := res.1
  let b := res.2.1
  let mask := (r 0 1 ^^^ b 0 1) &&& (r 2 3 ^^^ b 2 3)
  let bad := r 0 1 ^^^ r 2 3
  let count := fun p => (full &&& (mask &&& p)) % (base - 1)
  let ok := fun t => count (t &&& bad) ≤ count (t &&& (full ^^^ bad))
  ok (res.2.2 0) ∧ ok (res.2.2 1) := by
  decide +kernel

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma apply_table_84 (H : Finset (Sym2 V)) (f : Fin 8 → V) (hf : Function.Injective f)
    (hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (hx : s(f 0,f 1) ∉ H) (hy : s(f 2,f 3) ∉ H) (hm : H.card = 10)
    (hd : ∀ i : Fin 8, (if i.val < 4 then 2 else 3) ≤ (H.filter fun e => f i ∈ e).card)
    (hs : let sig := fun j : Fin 8 => (decide (s(f 0,f j) ∈ H)).toNat * 1 + (decide (s(f 1,f j) ∈ H)).toNat * 2 + (decide (s(f 2,f j) ∈ H)).toNat * 4 + (decide (s(f 3,f j) ∈ H)).toNat * 8
          ∀ i j : Fin 8, 4 ≤ i.val → i.val < j.val → sig i ≤ sig j) :
    let X := fun A => if CE (f 0) (f 1) A then (1:ℤ) else 0
    let Y := fun A => if CE (f 2) (f 3) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (0 + i)
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  let edge (e : Fin 8 × Fin 8) := s(f e.1,f e.2)
  let L : List (Fin 8 × Fin 8) := [(0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]
  let test (e : Fin 8 × Fin 8) := decide (edge e ∈ H)
  let es := L.filter test
  obtain ⟨hn,he,hh⟩ := small_edges H f hf hu 0 1 2 3 hx hy L
    (by unfold L; decide +kernel) (by unfold L; decide +kernel)
  change (es.map edge).Nodup at hn
  change (es.map edge).toFinset = H at he
  have hc : (es.map edge).toFinset.card = 10 := he ▸ hm
  have hb : es.length = 10 := by rwa [List.toFinset_card_of_nodup hn,List.length_map] at hc
  have ht := (flags_size L test).trans hb
  let b02 := test (0,2)
  let b03 := test (0,3)
  let b04 := test (0,4)
  let b05 := test (0,5)
  let b06 := test (0,6)
  let b07 := test (0,7)
  let b12 := test (1,2)
  let b13 := test (1,3)
  let b14 := test (1,4)
  let b15 := test (1,5)
  let b16 := test (1,6)
  let b17 := test (1,7)
  let b24 := test (2,4)
  let b25 := test (2,5)
  let b26 := test (2,6)
  let b27 := test (2,7)
  let b34 := test (3,4)
  let b35 := test (3,5)
  let b36 := test (3,6)
  let b37 := test (3,7)
  let b45 := test (4,5)
  let b46 := test (4,6)
  let b47 := test (4,7)
  let b56 := test (5,6)
  let b57 := test (5,7)
  let b67 := test (6,7)
  change b02.toNat + (b03.toNat + (b04.toNat + (b05.toNat + (b06.toNat + (b07.toNat + (b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b16.toNat + (b17.toNat + (b24.toNat + (b25.toNat + (b26.toNat + (b27.toNat + (b34.toNat + (b35.toNat + (b36.toNat + (b37.toNat + (b45.toNat + (b46.toNat + (b47.toNat + (b56.toNat + (b57.toNat + (b67.toNat))))))))))))))))))))))))) = 10 at ht
  let d0 := b02.toNat + b03.toNat + b04.toNat + b05.toNat + b06.toNat + b07.toNat
  have h0 : 2 ≤ d0 := by
    have h := (flags_degree L test (fun e => decide ((0 : Fin 8) = e.1 ∨ (0 : Fin 8) = e.2))).trans (hh 0)
    change b02.toNat + (b03.toNat + (b04.toNat + (b05.toNat + (b06.toNat + (b07.toNat))))) = _ at h
    have h' : 2 ≤ _ := hd 0
    rw [← h] at h'
    simpa only [d0,add_assoc] using h'
  let d1 := b12.toNat + b13.toNat + b14.toNat + b15.toNat + b16.toNat + b17.toNat
  have h1 : 2 ≤ d1 := by
    have h := (flags_degree L test (fun e => decide ((1 : Fin 8) = e.1 ∨ (1 : Fin 8) = e.2))).trans (hh 1)
    change b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b16.toNat + (b17.toNat))))) = _ at h
    have h' : 2 ≤ _ := hd 1
    rw [← h] at h'
    simpa only [d1,add_assoc] using h'
  let d2 := b02.toNat + b12.toNat + b24.toNat + b25.toNat + b26.toNat + b27.toNat
  have h2 : 2 ≤ d2 := by
    have h := (flags_degree L test (fun e => decide ((2 : Fin 8) = e.1 ∨ (2 : Fin 8) = e.2))).trans (hh 2)
    change b02.toNat + (b12.toNat + (b24.toNat + (b25.toNat + (b26.toNat + (b27.toNat))))) = _ at h
    have h' : 2 ≤ _ := hd 2
    rw [← h] at h'
    simpa only [d2,add_assoc] using h'
  let d3 := b03.toNat + b13.toNat + b34.toNat + b35.toNat + b36.toNat + b37.toNat
  have h3 : 2 ≤ d3 := by
    have h := (flags_degree L test (fun e => decide ((3 : Fin 8) = e.1 ∨ (3 : Fin 8) = e.2))).trans (hh 3)
    change b03.toNat + (b13.toNat + (b34.toNat + (b35.toNat + (b36.toNat + (b37.toNat))))) = _ at h
    have h' : 2 ≤ _ := hd 3
    rw [← h] at h'
    simpa only [d3,add_assoc] using h'
  let d4 := b04.toNat + b14.toNat + b24.toNat + b34.toNat + b45.toNat + b46.toNat + b47.toNat
  have h4 : 3 ≤ d4 := by
    have h := (flags_degree L test (fun e => decide ((4 : Fin 8) = e.1 ∨ (4 : Fin 8) = e.2))).trans (hh 4)
    change b04.toNat + (b14.toNat + (b24.toNat + (b34.toNat + (b45.toNat + (b46.toNat + (b47.toNat)))))) = _ at h
    have h' : 3 ≤ _ := hd 4
    rw [← h] at h'
    simpa only [d4,add_assoc] using h'
  let d5 := b05.toNat + b15.toNat + b25.toNat + b35.toNat + b45.toNat + b56.toNat + b57.toNat
  have h5 : 3 ≤ d5 := by
    have h := (flags_degree L test (fun e => decide ((5 : Fin 8) = e.1 ∨ (5 : Fin 8) = e.2))).trans (hh 5)
    change b05.toNat + (b15.toNat + (b25.toNat + (b35.toNat + (b45.toNat + (b56.toNat + (b57.toNat)))))) = _ at h
    have h' : 3 ≤ _ := hd 5
    rw [← h] at h'
    simpa only [d5,add_assoc] using h'
  let d6 := b06.toNat + b16.toNat + b26.toNat + b36.toNat + b46.toNat + b56.toNat + b67.toNat
  have h6 : 3 ≤ d6 := by
    have h := (flags_degree L test (fun e => decide ((6 : Fin 8) = e.1 ∨ (6 : Fin 8) = e.2))).trans (hh 6)
    change b06.toNat + (b16.toNat + (b26.toNat + (b36.toNat + (b46.toNat + (b56.toNat + (b67.toNat)))))) = _ at h
    have h' : 3 ≤ _ := hd 6
    rw [← h] at h'
    simpa only [d6,add_assoc] using h'
  let d7 := b07.toNat + b17.toNat + b27.toNat + b37.toNat + b47.toNat + b57.toNat + b67.toNat
  have h7 : 3 ≤ d7 := by
    have h := (flags_degree L test (fun e => decide ((7 : Fin 8) = e.1 ∨ (7 : Fin 8) = e.2))).trans (hh 7)
    change b07.toNat + (b17.toNat + (b27.toNat + (b37.toNat + (b47.toNat + (b57.toNat + (b67.toNat)))))) = _ at h
    have h' : 3 ≤ _ := hd 7
    rw [← h] at h'
    simpa only [d7,add_assoc] using h'
  have sumd : d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 = 20 := by
    dsimp only [d0,d1,d2,d3,d4,d5,d6,d7]
    change _ = 2 * 10
    rw [← ht]
    ring
  rw [← he]
  refine range_packed_bound f hf es 11 (by decide) 0 1 2 3 0 hn (by rw [hc]; decide) ?_
  rw [hc,show es = ((L.map fun e => (test e,e)).filter Prod.fst).map Prod.snd
      from (marked_list L test).symm]
  exact core_table_84
    b02 b03 b04 b05 b06 b07 h0 (by omega)
    b12 b13 b14 b15 b16 b17 h1 (by omega)
    b24 b25 b26 b27 h2 (by omega)
    b34 b35 b36 b37 h3 (by omega)
    (hs 4 5 (by decide) (by decide))
    (hs 5 6 (by decide) (by decide))
    (hs 6 7 (by decide) (by decide))
    b45 b46 b47 h4 (by omega)
    b56 b57 h5 (by omega)
    b67 h6 (by omega)
     h7 (by omega)
    sumd

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma apply_table_83 (H : Finset (Sym2 V)) (f : Fin 8 → V) (hf : Function.Injective f)
    (_hu : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ ∃ i j, f i = a ∧ f j = b)
    (_hx : s(f 0,f 1) ∉ H) (_hy : s(f 0,f 2) ∉ H) (hm : H.card = 10)
    (hd : ∀ i : Fin 8, (if i.val < 3 then 2 else 3) ≤ (H.filter fun e => f i ∈ e).card)
    (_hs : let sig := fun j : Fin 8 => (decide (s(f 0,f j) ∈ H)).toNat * 1 + (decide (s(f 1,f j) ∈ H)).toNat * 2 + (decide (s(f 2,f j) ∈ H)).toNat * 4
          ∀ i j : Fin 8, 3 ≤ i.val → i.val < j.val → sig i ≤ sig j) :
    let X := fun A => if CE (f 0) (f 1) A then (1:ℤ) else 0
    let Y := fun A => if CE (f 0) (f 2) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + i
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  have hl := sum_le_sum (s := (univ : Finset (Fin 8))) (fun i _ => hd i)
  have he := degree_sum H (univ.image f)
  rw [sum_image hf.injOn,hm] at he
  have hc : (∑ i : Fin 8, (if i.val < 3 then 2 else 3 : ℕ)) = 21 := by decide +kernel
  omega

end

section
variable {V : Type*}

/-- Pick a cheaper enumeration order for the four marked vertices.
Interchanging the two queries or the ends of either query preserves
the signed count. -/
lemma order_marks (d : V → ℕ) (u v w t : V) :
    ∃ a b c e, (d a ≤ d b ∧ d c ≤ d e ∧ d a + d b ≤ d c + d e) ∧
      (s(a,b) = s(u,v) ∧ s(c,e) = s(w,t) ∨ s(a,b) = s(w,t) ∧ s(c,e) = s(u,v)) := by
  have orient (a b : V) : ∃ c e, d c ≤ d e ∧ s(c,e) = s(a,b) := by
    rcases le_total (d a) (d b) with h | h
    · exact ⟨a,b,h,rfl⟩
    · exact ⟨b,a,h,Sym2.eq_swap⟩
  obtain ⟨a,b,h₁,h₃⟩ := orient u v
  obtain ⟨c,e,h₂,h₄⟩ := orient w t
  rcases le_total (d a + d b) (d c + d e) with h | h
  · exact ⟨a,b,c,e,⟨h₁,h₂,h⟩,Or.inl ⟨h₃,h₄⟩⟩
  · exact ⟨c,e,a,b,⟨h₂,h₁,h⟩,Or.inr ⟨h₄,h₃⟩⟩

end

section
variable {V : Type*} [DecidableEq V]

lemma marked_swap {S : Finset V} {a b c d p q r t : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpair : s(p,q) = s(a,b) ∧ s(r,t) = s(c,d) ∨ s(p,q) = s(c,d) ∧ s(r,t) = s(a,b)) :
    p ∈ S ∧ q ∈ S ∧ r ∈ S ∧ t ∈ S ∧ p ≠ q ∧ p ≠ r ∧ p ≠ t ∧
      q ≠ r ∧ q ≠ t ∧ r ≠ t ∧ ({p,q,r,t} : Finset V) = {a,b,c,d} := by
  simp only [Sym2.eq_iff] at hpair
  have hu : ({p,q,r,t} : Finset V) = {a,b,c,d} := by
    ext i
    simp only [mem_insert,mem_singleton]
    grind only
  grind (splits := 18) only

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma use_table_3 (H : Finset (Sym2 V)) (a b c : V) (S : Finset V)
    (hS : S = univ.filter (fun v => ∃ w, s(v,w) ∈ H))
    {n : ℕ} (hs : S.card = n) (hlb : 6 ≤ n) (hub : n ≤ 8) (hm : H.card = n + 2 ∨ n = 6 ∧ 8 ≤ H.card)
    (h0 : a ∈ S) (h1 : b ∈ S) (h2 : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : s(a,b) ∉ H) (hy : s(a,c) ∉ H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hd : ∀ v ∈ S, 3 ≤ (H.filter (fun e => v ∈ e)).card + if v ∈ ({a,b,c} : Finset V) then 1 else 0) :
    let X := fun A => if CE (a) (b) A then (1:ℤ) else 0
    let Y := fun A => if CE (a) (c) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (H.card - (n+2) + i)
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  let T := [a,b,c]
  have ht : T.Nodup := by simp [T,hab,hac,hbc]
  have hsub : T.toFinset ⊆ S := by
    intro x h
    simp [T] at h
    rcases h with rfl|rfl|rfl <;> assumption
  let code := fun v => (decide (s(a,v) ∈ H)).toNat * 1 + (decide (s(b,v) ∈ H)).toNat * 2 + (decide (s(c,v) ∈ H)).toNat * 4
  obtain ⟨f,hf,hu,hl,hr,ho⟩ := sorted_labels S hs T ht hsub code
  let i0 : Fin n := ⟨0,by omega⟩
  let i1 : Fin n := ⟨1,by omega⟩
  let i2 : Fin n := ⟨2,by omega⟩
  have h0f : f i0 = a := hl i0 (by change 0 < 3; decide)
  have h1f : f i1 = b := hl i1 (by change 1 < 3; decide)
  have h2f : f i2 = c := hl i2 (by change 2 < 3; decide)
  have he := covers_edges H hb f (by rwa [← hS])
  have hd' (i : Fin n) : (if i.val < 3 then 2 else 3) ≤ (H.filter fun e => f i ∈ e).card := by
    have hi : f i ∈ S := by
      by_cases h : i.val < T.length
      · rw [hl _ h]
        exact hsub (List.mem_toFinset.mpr (List.getElem_mem _))
      · exact (mem_sdiff.mp (hr i (le_of_not_gt h))).1
    have h := hd _ hi
    split
    · split at h <;> omega
    · rename_i h'
      have hn : f i ∉ ({a,b,c} : Finset V) := by
        simpa [T] using (mem_sdiff.mp (hr i (le_of_not_gt h'))).2
      rw [if_neg hn] at h
      exact h
  have hc : let sig := fun j : Fin n => (decide (s(f i0,f j) ∈ H)).toNat * 1 + (decide (s(f i1,f j) ∈ H)).toNat * 2 + (decide (s(f i2,f j) ∈ H)).toNat * 4
            ∀ i j : Fin n, 3 ≤ i.val → i.val < j.val → sig i ≤ sig j := by
    intro sig i j hi hj
    simpa only [sig,h0f,h1f,h2f,code] using ho i j hi hj
  have hx' : s(f i0,f i1) ∉ H := by rwa [h0f,h1f]
  have hy' : s(f i0,f i2) ∉ H := by rwa [h0f,h2f]
  rw [← h0f, ← h1f, ← h2f]
  have hn : n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hn with rfl | rfl | rfl
  · exact apply_table_63 H f hf he hx' hy' (by omega) hd' hc
  · have h := apply_table_73 H f hf he hx' hy' (by omega) hd' hc
    simp only [show H.card - (7+2) = 0 by omega,zero_add] at h ⊢
    exact h
  · have h := apply_table_83 H f hf he hx' hy' (by omega) hd' hc
    simp only [show H.card - (8+2) = 0 by omega,zero_add] at h ⊢
    exact h

lemma use_table_4 (H : Finset (Sym2 V)) (a b c d : V) (S : Finset V)
    (hS : S = univ.filter (fun v => ∃ w, s(v,w) ∈ H))
    {n : ℕ} (hs : S.card = n) (hlb : 6 ≤ n) (hub : n ≤ 8) (hm : H.card = n + 2 ∨ n = 6 ∧ 8 ≤ H.card)
    (h0 : a ∈ S) (h1 : b ∈ S) (h2 : c ∈ S) (h3 : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hord : let deg := fun v => (H.filter fun e => v ∈ e).card
            deg a ≤ deg b ∧ deg c ≤ deg d ∧ deg a + deg b ≤ deg c + deg d)
    (hx : s(a,b) ∉ H) (hy : s(c,d) ∉ H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hd : ∀ v ∈ S, 3 ≤ (H.filter (fun e => v ∈ e)).card + if v ∈ ({a,b,c,d} : Finset V) then 1 else 0) :
    let X := fun A => if CE (a) (b) A then (1:ℤ) else 0
    let Y := fun A => if CE (c) (d) A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (H.card - (n+2) + i)
          then (1:ℤ) else 0) * ((X A - X (H \ A)) * (Y A - Y (H \ A))) := by
  let T := [a,b,c,d]
  have ht : T.Nodup := by simp [T,hab,hac,had,hbc,hbd,hcd]
  have hsub : T.toFinset ⊆ S := by
    intro x h
    simp [T] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  let code := fun v => (decide (s(a,v) ∈ H)).toNat * 1 + (decide (s(b,v) ∈ H)).toNat * 2 + (decide (s(c,v) ∈ H)).toNat * 4 + (decide (s(d,v) ∈ H)).toNat * 8
  obtain ⟨f,hf,hu,hl,hr,ho⟩ := sorted_labels S hs T ht hsub code
  let i0 : Fin n := ⟨0,by omega⟩
  let i1 : Fin n := ⟨1,by omega⟩
  let i2 : Fin n := ⟨2,by omega⟩
  let i3 : Fin n := ⟨3,by omega⟩
  have h0f : f i0 = a := hl i0 (by change 0 < 4; decide)
  have h1f : f i1 = b := hl i1 (by change 1 < 4; decide)
  have h2f : f i2 = c := hl i2 (by change 2 < 4; decide)
  have h3f : f i3 = d := hl i3 (by change 3 < 4; decide)
  have he := covers_edges H hb f (by rwa [← hS])
  have hd' (i : Fin n) : (if i.val < 4 then 2 else 3) ≤ (H.filter fun e => f i ∈ e).card := by
    have hi : f i ∈ S := by
      by_cases h : i.val < T.length
      · rw [hl _ h]
        exact hsub (List.mem_toFinset.mpr (List.getElem_mem _))
      · exact (mem_sdiff.mp (hr i (le_of_not_gt h))).1
    have h := hd _ hi
    split
    · split at h <;> omega
    · rename_i h'
      have hn : f i ∉ ({a,b,c,d} : Finset V) := by
        simpa [T] using (mem_sdiff.mp (hr i (le_of_not_gt h'))).2
      rw [if_neg hn] at h
      exact h
  have hc : let sig := fun j : Fin n => (decide (s(f i0,f j) ∈ H)).toNat * 1 + (decide (s(f i1,f j) ∈ H)).toNat * 2 + (decide (s(f i2,f j) ∈ H)).toNat * 4 + (decide (s(f i3,f j) ∈ H)).toNat * 8
            ∀ i j : Fin n, 4 ≤ i.val → i.val < j.val → sig i ≤ sig j := by
    intro sig i j hi hj
    simpa only [sig,h0f,h1f,h2f,h3f,code] using ho i j hi hj
  have hx' : s(f i0,f i1) ∉ H := by rwa [h0f,h1f]
  have hy' : s(f i2,f i3) ∉ H := by rwa [h2f,h3f]
  rw [← h0f, ← h1f, ← h3f, ← h2f]
  have hn : n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hn with rfl | rfl | rfl
  · exact apply_table_64 H f hf he hx' hy' (by omega)
      (by change (H.filter fun e => f i0 ∈ e).card ≤ (H.filter fun e => f i1 ∈ e).card ∧
            (H.filter fun e => f i2 ∈ e).card ≤ (H.filter fun e => f i3 ∈ e).card ∧
            (H.filter fun e => f i0 ∈ e).card + (H.filter fun e => f i1 ∈ e).card ≤
              (H.filter fun e => f i2 ∈ e).card + (H.filter fun e => f i3 ∈ e).card
          rw [h0f,h1f,h2f,h3f]
          exact hord) hd' hc
  · have h := apply_table_74 H f hf he hx' hy' (by omega) hd' hc
    simp only [show H.card - (7+2) = 0 by omega,zero_add] at h ⊢
    exact h
  · have h := apply_table_84 H f hf he hx' hy' (by omega) hd' hc
    simp only [show H.card - (8+2) = 0 by omega,zero_add] at h ⊢
    exact h

set_option maxHeartbeats 600000 in
/-- After the structural reductions, the small cases with rank above four
and nullity at least three have six to eight nonisolated vertices.
Count two thresholds on the total nullity of the colors. -/
lemma short_bounds (H : Finset (Sym2 V)) (a b c d : V)
    (hab : a ≠ b) (hcd : c ≠ d) (he : s(a,b) ≠ s(c,d))
    (hx : s(a,b) ∉ H) (hy : s(c,d) ∉ H)
    (h₁ : CE a b H) (h₂ : CE c d H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hg : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) (hr : 4 < Nat.card V - CC H)
    (hk : H.card + CC H - Nat.card V = 3 ∨
      Nat.card V - CC H = 5 ∧ 3 ≤ H.card + CC H - Nat.card V) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (H.card + CC H - Nat.card V - 3 + i)
          then (1:ℤ) else 0) * ((x A - x (H \ A)) * (y A - y (H \ A))) := by
  intro x y
  let S := univ.filter (fun v => ∃ w, s(v,w) ∈ H)
  have hn : S.card = Nat.card V - CC H + 1 := active_size H hs hab h₁
  have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _,active_mark hab h₁⟩
  have hb' : b ∈ S := mem_filter.mpr ⟨mem_univ _,active_mark hab.symm (SimpleGraph.Reachable.symm h₁)⟩
  have hc : c ∈ S := mem_filter.mpr ⟨mem_univ _,active_mark hcd h₂⟩
  have hd : d ∈ S := mem_filter.mpr ⟨mem_univ _,active_mark hcd.symm (SimpleGraph.Reachable.symm h₂)⟩
  have hne : H.Nonempty := by
    obtain ⟨w,hw⟩ := active_mark hab h₁
    exact ⟨_,hw⟩
  have hbound := core_bound H a b c d hne hb hg
  have hm : H.card = S.card + 2 ∨ S.card = 6 ∧ 8 ≤ H.card := by omega
  have hoff : H.card - (S.card+2) = H.card + CC H - Nat.card V - 3 := by omega
  have hL : 6 ≤ S.card := by omega
  have hU : S.card ≤ 8 := by omega
  have hdeg := degree_lower H a b c d hb hg
  have common {p q r : V} (hp : p ∈ S) (hq : q ∈ S) (hr' : r ∈ S) (hpq : s(p,q) = s(a,b))
      (hpr : s(p,r) = s(c,d)) (h : p ≠ q) (h' : p ≠ r)
      (hT : ({p,q,r} : Finset V) = {a,b,c,d}) :
      ∀ i : ℕ, i ≤ 1 →
        0 ≤ ∑ A ∈ H.powerset,
          (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + (H.card + CC H - Nat.card V - 3 + i)
            then (1:ℤ) else 0) * ((x A - x (H \ A)) * (y A - y (H \ A))) := by
    have hqr : q ≠ r := fun h => he (hpq.symm.trans (by rwa [h]))
    have h3 := use_table_3 H p q r S rfl rfl hL hU hm hp hq hr' h h' hqr
      (by rwa [hpq]) (by rwa [hpr]) hb (by rw [hT]; exact hdeg)
    simpa only [x,y,hoff,equal_query hpq,equal_query hpr] using h3
  by_cases hac : a = c
  · subst c
    exact common ha hb' hd rfl rfl hab hcd (by ext i; simp only [mem_insert,mem_singleton]; tauto)
  by_cases had : a = d
  · subst d
    exact common ha hb' hc rfl Sym2.eq_swap hab hcd.symm
      (by ext i; simp only [mem_insert,mem_singleton]; tauto)
  by_cases hbc : b = c
  · subst c
    exact common hb' ha hd Sym2.eq_swap rfl hab.symm hcd
      (by ext i; simp only [mem_insert,mem_singleton]; tauto)
  by_cases hbd : b = d
  · subst d
    exact common hb' ha hc Sym2.eq_swap Sym2.eq_swap hab.symm hcd.symm
      (by ext i; simp only [mem_insert,mem_singleton]; tauto)
  rw [← hoff]
  obtain ⟨p,q,r,t,hord,hpair⟩ :=
    order_marks (fun v => (H.filter fun e => v ∈ e).card) a b c d
  obtain ⟨hp,hq,hr',ht,hpq,hpr,hpt,hqr,hqt,hrt,hu⟩ :=
    marked_swap ha hb' hc hd hab hac had hbc hbd hcd hpair
  have he' : s(p,q) ∉ H ∧ s(r,t) ∉ H := by
    rcases hpair with ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [h,h']; exact ⟨hx,hy⟩
    · rw [h,h']; exact ⟨hy,hx⟩
  have hu' := use_table_4 H p q r t S rfl rfl hL hU hm hp hq hr' ht hpq hpr hpt hqr hqt hrt
    hord he'.1 he'.2 hb (by rw [hu]; exact hdeg)
  rcases hpair with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · simpa only [x,y,equal_query h₃,equal_query h₄] using hu'
  · simpa only [x,y,equal_query h₃,equal_query h₄,mul_comm] using hu'

lemma triple_bounds (H : Finset (Sym2 V)) (a b c d : V)
    (hab : a ≠ b) (hcd : c ≠ d) (he : s(a,b) ≠ s(c,d))
    (hx : s(a,b) ∉ H) (hy : s(c,d) ∉ H)
    (h₁ : CE a b H) (h₂ : CE c d H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hg : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) (hr : 4 < Nat.card V - CC H)
    (hk : H.card + CC H - Nat.card V = 3) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    ∀ i : ℕ, i ≤ 1 →
      0 ≤ ∑ A ∈ H.powerset,
        (if H.card + CC A + CC (H \ A) ≤ 2 * Nat.card V + i
          then (1:ℤ) else 0) * ((x A - x (H \ A)) * (y A - y (H \ A))) := by
  have h := short_bounds H a b c d hab hcd he hx hy h₁ h₂ hb hg hs hr (Or.inl hk)
  simpa only [hk, Nat.sub_self, zero_add] using h

lemma triple_forest (H : Finset (Sym2 V)) (a b c d : V)
    (hab : a ≠ b) (hcd : c ≠ d) (he : s(a,b) ≠ s(c,d))
    (hx : s(a,b) ∉ H) (hy : s(c,d) ∉ H)
    (h₁ : CE a b H) (h₂ : CE c d H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hg : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) (hr : 4 < Nat.card V - CC H)
    (hk : H.card + CC H - Nat.card V = 3) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = Nat.card V ∧ (H \ R).card + CC (H \ R) = Nat.card V,
      (x R - x (H \ R)) * (y R - y (H \ R)) := by
  intro x y
  have hi := triple_bounds H a b c d hab hcd he hx hy h₁ h₂ hb hg hs hr hk 0 (by decide)
  rw [sum_filter]
  apply le_trans hi
  refine le_of_eq (sum_congr rfl fun R hR => ?_)
  have ha := rank_size R
  have hb' := rank_size (H \ R)
  have hc := card_sdiff_add_card_eq_card (mem_powerset.mp hR)
  have hf : H.card + CC R + CC (H \ R) ≤ 2 * Nat.card V + 0 ↔
      R.card + CC R = Nat.card V ∧ (H \ R).card + CC (H \ R) = Nat.card V := by
    omega
  simp only [hf,x,y,ite_mul,one_mul,zero_mul]

lemma triple_lower (H : Finset (Sym2 V)) (a b c d : V)
    (hab : a ≠ b) (hcd : c ≠ d) (he : s(a,b) ≠ s(c,d))
    (hx : s(a,b) ∉ H) (hy : s(c,d) ∉ H)
    (h₁ : CE a b H) (h₂ : CE c d H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hg : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) (hr : 4 < Nat.card V - CC H)
    (hk : H.card + CC H - Nat.card V = 3) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      let L := Nat.card V + CC H - (CC R + CC B)
      ((L - 1).choose 1 : ℤ) * ((x R - x B) * (y R - y B)) := by
  intro x y
  have hi := triple_bounds H a b c d hab hcd he hx hy h₁ h₂ hb hg hs hr hk
  apply le_trans (add_nonneg (hi 0 (by decide)) (hi 1 le_rfl))
  rw [← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun R hR => ?_)
  have ha := rank_size R
  have hb' := rank_size (H \ R)
  have hc := card_sdiff_add_card_eq_card (mem_powerset.mp hR)
  dsimp only [x,y]
  rw [← add_mul,Nat.choose_one_right]
  congr 1
  split_ifs <;> omega

lemma rank_five_moment (H : Finset (Sym2 V)) (a b c d : V)
    (hab : a ≠ b) (hcd : c ≠ d) (he : s(a,b) ≠ s(c,d))
    (hx : s(a,b) ∉ H) (hy : s(c,d) ∉ H)
    (h₁ : CE a b H) (h₂ : CE c d H)
    (hb : ∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v)))
    (hg : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card V + CC H) (hr : Nat.card V - CC H = 5)
    (hk : 3 ≤ H.card + CC H - Nat.card V)
    (j : ℕ) (hj : 0 < j) (hj' : j ≤ 2) :
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      let L := Nat.card V + CC H - (CC R + CC B)
      ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) := by
  intro x y
  let L := fun R : Finset (Sym2 V) =>
    Nat.card V + CC H - (CC R + CC (H \ R))
  let D := fun R => (x R - x (H \ R)) * (y R - y (H \ R))
  have hs' := short_bounds H a b c d hab hcd he hx hy h₁ h₂ hb hg hs
    (by omega) (Or.inr ⟨hr,hk⟩)
  refine rank_five_weights H.powerset L D ?_ ?_ ?_ j hj hj'
  · refine le_trans (hs' 1 le_rfl) (le_of_eq (sum_congr rfl fun R _ => ?_))
    have h : H.card + CC R + CC (H \ R) ≤
        2 * Nat.card V + (H.card + CC H - Nat.card V - 3 + 1) ↔ 2 ≤ L R := by
      unfold L
      omega
    simp only [h,D,x,y]
  · refine le_trans (hs' 0 (by decide)) (le_of_eq (sum_congr rfl fun R _ => ?_))
    have h : H.card + CC R + CC (H \ R) ≤
        2 * Nat.card V + (H.card + CC H - Nat.card V - 3 + 0) ↔ 3 ≤ L R := by
      unfold L
      omega
    simp only [h,D,x,y]
  · exact large_overlap_positive H a b c d hr

end

section
/-- The arithmetic checker stores bounded nonnegative coefficients in
blocks. The radix is a power of two, so whole blocks can be selected. -/
lemma fold_digits (n b : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldr (fun i r => f i + r*b) 0 = ∑ i ∈ range n, f i*b^i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldr_cons,List.foldr_map,sum_range_succ']
    rw [ih (fun i => f (i+1)),sum_mul]
    simp only [pow_zero,mul_one,pow_succ,mul_assoc]
    exact add_comm _ _

lemma chunk_bit {n l : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^l)
    {i j : ℕ} (hi : i < n) (hj : j < l) :
    (∑ k ∈ range n, f k*(2^l)^k).testBit (l*i+j) = (f i).testBit j := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ',pow_zero,mul_one,← mul_assoc]
    simp_rw [mul_comm _ (2^l : ℕ),mul_assoc]
    rw [← mul_sum,Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [show l*(i+1)+j = l*i+j+l by ring,if_neg (by omega),Nat.add_sub_cancel]
      exact ih (fun k => f (k+1)) (fun k hk => hf _ (by omega)) (by omega)

lemma chunk_lt {n b : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < b) :
    (∑ k ∈ range n, f k*b^k) < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ']
    calc
      _ < 1 * b ^ n + f n * b ^ n := by
        rw [one_mul]; exact Nat.add_lt_add_right (ih (fun i hi => hf i (by omega))) _
      _ = (1 + f n)*b^n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := hf n (by omega); omega)

lemma chunk_eq {a b l : ℕ} (ha : a < 2^l) (hb : b < 2^l)
    (h : ∀ k < l, a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← Nat.mod_eq_of_lt ha,← Nat.mod_eq_of_lt hb,
    Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases hk : k < l <;> simp [hk,h k]

lemma rep_sum (b n : ℕ) (hb : 1 < b) :
    (b^n-1)/(b-1) = ∑ i ∈ range n, b^i := by
  have h : b^n = (∑ i ∈ range n, b^i)*(b-1)+1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,pow_succ,Nat.mul_sub_left_distrib (b^n) b 1,mul_one]
      have := Nat.mul_le_mul_left (b^n) hb.le
      omega
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

lemma chunk_slice {n l : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^l)
    {i : ℕ} (hi : i < n) :
    ((∑ k ∈ range n, f k*(2^l)^k) >>> (l*i)) % 2^l = f i := by
  apply chunk_eq (Nat.mod_lt _ (by positivity)) (hf _ hi)
  intro k hk
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,chunk_bit f hf hi hk]
  simp [hk]

lemma chunk_testbit {a m i : ℕ} (ha : a < 2^m) (h : m ≤ i) :
    a.testBit i = false :=
  Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) h))

lemma chunk_tail {a m n i : ℕ} (ha : a < (2^m)^n) (h : m*n ≤ i) :
    a.testBit i = false := by
  apply chunk_testbit _ h
  rw [pow_mul]
  exact ha

set_option maxRecDepth 8192 in
lemma column_slice (F : ℕ → ℕ → ℕ) (h : ∀ p < 15, ∀ q < 15, F p q < 2^440)
    {k : ℕ} (hk : k < 15) :
    let M := ∑ p ∈ range 15, (∑ q ∈ range 15, F p q*(2^440)^q)*(2^6600)^p
    let mask := (2^440-1)*(((2^6600)^15-1)/(2^6600-1))
    (M >>> (440*k)) &&& mask = ∑ p ∈ range 15, F p k*(2^6600)^p := by
  intro M mask
  have hm : mask = ∑ p ∈ range 15, (2^440-1)*(2^6600)^p := by
    unfold mask
    rw [rep_sum _ _ (by decide +kernel),mul_sum]
  have h₀ : ∀ p < 15, 2^440-1 < (2:ℕ)^6600 := fun _ _ => by decide +kernel
  have h₁ : ∀ p < 15, F p k < 2^6600 :=
    fun p hp => (h p hp k hk).trans (by decide +kernel)
  have h₂ : ∀ p < 15, (∑ q ∈ range 15, F p q*(2^440)^q) < 2^6600 :=
    fun p hp => (chunk_lt _ (h p hp)).trans_le (le_of_eq (by decide +kernel))
  rw [hm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 6600*15
  · have hp : i/6600 < 15 := by omega
    have hj : i%6600 < 6600 := by omega
    rw [show i = 6600*(i/6600) + i%6600 by omega,chunk_bit _ h₀ hp hj,
      Nat.testBit_two_pow_sub_one,chunk_bit _ h₁ hp hj]
    by_cases hj' : i%6600 < 440
    · have hq : 440*k+i%6600 < 6600 := by omega
      rw [Nat.testBit_shiftRight,show 440*k+(6600*(i/6600)+i%6600) =
        6600*(i/6600)+(440*k+i%6600) by omega]
      unfold M
      rw [chunk_bit _ h₂ hp hq,chunk_bit _ (h _ hp) hk hj']
      simp [hj']
    · rw [chunk_testbit (h _ hp k hk) (show 440 ≤ i%6600 by omega)]
      simp [hj']
  · rw [chunk_tail (chunk_lt _ h₀) (le_of_not_gt hi),
        chunk_tail (chunk_lt _ h₁) (le_of_not_gt hi),Bool.and_false]

lemma lane_compare {n : ℕ} (a b : ℕ → ℕ)
    (ha : ∀ i < n, a i < 2^39) (hb : ∀ i < n, b i < 2^39) :
    let B : ℕ := 2^40
    let O := 2^39*((B^n-1)/(B-1))
    let P := fun f : ℕ → ℕ => ∑ i ∈ range n, f i*B^i
    O &&& (O+P a-P b) = O → ∀ i < n, b i ≤ a i := by
  intro B O P h i hi
  let c := fun j => 2^39+a j-b j
  have hc : ∀ j < n, c j < 2^40 := by
    intro j hj
    specialize ha j hj
    unfold c
    omega
  have ho : O = P (fun _ => 2^39) := by
    unfold O P; rw [rep_sum _ _ (by decide),mul_sum]
  have hp : O+P a-P b = P c := by
    suffices O + P a = P c + P b by omega
    rw [ho]
    unfold P
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_mul,← add_mul]
    specialize hb j (mem_range.mp hj)
    apply congrArg (· * B^j)
    change 2^39+a j=c j+b j
    unfold c
    omega
  have he := congrArg (fun z : ℕ => z.testBit (40*i+39)) h
  change (O &&& (O+P a-P b)).testBit _ = O.testBit _ at he
  rw [hp,ho,Nat.testBit_and] at he
  unfold P B at he
  rw [chunk_bit _ hc hi (by decide),
    chunk_bit _ (fun j (_ : j < n) => show (2:ℕ)^39 < 2^40 by decide) hi (by decide),
    show Nat.testBit (2^39) 39 = true by decide,Bool.true_and] at he
  by_contra hn
  have ht : c i < 2^39 := by unfold c; omega
  rw [Nat.testBit_lt_two_pow ht] at he
  contradiction

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
lemma reindex_chunk (F : ℕ → ℕ → ℕ) (h : ∀ p < 15, ∀ q < 15, F p q < 2^440)
    (a b : ℕ → ℕ) (ha : ∀ i < 15, a i < 15) (hb : ∀ i < 15, b i < 15) :
    let D : ℕ := 2^440
    let grid := fun f : ℕ → ℕ → ℕ => ∑ p ∈ range 15,
      (∑ q ∈ range 15, f p q*D^q)*(D^15)^p
    let mask := (D-1)*((D^225-1)/(D^15-1))
    let C := ∑ q ∈ range 15, ((grid F >>> (440*b q)) &&& mask)*D^q
    (∑ p ∈ range 15, ((C >>> (6600*a p)) % D^15)*(D^15)^p) =
      grid (fun p q => F (a p) (b q)) := by
  intro D grid mask C
  have he : D^15 = 2^6600 := by unfold D; decide +kernel
  have hc : C = grid (fun p q => F p (b q)) := by
    unfold C
    conv_rhs => unfold grid; simp only [sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    have ht := column_slice F h (hb _ (mem_range.mp hq))
    change ((grid F >>> (440*b q)) &&& mask)*D^q = _
    have ht' : (grid F >>> (440*b q)) &&& mask =
        ∑ p ∈ range 15, F p (b q)*(D^15)^p := by
      unfold grid mask
      rw [show D^225 = (D^15)^15 from pow_mul D 15 15,he]
      exact ht
    rw [ht',sum_mul]
    refine sum_congr rfl fun p _ => ?_
    exact mul_right_comm _ _ _
  rw [hc]
  unfold grid
  rw [he]
  refine sum_congr rfl fun p hp => ?_
  apply congrArg (· * (2^6600)^p)
  refine chunk_slice _ (fun i hi => ?_) (ha _ (mem_range.mp hp))
  rw [← he]
  exact chunk_lt _ (fun j hj => h i hi _ (hb _ hj))

lemma blocks_sum (f : ℕ → ℕ) (n k : ℕ) :
    (∑ i ∈ range (n*k), f i) =
      ∑ i ∈ range n, ∑ j ∈ range k, f (i*k+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma flat_grid (B : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    let D := B^11
    (∑ i ∈ range 2475, f (i/165) (i/11%15) (i%11)*B^i) =
      ∑ i ∈ range 15, (∑ j ∈ range 15, (∑ d ∈ range 11, f i j d*B^d)*D^j)*(D^15)^i := by
  intro D
  rw [show 2475 = 15*165 by rfl,blocks_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show 165 = 15*11 by rfl,blocks_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  replace hj := mem_range.mp hj
  replace hd := mem_range.mp hd
  let k := i*(15*11)+(j*11+d)
  rw [show k / (15*11) = i by unfold k; omega,show k/11%15 = j by unfold k; omega,
    show k%11 = d by unfold k; omega]
  rw [show i*(15*11)+(j*11+d) = d+11*j+11*15*i by ring,pow_add,pow_add,pow_mul B 11 j,
    pow_mul B (11*15) i,pow_mul B 11 15]
  unfold D
  simp only [mul_assoc]

lemma shift_grid {R : Type*} [CommSemiring R] (f : ℕ → ℕ) (b : R)
    (w k : ℕ) (hk : k < 5) :
    (∑ d ∈ range 11, ((if k ≤ d ∧ d < k+7 then w*f (d-k) else 0 : ℕ) : R)*b^d) =
      (w:R)*b^k*(∑ d ∈ range 7, (f d : R)*b^d) := by
  rw [mul_sum]
  refine (sum_subset_zero_on_sdiff (filter_subset (fun d => k ≤ d ∧ d < k+7) (range 11)) ?_
    (fun d _ => rfl)).symm.trans ?_
  · intro d hd
    have hh := mem_sdiff.mp hd
    rw [if_neg (show ¬(k ≤ d ∧ d < k+7) from fun he => hh.2 (mem_filter.mpr ⟨hh.1,he⟩))]
    simp
  refine sum_bij' (fun d _ => d-k) (fun d _ => k+d) ?_ ?_ ?_ ?_ ?_
  · intro d hd; simp at hd ⊢; omega
  · intro d hd; simp at hd ⊢; omega
  · intro d hd; simp at hd; omega
  · intro d _; omega
  · intro d hd
    have h := (mem_filter.mp hd).2
    rw [if_pos h,Nat.cast_mul]
    conv_lhs => rhs; rw [← Nat.add_sub_of_le h.1,pow_add]
    ring

lemma lane_terms (x : ℝ) (L : List (ℕ × ℕ × (ℕ → ℕ → ℕ → ℕ)))
    (h : ∀ p ∈ L, p.2.1 < 5 ∧ ∀ i j d, p.2.2 i j d < 512) :
    let B : ℕ := 2^40
    let D := B^11
    let E := fun (f : ℕ → ℕ → ℕ → ℕ) n =>
      ∑ i ∈ range 15, (∑ j ∈ range 15, (∑ d ∈ range n, f i j d*B^d)*D^j)*(D^15)^i
    let Y := fun (f : ℕ → ℕ → ℕ → ℕ) n i j =>
      ∑ d ∈ range n, (f i j d:ℝ)*x^d
    ∃ f, (∀ i j d, f i j d ≤ (L.map Prod.fst).sum*512) ∧
      E f 11 = (L.map fun p => p.1*B^p.2.1*E p.2.2 7).sum ∧
      ∀ i j, Y f 11 i j = (L.map fun p => (p.1:ℝ)*x^p.2.1*Y p.2.2 7 i j).sum := by
  intro B D E Y
  induction L with
  | nil => exact ⟨fun _ _ _ => 0,by simp [E,Y]⟩
  | cons p L ih =>
    obtain ⟨f,hf,he,hy⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨hk,hu⟩ := h p (List.mem_cons_self ..)
    let g := fun i j (d : ℕ) =>
      if p.2.1 ≤ d ∧ d < p.2.1+7 then p.1*p.2.2 i j (d-p.2.1) else 0
    refine ⟨fun i j d => g i j d + f i j d,?_,?_,?_⟩
    · intro i j d
      rw [List.map_cons,List.sum_cons,add_mul]
      refine Nat.add_le_add ?_ (hf _ _ _)
      unfold g
      split
      · exact Nat.mul_le_mul_left _ (hu _ _ _).le
      · exact Nat.zero_le _
    · rw [List.map_cons,List.sum_cons,← he]
      have ht (i j) : (∑ d ∈ range 11, g i j d * B^d) =
          p.1*B^p.2.1*(∑ d ∈ range 7, p.2.2 i j d*B^d) := by
        simpa only [Nat.cast_id,g] using shift_grid (p.2.2 i j) B p.1 p.2.1 hk
      unfold E
      simp only [add_mul,sum_add_distrib,ht,mul_assoc,← mul_sum]
    · intro i j
      rw [List.map_cons,List.sum_cons,← hy]
      unfold Y
      simp only [Nat.cast_add,add_mul,sum_add_distrib]
      exact congrArg (· + _) (shift_grid (p.2.2 i j) x p.1 p.2.1 hk)

lemma lane_linear (x : ℝ) (hx : 0 ≤ x) (L R : List (ℕ × ℕ × (ℕ → ℕ → ℕ → ℕ)))
    (h : ∀ M ∈ [L,R], (M.map Prod.fst).sum ≤ 1024 ∧
      ∀ p ∈ M, p.2.1 < 5 ∧ ∀ i j d, p.2.2 i j d < 512) :
    let B : ℕ := 2^40
    let D := B^11
    let E := fun (f : ℕ → ℕ → ℕ → ℕ) n =>
      ∑ i ∈ range 15, (∑ j ∈ range 15, (∑ d ∈ range n, f i j d*B^d)*D^j)*(D^15)^i
    let Y := fun (f : ℕ → ℕ → ℕ → ℕ) n i j =>
      ∑ d ∈ range n, (f i j d:ℝ)*x^d
    let z := fun (_ _ _ : ℕ) => 128
    let A := fun L : List (ℕ × ℕ × (ℕ → ℕ → ℕ → ℕ)) => (L.map fun p => p.1*B^p.2.1*E p.2.2 7).sum
    let W := fun L : List (ℕ × ℕ × (ℕ → ℕ → ℕ → ℕ)) => (L.map fun p => p.1*B^p.2.1).sum
    let V := fun (L : List (ℕ × ℕ × (ℕ → ℕ → ℕ → ℕ))) i j =>
      (L.map fun p => (p.1:ℝ)*x^p.2.1*(Y p.2.2 7 i j-Y z 7 i j)).sum
    let O := 2^39*((B^2475-1)/(B-1))
    O &&& (O+A L+E z 7*W R-(A R+E z 7*W L)) = O →
      ∀ i < 15, ∀ j < 15, V R i j ≤ V L i j := by
  intro B D E Y z A W V O hm i hi j hj
  let Z := (List.map fun p : ℕ × ℕ × (ℕ → ℕ → ℕ → ℕ) => (p.1,p.2.1,z))
  have hz (M) : A (Z M) = E z 7 * W M := by
    unfold A W Z
    rw [List.map_map,mul_comm,← List.sum_map_mul_right]
    rfl
  have aux (M) (he : M ∈ [L,R]) :
      ∃ f g, (∀ a b d, f a b d ≤ 1024*512 ∧ g a b d ≤ 1024*512) ∧
      E f 11 = A M ∧ E g 11 = E z 7 * W M ∧ Y f 11 i j - Y g 11 i j = V M i j := by
    obtain ⟨hw,hp⟩ := h M he
    have hh : ∀ p ∈ Z M, p.2.1 < 5 ∧ ∀ a b d, p.2.2 a b d < 512 := by
      intro p ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact ⟨(hp v hv).1,fun _ _ _ => show 128 < (512:ℕ) by decide⟩
    obtain ⟨f,hf,h₁,h₂⟩ := lane_terms x M hp
    obtain ⟨g,hg,h₃,h₄⟩ := lane_terms x (Z M) hh
    have h' : ((Z M).map Prod.fst).sum ≤ 1024 := by rw [show (Z M).map Prod.fst = M.map Prod.fst from List.map_map]; exact hw
    refine ⟨f,g,fun a b d => ⟨(hf a b d).trans (Nat.mul_le_mul_right _ hw),
      (hg a b d).trans (Nat.mul_le_mul_right _ h')⟩,h₁,h₃.trans (hz M),?_⟩
    dsimp only at h₂ h₄
    unfold V Y
    rw [h₂ i j,h₄ i j]
    unfold Z
    rw [List.map_map]
    rw [sub_eq_iff_eq_add,← List.sum_map_add]
    apply congrArg List.sum
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp_apply]
    ring
  obtain ⟨a,b,hab,ha,hb,hL⟩ := aux L (by simp)
  obtain ⟨c,d,hcd,hc,hd,hR⟩ := aux R (by simp)
  let F := fun (a b : ℕ → ℕ → ℕ → ℕ) (k : ℕ) =>
    a (k/165) (k/11%15) (k%11) + b (k/165) (k/11%15) (k%11)
  have he (f g : ℕ → ℕ → ℕ → ℕ) :
      (∑ k ∈ range 2475, F f g k*B^k) = E f 11 + E g 11 := by
    simp only [F,add_mul,sum_add_distrib,flat_grid]
    rfl
  have h₀ : ∀ k < 2475, F c b k ≤ F a d k := by
    apply lane_compare
    · intro k _
      exact (Nat.add_le_add (hab ..).1 (hcd ..).2).trans_lt (by decide)
    · intro k _
      exact (Nat.add_le_add (hcd ..).1 (hab ..).2).trans_lt (by decide)
    · dsimp only
      rw [he,he,ha,hd,hc,hb,← add_assoc]
      unfold O B at hm
      exact hm
  rw [← hR,← hL]
  suffices Y c 11 i j + Y b 11 i j ≤ Y a 11 i j + Y d 11 i j by linarith only [this]
  unfold Y
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  replace hk := mem_range.mp hk
  let u := 165*i+11*j+k
  have hy := h₀ u (by unfold u; omega)
  unfold F at hy
  rw [show u/165=i by unfold u; omega,show u/11%15=j by unfold u; omega,
    show u%11=k by unfold u; omega] at hy
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hy) (pow_nonneg hx _)

set_option maxHeartbeats 65000 in
set_option maxRecDepth 1200 in
lemma lane_grid (B D : ℕ) (hB : B = 2^40) (hD : D = 2^440) (op dig : ℕ → ℕ → ℕ) (addr : ℕ → ℕ → ℕ → ℕ)
    (ho : ∀ a < 16, ∀ i < 15, op a i < 15)
    (hd : ∀ i j, dig i j < 512)
    (ha : ∀ r < 36, ∀ i < 15, ∀ j < 15, addr r i j < 66) :
  let ev := fun (n b : ℕ) (f : ℕ → ℕ) =>
    (List.range n).foldr (fun i r => f i + r*b) 0
  let catalog := ev 66 (B^7) (fun h => ev 7 B (dig h))
  let data := fun a => (catalog >>> (280*a)) % B^7
  let grid := fun r => ev 15 (D^15) (fun p => ev 15 D (fun q =>
      data (addr r p q)))
  let values := (List.range 36).map grid
  let base := fun r : ℕ => values[r]?.getD 0
  let mask := (D-1)*((D^225-1)/(D^15-1))
  let cols := fun r b => ev 15 D (fun q =>
      ((base r >>> (440*op b q)) &&& mask))
  let mat := fun r a b => ev 15 (D^15) (fun p =>
      (cols r b >>> (6600*op a p)) % D^15)
  let E := fun (f : ℕ → ℕ → ℕ → ℕ) n =>
    ∑ i ∈ range 15, (∑ j ∈ range 15, (∑ d ∈ range n, f i j d*B^d)*D^j)*(D^15)^i
  let F := fun r i j d => dig (addr r i j) d
  ∀ r < 36, base r = E (F r) 7 ∧ ∀ a < 16, ∀ b < 16,
    mat r a b = E (fun i j => F r (op a i) (op b j)) 7 := by
  intro ev catalog data grid values base mask cols mat E F r hr
  have ht (a) : (∑ i ∈ range 7, dig a i*B^i) < B^7 :=
    chunk_lt _ (fun i _ => (hd a i).trans (by rw [hB]; decide))
  have he (a) (h : a < 66) : data a = ∑ i ∈ range 7, dig a i*B^i := by
    have hu : B^7 = 2^280 := by rw [hB]; decide +kernel
    unfold data catalog ev
    simp only [fold_digits,hu]
    exact chunk_slice _ (fun i _ => (ht _).trans_le hu.le) h
  have hb : base r = grid r := by
    unfold base values
    rw [List.getElem?_map,List.getElem?_range hr]
    rfl
  have hx : base r = E (F r) 7 := by
    rw [hb]
    unfold grid ev E F
    simp only [fold_digits]
    refine sum_congr rfl fun i hi => ?_
    refine congrArg (fun z : ℕ => z * (D^15)^i) ?_
    refine sum_congr rfl fun j hj => ?_
    rw [he _ (ha _ hr _ (mem_range.mp hi) _ (mem_range.mp hj))]
  refine ⟨hx,fun a ha' b hb' => ?_⟩
  let G := fun i j => ∑ d ∈ range 7, F r i j d*B^d
  have hg (i) (_ : i < 15) (j) (_ : j < 15) : G i j < 2^440 :=
    (ht _).trans_le ((Nat.pow_le_pow_right (show 0 < B by rw [hB]; decide)
      (show 7 ≤ 11 by decide)).trans (le_of_eq (show B^11=2^440 by rw [hB]; decide +kernel)))
  have hh := reindex_chunk G hg _ _ (ho a ha') (ho b hb')
  unfold mat cols ev
  simp only [fold_digits,hx]
  simpa only [E,mask,← hD,G] using hh

set_option maxHeartbeats 600000 in
lemma lane_cert (x : ℝ) (hx : 0 ≤ x)
    (F : ℕ × ℕ → ℕ → ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hf : ∀ p i j d, F p i j d < 512) (hh : ∀ r i j d, H r i j d < 512)
    (L : List (ℕ × ℕ)) (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (hn : n ≤ 32)
    (hl : L.length ≤ 16) (hr : (R.map fun p => p.2.2).sum ≤ 1024)
    (hk : ∀ p ∈ R, p.2.1 < 5) :
    let B : ℕ := 2^40
    let D := B^11
    let E := fun (f : ℕ → ℕ → ℕ → ℕ) n =>
      ∑ i ∈ range 15, (∑ j ∈ range 15, (∑ d ∈ range n, f i j d*B^d)*D^j)*(D^15)^i
    let Y := fun (f : ℕ → ℕ → ℕ → ℕ) n i j =>
      ∑ d ∈ range n, (f i j d:ℝ)*x^d
    let z := fun (_ _ _ : ℕ) => 128
    let V := fun (f : ℕ → ℕ → ℕ → ℕ) i j => Y f 7 i j - Y z 7 i j
    let Q := fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 &&& p.2 = 0
    let O := 2^39*((B^2475-1)/(B-1))
    let c := fun p => if Q p then B+1 else 1
    let l := n*(L.map fun p => c p*E (F p) 7).sum
    let r := (R.map fun p => p.2.2*B^p.2.1*E (H p.1) 7).sum
    let u := n*(L.map c).sum
    let v := (R.map fun p => p.2.2*B^p.2.1).sum
    O &&& (O+l+E z 7*v-(r+E z 7*u)) = O → ∀ i < 15, ∀ j < 15,
    (R.map fun p => (p.2.2:ℝ)*x^p.2.1*V (H p.1) i j).sum ≤
    n*(L.map fun p => (if Q p then x+1 else 1)*V (F p) i j).sum := by
  intro B D E Y z V Q O c l r u v hm i hi j hj
  let L' := (L.map fun p => (n,0,F p)) ++
    (L.map fun p => (if Q p then n else 0,1,F p))
  let R' := R.map fun p => (p.2.2,p.2.1,H p.1)
  have he (f : (ℕ → ℕ → ℕ → ℕ) → ℕ) :
      (L'.map fun p => p.1*B^p.2.1*f p.2.2).sum =
        n*(L.map fun p => c p*f (F p)).sum := by
    unfold L'
    rw [List.map_append,List.map_map,List.map_map,List.sum_append,← List.sum_map_add,
      ← List.sum_map_mul_left]
    apply congrArg List.sum
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp_apply,c]
    by_cases h : Q p <;> simp only [h,if_true,if_false] <;> ring
  have hh' : ∀ M ∈ [L',R'], (M.map Prod.fst).sum ≤ 1024 ∧
      ∀ p ∈ M, p.2.1 < 5 ∧ ∀ i j d, p.2.2 i j d < 512 := by
    intro M h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · have hL : L'.length ≤ 32 := by simp [L']; omega
      refine ⟨le_trans (List.sum_le_card_nsmul _ 32 ?_) ?_,?_⟩
      · intro w hw
        simp only [L',List.map_append,List.map_map,Function.comp_apply,List.mem_append,List.mem_map] at hw
        rcases hw with ⟨p,_,rfl⟩|⟨p,_,rfl⟩
        · exact hn
        · split <;> omega
      · rw [List.length_map,smul_eq_mul]; omega
      · intro p hp
        simp only [L',List.mem_append,List.mem_map] at hp
        rcases hp with ⟨w,_,rfl⟩|⟨w,_,rfl⟩ <;> exact ⟨by norm_num,hf w⟩
    · unfold R'
      rw [List.map_map]
      refine ⟨hr,fun p hp => ?_⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
      exact ⟨hk w hw,hh _⟩
  have ho : (L'.map fun p => p.1*B^p.2.1).sum = u := by
    have := he (fun _ => 1)
    simp only [mul_one] at this
    exact this
  have hc := lane_linear x hx L' R' hh'
  dsimp only at hc
  change O &&& (O+l+E z 7*v-(r+E z 7*u)) = O at hm
  have ha : (L'.map fun p => p.1*B^p.2.1*E p.2.2 7).sum = l := he (fun f => E f 7)
  unfold l r u v O B at hm
  have hm' := hc (by
    simp only [R',List.map_map]
    rw [ha,ho]
    exact hm) i hi j hj
  unfold R' at hm'
  rw [List.map_map] at hm'
  refine hm'.trans (le_of_eq ?_)
  unfold L'
  rw [List.map_append,List.map_map,List.map_map,List.sum_append,← List.sum_map_add,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun p _ => ?_
  dsimp only [Function.comp_apply,V,Y,z]
  by_cases h : Q p <;> simp only [h,if_true,if_false,Nat.cast_zero] <;> ring

lemma lane_offset (B D : ℕ) (hb : 1 < B) (hd : 1 < D) :
    (∑ i ∈ range 15, (∑ j ∈ range 15, (∑ d ∈ range 7, 128*B^d)*D^j)*(D^15)^i) =
      128*((B^7-1)/(B-1))*((D^225-1)/(D-1)) := by
  rw [rep_sum _ _ hb,rep_sum _ _ hd,blocks_sum _ 15 15,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add,pow_mul,← mul_sum]
  ring

set_option maxHeartbeats 800000 in
lemma lane_reflect (x : ℝ) (hx : 0 ≤ x) (op dig : ℕ → ℕ → ℕ) (addr : ℕ → ℕ → ℕ → ℕ)
    (ho : ∀ a < 16, ∀ i < 15, op a i < 15)
    (hd : ∀ i j, dig i j < 512)
    (ha : ∀ r < 36, ∀ i < 15, ∀ j < 15, addr r i j < 66)
    (bags : ℕ → List (ℕ × ℕ))
    (witness : ℕ → ℕ → ℕ × List (ℕ × ℕ × ℕ))
    (hbags : ∀ k < 81, ∀ p ∈ bags k, p.1 < 16 ∧ p.2 < 16) :
  let B : ℕ := 2^40
  let D := B^11
  let ev := fun (n b : ℕ) (f : ℕ → ℕ) =>
    (List.range n).foldr (fun i r => f i + r*b) 0
  let catalog := ev 66 (B^7) (fun h => ev 7 B (dig h))
  let data := fun a => (catalog >>> (280*a)) % B^7
  let grid := fun r => ev 15 (D^15) (fun p => ev 15 D (fun q =>
      data (addr r p q)))
  let values := (List.range 36).map grid
  let base := fun r : ℕ => values[r]?.getD 0
  let mask := (D-1)*((D^225-1)/(D^15-1))
  let cols := fun r b => ev 15 D (fun q =>
      ((base r >>> (440*op b q)) &&& mask))
  let mat := fun r a b => ev 15 (D^15) (fun p =>
      (cols r b >>> (6600*op a p)) % D^15)
  let Z := 128 * ((B^7-1)/(B-1)) * ((D^225-1)/(D-1))
  let O := 2^39 * ((B^2475-1)/(B-1))
  let coeff := fun (a b : ℕ) => if a ≠ 0 ∧ b ≠ 0 ∧ a &&& b = 0 then B+1 else 1
  let test := fun k r =>
    let y := witness k r
    let L := bags k
    let left := y.1 * (L.map fun p => coeff p.1 p.2 * mat r p.1 p.2).sum
    let right := (y.2.map fun p => p.2.2 * B^p.2.1 * base p.1).sum
    let c := y.1 * (L.map fun p => coeff p.1 p.2).sum
    let e := (y.2.map fun p => p.2.2 * B^p.2.1).sum
    (O &&& ((O+left+Z*e)-(right+Z*c))) == O &&
      (0 < y.1 && y.1 ≤ 32 && L.length ≤ 16 && (y.2.map fun p => p.2.2).sum ≤ 1024 &&
        y.2.all (fun p => p.1 < 36 && p.2.1 < 5))
  let H := fun r i j => (∑ d ∈ range 7, (dig (addr r i j) d:ℝ)*x^d) -
      ∑ d ∈ range 7, (128:ℝ)*x^d
  let Q := fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 &&& p.2 = 0
  (∀ k < 81, ∀ r < 36, test k r = true) →
    ∀ k < 81, ∀ r < 36, ∃ n : ℕ, ∃ R : List (ℕ × ℕ × ℕ), 0 < n ∧
      (∀ p ∈ R, p.1 < 36) ∧ ∀ i < 15, ∀ j < 15,
      (R.map fun p => (p.2.2:ℝ)*x^p.2.1*H p.1 i j).sum ≤
      n*((bags k).map fun p => (if Q p then x+1 else 1)*H r (op p.1 i) (op p.2 j)).sum := by
  intro B D ev catalog data grid values base mask cols mat Z O coeff test H Q h k hk r hr
  let n := (witness k r).1
  let R := (witness k r).2
  let L := bags k
  let W := fun r i j d => dig (addr r i j) d
  let F := fun (p : ℕ × ℕ) i j => W r (op p.1 i) (op p.2 j)
  let E := fun f : ℕ → ℕ → ℕ → ℕ =>
    ∑ i ∈ range 15, (∑ j ∈ range 15, (∑ d ∈ range 7, f i j d*B^d)*D^j)*(D^15)^i
  have hh := h k hk r hr
  change ((O &&& ((O+n*(L.map fun p => coeff p.1 p.2 * mat r p.1 p.2).sum+
    Z*(R.map fun p => p.2.2*B^p.2.1).sum)-((R.map fun p => p.2.2*B^p.2.1*base p.1).sum+
    Z*(n*(L.map fun p => coeff p.1 p.2).sum)))) == O &&
      (0 < n && n ≤ 32 && L.length ≤ 16 && (R.map fun p => p.2.2).sum ≤ 1024 &&
        R.all (fun p => p.1 < 36 && p.2.1 < 5))) = true at hh
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at hh
  obtain ⟨hh,⟨⟨⟨hn,hn'⟩,hl⟩,hw⟩,hR⟩ := hh
  refine ⟨n,R,hn,fun p hp => (hR p hp).1,?_⟩
  have g := lane_grid B D rfl (by unfold D B; decide +kernel) op dig addr ho hd ha
  have hl' : (L.map fun p => coeff p.1 p.2 * mat r p.1 p.2) =
      L.map fun p => coeff p.1 p.2 * E (F p) := by
    refine List.map_congr_left fun p hp => ?_
    have ht := hbags k hk p hp
    exact congrArg (coeff p.1 p.2 * ·) ((g r hr).2 _ ht.1 _ ht.2)
  have hr' : (R.map fun p => p.2.2*B^p.2.1*base p.1) =
      R.map fun p => p.2.2*B^p.2.1*E (W p.1) := by
    refine List.map_congr_left fun p hp => ?_
    exact congrArg (p.2.2*B^p.2.1 * ·) ((g _ (hR p hp).1).1)
  have hz : Z = E (fun _ _ _ => 128) :=
    (lane_offset _ _ (by decide +kernel) (by decide +kernel)).symm
  rw [hl',hr',hz] at hh
  have he := lane_cert x hx F W (fun _ _ _ _ => hd ..) (fun _ _ _ _ => hd ..)
    L n R hn' hl hw (fun p hp => (hR p hp).2)
  unfold O B at hh
  exact he hh

/- The 15 states are restricted growth strings on four positions in
lexicographic order. Table T joins the blocks hit by an arm mask, and G
lists the possible intersection and xor keys. A indexes 66 polynomial
patterns in P by test and unordered pair of states. Each pattern stores
the coefficients of degrees 0 to 6, with a bias of 128. Tables U, R, H
supply the sparse nonnegative combinations and their denominators.

Each ordered pair has room for 11 digits. This leaves space to multiply
by powers of x through degree 4 without crossing into the next pair.
The high bit in every digit of O is set. The test checks those bits after
adding the proposed differences, with the bias removed. The bounds in
lane_linear preclude a carry or borrow between digits. No property of
the search that supplied the integers is assumed. -/
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
lemma lane_data :
  ∃ (op lab : ℕ → ℕ → ℕ) (rk key : ℕ → ℕ) (dig : ℕ → ℕ → ℕ) (addr : ℕ → ℕ → ℕ → ℕ)
    (witness : ℕ → ℕ → ℕ × List (ℕ × ℕ × ℕ)),
  let bags := fun (k : ℕ) => ((List.range 16).product (List.range 16)).filter fun p =>
    (p.1 &&& p.2)*16 + (p.1 ^^^ p.2) == key k
  let B : ℕ := 2^40
  let D := B^11
  let ev := fun (n b : ℕ) (f : ℕ → ℕ) =>
    (List.range n).foldr (fun i r => f i + r*b) 0
  let catalog := ev 66 (B^7) (fun h => ev 7 B (dig h))
  let data := fun a => (catalog >>> (280*a)) % B^7
  let grid := fun r => ev 15 (D^15) (fun p => ev 15 D (fun q =>
      data (addr r p q)))
  let values := (List.range 36).map grid
  let base := fun r : ℕ => values[r]?.getD 0
  let mask := (D-1)*((D^225-1)/(D^15-1))
  let cols := fun r b => ev 15 D (fun q =>
      ((base r >>> (440*op b q)) &&& mask))
  let mat := fun r a b => ev 15 (D^15) (fun p =>
      (cols r b >>> (6600*op a p)) % D^15)
  let Z := 128 * ((B^7-1)/(B-1)) * ((D^225-1)/(D-1))
  let O := 2^39 * ((B^2475-1)/(B-1))
  let coeff := fun (a b : ℕ) => if a ≠ 0 ∧ b ≠ 0 ∧ a &&& b = 0 then B+1 else 1
  let test := fun k r =>
    let y := witness k r
    let L := bags k
    let left := y.1 * (L.map fun p => coeff p.1 p.2 * mat r p.1 p.2).sum
    let right := (y.2.map fun p => p.2.2 * B^p.2.1 * base p.1).sum
    let c := y.1 * (L.map fun p => coeff p.1 p.2).sum
    let e := (y.2.map fun p => p.2.2 * B^p.2.1).sum
    (O &&& ((O+left+Z*e)-(right+Z*c))) == O &&
      (0 < y.1 && y.1 ≤ 32 && L.length ≤ 16 && (y.2.map fun p => p.2.2).sum ≤ 1024 &&
        y.2.all (fun p => p.1 < 36 && p.2.1 < 5))
  let segment := fun j : ℕ => (List.range 3).all fun k => (List.range 36).all (test (j*3+k))
  let batch := fun j : ℕ => segment (3*j) = true ∧ segment (3*j+1) = true ∧ segment (3*j+2) = true
  let sel := fun (u : ℕ) => (range 4).filter (fun i => u.testBit i)
  let X := fun i => if lab i 0 = lab i 1 then (1:ℤ) else 0
  let Y := fun i => if lab i 2 = lab i 3 then (1:ℤ) else 0
  ((List.range 4).all fun i => lab 14 i == i) = true ∧
  ((List.range 15).all fun i => rk i ≤ 3) = true ∧
  ((List.range 16).all fun u => (List.range 15).all fun p =>
    let W := (sel u).image (lab p)
    op u p < 15 && rk (op u p) + (if u = 0 then 0 else 1) == rk p + W.card &&
      (List.range 4).all fun i => (List.range 4).all fun j => decide
       (lab (op u p) i = lab (op u p) j ↔ lab p i = lab p j ∨ lab p i ∈ W ∧ lab p j ∈ W)) = true ∧
  ((List.range 16).all fun u => (List.range 16).all fun v => (List.range 81).any fun k =>
    (u &&& v)*16 + (u ^^^ v) == key k) = true ∧
  ((List.range 36).all fun r => (List.range 15).all fun i => (List.range 15).all fun j =>
    addr r i j < 66) = true ∧
  ((List.range 36).all fun r => (List.range 7).all fun d =>
    128 ≤ dig (addr r 14 14) d) = true ∧
  ((List.range 15).all fun i => (List.range 15).all fun j => (List.range 7).all fun d =>
    (dig (addr 0 i j) d : ℤ) - 128 == (Nat.choose (rk i + rk j) d:ℤ)*((X i-X j)*(Y i-Y j))) = true ∧
  (∀ a d, dig a d < 512) ∧
  batch 0 ∧ batch 1 ∧ batch 2 ∧ batch 3 ∧ batch 4 ∧ batch 5 ∧ batch 6 ∧ batch 7 ∧ batch 8 := by
  let T : ℕ := 5070466393196690972780464801239883009072664127180407235661105132546151092878880129616032457820016988674369655717758951934243940816697119402394843023417459242387195592690943053252129469293520245445957297261804197265371795419818611624082519551311899270923089630105525563920
  let op := fun (s i : ℕ) => (T >>> (4*(15*s+i))) % 16
  let G : ℕ := 1099011357412586328381863626869257696171448890294360718356836286472290767143580325688227389657387079549773113129144803083370466391344774929910680631044031123900989743885285473735864081183242584320
  let key := fun (k : ℕ) => (G >>> (8*k)) % 256
  let P : ℕ := 1225601742962523604409566281518670400967574710232738529739184858249043101863522381991868269954316213796598566370285401510261152284422783163784854096099547683301078960706156207815301363380872568848550767151921426869398086559449735854018824544119502622652217022885222868318076429758547459834161018639890831483340803583701198025334787455881187139328516542115809453236171331331315456962025116056873593411510791715984946814708950421741578138108797447092188133499759639952135339572584596745960416166987681673888863613563316875681157180519737141958869790657175257527023268618541718529419449311147035154364174867473155585811429727142945385084663725584644180420713489393317079215595134970381820810504727390183927837298904585275781126826988238698195092547609978821066643911074571551065245988091475847309464778346571821012881440654328321042040411792441777893759528347165525648393470435355036273336702753197992836744299939236666813048006113931475058931043338347455025397851147094248124308560260998103735954597718007415416573996570548356279785454188076463898574468808722658076281014639090333186795601562716708227751543126634873523608767067838220261681431888284145737100017282963565882113096861989089730237178784807807004806407239861852293073422152763788964390830208
  let A : ℕ := (((22732458504665594856235350782460620126605864256403824467915937298279605711008041311261256009119472723412733247695642729370618382794966579179299352661675273610898450515539652873246541093751463696041006831255577600031153389716890118917124695920647188167616563333238041370833332742813255538082359345564734032185308563331711732892390517670486486579312015010214552001657075392686734234606280421119045748460584211563194785042731930032747709221609380543670926363348925233593112791790264486843347317709994545625343919603360468525613148068052862432526957620337606574103307594320106088478736850868204217969490060334334009514446313038957515906225112995984020393674312827180189062457225179373259104229377415029767402851204158859682119457967424881484364082970487256157029191792259160975861783633546595139109752752904514735676975920024921735255194561780344798509018440377009994484367309761922071488845259558532265113018893748458508463159269782230410475259866663200507913361052397905665366896724219651622083987262972596171621038973539457639676300943539751459418276615005886471929289153041727409004670741369420523158169431525803513108604419192904925218213988413256258403520219945058568380294358777105025422699726443198199649536796676149820931427480362724613486111444810035571373357091012421616883952770364933198488761029205748596932017937827745879916624560925140506641693170075166745483259369767042885290062188444762222898444597115321309740773668339278933033372856882889276632430763354662960285756739224585911325881360081210773481151906591540690769203954765917507667318476669467726574329930797272193471305294240377918624276330589153676454970131716824612302364035870585076218068204068151157128655711135434726583894314487101398139429755580372340577916140241691298560177880276674578677314785796621885434358358173026037321339351050715733014845592443984062837063527973892227212328480211191589445538321358293717539758798725032039860502761596212716927306404414904557104312689781828499687729223997529289616083008804266999419203807592832754847354365893938063320904575386485611270872981531315067726386854958604868875534934862836962359392868841910658784349780566616644682697196428005918328490802880697972318132162004457022546682395068988121688381619117872217897388024242568383294679975072985365024974786136505079978815467874589095434258443915141625030079150 * 2^7500 +
    14531797087671461855564061151550681212000414536521070360364497552182563391075635346058155533344761177190695997543565914731095488250435319458773569455058326826949411844998672143657281905018359404398425615283864287428234768806968659457380501798844969375599940825870875159266497016692369765959899839239845613848637941542359398396385995658680669405876821683145560182896830441173442986011323383985353085720293513944685066387139257095792140853804106058325072200632630955008936189644318103126947447144451646952915965530922298483619801976323942663807426470026101162797128606264760064008260357884975489780067113942589092052349720626257652342120654402689970630233860109657075083173931667142804066402839964515445185060571528880308591336125797678086419649142324032864997885254740297990016453010302859823110966912103660254669297749046830622581161257518767762489640860715928036465871005205137168139955862270040876425249931018305802012578232698328736125535624191073920993349719668959988913461673539497251658081077460753718782790694608516205792380562035810248784035089755970281286373623368923126857766400067641417285068987450254691570967462681433915864597925412232500496318762150863908443853626530852238542247834637764965179028566583023090137438368370048320237287789933244643756866377699517745878179803533930540789798458389488237527728457813219824606503915250640279885909609569270439851004967582413207433590829705768325261415592645922073987467044092987100290029733616194395630167359265793037622362894440434131472862221414444155215972320177596781521625369446172982359839183544487356264188877729617291570077570093753538815355445238525540470561486928238481854733504625294213207768894082273897976405993400495125891761842835560360928275906216866644524238980322009938474262353216224067581360557032932012158665275118565497270810586850698516659192529007339636631008826930249052685138586710199887252380426394960612612900818905103794338749180315019452838383249670287574733013421860406538438449360491755210995613838006223160839163277394585581297077038548449512965773437767046402002189906420805613293859571122574321895997026084175873490587380574419496078116152914563813952613523238136362055064283394693175227421291295248373196030648208071129862672207494404335407846106388267721158329088) * 2^7500 +
    101334042390561920202262585885018035171673054082272206605732720124795166332730477335453300442054266882420675556406521741489224233022225155367991839144432561712108105662560122927469634174779403244754054764695469320413934653969259584492492831770014608110212512843740147796808880633887755812586961812097858873490726604782050547298162495061980856184324130889195718439706375003383497012697813413387990852453092876415046509378948646100147888662128462218517277028161883946530299795529956171906961129128331521363408014370803140223360365189277777480680487905176616819874834513369721432592181136032872980055572278601270613234723821808046027510597292755664021243214300479775672754421546010847550208882332046748880302841050791519260920213513419667607196324845938070407522152966565563521897632701858524501437861129275952954463387909889528495737925937939814724436887197584173458419419490180650835685733016939619348829078887627510762294045268976890620397532563165822380943361252316202857000083079444301968618972123072592292938581692023920418037477259649969863668397996044638117347132171119887150475808195553955792919785823259348545376885054205826755218782029786373053714677566169317652945816518258231328023319288285173307442338532620186800076086688480151553952670283332090261945884432357119615148810265479808115830097283959858068404823387400402860527426975534373380177357369058483215912207593417460775435260494267651218303483294708061495859001725059708105318159483241618267834245346431662886603596388968146075615960046401106194469311913882908002455516229217480591500740692994606612094368737364313448597299552506168070626900569185785228150319277581318315773860696106183256516730979163871944039913430274537530803764751855538975595670840052954570595649409884551903120924983134914150359410415780081634476843947015480409047690288512004881654954067539209389540855547088474578552544559015452235081428654597609089581204886855842238678305566742387306182222247204858478194658188924563033555807236340348853781514622862606778913554063334864717361919785211620210175099920005266721723491663784547886710824386138256007273001141083442839835619882867537285101218333415999026063116120844150334432709509747441122295938030626869551744198488428830389575006736528749628175456886422958505984) * 2^7500 +
    35361371361289689281730247312537881246282937281060691605076128855916786385776044276900147798197479211303140653729466300774204862621323062239985591393002335449781805289660007910035688128028779734537141706892579618070375840978809096342207761555445293965193392213686818128376534613906481185616116087537596856506000793650211759871768633347327229240375181294187215425138308177957951630252453852070757681160334986124447230531130489988433575604486242553564169123708869765643302203045110408256333370549358677730260838869689717146345826554177207836371103961424398584518354353784590508516341802326357699638054409051919229654351826002189285510933967435781745726120725616373914976297794329998790679406094008547996869310151906760287811167387853534880781946957245435420015924953850184200573885650647615749551054006848550326078576091434379069991761070411854302408562905846272437335786383043676198747498299468757491467481119991629866442138594930236984625760387097216938866392470605137378161214446610785222585080341968672177792860864666040676978334053993727930488274428612618641007579098257814611660758428002684484424092133387624010063990726253015046859036326259314099442655466968364581609479306787308603381356633288822019812566927088571134133350712454568602296743209863933646275315536516448845441106394398161969376429940045268640841067658309648452713217633674882200304426972571998621467956839320892513336444638224804257433182917585481634437832519830361123776104793218022593742240053804844681330567962375065061526729827061986748767098477951082420140475516856352376902301672718877748467526503263858486026040582014849404965576896535907134700630592386317380013371317168389301701494354472515899297437351666792210613329061810383957199407453258693961788409302242059783987135021927608280415536761287278020865972852084999176330318914844925484695060742329589587169639433645295288271074588121385165030308256995421930429437226275438176969775421850605357477187780653132326492097447734392763485259585855664520020270779655717006098762788397622178807272123124555090842882166826450989189655046906646555185464755783122877827800163315810621526298449108825191047657200527556383521187240580257500867887550442864238434922829942589059762676576918001079084833314472309065191878819840)
  let addr := fun (r i j : ℕ) =>
    let p := min i j
    let l := 15*p - p*(p-1)/2 + (max i j-p)
    (A >>> (7*(120*r+l))) % 128
  let dig := fun (a d : ℕ) => (P >>> (63*a+9*d)) % 512
  let U : ℕ := (((77974196855377329841768981271953950136569083125064451443000895510421315812630983688686796487805507373726131964536296365260337379749726967410205813154154896815697836788663101995955924810731967351376891235603217115426143130698185920163107966017402682801188030199671024290405903778727189238933695104514098777391391103134573293249309711839152741272258802949596848680386508636883557776302216163164646900725818639987057150605186125973725416767452384122066330549923537669144907415860316272961265534696120887767962698424854659893476806236556065355472921279260385951188648680728053193574408570892397526317935453639032739157226711576497133901317113899541743137261337160749271102301737261846039119844072266320566688875189442011429198300017580136199481521472591221749049711747284370421614903845587727873400729289720808856081212573928326784799762955688438409970533697145582739470220569972773154679062835778798164623084126349627143010596343046199208730625346717423989808258091251654720406603430049444603356724755182052964851853627796154151133484640566880846256611708293679797285830035691965694419451458957130867390428030277165198317557666345 * 2^7500 +
    36359089088491187134735894559009676153585233791457119690696085861369563651922526021706539166010604629987804581461991269346876228985562906466304845374038365101603649310724778435121246233371796709208119171910496193986189545784812526532780984458455280299363504592020052596373377004359432090771995762555174193842367623539616451956434833229506332591918210107130687803534511739291604831519512319000370912974711417967220668518955430879245633110658112359597482631339508340041806022026836716203657009346586594181407084755405029105674269857662279735627808323175319918462899220415734940773580307393343297262827325670457759037068623612679783869049999479561542417317750023648938922894333071508231182897800651099648919989886083903028822050229643735660143581781304546619767682460275199096430599730323397418098053424555498537068706249390906564802993153833740120558859537883689860921208263104715398706595053001669098904245542971418021447131149329916507341005197882085487723695920841830253293935849376286896300484972413201854987861234314363601175144870779964267371538751446502248634085187842188626660580776234244214227146032068370165194635834673982117689170510211704065132973578941401853715112781686740969887320742861986744912604641541717516788767636606323246192756426708704010351939972211227737596250924239259423076686125793875567599099716867104865938409835064557273791645719341958027997441757233197416691665038019915329842947427501910596837731130133610922932925955645393520267239084018894989331888964570318929309683659166069446203610296472359922530570351699499280014890647661481582798718033267982998986286909628058167096533605850062375960988585349471868599655448770626977629125969435480150420313623478743927207748651704129615334713345902162629451233828580020174661318950439641714018450963678070205290351533856406663095022646522463962140091670925596212961938688477299859773443461038249793053516682816140888606970490200515911908824631497599490555461999658551157379260001027501186009294166748837662629155977099931268848445557380951234493921096245584806861724150739068642666943699920245348139578299240784040168111386056621813730815992992102257111730037599996224293590327626208067083397833384647223470349557350726861933498773926853543952714521556579061510614666121913932902836976) * 2^7500 +
    2225899309807631645764698218767792978414732139025866458448738467372955190452632294529118952341114745998181167294151552897554456130652664352849055167983191475148742153695067296183666860030430427151924942317954670278642109315674878505104890556986669744686670562703895435531573916074275091907257929857166913142468759978510481293160590924793011820385706414709637900142949000145599369261253994427860703234264908329623976960862330514899393750454184249432188929746079778279337829633097157511265404967742041409573326923860357301917050655408466791598621584096115555934356002068106274638485638134357465263958974946293151746235180908737802363853407859578871096406437454885928680090228944666480202205128323293789201216724339496651574373055060026345315114778887484328137057852358036422317039563507758571766751722264235436034628443456732668224804925836287969356427092799041748043897060537311821401756452569921757963488997005372134597497568785806552087854333088783613901386285682605436911557163991087168575804471718447431979615284915836451143878435654276706340958672504705302174488356747598804381583751202435114344322881561762652559297799894482262087871124345158587237897460848130728526677595736266188223720128545821931120397513443808556127905219936467409191400455752480609825949614788640086669686816421069373889116132398378275501248291311546438418989943923262421539024448271936021058719192747629045105542471648413918692406831145570290050315061674062300685093298747721336706426535037302102252194854374111236126578996381765462024755797995390142290589254993811647329942645831892986036561707298384824682101093902819896681811155648262955570396894256736258379013933950264910557089650262901358905013275140123625304523492547667872383697173798621258426832309629236486043868613150740511959457587730792933572498493416593841733802545726624347331631280577484580762902916390831200875753228975412884334576117260438708618736823255384146297238843894206068822762542344030834581464986897759156566766240666306393142329650079153337890647316512652720201370756213074237221857312557346865833640008697067595738279560981655872839017594327178935080024933574483856575110765387508073990274877243110876772890815232483423047210797958722779845930105045338724139537976345378121890554086420689407506372843) * 2^7500 +
    40340616328104341208448026840549552943492364270385350495165672689767743244130251972465365251620483578844337001078513531000457551067641596205112838157326867378336862613962313117473122044843039034159110945329198052197855121911624646969113774661467412302475437605685852404887200004028401655579386886920475377946340865597395107722322840017544581728974425063023513628031783767205888610901602254206726617244535910913615265453334195447310558075830962256234762090685750551611906353679541370119492104952503444462982942079734837666364516958422950832520853439771781614514841238644726672923003442850269328443891394641858155321276706767684760436559211271939660409696764068728051813395948120862421862470539628758916863673329859068023855623987691524778868269689114041061610881186038743653380305628193423320891019929934745927594432556425849994411442689949756321080526891559038916768229752872907824097053303196698388482607215427477868706752397840872599446373390029808195495742876807764245959512846497260611491189845074794328850574596347947553987016975053564701909234890712658327618108909386261877412207081172566883376992821384842358686554457139756980046363920239516289311931520990253742861318214164456627499437793427648834883522684800072821637890556788080375992579069257411678617088007244467634176617685604225940435295647891692054493891673263501705173175118704314396818854225083457398089352246173224951344143433324591221678094554211051315509689331707100445316429014331220561487830583177639956016916891339411684363568726092835457701966266169037874497484796514300442335194309078939637346010157706305654269535281443726267499881718591948088291529076387920435992775748230865691056038562861200203499022902219605643350879965970347550085848966187801205266629874235734688642399625021052507758789623595204669881179831612055876994863394128078064548244602743284969255731673931265219308822494904484726601681907286951423015307917609078680810458554426630430545154700288922946651396287215097171866792824549337923606607887474793621535072361910251990147243675704564622975551873226741807530464148610802638259480345723214369802378061063563516592081347455146456834870258755174184161924355157569218825977526284293779305138131714158620686208505488213328432090879840006199588887315218910802820465152)
  let R : ℕ := 1881515495261332816265285650549431796018697331701893369807249202285213058950805933937572603189402753752759597900708475404913455273993612264329242523182778163387328473342731927150020916092202476002503578392189299409966240126385773754704927798128013236439962863414134840537472170309831789191946302581024311407886788786303323710566491880159006915928355329180194149048357549835675896203556799825836642658919948734098368705123516488514453796287215530715536564630145551123059191731136798497494673509604202509631450240913152630534691464149391140735131695341909111728299483091191849974303414379756399556991962069636082218692147081295575665413057007842185858444641090135425305680914513095995867938335597945273084919363042168822402797119866794975174405007488572747242610967285561526171184691222724205955589336925253840121848532395617261419716670824647314729572873269673410961188602302169562078342681964547620050137500650630348388726888099780281132925012222190393772876736232041617653380683229602074780751890043251657474448860378596610951136705815285057928680901633729857871746093355549189254252406001759020736526189742784250708535300789187385974946688594096758488546349993689727690633988816687427350030758523529897194551602064459704790054595362999950414539594452459039773675299128650669966462687141454722591572410012197286281767799971825629819789993738328915950584747900409028432054639279160677129336966364830851350880314386146380027867640584855065221767078344736840962784520948283551337338310587531012751010952725550045913907003916924094379834779252477668116533735846204433059731067399591568433490594279543492056882017437019693341287515698646634750586857277217300106120540498798167594646453513169202521935283191274735787228335560976288985041699466140080444149313402497738412660008174612002643679583467364083237611553891715031569221629799682864883842286406406177712570368
  let H : ℕ := (((40604949932505838370946298338772122081159503298997652686954087604111352700340430472198179612605351772151508717791113175572654364685991025725760471577951768037680908115978259692104553676868223820684853546596148611706416330470301689616276191690788905927951272100938436305616952213714515647148514903729517243510041248995674521500148898996411397716153548469837558922309182781657964988185928326592013542697590301275428903670052653134533684314896180724561090967845024361867099381271096095980887725643126812130988223260296467222233610485785653068351890517525582636878155971840781968921142014307770024048356502401103830384075654660876290756360717079598276328560870915262181314394027251452852706088443260474126556252291698629213186884487417720296350215191118701049470569037655938404252851451064882574778995039722331899607433134949800288491643914147597007133072343151786023473369537182183540917854735145503558372025348065251134179893621544867152331883526479467697845224497340047345748159814913392281151849760592084915332133668218145926145537908988321095333638840584637210690217360085236909439171753275588748357196945510054406866446921454173969136499306899955444336628271889108360244450542607463258398709254878449356314734954058665066357755249183367207944585744 * 2^7500 +
    207795494204724354481844129342522385559058634857321408133026528234690223904745253034334980989689657524119145001866193841663254383523473812492525649282687314011582880439929778206302846959231859886785754787587485313251294561339581197536972504251502853778802611654718426026909196240780880444859404620099402178623772145565144683916851263034323588577698628207625205533586040973636585034609925307284992028479369015933926242532765163033599819603312631191732762117108707905728409373873019569600496868816988358164683005708821638233295849114082566694412371170521575438755229905474082131618994280333585349667403790039137126417232786970442834464818850959178875403666845655272998792149342847790420314029208279482434146347511666208054681853737273717128771974196792759705759799991945988015421056114591752022153424173715581725098662923404191821100341875929500998773715936844099888409325097925233733396535487415420760038412174890108340766051689309333131741623796019908664544593011658078276759114898964145474370129536572413664799532525311698396133005805894710501989679476082874518004416680695341520271853735227962661324150486607231918287672872217138780388707157736785070874736024956168347201530504744739508589446877409558821213110347616900364444665367213026340121420640410636384484937199540660677517264976761480727169958618967735816881212052048839805436216644163980730218619499900270343774186012294960262592711757606595580266799658992522445019606528660028251882158987441282739242364626975364836560082973971371058980092545874023986438816485776442679343213542772476903740973695013035080537312541495150169628451070802659375270485475288317398703088385075495726152941710681569042728441068651919820201635464710561877963948953731620286223164761990230878618116813135436463020923225017289109496090943831808801958798179054679630288302920440303360725360986031223902750678183887147884152041392702820541098237043733559351916193863043859669247492426684015596631984600544332618836782365704722684443847612338710145035097574180327389715031551019462840494141502281205380335139679994388891345878004429526228692351959655506934167407713658686385054264642515214020046830253228333637990398608628524924671662805928826513422312901515821205877078344980652958363027813102744704029941980790197640757762) * 2^7500 +
    1140923685143467199045132313159378504630301418777986542629998217748460997509852334416230261467338461987778251647673264204821981885479046188741484888488874152361672539977802175607254612245899723665482756337375281965842304887638045265629007113901034252521980201097504003191802017555396982765478230425842687394271594644520881327734753090716627154402496078279558898145780932279761972008673586884609543768240069198645587495656981343098517762223180904708631579879572097997579790049350170884698143923688681745781481356714379020109749848823386130893503728316026625755061803412098207804734718569067383857858294915057259828941930068272778722083408174558604701482820509631196012052678412206525658226385356091665901609680093680136661612337784900153382822062033745126846800621389184325554731329630145719354377631156023176888660248908435037504743335183502127710871192256779283784752570096957105039327753779818958359878539203518638056623486627551727715109524342883648699011870687090352023079856279523636906030027469371038037612341473053467666701065861930095933211237002423321033072670219974259084094292099871142574501693374735679228088732200278098977752102063094073241181122290013615221981195031215734127438921813217883443306794522645548759701553335273246633391139369575743425758117129172116678538851426912324242150548135080075092449470612317239536115775272362462650446664500732702395105080989909830796301182640863987928894276278511507674156518019226240519869734041908159754302442098960905496676463443599116430779622290783974664609966959339713375788799170862221522522504173292369698298082379568978055517916880106650485106930753857628109974698249663067585567312908576341084650314104173366609573615616117695103314676521103218193432348148527951662816187926151086709176079853994046449359685210814388678258219758743129502070474211098680778460011455299368172939876098336830087389260297375870589416543242670252775523406460418231927593601175842952542850004377809964054163410434603102987927679472827547438365152627672525994057867696265761529927625918680465890830261631485557796440994488672456832304073727432531949871737454345095297310917558461370396240937681526970266375236599647128972980857728378263423927269515774231117056161240236145811347140906308861628650083902396793463309376) * 2^7500 +
    40202409643951382104126985821584160745562596520563909611162968072952935145231860178576782807367584911795827954348041682825936584066277126913085715842388776765864842602979195915519170650480111098582473322678576597296514355011732186595779713455829180822355638756932435011167552684453994040883197939353917306443222911958549234790656301247635284334544674576871388351739966095555422384809425508567912142751583278899777499972220094505248982013706897383447941971436824562061855942780779120843678324129608814743329177716120936672300828708765791986872540717577104211190139404150857545661029430907050458207272501398937621032343775883628059952298479557252939042547473029879380716248205422355204679737758863239992005242753892010707921518187682539644666826542031856888494304671764792064122223113228754608632562110104887061592719285866936711687915932480806729652767167934488329805331875170121774967864230732178928722414443186397657660312723998606586842385787973342923100689526504008431192684412182988901258345232709461025684357369853386090227227214729786236728986102609588506431191906508860947624008431833337213653652869455850505363425778627188302822364562441536721881507209758498013067208860764643869825846210361317858017980539153870033297495496869565414471438539806611851191127165554723605992908509914525165193057945267343528558362591500586335136433393378271876040162437310529200111425559336117607567629223151715138592869686296097764402188897407602156818719057176795245611013992341615856088564955556565252985328081514498190005463585418089432361720810809825768144500215270482930451362528938777035609847171565794522829697048521943367370603476116701669692662095436324854700598674398519868725135032310800334075936431353321950045470124132651121593932042450166732121423386395819419496505262494182802449151974971914636873791012910949609304319357047402611166230621819247112076461190073300773591639845813104575504214877127724615642769527139182146245227512729555919972767679529205850208695831503877938600377917117565129095733047417995110486654138256290790383412214465759591536323987386699746147530016240768452045411020838483191128412468007277183823517088799497231327462366737340173908521658506861844749723819152643371963413759583850194496430165200092325179214876423644124853567505)
  let witness := fun (k r : ℕ) =>
    let z := (U >>> (9*(36*k+r))) % 512
    let h := H >>> ((R >>> (15*z)) % 32768)
    (h / 16 % 32, (List.range (h % 16)).map fun d =>
      let a := h >>> (9+17*d)
      (a%64,a/64%8,a/512%256))
  let lab := fun (p i : ℕ) => (1187177933057969431809817712293593088 >>> (2*(4*p+i))) % 4
  let rk := fun p : ℕ => (89811371 >>> (2*p)) % 4
  refine ⟨op,lab,rk,key,dig,addr,witness,?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  case refine_8 => exact fun _ _ => Nat.mod_lt _ (by decide)
  all_goals dsimp only [op,lab,rk,key,dig,addr,witness,T,G,P,A,U,H,R]
  all_goals decide +kernel

lemma lane_all (test : ℕ → ℕ → Bool) :
  let segment := fun j : ℕ => (List.range 3).all fun k => (List.range 36).all (test (j*3+k))
  let batch := fun j : ℕ => segment (3*j) = true ∧ segment (3*j+1) = true ∧ segment (3*j+2) = true
  (batch 0 ∧ batch 1 ∧ batch 2 ∧ batch 3 ∧ batch 4 ∧ batch 5 ∧ batch 6 ∧ batch 7 ∧ batch 8) →
    ∀ k < 81, ∀ r < 36, test k r = true := by
  intro segment batch h k hk r hr
  have ha (j : ℕ) (hj : j < 9) : batch j := by
    have hu : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tauto
  obtain ⟨h₀,h₁,h₂⟩ := ha (k/9) (by omega)
  have hc : segment (k/3) = true := by
    have hu : k/3 = 3*(k/9) ∨ k/3 = 3*(k/9)+1 ∨ k/3 = 3*(k/9)+2 := by omega
    rcases hu with h|h|h <;> rw [h] <;> assumption
  simp only [segment,List.all_eq_true,List.mem_range] at hc
  have hh := hc (k%3) (by omega) r hr
  rwa [show k / 3 * 3 + k % 3 = k by omega] at hh

lemma lane_base (x : ℝ) (f : ℕ → ℕ) (n : ℕ) (hn : n ≤ 6) (a b : ℤ)
    (h : ∀ d < 7, (f d : ℤ) - 128 = (Nat.choose n d:ℤ)*(a*b)) :
    (∑ d ∈ range 7, (f d:ℝ)*x^d) - (∑ d ∈ range 7, (128:ℝ)*x^d) =
      (x+1)^n*((a:ℝ)*b) := by
  rw [← sum_sub_distrib, add_pow, sum_mul]
  have he : range (n+1) ⊆ range 7 := range_mono (by omega)
  refine Eq.trans ?_ (sum_subset he (f := fun d => x^d*1^(n-d)*(n.choose d:ℝ)*(a*b)) ?_).symm
  · refine sum_congr rfl fun d hd => ?_
    have ht : (f d:ℝ) - 128 = (Nat.choose n d:ℝ)*((a:ℝ)*b) := by
      exact_mod_cast h d (mem_range.mp hd)
    rw [← sub_mul,ht,one_pow]
    ring
  · intro d _ hd
    simp only [mem_range] at hd
    simp [Nat.choose_eq_zero_of_lt (show n < d by omega)]

set_option maxHeartbeats 600000 in
/-- The first test is the desired product of differences after undoing
the partition rank correction. All tests are nonnegative on two empty
configurations. Each paired star coefficient preserves these inequalities. -/
lemma lane_result (x : ℝ) (hx : 0 ≤ x) :
  ∃ (op lab : ℕ → ℕ → ℕ) (rk key : ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℝ),
  let bags := fun (k : ℕ) => (List.range 16 ×ˢ List.range 16).filter fun p =>
    (p.1 &&& p.2)*16 + (p.1 ^^^ p.2) == key k
  let sel := fun (u : ℕ) => (range 4).filter (fun i => u.testBit i)
  let X := fun i => if lab i 0 = lab i 1 then (1:ℝ) else 0
  let Y := fun i => if lab i 2 = lab i 3 then (1:ℝ) else 0
  let Q := fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 &&& p.2 = 0
  (∀ i < 4, lab 14 i = i) ∧
    (∀ u < 16, ∀ p < 15, op u p < 15 ∧
      rk (op u p) + (if u = 0 then 0 else 1) = rk p + ((sel u).image (lab p)).card ∧
      ∀ i < 4, ∀ j < 4, lab (op u p) i = lab (op u p) j ↔ lab p i = lab p j ∨
      lab p i ∈ (sel u).image (lab p) ∧ lab p j ∈ (sel u).image (lab p)) ∧
    (∀ u < 16, ∀ v < 16, ∃ k < 81, (u &&& v)*16 + (u ^^^ v) = key k) ∧
    (∀ r < 36, 0 ≤ H r 14 14) ∧
    (∀ i < 15, ∀ j < 15, H 0 i j = (x+1)^(rk i + rk j)*((X i-X j)*(Y i-Y j))) ∧
    ∀ k < 81, ∀ r < 36, ∃ n : ℕ, ∃ R : List (ℕ × ℕ × ℕ), 0 < n ∧
      (∀ p ∈ R, p.1 < 36) ∧ ∀ i < 15, ∀ j < 15,
      (R.map fun p => (p.2.2:ℝ)*x^p.2.1*H p.1 i j).sum ≤
      n*((bags k).map fun p => (if Q p then x+1 else 1)*H r (op p.1 i) (op p.2 j)).sum := by
  obtain ⟨op,lab,rk,key,dig,addr,witness,hl,hr,ho,hk,ha,h₁,h₀,hd,hs⟩ := lane_data
  simp only [List.all_eq_true,List.mem_range,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at hl hr ho hk ha h₁ h₀
  let H := fun r i j => (∑ d ∈ range 7, (dig (addr r i j) d:ℝ)*x^d) -
      ∑ d ∈ range 7, (128:ℝ)*x^d
  let bags := fun (k : ℕ) => (List.range 16 ×ˢ List.range 16).filter fun p =>
    (p.1 &&& p.2)*16 + (p.1 ^^^ p.2) == key k
  refine ⟨op,lab,rk,key,H,hl,?_,hk,?_,?_,?_⟩
  · intro u hu p hp
    exact ⟨(ho u hu p hp).1.1,(ho u hu p hp).1.2,(ho u hu p hp).2⟩
  · intro r hr'
    exact sub_nonneg.mpr (sum_le_sum (fun d hd' => mul_le_mul_of_nonneg_right
      (by exact_mod_cast h₁ r hr' d (mem_range.mp hd')) (pow_nonneg hx d)))
  · intro i hi j hj
    have hh := lane_base x (dig (addr 0 i j)) (rk i + rk j)
      (Nat.add_le_add (hr i hi) (hr j hj)) _ _ (h₀ i hi j hj)
    push_cast at hh
    exact hh
  · have hb (k) (_ : k < 81) (p : ℕ × ℕ) (hp : p ∈ bags k) : p.1 < 16 ∧ p.2 < 16 := by
      rcases p with ⟨a,b⟩
      simp only [bags,List.mem_filter,List.mem_product,List.mem_range] at hp
      exact hp.1
    exact lane_reflect x hx op dig addr (fun a h i h' => (ho a h i h').1.1)
      hd ha bags witness hb (lane_all _ hs)

lemma lane_pair (x : ℝ) (z : ℕ → ℝ) (u v : ℕ) (hu : u < 16) (hv : v < 16) :
  let sel := fun (u : ℕ) => (range 4).filter (fun i => u.testBit i)
  let w := fun u : ℕ => (x+1)^(if u = 0 then 0 else 1 : ℕ) * ∏ i ∈ sel u, z i
  let M := fun k : ℕ => (x+1)^(if k = 0 then 0 else if k < 16 then 1 else 2 : ℕ) *
    (∏ i ∈ sel (k/16) ∪ sel (k%16), z i) * ∏ i ∈ sel (k/16), z i
  let Q := fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 &&& p.2 = 0
  w u * w v = M ((u &&& v)*16 + (u ^^^ v)) * (if Q (u,v) then x+1 else 1) := by
  intro sel w M Q
  let ht := fun k : ℕ => if k = 0 then 0 else if k < 16 then 1 else 2
  let e := fun a : ℕ => if a = 0 then 0 else 1
  let f := fun a b : ℕ => (a &&& b)*16 + (a ^^^ b)
  have hc : ((List.range 16).all fun a => (List.range 16).all fun b =>
      let k := f a b
      e a + e b == ht k + (if Q (a,b) then 1 else 0) &&
      (List.range 4).all fun i =>
        ((k/16).testBit i == (a.testBit i && b.testBit i) &&
         ((k/16).testBit i || (k%16).testBit i) == (a.testBit i || b.testBit i))) = true := by
    dsimp only [ht,e,f,Q]
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨he,h⟩ := hc u hu v hv
  have ha : sel (f u v / 16) = sel u ∩ sel v := by
    ext i
    by_cases hi : i < 4
    · simp [sel,hi,(h i hi).1]
    · simp [sel,hi]
  have hb : sel (f u v / 16) ∪ sel (f u v % 16) = sel u ∪ sel v := by
    ext i
    by_cases hi : i < 4
    · specialize h i hi
      simp only [sel,mem_union,mem_filter,mem_range,hi,true_and,← Bool.or_eq_true,h.2]
    · simp [sel,hi]
  have hg : (if Q (u,v) then x+1 else 1) = (x+1)^(if Q (u,v) then 1 else 0 : ℕ) := by
    split <;> simp
  change ((x+1)^e u * _) * ((x+1)^e v * _) =
    ((x+1)^ht (f u v) * (∏ i ∈ sel (f u v / 16) ∪ sel (f u v % 16), z i) *
      ∏ i ∈ sel (f u v / 16), z i) * _
  rw [hg,hb,ha,mul_mul_mul_comm,← pow_add,he,pow_add,← prod_union_inter]
  ring

end

section
variable {α : Type*}



lemma lane_rearrange {β : Type*} (L : List β) (g : β → ℝ) (F : β → α → α → ℝ)
    (S : Finset α) (w : α → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i*w j*(L.map fun a => g a*F a i j).sum) =
      (L.map fun a => g a * ∑ i ∈ S, ∑ j ∈ S, w i*w j*F a i j).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih,add_left_inj]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma lane_group (x : ℝ) (hx : 0 ≤ x) (op : ℕ → ℕ → ℕ)
    (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hp : ∀ i ∈ S, p i < 15)
    (H : ℕ → ℕ → ℕ → ℝ)
    (hh : ∀ r < 36, 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i*w j*H r (p i) (p j))
    (L : List (ℕ × ℕ)) (r : ℕ) :
  let Q := fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 &&& p.2 = 0
  (∃ n : ℕ, ∃ R : List (ℕ × ℕ × ℕ), 0 < n ∧
      (∀ a ∈ R, a.1 < 36) ∧ ∀ i < 15, ∀ j < 15,
      (R.map fun a => (a.2.2:ℝ)*x^a.2.1*H a.1 i j).sum ≤
      n*(L.map fun a => (if Q a then x+1 else 1)*H r (op a.1 i) (op a.2 j)).sum) →
    0 ≤ (L.map fun a => (if Q a then x+1 else 1) *
      ∑ i ∈ S, ∑ j ∈ S, w i*w j*H r (op a.1 (p i)) (op a.2 (p j))).sum := by
  intro Q h
  obtain ⟨n,R,hn,hR,he⟩ := h
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < n by exact_mod_cast hn)
  rw [← lane_rearrange L (F := fun a i j => H r (op a.1 (p i)) (op a.2 (p j))),mul_sum]
  refine le_trans (b := ∑ i ∈ S, ∑ j ∈ S, w i*w j*
    (R.map fun a => (a.2.2:ℝ)*x^a.2.1*H a.1 (p i) (p j)).sum) ?_ ?_
  · rw [lane_rearrange R (F := fun a i j => H a.1 (p i) (p j))]
    apply List.sum_nonneg
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)) (hh _ (hR a ha))
  · refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_left_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (he _ (hp i hi) _ (hp j hj)) (mul_nonneg (hw i hi) (hw j hj))

lemma lane_order (S : Finset α) (R : Finset ℕ) (F : ℕ × ℕ → α → α → ℝ) :
    (∑ i ∈ S, ∑ u ∈ R, ∑ j ∈ S, ∑ v ∈ R, F (u,v) i j) =
    ∑ a ∈ R ×ˢ R, ∑ i ∈ S, ∑ j ∈ S, F a i j := by
  rw [sum_product,sum_comm (s := S) (t := R)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s := R) (t := S)]
  exact sum_congr rfl fun i _ => sum_comm

set_option maxHeartbeats 600000 in
lemma lane_add (x : ℝ) (hx : 0 ≤ x) (op : ℕ → ℕ → ℕ) (key : ℕ → ℕ)
    (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hp : ∀ i ∈ S, p i < 15)
    (H : ℕ → ℕ → ℕ → ℝ)
    (hh : ∀ r < 36, 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i*w j*H r (p i) (p j))
    (hkey : ∀ u < 16, ∀ v < 16, ∃ k < 81, (u &&& v)*16 + (u ^^^ v) = key k)
    (hc :
  let bags := fun (k : ℕ) => (List.range 16 ×ˢ List.range 16).filter fun p =>
    (p.1 &&& p.2)*16 + (p.1 ^^^ p.2) == key k
  let Q := fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 &&& p.2 = 0
  ∀ k < 81, ∀ r < 36, ∃ n : ℕ, ∃ R : List (ℕ × ℕ × ℕ), 0 < n ∧
      (∀ p ∈ R, p.1 < 36) ∧ ∀ i < 15, ∀ j < 15,
      (R.map fun p => (p.2.2:ℝ)*x^p.2.1*H p.1 i j).sum ≤
      n*((bags k).map fun p => (if Q p then x+1 else 1)*H r (op p.1 i) (op p.2 j)).sum)
    (z : ℕ → ℝ) (hz : ∀ i < 4, 0 ≤ z i) (r : ℕ) (hr : r < 36) :
  let sel := fun (u : ℕ) => (range 4).filter (fun i => u.testBit i)
  let W := fun u : ℕ => (x+1)^(if u = 0 then 0 else 1 : ℕ) * ∏ i ∈ sel u, z i
  0 ≤ ∑ i ∈ S, ∑ u ∈ range 16, ∑ j ∈ S, ∑ v ∈ range 16,
    w i*W u*(w j*W v)*H r (op u (p i)) (op v (p j)) := by
  intro sel W
  let M := fun k : ℕ => (x+1)^(if k = 0 then 0 else if k < 16 then 1 else 2 : ℕ) *
    (∏ i ∈ sel (k/16) ∪ sel (k%16), z i) * ∏ i ∈ sel (k/16), z i
  let Q := fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 &&& p.2 = 0
  let bags := fun (k : ℕ) => (List.range 16 ×ˢ List.range 16).filter fun p =>
    (p.1 &&& p.2)*16 + (p.1 ^^^ p.2) == key k
  let F := fun (a : ℕ × ℕ) i j =>
    w i*W a.1*(w j*W a.2)*H r (op a.1 (p i)) (op a.2 (p j))
  let g := fun a : ℕ × ℕ => (a.1 &&& a.2)*16 + (a.1 ^^^ a.2)
  let T := range 16 ×ˢ range 16
  have hg (a) (ha : a ∈ T) : g a ∈ (range 81).image key := by
    obtain ⟨hu,hv⟩ := mem_product.mp ha
    obtain ⟨k,hk,h⟩ := hkey a.1 (mem_range.mp hu) a.2 (mem_range.mp hv)
    exact mem_image.mpr ⟨k,mem_range.mpr hk,h.symm⟩
  rw [lane_order S (range 16) F, ← sum_fiberwise_of_maps_to hg]
  refine sum_nonneg fun l hl => ?_
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
  have he : T.filter (fun a => g a = key k) = (bags k).toFinset := by
    ext ⟨a,b⟩
    simp only [T,g,bags,mem_filter,mem_product,mem_range,List.mem_toFinset,
      List.mem_filter,List.mem_product,List.mem_range,beq_iff_eq]
  have hn : (bags k).Nodup := (List.nodup_range.product List.nodup_range).filter _
  rw [he]
  have hM : 0 ≤ M (key k) := by
    have hu (v : ℕ) : sel v ⊆ range 4 := filter_subset _ _
    have hb (U : Finset ℕ) (h : U ⊆ range 4) : 0 ≤ ∏ i ∈ U, z i :=
      prod_nonneg fun _ hi => hz _ (mem_range.mp (h hi))
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith : 0 ≤ x+1) _)
      (hb _ (union_subset (hu _) (hu _)))) (hb _ (hu _))
  have hs := mul_nonneg hM (lane_group x hx op S w p hw hp H hh (bags k) r
    (hc k (mem_range.mp hk) r hr))
  rw [← List.sum_toFinset _ hn,mul_sum] at hs
  refine hs.trans_eq (sum_congr rfl fun a ha => ?_)
  rw [← he] at ha
  obtain ⟨ha,hg'⟩ := mem_filter.mp ha
  obtain ⟨hu,hv⟩ := mem_product.mp ha
  have hw' : W a.1 * W a.2 = M (g a) * (if Q a then x+1 else 1) :=
    lane_pair x z _ _ (mem_range.mp hu) (mem_range.mp hv)
  rw [← hg',← mul_assoc,← hw',mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold F
  ring

end

section
variable {α : Type*} [DecidableEq α]


lemma lane_masks (e : ℕ → α) (he : Set.InjOn e ↑(range 4)) :
  let sel := fun (u : ℕ) => (range 4).filter (fun i => u.testBit i)
  let U := fun u => (sel u).image e
  Set.InjOn U ↑(range 16) ∧ ((range 4).image e).powerset = (range 16).image U := by
  intro sel U
  have hm : ((List.range 16).all fun u => (List.range 16).all fun v => decide
      (((List.range 4).all fun i => u.testBit i == v.testBit i) = true → u = v)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq] at hm
  have hi : Set.InjOn U ↑(range 16) := by
    intro u hu v hv h
    refine hm u (mem_range.mp hu) v (mem_range.mp hv) fun i hi' => ?_
    have ht (w) : e i ∈ U w ↔ w.testBit i = true := by
      constructor
      · intro h'
        obtain ⟨j,hj,hji⟩ := mem_image.mp h'
        obtain ⟨hj,hj'⟩ := mem_filter.mp hj
        have := he hj (mem_range.mpr hi') hji
        exact this ▸ hj'
      · exact fun h' => mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi',h'⟩)
    exact Bool.eq_iff_iff.mpr ((ht u).symm.trans (h ▸ ht v))
  refine ⟨hi,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro A h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (image_mono e (filter_subset _ _))
  · rw [card_powerset,card_image_of_injOn he,card_image_of_injOn hi,card_range,card_range]
    decide

lemma lane_split (E P : Finset α) (hd : Disjoint E P)
    (U : ℕ → Finset α) (hu : Set.InjOn U ↑(range 16)) (he : P.powerset = (range 16).image U) :
    (∀ F : Finset α → ℝ, (∑ A ∈ (E ∪ P).powerset, F A) =
      ∑ A ∈ E.powerset, ∑ u ∈ range 16, F (A ∪ U u)) ∧
    (∀ A ⊆ E ∪ P, ∃ B ∈ E.powerset, ∃ u ∈ range 16, A = B ∪ U u) ∧
    (∀ A ∈ E.powerset, ∀ u ∈ range 16, (A ∪ U u) ∩ E = A ∧
      (A ∪ U u) ∩ P = U u ∧ Disjoint A (U u)) := by
  refine ⟨?_,?_,?_⟩
  · intro F
    rw [separate_sum hd, he]
    exact sum_congr rfl fun _ _ => sum_image hu
  · intro A ha
    have hh : A ∩ P ∈ (range 16).image U := he ▸ mem_powerset.mpr inter_subset_right
    obtain ⟨u,hu',he'⟩ := mem_image.mp hh
    refine ⟨A ∩ E,mem_powerset.mpr inter_subset_right,u,hu',?_⟩
    rw [he',← inter_union_distrib_left,inter_eq_left.mpr ha]
  · intro A ha u h
    have he' : U u ⊆ P := mem_powerset.mp (he.symm ▸ mem_image_of_mem U h)
    replace ha := mem_powerset.mp ha
    refine ⟨?_,?_,hd.mono ha he'⟩
    · rw [union_inter_distrib_right,inter_eq_left.mpr ha,disjoint_iff_inter_eq_empty.mp
        (hd.symm.mono_left he'),union_empty]
    · rw [union_inter_distrib_right,inter_eq_left.mpr he',disjoint_iff_inter_eq_empty.mp
        (hd.mono_left ha),empty_union]

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]


omit [Fintype V] in
lemma lane_join (A : Finset (Sym2 V)) (v : V) (S : Finset V) (x y : V) :
    let B := A ∪ S.image (fun i => s(v,i))
    CE x y B ↔ CE x y A ∨
      CE v x B ∧ CE v y B := by
  intro B
  constructor
  · intro h
    by_cases hc : CE v x B
    · exact Or.inr ⟨hc,SimpleGraph.Reachable.trans hc h⟩
    left
    let p := (spanningGraph A).connectedComponentMk
    have hn (i) (hi : i ∈ insert v S) : p i ≠ p x := by
      intro he
      apply hc
      exact (star_reach A v S x).mpr (mem_image.mpr ⟨i,hi,he⟩)
    have he : (p x = p x) = (p y = p x) := walk_const (fun t => p t = p x) (by
      intro i j hij
      rcases mem_union.mp hij with h' | h'
      · rw [show p i = p j from SimpleGraph.ConnectedComponent.sound (mem_conn h')]
      obtain ⟨t,ht,he⟩ := mem_image.mp h'
      have h₁ := hn v (mem_insert_self _ _)
      have h₂ := hn t (mem_insert_of_mem ht)
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [h₁,h₂]) h
    exact SimpleGraph.ConnectedComponent.exact (he.mp rfl).symm
  · rintro (h|⟨hx,hy⟩)
    · exact inc_conn subset_union_left h
    · exact SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hx) hy

lemma lane_star (f : ℕ → V) (v : V) (hv : ∀ i < 4, f i ≠ v)
    (A : Finset (Sym2 V)) (ha : ∀ u, s(v,u) ∉ A)
    (p : ℕ) (lab : ℕ → ℕ → ℕ) (hp : (∀ i < 4, ∀ j < 4,
      CE (f i) (f j) A ↔ lab p i = lab p j))
    (T : Finset ℕ) (ht : T ⊆ range 4) :
    let B := A ∪ T.image (fun i => s(v,f i))
    let W := T.image (lab p)
    CC B + W.card = CC A ∧
    ∀ i < 4, ∀ j < 4, CE (f i) (f j) B ↔ lab p i = lab p j ∨
      lab p i ∈ W ∧ lab p j ∈ W := by
  intro B W
  let g := (spanningGraph A).connectedComponentMk
  let S := T.image f
  have he : B = A ∪ S.image (fun i => s(v,i)) := by rw [show S = T.image f by rfl,image_image]; rfl
  have hn (i) (hi : i < 4) : g v ≠ g (f i) := by
    intro h
    have hu : (v = v) = (f i = v) := walk_const (fun t => t = v) (by
      intro u w hw
      have h₁ : u ≠ v := by rintro rfl; exact ha _ hw
      have h₂ : w ≠ v := by rintro rfl; exact ha _ (Sym2.eq_swap ▸ hw)
      simp [h₁,h₂]) (SimpleGraph.ConnectedComponent.exact h)
    exact hv i hi (hu.mp rfl)
  have hc (i) (hi : i < 4) (j) (hj : j < 4) : g (f i) = g (f j) ↔ lab p i = lab p j :=
    (show g (f i) = g (f j) ↔ CE (f i) (f j) A from
      ⟨SimpleGraph.ConnectedComponent.exact,SimpleGraph.ConnectedComponent.sound⟩).trans (hp i hi j hj)
  have hm (i) (hi : i < 4) : CE v (f i) B ↔ lab p i ∈ W := by
    have hu : CE v (f i) B ↔ g (f i) ∈ (insert v S).image g :=
      he.symm ▸ star_reach A v S (f i)
    rw [hu,image_insert,mem_insert,or_iff_right (hn i hi).symm]
    unfold S
    rw [image_image]
    exact ⟨fun h => by
      obtain ⟨j,hj,h'⟩ := mem_image.mp h
      exact mem_image.mpr ⟨j,hj,(hc _ (mem_range.mp (ht hj)) i hi).mp h'⟩,
      fun h => by
      obtain ⟨j,hj,h'⟩ := mem_image.mp h
      exact mem_image.mpr ⟨j,hj,(hc _ (mem_range.mp (ht hj)) i hi).mpr h'⟩⟩
  refine ⟨?_,fun i hi j hj => ?_⟩
  · have hh : g v ∉ S.image g := by
      intro h
      obtain ⟨x,hx,hx'⟩ := mem_image.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact hn j (mem_range.mp (ht hj)) hx'.symm
    have hw : (S.image g).card = W.card := by
      unfold S
      rw [image_image]
      have hb := counted_quotient (g ∘ f) (lab p) T (fun i hi j hj =>
        hc i (mem_range.mp (ht hi)) j (mem_range.mp (ht hj)))
      convert hb using 3
    have hh' : ((insert v S).image g).card ≤ CC A := by
      let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
      exact (card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm
    rw [he,star_count,image_insert,card_insert_of_notMem hh,hw]
    rw [image_insert,card_insert_of_notMem hh,hw] at hh'
    omega
  · have hj' := lane_join A v S (f i) (f j)
    dsimp only at hj'
    rw [← he,hp i hi j hj,hm i hi,hm j hj] at hj'
    exact hj'

set_option maxHeartbeats 600000 in
lemma lane_transform (q x : ℝ) (hq : 0 < q) (hx : x+1 = q⁻¹) (z : Sym2 V → ℝ)
    (f : ℕ → V) (hf : Set.InjOn f ↑(range 4))
    (v : V) (hv : ∀ i < 4, f i ≠ v)
    (E : Finset (Sym2 V)) (he : ∀ u, s(v,u) ∉ E)
    (op lab : ℕ → ℕ → ℕ) (rk : ℕ → ℕ)
    (ho :
  let sel := fun (u : ℕ) => (range 4).filter (fun i => u.testBit i)
  ∀ u < 16, ∀ p < 15, op u p < 15 ∧
    rk (op u p) + (if u = 0 then 0 else 1) = rk p + ((sel u).image (lab p)).card ∧
    ∀ i < 4, ∀ j < 4, lab (op u p) i = lab (op u p) j ↔ lab p i = lab p j ∨
    lab p i ∈ (sel u).image (lab p) ∧ lab p j ∈ (sel u).image (lab p))
    (p : Finset (Sym2 V) → ℕ) (hp : (∀ A ⊆ E, p A < 15 ∧ ∀ i < 4, ∀ j < 4,
      CE (f i) (f j) A ↔ lab (p A) i = lab (p A) j)) :
  let e := fun i => s(v,f i)
  let P := (range 4).image e
  let sel := fun (u : ℕ) => (range 4).filter (fun i => u.testBit i)
  let U := fun u => (sel u).image e
  let w := fun (A : Finset (Sym2 V)) (b : ℕ) =>
    q^(CC A + rk b) * ∏ i ∈ A, z i
  let W := fun (u : ℕ) => (x+1)^(if u = 0 then 0 else 1 : ℕ) * ∏ i ∈ sel u, z (e i)
  ∃ p' : Finset (Sym2 V) → ℕ, (∀ A ⊆ E ∪ P, p' A < 15 ∧ ∀ i < 4, ∀ j < 4,
      CE (f i) (f j) A ↔ lab (p' A) i = lab (p' A) j) ∧
    (∀ F : Finset (Sym2 V) → ℝ, (∑ A ∈ (E ∪ P).powerset, F A) =
      ∑ A ∈ E.powerset, ∑ u ∈ range 16, F (A ∪ U u)) ∧
    (∀ A ∈ E.powerset, ∀ u ∈ range 16, p' (A ∪ U u) = op u (p A) ∧
      w (A ∪ U u) (p' (A ∪ U u)) = w A (p A)*W u) := by
  intro e P sel U w W
  have hi : Set.InjOn e ↑(range 4) := by
    intro i h j h' hh
    apply hf h h'
    rcases Sym2.eq_iff.mp hh with h|h
    · exact h.2
    · exact h.2.trans h.1
  have hd : Disjoint E P := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy'
    exact he _ hy
  obtain ⟨hu,hu'⟩ := lane_masks e hi
  obtain ⟨hs,hb,hs'⟩ := lane_split E P hd U hu hu'
  let p' := fun (A : Finset (Sym2 V)) =>
    op (Function.invFunOn U ↑(range 16) (A ∩ P)) (p (A ∩ E))
  have ht (A) (hA : A ∈ E.powerset) (u) (h : u ∈ range 16) :
      p' (A ∪ U u) = op u (p A) := by
    unfold p'
    rw [(hs' A hA u h).1,(hs' A hA u h).2.1,hu.leftInvOn_invFunOn h]
  have hg (A) (hA : A ∈ E.powerset) (u) (h : u ∈ range 16) :
      let B := A ∪ U u
      (p' B < 15 ∧ ∀ i < 4, ∀ j < 4,
        CE (f i) (f j) B ↔ lab (p' B) i = lab (p' B) j) ∧
      CC B + rk (p' B) + (if u = 0 then 0 else 1) = CC A + rk (p A) := by
    have h₀ := mem_powerset.mp hA
    obtain ⟨hn,ha⟩ := hp A h₀
    obtain ⟨hn',hr,hl⟩ := ho u (mem_range.mp h) _ hn
    obtain ⟨hk,hc⟩ := lane_star f v hv A (fun w h' => he w (h₀ h')) (p A) lab ha
      (sel u) (filter_subset _ _)
    change CC (A ∪ U u) + ((sel u).image (lab (p A))).card = CC A at hk
    dsimp only
    rw [ht A hA u h]
    refine ⟨⟨hn',fun i hi j hj => (hc i hi j hj).trans (hl i hi j hj).symm⟩,?_⟩
    rw [add_assoc,hr,← add_assoc,add_right_comm,hk]
  refine ⟨p',?_,hs,fun A hA u h => ⟨ht A hA u h,?_⟩⟩
  · intro B hB
    obtain ⟨A,hA,u,h,rfl⟩ := hb B hB
    exact (hg A hA u h).1
  · have hh := (hg A hA u h).2
    have hw : q^(CC A + rk (p A))*(x+1)^(if u = 0 then 0 else 1 : ℕ) =
        q^(CC (A ∪ U u) + rk (p' (A ∪ U u))) := by
      rw [← hh,pow_add,hx,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hq.ne'),mul_one]
    have hz : (∏ i ∈ U u, z i) = ∏ i ∈ sel u, z (e i) :=
      prod_image (hi.mono (show (↑(sel u) : Set ℕ) ⊆ ↑(range 4) from
        fun i h' => (mem_filter.mp h').1))
    unfold w W
    rw [prod_union (hs' A hA u h).2.2,hz,← hw]
    ring

set_option maxHeartbeats 600000 in
lemma lane_family (q x : ℝ) (hq : 0 < q) (hx : x+1 = q⁻¹) (hx' : 0 ≤ x)
    (z : Sym2 V → ℝ) (hz : ∀ i, 0 ≤ z i)
    (f : ℕ → V) (hf : Set.InjOn f ↑(range 4))
    (op lab : ℕ → ℕ → ℕ) (rk key : ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℝ)
    (hl : ∀ i < 4, lab 14 i = i)
    (ho :
  let sel := fun (u : ℕ) => (range 4).filter (fun i => u.testBit i)
  ∀ u < 16, ∀ p < 15, op u p < 15 ∧
    rk (op u p) + (if u = 0 then 0 else 1) = rk p + ((sel u).image (lab p)).card ∧
    ∀ i < 4, ∀ j < 4, lab (op u p) i = lab (op u p) j ↔ lab p i = lab p j ∨
    lab p i ∈ (sel u).image (lab p) ∧ lab p j ∈ (sel u).image (lab p))
    (hkey : ∀ u < 16, ∀ v < 16, ∃ k < 81, (u &&& v)*16 + (u ^^^ v) = key k)
    (hb : ∀ r < 36, 0 ≤ H r 14 14)
    (hc :
  let bags := fun (k : ℕ) => (List.range 16 ×ˢ List.range 16).filter fun p =>
    (p.1 &&& p.2)*16 + (p.1 ^^^ p.2) == key k
  let Q := fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 &&& p.2 = 0
  ∀ k < 81, ∀ r < 36, ∃ n : ℕ, ∃ R : List (ℕ × ℕ × ℕ), 0 < n ∧
      (∀ p ∈ R, p.1 < 36) ∧ ∀ i < 15, ∀ j < 15,
      (R.map fun p => (p.2.2:ℝ)*x^p.2.1*H p.1 i j).sum ≤
      n*((bags k).map fun p => (if Q p then x+1 else 1)*H r (op p.1 i) (op p.2 j)).sum)
    (W : Finset V) (hw : ∀ v ∈ W, ∀ i < 4, f i ≠ v) :
  let T := fun v => (range 4).image (fun i => s(v,f i))
  let w := fun (A : Finset (Sym2 V)) (b : ℕ) =>
    q^(CC A + rk b) * ∏ i ∈ A, z i
  let E := W.biUnion T
  ∃ p : Finset (Sym2 V) → ℕ, (∀ A ⊆ E, p A < 15 ∧ ∀ i < 4, ∀ j < 4,
      CE (f i) (f j) A ↔ lab (p A) i = lab (p A) j) ∧
    ∀ r < 36, 0 ≤ ∑ A ∈ E.powerset, ∑ B ∈ E.powerset,
      w A (p A)*w B (p B)*H r (p A) (p B) := by
  intro T w
  have hn (A b) : 0 ≤ w A b := mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun i _ => hz i)
  induction W using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty]
    refine ⟨fun _ => 14,?_,?_⟩
    · intro A h
      rw [subset_empty.mp h]
      refine ⟨show 14 < 15 by decide,fun i hi j hj => ?_⟩
      rw [hl _ hi,hl _ hj,reach_empty]
      exact ⟨hf (mem_range.mpr hi) (mem_range.mpr hj),congrArg f⟩
    · intro r hr
      simp only [powerset_empty,sum_singleton]
      exact mul_nonneg (mul_nonneg (hn ..) (hn ..)) (hb r hr)
  | @insert v W hv ih =>
    let E := W.biUnion T
    have hu := hw v (mem_insert_self _ _)
    have he (u) : s(v,u) ∉ E := by
      intro h
      obtain ⟨b,hb',h'⟩ := mem_biUnion.mp h
      obtain ⟨i,hi,hee⟩ := mem_image.mp h'
      rcases Sym2.eq_iff.mp hee with h'|h'
      · exact hv (h'.1 ▸ hb')
      · exact hu i (mem_range.mp hi) h'.2
    obtain ⟨p,hp,hh⟩ := ih (fun u h => hw u (mem_insert_of_mem h))
    obtain ⟨p',hp',hs,ht⟩ := lane_transform q x hq hx z f hf v hu E he op lab rk ho p hp
    rw [biUnion_insert,union_comm]
    refine ⟨p',hp',fun r hr => ?_⟩
    have hg := lane_add x hx' op key E.powerset (fun A => w A (p A)) p (fun A _ => hn ..)
      (fun A h => (hp A (mem_powerset.mp h)).1) H hh hkey hc (fun i => z s(v,f i))
      (fun _ _ => hz _) r hr
    change 0 ≤ ∑ A ∈ (E ∪ T v).powerset, ∑ B ∈ (E ∪ T v).powerset,
      w A (p' A)*w B (p' B)*H r (p' A) (p' B)
    refine hg.trans_eq ?_
    have hs' (F : Finset (Sym2 V) → ℝ) :
        (∑ A ∈ (E ∪ T v).powerset, F A) = ∑ A ∈ E.powerset, ∑ u ∈ range 16,
        F (A ∪ ((range 4).filter (fun i => u.testBit i)).image (fun i => s(v,f i))) := hs F
    simp_rw [hs']
    refine sum_congr rfl fun A ha => sum_congr rfl fun u hu' =>
      sum_congr rfl fun B hB => sum_congr rfl fun b hb' => ?_
    obtain ⟨ha',ha''⟩ := ht A ha u hu'
    obtain ⟨hb₁,hb₂⟩ := ht B hB b hb'
    rw [← ha'',← hb₂,ha',hb₁]

lemma lane_numer (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (z : Sym2 V → ℝ) (hz : ∀ i, 0 ≤ z i)
    (f : ℕ → V) (hf : Set.InjOn f ↑(range 4))
    (W : Finset V) (hw : ∀ v ∈ W, ∀ i < 4, f i ≠ v) :
  let T := fun v => (range 4).image (fun i => s(v,f i))
  let E := W.biUnion T
  let X := fun A => if CE (f 0) (f 1) A then (1:ℝ) else 0
  let Y := fun A => if CE (f 2) (f 3) A then (1:ℝ) else 0
  0 ≤ ∑ A ∈ E.powerset, ∑ B ∈ E.powerset,
    weight q z A * weight q z B * (X A - X B) * (Y A - Y B) := by
  intro T E X Y
  let x := q⁻¹ - 1
  have hx : 0 ≤ x := sub_nonneg.mpr ((one_le_inv₀ hq).mpr hq')
  have hx' : x+1 = q⁻¹ := sub_add_cancel _ _
  obtain ⟨op,lab,rk,key,H,hl,ho,hkey,hb,h₀,hc⟩ := lane_result x hx
  obtain ⟨p,hp,hh⟩ := lane_family q x hq hx' hx z hz f hf op lab rk key H hl ho hkey hb hc W hw
  refine (hh 0 (by decide)).trans_eq (sum_congr rfl fun A ha => sum_congr rfl fun B hb' => ?_)
  obtain ⟨hi,hi'⟩ := hp A (mem_powerset.mp ha)
  obtain ⟨hj,hj'⟩ := hp B (mem_powerset.mp hb')
  let u := rk (p A) + rk (p B)
  have he : H 0 (p A) (p B) = (q^u)⁻¹ * ((X A-X B)*(Y A-Y B)) := by
    rw [h₀ _ hi _ hj,hx',inv_pow]
    simp only [u,X,Y,hi' 0 (by decide) 1 (by decide),hj' 0 (by decide) 1 (by decide),
      hi' 2 (by decide) 3 (by decide),hj' 2 (by decide) 3 (by decide)]
  rw [he]
  have hw' : (q^(CC A + rk (p A)) * ∏ i ∈ A, z i) *
      (q^(CC B + rk (p B)) * ∏ i ∈ B, z i) = weight q z A * weight q z B * q^u := by
    simp only [weight,u,pow_add]
    ring
  rw [hw',← mul_assoc,mul_assoc (weight q z A * _),mul_inv_cancel₀ (pow_ne_zero _ hq.ne'),
    mul_one,mul_assoc (weight q z A * _)]

lemma lane_padding (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)
    (E : Finset (Sym2 V)) (h : G.edgeFinset ⊆ E) (P : Finset (Sym2 V) → Prop) :
    let z' := fun i => if i ∈ G.edgeFinset then z i else 0
    partitionSum G q z P = ∑ A ∈ E.powerset, weight q z' A * (if P A then (1:ℝ) else 0) := by
  intro z'
  rw [event_sum]
  refine Eq.trans ?_ (sum_subset (powerset_mono.mpr h) (f := fun A =>
      weight q z' A * (if P A then (1:ℝ) else 0)) ?_)
  · refine sum_congr rfl fun A ha => ?_
    have he : (∏ i ∈ A, z' i) = ∏ i ∈ A, z i :=
      prod_congr rfl fun i hi => if_pos (mem_powerset.mp ha hi)
    unfold weight
    rw [he]
  · intro A _ ha
    obtain ⟨i,hi,hi'⟩ := not_subset.mp (mt mem_powerset.mpr ha)
    have he : z' i = 0 := if_neg hi'
    unfold weight
    rw [prod_eq_zero hi he,mul_zero,zero_mul]

end

section
variable {V : Type*} [Fintype V]


lemma lane_graph (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (f : ℕ → V) (hf : Set.InjOn f ↑(range 4))
    (W : Finset V) (hw : ∀ v ∈ W, ∀ i < 4, f i ≠ v)
    (hc : G.edgeFinset ⊆ W.biUnion (fun v => (range 4).image (fun i => s(v,f i)))) :
    CorrelationInequality G q z (f 0) (f 1) (f 2) (f 3) := by
  let T := fun v => (range 4).image (fun i => s(v,f i))
  let E := W.biUnion T
  let z' := fun i => if i ∈ G.edgeFinset then z i else 0
  have hz' (i) : 0 ≤ z' i := by
    unfold z'
    split
    · exact (hz _ (SimpleGraph.mem_edgeFinset.mp ‹_›)).le
    · exact le_rfl
  let w := weight q z'
  let X := fun A => if CE (f 0) (f 1) A then (1:ℝ) else 0
  let Y := fun A => if CE (f 2) (f 3) A then (1:ℝ) else 0
  have he (P : Finset (Sym2 V) → Prop) :
      partitionSum G q z P = ∑ A ∈ E.powerset, w A * (if P A then (1:ℝ) else 0) :=
    lane_padding G q z E hc P
  have hxy : partitionSum G q z (fun A =>
      CE (f 0) (f 1) A ∧ CE (f 2) (f 3) A) =
      ∑ A ∈ E.powerset, w A*X A*Y A := by
    rw [he]
    refine sum_congr rfl fun A _ => ?_
    by_cases h₁ : CE (f 0) (f 1) A <;>
      by_cases h₂ : CE (f 2) (f 3) A <;> simp [X,Y,h₁,h₂]
  have hs := double_covariance E.powerset w X Y
  rw [sum_product] at hs
  have h' := (lane_numer q hq hq'.le z' hz' f hf W hw).trans_eq hs.symm
  unfold CorrelationInequality
  rw [hxy,he,he,he]
  simp only [if_true,mul_one]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' (by norm_num))

set_option maxHeartbeats 600000 in
/-- If the four terminals form a vertex cover, the full inequality
holds for any number of other vertices and independent cycles.
Missing edges are represented by zero activities. -/
theorem correlation_vertex_cover (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : (∀ u v, s(u,v) ∈ G.edgeFinset →
      u ∈ ({a,b,c,d} : Finset V) ∨ v ∈ ({a,b,c,d} : Finset V))) :
    CorrelationInequality G q z a b c d := by
  let K : Finset (Sym2 V) := {s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)}
  refine correlation_restore G q z hq hq' hz a b c d K (Subset.refl _) ?_
  have hz' : ∀ i ∈ (G.deleteEdges ↑K).edgeSet, 0 < z i :=
    fun i hi => hz i (SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) hi)
  let f := fun i : ℕ => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  let M : Finset V := {a,b,c,d}
  have hm : (range 4).image f = M := by
    rw [show range 4 = {0,1,2,3} by decide]
    simp [f,M]
  have hf : Set.InjOn f ↑(range 4) := by
    apply card_image_iff.mp
    rw [hm,card_range]
    simp [M,hab,hac,had,hbc,hbd,hcd]
  have hw (v) (hv : v ∈ Mᶜ) (i) (hi' : i < 4) : f i ≠ v := by
    rintro rfl
    exact mem_compl.mp hv (hm ▸ mem_image_of_mem f (mem_range.mpr hi'))
  change CorrelationInequality _ q z (f 0) (f 1) (f 2) (f 3)
  apply lane_graph _ q z hq hq' hz' f hf Mᶜ hw
  rw [SimpleGraph.edgeFinset_deleteEdges]
  have ht (x y : V) (hx : x ∈ M) (hy : y ∈ M) (hne : x ≠ y) : s(x,y) ∈ K := by
    simp only [M,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | exact (hne rfl).elim | simp [K]
  intro i
  induction i using Sym2.inductionOn with
  | _ x y =>
    intro hxy
    obtain ⟨he,hk⟩ := mem_sdiff.mp hxy
    have hne : x ≠ y := ((G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)).ne
    have hu (v u) (hv : v ∉ M) (hu' : u ∈ M) :
        s(v,u) ∈ Mᶜ.biUnion (fun v => (range 4).image (fun i => s(v,f i))) := by
      rw [← hm] at hu'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu'
      exact mem_biUnion.mpr ⟨v,mem_compl.mpr hv,mem_image_of_mem _ hj⟩
    rcases h x y he with hx | hy
    · rw [Sym2.eq_swap]
      exact hu y x (fun hy => hk (ht x y hx hy hne)) hx
    · exact hu x y (fun hx => hk (ht x y hx hy hne)) hy

end

/-- Top moment. Among complementary pairs of spanning forests, the
agreements of two strict connection preferences are at least as numerous
as disagreements.
The identities with component counts allow isolated vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      connectivityEvent a b H → connectivityEvent c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) <
        n + componentCount H) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + componentCount H) →
      H.card ≤ 3 * (H.card + componentCount H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
      connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      3 < H.card + componentCount H - n →
      H.card + componentCount H - n + 2 < n - componentCount H →
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset with
          R.card + componentCount R = n ∧ (H \ R).card + componentCount (H \ R) = n,
        (x R - x (H \ R)) * (y R - y (H \ R))

/-- Lower positive moments. Each coloring contributes with multiplicity
choose(L-1,j), where L is the dimension of the intersection of the edge spans.
The upper bounds omit all orders settled by the rank estimates. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      connectivityEvent a b H → connectivityEvent c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) <
        n + componentCount H) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + componentCount H) →
      H.card ≤ 3 * (H.card + componentCount H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
      connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      5 < n - componentCount H →
      3 < H.card + componentCount H - n →
      ∀ j : ℕ, 0 < j → j + 1 < H.card + componentCount H - n →
      j + 3 ≤ n - componentCount H →
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + componentCount H - (componentCount R + componentCount B)
        ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B))

lemma forest_factor {n j : ℕ} {H R : Finset (Sym2 (Fin n))} (hr : R ∈ H.powerset)
    (hj : 0 < j) (ht : j + 1 = H.card + CC H - n) :
    let B := H \ R
    let L := n + CC H - (CC R + CC B)
    (L - 1).choose j =
      if R.card + CC R = n ∧ B.card + CC B = n then 1 else 0 := by
  intro B L
  have h₁ := rank_size R
  have h₂ := rank_size B
  rw [Nat.card_fin] at h₁ h₂
  have h₃ : B.card + R.card = H.card := card_sdiff_add_card_eq_card (mem_powerset.mp hr)
  unfold L
  split
  · rw [show n + CC H - (CC R + CC B) - 1 =
        j by omega,Nat.choose_self]
  · exact Nat.choose_eq_zero_of_lt (by omega)

/-- The nonzero orders that still need a counting hypothesis. When
both upper bounds are sharp, the signed forest transfer proves the result. -/
lemma remaining_orders {n : ℕ} (H : Finset (Sym2 (Fin n))) (u v w t : Fin n)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (huv : u ≠ v) (hwt : w ≠ t) (he : s(u,v) ≠ s(w,t))
    (hu : s(u,v) ∉ H) (hw : s(w,t) ∉ H)
    (h₁ : CE u v H) (h₂ : CE w t H)
    (hb : ∀ a b, s(a,b) ∈ H → a ≠ b ∧ CE a b (H.erase s(a,b)))
    (hd : ∀ a, a ≠ u → a ≠ v → a ≠ w → a ≠ t →
        ∀ b c, b ≠ c → s(a,b) ∈ H → s(a,c) ∈ H →
        ∃ g, g ≠ b ∧ g ≠ c ∧ s(a,g) ∈ H)
    (hs : ∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        Nat.card (Fin n) + CC H)
    (hp : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE u v U ∧ ¬ CE w t U ∧
      CE u v (insert f U) ∧ CE w t (insert f U))
    (top : H.card + CC H - n + 2 < n - CC H →
      3 < H.card + CC H - n →
      let x := fun A => if CE u v A then (1:ℤ) else 0
      let y := fun A => if CE w t A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset with
          R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
        (x R - x (H \ R)) * (y R - y (H \ R)))
    (lower : 5 < n - CC H → 3 < H.card + CC H - n →
      ∀ j : ℕ, 0 < j → j + 1 < H.card + CC H - n →
      j + 3 ≤ n - CC H →
      let x := fun A => if CE u v A then (1:ℤ) else 0
      let y := fun A => if CE w t A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + CC H - (CC R + CC B)
        ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B))) :
    let x := fun A => if CE u v A then (1:ℝ) else 0
    let y := fun A => if CE w t A then (1:ℝ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      q ^ (CC R + CC B) * (x R - x B) * (y R - y B) := by
  apply shifted_sign H u v w t q hq hq' hs hp
  intro j hj hj' hr
  simp only [Nat.card_fin] at hj' hr ⊢
  let x := fun A => if CE u v A then (1:ℤ) else 0
  let y := fun A => if CE w t A then (1:ℤ) else 0
  have hz' : 0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      let L := n + CC H - (CC R + CC B)
      ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) := by
    rcases hj'.eq_or_lt with hj' | hj'
    · have h : 0 ≤ ∑ R ∈ H.powerset with
          R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
          (x R - x (H \ R)) * (y R - y (H \ R)) := by
        by_cases ht : H.card + CC H - n + 2 < n - CC H
        · by_cases hk : 2 < H.card + CC H - n
          · by_cases hmore : 3 < H.card + CC H - n
            · exact top ht hmore
            have hi := triple_forest H u v w t huv hwt he hu hw h₁ h₂ hb hd hs
              (by rw [Nat.card_fin]; omega) (by rw [Nat.card_fin]; omega)
            simpa only [Nat.card_fin,x,y] using hi
          have hn : H.Nonempty := by
            obtain ⟨f,hf,_⟩ := hp
            exact ⟨f,hf⟩
          have hm := core_bound H u v w t hn hb hd
          rw [Nat.card_fin] at hm
          have hi := seven_edge_moment H u v w t huv hu hw h₁ hb hd hs
            (by rw [Nat.card_fin]; omega) (by omega)
          simpa only [Nat.card_fin,x,y] using hi
        have hi := tight_moment H u v w t hu h₁ h₂ (by rw [Nat.card_fin]; omega)
        simpa only [Nat.card_fin,x,y] using hi
      rw [sum_filter] at h
      refine le_trans h (le_of_eq (sum_congr rfl ?_))
      intro R hR
      dsimp only [x,y]
      rw [forest_factor hR hj hj']
      split <;> simp
    · by_cases hk : 4 < n - CC H
      · by_cases hmore : 3 < H.card + CC H - n
        · by_cases hk' : 5 < n - CC H
          · exact lower hk' hmore j hj hj' hr
          have hi := rank_five_moment H u v w t huv hwt he hu hw h₁ h₂ hb hd hs
            (by rw [Nat.card_fin]; omega) (by rw [Nat.card_fin]; omega) j hj (by omega)
          simpa only [Nat.card_fin,x,y] using hi
        have hj₁ : j = 1 := by omega
        subst j
        have hi := triple_lower H u v w t huv hwt he hu hw h₁ h₂ hb hd hs
          (by rw [Nat.card_fin]; omega) (by rw [Nat.card_fin]; omega)
        simpa only [Nat.card_fin,x,y] using hi
      have hj₁ : j = 1 := by omega
      subst j
      have hi := rank_four_moment H u v w t huv hwt he hu hw h₁ h₂ hb hs
        (by rw [Nat.card_fin]; omega)
      simpa only [Nat.card_fin,x,y] using hi
  have hc : (0:ℝ) ≤ ((∑ R ∈ H.powerset,
      let B := H \ R
      let L := n + CC H - (CC R + CC B)
      ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) : ℤ) : ℝ) :=
    by exact_mod_cast hz'
  simpa only [x, y, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, apply_ite
    (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using hc

lemma sufficient_core (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (M k r : ℕ)
    (hc : k ≤ 3 ∨ r ≤ 5 ∨ M ≤ 9 ∨
      (let m := min M (3 * k + 1)
       (2:ℝ)^m - 2 ≤ (2^m + 2) * q ^ min ((m - 2) / 2) (min k (r - 2)))) :
    ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      H.card ≤ M → H.card + CC H ≤ n + k → n ≤ CC H + r →
      let x := fun A => if CE a b A then (1:ℝ) else 0
      let y := fun A => if CE c d A then (1:ℝ) else 0
      let F (A D : Finset (Sym2 (Fin n))) :=
        q ^ (CC A + CC D) * (x A - x D) * (y A - y D)
      (∀ K : Finset (Sym2 (Fin n)), K ⊂ H → ∀ I ⊆ H \ K,
        0 ≤ ∑ R ∈ K.powerset, F (I ∪ R) (I ∪ (K \ R))) →
      0 ≤ ∑ R ∈ H.powerset, F R (H \ R) := by
  by_cases hsmall : k ≤ 3 ∨ r ≤ 5 ∨ M ≤ 9
  · intro n H u v w t hm hk hr x y F small
    refine split_case q hq H u v w t ?_ small
    intro hs
    refine core_case q hq H u v w t ?_ small
    intro huv hwt he hu hw h₁ h₂ hb hdeg
    by_cases hp : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE u v U ∧ ¬ CE w t U ∧
        CE u v (insert f U) ∧ CE w t (insert f U)
    · refine remaining_orders H u v w t q hq hq' huv hwt he hu hw h₁ h₂ hb hdeg hs hp ?_ ?_
      · intro ht hc'
        omega
      · intro hk' hmore j hj hj' hr'
        omega
    · exact le_of_eq (no_pivot_zero H u v w t hp (fun l => q ^ l)).symm
  let m := min M (3 * k + 1)
  have hw : (2:ℝ)^m - 2 ≤ (2^m + 2) * q ^ min ((m - 2) / 2) (min k (r - 2)) := by
    rcases hc with h|h|h|h
    · omega
    · omega
    · omega
    · exact h
  intro n H u v w t hm hk hr
  apply core_case q hq H u v w t
  intro _ _ _ _ _ _ _ hb hd
  by_cases hp : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE u v U ∧ ¬ CE w t U ∧
      CE u v (insert f U) ∧ CE w t (insert f U)
  swap
  · exact le_of_eq (no_pivot_zero H u v w t hp (fun l => q ^ l)).symm
  have hn : H.Nonempty := by
    obtain ⟨f,hf,_⟩ := hp
    exact ⟨f,hf⟩
  have h := core_bound H u v w t hn hb hd
  rw [Nat.card_fin] at h
  refine window_sign m (min ((m - 2) / 2) (min k (r - 2))) H ?_ u v w t q hq hq' ?_ hw
  · dsimp only [m]
    omega
  · rw [Nat.card_fin]
    omega

/-- A sufficient interval near one. The edge count in the bound may be
capped at three times the nullity plus one, even for arbitrarily large
graphs. All positive real edge activities are allowed. -/
theorem correlation_near_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (hw : let k := G.edgeFinset.card + CC G.edgeFinset - Nat.card V
          let r := Nat.card V - CC G.edgeFinset
          let m := min G.edgeFinset.card (3 * k + 1)
          (2:ℝ)^m - 2 ≤ (2^m + 2) * q ^ min ((m - 2) / 2) (min k (r - 2))) :
    CorrelationInequality G q z a b c d := by
  let k := G.edgeFinset.card + CC G.edgeFinset - Nat.card V
  let r := Nat.card V - CC G.edgeFinset
  refine principal q G.edgeFinset.card k r ?_ G le_rfl (by dsimp only [k]; omega)
      (by dsimp only [r]; omega) z hz a b c d
  exact sufficient_core q hq hq' _ _ _ (Or.inr (Or.inr (Or.inr hw)))

/-- All edge activities and all 0 < q ≤ 1 when the graph has at most
three independent cycles or has graphic rank at most five. In particular
this covers every graph with at most nine edges. -/
theorem correlation_small {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (hc : G.edgeFinset.card + CC G.edgeFinset ≤ Nat.card V + 3 ∨
      Nat.card V ≤ CC G.edgeFinset + 5 ∨ G.edgeFinset.card ≤ 9) :
    CorrelationInequality G q z a b c d := by
  let k := G.edgeFinset.card + CC G.edgeFinset - Nat.card V
  let r := Nat.card V - CC G.edgeFinset
  refine principal q G.edgeFinset.card k r ?_ G le_rfl (by dsimp only [k]; omega)
      (by dsimp only [r]; omega) z hz a b c d
  apply sufficient_core q hq hq'
  dsimp only [r,k]
  omega

theorem correlation_one_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V) (hc : G.edgeFinset.card + CC G.edgeFinset ≤ Nat.card V + 1) :
    CorrelationInequality G q z a b c d :=
  correlation_small G q z hq hq' hz a b c d (Or.inl (by omega))

/-- The sufficient conditions may be applied separately on each block.
For example, there is no bound on how many cycles can meet at a cut vertex. -/
theorem correlation_by_blocks {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (h : ∀ T ⊆ G.edgeFinset, (∀ P ⊂ T, P.Nonempty →
          CC P + CC (T \ P) < Nat.card V + CC T) →
      let k := T.card + CC T - Nat.card V
      let r := Nat.card V - CC T
      k ≤ 3 ∨ r ≤ 5 ∨ T.card ≤ 9 ∨
      (let m := min T.card (3 * k + 1)
       (2:ℝ)^m - 2 ≤ (2^m + 2) * q ^ min ((m - 2) / 2) (min k (r - 2)))) :
    CorrelationInequality G q z a b c d := by
  apply sufficient G q z hz a b c d
  intro I H hd hh
  let U := I ∪ H
  have hs := summand_sign U a b c d q hq (by
    intro T ht hir K hK hk hr
    let k := T.card + CC T - Nat.card V
    let r := Nat.card V - CC T
    have he : U \ K ∪ K = U := sdiff_union_of_subset (hK.trans ht)
    exact colored_bounds q T.card k r
      (sufficient_core q hq hq' T.card k r (h T (ht.trans hh) hir))
      (U \ K) K (card_le_card hK) (by rwa [he]) (by rwa [he]) a b c d) H subset_union_right
  dsimp only at hs
  have he : U \ H = I := by
    ext x
    have := @Finset.disjoint_left.mp hd x
    simp only [U,mem_sdiff,mem_union]
    grind
  rwa [he] at hs

/-- A support of rank at most five suffices if each edge outside its
closure belongs to a piece interacting with the rest in at most one
dimension, all of which is already seen on the support. In particular,
arbitrarily large networks may be placed between pairs of vertices
in a connected graph on at most six vertices. The support may include
auxiliary edges that have no activities. -/
theorem correlation_small_support {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V) (E Q : Finset (Sym2 V)) (hg : G.edgeFinset ⊆ E)
    (hr : Nat.card V ≤ CC Q + 5)
    (hx : CE a b Q) (hy : CE c d Q)
    (hattach : ∀ u v, s(u,v) ∈ E → ¬ CE u v Q →
      ∃ S ⊆ E, s(u,v) ∈ S ∧ Q ⊆ E \ S ∧
        Nat.card V + CC (S ∪ (E \ S)) ≤
          CC S + CC (E \ S) + 1 ∧
        CC (Q ∪ S) + CC (E \ S) =
          CC ((E \ S) ∪ S) + CC Q) :
    CorrelationInequality G q z a b c d := by
  apply sufficient G q z hz a b c d
  intro I H _ hh
  have he := hh.trans hg
  refine outside_rank q hq E Q hx hy hattach ?_
    H (subset_union_right.trans he) I (subset_union_left.trans he)
  intro K _ M _ hmk
  have hc : CC (M ∪ K) ≤ CC M := count_anti subset_union_left
  exact colored_bounds q K.card K.card 5
    (sufficient_core q hq hq' _ _ _ (Or.inr (Or.inl le_rfl))) M K le_rfl
    (by omega) (by omega) a b c d

/-- The size tests may ignore every edge between marked vertices. -/
theorem correlation_off_terminals {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (h : let E := G.edgeFinset \ {s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)}
         E.card + CC E ≤ Nat.card V + 3 ∨
           Nat.card V ≤ CC E + 5 ∨ E.card ≤ 9) :
    CorrelationInequality G q z a b c d := by
  let K : Finset (Sym2 V) := {s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)}
  refine correlation_restore G q z hq hq' hz a b c d K (Subset.refl _) ?_
  have hz' : ∀ i ∈ (G.deleteEdges ↑K).edgeSet, 0 < z i :=
    fun i hi => hz i (SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) hi)
  apply correlation_small _ _ _ hq hq'.le hz'
  rw [SimpleGraph.edgeFinset_deleteEdges]
  exact h

/-- The size tests apply to the graph left after removing all terminal
edges and any number of vertices that connect only to a proper subset
of the four terminals. Both rank and nullity can be unbounded before
these removals. -/
theorem correlation_star_core {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (W : Finset V) (hw : ∀ v ∈ W, v ∉ ({a,b,c,d} : Finset V))
    (harms : ∀ v ∈ W, ∀ u, s(v,u) ∈ G.edgeFinset → u ∈ ({a,b,c,d} : Finset V))
    (hmiss : ∀ v ∈ W, ∃ u ∈ ({a,b,c,d} : Finset V), s(v,u) ∉ G.edgeFinset)
    (h : let E := (G.edgeFinset.filter (fun i => ∀ x ∈ i, x ∉ W)) \ {s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)}
         E.card + CC E ≤ Nat.card V + 3 ∨
           Nat.card V ≤ CC E + 5 ∨ E.card ≤ 9) :
    CorrelationInequality G q z a b c d := by
  refine correlation_restore_stars G q z hq hq' hz a b c d hab hac had hbc hbd hcd W hw harms hmiss ?_
  let K := G.edgeFinset \ (G.edgeFinset.filter (fun i => ∀ x ∈ i, x ∉ W))
  have hz' : ∀ i ∈ (G.deleteEdges ↑K).edgeSet, 0 < z i :=
    fun i hi => hz i (SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) hi)
  apply correlation_off_terminals (G.deleteEdges ↑K) q z hq hq' hz'
  have he : G.edgeFinset \ K = G.edgeFinset.filter (fun i => ∀ x ∈ i, x ∉ W) := by
    unfold K
    ext x; simp
  rw [SimpleGraph.edgeFinset_deleteEdges,he]
  exact h

theorem main : H1 → H2 → type_of% @OMA.S_random_cluster_connectivity_positive_correlation.main := by
  intro top lower V _ G q z hq hq' hz a b c d hab hac had hbc hbd hcd
  let k := G.edgeFinset.card + CC G.edgeFinset - Nat.card V
  let r := Nat.card V - CC G.edgeFinset
  let m := min G.edgeFinset.card (3 * k + 1)
  by_cases low : let k := CC G.edgeFinset
          let X := CE a b
          let Y := CE c d
          let W := partitionSum G 1 z
          q * (W (fun A => X A ∧ ¬ Y A) * W (fun A => ¬ X A ∧ Y A)) ≤
            W (fun A => (X A ∧ Y A) ∧ CC A = k) *
            W (fun A => (¬ X A ∧ ¬ Y A) ∧ CC A = k + 1)
  · exact correlation_near_zero G q z hq hq'.le hz a b c d low
  by_cases hw : (2:ℝ)^m - 2 ≤ (2^m + 2) * q ^ min ((m - 2) / 2) (min k (r - 2))
  · exact correlation_near_one G q z hq hq'.le hz a b c d hw
  by_cases hsmall : G.edgeFinset.card + CC G.edgeFinset ≤ Nat.card V + 3 ∨
      Nat.card V ≤ CC G.edgeFinset + 5 ∨ G.edgeFinset.card ≤ 9
  · exact correlation_small G q z hq hq'.le hz a b c d hsmall
  by_cases hoff : let E := G.edgeFinset \ {s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)}
                  E.card + CC E ≤ Nat.card V + 3 ∨
                    Nat.card V ≤ CC E + 5 ∨ E.card ≤ 9
  · exact correlation_off_terminals G q z hq hq' hz a b c d hoff
  by_cases hstar : ∃ W : Finset V, (∀ v ∈ W, v ∉ ({a,b,c,d} : Finset V)) ∧
      (∀ v ∈ W, ∀ u, s(v,u) ∈ G.edgeFinset → u ∈ ({a,b,c,d} : Finset V)) ∧
      (∀ v ∈ W, ∃ u ∈ ({a,b,c,d} : Finset V), s(v,u) ∉ G.edgeFinset) ∧
      (let E := (G.edgeFinset.filter (fun i => ∀ x ∈ i, x ∉ W)) \ {s(a,b),s(c,d),s(a,c),s(a,d),s(b,c),s(b,d)}
       E.card + CC E ≤ Nat.card V + 3 ∨
         Nat.card V ≤ CC E + 5 ∨ E.card ≤ 9)
  · obtain ⟨W,hw,harms,hmiss,hsize⟩ := hstar
    exact correlation_star_core G q z hq hq' hz a b c d hab hac had hbc hbd hcd W hw harms hmiss hsize
  by_cases hcov : ∀ u v, s(u,v) ∈ G.edgeFinset →
      u ∈ ({a,b,c,d} : Finset V) ∨ v ∈ ({a,b,c,d} : Finset V)
  · exact correlation_vertex_cover G q z hq hq' hz a b c d hab hac had hbc hbd hcd hcov
  by_cases hsup : ∃ E Q : Finset (Sym2 V), G.edgeFinset ⊆ E ∧
      Nat.card V ≤ CC Q + 5 ∧ CE a b Q ∧ CE c d Q ∧
      ∀ u v, s(u,v) ∈ E → ¬ CE u v Q →
      ∃ S ⊆ E, s(u,v) ∈ S ∧ Q ⊆ E \ S ∧
        Nat.card V + CC (S ∪ (E \ S)) ≤
          CC S + CC (E \ S) + 1 ∧
        CC (Q ∪ S) + CC (E \ S) =
          CC ((E \ S) ∪ S) + CC Q
  · obtain ⟨E,Q,hg,hr,hx,hy,ha⟩ := hsup
    exact correlation_small_support G q z hq hq'.le hz a b c d E Q hg hr hx hy ha
  by_cases hblocks : ∀ T ⊆ G.edgeFinset, (∀ P ⊂ T, P.Nonempty →
          CC P + CC (T \ P) < Nat.card V + CC T) →
      let k := T.card + CC T - Nat.card V
      let r := Nat.card V - CC T
      k ≤ 3 ∨ r ≤ 5 ∨ T.card ≤ 9 ∨
      (let m := min T.card (3 * k + 1)
       (2:ℝ)^m - 2 ≤ (2^m + 2) * q ^ min ((m - 2) / 2) (min k (r - 2)))
  · exact correlation_by_blocks G q z hq hq'.le hz a b c d hblocks
  refine principal q G.edgeFinset.card k r ?_ G le_rfl (by dsimp only [k]; omega)
      (by dsimp only [r]; omega) z hz a b c d
  intro n H u v w t _ _ _ x₀ y₀ F small
  refine split_case q hq H u v w t ?_ small
  intro hs
  refine interface_case q hq H u v w t hs ?_ small
  intro hsep
  refine core_case q hq H u v w t ?_ small
  intro huv hwt he hu hw h₁ h₂ hb hdeg
  by_cases hp : ∃ f ∈ H, ∃ U ⊆ H, ¬ CE u v U ∧ ¬ CE w t U ∧
      CE u v (insert f U) ∧ CE w t (insert f U)
  swap
  · exact le_of_eq (no_pivot_zero H u v w t hp (fun l => q ^ l)).symm
  have hn : H.Nonempty := by
    obtain ⟨f,hf,_⟩ := hp
    exact ⟨f,hf⟩
  have hm := core_bound H u v w t hn hb hdeg

  refine remaining_orders H u v w t q hq hq'.le huv hwt he hu hw h₁ h₂ hb hdeg hs hp ?_ ?_
  · simp only [Nat.card_fin] at hs hm hsep
    intro ht hc
    exact top n H u v w t huv hwt he hu hw h₁ h₂ hb hdeg hs hsep hm hp hc ht
  · simp only [Nat.card_fin] at hs hm hsep
    exact lower n H u v w t huv hwt he hu hw h₁ h₂ hb hdeg hs hsep hm hp

end OMA.R_random_cluster_connectivity_positive_correlation_R2
