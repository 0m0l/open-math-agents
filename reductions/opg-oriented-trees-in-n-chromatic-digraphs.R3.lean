import OMAStatements.S_opg_oriented_trees_in_n_chromatic_digraphs

/-!
Burr's conjecture. A structural reduction by @rafajero.

H1 is the finite tournament theorem (Sumner), with the tree predicate from
the Burr statement. See also PRs #286059 and #286846.
We lift a tournament embedding through disjoint sets of possible images.
One exceptional label may be entered without any local support at all:
root the tree at that label if used. This is stronger than requiring a clique.

The pruning argument further restricts H2. Compare the one-leaf absorbing
set argument of Fan, Lu and Chen, arXiv:2609.18175, Section 2.
Here the budget is exactly two colours per deleted leaf. We prune any
nonempty set of leaves, allowing both directions and arbitrary parents.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (R : Fin (2*k-2) → Fin (2*k-2) → Prop),
    (∀ i, ¬R i i) → (∀ i j, i ≠ j → R i j ∨ R j i) →
    (∀ i j, R i j → ¬R j i) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      ∃ f, Function.Injective f ∧ ∀ a b, T.Adj a b → R (f a) (f b)

/-- Choose a consistent representative by following each vertex's unique path to r.
The paths go towards r, the choices of representatives travel away from r. -/
theorem liftTree {W V : Type} (T : Digraph W) (D : Digraph V) (t : IsOrientedTree T)
    (r : W) (B : W → Set V) (ne : ∀ i, (B i).Nonempty)
    (sep : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (step : ∀ i j, (fromRel T.Adj).Adj i j → i ≠ r →
      ∀ y ∈ B j, ∃ x ∈ B i, (T.Adj i j → D.Adj x y) ∧ (T.Adj j i → D.Adj y x)) :
    ContainsSubdigraph D T := by
  classical
  let G := fromRel T.Adj
  have move (i j : W) (e : G.Adj i j) (y : ↥(B j)) :
      ∃ x : ↥(B i), i ≠ r →
        (T.Adj i j → D.Adj x.val y.val) ∧ (T.Adj j i → D.Adj y.val x.val) := by
    by_cases h : i = r
    · obtain ⟨x,hx⟩ := ne i
      exact ⟨⟨x,hx⟩,fun h' => (h' h).elim⟩
    obtain ⟨x,hx,he⟩ := step i j e h y.val y.property
    exact ⟨⟨x,hx⟩,fun _ => he⟩
  let val : ∀ {i j}, G.Walk i j → ↥(B i) :=
    @SimpleGraph.Walk.rec _ G (fun i _ _ => ↥(B i))
      (fun {i} => ⟨(ne i).choose,(ne i).choose_spec⟩)
      (fun {i j _} e _ y => (move i j e y).choose)
  choose p hp huniq using fun i => (t.2.existsUnique_path i r)
  let f (i : W) := (val (p i)).val
  have down (i j : W) (e : G.Adj i j) (h : i ∉ (p j).support) :
      (T.Adj i j → D.Adj (f i) (f j)) ∧ (T.Adj j i → D.Adj (f j) (f i)) := by
    have hir : i ≠ r := by rintro rfl; exact h (p j).end_mem_support
    have eq : (p j).cons e = p i := huniq i _ ((hp j).cons h)
    unfold f
    rw [← eq]
    exact (move i j e (val (p j))).choose_spec hir
  refine ⟨f,fun {i j} h => sep i j (f i) (val (p i)).property
    (show f i ∈ B j from h.symm ▸ (show f j ∈ B j from (val (p j)).property)),?_⟩
  intro i j hij
  have e : G.Adj i j := (fromRel_adj _ _ _).mpr
    ⟨by rintro rfl; exact t.1 i i hij hij,Or.inl hij⟩
  by_cases h : i ∈ (p j).support
  · have hj := t.2.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (hp j).reverse (hp i).reverse e.symm (by simpa using h)
    exact (down j i e.symm (by simpa using hj)).2 hij
  exact (down i j e h).1 hij

/-- A labelled family of disjoint blocks. Support is only required at the
old endpoint when extending to a *nonexceptional* label. -/
theorem viaBlocks (hs : H1) {k : ℕ} (hk : 2 ≤ k)
    {V : Type} (D : Digraph V) (T : Digraph (Fin k)) (ht : IsOrientedTree T)
    (R : Fin (2*k-2) → Fin (2*k-2) → Prop)
    (h0 : ∀ i, ¬ R i i) (h1 : ∀ i j, i ≠ j → R i j ∨ R j i)
    (h2 : ∀ i j, R i j → ¬R j i)
    (p : Fin (2*k-2)) (B : Fin (2*k-2) → Set V)
    (ne : ∀ i, (B i).Nonempty) (sep : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (step : ∀ i j, i ≠ j → i ≠ p → ∀ y ∈ B j, ∃ x ∈ B i,
      (R i j → D.Adj x y) ∧ (R j i → D.Adj y x)) :
    ContainsSubdigraph D T := by
  obtain ⟨g, inj, arc⟩ := hs k hk R h0 h1 h2 T ht
  obtain ⟨r, hr⟩ : ∃ r, ∀ i, g i = p → i = r := by
    by_cases h : ∃ i, g i = p
    · obtain ⟨r, he⟩ := h
      exact ⟨r, fun i hi => inj (hi.trans he.symm)⟩
    exact ⟨⟨0, by omega⟩,fun i hi => (h ⟨i,hi⟩).elim⟩
  apply liftTree T D ht r (fun i => B (g i)) (fun i => ne (g i))
    (fun i j x hx hy => inj (sep _ _ x hx hy))
  intro i j e hi y hy
  obtain ⟨x,hx,a,b⟩ := step (g i) (g j) (fun h => e.ne (inj h)) (fun h => hi (hr i h)) y hy
  exact ⟨x,hx,fun h => a (arc _ _ h),fun h => b (arc _ _ h)⟩


/-- The remaining vertices still form a tree: collapse each deleted leaf to
its unique neighbour, and map walks across the resulting weak homomorphism. -/
theorem prunedTree {W : Type} (G : SimpleGraph W) (ht : G.IsTree) (L : Set W)
    (leaf : ∀ z ∈ L, ∃ p ∉ L, ∀ u, G.Adj z u ↔ u = p) :
    (G.induce Lᶜ).IsTree := by
  classical
  have ret (z : W) : ∃ w : ↥(Lᶜ : Set W), (z ∉ L → w.val = z) ∧
      (z ∈ L → ∀ u, G.Adj z u → u = w.val) := by
    by_cases h : z ∈ L
    · obtain ⟨p,hp,e⟩ := leaf z h
      exact ⟨⟨p,hp⟩,fun hn => (hn h).elim,fun _ u hzu => (e u).mp hzu⟩
    exact ⟨⟨z,h⟩,fun _ => rfl,fun hz => (h hz).elim⟩
  choose r hr hr' using ret
  let J := G.induce Lᶜ
  have edge (u v : W) (e : G.Adj u v) : J.Reachable (r u) (r v) := by
    by_cases hu : u ∈ L
    · have hv := hr' u hu v e
      have h : v ∉ L := hv.symm ▸ (r u).property
      rw [show r v = r u from Subtype.ext ((hr v h).trans hv)]
    by_cases hv : v ∈ L
    · rw [show r u = r v from Subtype.ext ((hr u hu).trans (hr' v hv u e.symm))]
    apply Adj.reachable
    change G.Adj (r u).val (r v).val
    rwa [hr u hu,hr v hv]
  have chain {u v : W} (p : G.Walk u v) : J.Reachable (r u) (r v) := by
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (edge _ _ h).trans ih
  obtain ⟨z⟩ := ht.connected.nonempty
  let : Nonempty ↥(Lᶜ : Set W) := ⟨r z⟩
  refine ⟨⟨?_⟩,ht.isAcyclic.induce _⟩
  intro u v
  obtain ⟨w⟩ := ht.connected.preconnected u.val v.val
  have h := chain w
  rwa [show r u.val = u from Subtype.ext (hr _ u.property),
    show r v.val = v from Subtype.ext (hr _ v.property)] at h

/-- If a partial embedding cannot be completed, a remaining parent is blocked
both in total degree and in its access to the reserved vertices. X counts
neighbours of the parent in the opposite direction. They may themselves be
unplaced, since all of X is excluded from the budget U minus X. -/
theorem blocked {k : ℕ} {V : Type} [Fintype V] (D : Digraph V)
    (orient : ∀ x y, D.Adj x y → ¬ D.Adj y x)
    (T : Digraph (Fin k)) (ht : IsOrientedTree T) (bad : ¬ ContainsSubdigraph D T)
    (L : Set (Fin k)) (leaf : ∀ z ∈ L, ∃ p ∉ L,
      ∀ u, (fromRel T.Adj).Adj z u ↔ u = p)
    (A : Set V) (f₀ : Fin k → V) (fi : Set.InjOn f₀ Lᶜ) (fa : ∀ i ∉ L, f₀ i ∈ A)
    (fe : ∀ i ∉ L, ∀ j ∉ L, T.Adj i j → D.Adj (f₀ i) (f₀ j)) :
    ∃ z ∈ L, ∃ p ∉ L, (fromRel T.Adj).Adj z p ∧ ∃ x ∈ A,
      let X := {u | (T.Adj p z → T.Adj u p) ∧ (T.Adj z p → T.Adj p u)}
      let Y := {y | (T.Adj p z → D.Adj x y) ∧ (T.Adj z p → D.Adj y x)}
      (Y \ A).ncard < L.ncard ∧ Y.ncard + X.ncard + 2 ≤ k := by
  classical
  let ok (U : Set (Fin k)) := Lᶜ ⊆ U ∧ ∃ f : Fin k → V, Set.InjOn f U ∧
    (∀ i ∉ L, f i ∈ A) ∧ ∀ i ∈ U, ∀ j ∈ U, T.Adj i j → D.Adj (f i) (f j)
  let F := univ.filter ok
  have hF : Lᶜ ∈ F := mem_filter.mpr ⟨mem_univ _,Set.Subset.rfl,f₀,fi,fa,fe⟩
  obtain ⟨U,hU,big⟩ := F.exists_max_image Set.ncard ⟨_,hF⟩
  obtain ⟨sub,f,hf,inA,arc⟩ := (mem_filter.mp hU).2
  obtain ⟨z,hz⟩ : ∃ z, z ∉ U := by
    by_contra! h
    exact bad ⟨f,fun {i j} eq => hf (h i) (h j) eq,fun i j => arc i (h i) j (h j)⟩
  have zl : z ∈ L := by by_contra h; exact hz (sub h)
  obtain ⟨p,hp,only⟩ := leaf z zl
  have pu : p ∈ U := sub hp
  have e := (only p).mpr rfl
  have sides := ((fromRel_adj _ _ _).mp e).2
  let X := {u | (T.Adj p z → T.Adj u p) ∧ (T.Adj z p → T.Adj p u)}
  let Y := {y | (T.Adj p z → D.Adj (f p) y) ∧ (T.Adj z p → D.Adj y (f p))}
  refine ⟨z,zl,p,hp,e,f p,inA p hp,?_⟩
  have stuck : Y ⊆ f '' U := by
      intro y hy
      by_contra fresh
      let g (i : Fin k) := if i = z then y else f i
      have old (i) (hi : i ∈ U) : g i = f i := if_neg (by rintro rfl; contradiction)
      have diff (i) (hi : i ∈ U) : f i ≠ y := fun h => fresh ⟨i,hi,h⟩
      have adj (i j) (h : T.Adj i j) : (fromRel T.Adj).Adj i j :=
        (fromRel_adj _ _ _).mpr ⟨by rintro rfl;exact ht.1 i i h h,Or.inl h⟩
      have next : insert z U ∈ F := by
        refine mem_filter.mpr ⟨mem_univ _,sub.trans (Set.subset_insert z U),g,?_,
          fun i hi => (old i (sub hi)).symm ▸ inA i hi,?_⟩
        · intro i hi j hj eq
          rcases hi with rfl|hi <;> rcases hj with rfl|hj
          · rfl
          · exact (diff _ hj (by rw [old _ hj] at eq; simpa [g] using eq.symm)).elim
          · exact (diff _ hi (by rw [old _ hi] at eq; simpa [g] using eq)).elim
          · exact hf hi hj (by rwa [old i hi,old j hj] at eq)
        · intro i hi j hj h
          rcases hi with rfl|hi <;> rcases hj with rfl|hj
          · exact (ht.1 _ _ h h).elim
          · have hjp := (only j).mp (adj _ _ h)
            subst j
            rw [old p pu]
            simpa only [g,if_true] using hy.2 h
          · have hip := (only i).mp (adj _ _ h).symm
            subst i
            rw [old p pu]
            simpa only [g,if_true] using hy.1 h
          · rw [old i hi,old j hj]
            exact arc i hi j hj h
      have c := big _ next
      rw [Set.ncard_insert_of_notMem hz] at c
      omega
  constructor
  · have hs : Y \ A ⊆ f '' (L \ {z}) := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := stuck hy.1
      exact ⟨i,⟨by by_contra h;exact hy.2 (inA i h),by rintro (h : i = z);exact hz (h ▸ hi)⟩,rfl⟩
    have c := (Set.ncard_le_ncard hs).trans (Set.ncard_image_le (by toFinite_tac))
    rw [Set.ncard_sdiff_singleton_of_mem zl] at c
    have := (Set.ncard_pos (s := L)).mpr (show L.Nonempty from ⟨z,zl⟩)
    exact lt_of_le_of_lt c (by omega)
  · have dis (i) (hiu : i ∈ U) (hi : f i ∈ Y) (hx : i ∈ X) : False := by
      rcases sides with h|h
      · exact orient _ _ (hi.2 h) (arc p pu i hiu (hx.2 h))
      · exact orient _ _ (hi.1 h) (arc i hiu p pu (hx.1 h))
    have pc : p ∉ X := by
      intro h
      rcases sides with a|a
      · exact ht.1 _ _ (h.2 a) (h.2 a)
      · exact ht.1 _ _ (h.1 a) (h.1 a)
    have py : f p ∉ Y := by
      intro h
      rcases sides with a|a
      · exact orient _ _ (h.2 a) (h.2 a)
      · exact orient _ _ (h.1 a) (h.1 a)
    have subY : insert (f p) Y ⊆ f '' (U \ X) := by
      rintro y (rfl|hy)
      · exact ⟨p,⟨pu,pc⟩,rfl⟩
      obtain ⟨i,hi,rfl⟩ := stuck hy
      exact ⟨i,⟨hi,dis i hi hy⟩,rfl⟩
    have cy := (Set.ncard_le_ncard subY).trans Set.ncard_image_le
    rw [Set.ncard_insert_of_notMem py] at cy
    have zx : z ∉ X := by
      intro h
      rcases sides with a|a
      · exact ht.1 _ _ a (h.2 a)
      · exact ht.1 _ _ a (h.1 a)
    have cx := Set.ncard_le_ncard (show insert z (U \ X) ⊆ Xᶜ by
      rintro i (rfl|hi)
      · exact zx
      exact hi.2)
    rw [Set.ncard_insert_of_notMem (fun h => hz h.1)] at cx
    have sum := Set.ncard_add_ncard_compl X
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at sum
    change Y.ncard + X.ncard + 2 ≤ k
    omega

/-- The undirected shadow commutes with restriction, even in the presence of loops. -/
theorem inducedShadow {V : Type} (D : Digraph V) (A : Set V) :
    fromRel (fun x y : ↥A => D.Adj x.val y.val) = (fromRel D.Adj).induce A := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  rw [fromRel_adj, induce_adj, fromRel_adj]
  exact and_congr (not_congr Subtype.ext_iff) Iff.rfl

/-- Use the smaller orders of Burr only inside the specified set A.
A one-vertex core needs just nonemptiness. -/
theorem placeCore {k : ℕ} (smaller : ∀ m < k, 2 ≤ m →
    ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
      ∀ T : Digraph (Fin m), IsOrientedTree T → ContainsSubdigraph D T)
    {V : Type} [Fintype V] (D : Digraph V) (T : Digraph (Fin k)) (ht : IsOrientedTree T)
    (L : Set (Fin k)) (hne : L.Nonempty)
    (leaf : ∀ z ∈ L, ∃ p ∉ L, ∀ u, (fromRel T.Adj).Adj z u ↔ u = p)
    (A : Set V) (na : A.Nonempty)
    (chi : ((2*(k-L.ncard)-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber) :
    ∃ f : Fin k → V, Set.InjOn f Lᶜ ∧ (∀ i ∉ L, f i ∈ A) ∧
      ∀ i ∉ L, ∀ j ∉ L, T.Adj i j → D.Adj (f i) (f j) := by
  classical
  obtain ⟨x,hx⟩ := na
  let W := (Lᶜ : Set (Fin k))
  let m := k - L.ncard
  have size : Fintype.card ↥W = m := by
    have h := Set.ncard_add_ncard_compl L
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    unfold W m
    omega
  by_cases small : m < 2
  · have only : Subsingleton ↥W :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have eq (i j : Fin k) (hi : i ∉ L) (hj : j ∉ L) : i = j :=
      congrArg Subtype.val (@Subsingleton.elim ↥W only ⟨i,hi⟩ ⟨j,hj⟩)
    refine ⟨fun _ => x,fun i hi j hj _ => eq i j hi hj,fun _ _ => hx,?_⟩
    intro i hi j hj h
    obtain rfl := eq i j hi hj
    exact (ht.1 _ _ h h).elim
  let e := (Fintype.equivFinOfCardEq size).symm
  let U : Digraph (Fin m) := ⟨fun i j => T.Adj (e i).val (e j).val⟩
  have iso : (fromRel U.Adj) ≃g (fromRel T.Adj).induce W := by
    refine ⟨e,?_⟩
    intro i j
    rw [induce_adj, fromRel_adj, fromRel_adj]
    exact and_congr (not_congr (Subtype.ext_iff.symm.trans e.injective.eq_iff)) Iff.rfl
  have hu : IsOrientedTree U :=
    ⟨fun i j => ht.1 _ _,iso.isTree_iff.mpr (prunedTree _ ht.2 L leaf)⟩
  let E : Digraph ↥A := ⟨fun i j => D.Adj i.val j.val⟩
  have ch : ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    change _ ≤ (fromRel (fun i j : ↥A => D.Adj i.val j.val)).chromaticNumber
    rwa [inducedShadow]
  have pos := (Set.ncard_pos (s := L)).mpr hne
  obtain ⟨g,hg,ge⟩ := smaller m (by unfold m; omega) (by omega) ↥A E ch U hu
  let f (i : Fin k) := if hi : i ∉ L then (g (e.symm ⟨i,hi⟩)).val else x
  refine ⟨f,?_,?_,?_⟩
  · intro i hi j hj hij
    simp only [f,dif_pos (show i ∉ L from hi),dif_pos (show j ∉ L from hj)] at hij
    exact congrArg Subtype.val (e.symm.injective (hg (Subtype.ext hij)))
  · intro i hi
    simp only [f,dif_pos hi]
    exact (g _).property
  · intro i hi j hj h
    simp only [f,dif_pos hi,dif_pos hj]
    apply ge
    change T.Adj (e (e.symm ⟨i,hi⟩)).val (e (e.symm ⟨j,hj⟩)).val
    simpa only [Equiv.apply_symm_apply] using h

/-- The sole residual after the tournament step. A vertex-critical oriented
host, with no supported family even allowing an exceptional label, must
exhibit the simultaneous obstruction for EVERY leaf set and EVERY eligible A.
This is a necessary condition, not an assertion that these hosts exist. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    (∀ x y, D.Adj x y → ¬D.Adj y x) →
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    (∀ S : Set V, S ≠ Set.univ →
      ((fromRel D.Adj).induce S).chromaticNumber < ((2*k-2 : ℕ) : ℕ∞)) →
    (¬ ∃ (R : Fin (2*k-2) → Fin (2*k-2) → Prop) (p : Fin (2*k-2))
        (B : Fin (2*k-2) → Set V),
      (∀ i, ¬R i i) ∧ (∀ i j, i ≠ j → R i j ∨ R j i) ∧ (∀ i j, R i j → ¬R j i) ∧
      (∀ i, (B i).Nonempty) ∧ (∀ i j x, x ∈ B i → x ∈ B j → i = j) ∧
      (∀ i j, i ≠ j → i ≠ p → ∀ y ∈ B j, ∃ x ∈ B i,
        (R i j → D.Adj x y) ∧ (R j i → D.Adj y x))) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    (∀ L : Set (Fin k), L.Nonempty →
      (∀ z ∈ L, ∃ p ∉ L, ∀ u, (fromRel T.Adj).Adj z u ↔ u = p) →
      ∀ A : Set V, A.Nonempty →
      ((2*(k-L.ncard)-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber →
      ∃ z ∈ L, ∃ p ∉ L, (fromRel T.Adj).Adj z p ∧ ∃ x ∈ A,
        let X := {u | (T.Adj p z → T.Adj u p) ∧ (T.Adj z p → T.Adj p u)}
        let Y := {y | (T.Adj p z → D.Adj x y) ∧ (T.Adj z p → D.Adj y x)}
        (Y \ A).ncard < L.ncard ∧ Y.ncard + X.ncard + 2 ≤ k) →
    ContainsSubdigraph D T

/-- Select a single direction of each edge, deleting loops and resolving
digons by the fixed enumeration without changing the chromatic number. -/
theorem orientHost {V : Type} [Fintype V] (D : Digraph V) :
    ∃ E : Digraph V, (∀ x y, E.Adj x y → ¬E.Adj y x) ∧
      (∀ x y, E.Adj x y → D.Adj x y) ∧ fromRel E.Adj = fromRel D.Adj := by
  let a := Fintype.equivFin V
  let E : Digraph V := ⟨fun x y => D.Adj x y ∧ (D.Adj y x → a x < a y)⟩
  have sub (x y) (h : E.Adj x y) : D.Adj x y := h.1
  refine ⟨E,fun x y h g => (lt_asymm (h.2 g.1) (g.2 h.1)),sub,?_⟩
  apply SimpleGraph.ext
  funext x y
  apply propext
  rw [fromRel_adj,fromRel_adj]
  refine and_congr_right fun ne => ⟨Or.imp (sub _ _) (sub _ _),?_⟩
  rintro (h|h)
  · by_cases g : D.Adj y x
    · rcases lt_or_gt_of_ne (a.injective.ne ne) with l|l
      · exact .inl ⟨h,fun _ => l⟩
      · exact .inr ⟨g,fun _ => l⟩
    exact .inl ⟨h,fun b => (g b).elim⟩
  · by_cases g : D.Adj x y
    · rcases lt_or_gt_of_ne (a.injective.ne ne) with l|l
      · exact .inl ⟨g,fun _ => l⟩
      · exact .inr ⟨h,fun _ => l⟩
    exact .inr ⟨h,fun b => (g b).elim⟩

/-- A second induction, on the host order, enforces vertex-criticality. -/
theorem critical (hs : H1) (hr : H2) {k : ℕ} (hk : 2 ≤ k)
    (smaller : ∀ m < k, 2 ≤ m → ∀ (V : Type) [Fintype V] (D : Digraph V),
      ((2*m-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
      ∀ T : Digraph (Fin m), IsOrientedTree T → ContainsSubdigraph D T)
    (T : Digraph (Fin k)) (ht : IsOrientedTree T) (n : ℕ)
    (V : Type) [Fintype V] (D : Digraph V) (size : Fintype.card V = n)
    (o : ∀ x y, D.Adj x y → ¬D.Adj y x)
    (ch : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases c : ∀ S : Set V, S ≠ Set.univ →
        ((fromRel D.Adj).induce S).chromaticNumber < ((2*k-2 : ℕ) : ℕ∞)
    · by_contra none
      apply none
      refine hr k hk V D o ch c ?_ T ht ?_
      · rintro ⟨R,p,B,h0,h1,h2,ne,sep,step⟩
        exact none (viaBlocks hs hk D T ht R h0 h1 h2 p B ne sep step)
      intro L nl leaf A na hA
      obtain ⟨f,fi,fa,fe⟩ := placeCore smaller D T ht L nl leaf A na hA
      exact blocked D o T ht none L leaf A f fi fa fe
    push Not at c
    obtain ⟨S,prop,hS⟩ := c
    let E : Digraph ↥S := ⟨fun i j => D.Adj i.val j.val⟩
    have he : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
      change _ ≤ (fromRel (fun i j : ↥S => D.Adj i.val j.val)).chromaticNumber
      rwa [inducedShadow]
    have nt : Fintype.card ↥S < n := by
      have h := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr prop)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card, size, ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card] at h
    obtain ⟨f,fi,fe⟩ := ih _ nt ↥S E rfl (fun i j => o _ _) he
    exact ⟨fun i => (f i).val,fun {_ _} e => fi (Subtype.ext e),fe⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  intro hs hr k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk V inst D hD T hT
    obtain ⟨E,o,sub,shadow⟩ := orientHost D
    rw [← shadow] at hD
    obtain ⟨f,fi,fe⟩ := critical hs hr hk ih T hT _ V E rfl o hD
    exact ⟨f,fi,fun a b h => sub _ _ (fe a b h)⟩

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
