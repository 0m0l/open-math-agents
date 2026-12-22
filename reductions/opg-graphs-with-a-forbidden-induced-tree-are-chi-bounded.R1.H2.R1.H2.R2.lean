import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1

/-!
We work inside a vertex set S, so induction on the clique bound applies
directly to every open neighbourhood. A stable cover under a common root
controls the second layer, one colour of the first layer at a time.
With bounded two-balls the remaining question concerns a connected set
attached to just the last vertex of a long induced path. The path is
built here, losing at most one neighbourhood palette at each step.
-/

namespace OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1_H2_R2

open Finset SimpleGraph
open scoped Classical

variable {V W : Type} (G : SimpleGraph V)

private def Col (S : Finset V) (m : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ S, c x < m) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

private def Cap (S : Finset V) (k : ℕ) : Prop :=
  ∀ K : Finset V, K ⊆ S → G.IsClique (K : Set V) → K.card ≤ k

private noncomputable def nbr (S : Finset V) (x : V) := S.filter (G.Adj x)

private def Joined (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ D : Finset V, D.Nonempty → D ⊂ S →
    ∃ x ∈ S, x ∉ D ∧ ∃ y ∈ D, G.Adj x y

private def ChainOn (S : Finset V) (p : ℕ → V) (n : ℕ) : Prop :=
  (∀ i < n, p i ∈ S) ∧
  (∀ i < n, ∀ j < n, p i = p j → i = j) ∧
  (∀ i < n, ∀ j < n, G.Adj (p i) (p j) ↔ i + 1 = j ∨ j + 1 = i)

private def Attached (S D : Finset V) (p : ℕ → V) (n : ℕ) : Prop :=
  ChainOn G S p (n+1) ∧ D ⊆ S ∧ Joined G D ∧
  (∀ i ≤ n, p i ∉ D) ∧ (∃ y ∈ D, G.Adj (p n) y) ∧
  (∀ i < n, ∀ y ∈ D, ¬ G.Adj (p i) y)

private lemma restrictCol {S D : Finset V} {m : ℕ} (h : Col G S m) (sub : D ⊆ S) :
    Col G D m := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun x hx => hc x (sub hx), fun x hx y hy => hp x (sub hx) y (sub hy)⟩

private lemma combine {A B : Finset V} {m n : ℕ} (ha : Col G A m) (hb : Col G B n) :
    Col G (A ∪ B) (m+n) := by
  obtain ⟨a, ba, pa⟩ := ha
  obtain ⟨b, bb, pb⟩ := hb
  refine ⟨fun x => if x ∈ A then a x else m + b x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact (ba x ‹_›).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (bb x ((mem_union.mp hx).resolve_left ‹_›)) _
  · intro x hx y hy h
    dsimp only
    split <;> split
    · exact pa x ‹_› y ‹_› h
    · exact ne_of_lt ((ba x ‹_›).trans_le (Nat.le_add_right _ _))
    · exact ne_of_gt ((ba y ‹_›).trans_le (Nat.le_add_right _ _))
    · exact fun e => pb x ((mem_union.mp hx).resolve_left ‹_›) y
        ((mem_union.mp hy).resolve_left ‹_›) h (Nat.add_left_cancel e)

private lemma component (S : Finset V) (m : ℕ) (h : ¬ Col G S m) :
    ∃ D ⊆ S, Joined G D ∧ ¬ Col G D m := by
  let F := S.powerset.filter fun D => ¬ Col G D m
  obtain ⟨D, hd, least⟩ := exists_min_image F Finset.card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩⟩
  obtain ⟨hs, bad⟩ := mem_filter.mp hd
  have sub := mem_powerset.mp hs
  have smaller : ∀ A : Finset V, A ⊂ D → Col G A m := by
    intro A ha
    by_contra no
    exact (not_lt.mpr (least A (mem_filter.mpr
      ⟨mem_powerset.mpr (ha.1.trans sub), no⟩))) (card_lt_card ha)
  refine ⟨D, sub, ⟨?_, ?_⟩, bad⟩
  · by_contra! he
    apply bad
    exact ⟨fun _ => 0, by simp [he], by simp [he]⟩
  · intro A ne lt
    by_contra no
    obtain ⟨z, hz⟩ := ne
    have rem : D \ A ⊂ D := ⟨sdiff_subset, fun hh =>
      (mem_sdiff.mp (hh (lt.1 hz))).2 hz⟩
    obtain ⟨a, ba, pa⟩ := smaller A lt
    obtain ⟨b, bb, pb⟩ := smaller _ rem
    apply bad
    refine ⟨fun x => if x ∈ A then a x else b x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · exact ba x ‹_›
      · exact bb x (mem_sdiff.mpr ⟨hx, ‹_›⟩)
    · intro x hx y hy hxy
      dsimp only
      split <;> split
      · exact pa x ‹_› y ‹_› hxy
      · exact (no ⟨y, hy, ‹_›, x, ‹_›, hxy.symm⟩).elim
      · exact (no ⟨x, hx, ‹_›, y, ‹_›, hxy⟩).elim
      · exact pb x (mem_sdiff.mpr ⟨hx, ‹_›⟩) y (mem_sdiff.mpr ⟨hy, ‹_›⟩) hxy


private lemma enlarge {D : Finset V} {x y : V} (hd : Joined G D)
    (hy : y ∈ D) (e : G.Adj x y) : Joined G (insert x D) := by
  refine ⟨insert_nonempty _ _, ?_⟩
  intro A ne sub
  by_cases allD : D ⊆ A
  · exact ⟨x, mem_insert_self _ _, fun h => sub.2 (insert_subset h allD), y, allD hy, e⟩
  by_cases overlap : (A ∩ D).Nonempty
  · obtain ⟨u, hu, out, v, hv, a⟩ := hd.2 _ overlap
      ⟨inter_subset_right, fun h => allD (h.trans inter_subset_left)⟩
    exact ⟨u, mem_insert_of_mem hu, fun h => out (mem_inter.mpr ⟨h, hu⟩), v,
      (mem_inter.mp hv).1, a⟩
  · obtain ⟨z, hz⟩ := ne
    have eq := (mem_insert.mp (sub.1 hz)).resolve_right
      (fun h => overlap ⟨z, mem_inter.mpr ⟨hz, h⟩⟩)
    subst z
    exact ⟨y, mem_insert_of_mem hy, fun h => overlap ⟨y, mem_inter.mpr ⟨h, hy⟩⟩, x, hz, e.symm⟩

private lemma peel {S A : Finset V} {b m : ℕ} (conn : Joined G S)
    (hit : ∃ y ∈ S, y ∈ A) (cheap : Col G A b) (bad : ¬ Col G S (b+m)) :
    ∃ D ⊆ S \ A, Joined G D ∧ ¬ Col G D m ∧
      ∃ x ∈ S, x ∈ A ∧ ∃ y ∈ D, G.Adj x y := by
  have h : ¬ Col G (S \ A) m := by
    intro col
    apply bad
    refine restrictCol G (combine G cheap col) ?_
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun hn => mem_sdiff.mpr ⟨hx, hn⟩)
  obtain ⟨C, sub, good, no⟩ := component G _ _ h
  let F := (S \ A).powerset.filter fun D => Joined G D ∧ ¬ Col G D m
  obtain ⟨D, hd, maxD⟩ := exists_max_image F Finset.card
    ⟨C, mem_filter.mpr ⟨mem_powerset.mpr sub, good, no⟩⟩
  obtain ⟨hd', join, high⟩ := mem_filter.mp hd
  have ds := mem_powerset.mp hd'
  obtain ⟨z, hz, za⟩ := hit
  obtain ⟨x, xs, xd, y, yd, e⟩ := conn.2 D join.1
    ⟨ds.trans sdiff_subset, fun h' => (mem_sdiff.mp (ds (h' hz))).2 za⟩
  refine ⟨D, ds, join, high, x, xs, ?_, y, yd, e⟩
  by_contra out
  have le := maxD (insert x D) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mpr ⟨xs,out⟩) ds),
     enlarge G join yd e, fun c => high (restrictCol G c (subset_insert _ _))⟩)
  rw [card_insert_of_notMem xd] at le
  omega


/-- Extending the path costs one open neighbourhood. -/
private lemma grow {S : Finset V} {b : ℕ}
    (localCol : ∀ x ∈ S, Col G (nbr G S x) b) (n m : ℕ)
    (bad : ¬ Col G S (1 + n*b + m)) :
    ∃ D p, Attached G S D p n ∧ ¬ Col G D m := by
  induction n generalizing m with
  | zero =>
    rw [zero_mul, add_zero] at bad
    obtain ⟨C, cs, join, no⟩ := component G _ _ bad
    obtain ⟨v, hv⟩ := join.1
    have one : Col G {v} 1 := by
      refine ⟨fun _ => 0, by simp, ?_⟩
      simp
    obtain ⟨D, sub, conn, high, x, hx, xa, contact⟩ :=
      peel G join ⟨v,hv,mem_singleton_self v⟩ one no
    refine ⟨D, fun _ => x, ⟨?_, (sub.trans sdiff_subset).trans cs, conn,
      fun _ _ h => (mem_sdiff.mp (sub h)).2 xa, contact, by simp⟩, high⟩
    exact ⟨fun _ _ => cs hx, fun _ _ _ _ _ => by omega, by simp⟩
  | succ n ih =>
    rw [show 1 + (n+1)*b + m = 1 + n*b + (b+m) by rw [Nat.succ_mul]; omega] at bad
    obtain ⟨C,p,⟨⟨inside,inj,edges⟩,cs,conn,out,⟨v,hv,ev⟩,avoid⟩,no⟩ := ih (b+m) bad
    have near : v ∈ nbr G S (p n) := mem_filter.mpr ⟨cs hv,ev⟩
    obtain ⟨D,sub,join,high,x,hx,xa,contact⟩ :=
      peel G conn ⟨v,hv,near⟩ (localCol _ (inside n (by omega))) no
    have dc : D ⊆ C := sub.trans sdiff_subset
    have edge (i : ℕ) (hi : i ≤ n) : G.Adj (p i) x ↔ i = n := by
      constructor
      · intro e
        by_contra ne
        exact avoid i (by omega) x hx e
      · rintro rfl
        exact (mem_filter.mp xa).2
    let q := fun i : ℕ => if i ≤ n then p i else x
    have last : q (n+1) = x := if_neg (by omega)
    refine ⟨D, q, ⟨⟨?_,?_,?_⟩, dc.trans cs, join, ?_, last.symm ▸ contact, ?_⟩, high⟩
    · intro i hi
      unfold q
      split
      · exact inside i (by omega)
      · exact cs hx
    · intro i hi j hj eq
      unfold q at eq
      split at eq <;> split at eq
      · exact inj i (by omega) j (by omega) eq
      · exact (out i ‹_› (eq.symm ▸ hx)).elim
      · exact (out j ‹_› (eq ▸ hx)).elim
      · omega
    · intro i hi j hj
      unfold q
      split <;> split
      · exact edges i (by omega) j (by omega)
      · rw [edge i (by omega)]
        omega
      · rw [adj_comm, edge j (by omega)]
        omega
      · exact iff_of_false (G.loopless.irrefl _) (by omega)
    · intro i hi h
      unfold q at h
      split at h
      · exact out i ‹_› (dc h)
      · exact (mem_sdiff.mp (sub h)).2 xa
    · intro i hi y hy
      have le : i ≤ n := by omega
      rw [show q i = p i from if_pos le]
      rcases le.eq_or_lt with rfl | lt
      · exact fun e => (mem_sdiff.mp (sub hy)).2 (mem_filter.mpr ⟨cs (dc hy), e⟩)
      · exact avoid i lt y (dc hy)


/-- Vertices in the second layer reached through A. -/
private noncomputable def layer (S : Finset V) (x : V) (A : Finset V) :=
  S.filter fun y => y ≠ x ∧ ¬ G.Adj x y ∧ ∃ z ∈ A, G.Adj z y

private noncomputable def ballTwo (S : Finset V) (x : V) :=
  ({x} ∪ nbr G S x) ∪ layer G S x (nbr G S x)

private lemma ballBound {S : Finset V} {x : V} {b a : ℕ}
    (first : Col G (nbr G S x) b)
    (stable : ∀ A ⊆ nbr G S x, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
      Col G (layer G S x A) a) :
    Col G (ballTwo G S x) (1+b+b*a) := by
  have one : Col G {x} 1 := ⟨fun _ => 0, by simp, by simp⟩
  apply combine G (combine G one first)
  obtain ⟨c, bound, proper⟩ := first
  let N := nbr G S x
  let U := fun i => N.filter fun v => c v < i
  have step (i : ℕ) : Col G (layer G S x (U i)) (i*a) := by
    induction i with
    | zero =>
      have empty : layer G S x (U 0) = ∅ := by simp [layer,U]
      exact ⟨fun _ => 0, by simp [empty], by simp [empty]⟩
    | succ i ih =>
      let A := N.filter fun v => c v = i
      have flat : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
        intro u hu v hv e
        obtain ⟨hu', eu⟩ := mem_filter.mp hu
        obtain ⟨hv', ev⟩ := mem_filter.mp hv
        exact proper u hu' v hv' e (eu.trans ev.symm)
      rw [Nat.succ_mul]
      refine restrictCol G (combine G ih (stable A (filter_subset _ _) flat)) ?_
      intro y hy
      obtain ⟨ys, ne, far, z, hz, e⟩ := mem_filter.mp hy
      obtain ⟨zn, lt⟩ := mem_filter.mp hz
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq | small
      · exact mem_union_right _ (mem_filter.mpr
          ⟨ys, ne, far, z, mem_filter.mpr ⟨zn,eq⟩, e⟩)
      · exact mem_union_left _ (mem_filter.mpr
          ⟨ys, ne, far, z, mem_filter.mpr ⟨zn,small⟩, e⟩)
  have allN : U b = N := filter_true_of_mem bound
  have doneStep := step b
  rw [allN] at doneStep
  exact doneStep


private def LinearTree [Fintype W] (T : SimpleGraph W) : Prop :=
  ∃ e : W ≃ Fin (Fintype.card W), ∀ u v,
    T.Adj u v ↔ (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val

private def Branching [Fintype W] (T : SimpleGraph W) : Prop :=
  T.IsTree ∧ 5 ≤ Fintype.card W ∧
  ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) ∧
  ¬ (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) ∧
  ¬ LinearTree T

/-- Bound the second layer reached through a stable set of neighbours. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W),
    (T.IsTree ∧ 5 ≤ Fintype.card W ∧
     ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) ∧
     ¬ (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) ∧
     ¬ (∃ e : W ≃ Fin (Fintype.card W), ∀ u v,
       T.Adj u v ↔ (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val)) →
  ∀ k b : ℕ, ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ T.IsIndContained G → ∀ S : Finset V,
    (∀ K : Finset V, K ⊆ S → G.IsClique (K : Set V) → K.card ≤ k) →
    let C (A : Finset V) (r : ℕ) := ∃ c : V → ℕ, (∀ x ∈ A, c x < r) ∧
      ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → c x ≠ c y
    let N (x : V) := S.filter (G.Adj x)
    let L (x : V) (A : Finset V) :=
      S.filter fun y => y ≠ x ∧ ¬ G.Adj x y ∧ ∃ z ∈ A, G.Adj z y
    (∀ x ∈ S, C (N x) b) →
    ∀ x ∈ S, ∀ A ⊆ N x, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → C (L x A) m

/-- With bounded two-balls, control a connected set touching just
the last vertex of a path on |T|+1 vertices. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W),
    (T.IsTree ∧ 5 ≤ Fintype.card W ∧
     ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) ∧
     ¬ (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) ∧
     ¬ (∃ e : W ≃ Fin (Fintype.card W), ∀ u v,
       T.Adj u v ↔ (e u).val + 1 = (e v).val ∨ (e v).val + 1 = (e u).val)) →
  ∀ k b : ℕ, ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ T.IsIndContained G → ∀ S : Finset V,
    (∀ K : Finset V, K ⊆ S → G.IsClique (K : Set V) → K.card ≤ k) →
    let C (A : Finset V) (r : ℕ) := ∃ c : V → ℕ, (∀ x ∈ A, c x < r) ∧
      ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → c x ≠ c y
    let N (x : V) := S.filter (G.Adj x)
    let L (x : V) (A : Finset V) :=
      S.filter fun y => y ≠ x ∧ ¬ G.Adj x y ∧ ∃ z ∈ A, G.Adj z y
    (∀ x ∈ S, C (({x} ∪ N x) ∪ L x (N x)) b) →
    let n := Fintype.card W
    ∀ (D : Finset V) (p : ℕ → V),
      (((∀ i < n+1, p i ∈ S) ∧
        (∀ i < n+1, ∀ j < n+1, p i = p j → i = j) ∧
        (∀ i < n+1, ∀ j < n+1, G.Adj (p i) (p j) ↔ i+1 = j ∨ j+1 = i)) ∧
       D ⊆ S ∧ (D.Nonempty ∧ ∀ A : Finset V, A.Nonempty → A ⊂ D →
         ∃ x ∈ D, x ∉ A ∧ ∃ y ∈ A, G.Adj x y) ∧
       (∀ i ≤ n, p i ∉ D) ∧ (∃ y ∈ D, G.Adj (p n) y) ∧
       (∀ i < n, ∀ y ∈ D, ¬ G.Adj (p i) y)) → C D m

lemma embedLinear [Fintype W] {T : SimpleGraph W} (lin : LinearTree T)
    {S : Finset V} {p : ℕ → V} (path : ChainOn G S p (Fintype.card W + 1)) :
    T.IsIndContained G := by
  obtain ⟨e, he⟩ := lin
  have lt (w : W) : (e w).val < Fintype.card W + 1 := Nat.lt_succ_of_lt (e w).isLt
  refine ⟨⟨fun w => p (e w).val, ?_⟩, ?_⟩
  · intro u v h
    exact e.injective (Fin.ext (path.2.1 _ (lt u) _ (lt v) h))
  · intro u v
    exact (path.2.2 _ (lt u) _ (lt v)).trans (he u v).symm

private lemma neighbourCap {S : Finset V} {k : ℕ} (cap : Cap G S (k+1))
    {x : V} (hx : x ∈ S) : Cap G (nbr G S x) k := by
  intro K sub cl
  have out : x ∉ K := fun h => G.loopless.irrefl _ (mem_filter.mp (sub h)).2
  have clique : G.IsClique (insert x K : Finset V) := by
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl | h <;> rcases mem_insert.mp hv with rfl | h'
    · exact (ne rfl).elim
    · exact (mem_filter.mp (sub h')).2
    · exact (mem_filter.mp (sub h)).2.symm
    · exact cl h h' ne
  have le := cap _ (insert_subset hx (sub.trans (filter_subset _ _))) clique
  rw [card_insert_of_notMem out] at le
  omega

private lemma bound (h1 : H1) (h2 : H2) [Fintype W] (T : SimpleGraph W)
    (tree : T.IsTree) (size : 5 ≤ Fintype.card W)
    (ns : ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w))
    (nd : ¬ (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w))
    (k : ℕ) :
    ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → ∀ S : Finset V, Cap G S k → Col G S m := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro V _ G _ S cap
    have empty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have one := cap {x} (singleton_subset_iff.mpr hx) (by simp)
      simp at one
    exact ⟨fun _ => 0, by simp [empty], by simp [empty]⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases lin : LinearTree T
    · refine ⟨1 + Fintype.card W * b + 0, ?_⟩
      intro V inst G free S cap
      have near := fun x (hx : x ∈ S) => hb V G free _ (neighbourCap G cap hx)
      by_contra bad
      obtain ⟨D, p, att, -⟩ := grow G near (Fintype.card W) 0 bad
      exact free (embedLinear G lin att.1)
    · have br : Branching T := ⟨tree,size,ns,nd,lin⟩
      obtain ⟨a, ha⟩ := h1 W T br (k+1) b
      obtain ⟨m, hm⟩ := h2 W T br (k+1) (1+b+b*a)
      refine ⟨1 + Fintype.card W * b + m, ?_⟩
      intro V inst G free S cap
      have near := fun x (hx : x ∈ S) => hb V G free _ (neighbourCap G cap hx)
      have balls := fun x (hx : x ∈ S) =>
        ballBound G (near x hx) (ha V G free S cap near x hx)
      by_contra bad
      obtain ⟨D, p, att, high⟩ := grow G near (Fintype.card W) m bad
      exact high (hm V G free S cap balls D p att)

theorem main : H1 → H2 →
    OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1.H2 := by
  intro h1 h2 W inst T tree size ns nd
  choose f hf using bound h1 h2 T tree size ns nd
  refine ⟨f, ?_⟩
  intro V _ G free
  have cap : Cap G univ G.cliqueNum := fun _ _ cl => cl.card_le_cliqueNum
  obtain ⟨c,hc,hp⟩ := hf _ V G free univ cap
  apply chromaticNumber_le_iff_colorable.mpr
  exact ⟨Coloring.mk (fun v => ⟨c v,hc v (mem_univ _)⟩)
    fun {u v} h eq => hp u (mem_univ _) v (mem_univ _) h (congrArg Fin.val eq)⟩

end OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1_H2_R2

