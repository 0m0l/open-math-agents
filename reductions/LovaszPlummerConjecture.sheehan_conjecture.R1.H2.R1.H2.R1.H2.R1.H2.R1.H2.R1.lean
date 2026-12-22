import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Alternating visits to distinct chord components give two crossing chord
edges, by applying an interval cut to a path in each component.

A two-edge reversal or one of the four genuine three-edge exchanges
constructs a second Hamiltonian cycle. The remaining hypotheses concern
even and odd orders with crossing chord edges and no such exchange.
The support-permutation argument starts from the merged three-by-three
splice proof for the other hypothesis of the parent reduction.
-/

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph LovaszPlummerConjecture
open scoped Classical

private theorem splice_hamiltonian {V : Type} {G : SimpleGraph V} {v w : V}
    {p : G.Walk v v} {q : G.Walk w w} (hp : LovaszPlummerConjecture.IsHamiltonianCycle G p)
    (perm : q.support.tail.Perm p.support.tail) (hq : ¬ q.Nil) :
    LovaszPlummerConjecture.IsHamiltonianCycle G q := by
  have law : 3 ≤ q.length := by
    have h := perm.length_eq
    rw [List.length_tail, List.length_tail, Walk.length_support, Walk.length_support] at h
    have hp3 := hp.1.three_le_length
    omega
  refine ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, law⟩, ?_⟩
  · rw [Walk.isPath_def, q.support_tail_of_not_nil hq]
    exact perm.nodup_iff.mpr hp.1.support_nodup
  · intro x
    apply (q.mem_support_iff).mpr
    right
    apply perm.mem_iff.mpr
    rcases (p.mem_support_iff).mp (hp.2 x) with rfl | hx
    · rw [← p.support_tail_of_not_nil hp.1.not_nil]
      exact p.tail.end_mem_support
    · exact hx

private theorem path_crosses {V : Type} {K : SimpleGraph V} {s t : V}
    (P : V → Prop) (path : K.Reachable s t) (hs : P s) (ht : ¬ P t) :
    ∃ x y, K.Adj x y ∧ P x ∧ ¬ P y ∧ K.Reachable s x := by
  classical
  obtain ⟨p⟩ := path
  induction p with
  | nil => exact (ht hs).elim
  | @cons a b c hab path ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hxy, hx, hy, hr⟩ := ih hb ht
      exact ⟨x, y, hxy, hx, hy, hab.reachable.trans hr⟩
    · exact ⟨a, b, hab, hs, hb, SimpleGraph.Reachable.refl _⟩

private theorem cross_with_edge {V : Type} {K : SimpleGraph V} {n : ℕ}
    (e : Fin n ≃ V) {l r p q : Fin n} (hl : l < p) (hr : p < r)
    (hq : ¬ (l < q ∧ q < r)) (hsegment : K.Adj (e l) (e r))
    (hpath : K.Reachable (e p) (e q)) (hdistinct : ¬ K.Reachable (e l) (e p)) :
    ∃ a b u w : Fin n, a < b ∧ b < u ∧ u < w ∧
      K.Adj (e a) (e u) ∧ K.Adj (e b) (e w) ∧ ¬ K.Reachable (e a) (e b) := by
  let inside (x : V) := l < e.symm x ∧ e.symm x < r
  have hp' : inside (e p) := by simpa [inside] using And.intro hl hr
  have hq' : ¬ inside (e q) := by simpa [inside] using hq
  obtain ⟨x, y, hxy, hx, hy, hpx⟩ := path_crosses inside hpath hp' hq'
  let a := e.symm x
  let b := e.symm y
  have ea : e a = x := e.apply_symm_apply _
  have eb : e b = y := e.apply_symm_apply _
  have ha : l < a ∧ a < r := hx
  have hb : ¬ (l < b ∧ b < r) := hy
  have hab : K.Adj (e a) (e b) := by simpa only [ea, eb] using hxy
  have hpa : K.Reachable (e p) (e a) := by simpa only [ea] using hpx
  have hpb := hpa.trans hab.reachable
  have hba : ¬ K.Reachable (e b) (e l) :=
    fun h => hdistinct (h.symm.trans hpb.symm)
  have hla : ¬ K.Reachable (e l) (e a) :=
    fun h => hdistinct (h.trans hpa.symm)
  have hbl : b ≠ l := by
    intro h
    exact hba (by rw [h])
  have hbr : b ≠ r := by
    intro h
    exact hba (by rw [h]; exact hsegment.symm.reachable)
  by_cases side : b < l
  · exact ⟨b, l, a, r, side, ha.1, ha.2, hab.symm, hsegment, hba⟩
  · have rb : r < b := by omega
    exact ⟨l, a, r, b, ha.1, ha.2, rb, hsegment, hab, hla⟩

private theorem crossing_chords {V : Type} {K : SimpleGraph V} {n : ℕ}
    (e : Fin n ≃ V) {a b u w : Fin n} (hab : a < b) (hbu : b < u) (huw : u < w)
    (hau : K.Reachable (e a) (e u)) (hbw : K.Reachable (e b) (e w))
    (hsep : ¬ K.Reachable (e a) (e b)) :
    ∃ a b u w : Fin n, a < b ∧ b < u ∧ u < w ∧
      K.Adj (e a) (e u) ∧ K.Adj (e b) (e w) ∧ ¬ K.Reachable (e a) (e b) := by
  let inside (x : V) := b < e.symm x ∧ e.symm x < w
  have hu' : inside (e u) := by simpa [inside] using And.intro hbu huw
  have ha' : ¬ inside (e a) := by simpa [inside] using
    (fun h : b < a ∧ a < w => (not_lt_of_ge hab.le) h.1)
  obtain ⟨x, y, hxy, hx, hy, hux⟩ := path_crosses inside hau.symm hu' ha'
  let l := e.symm x
  let r := e.symm y
  have el : e l = x := e.apply_symm_apply _
  have er : e r = y := e.apply_symm_apply _
  have hl : b < l ∧ l < w := hx
  have hr : ¬ (b < r ∧ r < w) := hy
  have hseg : K.Adj (e l) (e r) := by simpa only [el, er] using hxy
  have hal : K.Reachable (e a) (e l) := hau.trans (by simpa only [el] using hux)
  have har := hal.trans hseg.reachable
  have hrb : r ≠ b := by
    intro h
    exact hsep (by simpa only [h] using har)
  have hrw : r ≠ w := by
    intro h
    exact hsep (har.trans (by simpa only [h] using hbw.symm))
  by_cases left : r < b
  · exact cross_with_edge e left hl.1 (by omega) hseg.symm hbw (fun h => hsep (har.trans h))
  · have right : w < r := by omega
    exact cross_with_edge e hl.2 right (by omega) hseg hbw.symm
      (fun h => hsep (hal.trans (h.trans hbw.symm)))

private def doubleExchange {V : Type} {G : SimpleGraph V} {v : V} (p : G.Walk v v) : Prop :=
  ∃ (a b c d : V) (ab : G.Adj a b) (cd : G.Adj c d) (P : G.Walk b c) (Q : G.Walk d a),
    (Walk.cons ab (P.append (.cons cd Q))).darts.Perm p.darts ∧
      G.Adj a c ∧ G.Adj b d ∧ s(a,c) ∉ p.edges

private def tripleExchange {V : Type} {G : SimpleGraph V} {v : V} (p : G.Walk v v) : Prop :=
  ∃ (a b c d e f : V) (ab : G.Adj a b) (cd : G.Adj c d) (ef : G.Adj e f)
    (P : G.Walk b c) (Q : G.Walk d e) (R : G.Walk f a),
    (Walk.cons ab (P.append (.cons cd (Q.append (.cons ef R))))).darts.Perm p.darts ∧
    ((G.Adj a c ∧ G.Adj b e ∧ G.Adj d f ∧ s(a,c) ∉ p.edges) ∨
      (G.Adj a d ∧ G.Adj e b ∧ G.Adj c f ∧ s(a,d) ∉ p.edges) ∨
      (G.Adj a d ∧ G.Adj e c ∧ G.Adj b f ∧ s(a,d) ∉ p.edges) ∨
      (G.Adj a e ∧ G.Adj d b ∧ G.Adj c f ∧ s(a,e) ∉ p.edges))

private theorem finish_splice {V : Type} [DecidableEq V] {G : SimpleGraph V} {v w : V}
    {p : G.Walk v v} {q : G.Walk w w} (hp : IsHamiltonianCycle G p)
    (perm : q.support.tail.Perm p.support.tail) (hq : ¬ q.Nil)
    {f : Sym2 V} (new : f ∈ q.edges) (old : f ∉ p.edges) :
    ∃ (z : V) (d : G.Walk z z), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ p.edges.toFinset := by
  refine ⟨w, q, splice_hamiltonian hp perm hq, ?_⟩
  intro same
  have added : f ∈ q.edges.toFinset := List.mem_toFinset.mpr new
  rw [same] at added
  exact old (List.mem_toFinset.mp added)

private theorem of_double_exchange {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : IsHamiltonianCycle G p) (h : doubleExchange p) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ p.edges.toFinset := by
  obtain ⟨a, b, c, d, ab, cd, P, Q, hperm, ac, bd, hnew⟩ := h
  let old := Walk.cons ab (P.append (.cons cd Q))
  have permOld : old.support.tail.Perm p.support.tail := by
    simpa only [Walk.map_snd_darts] using hperm.map (fun e : G.Dart => e.snd)
  let new := Walk.cons ac (P.reverse.append (.cons bd Q))
  apply finish_splice (q := new) hp _ (by simp [new]) _ hnew
  · apply List.Perm.trans _ permOld
    simpa only [new, old, Walk.support_cons, List.tail_cons, Walk.support_append,
      Walk.support_reverse] using (List.reverse_perm P.support).append_right Q.support
  · simp [new]

private theorem of_triple_exchange {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : IsHamiltonianCycle G p) (h : tripleExchange p) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ p.edges.toFinset := by
  obtain ⟨a, b, c, d, e, f, ab, cd, ef, P, Q, R, hperm, hpat⟩ := h
  let old := Walk.cons ab (P.append (.cons cd (Q.append (.cons ef R))))
  have permOld : old.support.tail.Perm p.support.tail := by
    simpa only [Walk.map_snd_darts] using hperm.map (fun e : G.Dart => e.snd)
  rcases hpat with ⟨ac, be, df, hnew⟩ | ⟨ad, eb, cf, hnew⟩ |
      ⟨ad, ec, bf, hnew⟩ | ⟨ae, db, cf, hnew⟩
  · let new := Walk.cons ac (P.reverse.append (.cons be (Q.reverse.append (.cons df R))))
    apply finish_splice (q := new) hp _ (by simp [new]) _ hnew
    · apply List.Perm.trans _ permOld
      simpa only [new, old, Walk.support_cons, List.tail_cons, Walk.support_append,
        Walk.support_reverse, ← List.append_assoc] using
        ((List.reverse_perm P.support).append (List.reverse_perm Q.support)).append_right R.support
    · simp [new]
  · let new := Walk.cons ad (Q.append (.cons eb (P.append (.cons cf R))))
    apply finish_splice (q := new) hp _ (by simp [new]) _ hnew
    · apply List.Perm.trans _ permOld
      simpa only [new, old, Walk.support_cons, List.tail_cons, Walk.support_append,
        Walk.support_reverse, ← List.append_assoc] using
        (List.perm_append_comm : (Q.support ++ P.support).Perm _).append_right R.support
    · simp [new]
  · let new := Walk.cons ad (Q.append (.cons ec (P.reverse.append (.cons bf R))))
    apply finish_splice (q := new) hp _ (by simp [new]) _ hnew
    · apply List.Perm.trans _ permOld
      simpa only [new, old, Walk.support_cons, List.tail_cons, Walk.support_append,
        Walk.support_reverse, ← List.append_assoc] using
        (((List.reverse_perm P.support).append_left Q.support).trans (List.perm_append_comm : (Q.support ++ P.support).Perm _)).append_right R.support
    · simp [new]
  · let new := Walk.cons ae (Q.reverse.append (.cons db (P.append (.cons cf R))))
    apply finish_splice (q := new) hp _ (by simp [new]) _ hnew
    · apply List.Perm.trans _ permOld
      simpa only [new, old, Walk.support_cons, List.tail_cons, Walk.support_append,
        Walk.support_reverse, ← List.append_assoc] using
        (((List.reverse_perm Q.support).append_right P.support).trans (List.perm_append_comm : (Q.support ++ P.support).Perm _)).append_right R.support
    · simp [new]

/-- Even-order case with crossing chords and no short exchange. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_four : ∀ u, G.degree u=4) (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (e : Fin n ≃ V),
    (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y)=s(e i,e (i+1))) →
    ∀ i j : Fin n, G.Adj (e i) (e j) → ¬G.Adj (e (i+2)) (e (j+2)) →
    (∀ (q : (G\c.toSubgraph.spanningCoe).ConnectedComponent) (lo hi : Fin n),lo≤hi →
      ¬∀ s : Fin n,e s∈q.supp ↔ lo ≤ s ∧ s≤hi) →
    (∃ a b u w : Fin n,a<b ∧ b<u ∧ u<w ∧
      (G\c.toSubgraph.spanningCoe).Adj (e a) (e u) ∧
      (G\c.toSubgraph.spanningCoe).Adj (e b) (e w) ∧
      ¬(G\c.toSubgraph.spanningCoe).Reachable (e a) (e b)) →
    (¬∃ l r : Fin 3 ↪ V,∀ i j,G.Adj (l i) (r j)) →
    ¬ doubleExchange c → ¬ tripleExchange c → Even n →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset

/-- Odd-order case with crossing chords and no short exchange. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_four : ∀ u, G.degree u=4) (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (e : Fin n ≃ V),
    (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y)=s(e i,e (i+1))) →
    ∀ i j : Fin n, G.Adj (e i) (e j) → ¬G.Adj (e (i+2)) (e (j+2)) →
    (∀ (q : (G\c.toSubgraph.spanningCoe).ConnectedComponent) (lo hi : Fin n),lo≤hi →
      ¬∀ s : Fin n,e s∈q.supp ↔ lo ≤ s ∧ s≤hi) →
    (∃ a b u w : Fin n,a<b ∧ b<u ∧ u<w ∧
      (G\c.toSubgraph.spanningCoe).Adj (e a) (e u) ∧
      (G\c.toSubgraph.spanningCoe).Adj (e b) (e w) ∧
      ¬(G\c.toSubgraph.spanningCoe).Reachable (e a) (e b)) →
    (¬∃ l r : Fin 3 ↪ V,∀ i j,G.Adj (l i) (r j)) →
    ¬ doubleExchange c → ¬ tripleExchange c → Odd n →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ _ G _ four v c hc unmatched undominated n _ hn e rim i j chord absent
    unbroken interlaced free
  by_cases hdouble : doubleExchange c
  · exact of_double_exchange hc hdouble
  by_cases htriple : tripleExchange c
  · exact of_triple_exchange hc htriple
  obtain ⟨a, b, u, w, hab, hbu, huw, hau, hbw, hdiff⟩ := interlaced
  have crossing := crossing_chords e hab hbu huw hau hbw hdiff
  rcases Nat.even_or_odd n with he | ho
  · exact h1 G four v c hc unmatched undominated n hn e rim i j chord absent unbroken
      crossing free hdouble htriple he
  · exact h2 G four v c hc unmatched undominated n hn e rim i j chord absent unbroken
      crossing free hdouble htriple ho

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
