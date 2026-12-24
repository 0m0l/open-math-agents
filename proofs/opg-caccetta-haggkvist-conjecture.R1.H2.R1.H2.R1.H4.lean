import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
import Mathlib.Tactic.Sat.FromLRAT

/-!
# The fixed-outdegree-six Caccetta–Häggkvist bound

For a nonempty finite loopless digraph of minimum outdegree six, the cycle bound is
the ceiling of the order divided by six. The exported OMA step is the specified
strong regular case. The final comparison recovers the minimum-outdegree statement.

The prior computer-assisted fixed-six proof and its order-by-order analysis are at
https://github.com/joshp123/solve-a-maths-problem-dont-care-which-make-no-mistakes/blob/ec9fc66e5f3b59ea961e5045bca3b8698613489d/paper/manuscript.md .
We use the public OMA reductions, the ball and shortest-cycle lemmas credited to
Patrick Hompe and Carter Leffen, and the degree-five proof contributed by
@AlexZander-666 in https://github.com/lefttosolve2/open-math-agents/pull/183218 .
The order-18 refutation below is checked in Lean. The remaining endpoint proofs
count reachable vertices and arcs in the original digraph.
-/

section
-- Ball and layer lemmas adapted from the merged degree-deficit reduction by
-- @patrickhompe. Shortest-cycle arguments use the merged OMA.CHChord reduction.
-- Source files: reductions/opg-caccetta-haggkvist-conjecture.R1.H2.R1.H2.R1.lean
-- and reductions/opg-caccetta-haggkvist-conjecture.R1.H2.R1.lean. Apache-2.0.

-- Degree-five proof by @AlexZander-666 (OMA PR 183218, blob c215540d).
namespace OMA.SixInputs
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
noncomputable section

def Free {V : Type} (G : Digraph V) (K : ℕ) := ¬∃ l, l ≤ K ∧ HasDirectedCycleOfLength G l

theorem free_hom {V W : Type} {G : Digraph V} {Q : Digraph W}
    (p : V → W) (edges : ∀ x y, G.Adj x y → Q.Adj (p x) (p y)) (hl : ∀ x, ¬Q.Adj x x)
    {K : ℕ} (hn : Free Q K) : Free G K := by
  rintro ⟨t,ht,ht2,c,_,step⟩
  have tn : 0 < t := by omega
  let : NeZero t := ⟨by omega⟩
  let ix (a : ℕ) : Fin t := ⟨a % t,Nat.mod_lt _ tn⟩
  have suc (a : ℕ) : ix (a+1) = finRotate t (ix a) := by
    apply Fin.ext
    simp [ix,finRotate_apply,Fin.val_add,Nat.add_mod]
  let f (a : ℕ) := p (c (ix a))
  have close : f t = f 0 := by simp [f,ix]
  have steps (a : ℕ) (_ : a < t) : Q.Adj (f a) (f (a+1)) := by
    dsimp only [f]
    rw [suc]
    exact edges _ _ (step _)
  obtain ⟨l,ll,hc⟩ := cycle_of_closed_walk Q hl t f tn close steps
  exact hn ⟨l,ll.trans ht,hc⟩

def deficit {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) :=
  ∑ x, (r - outdegree G x)


def nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ A ∧ ∃ x ∈ A, G.Adj x y)

def ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) : Finset V := Nat.rec {v} (fun _ B => B ∪ nextLayer G B) k

def layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => {v}
  | k + 1 => nextLayer G (ball G v k)

theorem mem_nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Finset V) (y : V) :
    y ∈ nextLayer G A ↔ y ∉ A ∧ ∃ x ∈ A, G.Adj x y := by
  simp [nextLayer]

theorem disjoint_ball_layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) :
    Disjoint (ball G v k) (layer G v (k + 1)) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hyB hyL
  exact ((mem_nextLayer G (ball G v k) y).mp hyL).1 hyB

theorem card_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) :
    (ball G v (k + 1)).card = (ball G v k).card + (layer G v (k + 1)).card := by
  change (ball G v k ∪ layer G v (k + 1)).card = _
  exact Finset.card_union_of_disjoint (disjoint_ball_layer G v k)

theorem ball_mono {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : Monotone (ball G v) := by
  apply monotone_nat_of_le_succ
  intro k
  exact Finset.subset_union_left

theorem self_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) : v ∈ ball G v k :=
  ball_mono G v (Nat.zero_le k) (Finset.mem_singleton_self v)

theorem adj_mem_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) {x y : V} (hx : x ∈ ball G v k) (hxy : G.Adj x y) :
    y ∈ ball G v (k + 1) := by
  classical
  apply Classical.byCases (p := y ∈ ball G v k)
  · intro hy
    exact Finset.mem_union_left _ hy
  · intro hy
    exact Finset.mem_union_right _ ((mem_nextLayer G (ball G v k) y).mpr ⟨hy, x, hx, hxy⟩)

theorem walk_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) {x : V} (hx : x ∈ ball G v k) :
    ∃ m ≤ k, ∃ f : ℕ → V, f 0 = v ∧ f m = x ∧ ∀ i < m, G.Adj (f i) (f (i + 1)) := by
  induction k generalizing x with
  | zero =>
    have hxv : x = v := Finset.mem_singleton.mp hx
    exact ⟨0, le_rfl, fun _ => v, rfl, hxv.symm, by simp⟩
  | succ k ih =>
    rcases Finset.mem_union.mp hx with hxB | hxL
    · obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hxB
      exact ⟨m, by omega, f, h0, hm', hstep⟩
    · obtain ⟨_, y, hyB, hyx⟩ := (mem_nextLayer G (ball G v k) x).mp hxL
      obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hyB
      let g : ℕ → V := fun i => if i = m + 1 then x else f i
      refine ⟨m + 1, by omega, g, ?_, ?_, ?_⟩
      · simp [g, h0]
      · simp [g]
      · intro i hi
        by_cases him : i = m
        · subst i
          simpa [g, hm'] using hyx
        · have hi1 : i ≠ m + 1 := by omega
          simpa [g, him, hi1] using hstep i (by omega)

theorem not_adj_root_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) {K : ℕ}
    (hno : ¬ ∃ l ≤ K, HasDirectedCycleOfLength G l)
    (v : V) {j : ℕ} (hj : j + 1 ≤ K) {x : V} (hx : x ∈ ball G v j) :
    ¬ G.Adj x v := by
  intro hxv
  obtain ⟨m, hm, f, h0, hm', hstep⟩ := walk_of_mem_ball G v j hx
  let g : ℕ → V := fun i => if i = m + 1 then v else f i
  have hg0 : g 0 = v := by simp [g, h0]
  have hgm : g (m + 1) = g 0 := by simp [g, hg0]
  have hgstep : ∀ i < m + 1, G.Adj (g i) (g (i + 1)) := by
    intro i hi
    by_cases him : i = m
    · subst i
      simpa [g, hm'] using hxv
    · have hi1 : i ≠ m + 1 := by omega
      simpa [g, him, hi1] using hstep i (by omega)
  obtain ⟨l, hl, hcyc⟩ := cycle_of_closed_walk G hloop (m + 1) g (by omega) hgm hgstep
  exact hno ⟨l, by omega, hcyc⟩

theorem layer_one_eq_outNeighbors {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) (v : V) :
    layer G v 1 = Finset.univ.filter (G.Adj v) := by
  ext y
  simp only [layer, mem_nextLayer, ball, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, x, rfl, hxy⟩
    exact hxy
  · intro hvy
    exact ⟨fun h => hloop v (h ▸ hvy), v, rfl, hvy⟩

theorem outdegree_induced_eq_of_subset {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (S : Finset V) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S) :
    @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x =
      outdegree G x.1 := by
  unfold outdegree
  apply Finset.card_bij (fun y _ => y.1)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    exact ⟨⟨y, hx y hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

theorem outdegree_le_induced_add_outside {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (S E : Finset V) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S ∨ y ∈ E) :
    outdegree G x.1 ≤
      @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x +
        E.card := by
  let D : Digraph S := ⟨fun a b => G.Adj a.1 b.1⟩
  let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
  let e : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Finset.univ.filter (G.Adj x.1) ⊆
      (Finset.univ.filter (D.Adj x)).map e ∪ E := by
    intro y hy
    have hxy := (Finset.mem_filter.mp hy).2
    rcases hx y hxy with hyS | hyE
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)
    · exact Finset.mem_union_right _ hyE
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_map, outdegree] using hle


theorem no_two_balls {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {a b K : ℕ} (budget : a+b ≤ K) (hl : ∀ x, ¬G.Adj x x) (hn : Free G K) (v x : V)
    (fwd : x ∈ ball G v a) (ret : v ∈ ball G x b) : x = v := by
  by_contra diff
  obtain ⟨m,hm,f,f0,fm,steps⟩ := walk_of_mem_ball G v a fwd
  obtain ⟨l,hl',g,g0,gl,gsteps⟩ := walk_of_mem_ball G x b ret
  have mpos : 0 < m := by
    by_contra! zero
    have e : m=0 := by omega
    exact diff (fm.symm.trans (e ▸ f0))
  let z (i : ℕ) := if i < m then f i else g (i-m)
  have endpt : z (m+l) = z 0 := by simp [z,mpos,gl,f0]
  have walk (i : ℕ) (hi : i < m+l) : G.Adj (z i) (z (i+1)) := by
    by_cases h : i+1 < m
    · simpa [z,h,show i < m by omega] using steps i (by omega)
    by_cases e : i+1=m
    · have link : f (i+1) = g 0 := by rw [e,fm,g0]
      simpa [z,h,show i < m by omega,show i+1-m=0 by omega,←link] using steps i (by omega)
    · have id : i+1-m=i-m+1 := by omega
      simp only [z,if_neg (by omega : ¬i < m),if_neg h,id]
      exact gsteps _ (by omega)
  obtain ⟨t,ht,cy⟩ := cycle_of_closed_walk G hl (m+l) z (by omega) endpt walk
  exact hn ⟨t,by omega,cy⟩

theorem ballsTotal {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {a b K : ℕ} (budget : a+b ≤ K)
    (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
    : (∑ v, (ball G v a).card) + (∑ v, (ball G v b).card) ≤ Fintype.card V * (Fintype.card V + 1) := by
  classical
  let I (v : V) : Finset V := @Finset.filter V (fun x : V => v ∈ ball G x b) (fun _ => Classical.propDecidable _) univ
  have cap (v : V) : (ball G v a).card + (I v).card ≤ Fintype.card V+1 := by
    have inside : ball G v a ∩ I v ⊆ {v} := by
      intro x hx
      exact mem_singleton.mpr (no_two_balls G budget hl hn v x (mem_inter.mp hx).1 ((@Finset.mem_filter V (fun x : V => v ∈ ball G x b) (fun _ => Classical.propDecidable _) univ x).mp (mem_inter.mp hx).2).2)
    have overlap :=  card_le_card inside
    have union := card_le_univ (ball G v a ∪ I v)
    have incl := card_union_add_card_inter (ball G v a) (I v)
    simp only [card_singleton] at overlap
    omega
  have exchange : ∑ v, (I v).card = ∑ x, (ball G x b).card := by
    unfold I
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    let z : Finset V := ball G x b
    let decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
    have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
    have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
    simpa only [idx,Nat.cast_id] using formula
  have hi := sum_le_sum (s := (univ : Finset V)) (fun v _ => cap v)
  simpa only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, exchange, Nat.mul_add] using hi

theorem tight_ball {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {a b K P Q : ℕ} (budget : a+b ≤ K)
    (hl : ∀ x, ¬G.Adj x x) (hn : Free G K)
    (first : ∀ v, P ≤ (ball G v a).card) (last : ∀ v, Q ≤ (ball G v b).card)
    (near : Fintype.card V+1 ≤ P+Q) (v : V) : (ball G v b).card=Q := by
  classical
  let I (u : V) : Finset V := @Finset.filter V (fun x : V => u ∈ ball G x b) (fun _ => Classical.propDecidable _) univ
  have cap (u : V) : (I u).card ≤ Q := by
    have overlap : ball G u a ∩ I u ⊆ {u} := by
      intro x hx
      exact mem_singleton.mpr (no_two_balls G budget hl hn u x (mem_inter.mp hx).1 ((@Finset.mem_filter V (fun z : V => u ∈ ball G z b) (fun _ => Classical.propDecidable _) univ x).mp (mem_inter.mp hx).2).2)
    have s := card_le_card overlap
    have t := card_le_univ (ball G u a ∪ I u)
    have card := card_union_add_card_inter (ball G u a) (I u)
    simp only [card_singleton] at s
    have := first u
    omega
  have exchange : ∑ u, (I u).card = ∑ x, (ball G x b).card := by
    unfold I
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    let z : Finset V := ball G x b
    let decz (y : V) : Decidable (y ∈ z) := Classical.propDecidable _
    have idx : @Finset.filter V (fun y : V => y ∈ z) decz univ = z := by ext y; simp only [mem_filter,mem_univ,true_and]
    have formula := @Finset.sum_boole V ℕ _ (fun y : V => y ∈ z) decz univ
    simpa only [idx,Nat.cast_id] using formula
  have sumCap := sum_le_sum (s := (univ : Finset V)) (fun x _ => cap x)
  rw [exchange] at sumCap
  by_contra diff
  have strict := sum_lt_sum (s := (univ : Finset V)) (fun x _ => last x)
    ⟨v,mem_univ _,lt_of_le_of_ne (last v) (Ne.symm diff)⟩
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

abbrev N (G : Digraph V) [DecidableRel G.Adj] (v : V) := univ.filter (G.Adj v)

omit [DecidableEq V] in
theorem memN {v y : V} : y ∈ N G v ↔ G.Adj v y := by simp [N]

theorem noBack {K : ℕ} (hl : ∀ v, ¬G.Adj v v) (hf : Free G K) (hk : 2 ≤ K)
    {x y : V} (xy : G.Adj x y) : ¬G.Adj y x :=
  not_adj_root_of_mem_ball G hl hf x (j := 1) hk (adj_mem_ball_succ G x 0 (mem_singleton_self _) xy)

theorem noTriangle {K : ℕ} (hl : ∀ v, ¬G.Adj v v) (hf : Free G K) (hk : 3 ≤ K)
    {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) : ¬G.Adj z x :=
  not_adj_root_of_mem_ball G hl hf x (j := 2) hk (adj_mem_ball_succ G x 1
    (adj_mem_ball_succ G x 0 (mem_singleton_self _) xy) yz)

theorem firstBall (hl : ∀ v, ¬G.Adj v v) (v : V) : ball G v 1 = insert v (N G v) := by
  change {v} ∪ layer G v 1 = _
  rw [layer_one_eq_outNeighbors G hl]
  simp

theorem firstSize (hl : ∀ v, ¬G.Adj v v) (hd : ∀ v, outdegree G v = 5) (v : V) :
    (ball G v 1).card = 6 := by rw [firstBall hl, card_insert_of_notMem (by simpa [memN] using hl v)]; exact congrArg (·+1) (hd v)

theorem coverTwo {K : ℕ} (hl : ∀ v, ¬G.Adj v v) (hf : Free G K) (hk : 2 ≤ K)
    {v b : V} (hb : b ∈ N G v) : N G b ⊆ N G v ∪ layer G v 2 := by
  intro y hy
  have h := adj_mem_ball_succ G v 1 (show b ∈ ball G v 1 by rw [firstBall hl]; exact mem_insert_of_mem hb) (memN.mp hy)
  rcases mem_union.mp h with h | h
  
  · change y ∈ ball G v 1 at h
    rw [firstBall hl] at h
    rcases mem_insert.mp h with e | h
    · exact False.elim (noBack hl hf hk (memN.mp hb) (e ▸ memN.mp hy))
    · exact mem_union_left _ h
  · exact mem_union_right _ h

theorem twoOutside {K : ℕ} (hl : ∀ v, ¬G.Adj v v) (hf : Free G K) (hk : 2 ≤ K)
    {v b y : V} (vb : b ∈ N G v) (by' : y ∈ N G b) (out : y ∉ N G v) : y ∈ layer G v 2 :=
  (mem_union.mp (coverTwo hl hf hk vb by')).resolve_left out

theorem localBound {A E : Finset V} {v : V} (h : N G v ⊆ A ∪ E) :
    (N G v).card ≤ (N G v ∩ A).card + (N G v ∩ E).card := by
  apply le_trans (card_le_card (t := (N G v ∩ A) ∪ (N G v ∩ E)) ?_) (card_union_le _ _)
  intro x hx
  rcases mem_union.mp (h hx) with ha | he
  · exact mem_union_left _ (mem_inter.mpr ⟨hx,ha⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨hx,he⟩)

theorem fillExit {A E : Finset V} {v : V} (hd : (N G v).card = 5)
    (h : N G v ⊆ A ∪ E) (thin : (N G v ∩ A).card ≤ 1) (ec : E.card ≤ 4) :
    E.card = 4 ∧ E ⊆ N G v := by
  have := localBound h
  have sub := inter_subset_right (s₁ := N G v) (s₂ := E)
  have := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨by omega, eq ▸ inter_subset_left⟩

theorem cycleSet (hl : ∀ v, ¬G.Adj v v) {K : ℕ} (hf : Free G K)
    (S : Finset V) (hs : S.Nonempty) (pos : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    ∃ C ⊆ S, K < C.card ∧ ∀ x ∈ C, (N G x ∩ C).card ≤ 1 := by
  classical
  let D : Digraph S := ⟨fun x y => G.Adj x.1 y.1⟩
  obtain ⟨s,hsm⟩ := hs
  let : Nonempty S := ⟨⟨s,hsm⟩⟩
  have hpos (x : S) : 1 ≤ outdegree D x := by
    obtain ⟨y,hy,xy⟩ := pos x.1 x.2
    exact card_pos.mpr ⟨⟨y,hy⟩,mem_filter.mpr ⟨mem_univ _,xy⟩⟩
  have dl : ∀ x : S, ¬ D.Adj x x := fun x => hl x.1
  obtain ⟨t,_,ht⟩ := cycle_of_min_outdegree_pos D dl hpos
  have hex : ∃ k, HasDirectedCycleOfLength D k := ⟨t,ht⟩
  let k := Nat.find hex
  obtain ⟨hk,c,hi,he⟩ := Nat.find_spec hex
  let a : Fin k → V := fun i => (c i).1
  have hai : Function.Injective a := Subtype.val_injective.comp hi
  let C := univ.image a
  have cc : C.card = k := by simp [C,card_image_of_injective _ hai]
  refine ⟨C,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (c i).2
  · rw [cc]
    by_contra! h
    exact hf ⟨k,h,hk,a,hai,he⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have sub : N G (a i) ∩ C ⊆ {a (finRotate k i)} := by
      intro y hy
      obtain ⟨hyN,hyC⟩ := mem_inter.mp hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hyC
      exact mem_singleton.mpr (congrArg a (OMA.CHChord.shortest_cycle_only_successor D dl k hk c he
        (fun _ h => Nat.find_min' hex h) ((memN (G := G)).mp hyN)))
    exact (card_le_card sub).trans (by simp)

theorem sinkSmall (hl : ∀ v, ¬G.Adj v v) {K : ℕ} (hf : Free G K)
    {S : Finset V} (hs : S.Nonempty) (small : S.card ≤ K) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  by_contra! bad
  obtain ⟨C,sub,big,_⟩ := cycleSet hl hf S hs bad
  have := card_le_card sub
  omega

theorem internalThin (hl : ∀ v, ¬G.Adj v v) {K : ℕ} (hf : Free G K)
    (S : Finset V) (sc : S.card = K+1) (pos : ∀ x ∈ S, ∃ y ∈ S, G.Adj x y) :
    ∀ x ∈ S, (N G x ∩ S).card ≤ 1 := by
  obtain ⟨C,sub,big,thin⟩ := cycleSet hl hf S (card_pos.mp (by omega)) pos
  exact eq_of_subset_of_card_le sub (by omega) ▸ thin

end
end OMA.SixInputs
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
open OMA.SixInputs

namespace OMA.SixCycleBound

/-- A shortest cycle misses at most one vertex. An edge from that vertex
to the cycle forces two consecutive cycle vertices to have unique successors. -/
theorem adjacent_unique {W : Type} [Fintype W] [Nonempty W] (D : Digraph W)
    [DecidableRel D.Adj] (hl : ∀ w, ¬D.Adj w w) (hf : Free D 4)
    (pos : ∀ w, ∃ z, D.Adj w z) (sz : Fintype.card W ≤ 6) :
    ∃ x y z, D.Adj x y ∧ D.Adj y z ∧
      (∀ v, D.Adj x v → v=y) ∧ (∀ v, D.Adj y v → v=z) := by
  classical
  have deg (w : W) : 1 ≤ outdegree D w := by
    obtain ⟨z,h⟩ := pos w
    exact card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨t,_,ht⟩ := cycle_of_min_outdegree_pos D hl deg
  have ex : ∃ k, HasDirectedCycleOfLength D k := ⟨t,ht⟩
  let k := Nat.find ex
  obtain ⟨hk,c,inj,step⟩ := Nat.find_spec ex
  let C := univ.image c
  have size : C.card = k := by simp [C, k, card_image_of_injective _ inj]
  have big : 4 < k := by
    by_contra! small
    exact hf ⟨k,small,hk,c,inj,step⟩
  have ons (i : Fin k) : c i ∈ C := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have only (i : Fin k) (v : W) (hv : v ∈ C) (arc : D.Adj (c i) v) :
      v = c (finRotate k i) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact congrArg c (OMA.CHChord.shortest_cycle_only_successor D hl k hk c step
      (fun _ h => Nat.find_min' ex h) arc)
  have pair (i : Fin k) (miss : ∀ v ∉ C, ¬D.Adj (c i) v ∧ ¬D.Adj (c (finRotate k i)) v) :
      ∃ x y z, D.Adj x y ∧ D.Adj y z ∧ (∀ v, D.Adj x v → v=y) ∧
        (∀ v, D.Adj y v → v=z) := by
    refine ⟨_,_,_,step i,step _,fun v h => only _ _ ?_ h,fun v h => only _ _ ?_ h⟩
    · exact by_contra fun bad => (miss v bad).1 h
    · exact by_contra fun bad => (miss v bad).2 h
  by_cases all : C=univ
  · exact pair ⟨0,by omega⟩ (by simp [all])
  have rem : Cᶜ.card=1 := by
    have neq : C.card ≠ Fintype.card W := fun h => all ((card_eq_iff_eq_univ (s := C)).mp h)
    have sum := card_add_card_compl C
    omega
  obtain ⟨q,hq⟩ := card_eq_one.mp rem
  have missing (v : W) : v ∉ C ↔ v=q := by
    rw [← mem_compl, hq, mem_singleton]
  obtain ⟨v,arc⟩ := pos q
  have vC : v ∈ C := by
    by_contra bad
    exact hl q ((missing v).mp bad ▸ arc)
  obtain ⟨i,_,rfl⟩ := mem_image.mp vC
  apply pair i
  intro v miss
  obtain rfl := (missing v).mp miss
  exact ⟨noBack hl hf (by decide) arc, noTriangle hl hf (by decide) arc (step i)⟩

end OMA.SixCycleBound
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.SixInputs
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem tight_layers (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x = 6) (hf : Free G 4)
    (sz : Fintype.card V ≤ 23) (v : V) : (layer G v 2).card = 5 := by
  have one (w : V) : (ball G w 1).card=7 := by
    rw [firstBall hl, card_insert_of_notMem (fun h => hl w (memN.mp h))]
    exact congrArg (·+1) (hd w)
  have lower (w : V) : 12 ≤ (ball G w 2).card := by
    have eq := card_ball_succ G w 1
    rw [one] at eq
    change (ball G w 2).card = 7+(layer G w 2).card at eq
    by_contra! bad
    let A := N G w
    have ac : A.card=6 := hd w
    let : Nonempty A := (card_pos.mp (by omega : 0 < A.card)).to_subtype
    let D : Digraph A := ⟨fun a b => G.Adj a.1 b.1⟩
    let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
    have dloop (a : A) : ¬D.Adj a a := hl a.1
    have ddeg (a : A) : 2 ≤ outdegree D a := by
      have h := outdegree_le_induced_add_outside G A (layer G w 2) a (by
        intro y hy
        exact mem_union.mp (coverTwo hl hf (by decide) a.2 (memN.mpr hy)))
      change outdegree G a.1 ≤ outdegree D a + (layer G w 2).card at h
      rw [hd] at h
      omega
    have hc : Fintype.card A=6 := by simpa using ac
    obtain ⟨k,hk,cy⟩ := OMA.CHDensity.triangle_of_integral_min_outdegree D dloop 2 ddeg
      (by rw [hc]; norm_num)
    exact hf ⟨k, by omega, OMA.CHCore.map_cycle (⟨Subtype.val, Subtype.val_injective⟩ : A ↪ V)
      (fun _ _ e => e) cy⟩
  have exactball := tight_ball G (a:=2) (b:=2) (by decide) hl hf lower lower (by omega) v
  have eq := card_ball_succ G v 1
  rw [one] at eq
  change (ball G v 2).card=7+(layer G v 2).card at eq
  omega

omit [Nonempty V] in
theorem row_split {x : V} {A E : Finset V} (deg : (N G x).card=6)
    (sub : N G x ⊆ A ∪ E) (thin : (N G x ∩ A).card ≤ 1) (ec : E.card=5) :
    ∃ a ∈ A, N G x = insert a E := by
  obtain ⟨a, ha, hE⟩ := exists_mem_notMem_of_card_lt_card (by omega : E.card < (N G x).card)
  have aA := (mem_union.mp (sub ha)).resolve_right hE
  refine ⟨a, aA, eq_of_subset_of_card_le ?_ ((card_insert_le a E).trans (by omega))⟩
  intro y hy
  rcases mem_union.mp (sub hy) with hA | hE
  · exact mem_insert.mpr (Or.inl (card_le_one.mp thin _ (mem_inter.mpr ⟨hy,hA⟩) _ (mem_inter.mpr ⟨ha,aA⟩)))
  · exact mem_insert_of_mem hE

def Block (G : Digraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop :=
  A.card=5 ∧ B.card=5 ∧ ∀ a ∈ A, ∃ s ∈ A, N G a = insert s B

theorem next_of_row (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x = 6) (hf : Free G 4)
    (sz : Fintype.card V ≤ 23) {p q : V} {B : Finset V} (bc : B.card=5)
    (row : N G p = insert q B) (qr : B ⊆ N G q) : Block G B (layer G p 2) := by
  let T := layer G p 2
  have tc : T.card=5 := tight_layers hl hd hf sz p
  have cover (b : V) (hb : b ∈ B) : N G b ⊆ B ∪ T := by
    have bp : b ∈ N G p := row ▸ mem_insert_of_mem hb
    intro y hy
    rcases mem_union.mp (coverTwo hl hf (by decide) bp hy) with h | h
    · rw [row] at h
      rcases mem_insert.mp h with rfl | h
      · exact False.elim (noBack hl hf (by decide) (memN.mp (qr hb)) (memN.mp hy))
      · exact mem_union_left _ h
    · exact mem_union_right _ h
  have pos (b : V) (hb : b∈B) : ∃ c∈B, G.Adj b c := by
    have small : T.card < (N G b).card := by change T.card < outdegree G b; rw [tc,hd]; decide
    obtain ⟨c, hc, hT⟩ := exists_mem_notMem_of_card_lt_card small
    exact ⟨c,(mem_union.mp (cover b hb hc)).resolve_right hT,memN.mp hc⟩
  exact ⟨bc,tc,fun b hb => row_split (hd b) (cover b hb)
    (internalThin hl hf B (by omega) pos b hb) tc⟩

theorem next_block (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x = 6) (hf : Free G 4)
    (sz : Fintype.card V ≤ 23) {A B : Finset V} (h : Block G A B) : ∃ T, Block G B T := by
  obtain ⟨ac,bc,rows⟩ := h
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<A.card)
  obtain ⟨q,hq,row⟩ := rows p hp
  obtain ⟨z,_,qrow⟩ := rows q hq
  exact ⟨_, next_of_row hl hd hf sz bc row (qrow ▸ subset_insert _ _)⟩
end OMA.SixCycleBound
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1 OMA.SixInputs
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem first_block (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x = 6) (hf : Free G 4)
    (sz : Fintype.card V ≤ 23) : ∃ A B, Block G A B := by
  classical
  let v : V := Classical.choice inferInstance
  let A := N G v
  let B := layer G v 2
  have ac : A.card=6 := hd v
  have bc : B.card=5 := tight_layers hl hd hf sz v
  let : Nonempty A := (card_pos.mp (by omega : 0<A.card)).to_subtype
  let D : Digraph A := ⟨fun x y => G.Adj x.1 y.1⟩
  let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
  have cover (x : A) : N G x.val ⊆ A ∪ B := coverTwo hl hf (by decide) x.2
  have pos (x : A) : ∃ z, D.Adj x z := by
    have xc : (N G x.val).card=6 := hd x.val
    obtain ⟨z,hz,hB⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card < (N G x.val).card)
    exact ⟨⟨z,(mem_union.mp (cover x hz)).resolve_right hB⟩,(memN (G:=G)).mp hz⟩
  have freeD : Free D 4 := free_hom Subtype.val (fun _ _ a => a) hl hf
  obtain ⟨a,b,c,ab,bc',oneA,oneB⟩ := adjacent_unique D (fun x => hl x.val) freeD pos (by simpa using ac.le)
  have fill (x y : A) (only : ∀ z, D.Adj x z → z=y) :
      N G x.val = insert y.val B := by
    apply eq_of_subset_of_card_le _ ((card_insert_le y.val B).trans (by
      change B.card+1 ≤ outdegree G x.val
      rw [hd,bc]))
    intro z hz
    rcases mem_union.mp (cover x hz) with ha | hb
    · exact mem_insert.mpr (.inl (congrArg Subtype.val (only ⟨z,ha⟩ ((memN (G:=G)).mp hz))))
    · exact mem_insert_of_mem hb
  have arow := fill a b oneA
  have brow := fill b c oneB
  exact ⟨_,_, next_of_row hl hd hf sz bc arow (brow ▸ subset_insert _ _)⟩

omit [Nonempty V] [DecidableRel G.Adj] in
/-- A vertex in two of the first five blocks would close a walk of length at most four. -/
theorem separated {E : Fin 5 → Finset V} (hc : ∀ i, (E i).card=5)
    (step : ∀ i : Fin 4, ∀ x ∈ E i.castSucc, ∀ y ∈ E i.succ, G.Adj x y)
    (hl : ∀ x, ¬G.Adj x x) (hf : Free G 4) : 25 ≤ Fintype.card V := by
  classical
  choose rep hrep using fun i : Fin 5 => card_pos.mp (show 0 < (E i).card by rw [hc]; decide)
  have apart (i j : Fin 5) (lt : i<j) : Disjoint (E i) (E j) := by
    apply disjoint_left.mpr
    intro x hi hj
    let d := j.val-i.val
    let ix (n : ℕ) : Fin 5 := ⟨min (i.val+n) 4,by omega⟩
    let f (n : ℕ) : V := if n=0 ∨ n=d then x else rep (ix n)
    have iv : i.val < j.val := lt
    have pos : 0<d := by dsimp [d]; omega
    have last : d ≤ 4 := by dsimp [d]; omega
    have atIx (n : ℕ) (hn : n ≤ d) : (ix n).val = i.val+n := by dsimp [ix,d] at *; omega
    have mem (n : ℕ) (hn : n ≤ d) : f n ∈ E (ix n) := by
      by_cases z : n=0
      · subst n
        have e : ix 0 = i := Fin.ext (by rw [atIx 0 (by omega), Nat.add_zero])
        simpa [f,e] using hi
      by_cases z' : n=d
      · subst n
        have e : ix d = j := Fin.ext (by rw [atIx d le_rfl]; dsimp [d]; omega)
        simpa [f,e] using hj
      · simp [f,z,z',hrep]
    have arcs (n : ℕ) (hn : n<d) : G.Adj (f n) (f (n+1)) := by
      let l : Fin 4 := ⟨i.val+n,by dsimp [d] at hn; omega⟩
      have l0 : l.castSucc = ix n := Fin.ext (atIx n (by omega)).symm
      have l1 : l.succ = ix (n+1) := Fin.ext (by rw [atIx (n+1) (by omega)]; dsimp [l]; omega)
      exact step l _ (l0 ▸ mem n (by omega)) _ (l1 ▸ mem (n+1) (by omega))
    obtain ⟨k,hk,hcy⟩ := cycle_of_closed_walk G hl d f pos (by simp [f]) arcs
    exact hf ⟨k,hk.trans last,hcy⟩
  have hdis : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint E := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact apart i j lt
    · exact (apart j i gt).symm
  have bound := card_le_univ (univ.biUnion E)
  rw [card_biUnion hdis] at bound
  simpa [hc] using bound

theorem order23 (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x = 6)
    (sz : Fintype.card V ≤ 23) : ∃ k ≤ 4, HasDirectedCycleOfLength G k := by
  by_contra hf
  obtain ⟨A,B,h0⟩ := first_block hl hd hf sz
  obtain ⟨C,h1⟩ := next_block hl hd hf sz h0
  obtain ⟨D,h2⟩ := next_block hl hd hf sz h1
  obtain ⟨E,h3⟩ := next_block hl hd hf sz h2
  let F : Fin 5 → Finset V := ![A,B,C,D,E]
  have link {X Y : Finset V} (hb : Block G X Y) : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := by
    intro x hx y hy
    obtain ⟨_,_,eq⟩ := hb.2.2 x hx
    exact memN.mp (eq ▸ mem_insert_of_mem hy)
  have base : ∀ i, (F i).card=5 := by
    intro i
    fin_cases i
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h3.2.1
  have next : ∀ i : Fin 4, ∀ x ∈ F i.castSucc, ∀ y ∈ F i.succ, G.Adj x y := by
    intro i
    fin_cases i
    · exact link h0
    · exact link h1
    · exact link h2
    · exact link h3
  have := separated base next hl hf
  omega
end OMA.SixCycleBound
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.SixInputs
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem no_thin_third (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6)
    (hf : Free G 5) (v : V) (q : (ball G v 2).card ≤ 16) : 4 ≤ (layer G v 3).card := by
  by_contra! thin
  let S := (ball G v 2).erase v
  let T := layer G v 3
  have sz : S.card+1=(ball G v 2).card := card_erase_add_one (self_mem_ball G v 2)
  have non : Nonempty S := by
    have d : (N G v).card=6 := hd v
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<(N G v).card)
    have av : a ≠ v := fun eq => hl v (by simpa only [eq] using ((memN (G:=G)).mp ha))
    exact ⟨⟨a,mem_erase.mpr ⟨av,ball_mono G v (by decide : 1 ≤ 2)
      (adj_mem_ball_succ G v 0 (mem_singleton_self _) (memN.mp ha))⟩⟩⟩
  let : Nonempty S := non
  let D : Digraph S := ⟨fun a b => G.Adj a.val b.val⟩
  let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.val b.val
  have dl (x : S) : ¬D.Adj x x := hl x.val
  have dd (x : S) : 3 ≤ outdegree D x := by
    have hx := (mem_erase.mp x.2).2
    have sub (y : V) (arc : G.Adj x.val y) : y∈S ∨ y∈T := by
      rcases mem_union.mp (adj_mem_ball_succ G v 2 hx arc) with h | h
      · exact .inl (mem_erase.mpr ⟨fun e => not_adj_root_of_mem_ball G hl hf v
          (by decide : 2+1 ≤ 5) hx (e ▸ arc),h⟩)
      · exact .inr h
    have h := outdegree_le_induced_add_outside G S T x sub
    change outdegree G x.val ≤ outdegree D x + (layer G v 3).card at h
    rw [hd] at h
    omega
  have sc : Fintype.card S = S.card := Fintype.card_coe _
  obtain ⟨t,ht,cy⟩ := shen_cycle D 3 5 (by decide) (by decide) (by omega) dl dd
  exact hf ⟨t,ht,OMA.CHCore.map_cycle (⟨Subtype.val,Subtype.val_injective⟩ : S ↪ V) (fun _ _ a => a) cy⟩

theorem ball_sum_five (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6)
    (hf : Free G 5) (v : V) : 30 ≤ (ball G v 2).card+(ball G v 3).card := by
  have advance := card_ball_succ G v 2
  change (ball G v 3).card = (ball G v 2).card+(layer G v 3).card at advance
  by_cases big : 15 ≤ (ball G v 2).card
  · omega
  by_cases mid : 13 ≤ (ball G v 2).card
  · have := no_thin_third hl hd hf v (by omega)
    omega
  let A := N G v
  let B := layer G v 2
  have ac : A.card=6 := hd v
  have one : (ball G v 1).card=7 := by
    rw [firstBall hl,card_insert_of_notMem (fun h => hl v (memN.mp h))]
    exact congrArg (·+1) (hd v)
  have two := card_ball_succ G v 1
  change (ball G v 2).card=(ball G v 1).card+B.card at two
  have be : B.card ≤ 5 := by omega
  have cover (a : V) (ha : a∈A) : N G a ⊆ A ∪ B := coverTwo hl hf (by decide) ha
  have internal (a : V) (ha : a∈A) : ∃ b∈A, G.Adj a b := by
    have dc : (N G a).card=6 := hd a
    obtain ⟨b,hb,no⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card < (N G a).card)
    exact ⟨b,(mem_union.mp (cover a ha hb)).resolve_right no,memN.mp hb⟩
  have thin := internalThin hl hf A ac internal
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<A.card)
  have est := localBound (cover a ha)
  have inside := thin a ha
  have out := card_le_card (inter_subset_right (s₁:=N G a) (s₂:=B))
  have dc : (N G a).card=6 := hd a
  have bc : B.card=5 := by omega
  have all (y : V) (hy : y∈A) : B ⊆ N G y := by
    obtain ⟨s,_,row⟩ := row_split (hd y) (cover y hy) (thin y hy) bc
    exact row ▸ subset_insert _ _
  obtain ⟨b,hb,sink⟩ := sinkSmall hl hf (S:=B) (card_pos.mp (by omega)) be
  have bv : b∈ball G v 2 := mem_union_right _ hb
  have sub : N G b ⊆ layer G v 3 := by
    intro y hy
    rcases mem_union.mp (adj_mem_ball_succ G v 2 bv (memN.mp hy)) with h | h
    · change y ∈ ball G v 1 ∪ B at h
      rcases mem_union.mp h with h | h
      · rw [firstBall hl] at h
        rcases mem_insert.mp h with rfl | h
        · exact False.elim (not_adj_root_of_mem_ball G hl hf y (by decide : 2+1≤5) bv (memN.mp hy))
        · exact False.elim (noBack hl hf (by decide) (memN.mp (all y h hb)) (memN.mp hy))
      · exact False.elim (sink y h (memN.mp hy))
    · exact h
  have enough := card_le_card sub
  have db : (N G b).card=6 := hd b
  omega

theorem order28 (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6)
    (sz : Fintype.card V ≤ 28) : ∃ k ≤ 5, HasDirectedCycleOfLength G k := by
  by_contra hf
  have upper := ballsTotal G (a:=2) (b:=3) (by decide) hl hf
  have low := sum_le_sum (s:= (univ : Finset V)) (fun v _ => ball_sum_five hl hd hf v)
  rw [sum_add_distrib] at low
  simp only [sum_const,card_univ,smul_eq_mul] at low
  have n := Fintype.card_pos (α:=V)
  nlinarith [Nat.mul_le_mul_left (Fintype.card V) (show Fintype.card V+1 ≤ 29 by omega)]
end OMA.SixCycleBound
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.SixInputs
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

/-- At order 18, an outdegree-six triangle-free candidate must also have every indegree six. -/
theorem order18_indegrees (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6)
    (hf : Free G 3) (order : Fintype.card V=18) (v : V) :
    (univ.filter (fun y => G.Adj y v)).card=6 := by
  classical
  let pred (w : V) := univ.filter (fun y => G.Adj y w)
  have upper (w : V) : (pred w).card ≤ 6 := by
    by_contra! seven
    let A := N G w
    let B := pred w
    let X := insert w (A ∪ B)
    let E := Xᶜ
    have dis : Disjoint A B := by
      apply disjoint_left.mpr
      intro y ha hb
      exact noBack hl hf (by decide) (memN.mp ha) (mem_filter.mp hb).2
    have notin : w ∉ A ∪ B := by
      intro hw
      rcases mem_union.mp hw with ha | hb
      · exact hl w (memN.mp ha)
      · exact hl w (mem_filter.mp hb).2
    have ac : A.card=6 := hd w
    have xc : X.card=A.card+B.card+1 := by simp [X,card_insert_of_notMem notin,card_union_of_disjoint dis]
    have ec : E.card≤4 := by
      have h := card_add_card_compl X
      change X.card+E.card = Fintype.card V at h
      change 6 < B.card at seven
      omega
    let : Nonempty A := (card_pos.mp (by omega : 0<A.card)).to_subtype
    let D : Digraph A := ⟨fun x y => G.Adj x.val y.val⟩
    let : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
    have dl (x : A) : ¬D.Adj x x := hl x.val
    have dd (x : A) : 2 ≤ outdegree D x := by
      have root : G.Adj w x.val := memN.mp x.2
      have sub (y : V) (arc : G.Adj x.val y) : y ∈ A ∨ y ∈ E := by
        by_cases ha : y ∈ A
        · exact .inl ha
        right
        apply mem_compl.mpr
        intro hbad
        rcases mem_insert.mp hbad with rfl | h
        · exact noBack hl hf (by decide) root arc
        · rcases mem_union.mp h with h | h
          · exact ha h
          · exact noTriangle hl hf (by decide) root arc (mem_filter.mp h).2
      have h := outdegree_le_induced_add_outside G A E x sub
      change outdegree G x.val ≤ outdegree D x + E.card at h
      rw [hd] at h
      omega
    have ca : Fintype.card A=6 := by simpa using ac
    obtain ⟨k,hk,hcy⟩ := OMA.CHDensity.triangle_of_integral_min_outdegree D dl 2 dd (by rw [ca]; norm_num)
    exact hf ⟨k,hk,OMA.CHCore.map_cycle (⟨Subtype.val,Subtype.val_injective⟩ : A ↪ V)
      (fun _ _ a => a) hcy⟩
  have total : (∑ w, (pred w).card) = ∑ _w : V, 6 := by
    calc
      _ = ∑ w, outdegree G w := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).symm
      _ = _ := by simp_rw [hd]
  change (pred v).card=6
  refine (upper v).eq_of_not_lt ?_
  intro less
  exact (ne_of_lt (sum_lt_sum (fun w _ => upper w) ⟨v,mem_univ _,less⟩)) total
end OMA.SixCycleBound
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.SixInputs
namespace OMA.SixCycleBound

def Endpoint (n k : ℕ) : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V)
  [DecidableRel G.Adj], Fintype.card V=n → (∀ x, ¬G.Adj x x) → (∀ x, outdegree G x=6) →
  ∃ t ≤ k, HasDirectedCycleOfLength G t

theorem pad_one {n k : ℕ} (next : Endpoint (n+1) k) : Endpoint n k := by
  classical
  intro V _ _ G _ card hl hd
  let v : V := Classical.choice inferInstance
  let p : Option V → V := fun x => x.getD v
  let D : Digraph (Option V) := ⟨fun x y => match y with
    | none => False
    | some z => G.Adj (p x) z⟩
  let : DecidableRel D.Adj := fun _ _ => Classical.propDecidable _
  have dl (x : Option V) : ¬D.Adj x x := by cases x with
    | none => exact id
    | some x => exact hl x
  have ddeg (x : Option V) : outdegree D x=6 := by
    rw [← hd (p x)]
    symm
    apply card_bij (fun y _ => some y)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    · intro _ _ _ _ eq
      exact Option.some.inj eq
    · rintro (_ | y) hy
      · exact False.elim ((mem_filter.mp hy).2)
      · exact ⟨y,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,rfl⟩
  have edges (x y : Option V) : D.Adj x y → G.Adj (p x) (p y) := by
    cases y with
    | none => exact False.elim
    | some y => exact id
  by_contra free
  exact (free_hom p edges hl free) (next (Option V) D (by simp [card]) dl ddeg)

def FullSix : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
  (∀ v, ¬G.Adj v v) → (∀ v, 6 ≤ outdegree G v) →
  ∃ k ≤ ⌈(Fintype.card V : ℚ)/6⌉₊, HasDirectedCycleOfLength G k

end OMA.SixCycleBound
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.SixInputs
open OMA.R_opg_caccetta_haggkvist_conjecture_R1
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
open OMA.CHCore OMA.CHReciprocity OMA.CHObstruction OMA.CHDensity
namespace OMA.SixCycleBound

def Regular18 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V=18 → (∀ x, ¬G.Adj x x) → (∀ x, outdegree G x=6) →
  (∀ x, (univ.filter (fun y => G.Adj y x)).card=6) → ∃ t ≤ 3, HasDirectedCycleOfLength G t

def FourCases : Prop := Regular18 ∧ Endpoint 24 4 ∧ Endpoint 30 5 ∧ Endpoint 36 6

theorem h4_of_four (four : FourCases) : H4 := by
  classical
  obtain ⟨h18,h24,h30,h36⟩ := four
  intro V _ _ G _ r hr sizing hl hd _ density free _ _
  subst r
  have hc := card_le_univ (N G (Classical.choice (inferInstance : Nonempty V)))
  have dr : (N G (Classical.choice (inferInstance : Nonempty V))).card=6 := hd _
  have low : 18 ≤ Fintype.card V := by
    by_contra! small
    have a : (6 : ℤ) ≤ Fintype.card V := by exact_mod_cast (show 6 ≤ Fintype.card V by omega)
    have b : (Fintype.card V : ℤ) ≤ 17 := by exact_mod_cast (show Fintype.card V ≤ 17 by omega)
    push_cast at density
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  by_cases e18 : Fintype.card V = 18
  · obtain ⟨t,ht,cy⟩ := h18 V G e18 hl hd (order18_indegrees hl hd free e18)
    exact ⟨t,by rw [e18]; norm_num; exact ht,cy⟩
  have fourle : 4 ≤ ⌈(Fintype.card V : ℚ)/6⌉₊ := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ (by norm_num : (0:ℚ)<6)]
    exact_mod_cast (show 3*6 < Fintype.card V by omega)
  by_cases small : Fintype.card V ≤ 23
  · obtain ⟨t,h,cy⟩ := order23 hl hd small
    exact ⟨t,h.trans fourle,cy⟩
  by_cases e24 : Fintype.card V=24
  · obtain ⟨t,h,cy⟩ := h24 V G e24 hl hd
    exact ⟨t,h.trans fourle,cy⟩
  have fivele : 5 ≤ ⌈(Fintype.card V : ℚ)/6⌉₊ := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ (by norm_num : (0:ℚ)<6)]
    exact_mod_cast (show 4*6 < Fintype.card V by omega)
  by_cases medium : Fintype.card V ≤ 28
  · obtain ⟨t,h,cy⟩ := order28 hl hd medium
    exact ⟨t,h.trans fivele,cy⟩
  by_cases e29 : Fintype.card V=29
  · obtain ⟨t,h,cy⟩ := pad_one (n:=29) h30 V G e29 hl hd
    exact ⟨t,h.trans fivele,cy⟩
  by_cases e30 : Fintype.card V=30
  · obtain ⟨t,h,cy⟩ := h30 V G e30 hl hd
    exact ⟨t,h.trans fivele,cy⟩
  have e36 : Fintype.card V=36 := by omega
  obtain ⟨t,h,cy⟩ := h36 V G e36 hl hd
  exact ⟨t,by rw [e36]; norm_num; exact h,cy⟩

theorem full_of_h4 (h : H4) : FullSix := by
  classical
  intro V _ _ G _ hl hd
  obtain ⟨S,hs,D,decD,strong,regular,embedding⟩ := exists_strong_regular_core G 6 hd
  let : Nonempty S := hs
  let : DecidableRel D.Adj := decD
  apply lift_short_cycle (⟨Subtype.val,Subtype.val_injective⟩ : S ↪ V) embedding 6
  have dl (x : S) : ¬D.Adj x x := fun e => hl _ (embedding _ _ e)
  have dd (x : S) : 6 ≤ outdegree D x := (regular x).ge
  by_cases large : 36 < Fintype.card S
  · exact triple_large_order D 6 (by decide) large dl dd
  by_cases mid : 30 < Fintype.card S ∧ Fintype.card S < 36
  · exact fourth_order D 6 (by decide) mid.1 mid.2 dl dd
  have greater : 6 < Fintype.card S := (dd (Classical.choice hs)).trans_lt (outdegree_lt_card D dl _)
  let K := ⌈(Fintype.card S : ℚ)/6⌉₊
  have cap : Fintype.card S ≤ K*6 := by
    exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℚ)<6)).mp (Nat.le_ceil ((Fintype.card S : ℚ)/6))
  have two : 2 ≤ K := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ (by norm_num : (0:ℚ)<6)]
    exact_mod_cast (show 1*6 < Fintype.card S by omega)
  by_cases small : Fintype.card S ≤ 12
  · exact ⟨2,two,digon_of_double_degree D dl 6 dd small⟩
  have three : 3 ≤ K := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ (by norm_num : (0:ℚ)<6)]
    exact_mod_cast (show 2*6 < Fintype.card S by omega)
  by_contra bad
  have free : Free D 3 := fun ⟨k,hk,c⟩ => bad ⟨k,hk.trans three,c⟩
  have denial := fun hq => free (triangle_of_integral_min_outdegree D dl 6 dd hq)
  apply bad
  apply h S D 6 rfl (by omega) dl regular strong (by
    by_contra! opposite
    apply denial
    norm_num at opposite ⊢
    linarith) free
    (atom_away_from_each_root D dl 6 (by decide) dd K cap bad)
  intro W _ A _ w F e hloop ht deg loss map
  exact bad (cycle_of_punctured_transitive_subgraph A hloop w ht 6 (by decide) deg F loss D e map)

end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound

theorem core13 {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hl : ∀ x, ¬G.Adj x x) (hf : Free G 6) (size : Fintype.card V=13)
    (A : Finset V) (ac : A.card=6) (high : ∀ x∈A, 6≤outdegree G x)
    (low : ∀ x, 2≤outdegree G x) : False := by
  classical
  let B := Aᶜ
  have bc : B.card=7 := by simp [B,card_compl,ac,size]
  have dominate (v : V) : ∃ b∈B, G.Adj b v := by
    by_contra! no
    let S := univ.erase v
    have sc : S.card=12 := by simp [S,size]
    let : Nonempty S := (card_pos.mp (by omega : 0<S.card)).to_subtype
    let D : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
    let : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
    have dl (x : S) : ¬D.Adj x x := hl x.val
    have dd (x : S) : 2≤outdegree D x := by
      by_cases ha : x.val∈A
      · have h := outdegree_le_induced_add_outside G S {v} x (by
          intro y _
          by_cases z : y=v
          · exact .inr (mem_singleton.mpr z)
          · exact .inl (mem_erase.mpr ⟨z,mem_univ _⟩))
        change outdegree G x.val ≤ outdegree D x + ({v}:Finset V).card at h
        rw [card_singleton] at h
        have := high _ ha
        omega
      · have keep := outdegree_induced_eq_of_subset G S x (by
          intro y edge
          apply mem_erase.mpr
          refine ⟨?_,mem_univ _⟩
          intro eq
          exact no x.val (mem_compl.mpr ha) (eq ▸ edge))
        change outdegree D x = outdegree G x.val at keep
        rw [keep]
        exact low _
    obtain ⟨k,hk,c⟩ := shen_cycle D 2 6 (by decide) (by decide) (by simpa using sc.le) dl dd
    exact hf ⟨k,hk,OMA.CHCore.map_cycle (⟨Subtype.val,Subtype.val_injective⟩ : S ↪ V) (fun _ _ h => h) c⟩
  obtain ⟨h,hh,sink⟩ := sinkSmall hl hf (S:=A) (card_pos.mp (by omega)) ac.le
  obtain ⟨b,hb,bh⟩ := dominate h
  obtain ⟨c,hc,cb⟩ := dominate b
  have ne : c ≠ b := fun he => hl b (he ▸ cb)
  have sub : N G h ⊆ (B.erase b).erase c := by
    intro y hy
    have edge := (memN (G:=G)).mp hy
    apply mem_erase.mpr
    refine ⟨fun eq => noTriangle hl hf (by decide) cb bh (eq ▸ edge),mem_erase.mpr ⟨?_,?_⟩⟩
    · exact fun eq => noBack hl hf (by decide) bh (eq ▸ edge)
    · exact mem_compl.mpr (fun ha => sink y ha edge)
  have bound := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hc⟩),card_erase_of_mem hb,bc] at bound
  exact (by decide : ¬6≤7-1-1) ((high _ hh).trans bound)

end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
namespace OMA.SixCycleBound

theorem core12 {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hl : ∀ x, ¬G.Adj x x) (hf : Free G 6) (sz : Fintype.card V=12)
    (A : Finset V) (ac : A.card=6) (high : ∀ x∈A, 6≤outdegree G x)
    (low : ∀ x, 1≤outdegree G x) : False := by
  classical
  let B := Aᶜ
  have bc : B.card=6 := by simp [B,card_compl,ac,sz]
  obtain ⟨b,hb,sink⟩ := sinkSmall hl hf (S:=B) (card_pos.mp (by omega)) bc.le
  obtain ⟨a,haN⟩ := card_pos.mp (low b)
  have ba : G.Adj b a := (mem_filter.mp haN).2
  have ha : a∈A := by
    by_contra na
    exact sink a (mem_compl.mpr na) ba
  let T := insert b A
  let C := B.erase b
  have bn : b∉A := mem_compl.mp hb
  have tc : T.card=7 := by simp [T,card_insert_of_notMem bn,ac]
  have cc : C.card=5 := by rw [show C=B.erase b from rfl,card_erase_of_mem hb,bc]
  have outside (x : V) (h : x∉T) : x∈C := by
    have split := not_or.mp (fun d => h (mem_insert.mpr d))
    exact mem_erase.mpr ⟨split.1,mem_compl.mpr split.2⟩
  have cover (x : V) : N G x ⊆ T∪C := by
    intro y _
    by_cases h : y∈T
    · exact mem_union_left _ h
    · exact mem_union_right _ (outside _ h)
  have positive (x : V) (hx : x∈T) : ∃ y∈T, G.Adj x y := by
    rcases mem_insert.mp hx with rfl | hA
    · exact ⟨a,mem_insert_of_mem ha,ba⟩
    · have deg : 6≤(N G x).card := high x hA
      obtain ⟨y,hy,notC⟩ := exists_mem_notMem_of_card_lt_card (by omega : C.card<(N G x).card)
      exact ⟨y,(mem_union.mp (cover _ hy)).resolve_right notC,memN.mp hy⟩
  have thin := internalThin hl hf T tc positive
  have full (x : V) (hx : x∈A) : C ⊆ N G x := by
    have sub := inter_subset_right (s₁:=N G x) (s₂:=C)
    have bnd := localBound (cover x)
    have deg : 6≤(N G x).card := high x hx
    have one := thin x (mem_insert_of_mem hx)
    have eq := eq_of_subset_of_card_le sub (by omega)
    exact eq ▸ inter_subset_left
  obtain ⟨z,hz,no⟩ := sinkSmall hl hf (S:=C) (card_pos.mp (by omega)) (by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (low z)
  have zy : G.Adj z y := (mem_filter.mp hy).2
  by_cases yA : y∈A
  · exact noBack hl hf (by decide) (memN.mp (full _ yA hz)) zy
  by_cases yb : y=b
  · subst y
    exact noTriangle hl hf (by decide) ba (memN.mp (full a ha hz)) zy
  exact no _ (mem_erase.mpr ⟨yb,mem_compl.mpr yA⟩) zy
end OMA.SixCycleBound
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.SixInputs
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem third_ball_six (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6)
    (hf : Free G 6) (v : V) : 19 ≤ (ball G v 3).card := by
  by_contra! small
  let A := N G v
  let S := (ball G v 2).erase v
  let T := layer G v 3
  have ac : A.card = 6 := hd v
  have a1 (x : V) (hx : x∈A) : x ∈ ball G v 1 :=
    adj_mem_ball_succ G v 0 (mem_singleton_self _) (memN.mp hx)
  have aS : A ⊆ S := by
    intro x hx
    have edge : G.Adj v x := memN.mp hx
    exact mem_erase.mpr ⟨fun e => hl v (e ▸ edge),ball_mono G v (by decide : 1 ≤ 2) (a1 _ hx)⟩
  have one : (ball G v 1).card=7 := by
    rw [firstBall hl,card_insert_of_notMem (fun h => hl v (memN.mp h))]
    exact congrArg (·+1) (hd v)
  obtain ⟨a,ha,sink⟩ := sinkSmall hl hf (S:=A) (card_pos.mp (by omega)) ac.le
  have sub2 : N G a ⊆ layer G v 2 := fun y hy =>
    (mem_union.mp (coverTwo hl hf (by decide) ha hy)).resolve_left (fun h => sink y h (memN.mp hy))
  have bnd := card_le_card sub2
  have na : (N G a).card=6 := hd a
  have two := card_ball_succ G v 1
  have three := card_ball_succ G v 2
  change (ball G v 2).card=(ball G v 1).card+(layer G v 2).card at two
  change (ball G v 3).card=(ball G v 2).card+T.card at three
  have sz : S.card+1=(ball G v 2).card := card_erase_add_one (self_mem_ball G v 2)
  have qmin : 12 ≤ S.card := by omega
  let : Nonempty S := ⟨⟨a,aS ha⟩⟩
  let D : Digraph S := ⟨fun a b => G.Adj a.val b.val⟩
  let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.val b.val
  have dl (x : S) : ¬D.Adj x x := hl x.val
  have df : Free D 6 := free_hom Subtype.val (fun _ _ h => h) hl hf
  have sc : Fintype.card S = S.card := Fintype.card_coe _
  let AS : Finset S := univ.filter (fun x : S => x.val∈A)
  have asc : AS.card=6 := by
    rw [←ac]
    apply Finset.card_bij (fun (x : S) _ => x.val)
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y,aS hy⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  have high (x : S) (hx : x∈AS) : 6≤outdegree D x := by
    have ax : x.val∈A := (mem_filter.mp hx).2
    have keep := outdegree_induced_eq_of_subset G S x (by
      intro y ar
      exact mem_erase.mpr ⟨fun e => noBack hl hf (by decide) (memN.mp ax) (e ▸ ar),
        adj_mem_ball_succ G v 1 (a1 _ ax) ar⟩)
    change outdegree D x = outdegree G x.val at keep
    rw [keep,hd]
  have left (x : S) : 6 ≤ outdegree D x+T.card := by
    have hx := (mem_erase.mp x.2).2
    have sub (y : V) (ar : G.Adj x.val y) : y∈S ∨ y∈T := by
      rcases mem_union.mp (adj_mem_ball_succ G v 2 hx ar) with h | h
      · exact .inl (mem_erase.mpr ⟨fun e => not_adj_root_of_mem_ball G hl hf v
          (by decide : 2+1≤6) hx (e ▸ ar),h⟩)
      · exact .inr h
    have g := outdegree_le_induced_add_outside G S T x sub
    change outdegree G x.val ≤ outdegree D x+T.card at g
    rwa [hd] at g
  by_cases s12 : S.card=12
  · exact core12 D dl df (by omega) AS asc high (fun x => by have := left x; omega)
  by_cases s13 : S.card=13
  · exact core13 D dl df (by omega) AS asc high (fun x => by have := left x; omega)
  have low (x : S) : 3≤outdegree D x := by have := left x; omega
  obtain ⟨k,hk,c⟩ := shen_cycle D 3 6 (by decide) (by decide) (by omega) dl low
  exact df ⟨k,hk,c⟩

theorem order36 (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6)
    (sz : Fintype.card V ≤ 36) : ∃ k ≤ 6, HasDirectedCycleOfLength G k := by
  by_contra hf
  have upper := ballsTotal G (a:=3) (b:=3) (by decide) hl hf
  have lower := sum_le_sum (s:= (univ : Finset V)) (fun v _ => third_ball_six hl hd hf v)
  simp only [sum_const,card_univ,smul_eq_mul] at lower
  have n := Fintype.card_pos (α:=V)
  nlinarith [Nat.mul_le_mul_left (Fintype.card V) (show Fintype.card V+1 ≤ 37 by omega)]
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

private theorem closed_four {A : Finset V} (hl : ∀ x, ¬G.Adj x x) (hf : Free G 5)
    (ac : A.card=6) (hasSink : ∃ x∈A, ∀ y∈A, ¬G.Adj x y) :
    ∃ T ⊆ A, T.card=4 ∧ ∀ x∈T, ∀ y∈A, G.Adj x y → y∈T := by
  obtain ⟨x,xA,hx⟩ := hasSink
  have suffix (k : ℕ) (hk : k<4) :
      ∃ T ⊆ A, T.card=k+1 ∧ ∀ u∈T, ∀ y∈A, G.Adj u y → y∈T := by
    induction k with
    | zero =>
      refine ⟨{x},singleton_subset_iff.mpr xA,card_singleton _,?_⟩
      intro u hu y hy ar
      exact False.elim (hx y hy ((mem_singleton.mp hu) ▸ ar))
    | succ k ih =>
      obtain ⟨T,sub,sz,cl⟩ := ih (by omega)
      have rc := card_sdiff_of_subset sub
      obtain ⟨w,hw,hs⟩ := sinkSmall hl hf (S:=A\T) (card_pos.mp (by omega)) (by omega)
      obtain ⟨wa,nt⟩ := mem_sdiff.mp hw
      refine ⟨insert w T,insert_subset wa sub,by rw [card_insert_of_notMem nt,sz],?_⟩
      intro u hu y hy ar
      rcases mem_insert.mp hu with rfl | hT
      · exact mem_insert_of_mem (by_contra fun h => hs y (mem_sdiff.mpr ⟨hy,h⟩) ar)
      · exact mem_insert_of_mem (cl u hT y hy ar)
  exact suffix 3 (by decide)

private theorem four_reached {A : Finset V} {b : V} (hl : ∀ x, ¬G.Adj x x) (hf : Free G 5)
    (pos : ∀ x∈A, ∃ y∈A, G.Adj x y) (ent : ∃ a∈A, G.Adj b a) :
    4 ≤ (A ∩ ball G b 4).card := by
  have grow (r : ℕ) (hr : r<4) : r+1 ≤ (A ∩ ball G b (r+1)).card := by
    induction r with
    | zero =>
      obtain ⟨a,ha,ar⟩ := ent
      exact card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,adj_mem_ball_succ G b 0 (mem_singleton_self _) ar⟩⟩
    | succ k ih =>
      have old := ih (by omega)
      let C := A ∩ ball G b (k+1)
      have cover : C ⊆ A ∩ ball G b (k+1+1) :=
        fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,ball_mono G b (by omega : k+1 ≤ k+1+1) (mem_inter.mp hx).2⟩
      change k+1 ≤ C.card at old
      by_cases big : k+2 ≤ C.card
      · exact big.trans (card_le_card cover)
      obtain ⟨x,hx,sink⟩ := sinkSmall hl hf (S:=C) (card_pos.mp (by omega)) (by omega)
      obtain ⟨y,ya,ar⟩ := pos x (mem_inter.mp hx).1
      have yn : y∉C := fun h => sink y h ar
      have yy : y∈A ∩ ball G b (k+1+1) :=
        mem_inter.mpr ⟨ya,adj_mem_ball_succ G b (k+1) (mem_inter.mp hx).2 ar⟩
      have h := card_le_card (insert_subset yy cover)
      rw [card_insert_of_notMem yn] at h
      omega
  exact grow 3 (by decide)

theorem core12_girth_six (G : Digraph V) [DecidableRel G.Adj] (hl : ∀ x, ¬G.Adj x x)
    (hf : Free G 5) (sz : Fintype.card V=12) (A : Finset V) (ac : A.card=6)
    (high : ∀ x∈A, 6≤outdegree G x) (low : ∀ x, 2≤outdegree G x) : False := by
  let B := Aᶜ
  have bc : B.card=6 := by simp [B,card_compl,ac,sz]
  by_cases pos : ∀ x∈A, ∃ y∈A, G.Adj x y
  · have thin := internalThin hl hf A ac pos
    have escape (p : V) (hp : p∈B) : ∃ b∈B.erase p, ∃ a∈A, G.Adj b a := by
      have rc : (B.erase p).card=5 := by rw [card_erase_of_mem hp,bc]
      obtain ⟨b,hb,sink⟩ := sinkSmall hl hf (S:=B.erase p) (card_pos.mp (by omega)) rc.le
      obtain ⟨y,hy,yp⟩ := exists_mem_notMem_of_card_lt_card
        (show ({p}:Finset V).card < (N G b).card by rw [card_singleton]; exact low b)
      have edge : G.Adj b y := memN.mp hy
      refine ⟨b,hb,y,?_,edge⟩
      exact by_contra (fun h => sink y (mem_erase.mpr ⟨fun e => yp (mem_singleton.mpr e),mem_compl.mpr h⟩) edge)
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<B.card)
    obtain ⟨b,hb,be⟩ := escape p hp
    have bB := (mem_erase.mp hb).2
    obtain ⟨c,hc,ce⟩ := escape b bB
    have cB := (mem_erase.mp hc).2
    let U := A ∩ ball G b 4
    let W := A ∩ ball G c 4
    have u : 4≤U.card := four_reached hl hf pos be
    have w : 4≤W.card := four_reached hl hf pos ce
    have dis : Disjoint U W := by
      apply disjoint_left.mpr
      intro y hy hz
      have ya := (mem_inter.mp hy).1
      have xb := not_adj_root_of_mem_ball G hl hf b (by decide : 4+1≤5) (mem_inter.mp hy).2
      have xc := not_adj_root_of_mem_ball G hl hf c (by decide : 4+1≤5) (mem_inter.mp hz).2
      have cover : N G y ⊆ A ∪ ((B.erase b).erase c) := by
        intro t ht
        by_cases h : t∈A
        · exact mem_union_left _ h
        · have ar := (memN (G:=G)).mp ht
          exact mem_union_right _ (mem_erase.mpr ⟨fun e => xc (e ▸ ar),
            mem_erase.mpr ⟨fun e => xb (e ▸ ar),mem_compl.mpr h⟩⟩)
      have bd := localBound cover
      have sub := card_le_card (inter_subset_right (s₁:=N G y) (s₂:=(B.erase b).erase c))
      rw [card_erase_of_mem hc,card_erase_of_mem bB,bc] at sub
      have hi : 6≤(N G y).card := high y ya
      have ins := thin y ya
      omega
    have h := card_le_card (union_subset (inter_subset_left (s₁:=A) (s₂:=ball G b 4))
      (inter_subset_left (s₁:=A) (s₂:=ball G c 4)))
    change (U∪W).card ≤ A.card at h
    rw [card_union_of_disjoint dis,ac] at h
    omega
  push Not at pos
  obtain ⟨T,ta,tc,closed⟩ := closed_four hl hf ac pos
  have no (b : V) (hb : b∈B) (u : V) (hu : u∈T) (bu : G.Adj b u) : False := by
    have bn : b∉T := fun h => (mem_compl.mp hb) (ta h)
    have lc : (insert b T).card=5 := by rw [card_insert_of_notMem bn,tc]
    obtain ⟨x,hx,sink⟩ := sinkSmall hl hf (S:=insert b T) (insert_nonempty _ _) lc.le
    rcases mem_insert.mp hx with rfl | xt
    · exact sink u (mem_insert_of_mem hu) bu
    have sub : N G x ⊆ B.erase b := by
      intro y hy
      have ar := (memN (G:=G)).mp hy
      apply mem_erase.mpr
      refine ⟨fun eq => sink b (mem_insert_self _ _) (eq ▸ ar),mem_compl.mpr ?_⟩
      exact fun ha => sink y (mem_insert_of_mem (closed x xt y ha ar)) ar
    have cap := card_le_card sub
    rw [card_erase_of_mem hb,bc] at cap
    exact (by decide : ¬6≤6-1) ((high x (ta xt)).trans cap)
  let S := Tᶜ
  have sc : S.card=8 := by simp [S,card_compl,sz,tc]
  let : Nonempty S := (card_pos.mp (by omega : 0<S.card)).to_subtype
  let D : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
  let : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  have dl (x : S) : ¬D.Adj x x := hl x.val
  have dd (x : S) : 2≤outdegree D x := by
    by_cases ha : x.val∈A
    · have h := outdegree_le_induced_add_outside G S T x (fun y _ => by
        by_cases ht : y∈T
        · exact .inr ht
        · exact .inl (mem_compl.mpr ht))
      change outdegree G x.val ≤ outdegree D x+T.card at h
      have := high _ ha
      omega
    · have keep := outdegree_induced_eq_of_subset G S x
        (fun y ar => mem_compl.mpr (fun ht => no _ (mem_compl.mpr ha) y ht ar))
      change outdegree D x = outdegree G x.val at keep
      rw [keep]
      exact low x.val
  obtain ⟨k,hk,c⟩ := shen_cycle D 2 4 (by decide) (by decide) (by simpa using sc.le) dl dd
  exact hf ⟨k,by omega,OMA.CHCore.map_cycle (⟨Subtype.val,Subtype.val_injective⟩ : S ↪ V) (fun _ _ h=>h) c⟩
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem prepend_ball {x b : V} (edge : G.Adj b x) (k : ℕ) :
    ball G x k ⊆ ball G b (k+1) := by
  induction k with
  | zero =>
    intro y hy
    exact (mem_singleton.mp hy) ▸ adj_mem_ball_succ G b 0 (mem_singleton_self _) edge
  | succ k ih =>
    intro y hy
    rcases mem_union.mp hy with h | h
    · exact ball_mono G b (by omega : k+1 ≤ k+1+1) (ih h)
    · obtain ⟨_,u,hu,ar⟩ := (mem_nextLayer G (ball G x k) y).mp h
      exact adj_mem_ball_succ G b (k+1) (ih hu) ar

theorem sink_growth (hl : ∀ x, ¬G.Adj x x) (hf : Free G 5) (A : Finset V) (x : V)
    (k d : ℕ) (non : (A ∩ ball G x k).Nonempty) (small : (A ∩ ball G x k).card≤5)
    (high : ∀ u∈A ∩ ball G x k, d≤(N G u ∩ A).card) :
    (A ∩ ball G x k).card+d ≤ (A ∩ ball G x (k+1)).card := by
  let T := A ∩ ball G x k
  obtain ⟨u,hu,sink⟩ := sinkSmall hl hf (S:=T) non small
  have dis : Disjoint T (N G u ∩ A) :=
    disjoint_left.mpr (fun y ht hn => sink y ht (memN.mp (mem_inter.mp hn).1))
  have sub : T ∪ (N G u ∩ A) ⊆ A ∩ ball G x (k+1) := by
    apply union_subset
    · exact fun _ ht => mem_inter.mpr ⟨(mem_inter.mp ht).1,ball_mono G x (by omega) (mem_inter.mp ht).2⟩
    · exact fun _ hy => mem_inter.mpr ⟨(mem_inter.mp hy).2,
        adj_mem_ball_succ G x k (mem_inter.mp hu).2 (memN.mp (mem_inter.mp hy).1)⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis] at bound
  exact (Nat.add_le_add_left (high u hu) T.card).trans bound

theorem reachable_thin (hl : ∀ x, ¬G.Adj x x) (hf : Free G 5) {A : Finset V}
    (ac : A.card=6) {x : V} (xa : x∈A) :
    ∃ y∈A ∩ ball G x 2, (N G y ∩ A).card≤1 := by
  by_contra! bad
  have anythin : ∃ y∈A, (N G y ∩ A).card≤1 := by
    by_contra! all
    have pos (y : V) (hy : y∈A) : ∃ z∈A, G.Adj y z := by
      obtain ⟨z,hz⟩ := card_pos.mp (by have := all y hy; omega : 0<(N G y ∩ A).card)
      exact ⟨z,(mem_inter.mp hz).2,memN.mp (mem_inter.mp hz).1⟩
    exact (Nat.not_lt_of_ge (internalThin hl hf A ac pos x xa)) (all x xa)
  obtain ⟨y,ya,yt⟩ := anythin
  have up (k : ℕ) (hk : k≤2) : (A∩ball G x k).card+2 ≤ (A∩ball G x (k+1)).card := by
    have miss : y∉A∩ball G x k := by
      intro hy
      exact (Nat.not_lt_of_ge yt) (bad y (mem_inter.mpr ⟨ya,ball_mono G x hk (mem_inter.mp hy).2⟩))
    have sub : A∩ball G x k ⊆ A.erase y := fun z hz => mem_erase.mpr
      ⟨fun e => miss (e ▸ hz),(mem_inter.mp hz).1⟩
    have cap := card_le_card sub
    rw [card_erase_of_mem ya,ac] at cap
    exact sink_growth hl hf A x k 2 ⟨x,mem_inter.mpr ⟨xa,self_mem_ball G x k⟩⟩ cap
      (fun z hz => bad z (mem_inter.mpr ⟨(mem_inter.mp hz).1,ball_mono G x hk (mem_inter.mp hz).2⟩))
  have z := up 0 (by decide)
  have o := up 1 (by decide)
  have t := up 2 (by decide)
  norm_num only at z o t
  have start : 0<(A∩ball G x 0).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨xa,self_mem_ball G x 0⟩⟩
  have cap := card_le_card (inter_subset_left (s₁:=A) (s₂:=ball G x 3))
  omega

theorem cycle_escape_unique (hl : ∀ x, ¬G.Adj x x) (hf : Free G 5) {A B : Finset V}
    (ac : A.card=6) (bc : B.card=6) (hd : ∀ x∈A, (N G x).card=6)
    (cover : ∀ x∈A, N G x ⊆ A∪B) (pos : ∀ x∈A, ∃ y∈A,G.Adj x y)
    {b c : V} (bb : b∈B) (cc : c∈B) (be : ∃ a∈A, G.Adj b a) (ce : ∃ a∈A, G.Adj c a) : b=c := by
  by_contra ne
  have thin := internalThin hl hf A ac pos
  have four (w : V) (we : ∃ a∈A, G.Adj w a) : 4≤(A∩ball G w 4).card := by
    obtain ⟨a,ha,ar⟩ := we
    have start : a∈ball G w 1 := adj_mem_ball_succ G w 0 (self_mem_ball G w 0) ar
    have step (j : ℕ) (hj : j<4) : j+1≤(A∩ball G w (j+1)).card := by
      induction j with
      | zero => exact card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,start⟩⟩
      | succ k ih =>
        have old := ih (by omega)
        by_cases small : (A∩ball G w (k+1)).card≤5
        · have up := sink_growth hl hf A w (k+1) 1 (card_pos.mp (by omega)) small (by
            intro u hu
            obtain ⟨z,za,uz⟩ := pos u (mem_inter.mp hu).1
            exact card_pos.mpr ⟨z,mem_inter.mpr ⟨memN.mpr uz,za⟩⟩)
          omega
        · have cap := card_le_card (show A∩ball G w (k+1) ⊆ A∩ball G w (k+1+1) from
              fun _ hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,ball_mono G w (by omega) (mem_inter.mp hz).2⟩)
          omega
    exact step 3 (by decide)
  let U := A ∩ ball G b 4
  let W := A ∩ ball G c 4
  have u : 4≤U.card := four b be
  have w : 4≤W.card := four c ce
  have dis : Disjoint U W := by
    apply disjoint_left.mpr
    intro y hy hz
    have ya := (mem_inter.mp hy).1
    have xb := not_adj_root_of_mem_ball G hl hf b (by decide : 4+1≤5) (mem_inter.mp hy).2
    have xc := not_adj_root_of_mem_ball G hl hf c (by decide : 4+1≤5) (mem_inter.mp hz).2
    have sub : N G y ⊆ A ∪ ((B.erase b).erase c) := by
      intro t ht
      rcases mem_union.mp (cover y ya ht) with h | h
      · exact mem_union_left _ h
      · have ar := (memN (G:=G)).mp ht
        exact mem_union_right _ (mem_erase.mpr ⟨fun e => xc (e ▸ ar),
          mem_erase.mpr ⟨fun e => xb (e ▸ ar),h⟩⟩)
    have bd := localBound sub
    have cap := card_le_card (inter_subset_right (s₁:=N G y) (s₂:=(B.erase b).erase c))
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,cc⟩),card_erase_of_mem bb,bc] at cap
    have hi := hd y ya
    have ins := thin y ya
    omega
  have h := card_le_card (union_subset (inter_subset_left (s₁:=A) (s₂:=ball G b 4))
    (inter_subset_left (s₁:=A) (s₂:=ball G c 4)))
  change (U∪W).card ≤ A.card at h
  rw [card_union_of_disjoint dis,ac] at h
  omega
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem shell_disjoint (v : V) :
    Disjoint (N G v) (layer G v 2) ∧ Disjoint (N G v) (layer G v 3) ∧
    Disjoint (layer G v 2) (layer G v 3) := by
  have sub : N G v ⊆ ball G v 1 := fun _ h => adj_mem_ball_succ G v 0 (self_mem_ball G v 0) (memN.mp h)
  exact ⟨(disjoint_ball_layer G v 1).mono_left sub,
    (disjoint_ball_layer G v 2).mono_left (sub.trans (ball_mono G v (by decide : 1≤2))),
    (disjoint_ball_layer G v 2).mono_left (subset_union_right (s₁:=ball G v 1) (s₂:=layer G v 2))⟩

theorem shell_cover (hl : ∀x, ¬G.Adj x x) (hf : Free G 5) (v : V) {b : V} (hb : b∈layer G v 2) :
    N G b ⊆ (N G v ∪ layer G v 2) ∪ layer G v 3 := by
  have bv : b∈ball G v 2 := mem_union_right _ hb
  intro y hy
  have ar := (memN (G:=G)).mp hy
  rcases mem_union.mp (adj_mem_ball_succ G v 2 bv ar) with h | h
  · rcases mem_union.mp h with h | h
    · change y∈ball G v 1 at h
      rw [firstBall hl] at h
      rcases mem_insert.mp h with rfl | h
      · exact False.elim (not_adj_root_of_mem_ball G hl hf y (by decide : 2+1≤5) bv ar)
      · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
  · exact mem_union_right _ h

theorem shell_hit (v : V) {c : V} (hc : c∈layer G v 3) :
    ∃ b∈layer G v 2, G.Adj b c := by
  obtain ⟨nc,b,bv,ar⟩ := (mem_nextLayer G (ball G v 2) c).mp hc
  exact ⟨b,(mem_union.mp bv).resolve_left (fun h => nc (adj_mem_ball_succ G v 1 h ar)),ar⟩

theorem layer_size_six (hl : ∀x, ¬G.Adj x x) (hd : ∀x, outdegree G x=6) (v : V) :
    (ball G v 2).card = 7+(layer G v 2).card := by
  have h := card_ball_succ G v 1
  change (ball G v 2).card = (ball G v 1).card+(layer G v 2).card at h
  rw [firstBall hl,card_insert_of_notMem (fun t => hl v (memN.mp t)),
    show (N G v).card=6 from hd v] at h
  exact h

theorem third_at_thirteen (hl : ∀x, ¬G.Adj x x) (hd : ∀x, outdegree G x=6) (hf : Free G 5)
    (v : V) (q13 : (ball G v 2).card=13) : 5≤(layer G v 3).card := by
  by_contra! small
  let A := N G v
  let S := (ball G v 2).erase v
  let T := layer G v 3
  have ac : A.card=6 := hd v
  have a1 (x : V) (hx : x∈A) : x ∈ ball G v 1 :=
    adj_mem_ball_succ G v 0 (mem_singleton_self _) (memN.mp hx)
  have aS : A ⊆ S := by
    intro x hx
    have edge : G.Adj v x := memN.mp hx
    exact mem_erase.mpr ⟨fun e => hl v (e ▸ edge),ball_mono G v (by decide : 1 ≤ 2) (a1 _ hx)⟩
  have sz : S.card+1=(ball G v 2).card := card_erase_add_one (self_mem_ball G v 2)
  let D : Digraph S := ⟨fun a b => G.Adj a.val b.val⟩
  let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.val b.val
  have dl (x : S) : ¬D.Adj x x := hl x.val
  have df : Free D 5 := free_hom Subtype.val (fun _ _ h => h) hl hf
  have sc : Fintype.card S = S.card := Fintype.card_coe _
  let AS : Finset S := univ.filter (fun x : S => x.val∈A)
  have asc : AS.card=6 := by
    rw [←ac]
    apply Finset.card_bij (fun (x : S) _ => x.val)
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y,aS hy⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  apply core12_girth_six D dl df (by omega) AS asc
  · intro x hx
    have ax : x.val∈A := (mem_filter.mp hx).2
    have keep := outdegree_induced_eq_of_subset G S x (by
      intro y ar
      exact mem_erase.mpr ⟨fun e => noBack hl hf (by decide) (memN.mp ax) (e ▸ ar),
        adj_mem_ball_succ G v 1 (a1 _ ax) ar⟩)
    change outdegree D x = outdegree G x.val at keep
    rw [keep,hd]
  · intro x
    have hx := (mem_erase.mp x.2).2
    have sub (y : V) (ar : G.Adj x.val y) : y∈S ∨ y∈T := by
      rcases mem_union.mp (adj_mem_ball_succ G v 2 hx ar) with h | h
      · exact .inl (mem_erase.mpr ⟨fun e => not_adj_root_of_mem_ball G hl hf v
          (by decide : 2+1≤5) hx (e ▸ ar),h⟩)
      · exact .inr h
    have g := outdegree_le_induced_add_outside G S T x sub
    change outdegree G x.val ≤ outdegree D x+(layer G v 3).card at g
    rw [hd] at g
    omega
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

structure UniformLayers (G : Digraph V) [DecidableRel G.Adj] where
  A : Finset V
  B : Finset V
  C : Finset V
  ac : A.card=6
  bc : B.card=6
  cc : C.card=5
  ab : Disjoint A B
  az : Disjoint A C
  bz : Disjoint B C
  fromA : ∀ a∈A, N G a ⊆ A∪B
  fromB : ∀ b∈B, N G b ⊆ (A∪B)∪C
  toC : ∀ c∈C, ∃ b∈B, G.Adj b c
  ballA : ∀ a∈A, (ball G a 2).card=13

namespace UniformLayers
variable (P : UniformLayers G) (hd : ∀x, outdegree G x=6)
include hd in
theorem sink_row {h : V} (ha : h∈P.A) (sink : ∀ a∈P.A, ¬G.Adj h a) : N G h=P.B := by
  exact eq_of_subset_of_card_le (fun y hy => (mem_union.mp (P.fromA h ha hy)).resolve_left
    (fun ya => sink y ya (memN.mp hy))) (by rw [P.bc]; exact (hd h).ge)

theorem first_reach {h y : V} (ar : G.Adj h y) : y∈ball G h 1 :=
  adj_mem_ball_succ G h 0 (self_mem_ball G h 0) ar

include hd in
theorem forced_sources (hl : ∀x, ¬G.Adj x x) (hf : Free G 5)
    {h : V} (ha : h∈P.A) (sink : ∀ a∈P.A, ¬G.Adj h a) :
    ∃ a∈P.A, (∃ b∈P.B, G.Adj b a) ∧ ∀ b∈P.B, ∀ x∈P.A, G.Adj b x → x=a := by
  have eq := P.sink_row hd ha sink
  let T := insert h (P.B∪P.C)
  have base (x : V) (hx : x∈P.A) : x∉P.B∪P.C := by
    intro e
    exact (mem_union.mp e).elim (disjoint_left.mp P.ab hx) (disjoint_left.mp P.az hx)
  have tc : T.card=12 := by simp [T,card_insert_of_notMem (base h ha),card_union_of_disjoint P.bz,P.bc,P.cc]
  have hs (b : V) (hb : b∈P.B) : G.Adj h b := memN.mp (eq ▸ hb)
  have sub : T ⊆ ball G h 2 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact self_mem_ball G _ _
    rcases mem_union.mp hx with hb | hc
    · exact ball_mono G h (by decide : 1≤2) (first_reach (hs _ hb))
    · obtain ⟨b,hb,ar⟩ := P.toC x hc
      exact adj_mem_ball_succ G h 1 (first_reach (hs b hb)) ar
  let U := ball G h 2 \ T
  have uc : U.card=1 := by rw [show U=_ from rfl,card_sdiff_of_subset sub,P.ballA h ha,tc]
  obtain ⟨a,single⟩ := card_eq_one.mp uc
  have au : a∈U := single ▸ mem_singleton_self _
  obtain ⟨reach,nt⟩ := mem_sdiff.mp au
  have one (x : V) (hx : x∈ball G h 1) : x∈T := by
    rw [firstBall hl,eq] at hx
    exact (mem_insert.mp hx).elim (fun e => e ▸ mem_insert_self _ _)
      (fun bb => mem_insert_of_mem (mem_union_left _ bb))
  obtain ⟨b,hb,ar⟩ : ∃ b∈P.B, G.Adj b a := by
    rcases mem_union.mp reach with prev | layer
    · exact False.elim (nt (one _ prev))
    · obtain ⟨_,b,b1,edge⟩ := (mem_nextLayer G (ball G h 1) a).mp layer
      rw [firstBall hl,eq] at b1
      rcases mem_insert.mp b1 with rfl | bB
      · exact False.elim (nt (one _ (first_reach edge)))
      · exact ⟨b,bB,edge⟩
  have aa : a∈P.A := by
    rcases mem_union.mp (P.fromB b hb (memN.mpr ar)) with h | z
    · exact (mem_union.mp h).resolve_right (fun e => nt (mem_insert_of_mem (mem_union_left _ e)))
    · exact False.elim (nt (mem_insert_of_mem (mem_union_right _ z)))
  refine ⟨a,aa,⟨b,hb,ar⟩,?_⟩
  intro d db x xa dx
  have xr := adj_mem_ball_succ G h 1 (first_reach (hs _ db)) dx
  have nx : x∉T := by
    intro xt
    rcases mem_insert.mp xt with rfl | e
    · exact noBack hl hf (by decide) (hs _ db) dx
    · exact base _ xa e
  exact mem_singleton.mp (single ▸ (show x∈U from mem_sdiff.mpr ⟨xr,nx⟩))

include hd in
theorem overfull (hl : ∀x, ¬G.Adj x x) (hf : Free G 5)
    {b y : V} (bb : b∈P.B) (ya : y∈P.A) (ny : ¬G.Adj y b) (thin : (N G y∩P.A).card≤1)
    (one : ∀ z∈P.B.erase b, ∀ a∈P.A, ¬G.Adj z a)
    (next : ∀ u∈P.A, G.Adj y u → ∃ t∈P.A, G.Adj u t) : False := by
  have ec : (P.B.erase b).card=5 := by rw [card_erase_of_mem bb,P.bc]
  have ys : N G y ⊆ P.A∪(P.B.erase b) := by
    intro x hx
    rcases mem_union.mp (P.fromA y ya hx) with e | e
    · exact mem_union_left _ e
    · have ar := (memN (G:=G)).mp hx
      exact mem_union_right _ (mem_erase.mpr ⟨fun eq => ny (eq ▸ ar),e⟩)
  obtain ⟨u,ua,row⟩ := row_split (hd y) ys thin ec
  have yu : G.Adj y u := memN.mp (row ▸ mem_insert_self _ _)
  obtain ⟨t,ta,ut⟩ := next u ua yu
  obtain ⟨z,hz,sink⟩ := sinkSmall hl hf (S:=P.B.erase b) (card_pos.mp (by omega)) ec.le
  have zsub : N G z ⊆ insert b P.C := by
    intro x hx
    have ar := (memN (G:=G)).mp hx
    rcases mem_union.mp (P.fromB z (mem_erase.mp hz).2 hx) with h | c
    · rcases mem_union.mp h with a | d
      · exact False.elim (one z hz x a ar)
      · exact mem_insert.mpr (.inl (by_contra (fun ne => sink x (mem_erase.mpr ⟨ne,d⟩) ar)))
    · exact mem_insert_of_mem c
  have zrow := eq_of_subset_of_card_le zsub (by
    have cap := card_insert_le b P.C
    have deg : (N G z).card=6 := hd z
    have := P.cc
    omega)
  have yz : G.Adj y z := memN.mp (row ▸ mem_insert_of_mem hz)
  have zz : insert b P.C ⊆ ball G y 2 := fun s hs => adj_mem_ball_succ G y 1
    (first_reach yz) (memN.mp (zrow ▸ hs))
  have bz2 : P.B∪P.C ⊆ ball G y 2 := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · by_cases e : s=b
      · exact zz (mem_insert.mpr (.inl e))
      · exact ball_mono G y (by decide : 1≤2)
          (first_reach (memN.mp (row ▸ mem_insert_of_mem (mem_erase.mpr ⟨e,h⟩))))
    · exact zz (mem_insert_of_mem h)
  have nt (x : V) (xa : x∈P.A) : x∉P.B∪P.C := by
    intro bad
    exact (mem_union.mp bad).elim (disjoint_left.mp P.ab xa) (disjoint_left.mp P.az xa)
  have uy : y ≠ u := fun e => hl u (e ▸ yu)
  have ty : y ≠ t := fun e => noBack hl hf (by decide) yu (e ▸ ut)
  have tu : u ≠ t := fun e => hl t (e ▸ ut)
  have all : insert y (insert u (insert t (P.B∪P.C))) ⊆ ball G y 2 :=
    insert_subset (self_mem_ball G y 2) (insert_subset (ball_mono G y (by decide : 1≤2) (first_reach yu))
      (insert_subset (adj_mem_ball_succ G y 1 (first_reach yu) ut) bz2))
  have cap := card_le_card all
  rw [card_insert_of_notMem (by simpa only [mem_insert,not_or] using ⟨uy,ty,nt y ya⟩),
    card_insert_of_notMem (by simpa only [mem_insert,not_or] using ⟨tu,nt u ua⟩),
    card_insert_of_notMem (nt t ta),card_union_of_disjoint P.bz,P.ballA y ya,P.bc,P.cc] at cap
  omega
end UniformLayers
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem UniformLayers.impossible (P : UniformLayers G) (hl : ∀x, ¬G.Adj x x)
    (hd : ∀x, outdegree G x=6) (hf : Free G 5) : False := by
  have da (a : V) (_ : a∈P.A) : (N G a).card=6 := hd a
  by_cases e : ∃ b∈P.B, ∃ x∈P.A, G.Adj b x
  · obtain ⟨b,bb,x,xa,bx⟩ := e
    obtain ⟨y,hy,thin⟩ := reachable_thin hl hf P.ac xa
    obtain ⟨ya,y2⟩ := mem_inter.mp hy
    have ynb : ¬G.Adj y b := not_adj_root_of_mem_ball G hl hf b (by decide : 3+1≤5)
      (prepend_ball bx 2 y2)
    apply P.overfull hd hl hf bb ya ynb thin
    · intro c hc a aa ca
      have cb := (mem_erase.mp hc).1
      have cB := (mem_erase.mp hc).2
      by_cases pos : ∀ h∈P.A, ∃ z∈P.A,G.Adj h z
      · exact cb (cycle_escape_unique hl hf P.ac P.bc da P.fromA pos cB bb ⟨a,aa,ca⟩ ⟨x,xa,bx⟩)
      push Not at pos
      obtain ⟨h,ha,sink⟩ := pos
      obtain ⟨w,_,_,only⟩ := P.forced_sources hd hl hf ha sink
      have ax : a=x := (only c cB a aa ca).trans (only b bb x xa bx).symm
      have cx : G.Adj c x := ax ▸ ca
      have ync : ¬G.Adj y c := not_adj_root_of_mem_ball G hl hf c (by decide : 3+1≤5)
        (prepend_ball cx 2 y2)
      have cover : N G y ⊆ P.A∪((P.B.erase b).erase c) := by
        intro t ht
        rcases mem_union.mp (P.fromA y ya ht) with z | z
        · exact mem_union_left _ z
        · have ar := (memN (G:=G)).mp ht
          exact mem_union_right _ (mem_erase.mpr ⟨fun eq => ync (eq ▸ ar),mem_erase.mpr ⟨fun eq => ynb (eq ▸ ar),z⟩⟩)
      have est := localBound cover
      have cap := card_le_card (inter_subset_right (s₁:=N G y) (s₂:=(P.B.erase b).erase c))
      rw [card_erase_of_mem hc,card_erase_of_mem bb,P.bc] at cap
      have deg := da y ya
      omega
    · intro u ua yu
      have unb : ¬G.Adj u b := not_adj_root_of_mem_ball G hl hf b (by decide : 4+1≤5)
        (adj_mem_ball_succ G b 3 (prepend_ball bx 2 y2) yu)
      by_contra! sink
      have row := P.sink_row hd ua sink
      exact unb (memN.mp (row ▸ bb))
  push Not at e
  have pos (h : V) (ha : h∈P.A) : ∃ z∈P.A, G.Adj h z := by
    by_contra! sink
    obtain ⟨w,wa,⟨b,bb,bw⟩,_⟩ := P.forced_sources hd hl hf ha sink
    exact e b bb w wa bw
  obtain ⟨y,ya⟩ := card_pos.mp (by rw [P.ac]; decide : 0<P.A.card)
  have thin := internalThin hl hf P.A P.ac pos y ya
  have missing : ∃ b∈P.B, ¬G.Adj y b := by
    by_contra! h
    have sub : P.B ⊆ N G y := fun t ht => memN.mpr (h t ht)
    have eq := eq_of_subset_of_card_le sub (by rw [da y ya,P.bc])
    obtain ⟨u,ua,yu⟩ := pos y ya
    exact disjoint_left.mp P.ab ua (eq ▸ memN.mpr yu)
  obtain ⟨b,bb,yb⟩ := missing
  exact P.overfull hd hl hf bb ya yb thin (fun z hz => e z (mem_erase.mp hz).2) (fun u ua _ => pos u ua)

theorem not_uniform_thirty (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6) (hf : Free G 5)
    (v : V) (two : ∀ x, (ball G x 2).card=13) (third : (layer G v 3).card=5) : False := by
  have sep := shell_disjoint (G:=G) v
  have lc := layer_size_six hl hd v
  have q := two v
  let P : UniformLayers G := ⟨N G v, layer G v 2,layer G v 3,hd v,by omega,third,sep.1,sep.2.1,sep.2.2,
    fun _ h => coverTwo hl hf (by decide) h,fun _ h => shell_cover hl hf v h,
    fun _ h => shell_hit v h,fun x _ => two x⟩
  exact P.impossible hl hd hf
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem neighbors_of_small (hl : ∀x, ¬G.Adj x x) (hd : ∀x, outdegree G x=6)
    (hf : Free G 5) (v : V) (small : (ball G v 2).card≤12) :
    (ball G v 2).card=12 ∧ ∀ a∈N G v,
      8+(layer G v 3).card ≤ (ball G a 2).card ∧
      ((layer G v 3).card=6 → 19≤(ball G a 3).card) := by
  let A := N G v
  let B := layer G v 2
  let C := layer G v 3
  have ac : A.card=6 := hd v
  have sz := layer_size_six hl hd v
  change (ball G v 2).card=7+B.card at sz
  have pos (x : V) (hx : x∈A) : ∃ y∈A,G.Adj x y := by
    have dc : (N G x).card=6 := hd x
    obtain ⟨y,hy,nb⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card<(N G x).card)
    exact ⟨_,(mem_union.mp (coverTwo hl hf (by decide) hx hy)).resolve_right nb,memN.mp hy⟩
  have thin := internalThin hl hf A ac pos
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<A.card)
  have eqb : B.card=5 := by
    have cap := localBound (coverTwo hl hf (by decide) hp)
    have ins := thin p hp
    have bcap := card_le_card (inter_subset_right (s₁:=N G p) (s₂:=B))
    have d : (N G p).card=6 := hd p
    change (N G p).card ≤ (N G p∩A).card+(N G p∩B).card at cap
    omega
  have full (x : V) (hx : x∈A) : B ⊆ N G x := by
    obtain ⟨y,_,r⟩ := row_split (hd x) (coverTwo hl hf (by decide) hx) (thin x hx) eqb
    exact r ▸ subset_insert _ _
  refine ⟨by omega,?_⟩
  intro a ha
  let S := B∪C
  have spread : S ⊆ ball G a 2 := by
    intro y hy
    rcases mem_union.mp hy with b | c
    · exact ball_mono G a (by decide : 1≤2) (adj_mem_ball_succ G a 0 (self_mem_ball G a 0) (memN.mp (full a ha b)))
    · obtain ⟨b,hb,ar⟩ := shell_hit v c
      exact adj_mem_ball_succ G a 1 (adj_mem_ball_succ G a 0 (self_mem_ball G a 0) (memN.mp (full a ha hb))) ar
  have sep := shell_disjoint (G:=G) v
  have sepAS : Disjoint A S := disjoint_union_right.mpr ⟨sep.1,sep.2.1⟩
  have sc : S.card=5+C.card := by rw [show S=B∪C from rfl,card_union_of_disjoint sep.2.2,eqb]
  have grow (k : ℕ) (hk : k≤3) : k+1≤(A∩ball G a k).card := by
    induction k with
    | zero => exact card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,self_mem_ball G a 0⟩⟩
    | succ k ih =>
      have old := ih (by omega)
      by_cases h : (A∩ball G a k).card≤5
      · have up := sink_growth hl hf A a k 1 (card_pos.mp (by omega)) h (by
          intro x hx
          obtain ⟨y,ya,ar⟩ := pos x (mem_inter.mp hx).1
          exact card_pos.mpr ⟨y,mem_inter.mpr ⟨memN.mpr ar,ya⟩⟩)
        omega
      · have cap := card_le_card (show A∩ball G a k ⊆ A∩ball G a (k+1) from
            fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,ball_mono G a (by omega) (mem_inter.mp hx).2⟩)
        omega
  have measure (k : ℕ) (hk : 2≤k) : (A∩ball G a k).card+S.card ≤ (ball G a k).card := by
    have cap := card_le_card (union_subset (inter_subset_right (s₁:=A) (s₂:=ball G a k))
      (spread.trans (ball_mono G a hk)))
    rwa [card_union_of_disjoint (sepAS.mono_left inter_subset_left)] at cap
  constructor
  · have h := measure 2 (by decide)
    have g := grow 2 (by decide)
    change 8+C.card ≤ (ball G a 2).card
    omega
  intro cc
  by_contra! short
  change C.card=6 at cc
  let U := ball G a 3 \ (A∪S)
  have inside : S ⊆ ball G a 3 := spread.trans (ball_mono G a (by decide))
  have uc : U.card≤3 := by
    let E := A∩ball G a 3
    have ed : Disjoint E S := sepAS.mono_left inter_subset_left
    have ud : Disjoint (E∪S) U := by
      apply disjoint_left.mpr
      intro x h xu
      exact (mem_sdiff.mp xu).2 ((mem_union.mp h).elim (fun e => mem_union_left _ (mem_inter.mp e).1)
        (mem_union_right _))
    have sub : (E∪S)∪U ⊆ ball G a 3 := union_subset (union_subset inter_subset_right inside) sdiff_subset
    have cap := card_le_card sub
    rw [card_union_of_disjoint ud,card_union_of_disjoint ed] at cap
    have g : 4≤E.card := grow 3 (by decide)
    omega
  have noBA {b y : V} (hb : b∈B) (hy : y∈A) : ¬G.Adj b y :=
    noBack hl hf (by decide) (memN.mp (full y hy hb))
  have noCA {c y : V} (hc : c∈C) (hy : y∈A) : ¬G.Adj c y := by
    obtain ⟨b,hb,ar⟩ := shell_hit v hc
    exact noTriangle hl hf (by decide) (memN.mp (full y hy hb)) ar
  have cover (x : S) (y : V) (ar : G.Adj x.val y) : y∈S ∨ y∈U := by
    rcases mem_union.mp x.2 with b | c
    · rcases mem_union.mp (shell_cover hl hf v b (memN.mpr ar)) with prev | z
      · rcases mem_union.mp prev with ya | yb
        · exact False.elim (noBA b ya ar)
        · exact .inl (mem_union_left _ yb)
      · exact .inl (mem_union_right _ z)
    · by_cases ys : y∈S
      · exact .inl ys
      · exact .inr (mem_sdiff.mpr ⟨adj_mem_ball_succ G a 2 (spread x.2) ar,
          fun h => (mem_union.mp h).elim (fun ya => noCA c ya ar) ys⟩)
  let : Nonempty S := (card_pos.mp (by omega : 0<S.card)).to_subtype
  let D : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
  let : DecidableRel D.Adj := fun x y => ‹DecidableRel G.Adj› x.val y.val
  have dd (x : S) : 3≤outdegree D x := by
    have h := outdegree_le_induced_add_outside G S U x (cover x)
    change outdegree G x.val ≤ outdegree D x+U.card at h
    rw [hd] at h
    omega
  have order : Fintype.card S=S.card := Fintype.card_coe _
  obtain ⟨k,hk,cycle⟩ := shen_cycle D 3 4 (by decide) (by decide) (by omega) (fun x=>hl x.val) dd
  exact hf ⟨k,by omega,OMA.CHCore.map_cycle (⟨Subtype.val,Subtype.val_injective⟩ : S ↪ V) (fun _ _ ar=>ar) cycle⟩
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
theorem order30 {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hl : ∀x, ¬G.Adj x x) (hd : ∀x, outdegree G x=6) (sz : Fintype.card V=30) :
    ∃ k≤5,HasDirectedCycleOfLength G k := by
  by_contra hf
  let q (v : V) := (ball G v 2).card
  let f (v : V) := (ball G v 3).card
  let w (v : V) := q v + f v
  let X := univ.filter (fun v : V => w v=30)
  let H := univ.filter (fun v : V => 33≤w v ∧ 19≤f v)
  have low (v : V) : 30≤w v := ball_sum_five hl hd hf v
  have upper : (∑v,w v)≤30*31 := by
    simpa only [w,q,f,sum_add_distrib,sz] using ballsTotal G (a:=2) (b:=3) (by decide) hl hf
  have link (v : V) : f v=q v+(layer G v 3).card := card_ball_succ G v 2
  have bound (v : V) (lowW : w v≤31) : q v≤13 := by
    have wi : w v=q v+f v := rfl
    have li := link v
    have small : q v≤15 := by omega
    have step := no_thin_third hl hd hf v (show (ball G v 2).card≤16 from by change q v≤16; omega)
    omega
  have into (v : V) (inX : v∈X) : N G v ⊆ H := by
    have zero : w v=30 := (mem_filter.mp inX).2
    have wi : w v=q v+f v := rfl
    have li := link v
    have qm := bound v (by omega)
    have nq : q v≠13 := by
      intro eq
      have step := third_at_thirteen hl hd hf v eq
      omega
    obtain ⟨eq,rows⟩ := neighbors_of_small hl hd hf v (show (ball G v 2).card≤12 from by change q v≤12; omega)
    change q v=12 at eq
    have cc : (layer G v 3).card=6 := by omega
    intro a ha
    obtain ⟨fs,third⟩ := rows a ha
    change 8+(layer G v 3).card≤q a at fs
    have ga : 19≤f a := third cc
    exact mem_filter.mpr ⟨mem_univ _,by change 33≤q a+f a ∧ 19≤f a; omega⟩
  have cap (a : V) (ah : a∈H) : (X.filter (fun v => G.Adj v a)).card≤11 := by
    have big : 19≤(ball G a 3).card := (mem_filter.mp ah).2.2
    have sub : X.filter (fun v => G.Adj v a) ⊆ (ball G a 3)ᶜ := by
      intro v hv
      exact mem_compl.mpr (fun bv => not_adj_root_of_mem_ball G hl hf a (by decide : 3+1≤5) bv (mem_filter.mp hv).2)
    have n := card_le_card sub
    rw [card_compl,sz] at n
    omega
  have charge : X.card*6 ≤ H.card*11 := by
    calc
      X.card*6 = ∑ v∈X, (H.filter (G.Adj v)).card := by
        rw [←show (∑ _v∈X, (6:ℕ))=X.card*6 from by simp]
        apply sum_congr rfl
        intro v hv
        have eq : H.filter (G.Adj v)=N G v := by
          ext y
          exact ⟨fun h => memN.mpr (mem_filter.mp h).2,
            fun h => mem_filter.mpr ⟨into v hv h,memN.mp h⟩⟩
        rw [eq]
        exact (hd v).symm
      _ = ∑ a∈H,(X.filter (fun v => G.Adj v a)).card := by simp only [card_filter]; rw [sum_comm]
      _ ≤ ∑ _a∈H,(11:ℕ) := sum_le_sum cap
      _ = _ := by simp
  have pay (v : V) : 31+(if v∈H then 2 else 0) ≤ w v+(if v∈X then 1 else 0) := by
    by_cases h : v∈H
    · have big : 33≤w v := (mem_filter.mp h).2.1
      simp only [if_pos h]
      omega
    · simp only [if_neg h,Nat.add_zero]
      by_cases x : v∈X
      · have hv : w v=30 := (mem_filter.mp x).2
        simp [x,hv]
      · have nv : w v≠30 := fun eq => x (mem_filter.mpr ⟨mem_univ _,eq⟩)
        have l := low v
        simp only [if_neg x,Nat.add_zero]
        omega
  have count (S : Finset V) (n : ℕ) : (∑ v : V, if v∈S then n else 0)=S.card*n := by
    rw [←sum_filter,filter_mem_eq_inter]
    simp
  have bud := sum_le_sum (s:= (univ : Finset V)) (fun v _ => pay v)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,count,sz] at bud
  have none : X.card=0 := by omega
  have above (v : V) : 31≤w v := by
    have miss : v∉X := fun hv => (card_pos.mpr ⟨v,hv⟩).ne' none
    have nv : w v≠30 := fun h => miss (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := low v
    omega
  have exactW (v : V) : w v=31 := by
    by_contra ne
    have strict := sum_lt_sum (s:=(univ : Finset V)) (fun x _=>above x)
      ⟨v,mem_univ _,lt_of_le_of_ne (above v) (Ne.symm ne)⟩
    simp only [sum_const,card_univ,smul_eq_mul,sz] at strict
    omega
  have exactQ (v : V) : q v=13 := by
    have hi := bound v (exactW v).le
    by_contra wrong
    obtain ⟨eq,rows⟩ := neighbors_of_small hl hd hf v (show (ball G v 2).card≤12 from by change q v≤12; omega)
    change q v=12 at eq
    have e : q v+f v=31 := exactW v
    have li := link v
    have dc : (N G v).card=6 := hd v
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<(N G v).card)
    have high := (rows a ha).1
    change 8+(layer G v 3).card≤q a at high
    have cap := bound a (exactW a).le
    omega
  let v : V := Classical.choice inferInstance
  have wi : q v + f v=31 := exactW v
  have qi := exactQ v
  have li := link v
  exact not_uniform_thirty hl hd hf v exactQ (by omega)
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

private theorem five_indices : ∀ i j k : Fin 5,
    (j≠i ∧ finRotate 5 j≠i ∧ finRotate 5 (finRotate 5 j)≠i) →
    (j≠finRotate 5 i ∧ finRotate 5 j≠finRotate 5 i ∧ finRotate 5 (finRotate 5 j)≠finRotate 5 i) →
    (k≠i ∧ finRotate 5 k≠i ∧ finRotate 5 (finRotate 5 k)≠i) →
    (k≠finRotate 5 i ∧ finRotate 5 k≠finRotate 5 i ∧ finRotate 5 (finRotate 5 k)≠finRotate 5 i) →
    j=k := by decide

theorem heavy_has_light (hl : ∀x, ¬G.Adj x x) (hf : Free G 4) {A : Finset V} (ac : A.card=6)
    (pos : ∀ x∈A, ∃ y∈A,G.Adj x y) {x : V} (xa : x∈A) (hi : 2≤(N G x∩A).card) :
    ∃ y∈A,G.Adj x y ∧ (N G y∩A).card≤1 := by
  classical
  let : Nonempty A := ⟨⟨x,xa⟩⟩
  let D : Digraph A := ⟨fun u v => G.Adj u.val v.val⟩
  let : DecidableRel D.Adj := fun u v => ‹DecidableRel G.Adj› u.val v.val
  have dl (u : A) : ¬D.Adj u u := hl u.val
  have pd (u : A) : 1≤outdegree D u := by
    obtain ⟨z,za,ar⟩ := pos u.val u.2
    exact card_pos.mpr ⟨⟨z,za⟩,mem_filter.mpr ⟨mem_univ _,ar⟩⟩
  obtain ⟨k,_,cy⟩ := OMA.R_opg_caccetta_haggkvist_conjecture_R1.cycle_of_min_outdegree_pos D dl pd
  have ex : ∃ k,HasDirectedCycleOfLength D k := ⟨k,cy⟩
  generalize hk : Nat.find ex = m
  obtain ⟨m2,c,ci,step⟩ : HasDirectedCycleOfLength D m := hk ▸ Nat.find_spec ex
  let f (i : Fin m) := (c i).val
  have fi : Function.Injective f := Subtype.val_injective.comp ci
  let C := univ.image f
  have cm : C.card=m := by simp [C,card_image_of_injective _ fi]
  have fA (i : Fin m) : f i∈A := (c i).2
  have sub : C ⊆ A := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact fA i
  have large : 4 < m := by
    by_contra! sm
    exact hf ⟨m,sm,m2,f,fi,step⟩
  have narrow (i : Fin m) {j : Fin m} (ar : G.Adj (f i) (f j)) : j=finRotate m i :=
    OMA.CHChord.shortest_cycle_only_successor D dl m m2 c step (fun _ h=>hk ▸ Nat.find_min' ex h) ar
  have lightC (i : Fin m) : (N G (f i)∩C).card≤1 := by
    apply (card_le_card (t:={f (finRotate m i)}) ?_).trans (by simp)
    intro u hu
    obtain ⟨ur,uc⟩ := mem_inter.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp uc
    exact mem_singleton.mpr (congrArg f (narrow i (memN.mp ur)))
  have notall : C≠A := by
    intro eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show x∈C from eq ▸ xa)
    have h := lightC i
    rw [eq] at h
    omega
  have rc := card_sdiff_of_subset sub
  have ne : C.card≠A.card := fun e => notall (eq_of_subset_of_card_le sub e.ge)
  have cap := card_le_card sub
  have mf : m=5 := by omega
  obtain ⟨q,qe⟩ := card_eq_one.mp (by omega : (A\C).card=1)
  have qa : q∈A := (mem_sdiff.mp (qe ▸ mem_singleton_self _)).1
  have inC (u : V) (ua : u∈A) (uq : u≠q) : u∈C := by
    by_contra nc
    exact uq (mem_singleton.mp (qe ▸ (mem_sdiff.mpr ⟨ua,nc⟩)))
  have light (i : Fin m) (ar : ¬G.Adj (f i) q) : (N G (f i)∩A).card≤1 := by
    apply (card_le_card (t:=N G (f i)∩C) ?_).trans (lightC i)
    intro u hu
    obtain ⟨hn,ha⟩ := mem_inter.mp hu
    have ed := (memN (G:=G)).mp hn
    exact mem_inter.mpr ⟨hn,inC u ha (fun e=>ar (e ▸ ed))⟩
  have target {w : V} (wa : w∈A) (ar : G.Adj q w) : ∃ i : Fin m, f i=w := by
    obtain ⟨i,_,e⟩ := mem_image.mp (inC w wa (fun h=>hl q (h ▸ ar)))
    exact ⟨i,e⟩
  by_cases xq : x=q
  · subst x
    obtain ⟨w,wa,ar⟩ := pos q qa
    obtain ⟨i,rfl⟩ := target wa ar
    exact ⟨_,wa,ar,light i (noBack hl hf (by decide) ar)⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp (inC x xa xq)
  have iq : G.Adj (f i) q := by
    by_contra neg
    have t := light i neg
    omega
  by_cases qlow : (N G q∩A).card≤1
  · exact ⟨q,qa,iq,qlow⟩
  refine ⟨_,fA _,step i,light _ ?_⟩
  intro sq
  apply qlow
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨j,rfl⟩ := target (mem_inter.mp hu).2 (memN.mp (mem_inter.mp hu).1)
  obtain ⟨k,rfl⟩ := target (mem_inter.mp hv).2 (memN.mp (mem_inter.mp hv).1)
  have avoid (t l : Fin m) (qt : G.Adj q (f t)) (lq : G.Adj (f l) q) :
      t≠l ∧ finRotate m t≠l ∧ finRotate m (finRotate m t)≠l := by
    have one := adj_mem_ball_succ G q 0 (self_mem_ball G q 0) qt
    have two := adj_mem_ball_succ G q 1 one (show G.Adj _ _ from step t)
    have three := adj_mem_ball_succ G q 2 two (show G.Adj _ _ from step (finRotate m t))
    exact ⟨fun e => noBack hl hf (by decide) qt (e ▸ lq),
      fun e => not_adj_root_of_mem_ball G hl hf q (by decide : 2+1≤4) two (e ▸ lq),
      fun e => not_adj_root_of_mem_ball G hl hf q (by decide : 3+1≤4) three (e ▸ lq)⟩
  have qj := (memN (G:=G)).mp (mem_inter.mp hu).1
  have qk := (memN (G:=G)).mp (mem_inter.mp hv).1
  have index : ∀ (i j k : Fin m),
      (j≠i ∧ finRotate m j≠i ∧ finRotate m (finRotate m j)≠i) →
      (j≠finRotate m i ∧ finRotate m j≠finRotate m i ∧ finRotate m (finRotate m j)≠finRotate m i) →
      (k≠i ∧ finRotate m k≠i ∧ finRotate m (finRotate m k)≠i) →
      (k≠finRotate m i ∧ finRotate m k≠finRotate m i ∧ finRotate m (finRotate m k)≠finRotate m i) → j=k := by rw [mf]; exact five_indices
  exact congrArg f (index i j k (avoid j i qj iq) (avoid j _ qj sq)
    (avoid k i qk iq) (avoid k _ qk sq))
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

structure Tight24 (G : Digraph V) [DecidableRel G.Adj] where
  A : Finset V
  B : Finset V
  X : Finset V
  ac : A.card=6
  bc : B.card=5
  ab : Disjoint A B
  ax : Disjoint A X
  bx : Disjoint B X
  arow : ∀ a∈A, N G a⊆A∪B
  brow : ∀ b∈B, N G b⊆B∪X
  hit : ∀ x∈X, ∃ b∈B,G.Adj b x

theorem six_four_lower (hl : ∀x, ¬G.Adj x x) (hd : ∀x, outdegree G x=6)
    (hf : Free G 4) (v : V) : 12≤(ball G v 2).card := by
  by_contra! bad
  let A := N G v
  have ac : A.card=6 := hd v
  let : Nonempty A := (card_pos.mp (by omega : 0<A.card)).to_subtype
  let D : Digraph A := ⟨fun x y=>G.Adj x.val y.val⟩
  let : DecidableRel D.Adj := fun x y=>‹DecidableRel G.Adj› x.val y.val
  have lc := layer_size_six hl hd v
  have dd (x : A) : 2≤outdegree D x := by
    have h := outdegree_le_induced_add_outside G A (layer G v 2) x (fun _ ar =>
      mem_union.mp (coverTwo hl hf (by decide) x.2 (memN.mpr ar)))
    change outdegree G x.val≤outdegree D x+(layer G v 2).card at h
    rw [hd] at h
    omega
  have order : Fintype.card A=A.card := Fintype.card_coe _
  obtain ⟨k,hk,cy⟩ := shen_cycle D 2 3 (by decide) (by decide) (by omega) (fun x=>hl x.val) dd
  exact hf ⟨k,by omega,OMA.CHCore.map_cycle (⟨Subtype.val,Subtype.val_injective⟩ : A ↪ V) (fun _ _ ar=>ar) cy⟩

theorem tight_profile (hl : ∀x, ¬G.Adj x x) (hd : ∀x, outdegree G x=6)
    (hf : Free G 4) (v : V) (tight : (ball G v 2).card=12) :
    ∃ P : Tight24 G, P.A=N G v := by
  let A := N G v
  let B := layer G v 2
  let X := layer G v 3
  have ac : A.card=6 := hd v
  have bc : B.card=5 := by have eq := layer_size_six hl hd v; change (layer G v 2).card=5; omega
  have cover (a : V) (ha : a∈A) : N G a⊆A∪B := coverTwo hl hf (by decide) ha
  have pos (a : V) (ha : a∈A) : ∃ t∈A, G.Adj a t := by
    have d : (N G a).card=6 := hd a
    obtain ⟨t,ht,nb⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card<(N G a).card)
    exact ⟨t,(mem_union.mp (cover a ha ht)).resolve_right nb,memN.mp ht⟩
  have need (a : V) (ha : a∈A) (b : V) (hb : b∈B) (nb : ¬G.Adj a b) : 2≤(N G a∩A).card := by
    have sub : N G a ⊆ A∪(B.erase b) := by
      intro z hz
      have ar := (memN (G:=G)).mp hz
      exact (mem_union.mp (cover a ha hz)).elim (mem_union_left _)
        (fun h => mem_union_right _ (mem_erase.mpr ⟨fun e=>nb (e ▸ ar),h⟩))
    have cap := localBound sub
    have up := card_le_card (inter_subset_right (s₁:=N G a) (s₂:=B.erase b))
    rw [card_erase_of_mem hb,bc] at up
    have dg : (N G a).card=6 := hd a
    omega
  have noBA (b : V) (hb : b∈B) (a : V) (ha : a∈A) (ba : G.Adj b a) : False := by
    have heavy := need a ha b hb (noBack hl hf (by decide) ba)
    obtain ⟨y,ya,ay,thin⟩ := heavy_has_light hl hf ac pos ha heavy
    have hi := need y ya b hb (noTriangle hl hf (by decide) ba ay)
    omega
  have fromB (b : V) (bb : b∈B) : N G b ⊆ B∪X := by
    have bv : b∈ball G v 2 := mem_union_right _ bb
    intro y hy
    have ar := (memN (G:=G)).mp hy
    rcases mem_union.mp (adj_mem_ball_succ G v 2 bv ar) with h | h
    · rcases mem_union.mp h with h | h
      · change y∈ball G v 1 at h
        rw [firstBall hl] at h
        rcases mem_insert.mp h with rfl | ha
        · exact False.elim (not_adj_root_of_mem_ball G hl hf y (by decide : 2+1≤4) bv ar)
        · exact False.elim (noBA b bb y ha ar)
      · exact mem_union_left _ h
    · exact mem_union_right _ h
  have d := shell_disjoint (G:=G) v
  exact ⟨⟨A,B,X,ac,bc,d.1,d.2.1,d.2.2,cover,fromB,fun _ hx =>shell_hit v hx⟩,rfl⟩
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

def flow (A B : Finset V) := ∑ x∈A, (B.filter (G.Adj x)).card

theorem flow_transpose (A B : Finset V) : flow G A B = ∑ y∈B,(A.filter (fun x=>G.Adj x y)).card := by
  unfold flow
  simp only [card_filter]
  rw [sum_comm]

theorem oriented_inside (hl : ∀ x, ¬G.Adj x x) {K : ℕ} (hf : Free G K) (kg : 2≤K)
    (S : Finset V) : 2*flow G S S ≤ S.card*(S.card-1) := by
  have h (x : V) (hx : x∈S) :
      (S.filter (G.Adj x)).card+(S.filter (fun y=>G.Adj y x)).card≤S.card-1 := by
    have d : Disjoint (S.filter (G.Adj x)) (S.filter (fun y=>G.Adj y x)) := disjoint_left.mpr
      (fun _ a b=>noBack hl hf kg (mem_filter.mp a).2 (mem_filter.mp b).2)
    have sub : S.filter (G.Adj x) ∪ S.filter (fun y=>G.Adj y x) ⊆ S.erase x := by
      intro y hy
      rcases mem_union.mp hy with o | i
      · obtain ⟨ys,ar⟩ := mem_filter.mp o
        exact mem_erase.mpr ⟨fun e=>hl x (e ▸ ar),ys⟩
      · obtain ⟨ys,ar⟩ := mem_filter.mp i
        exact mem_erase.mpr ⟨fun e=>hl x (e ▸ ar),ys⟩
    have le := card_le_card sub
    rwa [card_union_of_disjoint d,card_erase_of_mem hx] at le
  have rows := sum_le_sum h
  rw [sum_add_distrib,←flow_transpose G S S] at rows
  simpa [flow,two_mul] using rows

theorem concentrated (hl : ∀ x, ¬G.Adj x x) {K : ℕ} (hf : Free G K) (kg : 2≤K)
    (hd : ∀x, outdegree G x=6) {S T : Finset V} (st : S⊆T) (toT : ∀x∈S,N G x⊆T) :
    2*(S.card*6) ≤ S.card*(S.card-1)+2*(S.card*(T.card-S.card)) := by
  have each (x : V) (hx : x∈S) : 6≤(S.filter (G.Adj x)).card+(T.card-S.card) := by
    have sub : N G x ⊆ S.filter (G.Adj x) ∪ (T\S) := by
      intro y hy
      by_cases ys : y∈S
      · exact mem_union_left _ (mem_filter.mpr ⟨ys,memN.mp hy⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨toT x hx hy,ys⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset st] at h
    exact (hd x) ▸ h
  have total := sum_le_sum each
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at total
  change S.card*6≤flow G S S+S.card*(T.card-S.card) at total
  have cap := oriented_inside G hl hf kg S
  omega

theorem eight_targets (hl : ∀x, ¬G.Adj x x) {K : ℕ} (hf : Free G K) (kg : 2≤K)
    (hd : ∀x, outdegree G x=6) (sz : Fintype.card V=24)
    (H : Finset V) (toH : ∀x∈Hᶜ,N G x⊆H) : 8≤H.card := by
  by_contra! small
  let T := Hᶜ
  have tc : T.card=24-H.card := by simp [T,card_compl,sz]
  have split (x : V) : 6=(H.filter (G.Adj x)).card+(T.filter (G.Adj x)).card := by
    have dis : Disjoint (H.filter (G.Adj x)) (T.filter (G.Adj x)) := disjoint_left.mpr
      (fun _ h t=>(mem_compl.mp (mem_filter.mp t).1) (mem_filter.mp h).1)
    rw [←card_union_of_disjoint dis]
    have eq : H.filter (G.Adj x)∪T.filter (G.Adj x)=N G x := by ext y; simp [T,N]; tauto
    rw [eq]
    exact (hd x).symm
  have eq := sum_congr (s₁:=H) rfl (fun x _=>split x)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at eq
  change H.card*6=flow G H H+flow G H T at eq
  have within := oriented_inside G hl hf kg H
  have inCap (t : V) (ht : t∈T) : (H.filter (fun y=>G.Adj y t)).card+6≤H.card := by
    have dis : Disjoint (H.filter (fun y=>G.Adj y t)) (N G t) := disjoint_left.mpr
      (fun _ i o => noBack hl hf kg (mem_filter.mp i).2 (memN.mp o))
    have sub := card_le_card (union_subset (filter_subset (fun y=>G.Adj y t) H) (toH t ht))
    rw [card_union_of_disjoint dis,show (N G t).card=6 from hd t] at sub
    exact sub
  have cross := sum_le_sum inCap
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←flow_transpose G H T] at cross
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0<T.card)
  have lower := inCap t ht
  have cases : H.card=6 ∨ H.card=7 := by omega
  rcases cases with h|h <;> rw [h] at tc eq within cross <;> norm_num at tc <;> rw [tc] at cross <;> omega
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem five_rows (hl : ∀x, ¬G.Adj x x) (hd : ∀x, outdegree G x=6) (hf : Free G 4)
    {B X : Finset V} (bc : B.card=5) (cover : ∀b∈B, N G b⊆B∪X) :
    6≤X.card ∨ (X.card=5 ∧ ∀b∈B,∃s∈B,N G b=insert s X) := by
  by_cases big : 6≤X.card
  · exact .inl big
  have pos (b : V) (hb : b∈B) : ∃ s∈B,G.Adj b s := by
    have d : (N G b).card=6 := hd b
    obtain ⟨s,hs,ns⟩ := exists_mem_notMem_of_card_lt_card (by omega : X.card<(N G b).card)
    exact ⟨_,(mem_union.mp (cover b hb hs)).resolve_right ns,memN.mp hs⟩
  have thin := internalThin hl hf B bc pos
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0<B.card)
  have d : (N G b).card=6 := hd b
  have cap := localBound (cover b hb)
  have it := thin b hb
  have ext := card_le_card (inter_subset_right (s₁:=N G b) (s₂:=X))
  have xc : X.card=5 := by omega
  exact .inr ⟨xc,fun z hz=>row_split (hd z) (cover z hz) (thin z hz) xc⟩

theorem three_parts (A B X F : Finset V) (ab : Disjoint A B) (ax : Disjoint A X) (bx : Disjoint B X) :
    (F∩A).card+(F∩B).card+(F∩X).card≤F.card := by
  have pab : Disjoint (F∩A) (F∩B) := ab.mono inter_subset_right inter_subset_right
  have px : Disjoint ((F∩A)∪(F∩B)) (F∩X) := disjoint_union_left.mpr
    ⟨ax.mono inter_subset_right inter_subset_right,bx.mono inter_subset_right inter_subset_right⟩
  have tot := card_le_card (union_subset (union_subset (inter_subset_left (s₁:=F) (s₂:=A))
      (inter_subset_left (s₁:=F) (s₂:=B))) (inter_subset_left (s₁:=F) (s₂:=X)))
  rwa [card_union_of_disjoint px,card_union_of_disjoint pab] at tot

namespace Tight24
variable (P : Tight24 G) (hl : ∀x, ¬G.Adj x x) (hd : ∀x,outdegree G x=6) (hf : Free G 4)

include hd in
theorem posA (a : V) (ha : a∈P.A) : ∃ y∈P.A, G.Adj a y := by
  have dg : (N G a).card=6 := hd a
  obtain ⟨y,hy,no⟩ := exists_mem_notMem_of_card_lt_card (by rw [P.bc,dg]; decide : P.B.card<(N G a).card)
  exact ⟨y,(mem_union.mp (P.arow a ha hy)).resolve_right no,memN.mp hy⟩

include hl hd in
theorem hitB (a : V) (ha : a∈P.A) : ∃ b∈P.B,G.Adj a b := by
  by_contra! no
  have sub : N G a⊆P.A.erase a := by
    intro t ht
    have ar := (memN (G:=G)).mp ht
    exact mem_erase.mpr ⟨fun e=>hl a (e ▸ ar),(mem_union.mp (P.arow a ha ht)).resolve_right (fun b=>no t b ar)⟩
  have h := card_le_card sub
  rw [card_erase_of_mem ha,P.ac,show (N G a).card=6 from hd a] at h
  omega

include hl hd hf in
theorem row_bounds (a : V) (ha : a∈P.A) : 13≤(ball G a 2).card ∧
    (6≤P.X.card → (N G a∩P.A).card≤4 → 14≤(ball G a 2).card) := by
  let I := N G a∩P.A
  let J := N G a∩P.B
  let F := ball G a 2
  have dg : (N G a).card=6 := hd a
  have sum : I.card+J.card=6 := by
    have de : Disjoint I J := P.ab.mono inter_subset_right inter_subset_right
    rw [←card_union_of_disjoint de]
    have eq : I∪J=N G a := by
      apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
      intro t ht
      exact (mem_union.mp (P.arow a ha ht)).elim (fun e=>mem_union_left _ (mem_inter.mpr ⟨ht,e⟩))
        (fun e=>mem_union_right _ (mem_inter.mpr ⟨ht,e⟩))
    rwa [eq]
  have one {t : V} (ar : G.Adj a t) : t∈ball G a 1 := adj_mem_ball_succ G a 0 (self_mem_ball G a 0) ar
  have fst {t : V} (ar : G.Adj a t) : t∈F := ball_mono G a (by decide : 1≤2) (one ar)
  have two {t u : V} (ar : G.Adj a t) (edge : G.Adj t u) : u∈F := adj_mem_ball_succ G a 1 (one ar) edge
  have ai : a∉I := fun h=>hl a (memN.mp (mem_inter.mp h).1)
  have sub : insert a I ⊆ F∩P.A := by
    apply insert_subset (mem_inter.mpr ⟨self_mem_ball G a 2,ha⟩)
    exact fun _ h=>mem_inter.mpr ⟨fst (memN.mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
  have base := card_le_card sub
  rw [card_insert_of_notMem ai] at base
  obtain ⟨u,ua,au⟩ := P.posA hd a ha
  have non : I.Nonempty := ⟨u,mem_inter.mpr ⟨memN.mpr au,ua⟩⟩
  have extra (ic : I.card≤4) : I.card+2≤(F∩P.A).card := by
    obtain ⟨w,wi,sink⟩ := sinkSmall hl hf non ic
    obtain ⟨t,ta,wt⟩ := P.posA hd w (mem_inter.mp wi).2
    have aw := (memN (G:=G)).mp (mem_inter.mp wi).1
    have nt : t∉insert a I := fun h => (mem_insert.mp h).elim
      (fun e=>noBack hl hf (by decide) aw (e ▸ wt)) (fun ti=>sink t ti wt)
    have cov := card_le_card (insert_subset (mem_inter.mpr ⟨two aw wt,ta⟩) sub)
    rwa [card_insert_of_notMem nt,card_insert_of_notMem ai] at cov
  have light (z : V) (za : z∈P.A) (lo : (N G z∩P.A).card≤1) : P.B ⊆ N G z := by
    obtain ⟨s,_,r⟩ := row_split (hd z) (P.arow z za) lo P.bc
    exact r ▸ subset_insert _ _
  have parts := three_parts P.A P.B P.X F P.ab P.ax P.bx
  by_cases low : I.card≤1
  · have allB := light a ha low
    have bi := card_le_card (show P.B ⊆ F∩P.B from fun _ h=>mem_inter.mpr ⟨fst (memN.mp (allB h)),h⟩)
    have xi := card_le_card (show P.X ⊆ F∩P.X from fun t h=>by
      obtain ⟨b,hb,ar⟩ := P.hit t h
      exact mem_inter.mpr ⟨two (memN.mp (allB hb)) ar,h⟩)
    have x5 : 5≤P.X.card := by rcases five_rows hl hd hf P.bc P.brow with h|⟨h,_⟩ <;> omega
    have e := extra (by omega)
    have ip := card_pos.mpr non
    have bc := P.bc
    change 13≤F.card ∧ (6≤P.X.card → I.card≤4 → 14≤F.card)
    omega
  obtain ⟨s,sa,as',l⟩ := heavy_has_light hl hf P.ac (P.posA hd) ha (by change 2≤I.card; omega)
  have allB := light s sa l
  have bi := card_le_card (show P.B⊆F∩P.B from fun _ h=>mem_inter.mpr ⟨two as' (memN.mp (allB h)),h⟩)
  obtain ⟨t,tb,at'⟩ := P.hitB hl hd a ha
  obtain ⟨z,zj,sink⟩ := sinkSmall hl hf (S:=J) ⟨t,mem_inter.mpr ⟨memN.mpr at',tb⟩⟩ (by omega)
  have az := (memN (G:=G)).mp (mem_inter.mp zj).1
  have zsub : N G z ⊆ (P.B\J) ∪ (F∩P.X) := by
    intro z' hh
    have ar := (memN (G:=G)).mp hh
    rcases mem_union.mp (P.brow z (mem_inter.mp zj).2 hh) with zb | zx
    · exact mem_union_left _ (mem_sdiff.mpr ⟨zb,fun j=>sink z' j ar⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨two az ar,zx⟩)
  have cap := (card_le_card zsub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (show J⊆P.B from inter_subset_right),P.bc,show (N G z).card=6 from hd z] at cap
  have bc := P.bc
  change 13≤F.card ∧ (6≤P.X.card → I.card≤4 → 14≤F.card)
  constructor
  · omega
  · intro _ h
    have := extra h
    omega
end Tight24
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1
namespace OMA.SixCycleBound
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

theorem Tight24.impossible (P : Tight24 G) (hl : ∀x, ¬G.Adj x x)
    (hd : ∀x,outdegree G x=6) (hf : Free G 4) (sz : Fintype.card V=24)
    (J : Finset V) (jc : J.card≤4) (wide : ∀ x, 14≤(ball G x 2).card → x∈J) : False := by
  have terr (x : V) (xa : x∈P.A) : (N G x∩P.A) ⊆ P.A.erase x := by
    intro y hy
    have ar := (memN (G:=G)).mp (mem_inter.mp hy).1
    exact mem_erase.mpr ⟨fun e=>hl x (e ▸ ar),(mem_inter.mp hy).2⟩
  obtain big | ⟨xc,rows⟩ := five_rows hl hd hf P.bc P.brow
  · let E := P.A.filter (fun a=>(N G a∩P.A).card>4)
    have full (x : V) (hx : x∈E) : P.A.erase x ⊆ N G x := by
      obtain ⟨xa,k⟩ := mem_filter.mp hx
      have eq := eq_of_subset_of_card_le (terr x xa) (by rw [card_erase_of_mem xa,P.ac]; omega)
      exact eq ▸ inter_subset_left
    have ec : E.card≤1 := by
      apply card_le_one.mpr
      intro a ha b hb
      by_contra ne
      have ab := (memN (G:=G)).mp (full a ha (mem_erase.mpr ⟨Ne.symm ne,(mem_filter.mp hb).1⟩))
      have ba := (memN (G:=G)).mp (full b hb (mem_erase.mpr ⟨ne,(mem_filter.mp ha).1⟩))
      exact noBack hl hf (by decide) ab ba
    have sub : P.A\E ⊆ J := by
      intro a ha
      obtain ⟨xa,na⟩ := mem_sdiff.mp ha
      exact wide a ((P.row_bounds hl hd hf a xa).2 big (by_contra fun h=>na (mem_filter.mpr ⟨xa,by omega⟩)))
    have cap := card_le_card sub
    rw [card_sdiff_of_subset (show E⊆P.A from filter_subset _ P.A),P.ac] at cap
    omega
  have bX (b : V) (hb : b∈P.B) : P.X⊆N G b := by
    obtain ⟨s,_,r⟩ := rows b hb
    exact r ▸ subset_insert _ _
  let Y := (P.X.biUnion (N G)) \ P.X
  have yp (y : V) (hy : y∈Y) : ∃x∈P.X,G.Adj x y := by
    obtain ⟨x,hx,ar⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    exact ⟨x,hx,memN.mp ar⟩
  have xy : Disjoint P.X Y := disjoint_left.mpr (fun _ hx hy=>(mem_sdiff.mp hy).2 hx)
  have by' : Disjoint P.B Y := by
    apply disjoint_left.mpr
    intro b hb hy
    obtain ⟨x,hx,xb⟩ := yp b hy
    exact noBack hl hf (by decide) (memN.mp (bX b hb hx)) xb
  have ay : Disjoint P.A Y := by
    apply disjoint_left.mpr
    intro a ha hy
    obtain ⟨x,hx,xa⟩ := yp a hy
    obtain ⟨b,hb,ab⟩ := P.hitB hl hd a ha
    exact noTriangle hl hf (by decide) ab (memN.mp (bX b hb hx)) xa
  have cover (x : V) (hx : x∈P.X) : N G x ⊆ P.X∪Y := by
    intro y hy
    by_cases h : y∈P.X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,h⟩)
  obtain ybig | ⟨yc,xrows⟩ := five_rows hl hd hf xc cover
  · have bj : P.B ⊆ J := by
      intro b hb
      obtain ⟨s,sb,br⟩ := rows b hb
      obtain ⟨t,tb,sr⟩ := rows s sb
      have bs : G.Adj b s := memN.mp (br ▸ mem_insert_self _ _)
      have st : G.Adj s t := memN.mp (sr ▸ mem_insert_self _ _)
      let F := ball G b 2
      have one {u : V} (ar : G.Adj b u) : u∈ball G b 1 := adj_mem_ball_succ G b 0 (self_mem_ball G b 0) ar
      have sub : insert b (insert s {t}) ⊆ F∩P.B := insert_subset
        (mem_inter.mpr ⟨self_mem_ball G b 2,hb⟩) (insert_subset
          (mem_inter.mpr ⟨ball_mono G b (by decide : 1≤2) (one bs),sb⟩) (singleton_subset_iff.mpr
            (mem_inter.mpr ⟨adj_mem_ball_succ G b 1 (one bs) st,tb⟩)))
      have i := card_le_card sub
      have ns : b≠s := fun e=>hl s (e ▸ bs)
      have nt : b≠t := fun e=>noBack hl hf (by decide) bs (e ▸ st)
      have nu : s≠t := fun e=>hl t (e ▸ st)
      simp [ns,nt,nu] at i
      have xs := card_le_card (show P.X⊆F∩P.X from fun x hx=>mem_inter.mpr
        ⟨ball_mono G b (by decide : 1≤2) (one (memN.mp (bX b hb hx))),hx⟩)
      have ys := card_le_card (show Y⊆F∩Y from fun y hy=>by
        obtain ⟨x,hx,ar⟩ := yp y hy
        exact mem_inter.mpr ⟨adj_mem_ball_succ G b 1 (one (memN.mp (bX b hb hx))) ar,hy⟩)
      have mix := three_parts P.B P.X Y F P.bx by' xy
      apply wide b
      change 14≤F.card
      omega
    have cap := card_le_card bj
    rw [P.bc] at cap
    omega
  let R := ((P.A∪P.B)∪P.X)ᶜ
  have rc : R.card=8 := by
    rw [show R=((P.A∪P.B)∪P.X)ᶜ from rfl,card_compl,
      card_union_of_disjoint (disjoint_union_left.mpr ⟨P.ax,P.bx⟩),card_union_of_disjoint P.ab,P.ac,P.bc,xc,sz]
  have yr : Y⊆R := by
    intro y hy
    exact mem_compl.mpr (fun h=> (mem_union.mp h).elim
      (fun ab=>(mem_union.mp ab).elim (fun a=>disjoint_left.mp ay a hy) (fun b=>disjoint_left.mp by' b hy))
      (fun x=>disjoint_left.mp xy x hy))
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<P.X.card)
  obtain ⟨_,_,r⟩ := xrows x hx
  have xyArc (y : V) (hy : y∈Y) : G.Adj x y := memN.mp (r ▸ mem_insert_of_mem hy)
  have yrow (y : V) (hy : y∈Y) : N G y⊆R := by
    intro t ht
    have yt := (memN (G:=G)).mp ht
    apply mem_compl.mpr
    intro inc
    rcases mem_union.mp inc with prev | xt
    · rcases mem_union.mp prev with ta | tb
      · obtain ⟨b,hb,ar⟩ := P.hitB hl hd t ta
        have bb := adj_mem_ball_succ G t 0 (self_mem_ball G t 0) ar
        have xx := adj_mem_ball_succ G t 1 bb (memN.mp (bX b hb hx))
        exact not_adj_root_of_mem_ball G hl hf t (by decide : 3+1≤4) (adj_mem_ball_succ G t 2 xx (xyArc y hy)) yt
      · exact noTriangle hl hf (by decide) (memN.mp (bX t tb hx)) (xyArc y hy) yt
    · obtain ⟨_,_,tr⟩ := xrows t xt
      exact noBack hl hf (by decide) (memN.mp (tr ▸ mem_insert_of_mem hy)) yt
  have cap := concentrated G hl hf (by decide) hd yr yrow
  rw [rc,yc] at cap
  omega
end OMA.SixCycleBound
end

section
open Finset OMA.SixInputs OMA.S_opg_caccetta_haggkvist_conjecture
namespace OMA.SixCycleBound
theorem order24 {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hl : ∀x, ¬G.Adj x x) (hd : ∀x, outdegree G x=6) (sz : Fintype.card V=24) :
    ∃ k≤4,HasDirectedCycleOfLength G k := by
  by_contra hf
  let q (v : V) := (ball G v 2).card
  let H := univ.filter (fun v : V=>13≤q v)
  let J := univ.filter (fun v : V=>14≤q v)
  have lo (v : V) : 12≤q v := six_four_lower hl hd hf v
  have total := ballsTotal G (a:=2) (b:=2) (by decide) hl hf
  change (∑v,q v)+(∑v,q v)≤Fintype.card V*(Fintype.card V+1) at total
  rw [sz] at total
  have tight (t : V) (nt : t∉H) : q t=12 := by
    have l := lo t
    have h : ¬13≤q t := fun g=>nt (mem_filter.mpr ⟨mem_univ _,g⟩)
    omega
  have into (t : V) (ht : t∈Hᶜ) : N G t⊆H := by
    obtain ⟨P,pa⟩ := tight_profile hl hd hf t (tight t (mem_compl.mp ht))
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(P.row_bounds hl hd hf a (pa ▸ ha)).1⟩
  have many := eight_targets G hl hf (by decide) hd sz H into
  have budget (v : V) : 12+(if v∈H then 1 else 0)+(if v∈J then 1 else 0)≤q v := by
    by_cases h : v∈H <;> by_cases j : v∈J <;> simp only [h,j,if_true,if_false,Nat.add_zero] <;>
      first | exact (mem_filter.mp j).2 | exact (mem_filter.mp h).2 | exact lo v |
        exact (show 14≤q v from (mem_filter.mp j).2).trans' (by decide)
  have count (S : Finset V) : (∑v : V,if v∈S then 1 else 0)=S.card := by
    rw [←sum_filter,filter_mem_eq_inter]
    simp
  have sum := sum_le_sum (s:=(univ : Finset V)) (fun v _=>budget v)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,count,sz] at sum
  have few : J.card≤4 := by omega
  obtain ⟨t,nt⟩ : ∃ t,t∉H := by
    by_contra! all
    have e : H=univ := eq_univ_of_forall all
    rw [e,card_univ,sz] at sum
    omega
  obtain ⟨P,_⟩ := tight_profile hl hd hf t (tight t nt)
  exact P.impossible hl hd hf sz J few (fun _ h=>mem_filter.mpr ⟨mem_univ _,h⟩)
end OMA.SixCycleBound
end

namespace OMA.SixCycleBound

theorem core_of_triangle (tri : Regular18) : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1.H4 := by
  classical
  apply h4_of_four
  exact ⟨tri, fun _ _ _ _ _ sz hl hd => order24 hl hd sz,
    fun _ _ _ _ _ sz hl hd => order30 hl hd sz, fun _ _ _ _ _ sz hl hd => order36 hl hd sz.le⟩

end OMA.SixCycleBound

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.SixInputs
namespace OMA.SixCycleBound

def rootLabel (i : Fin 18) : Fin 4 :=
  if i=0 then 0 else if i.val≤6 then 1 else if i.val≤12 then 2 else 3

/-- Label a putative regular order-18 counterexample by its root, outgoing,
incoming, and remaining vertices. The two six-element blocks have no arcs
from the outgoing block to the incoming block. -/
theorem root_partition {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6)
    (hf : Free G 3) (n : Fintype.card V=18) (w : V) :
    ∃ e : Fin 18 ≃ V, e 0=w ∧
      (∀ i, G.Adj w (e i) ↔ rootLabel i=1) ∧ (∀ i, G.Adj (e i) w ↔ rootLabel i=2) ∧
      ∀ i j, rootLabel i=1 → rootLabel j=2 → ¬G.Adj (e i) (e j) := by
  classical
  let tag (x : V) : Fin 4 := if x=w then 0 else if G.Adj w x then 1 else if G.Adj x w then 2 else 3
  have zero (x : V) : tag x=0 ↔ x=w := by
    by_cases eq : x=w <;> by_cases a : G.Adj w x <;> by_cases b : G.Adj x w <;> simp [tag,eq,a,b]
  have one (x : V) : tag x=1 ↔ G.Adj w x := by
    by_cases eq : x=w
    · subst x; simp [tag,hl]
    by_cases a : G.Adj w x <;> by_cases b : G.Adj x w <;> simp [tag,eq,a,b]
  have two (x : V) : tag x=2 ↔ G.Adj x w := by
    by_cases eq : x=w
    · subst x; simp [tag,hl]
    by_cases a : G.Adj w x
    · have b := noBack hl hf (by decide) a
      simp [tag,eq,a,b]
    · by_cases b : G.Adj x w <;> simp [tag,eq,a,b]
  let m (c : Fin 4) := Fintype.card {x : V // tag x=c}
  have m0 : m 0=1 := by
    change Fintype.card {x : V // tag x=0} = 1
    rw [Fintype.card_subtype]
    have singleton : (univ.filter (fun x => tag x=0)) = {w} := by ext x; simp [zero]
    rw [singleton, card_singleton]
  have m1 : m 1=6 := by
    change Fintype.card {x : V // tag x=1} = 6
    rw [Fintype.card_subtype]
    simpa only [one, outdegree] using hd w
  have m2 : m 2=6 := by
    change Fintype.card {x : V // tag x=2} = 6
    rw [Fintype.card_subtype]
    simpa only [two] using order18_indegrees hl hd hf n w
  have m3 : m 3=5 := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv tag)
    rw [Fintype.card_sigma,n] at h
    change ∑ c : Fin 4, m c = 18 at h
    rw [Fin.sum_univ_four,m0,m1,m2] at h
    omega
  have counts (c : Fin 4) : Fintype.card {i : Fin 18 // rootLabel i=c}=m c := by
    fin_cases c
    · change Fintype.card {i : Fin 18 // rootLabel i=0}=m 0
      rw [m0]; decide +kernel
    · change Fintype.card {i : Fin 18 // rootLabel i=1}=m 1
      rw [m1]; decide +kernel
    · change Fintype.card {i : Fin 18 // rootLabel i=2}=m 2
      rw [m2]; decide +kernel
    · change Fintype.card {i : Fin 18 // rootLabel i=3}=m 3
      rw [m3]; decide +kernel
  let h (c : Fin 4) : {i : Fin 18 // rootLabel i=c} ≃ {x : V // tag x=c} := Fintype.equivOfCardEq (counts c)
  let e := (Equiv.sigmaFiberEquiv rootLabel).symm.trans ((Equiv.sigmaCongrRight h).trans (Equiv.sigmaFiberEquiv tag))
  have he (i : Fin 18) : tag (e i) = rootLabel i := (h (rootLabel i) ⟨i,rfl⟩).2
  have hout (i : Fin 18) : G.Adj w (e i) ↔ rootLabel i=1 := (one _).symm.trans (by rw [he])
  have hin (i : Fin 18) : G.Adj (e i) w ↔ rootLabel i=2 := (two _).symm.trans (by rw [he])
  exact ⟨e,(zero _).mp (he 0),hout,hin,fun i j hi hj a => noTriangle hl hf (by decide) ((hout i).mpr hi) a ((hin j).mpr hj)⟩

end OMA.SixCycleBound
end

section
open Finset
namespace OMA.SixCycleBound.Cert
abbrev E := ℕ → ℕ → Bool
def ar (i j : ℕ) := 18*i+j
def bit (t i j k : ℕ) := 324+(((t*18+i)*19+j)*8+k)
def edge (e : E) (t i j : ℕ) : Bool := if t=0 then e i j else e j i
def count (e : E) (t i j : ℕ) : ℕ := ∑ z ∈ range j, (edge e t i z).toNat
def val (e : E) : Sat.Valuation := fun n =>
  if n<324 then e (n/18) (n%18) = true else
    let u := n-324
    u%8 ≤ count e (u/8/19/18) (u/8/19%18) (u/8%19)
theorem val_arc (e : E) {i j : ℕ} (hi : i<18) (hj : j<18) :
    val e (ar i j) ↔ e i j := by
  unfold val ar
  rw [if_pos (by omega), show (18*i+j)/18=i by omega, show (18*i+j)%18=j by omega]
theorem val_bit (e : E) (t : ℕ) {i j k : ℕ} (hi : i<18) (hj : j<19) (hk : k<8) :
    val e (bit t i j k) ↔ k ≤ count e t i j := by
  unfold val bit
  rw [if_neg (by omega)]
  dsimp only
  rw [Nat.add_sub_cancel_left]
  have a : (((t*18+i)*19+j)*8+k)/8=(t*18+i)*19+j := by omega
  have b : ((t*18+i)*19+j)/19=t*18+i := by omega
  rw [a,b,show (t*18+i)/18=t by omega,show (t*18+i)%18=i by omega,
    show ((t*18+i)*19+j)%19=j by omega,
    show (((t*18+i)*19+j)*8+k)%8=k by omega]

structure Model (e : E) : Prop where
  diag : ∀ i<18, ¬(e i i)
  rootOut : ∀ j<18, e 0 j ↔ 1≤ j ∧ j≤6
  rootIn : ∀ i<18, e i 0 ↔ 7≤ i ∧ i≤12
  cross : ∀ i j, 1≤ i → i≤6 → 7≤ j → j≤12 → ¬(e i j)
  pair : ∀ i j, e i j → ¬(e j i)
  triple : ∀ i j k, e i j → e j k → ¬(e k i)
  total : ∀ t<2, ∀ i<18, count e t i 18=6

def b (t i j k : ℕ) : Sat.Literal := .pos (bit t i j k)
def a (i j : ℕ) : Sat.Literal := .pos (ar i j)
def n (x : Sat.Literal) := x.negate
def x (t i j : ℕ) := if t=0 then a i j else a j i

theorem evalX (e : E) (t : ℕ) {i j : ℕ} (hi : i<18) (hj : j<18) :
    (val e).neg (x t i j) ↔ ¬edge e t i j := by
  by_cases eq : t=0 <;> simp only [x,edge,eq,if_true,if_false,a,Sat.Valuation.neg,val_arc e hi hj,val_arc e hj hi]
theorem evalNX (e : E) (t : ℕ) {i j : ℕ} (hi : i<18) (hj : j<18) :
    (val e).neg (n (x t i j)) ↔ edge e t i j := by
  by_cases eq : t=0 <;> simp only [x,edge,eq,if_true,if_false,a,n,Sat.Literal.negate,Sat.Valuation.neg,val_arc e hi hj,val_arc e hj hi]

theorem stepCount (e : E) (t i j : ℕ) : count e t i (j+1) =
    count e t i j+(edge e t i j).toNat := by rw [count, sum_range_succ]; rfl

abbrev SatC (e : E) (c : Sat.Clause) := (val e).satisfies c

theorem gate (e : E) (t i j k : ℕ) (hi : i<18) (hj : j<18) (hk : k<7) :
    SatC e [n (b t i j (k+1)), b t i (j+1) (k+1)] ∧
    SatC e [n (x t i j), n (b t i j k), b t i (j+1) (k+1)] ∧
    SatC e [n (b t i (j+1) (k+1)), b t i j (k+1), x t i j] ∧
    SatC e [n (b t i (j+1) (k+1)), b t i j (k+1), b t i j k] := by
  have h1 : j<19 := by omega
  have h2 : j+1<19 := by omega
  have h3 : k<8 := by omega
  have h4 : k+1<8 := by omega
  simp only [SatC,Sat.Valuation.satisfies]
  rw [evalX e t hi hj,evalNX e t hi hj]
  simp only [b,n,Sat.Literal.negate,Sat.Valuation.neg,
    val_bit e t hi h1 h3,val_bit e t hi h1 h4,val_bit e t hi h2 h4,stepCount]
  cases h : edge e t i j <;> simp_all <;> omega

theorem initial (e : E) (t i : ℕ) (hi : i<18) :
    (∀ j<19, SatC e [b t i j 0]) ∧ (∀ k<7, SatC e [n (b t i 0 (k+1))]) := by
  constructor
  · intro j hj
    simp only [SatC,b,Sat.Valuation.satisfies,Sat.Valuation.neg,val_bit e t hi hj (by decide : 0<8)]
    omega
  · intro k hk
    simp only [SatC,b,n,Sat.Literal.negate,Sat.Valuation.satisfies,Sat.Valuation.neg,
      val_bit e t hi (by decide : 0<19) (by omega : k+1<8),count, range_zero, sum_empty]
    omega

theorem ending {e : E} (m : Model e) (t i : ℕ) (ht : t<2) (hi : i<18) :
    SatC e [b t i 18 6] ∧ SatC e [n (b t i 18 7)] := by
  simp only [SatC,b,n,Sat.Literal.negate,Sat.Valuation.satisfies,Sat.Valuation.neg,
    val_bit e t hi (by decide : 18<19) (by decide : 6<8),val_bit e t hi (by decide : 18<19) (by decide : 7<8),
    m.total t ht i hi]
  decide

theorem forceYes (e : E) (i j : ℕ) (hi : i<18) (hj : j<18) (h : e i j) : SatC e [a i j] := by
  change (¬val e (ar i j)) → False
  exact fun bad => bad ((val_arc e hi hj).mpr h)
theorem forceNo (e : E) (i j : ℕ) (hi : i<18) (hj : j<18) (h : ¬(e i j)) : SatC e [n (a i j)] := by
  change val e (ar i j) → False
  exact fun yes => h ((val_arc e hi hj).mp yes)
theorem pair {e : E} (m : Model e) (i j : ℕ) (hi : i<18) (hj : j<18) :
    SatC e [n (a i j), n (a j i)] := by
  change val e (ar i j) → val e (ar j i) → False
  simpa only [val_arc e hi hj, val_arc e hj hi] using m.pair i j
theorem triple {e : E} (m : Model e) (i j k : ℕ) (hi : i<18) (hj : j<18) (hk : k<18) :
    SatC e [n (a i j), n (a j k), n (a k i)] := by
  change val e (ar i j) → val e (ar j k) → val e (ar k i) → False
  simpa only [val_arc e hi hj, val_arc e hj hk, val_arc e hk hi] using m.triple i j k

theorem single {e : E} {c : Sat.Clause} (h : SatC e c) : (val e).satisfies_fmla (.one c) := by
  refine ⟨fun d hd => ?_⟩
  obtain rfl := List.mem_singleton.mp hd
  exact h
theorem both {v : Sat.Valuation} {f g : Sat.Fmla} (hf : v.satisfies_fmla f) (hg : v.satisfies_fmla g) :
    v.satisfies_fmla (f.and g) := by
  refine ⟨fun c h => ?_⟩
  exact (List.mem_append.mp h).elim (fun h => hf.prop _ h) (fun h => hg.prop _ h)

end OMA.SixCycleBound.Cert
end

section
open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.SixInputs
open scoped Fin.NatCast
namespace OMA.SixCycleBound.Cert
theorem rootLabel_one {j : ℕ} (hj : j<18) : rootLabel (j:Fin 18)=1 ↔ 1 ≤ j ∧ j ≤ 6 := by
  unfold rootLabel
  have zn : (j:Fin 18)=0 ↔ j=0 := by
    rw [← Fin.val_eq_val, Fin.val_natCast, Nat.mod_eq_of_lt hj]; rfl
  simp only [zn,Fin.val_natCast,Nat.mod_eq_of_lt hj]
  split_ifs <;> norm_num <;> omega
theorem rootLabel_two {j : ℕ} (hj : j<18) : rootLabel (j:Fin 18)=2 ↔ 7 ≤ j ∧ j ≤ 12 := by
  unfold rootLabel
  have zn : (j:Fin 18)=0 ↔ j=0 := by
    rw [← Fin.val_eq_val,Fin.val_natCast, Nat.mod_eq_of_lt hj]; rfl
  simp only [zn,Fin.val_natCast,Nat.mod_eq_of_lt hj]
  split_ifs <;> norm_num <;> omega

theorem model_of_order18 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hl : ∀ x, ¬G.Adj x x) (hd : ∀ x, outdegree G x=6) (hf : Free G 3) (sz : Fintype.card V=18) :
    ∃ r : E, Model r := by
  classical
  let w : V := Classical.choice inferInstance
  obtain ⟨e,ew,line,col,cross⟩ := root_partition G hl hd hf sz w
  let mat (i j : ℕ) := decide (G.Adj (e (i:Fin 18)) (e (j:Fin 18)))
  have hm (i j : ℕ) : mat i j ↔ G.Adj (e (i:Fin 18)) (e (j:Fin 18)) := by simp [mat]
  refine ⟨mat, fun i _ h => hl _ ((hm _ _).mp h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hm, Nat.cast_zero, ew, line]
    exact rootLabel_one hj
  · intro i hi
    rw [hm,Nat.cast_zero,ew,col]
    exact rootLabel_two hi
  · intro i j a b c d h
    exact cross _ _ ((rootLabel_one (by omega)).mpr ⟨a,b⟩) ((rootLabel_two (by omega)).mpr ⟨c,d⟩) ((hm i j).mp h)
  · intro i j a b
    exact noBack hl hf (by decide) ((hm _ _).mp a) ((hm _ _).mp b)
  · intro i j k a b c
    exact noTriangle hl hf (by decide) ((hm _ _).mp a) ((hm _ _).mp b) ((hm _ _).mp c)
  · intro t ht i _
    have cnt (p : V → Prop) [DecidablePred p] :
        (∑ z ∈ range 18, (decide (p (e (z:Fin 18)))).toNat) = (univ.filter p).card := by
      rw [← Fin.sum_univ_eq_sum_range (fun z : ℕ => (decide (p (e (z:Fin 18)))).toNat) 18, card_filter]
      apply Fintype.sum_equiv e
      intro z
      by_cases yes : p (e z) <;> simp [yes]
    by_cases zero : t=0
    · simp only [count,edge,zero,if_true,mat]
      exact (cnt (fun y => G.Adj (e (i:Fin 18)) y)).trans (hd _)
    · simp only [count,edge,zero,if_false,mat]
      exact (cnt (fun y => G.Adj y (e (i:Fin 18)))).trans (order18_indegrees hl hd hf sz _)
end OMA.SixCycleBound.Cert
end

section
/-!
A directed triangle in a regular digraph on eighteen vertices.

The root partition, arc clauses and degree counters are those of the fixed-six
order-eighteen calculation. The stored certificate was derived from the
rooted CaDiCaL refutation by reverse unit propagation. Clause identifiers in
each chain use thirteen bits. Repeated sequences refer to a separate table
of phrases. Learned clauses record the literals independently of their chains.

The checker constructs every initial clause from the model equations. It
resolves only earlier entries, and compares each result with the claimed
learned clause. The last learned clause is empty.
-/

namespace OMA.SixCycleBound.Compact

structure Masks where
  pos : ℕ
  neg : ℕ
deriving DecidableEq, Inhabited

def Holds (v : Sat.Valuation) (c : Masks) : Prop :=
  ∃ j, (c.pos.testBit j = true ∧ v j) ∨ (c.neg.testBit j = true ∧ ¬ v j)

def top : Masks := ⟨1, 1⟩

theorem top_holds (v : Sat.Valuation) : Holds v top := by
  by_cases h : v 0
  · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

theorem not_empty (v : Sat.Valuation) : ¬ Holds v ⟨0,0⟩ := by
  simp [Holds]

def encode : List Sat.Literal → Masks
  | [] => ⟨0,0⟩
  | .pos i :: tail => let c := encode tail; ⟨c.pos ||| (1 <<< i), c.neg⟩
  | .neg i :: tail => let c := encode tail; ⟨c.pos, c.neg ||| (1 <<< i)⟩

theorem encode_holds (v : Sat.Valuation) (l : List Sat.Literal) :
    v.satisfies l → Holds v (encode l) := by
  induction l with
  | nil => exact False.elim
  | cons a tail ih =>
    intro h
    cases a with
    | pos i =>
      by_cases hv : v i
      · exact ⟨i, Or.inl ⟨by simp [encode,Nat.one_shiftLeft], hv⟩⟩
      · obtain ⟨j,hj|hj⟩ := ih (h hv)
        · exact ⟨j,Or.inl ⟨by simp [encode,hj.1], hj.2⟩⟩
        · exact ⟨j,Or.inr hj⟩
    | neg i =>
      by_cases hv : v i
      · obtain ⟨j,hj|hj⟩ := ih (h hv)
        · exact ⟨j,Or.inl hj⟩
        · exact ⟨j,Or.inr ⟨by simp [encode,hj.1], hj.2⟩⟩
      · exact ⟨i, Or.inr ⟨by simp [encode,Nat.one_shiftLeft], hv⟩⟩

def pivot (c d : Masks) (k : ℕ) : Masks :=
  let b := 1 <<< k
  ⟨(c.pos ^^^ b) ||| d.pos, c.neg ||| (d.neg ^^^ b)⟩

theorem pivot_holds (v : Sat.Valuation) {c d : Masks} (k : ℕ)
    (hc : Holds v c) (hd : Holds v d) : Holds v (pivot c d k) := by
  by_cases h : v k
  · obtain ⟨j,hj|hj⟩ := hd
    · exact ⟨j, Or.inl ⟨by simp [pivot,hj.1], hj.2⟩⟩
    · have ne : k ≠ j := fun e => hj.2 (e ▸ h)
      exact ⟨j, Or.inr ⟨by simp [pivot,Nat.one_shiftLeft,ne,hj.1], hj.2⟩⟩
  · obtain ⟨j,hj|hj⟩ := hc
    · have ne : k ≠ j := fun e => h (e ▸ hj.2)
      exact ⟨j, Or.inl ⟨by simp [pivot,Nat.one_shiftLeft,ne,hj.1], hj.2⟩⟩
    · exact ⟨j, Or.inr ⟨by simp [pivot,hj.1], hj.2⟩⟩

def pivotMask (c d : Masks) (m : ℕ) : Masks :=
  if m ≠ 0 ∧ (m &&& (m - 1)) = 0 then
    ⟨(c.pos ^^^ m) ||| d.pos, c.neg ||| (d.neg ^^^ m)⟩
  else top

theorem pivotMask_holds (v : Sat.Valuation) {c d : Masks} (m : ℕ)
    (hc : Holds v c) (hd : Holds v d) : Holds v (pivotMask c d m) := by
  unfold pivotMask
  split
  next h =>
    obtain ⟨k,rfl⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp h
    simpa only [pivot, Nat.one_shiftLeft] using pivot_holds v k hc hd
  next => exact top_holds v

def resolve (c d : Masks) : Masks :=
  let j := c.pos &&& d.neg
  if j = 0 then pivotMask d c (d.pos &&& c.neg) else pivotMask c d j

theorem resolve_holds (v : Sat.Valuation) {c d : Masks}
    (hc : Holds v c) (hd : Holds v d) : Holds v (resolve c d) := by
  unfold resolve
  dsimp only
  split <;> first | exact pivotMask_holds v _ hc hd | exact pivotMask_holds v _ hd hc


end OMA.SixCycleBound.Compact

namespace OMA.SixCycleBound.Compact

open Cert

inductive Schema where
  | diag (i : Fin 18)
  | rootOut (j : Fin 18)
  | rootIn (i : Fin 18)
  | cross (i j : Fin 6)
  | first (t : Fin 2) (i : Fin 18) (j : Fin 19)
  | zero (t : Fin 2) (i : Fin 18) (k : Fin 7)
  | full (t : Fin 2) (i : Fin 18)
  | limit (t : Fin 2) (i : Fin 18)
  | step (op : Fin 4) (t : Fin 2) (i j : Fin 18) (k : Fin 7)
  | pair (i j : Fin 18)
  | triple (i j k : Fin 18)

def Schema.clause : Schema → List Sat.Literal
  | .diag i => [n (a i i)]
  | .rootOut j => if 1 ≤ j.val ∧ j.val ≤ 6 then [a 0 j] else [n (a 0 j)]
  | .rootIn i => if 7 ≤ i.val ∧ i.val ≤ 12 then [a i 0] else [n (a i 0)]
  | .cross i j => [n (a (1+i.val) (7+j.val))]
  | .first t i j => [b t i j 0]
  | .zero t i k => [n (b t i 0 (k.val+1))]
  | .full t i => [b t i 18 6]
  | .limit t i => [n (b t i 18 7)]
  | .step op t i j k =>
    let prev := b t i j (k.val+1)
    let small := b t i j k
    let next := b t i (j.val+1) (k.val+1)
    let edgeLit := x t i j
    if op.val=0 then [n prev, next]
    else if op.val=1 then [n edgeLit, n small, next]
    else if op.val=2 then [n next, prev, edgeLit]
    else [n next, prev, small]
  | .pair i j => [n (a i j), n (a j i)]
  | .triple i j k => [n (a i j), n (a j k), n (a k i)]

theorem Schema.valid {e : E} (m : Model e) (s : Schema) : SatC e s.clause := by
  cases s with
  | diag i => exact forceNo e _ _ i.isLt i.isLt (m.diag i i.isLt)
  | rootOut j =>
    simp only [clause]; split
    next h => exact forceYes e _ _ (by decide) j.isLt ((m.rootOut j j.isLt).mpr h)
    next h => exact forceNo e _ _ (by decide) j.isLt (fun hj => h ((m.rootOut j j.isLt).mp hj))
  | rootIn i =>
    simp only [clause]; split
    next h => exact forceYes e _ _ i.isLt (by decide) ((m.rootIn i i.isLt).mpr h)
    next h => exact forceNo e _ _ i.isLt (by decide) (fun hi => h ((m.rootIn i i.isLt).mp hi))
  | cross i j =>
    have hi := i.isLt
    have hj := j.isLt
    exact forceNo e _ _ (by omega) (by omega)
      (m.cross (1+i.val) (7+j.val) (by omega) (by omega) (by omega) (by omega))
  | first t i j => exact (initial e t i i.isLt).1 j j.isLt
  | zero t i k => exact (initial e t i i.isLt).2 k k.isLt
  | full t i => exact (ending m t i t.isLt i.isLt).1
  | limit t i => exact (ending m t i t.isLt i.isLt).2
  | step op t i j k =>
    have h := gate e t i j k i.isLt j.isLt k.isLt
    simp only [clause]
    split
    · exact h.1
    split
    · exact h.2.1
    split
    · exact h.2.2.1
    · exact h.2.2.2
  | pair i j => exact Cert.pair m i j i.isLt j.isLt
  | triple i j k => exact Cert.triple m i j k i.isLt j.isLt k.isLt

def bounded (r : ℕ) (v : ℕ) : Fin (r+1) := ⟨v % (r+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

def schema (code : ℕ) : Schema :=
  let tag := code % 14
  let i := code / 14 % 18
  let j := code / 252 % 19
  let k := code / 4788 % 18
  let t := bounded 1 (code / 86184)
  let iv := bounded 17 i
  let jv := bounded 17 j
  if tag=0 then .diag iv
  else if tag=1 then .rootOut jv
  else if tag=2 then .rootIn iv
  else if tag=3 then .cross (bounded 5 i) (bounded 5 j)
  else if tag=4 then .first t iv (bounded 18 j)
  else if tag=5 then .zero t iv (bounded 6 k)
  else if tag=6 then .full t iv
  else if tag=7 then .limit t iv
  else if tag<12 then .step (bounded 3 (tag-8)) t iv jv (bounded 6 k)
  else if tag=12 then .pair iv jv else .triple iv jv (bounded 17 k)

end OMA.SixCycleBound.Compact

namespace OMA.SixCycleBound.Compact

def unpackMask : ℕ → ℕ → Masks → Masks
  | 0, _, acc => acc
  | fuel+1, word, acc =>
    if word ≤ 1 then acc else
      let atom := 1 <<< ((word % 16384) / 2)
      let next := if word % 2 = 0 then ⟨acc.pos ||| atom, acc.neg⟩
        else ⟨acc.pos, acc.neg ||| atom⟩
      unpackMask fuel (word >>> 14) next

structure Certificate where
  base : ℕ
  phraseStart : ℕ
  inputCode : ℕ → ℕ
  learnedCode : ℕ → ℕ
  chainCode : ℕ → ℕ
  phraseCode : ℕ → ℕ

def Certificate.entry (cert : Certificate) (i : ℕ) : Masks :=
  if i < cert.base then encode (schema (cert.inputCode i)).clause
  else unpackMask 24 (cert.learnedCode (i - cert.base)) ⟨0,0⟩

def wordFold (op : Masks → ℕ → Masks) : ℕ → ℕ → Masks → Masks
  | 0, _, acc => acc
  | fuel+1, word, acc =>
    if word ≤ 1 then acc else
      wordFold op fuel (word >>> 13) (op acc (word % 8192))

theorem wordFold_holds (v : Sat.Valuation) (op : Masks → ℕ → Masks)
    (good : ∀ c, Holds v c → ∀ j, Holds v (op c j)) (fuel word : ℕ) (c : Masks)
    (h : Holds v c) : Holds v (wordFold op fuel word c) := by
  induction fuel generalizing word c with
  | zero => exact h
  | succ fuel ih =>
    simp only [wordFold]
    split
    · exact h
    · exact ih _ _ (good _ h _)

def Certificate.prev (cert : Certificate) (row j : ℕ) : Masks :=
  if j < row then cert.entry j else top

def Certificate.result (cert : Certificate) (row : ℕ) : Masks :=
  let data := cert.chainCode (row-cert.base)
  let act := fun c j => resolve c (cert.prev row j)
  let step := fun c j => if j < cert.phraseStart then act c j
                         else wordFold act 44 (cert.phraseCode (j-cert.phraseStart)) c
  wordFold step 128 (data >>> 13) (cert.prev row (data % 8192))

def Certificate.check (cert : Certificate) (row : ℕ) : Bool :=
  decide (cert.result row = cert.entry row)

theorem Certificate.entry_holds (cert : Certificate) {e : Cert.E} (m : Cert.Model e)
    (row : ℕ) (verified : ∀ j, cert.base ≤ j → j ≤ row → cert.check j = true) :
    Holds (Cert.val e) (cert.entry row) := by
  induction row using Nat.strong_induction_on with
  | h row ih =>
    by_cases hb : row < cert.base
    · simpa only [entry,if_pos hb] using
        encode_holds (Cert.val e) _ ((schema (cert.inputCode row)).valid m)
    · have earlier (j : ℕ) : Holds (Cert.val e) (cert.prev row j) := by
        unfold prev
        split
        next hj => exact ih j hj (fun a ha haj => verified a ha (by omega))
        next => exact top_holds _
      have hc := verified row (by omega) (Nat.le_refl _)
      have eq : cert.result row = cert.entry row := of_decide_eq_true hc
      rw [← eq]
      unfold result
      dsimp only
      apply wordFold_holds
      · intro c h j
        split
        · exact resolve_holds _ h (earlier _)
        · exact wordFold_holds _ _ (fun u hu p => resolve_holds _ hu (earlier p)) _ _ c h
      · exact earlier _

def window (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => window f start n && f (start+n)

theorem window_sound (f : ℕ → Bool) (start count j : ℕ) (h : window f start count = true)
    (lo : start ≤ j) (hi : j < start+count) : f j = true := by
  induction count with
  | zero => omega
  | succ count ih =>
    obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (show j ≤ start+count by omega) with eq|lt
    · simpa only [eq] using hl
    · exact ih ht lt

end OMA.SixCycleBound.Compact

namespace OMA.SixCycleBound.Compact

def inputCode0 : Array Nat :=
#[0x6e5,
0x7e1,
0x8dd,
0x9d9,
0xad5,
0xbd1,
0x10,
0xe,
0x3,
0xff,
0x1fb,
0x2f7,
0x3f3,
0x4ef,
0x1e,
0x1c,
0x11,
0x10d,
0x209,
0x305,
0x401,
0x4fd,
0x2c,
0x2a,
0x1f,
0x11b,
0x217,
0x313,
0x40f,
0x50b,
0x3a,
0x38,
0x2d,
0x129,
0x225,
0x321,
0x41d,
0x519,
0x48,
0x46,
0x3b,
0x137,
0x233,
0x32f,
0x42b,
0x527,
0x56,
0x54,
0x49,
0x145,
0x241,
0x33d,
0x439,
0x535,
0x62,
0x70,
0x7e,
0x8c,
0x9a,
0xa8,
0x13,
0x12c7,
0x257b,
0x382f,
0x4ae3,
0x5d97,
0x18,
0x12cc,
0x2580,
0x3834,
0x4ae8,
0x5d9c,
0x114,
0x13c8,
0x267c,
0x3930,
0x4be4,
0x5e98,
0x210,
0x14c5,
0x2779,
0x3a2d,
0x4ce1,
0x5f95,
0x30c,
0x15c0,
0x15c1,
0x2875,
0x3b29,
0x4ddd,
0x6091,
0x16bc,
0x16bd,
0x2970,
0x2971,
0x3c25]

def inputCode1 : Array Nat :=
#[0x4ed9,
0x618d,
0x2a6c,
0x2a6d,
0x3d20,
0x3d21,
0x4fd5,
0x6289,
0x3e1c,
0x3e1d,
0x50d0,
0x50d1,
0x6385,
0x3f18,
0x51cc,
0x6480,
0x4014,
0x52c8,
0x657c,
0x4110,
0x53c4,
0x6678,
0x420c,
0x54c0,
0x6774,
0x4308,
0x55bc,
0x6870,
0x4404,
0x56b8,
0x696c,
0x57b4,
0x57b5,
0x6a68,
0x6a69,
0x58b0,
0x6b64,
0x6b65,
0x59ac,
0x6c60,
0x6c61,
0x5aa8,
0x6d5c,
0x6d5d,
0x6e58,
0x6e59,
0x14,
0x21,
0x12d5,
0x2589,
0x383d,
0x4af1,
0x5da5,
0x26,
0x12da,
0x258e,
0x3842,
0x4af6,
0x5daa,
0x122,
0x13d7,
0x268b,
0x393f,
0x4bf3,
0x5ea7,
0x21e,
0x14d2,
0x2786,
0x3a3a,
0x4cee,
0x5fa2,
0x31a,
0x15ce,
0x15cf,
0x2883,
0x3b37,
0x4deb,
0x609f,
0x16c8,
0x16ca,
0x16cb,
0x297e,
0x297f,
0x3c33,
0x4ee7,
0x619b,
0x2a7a,
0x2a7b,
0x3d2e,
0x3d2f,
0x4fe3,
0x6297,
0x3e2a,
0x3e2b,
0x50de,
0x50df]

def inputCode2 : Array Nat :=
#[0x6393,
0x3f26,
0x51da,
0x648e,
0x4022,
0x52d6,
0x658a,
0x411e,
0x53d2,
0x6686,
0x421a,
0x54ce,
0x6782,
0x4316,
0x55ca,
0x687e,
0x4412,
0x56c6,
0x697a,
0x450e,
0x57c2,
0x57c3,
0x6a76,
0x6a77,
0x460a,
0x58be,
0x6b72,
0x6b73,
0x4704,
0x4706,
0x59ba,
0x59bb,
0x6c6e,
0x6c6f,
0x5ab6,
0x5ab7,
0x6d6a,
0x6d6b,
0x6e66,
0x6e67,
0x22,
0x2f,
0x12e3,
0x2597,
0x384b,
0x4aff,
0x5db3,
0x34,
0x12e8,
0x259c,
0x3850,
0x4b04,
0x5db8,
0x130,
0x13e5,
0x2699,
0x394d,
0x4c01,
0x5eb5,
0x22a,
0x22c,
0x14e0,
0x14e1,
0x2795,
0x3a49,
0x4cfd,
0x5fb1,
0x328,
0x15dc,
0x2890,
0x3b44,
0x4df8,
0x60ac,
0x16d8,
0x16d9,
0x298c,
0x298d,
0x3c41,
0x4ef5,
0x61a9,
0x2a88,
0x2a89,
0x3d3c,
0x3d3d,
0x4ff1,
0x62a5,
0x3e38,
0x3e39,
0x50ec,
0x50ed,
0x63a1,
0x3f34,
0x51e8,
0x649c,
0x4030,
0x52e4]

def inputCode3 : Array Nat :=
#[0x6598,
0x412c,
0x53e0,
0x6694,
0x4228,
0x54dc,
0x6790,
0x4324,
0x55d8,
0x688c,
0x4420,
0x56d4,
0x6988,
0x57ce,
0x57d0,
0x57d1,
0x6a84,
0x6a85,
0x58cc,
0x6b80,
0x6b81,
0x59c8,
0x6c7c,
0x6c7d,
0x5ac4,
0x6d78,
0x6d79,
0x6e74,
0x6e75,
0x30,
0x3d,
0x12f1,
0x25a5,
0x3859,
0x4b0d,
0x5dc1,
0x42,
0x12f6,
0x25aa,
0x385e,
0x4b12,
0x5dc6,
0x13e,
0x13f3,
0x26a7,
0x395b,
0x4c0f,
0x5ec3,
0x14ee,
0x14ef,
0x27a3,
0x3a57,
0x4d0b,
0x5fbf,
0x15ea,
0x289e,
0x289f,
0x3b53,
0x4e07,
0x60bb,
0x16e6,
0x299a,
0x3c4e,
0x4f02,
0x61b6,
0x2a96,
0x2a97,
0x3d4a,
0x3d4b,
0x4fff,
0x62b3,
0x3e46,
0x3e47,
0x50fa,
0x50fb,
0x63af,
0x3f42,
0x51f6,
0x64aa,
0x403e,
0x52f2,
0x65a6,
0x413a,
0x53ee,
0x66a2,
0x4236,
0x54ea,
0x679e,
0x4332,
0x55e6,
0x689a,
0x442e,
0x56e2,
0x6996,
0x57de,
0x57df]

def inputCode4 : Array Nat :=
#[0x6a92,
0x6a93,
0x58da,
0x6b8c,
0x6b8e,
0x6b8f,
0x59d6,
0x6c8a,
0x6c8b,
0x5ad2,
0x6d86,
0x6d87,
0x6e82,
0x6e83,
0x3e,
0x4b,
0x12ff,
0x25b3,
0x3867,
0x4b1b,
0x5dcf,
0x50,
0x1304,
0x25b8,
0x386c,
0x4b20,
0x5dd4,
0x14c,
0x1401,
0x26b5,
0x3969,
0x4c1d,
0x5ed1,
0x14fc,
0x14fd,
0x27b1,
0x3a65,
0x4d19,
0x5fcd,
0x28ac,
0x28ad,
0x3b61,
0x4e15,
0x60c9,
0x29a8,
0x3c5c,
0x3c5d,
0x4f11,
0x61c5,
0x2aa4,
0x3d58,
0x500c,
0x62c0,
0x3e54,
0x3e55,
0x5108,
0x5109,
0x63bd,
0x3f50,
0x5204,
0x64b8,
0x404c,
0x5300,
0x65b4,
0x4148,
0x53fc,
0x66b0,
0x4244,
0x54f8,
0x67ac,
0x4340,
0x55f4,
0x68a8,
0x443c,
0x56f0,
0x69a4,
0x57ec,
0x57ed,
0x6aa0,
0x6aa1,
0x58e8,
0x6b9a,
0x6b9c,
0x6b9d,
0x59e4,
0x6c98,
0x6c99,
0x5ae0,
0x6d94,
0x6d95,
0x6e90,
0x6e91,
0x4c,
0x59,
0x130d,
0x25c1]

def inputCode5 : Array Nat :=
#[0x3875,
0x4b29,
0x5ddd,
0x5e,
0x1312,
0x25c6,
0x387a,
0x4b2e,
0x5de2,
0x15a,
0x140f,
0x26c3,
0x3977,
0x4c2b,
0x5edf,
0x150a,
0x150b,
0x27bf,
0x3a73,
0x4d27,
0x5fdb,
0x28ba,
0x28bb,
0x3b6f,
0x4e23,
0x60d7,
0x29b6,
0x3c6a,
0x3c6b,
0x4f1f,
0x61d3,
0x3d66,
0x3d67,
0x501a,
0x501b,
0x62cf,
0x3e62,
0x5116,
0x63ca,
0x3f5e,
0x5212,
0x64c6,
0x405a,
0x530e,
0x65c2,
0x4156,
0x540a,
0x66be,
0x4252,
0x5506,
0x67ba,
0x434e,
0x5602,
0x68b6,
0x444a,
0x56fe,
0x69b2,
0x57f8,
0x57fa,
0x57fb,
0x6aae,
0x6aaf,
0x58f6,
0x6ba8,
0x6baa,
0x6bab,
0x59f0,
0x59f2,
0x6ca6,
0x6ca7,
0x5aee,
0x6da2,
0x6da3,
0x6e9e,
0x6e9f,
0x5a,
0x67,
0x131b,
0x25cf,
0x3883,
0x4b37,
0x5deb,
0x1321,
0x25d5,
0x3889,
0x4b3d,
0x5df1,
0x141c,
0x26d1,
0x3985,
0x4c39,
0x5eed,
0x1518,
0x27cc,
0x27cd,
0x3a81]

def inputCode6 : Array Nat :=
#[0x4d35,
0x5fe9,
0x1614,
0x28c8,
0x28c9,
0x3b7c,
0x3b7d,
0x4e31,
0x60e5,
0x1710,
0x29c4,
0x29c5,
0x3c76,
0x3c78,
0x3c79,
0x4f2b,
0x4f2c,
0x4f2d,
0x61e1,
0x180c,
0x2ac0,
0x2ac1,
0x3d72,
0x3d74,
0x3d75,
0x5026,
0x5027,
0x5028,
0x5029,
0x62dd,
0x1908,
0x2bbc,
0x3e6e,
0x3e70,
0x3e71,
0x5122,
0x5123,
0x5124,
0x5125,
0x63d9,
0x1a04,
0x2cb8,
0x3f6c,
0x521e,
0x5220,
0x64d4,
0x2db4,
0x2db5,
0x4066,
0x4068,
0x4069,
0x531a,
0x531b,
0x531c,
0x531d,
0x65cf,
0x65d0,
0x65d1,
0x2eb0,
0x4162,
0x4164,
0x4165,
0x5416,
0x5417,
0x5418,
0x5419,
0x66ca,
0x66cb,
0x66cc,
0x66cd,
0x797f,
0x2fac,
0x4260,
0x4261,
0x5512,
0x5513,
0x5514,
0x5515,
0x67c6,
0x67c7,
0x67c8,
0x67c9,
0x7a7a,
0x7a7b,
0x30a8,
0x435c,
0x435d,
0x560e,
0x5610,
0x5611,
0x68c2,
0x68c3,
0x68c4,
0x68c5,
0x7b76,
0x7b77]

def inputCode7 : Array Nat :=
#[0x4458,
0x4459,
0x570c,
0x570d,
0x69be,
0x69bf,
0x69c0,
0x69c1,
0x7c72,
0x7c73,
0x4554,
0x5808,
0x5809,
0x6abc,
0x6abd,
0x7d6e,
0x7d6f,
0x4650,
0x5904,
0x6bb6,
0x6bb8,
0x6bb9,
0x7e6a,
0x7e6b,
0x474c,
0x5a00,
0x6cb2,
0x6cb4,
0x6cb5,
0x7f66,
0x7f67,
0x5afc,
0x5afd,
0x6db0,
0x6db1,
0x8062,
0x6eac,
0x6ead,
0x815e,
0x68,
0x69,
0x83,
0x1337,
0x25eb,
0x389f,
0x4b53,
0x5e07,
0x133d,
0x25f1,
0x38a5,
0x4b59,
0x5e0d,
0x1438,
0x26ed,
0x39a1,
0x4c55,
0x5f09,
0x1534,
0x27e8,
0x27e9,
0x3a9d,
0x4d51,
0x6005,
0x1630,
0x28e4,
0x28e5,
0x3b98,
0x3b99,
0x4e4d,
0x6101,
0x172c,
0x29e0,
0x3c92,
0x3c94,
0x3c95,
0x4f48,
0x4f49,
0x61fd,
0x1828,
0x2adc,
0x3d8e,
0x3d90,
0x3d91,
0x5043,
0x5044,
0x5045,
0x62f9,
0x1924,
0x2bd8,
0x3e8a,
0x3e8c,
0x3e8d,
0x513e,
0x5140,
0x5141,
0x63f5]

def inputCode8 : Array Nat :=
#[0x1a20,
0x2cd4,
0x2cd5,
0x3f86,
0x3f88,
0x3f89,
0x523a,
0x523b,
0x523c,
0x523d,
0x64ef,
0x64f1,
0x77a3,
0x2dd0,
0x2dd1,
0x4082,
0x4084,
0x4085,
0x5336,
0x5338,
0x5339,
0x65ea,
0x65eb,
0x65ec,
0x65ed,
0x789e,
0x789f,
0x2ecc,
0x417e,
0x4180,
0x5432,
0x5434,
0x66e6,
0x66e8,
0x799a,
0x427c,
0x427d,
0x5530,
0x5531,
0x67e2,
0x67e3,
0x67e4,
0x67e5,
0x7a96,
0x7a97,
0x4378,
0x562c,
0x562d,
0x68de,
0x68e0,
0x68e1,
0x7b92,
0x7b93,
0x5728,
0x5729,
0x69dc,
0x69dd,
0x7c8e,
0x7c8f,
0x5824,
0x6ad8,
0x6ad9,
0x7d8a,
0x5920,
0x6bd4,
0x6bd5,
0x7e86,
0x6cd0,
0x6cd1,
0x7f82,
0x6dcc,
0x807e,
0x6ec8,
0x817a,
0x84,
0x85,
0x91,
0x1345,
0x25f9,
0x38ad,
0x4b61,
0x5e15,
0x134b,
0x25ff,
0x38b3,
0x4b67,
0x5e1b,
0x1446,
0x26fb,
0x39af,
0x4c63,
0x5f17,
0x27f6,
0x27f7,
0x3aab,
0x4d5f]

def inputCode9 : Array Nat :=
#[0x6013,
0x28f2,
0x3ba6,
0x3ba7,
0x4e5b,
0x610f,
0x29ee,
0x3ca2,
0x4f56,
0x620b,
0x2aea,
0x3d9e,
0x3d9f,
0x5050,
0x5053,
0x6307,
0x2be6,
0x3e9a,
0x514c,
0x514e,
0x6402,
0x6403,
0x2ce2,
0x3f96,
0x3f97,
0x5248,
0x524b,
0x64ff,
0x2dde,
0x4092,
0x5344,
0x5346,
0x5347,
0x65f9,
0x65fa,
0x65fb,
0x418e,
0x418f,
0x5440,
0x5442,
0x5443,
0x66f4,
0x66f6,
0x66f7,
0x79a9,
0x428a,
0x553e,
0x67f0,
0x67f2,
0x7aa4,
0x563a,
0x563b,
0x68ec,
0x68ed,
0x68ee,
0x68ef,
0x7ba0,
0x7ba1,
0x69ea,
0x69eb,
0x7c9c,
0x7c9d,
0x6ae6,
0x7d98,
0x6be2,
0x7e94,
0x6cde,
0x7f90,
0x6dda,
0x808c,
0x6ed6,
0x8188,
0x92,
0x93,
0x9f,
0x1353,
0x2607,
0x38bb,
0x4b6f,
0x5e23,
0x1359,
0x260d,
0x38c1,
0x4b75,
0x5e29,
0x1454,
0x2709,
0x39bd,
0x4c71,
0x5f25,
0x1550,
0x2804,
0x2805,
0x3ab9,
0x4d6d,
0x6021]

def inputCode10 : Array Nat :=
#[0x164c,
0x28fe,
0x2900,
0x2901,
0x3bb3,
0x3bb4,
0x3bb5,
0x4e69,
0x611d,
0x1748,
0x29fa,
0x29fc,
0x3cae,
0x3cb0,
0x3cb1,
0x4f64,
0x4f65,
0x6219,
0x1844,
0x2af6,
0x2af8,
0x2af9,
0x3daa,
0x3dac,
0x3dad,
0x5060,
0x5061,
0x6314,
0x6315,
0x2bf2,
0x2bf4,
0x2bf5,
0x3ea6,
0x3ea8,
0x3ea9,
0x515c,
0x515d,
0x640f,
0x6410,
0x6411,
0x2cee,
0x2cf0,
0x3fa2,
0x3fa4,
0x3fa5,
0x5257,
0x5258,
0x5259,
0x650a,
0x650b,
0x650c,
0x650d,
0x77bf,
0x2dec,
0x409e,
0x40a0,
0x40a1,
0x5352,
0x5354,
0x5355,
0x6606,
0x6607,
0x6608,
0x6609,
0x78ba,
0x78bb,
0x419c,
0x419d,
0x544e,
0x5450,
0x5451,
0x6702,
0x6703,
0x6704,
0x6705,
0x79b6,
0x79b7,
0x554a,
0x554c,
0x554d,
0x67fe,
0x67ff,
0x6800,
0x6801,
0x7ab2,
0x7ab3,
0x5648,
0x68fa,
0x68fc,
0x7bae,
0x5744,
0x69f8,
0x69f9,
0x7caa,
0x7cab,
0x5840]

def inputCode11 : Array Nat :=
#[0x6af4,
0x6af5,
0x7da6,
0x593c,
0x6bf0,
0x6bf1,
0x7ea2,
0x5a38,
0x6cec,
0x6ced,
0x7f9e,
0x5b34,
0x6de8,
0x6de9,
0x809a,
0x6ee4,
0x6ee5,
0x8196,
0xa0,
0xa1,
0xad,
0x1361,
0x2615,
0x38c9,
0x4b7d,
0x5e31,
0x1367,
0x261b,
0x38cf,
0x4b83,
0x5e37,
0x1462,
0x2717,
0x39cb,
0x4c7f,
0x5f33,
0x155e,
0x2812,
0x2813,
0x3ac7,
0x4d7b,
0x602f,
0x165a,
0x290c,
0x290e,
0x290f,
0x3bc2,
0x3bc3,
0x4e77,
0x612b,
0x2a08,
0x2a0a,
0x2a0b,
0x3cbc,
0x3cbe,
0x3cbf,
0x4f73,
0x6227,
0x2b04,
0x2b06,
0x3db8,
0x3dba,
0x3dbb,
0x506c,
0x506e,
0x506f,
0x6323,
0x2c00,
0x2c02,
0x3eb4,
0x3eb6,
0x3eb7,
0x5168,
0x516a,
0x516b,
0x641f,
0x2cfe,
0x3fb2,
0x3fb3,
0x5264,
0x5266,
0x5267,
0x6519,
0x651b,
0x77cd,
0x2dfa,
0x40ae,
0x40af,
0x5360,
0x5362,
0x5363,
0x6614,
0x6615,
0x6616,
0x6617,
0x78c8]

def inputCode12 : Array Nat :=
#[0x78c9,
0x2ef6,
0x41aa,
0x41ab,
0x545c,
0x545e,
0x545f,
0x6710,
0x6711,
0x6712,
0x6713,
0x79c4,
0x79c5,
0x42a6,
0x42a7,
0x5558,
0x555a,
0x555b,
0x680c,
0x680d,
0x680e,
0x680f,
0x7ac0,
0x7ac1,
0x5654,
0x5656,
0x5657,
0x6908,
0x690a,
0x690b,
0x7bbc,
0x7bbd,
0x5750,
0x5752,
0x6a04,
0x6a06,
0x7cb8,
0x584e,
0x6b02,
0x6b03,
0x7db4,
0x7db5,
0x594a,
0x6bfe,
0x6bff,
0x7eb0,
0x5a46,
0x6cf8,
0x6cfa,
0x6cfb,
0x7fac,
0x5b42,
0x6df6,
0x6df7,
0x80a8,
0x6ef2,
0x6ef3,
0x81a4,
0xae,
0xaf,
0x159ea,
0x1510f,
0x163c3,
0x17677,
0x1892b,
0x19bdf,
0x1ae93,
0x15114,
0x163c8,
0x1767c,
0x18930,
0x19be4,
0x1ae98,
0x15210,
0x164c4,
0x17778,
0x18a2c,
0x19ce0,
0x1af94,
0x1530c,
0x165c0,
0x17874,
0x18b28,
0x19ddc,
0x1b090,
0x15408,
0x166bc,
0x17970,
0x18c24,
0x19ed8,
0x1b18c,
0x15504,
0x167b8,
0x17a6c,
0x18d20,
0x19fd4]

def inputCode13 : Array Nat :=
#[0x1b288,
0x15600,
0x168b4,
0x17b68,
0x18e1c,
0x1a0d0,
0x1b384,
0x156fc,
0x169b0,
0x17c64,
0x18f18,
0x1a1cc,
0x1b480,
0x157f8,
0x16aac,
0x17d60,
0x19014,
0x1a2c8,
0x1b57c,
0x158f4,
0x16ba9,
0x17e5d,
0x19111,
0x1a3c5,
0x1b679,
0x159ef,
0x159f0,
0x16ca4,
0x16ca5,
0x17f59,
0x1920d,
0x1a4c1,
0x1b775,
0x15aec,
0x16d9e,
0x16d9f,
0x16da0,
0x16da1,
0x18054,
0x18055,
0x19309,
0x1a5bd,
0x1b871,
0x15be8,
0x16e9a,
0x16e9c,
0x16e9d,
0x18150,
0x18151,
0x19404,
0x19405,
0x1a6b9,
0x1b96d,
0x15ce4,
0x16f96,
0x16f98,
0x16f99,
0x1824a,
0x1824b,
0x1824c,
0x1824d,
0x194fe,
0x19500,
0x19501,
0x1a7b4,
0x1a7b5,
0x1ba69,
0x17094,
0x17095,
0x18348,
0x18349,
0x195fc,
0x195fd,
0x1a8b0,
0x1a8b1,
0x1bb64,
0x1bb65,
0x18444,
0x18445,
0x196f8,
0x196f9,
0x1a9ac,
0x1a9ad,
0x1bc60,
0x1bc61,
0x197f4,
0x197f5,
0x1aaa8,
0x1aaa9,
0x1bd5d,
0x1aba4,
0x1aba5,
0x1be58,
0x1be59,
0x1d10b,
0x1bf54]

def inputCode14 : Array Nat :=
#[0x1bf55,
0x1d206,
0x15110,
0x15111,
0x159f8,
0x1511d,
0x163d1,
0x17685,
0x18939,
0x19bed,
0x1aea1,
0x15122,
0x163d6,
0x1768a,
0x1893e,
0x19bf2,
0x1aea6,
0x1521e,
0x164d2,
0x17786,
0x18a3a,
0x19cee,
0x1afa2,
0x1531a,
0x165ce,
0x17882,
0x18b36,
0x19dea,
0x1b09e,
0x15416,
0x166ca,
0x1797e,
0x18c32,
0x19ee6,
0x1b19a,
0x15512,
0x167c6,
0x17a7a,
0x18d2e,
0x19fe2,
0x1b296,
0x1560e,
0x168c2,
0x17b76,
0x18e2a,
0x1a0de,
0x1b392,
0x1570a,
0x169be,
0x17c72,
0x18f26,
0x1a1da,
0x1b48e,
0x15806,
0x16abb,
0x17d6f,
0x19023,
0x1a2d7,
0x1b58b,
0x15902,
0x16bb6,
0x17e6a,
0x1911e,
0x1a3d2,
0x1b686,
0x159fc,
0x159fd,
0x159fe,
0x16cb2,
0x16cb3,
0x17f67,
0x1921b,
0x1a4cf,
0x1b783,
0x15afa,
0x16dae,
0x16daf,
0x18062,
0x18063,
0x19317,
0x1a5cb,
0x1b87f,
0x15bf6,
0x16eaa,
0x16eab,
0x1815e,
0x1815f,
0x19412,
0x19413,
0x1a6c7,
0x1b97b,
0x15cf2,
0x16fa6,
0x16fa7,
0x18258,
0x1825a]

def inputCode15 : Array Nat :=
#[0x1825b,
0x1950e,
0x1950f,
0x1a7c2,
0x1a7c3,
0x1ba77,
0x170a2,
0x170a3,
0x18356,
0x18357,
0x1960a,
0x1960b,
0x1a8be,
0x1a8bf,
0x1bb72,
0x1bb73,
0x18452,
0x18453,
0x19706,
0x19707,
0x1a9ba,
0x1a9bb,
0x1bc6e,
0x1bc6f,
0x19802,
0x19803,
0x1aab6,
0x1aab7,
0x1bd6a,
0x1bd6b,
0x1abb2,
0x1abb3,
0x1be66,
0x1be67,
0x1bf62,
0x1bf63,
0x1511e,
0x1580e,
0x15b02,
0x1512b,
0x163df,
0x17693,
0x18947,
0x19bfb,
0x1aeaf,
0x15130,
0x163e4,
0x17698,
0x1894c,
0x19c00,
0x1aeb4,
0x1522c,
0x164e0,
0x17794,
0x18a48,
0x19cfc,
0x1afb0,
0x15328,
0x165dc,
0x17890,
0x18b44,
0x19df8,
0x1b0ac,
0x15424,
0x166d8,
0x1798c,
0x18c40,
0x19ef4,
0x1b1a8,
0x15520,
0x167d4,
0x17a88,
0x18d3c,
0x19ff0,
0x1b2a4,
0x1561c,
0x168d0,
0x17b84,
0x18e38,
0x1a0ec,
0x1b3a0,
0x15718,
0x169cc,
0x17c80,
0x18f34,
0x1a1e8,
0x1b49c,
0x15813,
0x15814,
0x16ac9,
0x17d7d,
0x19031,
0x1a2e5,
0x1b599,
0x1590e,
0x15910]

def inputCode16 : Array Nat :=
#[0x16bc4,
0x16bc5,
0x17e79,
0x1912d,
0x1a3e1,
0x1b695,
0x15a0c,
0x16cc0,
0x17f74,
0x19228,
0x1a4dc,
0x1b790,
0x15b07,
0x15b08,
0x16dbc,
0x16dbd,
0x18070,
0x18071,
0x19325,
0x1a5d9,
0x1b88d,
0x15c04,
0x16eb8,
0x16eb9,
0x1816c,
0x1816d,
0x19420,
0x19421,
0x1a6d5,
0x1b989,
0x15d00,
0x16fb4,
0x16fb5,
0x18268,
0x18269,
0x1951c,
0x1951d,
0x1a7d0,
0x1a7d1,
0x1ba85,
0x170b0,
0x170b1,
0x18364,
0x18365,
0x19618,
0x19619,
0x1a8cc,
0x1a8cd,
0x1bb81,
0x18460,
0x18461,
0x19713,
0x19714,
0x19715,
0x1a9c8,
0x1a9c9,
0x1bc7c,
0x1bc7d,
0x19810,
0x19811,
0x1aac3,
0x1aac4,
0x1aac5,
0x1bd78,
0x1bd79,
0x1abbe,
0x1abc0,
0x1abc1,
0x1be73,
0x1be74,
0x1be75,
0x1bf70,
0x1bf71,
0x1d223,
0x1512c,
0x1512d,
0x1581c,
0x15a14,
0x15c0c,
0x15139,
0x163ed,
0x176a1,
0x18955,
0x19c09,
0x1aebd,
0x1513e,
0x163f2,
0x176a6,
0x1895a,
0x19c0e,
0x1aec2,
0x1523a,
0x164ee,
0x177a2,
0x18a56,
0x19d0a]

def inputCode17 : Array Nat :=
#[0x1afbe,
0x15336,
0x165ea,
0x1789e,
0x18b52,
0x19e06,
0x1b0ba,
0x15432,
0x166e6,
0x1799a,
0x18c4e,
0x19f02,
0x1b1b6,
0x1552e,
0x167e2,
0x17a96,
0x18d4a,
0x19ffe,
0x1b2b2,
0x1562a,
0x168de,
0x17b92,
0x18e46,
0x1a0fa,
0x1b3ae,
0x15726,
0x169da,
0x17c8e,
0x18f42,
0x1a1f6,
0x1b4aa,
0x15821,
0x15822,
0x16ad7,
0x17d8b,
0x1903f,
0x1a2f3,
0x1b5a7,
0x1591e,
0x16bd2,
0x16bd3,
0x17e87,
0x1913b,
0x1a3ef,
0x1b6a3,
0x15a18,
0x15a19,
0x15a1a,
0x16cce,
0x16ccf,
0x17f82,
0x17f83,
0x19237,
0x1a4eb,
0x1b79f,
0x15b14,
0x15b16,
0x16dca,
0x1807e,
0x19332,
0x1a5e6,
0x1b89a,
0x15c10,
0x15c11,
0x15c12,
0x16ec6,
0x16ec7,
0x1817a,
0x1817b,
0x1942e,
0x1942f,
0x1a6e3,
0x1b997,
0x15d0e,
0x16fc2,
0x16fc3,
0x18276,
0x18277,
0x1952a,
0x1952b,
0x1a7de,
0x1a7df,
0x1ba93,
0x170be,
0x170bf,
0x18372,
0x18373,
0x19626,
0x19627,
0x1a8da,
0x1a8db,
0x1bb8e,
0x1bb8f,
0x1846e,
0x1846f,
0x19722]

def inputCode18 : Array Nat :=
#[0x19723,
0x1a9d6,
0x1a9d7,
0x1bc8a,
0x1bc8b,
0x1981e,
0x1981f,
0x1aad2,
0x1aad3,
0x1bd86,
0x1bd87,
0x1abce,
0x1abcf,
0x1be82,
0x1be83,
0x1d135,
0x1bf7e,
0x1bf7f,
0x1d230,
0x1513a,
0x1513b,
0x1582a,
0x15926,
0x15a22,
0x15147,
0x163fb,
0x176af,
0x18963,
0x19c17,
0x1aecb,
0x1514c,
0x16400,
0x176b4,
0x18968,
0x19c1c,
0x1aed0,
0x15248,
0x164fc,
0x177b0,
0x18a64,
0x19d18,
0x1afcc,
0x15344,
0x165f8,
0x178ac,
0x18b60,
0x19e14,
0x1b0c8,
0x15440,
0x166f4,
0x179a8,
0x18c5c,
0x19f10,
0x1b1c4,
0x1553c,
0x167f0,
0x17aa4,
0x18d58,
0x1a00c,
0x1b2c0,
0x15638,
0x168ec,
0x17ba0,
0x18e54,
0x1a108,
0x1b3bc,
0x15734,
0x169e8,
0x17c9c,
0x18f50,
0x1a204,
0x1b4b8,
0x1582f,
0x15830,
0x16ae5,
0x17d99,
0x1904d,
0x1a301,
0x1b5b5,
0x1592a,
0x1592b,
0x1592c,
0x16bdf,
0x16be0,
0x16be1,
0x17e95,
0x19149,
0x1a3fd,
0x1b6b1,
0x15a26,
0x15a27,
0x15a28,
0x16cda,
0x16cdb,
0x16cdc,
0x16cdd]

def inputCode19 : Array Nat :=
#[0x17f90,
0x17f91,
0x19245,
0x1a4f9,
0x1b7ad,
0x15b24,
0x16dd6,
0x16dd8,
0x16dd9,
0x1808c,
0x1808d,
0x19340,
0x19341,
0x1a5f5,
0x1b8a9,
0x15c20,
0x16ed2,
0x16ed4,
0x18188,
0x1943c,
0x1a6f0,
0x1b9a4,
0x15d1c,
0x16fd0,
0x16fd1,
0x18284,
0x18285,
0x19538,
0x19539,
0x1a7ec,
0x1a7ed,
0x1baa1,
0x170cc,
0x170cd,
0x18380,
0x18381,
0x19634,
0x19635,
0x1a8e8,
0x1a8e9,
0x1bb9c,
0x1bb9d,
0x1847c,
0x1847d,
0x19730,
0x19731,
0x1a9e4,
0x1a9e5,
0x1bc98,
0x1bc99,
0x1982c,
0x1982d,
0x1aae0,
0x1aae1,
0x1bd94,
0x1bd95,
0x1abda,
0x1abdc,
0x1abdd,
0x1be90,
0x1be91,
0x1bf8c,
0x1bf8d,
0x15148,
0x15838,
0x15a30,
0x15155,
0x16409,
0x176bd,
0x18971,
0x19c25,
0x1aed9,
0x1515a,
0x1640e,
0x176c2,
0x18976,
0x19c2a,
0x1aede,
0x15256,
0x1650a,
0x177be,
0x18a72,
0x19d26,
0x1afda,
0x15352,
0x16606,
0x178ba,
0x18b6e,
0x19e22,
0x1b0d6,
0x1544e,
0x16702,
0x179b6,
0x18c6a,
0x19f1e,
0x1b1d2]

def inputCode20 : Array Nat :=
#[0x1554a,
0x167fe,
0x17ab2,
0x18d66,
0x1a01a,
0x1b2ce,
0x15646,
0x168fa,
0x17bae,
0x18e62,
0x1a116,
0x1b3ca,
0x15742,
0x169f6,
0x17caa,
0x18f5e,
0x1a212,
0x1b4c6,
0x1583d,
0x1583e,
0x16af3,
0x17da7,
0x1905b,
0x1a30f,
0x1b5c3,
0x15938,
0x1593a,
0x16bed,
0x16bee,
0x16bef,
0x17ea3,
0x19157,
0x1a40b,
0x1b6bf,
0x15a34,
0x15a35,
0x15a36,
0x16ce8,
0x16cea,
0x16ceb,
0x17f9e,
0x17f9f,
0x19253,
0x1a507,
0x1b7bb,
0x15b30,
0x15b32,
0x16de4,
0x16de5,
0x16de6,
0x16de7,
0x18099,
0x1809a,
0x1809b,
0x1934e,
0x1934f,
0x1a603,
0x1b8b7,
0x15c2e,
0x16ee1,
0x16ee2,
0x16ee3,
0x18194,
0x18196,
0x18197,
0x1944a,
0x1944b,
0x1a6fe,
0x1a6ff,
0x1b9b3,
0x15d2a,
0x16fde,
0x18290,
0x18292,
0x19546,
0x1a7fa,
0x1baae,
0x170da,
0x170db,
0x1838d,
0x1838e,
0x1838f,
0x19642,
0x19643,
0x1a8f6,
0x1a8f7,
0x1bbab,
0x1848a,
0x1848b,
0x1973e,
0x1973f,
0x1a9f2,
0x1a9f3,
0x1bca6,
0x1bca7,
0x1983a]

def inputCode21 : Array Nat :=
#[0x1983b,
0x1aaed,
0x1aaee,
0x1aaef,
0x1bda2,
0x1bda3,
0x1abea,
0x1abeb,
0x1be9e,
0x1be9f,
0x1bf9a,
0x1bf9b,
0x15156,
0x212,
0x30e,
0x40a,
0x506,
0x602,
0x31c,
0x418,
0x514,
0x610,
0x426,
0x522,
0x61e,
0x530,
0x62c,
0x63a,
0x84e,
0x94a,
0xa46,
0xb42,
0xc3e,
0xd3a,
0xe36,
0xf32,
0x102e,
0x112a,
0x958,
0xa54,
0xb50,
0xc4c,
0xa62,
0xb5e,
0xc5a,
0xd56,
0xe52,
0xf4e,
0x104a,
0x1146,
0xb6c,
0xc68,
0xd64,
0xe60,
0xf5c,
0x1058,
0x1154,
0xc76,
0xd72,
0xe6e,
0xf6a,
0x1066,
0x1162,
0xd80,
0xe7c,
0xf78,
0x1074,
0x1170,
0x3a2f,
0x3941,
0x4ddf,
0x4c03,
0xf48f,
0x10743,
0x119f7,
0x12cab,
0x13f5f,
0xf4ab,
0x1075f,
0x11a13,
0x12cc7,
0x13f7b,
0x1076d,
0x11a21,
0x12cd5,
0x13f89,
0xf4c7,
0x1077b,
0x11a2f,
0x12ce3,
0x13f97,
0xf4d5,
0x10789,
0x11a3d,
0x12cf1,
0x13fa5]

def inputCode22 : Array Nat :=
#[0x4cff,
0xf58b,
0x1083f,
0x11af3,
0x12da7,
0x1405b,
0xf5a7,
0x1085b,
0x11b0f,
0x12dc3,
0x14077,
0xf5b5,
0x10869,
0x11b1d,
0x12dd1,
0x14085,
0xf5c3,
0x10877,
0x11b2b,
0x12ddf,
0x14093,
0xf5d1,
0x10885,
0x11b39,
0x12ded,
0x140a1,
0xf687,
0x1093b,
0x11bef,
0x12ea3,
0x14157,
0xf6a3,
0x10957,
0x11c0b,
0x12ebf,
0x14173,
0xf6b1,
0x10965,
0x11c19,
0x12ecd,
0x14181,
0xf6bf,
0x10973,
0x11c27,
0x12edb,
0x1418f,
0xf6cd,
0x10981,
0x11c35,
0x12ee9,
0x1419d,
0xf783,
0x10a37,
0x11ceb,
0x12f9f,
0x14253,
0xf79f,
0x10a53,
0x11d07,
0x12fbb,
0x1426f,
0xf7ad,
0x10a61,
0x11d15,
0x12fc9,
0x1427d,
0xf7bb,
0x10a6f,
0x11d23,
0x12fd7,
0x1428b,
0xf7c9,
0x10a7d,
0x11d31,
0x12fe5,
0x14299,
0xf87f,
0x10b33,
0x11de7,
0x1309b,
0x1434f,
0xf89b,
0x10b4f,
0x11e03,
0x130b7,
0x1436b,
0xf8a9,
0x10b5d,
0x11e11,
0x130c5,
0x14379,
0xf8b7,
0x10b6b,
0x11e1f,
0x130d3,
0x14387]

def inputCode23 : Array Nat :=
#[0xf8c5,
0x10b79,
0x11e2d,
0x130e1,
0x14395,
0xf97b,
0x10c2f,
0x11ee3,
0x13197,
0x1444b,
0xf997,
0x10c4b,
0x11eff,
0x131b3,
0x14467,
0xf9a5,
0x10c59,
0x11f0d,
0x131c1,
0x14475,
0xf9b3,
0x10c67,
0x11f1b,
0x131cf,
0x14483,
0xf9c1,
0x10c75,
0x11f29,
0x131dd,
0x14491,
0xb0a3,
0xafb5,
0xc357,
0xc269,
0xd60b,
0xd51d,
0xe8bf,
0xe7d1,
0xfa85,
0x10d39,
0x11fed,
0x132a1,
0x14555,
0xc453,
0xc277,
0xd707,
0xd52b,
0xe9bb,
0xe7df,
0xfc6f,
0xfa93,
0x10f23,
0x10d47,
0x121d7,
0x11ffb,
0x1348b,
0x132af,
0x1473f,
0x14563,
0xd803,
0xd539,
0xeab7,
0xe7ed,
0xfaa1,
0x10d55,
0x12009,
0x132bd,
0x14571,
0xebb3,
0xe7fb,
0xfe67,
0xfaaf,
0x1111b,
0x10d63,
0x123cf,
0x12017,
0x13683,
0x132cb,
0x14937,
0x1457f,
0xff63,
0xfabd,
0x11217,
0x10d71,
0x124cb,
0x12025,
0x1377f,
0x132d9,
0x14a33,
0x1458d,
0xc461,
0xc373,
0xd715,
0xd627,
0xe9c9,
0xe8db]

def inputCode24 : Array Nat :=
#[0xfc7d,
0x10f31,
0x121e5,
0x13499,
0x1474d,
0xd811,
0xd635,
0xeac5,
0xe8e9,
0xebc1,
0xe8f7,
0xfe75,
0x11129,
0x123dd,
0x13691,
0x14945,
0xff71,
0x11225,
0x124d9,
0x1378d,
0x14a41,
0xd81f,
0xd731,
0xead3,
0xe9e5,
0xfd87,
0xfc99,
0x10f4d,
0x12201,
0xebcf,
0xe9f3,
0xfca7,
0x10f5b,
0x1220f,
0x134c3,
0x14777,
0xff7f,
0xfcb5,
0x11233,
0x124e7,
0x1379b,
0x14a4f,
0xebdd,
0xeaef,
0xfda3,
0x11057,
0x1230b,
0x135bf,
0x14873,
0xff8d,
0x11241,
0x124f5,
0x137a9,
0x14a5d,
0xff9b,
0x1124f,
0x12503,
0x137b7,
0x14a6b]

def inputCode (i : Nat) : Nat :=
  (if i < 1152 then (if i < 576 then (if i < 288 then (if i < 96 then inputCode0 else (if i < 192 then inputCode1 else inputCode2)) else (if i < 384 then inputCode3 else (if i < 480 then inputCode4 else inputCode5))) else (if i < 864 then (if i < 672 then inputCode6 else (if i < 768 then inputCode7 else inputCode8)) else (if i < 960 then inputCode9 else (if i < 1056 then inputCode10 else inputCode11)))) else (if i < 1728 then (if i < 1440 then (if i < 1248 then inputCode12 else (if i < 1344 then inputCode13 else inputCode14)) else (if i < 1536 then inputCode15 else (if i < 1632 then inputCode16 else inputCode17))) else (if i < 2016 then (if i < 1824 then inputCode18 else (if i < 1920 then inputCode19 else inputCode20)) else (if i < 2208 then (if i < 2112 then inputCode21 else inputCode22) else (if i < 2304 then inputCode23 else inputCode24))))).getD (i%96) 1

def learnedCode0 : Array Nat :=
#[0x43cb,
0x43cd,
0x43cf,
0x43d1,
0x43d3,
0x43d5,
0x43db,
0x43dd,
0x43df,
0x43e1,
0x43e3,
0x43e5,
0x100a03eb,
0x43ed,
0x43ef,
0x43f1,
0x43f3,
0x43f5,
0x100a83fd,
0x10fa83fd,
0x43ff,
0x4401,
0x4403,
0x4405,
0x100b040f,
0x10ff040f,
0x4411,
0x4413,
0x4415,
0x100b8421,
0x11038421,
0x4423,
0x4425,
0x100c0433,
0x11080433,
0x4435,
0x110c0441,
0x110c8443,
0x4445,
0x11100451,
0x11108453,
0x4455,
0x11140461,
0x11148463,
0x4465,
0x11180471,
0x11188473,
0x4475,
0x111c0481,
0x111c8483,
0x4485,
0x11200491,
0x11208493,
0x4495,
0x100f84a5,
0x112484a5,
0x44fb,
0x44fd,
0x44ff,
0x4501,
0x4503,
0x4505,
0x1012850b,
0x450d,
0x450f,
0x4511,
0x4513,
0x4515,
0x1142851b,
0x451d,
0x451f,
0x4521,
0x4523,
0x4525,
0x1013852d,
0x1146852d,
0x452f,
0x4531,
0x4533,
0x4535,
0x1014053f,
0x114b053f,
0x4541,
0x4543,
0x4545,
0x10148551,
0x114f8551,
0x4553,
0x4555,
0x10150563,
0x11540563,
0x4565,
0x11580571,
0x11588573,
0x4575,
0x115c0581]

def learnedCode1 : Array Nat :=
#[0x115c8583,
0x4585,
0x11600591,
0x11608593,
0x4595,
0x116405a1,
0x116485a3,
0x45a5,
0x116805b1,
0x116885b3,
0x45b5,
0x116c05c1,
0x116c85c3,
0x45c5,
0x101885d5,
0x117085d5,
0x462b,
0x462d,
0x462f,
0x4631,
0x4633,
0x4635,
0x101b863b,
0x463d,
0x463f,
0x4641,
0x4643,
0x4645,
0x101c064d,
0x118e864d,
0x464f,
0x4651,
0x4653,
0x4655,
0x1192865b,
0x1193065d,
0x465f,
0x4661,
0x4663,
0x4665,
0x101d066f,
0x1197066f,
0x4671,
0x4673,
0x4675,
0x101d8681,
0x119b8681,
0x4683,
0x4685,
0x101e0693,
0x11a00693,
0x4695,
0x11a406a1,
0x11a486a3,
0x46a5,
0x11a806b1,
0x11a886b3,
0x46b5,
0x11ac06c1,
0x11ac86c3,
0x46c5,
0x11b006d1,
0x11b086d3,
0x46d5,
0x11b406e1,
0x11b486e3,
0x46e5,
0x11b806f1,
0x11b886f3,
0x46f5,
0x10218705,
0x11bc8705,
0x475b,
0x475d,
0x475f,
0x4761,
0x4763,
0x4765,
0x1024876b,
0x476d,
0x476f,
0x4771,
0x4773,
0x4775,
0x1025077d,
0x11da877d,
0x477f,
0x4781,
0x4783,
0x4785,
0x1025878f,
0x11df078f,
0x4791,
0x4793,
0x4795,
0x11e3079d]

def learnedCode2 : Array Nat :=
#[0x11e3879f,
0x47a1,
0x47a3,
0x47a5,
0x102687b1,
0x11e787b1,
0x47b3,
0x47b5,
0x102707c3,
0x11ec07c3,
0x47c5,
0x11f007d1,
0x11f087d3,
0x47d5,
0x11f407e1,
0x11f487e3,
0x47e5,
0x11f807f1,
0x11f887f3,
0x47f5,
0x11fc0801,
0x11fc8803,
0x4805,
0x12000811,
0x12008813,
0x4815,
0x12040821,
0x12048823,
0x4825,
0x102a8835,
0x12088835,
0x488b,
0x488d,
0x488f,
0x4891,
0x4893,
0x4895,
0x102d889b,
0x489d,
0x489f,
0x48a1,
0x48a3,
0x48a5,
0x102e08ad,
0x122688ad,
0x48af,
0x48b1,
0x48b3,
0x48b5,
0x102e88bf,
0x122b08bf,
0x48c1,
0x48c3,
0x48c5,
0x102f08d1,
0x122f88d1,
0x48d3,
0x48d5,
0x123388df,
0x123408e1,
0x48e3,
0x48e5,
0x103008f3,
0x123808f3,
0x48f5,
0x123c0901,
0x123c8903,
0x4905,
0x12400911,
0x12408913,
0x4915,
0x12440921,
0x12448923,
0x4925,
0x12480931,
0x12488933,
0x4935,
0x124c0941,
0x124c8943,
0x4945,
0x12500951,
0x12508953,
0x4955,
0x10338965,
0x12548965,
0x49bb,
0x49bd,
0x49bf,
0x49c1,
0x49c3,
0x49c5,
0x103689cb,
0x49cd,
0x49cf,
0x49d1,
0x49d3]

def learnedCode3 : Array Nat :=
#[0x49d5,
0x103709dd,
0x127289dd,
0x49df,
0x49e1,
0x49e3,
0x49e5,
0x103789ef,
0x127709ef,
0x49f1,
0x49f3,
0x49f5,
0x10380a01,
0x127b8a01,
0x4a03,
0x4a05,
0x10388a13,
0x12800a13,
0x4a15,
0x12840a21,
0x12848a23,
0x4a25,
0x12880a31,
0x12888a33,
0x4a35,
0x128c0a41,
0x128c8a43,
0x4a45,
0x12900a51,
0x12908a53,
0x4a55,
0x12940a61,
0x12948a63,
0x4a65,
0x12980a71,
0x12988a73,
0x4a75,
0x129c0a81,
0x129c8a83,
0x4a85,
0x103c8a95,
0x12a08a95,
0x4aed,
0x4aef,
0x4af1,
0x4af3,
0x4af5,
0x103f8afd,
0x4aff,
0x4b01,
0x4b03,
0x4b05,
0x10400b0f,
0x12bf0b0f,
0x4b11,
0x4b13,
0x4b15,
0x10408b21,
0x12c38b21,
0x4b23,
0x4b25,
0x10410b33,
0x12c80b33,
0x4b35,
0x12cc8b45,
0x12d30b5d,
0x12d38b5f,
0x12d40b61,
0x12d48b63,
0x12d50b65,
0x4bf7,
0x4be7,
0x4bd7,
0x4bc7,
0x4bb7,
0x4ba7,
0x4b97,
0x4b87,
0x4d4d,
0x4d4f,
0x4d51,
0x4d53,
0x4d55,
0x10518d5d,
0x4d5f,
0x4d61,
0x4d63,
0x4d65,
0x10520d6f,
0x13570d6f,
0x4d71,
0x4d73,
0x4d75,
0x10528d81,
0x135b8d81,
0x4d83]

def learnedCode4 : Array Nat :=
#[0x4d85,
0x10530d93,
0x13600d93,
0x4d95,
0x13648da5,
0x13738ddf,
0x13740de1,
0x13748de3,
0x13750de5,
0x4e57,
0x4e47,
0x4e37,
0x4e27,
0x4e17,
0x4e07,
0x4df7,
0x4de7,
0x4dd7,
0x4dc7,
0x4e7d,
0x4e7f,
0x4e81,
0x4e83,
0x4e85,
0x105a8e8d,
0x4e8f,
0x4e91,
0x4e93,
0x4e95,
0x105b0e9f,
0x13a30e9f,
0x4ea1,
0x4ea3,
0x4ea5,
0x105b8eb1,
0x13a78eb1,
0x4eb3,
0x4eb5,
0x105c0ec3,
0x4ec5,
0x13b08ed5,
0x13c40f21,
0x13c48f23,
0x13c50f25,
0x4f87,
0x4f77,
0x4f67,
0x4f57,
0x4f47,
0x4f37,
0x4f27,
0x4f17,
0x4fad,
0x4faf,
0x4fb1,
0x4fb3,
0x4fb5,
0x10638fbd,
0x4fbf,
0x4fc1,
0x4fc3,
0x4fc5,
0x10640fcf,
0x13ef0fcf,
0x4fd1,
0x4fd3,
0x4fd5,
0x10648fe1,
0x13f38fe1,
0x4fe3,
0x4fe5,
0x10650ff3,
0x13f80ff3,
0x4ff5,
0x10659005,
0x13fc9005,
0x14149063,
0x14151065,
0x50b7,
0x50a7,
0x5097,
0x5087,
0x5077,
0x5067,
0x5057,
0x5047,
0x5037,
0x5027,
0x50dd,
0x50df,
0x50e1,
0x50e3,
0x50e5,
0x106c90ed,
0x50ef,
0x50f1]

def learnedCode5 : Array Nat :=
#[0x50f3,
0x50f5,
0x106d10ff,
0x143b10ff,
0x5101,
0x5103,
0x5105,
0x106d9111,
0x143f9111,
0x5113,
0x5115,
0x14441123,
0x5125,
0x14489135,
0x146491a3,
0x146511a5,
0x51e7,
0x51d7,
0x51c7,
0x51b7,
0x51a7,
0x5197,
0x5187,
0x5177,
0x5167,
0x5157,
0x604b,
0x604d,
0x604f,
0x6051,
0x6053,
0x6055,
0x605b,
0x605d,
0x605f,
0x6061,
0x6063,
0x6065,
0x606b,
0x606d,
0x606f,
0x6071,
0x6073,
0x6075,
0x607b,
0x607d,
0x607f,
0x6081,
0x6083,
0x6085,
0x608b,
0x608d,
0x608f,
0x6091,
0x6093,
0x6095,
0x609b,
0x609d,
0x609f,
0x60a1,
0x60a3,
0x60a5,
0x60ab,
0x60ad,
0x60af,
0x60b1,
0x60b3,
0x60b5,
0x60bb,
0x60bd,
0x60bf,
0x60c1,
0x60c3,
0x60c5,
0x104ba0cb,
0x60cd,
0x60cf,
0x60d1,
0x60d3,
0x60d5,
0x18368153,
0x1054a0dd,
0x1832a0dd,
0x60df,
0x60e1,
0x60e3,
0x60e5,
0x105da0ef,
0x183720ef,
0x60f1,
0x60f3,
0x60f5,
0x1066a101,
0x183ba101,
0x6103,
0x6105]

def learnedCode6 : Array Nat :=
#[0x106fa113,
0x18402113,
0x6115,
0x1078a125,
0x1844a125,
0x6157,
0x617b,
0x617d,
0x617f,
0x6181,
0x6183,
0x6185,
0x618b,
0x618d,
0x618f,
0x6191,
0x6193,
0x6195,
0x619b,
0x619d,
0x619f,
0x61a1,
0x61a3,
0x61a5,
0x61ab,
0x61ad,
0x61af,
0x61b1,
0x61b3,
0x61b5,
0x61bb,
0x61bd,
0x61bf,
0x61c1,
0x61c3,
0x61c5,
0x61cb,
0x61cd,
0x61cf,
0x61d1,
0x61d3,
0x61d5,
0x61db,
0x61dd,
0x61df,
0x61e1,
0x61e3,
0x61e5,
0x104321eb,
0x61ed,
0x61ef,
0x61f1,
0x61f3,
0x61f5,
0x187aa1fb,
0x61fd,
0x61ff,
0x6201,
0x6203,
0x6205,
0x18828155,
0x1055220d,
0x187ea20d,
0x620f,
0x6211,
0x6213,
0x6215,
0x105e221f,
0x1883221f,
0x6221,
0x6223,
0x6225,
0x10672231,
0x1887a231,
0x6233,
0x6235,
0x10702243,
0x188c2243,
0x6245,
0x10792255,
0x1890a255,
0x62ab,
0x62ad,
0x62af,
0x62b1,
0x62b3,
0x62b5,
0x62bb,
0x62bd,
0x62bf,
0x62c1,
0x62c3,
0x62c5,
0x62cb,
0x62cd,
0x62cf]

def learnedCode7 : Array Nat :=
#[0x62d1,
0x62d3,
0x62d5,
0x62db,
0x62dd,
0x62df,
0x62e1,
0x62e3,
0x62e5,
0x62eb,
0x62ed,
0x62ef,
0x62f1,
0x62f3,
0x62f5,
0x62fb,
0x62fd,
0x62ff,
0x6301,
0x6303,
0x6305,
0x630b,
0x630d,
0x630f,
0x6311,
0x6313,
0x6315,
0x18c6810f,
0x1043a31b,
0x631d,
0x631f,
0x6321,
0x6323,
0x6325,
0x104ca32d,
0x18c6a32d,
0x632f,
0x6331,
0x6333,
0x6335,
0x18caa33b,
0x18cb233d,
0x633f,
0x6341,
0x6343,
0x6345,
0x18d2817b,
0x105ea34f,
0x18cf234f,
0x6351,
0x6353,
0x6355,
0x1067a361,
0x18d3a361,
0x6363,
0x6365,
0x1070a373,
0x18d82373,
0x6375,
0x18dca385,
0x63db,
0x63dd,
0x63df,
0x63e1,
0x63e3,
0x63e5,
0x63eb,
0x63ed,
0x63ef,
0x63f1,
0x63f3,
0x63f5,
0x63fb,
0x63fd,
0x63ff,
0x6401,
0x6403,
0x6405,
0x640b,
0x640d,
0x640f,
0x6411,
0x6413,
0x6415,
0x641b,
0x641d,
0x641f,
0x6421,
0x6423,
0x6425,
0x642b,
0x642d,
0x642f,
0x6431,
0x6433,
0x6435]

def learnedCode8 : Array Nat :=
#[0x643b,
0x643d,
0x643f,
0x6441,
0x6443,
0x6445,
0x19128111,
0x1044244b,
0x644d,
0x644f,
0x6451,
0x6453,
0x6455,
0x104d245d,
0x1912a45d,
0x645f,
0x6461,
0x6463,
0x6465,
0x191a8159,
0x1056246f,
0x1917246f,
0x6471,
0x6473,
0x6475,
0x191aa47b,
0x191b247d,
0x191ba47f,
0x6481,
0x6483,
0x6485,
0x192281a1,
0x10682491,
0x191fa491,
0x6493,
0x6495,
0x107124a3,
0x192424a3,
0x64a5,
0x107a24b5,
0x1928a4b5,
0x64e7,
0x650b,
0x650d,
0x650f,
0x6511,
0x6513,
0x6515,
0x651b,
0x651d,
0x651f,
0x6521,
0x6523,
0x6525,
0x652b,
0x652d,
0x652f,
0x6531,
0x6533,
0x6535,
0x653b,
0x653d,
0x653f,
0x6541,
0x6543,
0x6545,
0x654b,
0x654d,
0x654f,
0x6551,
0x6553,
0x6555,
0x655b,
0x655d,
0x655f,
0x6561,
0x6563,
0x6565,
0x656b,
0x656d,
0x656f,
0x6571,
0x6573,
0x6575,
0x195e8113,
0x1044a57b,
0x657d,
0x657f,
0x6581,
0x6583,
0x6585,
0x19628137,
0x104da58d,
0x195ea58d,
0x658f,
0x6591]

def learnedCode9 : Array Nat :=
#[0x6593,
0x6595,
0x1966815b,
0x1056a59f,
0x1963259f,
0x65a1,
0x65a3,
0x65a5,
0x105fa5b1,
0x1967a5b1,
0x65b3,
0x65b5,
0x196aa5bb,
0x196b25bd,
0x196ba5bf,
0x196c25c1,
0x65c3,
0x65c5,
0x1071a5d3,
0x197025d3,
0x65d5,
0x107aa5e5,
0x1974a5e5,
0x663b,
0x663d,
0x663f,
0x6641,
0x6643,
0x6645,
0x664b,
0x664d,
0x664f,
0x6651,
0x6653,
0x6655,
0x665b,
0x665d,
0x665f,
0x6661,
0x6663,
0x6665,
0x666b,
0x666d,
0x666f,
0x6671,
0x6673,
0x6675,
0x667b,
0x667d,
0x667f,
0x6681,
0x6683,
0x6685,
0x668b,
0x668d,
0x668f,
0x6691,
0x6693,
0x6695,
0x669b,
0x669d,
0x669f,
0x66a1,
0x66a3,
0x66a5,
0x19aa8115,
0x104526ab,
0x66ad,
0x66af,
0x66b1,
0x66b3,
0x66b5,
0x104e26bd,
0x19aaa6bd,
0x66bf,
0x66c1,
0x66c3,
0x66c5,
0x19b2815d,
0x105726cf,
0x19af26cf,
0x66d1,
0x66d3,
0x66d5,
0x106026e1,
0x19b3a6e1,
0x66e3,
0x66e5,
0x106926f3,
0x19b826f3,
0x66f5,
0x19baa6fb,
0x19bb26fd,
0x19bba6ff,
0x19bc2701,
0x19bca703]

def learnedCode10 : Array Nat :=
#[0x6705,
0x19c0a715,
0x516245cd175,
0x144f9151,
0x14479131,
0x14609195,
0x14079031,
0x1984a604,
0x5172460d185,
0x4de036f8dac082819e37c63b3,
0x18eca3a4,
0x4de036f8dac067815e37c4e35,
0x107901e2067019a055010f04cc15d,
0x146891b5,
0x144c1143,
0x41e407881c006f8154054a58d,
0x41e8068015804e4179,
0x45f417c05e2,
0x485421480b0,
0x1094819e04c812f04e4155,
0x4254071013404bc15505e634b,
0x104c8111054e34b,
0x104d8153067e59b,
0x104e0153070e6cb,
0x1259014f082c22f094c277,
0x105341e7082c22f094c277,
0x1053c1e7082c22f094c277,
0x105441e7082c22f094c277,
0x1052c1e7082c22f094c277,
0x627489c8250,
0x1070819e0444153070634b,
0x105241e7082c22f094c277,
0x18c68de43708dc005501c1385634b,
0x64d4930a4b0927a47c91681c4054c1c1079c20b08bc25309de34b,
0x13680db3,
0x4d92364020b08bc25309dcdb3,
0x1360020b08bc25309dcdb3,
0x420b08bc25309dcdb3,
0x193524c292c249e91f245a07101c20678153070420b08bc25309de34b,
0x104241e3081c22b093c273,
0x11bc814b079c20b094c277,
0x1079c20b094c2772a54db3,
0x1040c1e3081c22b093c273,
0x4d802c801e7082c22b094c2772d04da3,
0x104081e7082c22b094c2772d04d6f,
0x4d6e079c20b094c277284cda1,
0x193524c292c249e91f245a83701c40678136054c1c1082c25309de34b966e6cb,
0x12a08151079c22f094c277,
0x4d802c801e7081c22f094c2772d04da3,
0x1254814f079c22f094c277,
0x4d802c801e7081c22f094c2772d04db3,
0x64d4930a4b0927a47c916a0dc071019e04d8153070425309de34b966e6cb,
0x1041c1e3081c22b093c273,
0x193524c292c249e91f245a83701c40678136054c1c109de34b966e6cb,
0x64d4930a4b0927a47c916a0dc071019e04d8153070634b966e6cb,
0x60dc067817e04d815306041c18d2e6cb,
0x11350046,
0x113504d2,
0x1181006a,
0x11810602,
0x11cd008e,
0x11cd0732,
0x121900b2,
0x126500d6,
0x12650992,
0x12b100fa,
0x12b10ac2,
0x1043cb75,
0x10444b85,
0x1044cb95,
0x10454ba5,
0x1045cbb5,
0x10464bc5,
0x1046cbd5,
0x12fd011e,
0x12fd0bf2,
0x1054cdb5,
0x10554dc5,
0x10564de5,
0x1056cdf5,
0x10574e05,
0x13950166,
0x105ecf05,
0x105fcf25,
0x10604f35,
0x13e1018a,
0x1066d015,
0x10675025,
0x1067d035,
0x10685045,
0x10695065,
0x142d01ae,
0x142d10b2,
0x106fd145,
0x10705155,
0x1070d165]

def learnedCode11 : Array Nat :=
#[0x10715175,
0x1071d185,
0x1072d1a5,
0x147901d2,
0x147911e2,
0x1093e145,
0x18550272,
0x18552152,
0x18a10274,
0x18a12282,
0x18ed0276,
0x109564d5,
0x19390278,
0x193924e2,
0x1985027a,
0x19d1027c,
0x19d12742,
0x12088105078c20708ac24f,
0x420708ac24f09ccb21,
0x11c10103081c22b093c273,
0x105d41e908342310954279,
0x12088105078c20708ac273,
0x12a50151082c22f094c277,
0x191281c6054c19d067e48b,
0x644a07181c004cc153067e48b,
0x106e41ed0844235096427d,
0x106ec1ed0844235096427d,
0x106f41ed0844235096427d,
0x106dc1ed0844235096427d,
0x515207181c404dc1a507ad1b5,
0x19af0159070e6dd,
0x106d821108d425909f5121,
0x120d01b90844235096427d,
0x106d821108d425909f5131,
0x125901bb0844235096427d,
0x106d821108d425909f5141,
0x12a501bd0844235096427d,
0x404201004d514f464d,
0x4042010004b135464b,
0x4042010004f135464b,
0x408a022004201004d514f4735,
0x41b7084423509f50ff,
0x40ae02b008a02200511cd4865,
0x1192808a0220735,
0x40ae02b0042010006f1354865,
0x40ae02b008a022004201004d51cd4865,
0x1022808805bc1e90954735,
0x103480d005cc1e90954995,
0x102b80ac05c41e90954865,
0x105b41e908342310954279,
0x105c41e908342310954279,
0x105bc1e908342310954279,
0x645c91681c4068019f,
0x4f243c08ee03b7819c04d4f45,
0x192c24ae067013507a425509e64d1,
0x41c607101ed0844235096427d,
0x64d4930a4b0927a47c916a3928e0236e8d3233a07101c20574181072e3b3,
0x633a37d01c205501530564df3,
0x64d4930a4b0927a49c05e0f13,
0x19aa81c604dc15307041c5,
0x633a070815a05501530564e15,
0x67349c8a7109bfa6dc07181c004e0153070c1c5,
0x19cd27229c426fe9bf01c607081c0,
0x19cd27229c426fe9bf116407181c2,
0x106d821108d425909f5153,
0x421108d425909f5153,
0x12a081bd07b4211096427d,
0x513006f1153,
0x117905d206d4211096427d,
0x1211083206e4211096427d,
0x125481bb07b4211096427d,
0x117081b507b4211096427d,
0x107b4211096427d1a4d153,
0x11bc81b707b4211096427d,
0x512044381ed084425909f5131,
0x143f81ed084425909f5153,
0x41ed084425909f5153,
0x19d127329c426fe0845153,
0x41ed084423509f50ff,
0x12a90a9206f421108d427d,
0x125d096206ec21108d427d,
0x125481bb07b421108d427d,
0x485421081b908d427d,
0x11c5070206dc21108d427d,
0x120881b907b421108d427d,
0x144c01ed084423509f5153,
0x107b421108d427d234511f,
0x19d127229c426fe0845153,
0x11bc81b707b421108d4259,
0x41ed084423509650ff,
0x117081b507b421108d4259,
0x41ed0844235096510f,
0x44b206cc23509644d3,
0x485421081b908d4259,
0x12a90a9206f421108d4259,
0x513043f01ed08442350965153]

def learnedCode12 : Array Nat :=
#[0x143f01ed08442350965153,
0x112904a201001b308d4259,
0x120881b907b421108d4259,
0x107b421108d425910cd153,
0x144781ed08442350965153,
0x19cd27229c426fe0845153,
0x112481b307b4235096427d,
0x471406dc235096427d,
0x11bc81b707b4235096427d,
0x144381ed08d425909f511f,
0x41ed08d425909f50ff,
0x117081b507b4235096427d,
0x41ed08d425909f510f,
0x67349c8a7109bf9153,
0x41c205e817804e415305741d1,
0x193524c292c249e9270f240600178,
0x19cd27229c426fe9bf113f,
0x41ed08d425909f5141,
0x421108d425909f5141,
0x67329bf8235096427d4506731,
0x41ed084425909f5111,
0x41ed084425909f5121,
0x144801ed084425909f5131,
0x67349cca7109bf9141,
0x510e06e81ed084423509f5141,
0x107b421108d427d23cd141,
0x41ed084423509f5141,
0x144c01ed08442350965141,
0x67349c8a7109bf9141,
0x19bfa6dc4589140071815404e4153067c1c546d670f,
0x19cd27229c4270e9bf916207181c007b51b5,
0x67349c8a7109bfa6dc45881c60550139054c19f07151b5,
0x19cd27229c4270e46d11d5,
0x19cd27229c426fe9b725f297825ce96711b407181c54756613,
0x660497ca5e0973a59c47501c606941c5,
0x66bc0718139054c19f070c1c5,
0x19cd27229c426fe9b7260497ca5e0973a59c46d01c607166ed,
0x41c205e817804e415305741d3,
0x6274898a25089391b404e51d5,
0x644a071818005e0153067419f,
0x19bfa6bc98125f297825ce96711b407181c20670139054c1c5,
0x66fe9af260497ca5e0973a59c07181c20670139054c1c5,
0x66bc91281c604e4153067c1c5,
0x66dc9aa81c60708153067c1c5,
0x19aaa44a0718153067c1c5,
0x67349c8a7109bfa6fc07181c4,
0x66bc07181c40600153070c1eb083c233095c27b,
0x146d01a5083c233095c27b,
0x644a071013705e419f,
0x144c9145,
0x64d4930a4b0927a49c0600178,
0x1917017f067e48d,
0x19cd27229c426fe8e4a380468815d47563b3,
0x18e4a3808db91d4468815d47963b3,
0x67249c4a7009b7a6cc9aea3928e0236e07181c407081c006923b3,
0x67249c4a7009bf9141,
0x417805d8154054811304dc1a5,
0x18512132848211e4210113,
0x140c01a6414e59d,
0x644a3c101a005f81760560179,
0x425407101a0054c17b,
0x66de07181c404e015305641c3,
0x1070819e054c159,
0x66dc88281c00690180054c1c3,
0x6274898a25088fa23c4690139,
0x620a0700153056417f,
0x107181c40678153056620b,
0x107101c00678153056620b,
0x10700153056417f,
0x4153056417f,
0x19b701c4054815906941c1070d1b5,
0x1070819e05e815d07041cb,
0x66dc07101a0067815205641a507051b5,
0x107101a006041bf07041cd,
0x515245001c407081a0067817a07041cd45ce6db,
0x67209b701c4068019e054815906941c1,
0x614484ca120843a0ec06f815a04d811506941cf,
0x198125f297825de46d01a5,
0x147111b406f815206941c1070e6cb,
0x673447511d2,
0x19cd272247111c2,
0x147111b4454914006f815206941c145ce6cb,
0x51c446d1152450019e05e815206941c145ce6cb,
0x19b701c4068019e054815906941c1,
0x614484ca1304710115,
0x19af26ba05726dd,
0x1379015c05481e7082c22f094c277,
0x18dfa0da07081be067815c0548159,
0x1071015c056417f07066dd,
0x41c4056417f07066dd,
0x1071015905fc1c1,
0x41a4057015207041c5,
0x415905fc1c1,
0x4e04378819e05481e7082c22f094c277,
0x107001be05e0176054810f04cc15b,
0x4106041020708ac24f09ccb51]

def learnedCode13 : Array Nat :=
#[0x12a50109081c22b093c273,
0x1041020708ac24f09ccb51,
0x12590107081c22b093c273,
0x420708ac24f09ccb51,
0x12088105078c22b093c273,
0x11c1014b082c22f094c277,
0x47041bc8103078c22b093c273,
0x12dd0112044010c042010604081e308ac24f09ccbb5,
0x12a08109078c207093c273,
0x4b7404481100430104078c207093c2731c14bb5,
0x4d80082c22f094c2771a04da1,
0x1052820b08bc25309dcd91,
0x11c50702040c207093c273,
0x12548107078c207093c273,
0x4b742cc8b30044811004301080418bb5,
0x12a08109078c20708ac24f,
0x1053820b08bc25309dcda1,
0x4844053422f094c277,
0x11750149082c22f094c277,
0x1053820b08bc25309dcdb1,
0x1368820b08bc25309dcdb1,
0x18df81c00678152056415d,
0x4d6e079c22f094c2771f0cdb1,
0x4d6e05201e708bc25309dcd7f,
0x4d90079c22f094c2771a4cdb1,
0x1208814d079c22f094c277,
0x4d7e35b81e708bc25309dcdb1,
0x135b81e708bc25309dcdb1,
0x41e708bc25309dcdb1,
0x41e7082c25309dcd6f,
0x12a90a92054420b094c277,
0x1254814f079c20b094c277,
0x136801e7082c25309dcdb1,
0x41e7082c25309dcd91,
0x41e7082c25309dcda1,
0x189d22723910133,
0x41e3081c22b093c2732804b2f,
0x104041e3081c22b093c273,
0x12dd01be05d8152043417f,
0x104141e3081c22b093c273,
0x184c210c2e501be05d8152043019d081e11d,
0x61308478b7406f8176054817f06741e5,
0x12548107078c22b093c273,
0x12d001e308ac24f09ccb51,
0x12cc01e308ac24f09ccb41,
0x12e90112044010c043c1e308ac24f09ccbb5,
0x19cd27228512132848210e83b11c446081ca06f8115,
0x184c0ba406f8176054810f05fc19d0794209,
0x11708101078c207093c273,
0x12088105078c207093c273,
0x4b742cc8b3004481100430106078c207093c2732d44bb5,
0x12dd0b322cc0112044010c078c207093c2732d44bb5,
0x4b7404481100430104078c207093c2732cc4bb5,
0x4b742cc8112044010c078c207093c2732d44bb5,
0x11bc8103078c20708ac24f,
0x12548107078c20708ac24f,
0x4b742cc8112044010c04141e3081c22b093cbb5,
0x41e3081c22b093cb21,
0x4b742cc8112044010c078c20708ac24f1a4cbb5,
0x12dd0b3204481100430106078c20708ac24f2d44bb5,
0x185121322dd0b32044811004301e3081c24f2d44bb5,
0x11708101078c20708ac273,
0x12a08109078c20708ac273,
0x4b30078c20708ac27323ccb51,
0x12548107078c20708ac273,
0x12dd0b322cc0112044010c078c20708ac2732d44bb5,
0x41e3081c22b09ccb0f,
0x4b742cc8112044010c078c20708ac2732d44bb5,
0x614484c8b742cc8112044010c078c2072d44bb5,
0x12e901be05d8152043c17f06741e5082422d0944275,
0x6144078c20708acb21,
0x614484c81e3081cb33,
0x18478b7406f8176054817f06741e5,
0x185121322dd0112044010c078c2072d4cbb5,
0x4b402cc8b53,
0x1078c22b093c2732344b31,
0x12cc81e308ac24f09ccb53,
0x41e308ac24f09ccb53,
0x185121328480b74044811004301e32d4cbb5,
0x4159057417f,
0x614484ca1208478b53,
0x18e923928e0236e8db0de40570152,
0x193124b2928248e92301c40600178,
0x61fa2dd015905fe0ff,
0x19b726aa87e9162060015905dc17f,
0x66dc9aaa44a87e91620600133056417f,
0x19b726aa912a274898a25088fa21c88291620600178056417f,
0x66dc9aa8180057017905fc1c5,
0x187e815905fc1bf070e0fd,
0x64c492ca4a0923a48c071017a05e0176,
0x187ea0fe056417f2dce10f,
0x4b74078815905fcb63,
0x1078815905fcb63,
0x1043415905fe10f,
0x60ec2e50b72069015c044015905dc1c52f1610d,
0x41a4060015c04341bf]

def learnedCode14 : Array Nat :=
#[0x12dd0b72043415905fc1c52f1610d,
0x107101a006001780434177,
0x4b74071018005e010d056417f,
0x12e10b74043415905fc1812f1610d,
0x1078810d056417f,
0x105d8152044417905fe0fb,
0x66de0788176056417905fc1bf2f1610d,
0x41e2071018005d815905e417f2f1610d,
0x41e2071018005d8110056417f2f1610d,
0x6274898a25088fa21c8868b94070011404bcbc5,
0x107881c40600176056417f2f1610d,
0x18512132848210c83f81e2,
0x614484ca1208478bc4,
0x107881c40600176056417f,
0x41e20710180056417f,
0x107881c4056417f,
0x41e205d8111056417f,
0x66fe83f8b9407881a4067817605701520554159,
0x19aaa44a89d2262894223e887220a05e015905fc1c5,
0x41e205e0176056417f,
0x10788176056417f,
0x41e2056417f,
0x19aa815905fc1c5,
0x67349c8a7109bfa6fc07101c0,
0x516245001c4070013906951b5,
0x67349c8a7109c391b4,
0x67349cc91d4,
0x146d11a4458914007001390695173,
0x67349c8a7109bf914007101c004e41a5,
0x19b726aa07101c00570159,
0x12dd0176054810d04e417f,
0x66aa056417f,
0x187e8176043c133056417f,
0x105d810c043c15905fc20908b425109d60fd,
0x620a0670176043010f056417f,
0x1843a10c2e501be05d8152043019d,
0x648e92301c4060017a05d817f,
0x105d810c043c139056417f,
0x41760430139056417f,
0x10430139056417f,
0x410d056417f,
0x415905dc17f,
0x67349c8a7109bfa6fc45801ca07001be,
0x415905fc1c3,
0x1056417f,
0x19cd27229c426fe8512132848210e83b11b44608115,
0x19bfa6e0851213284820fe83b01c20700115,
0x63a48e4a3808dba14484ca12083fa0ec37d01e206f815c0560154054810f,
0x19b3817f07166ef,
0x19b301c2057015205fc1c5,
0x106f8176054811105fc1c1,
0x105d815c054811105fc1c1,
0x67349c8a7109bfa6dc9b6817f,
0x105d8152044011505fc1c1,
0x4176057015205fc1c1,
0x644a071017f,
0x19aaa44a070015c054817f,
0x19aaa1fa0700180057015205fc1c5,
0x19aa818005d815c054817f,
0x41760570152045017f,
0x4ba407001be05d8152044417f,
0x614484ca120843a10c83f8ba4044010c,
0x66fe851213284c2120847917207181c0069015c0448110043011504bc1c5,
0x66fe851213284c212084381c607001a40570112044010c045412f070c1c5,
0x105d815c054817f,
0x66fe8832120843918207001a405701150716131,
0x19bfa20c46081ca07001be069015c07151c5,
0x19bfa10e07081c006901760570110043810c04541c5,
0x41c005d815c044010c045417f,
0x1070815c0560111054c155,
0x189d2262894223e88701c005e0176057010c045417f,
0x18512132848210e84320fe2e90b82043810c,
0x10700176057010c045417f,
0x41c005d815c045417f,
0x614484ca12083fa0ec06f8114043810d044417f,
0x66ce9b32134848a11083fa0ec07001be045010e043417f,
0x41c005d815c043417f,
0x19aaa1fa070015c054c17f06fc1c5,
0x66aa87e81c0057015305fc1bf,
0x67349c8a7109bf91a2,
0x19c927129c026fe9b321fa07101c006f8153,
0x145001c006f9173,
0x18512132848210e84320fe2e10114043810c,
0x620c88281c00670178,
0x41c40700176057017f,
0x10700176057017f,
0x106f81760570114043017f,
0x614484ca12083fa0ec2e901be043810c044417f,
0x41be05d815c043017f,
0x1057013805fc1bf,
0x614484ca12083fa0ec0570138045010e043417f,
0x66ce9b3214484ca12083fa0ec07081be045417f07041c5,
0x4176057017f,
0x1851213284820fe83b0ba407081be0434111054c17f,
0x4ba406f8176043417f,
0x63a48e4a3808dba34c8d28db2056015d]

def learnedCode15 : Array Nat :=
#[0x1912a20c88281c005e017f,
0x1912817605e417f,
0x4ba406f817a05d8158044010c055415d,
0x644a06f8176045417f,
0x18e923928e0236e8d3015804c8111054c15d,
0x41be05d8152045417f,
0x420d08c425509e4e9f,
0x497405cc2310954279,
0x120d017108342310954279,
0x614484ca1208478b51,
0x41e308ac24f09ccb21,
0x41e308ac24f09ccb41,
0x41e308ac24f09ccb51,
0x614484ca130078cb51,
0x4b30078c20708ac2732d04b51,
0x46f202280880218735,
0x102b80ac022808803fc20708ac2731cd4865,
0x12c801e3081c22b09ccb31,
0x12c801e3081c22b09ccb51,
0x4b20078c20708ac24f1a4cb51,
0x12cc010404081e3081c22b093cb41,
0x4b2004101e3081c22b093cb51,
0x12c801e3081c22b093cb51,
0x6144078c20708acb51,
0x4b20078c207093c2731f0cb51,
0x4b3004101e3081c24f09ccb41,
0x12c801e3081c24f09ccb51,
0x41e3081c24f09ccb51,
0x614484ca1208438b51,
0x106f8176045417f,
0x1848210e2e50b822dc01be05e0176044412f04cc17f,
0x1848210e2d401be05e817805d811104bc17f,
0x1848210e8328b8406f8176044417f,
0x61208438b5006f8176044417f,
0x66fe9aa916406f81a4060017a05741c1,
0x4b5006f8176044017f,
0x12d401be05d817f,
0x106f817605fe0ff,
0x41be05d817f,
0x631a05e8158055415d,
0x67349c8a7202f501bf,
0x19128178055013905fc1bf,
0x12d40176044017f,
0x67349c8a7109c3a6fe9b7116405e817605fc1c5,
0x67349c8a7109bfa6fc071017a05751b5,
0x19cd27229c4270e9bfa6dc459017a05d817f,
0x18e923928e0236e8d3234a056015d,
0x63a48e4a3808df8db3,
0x63a48e4a390079cdb1,
0x63a48e881e7082cda1,
0x610e071017a05e017605fcdb3,
0x67349c8a7109bf917407181c207001a4060017805501bf,
0x1843817a05e017605fcdb3,
0x63a48e4a3808dba36c3810db20560154,
0x18e923928e0237e3810db2070017805681580550133,
0x18e923928e40e0436c81c005e015a056015404cc1e7,
0x18e923a23810db2070017805681580550133079c20b,
0x41c6060017a05e017605fc1c5,
0x610e05e817805d817f,
0x1843817a05d817f,
0x614484ca120843a10c045010e,
0x610e05d817f,
0x18e923928e0236e8db0e040560154,
0x105d817905fe0fd,
0x63a48e4a3808df8e04070017805681580550133,
0x417a05d811105fe0fd,
0x105e817605fe0fd,
0x417605fe0fd,
0x105d817f,
0x415c054817f,
0x415d05fc1c1,
0x105e815d05fc1bf,
0x415c05fc1bf,
0x105fc1bf,
0x1057417f,
0x417f,
0x65b1,
0x65c1,
0x65d3,
0x65e5,
0x19cd27229c426fe9bf116007001be,
0x187e917245801c005e0139072d193,
0x19bfa6e045c916007001be05e01760454139072d193,
0x1461117245801c006f817805d811504e5195,
0x19bfa6e083291b407001be05d8115,
0x41c006f81a405701c5,
0x67249c4a7009bf917207181c207001be,
0x51a407081c006f815c04bc1c5,
0x137d01c2067815c04c812f04e4155,
0x137d01c2067815404c8153,
0x4b9407181c206f8176057012f04e419d,
0x60ee83b0ba406f810e0430ba3,
0x60ee2e901c206f815c043810c044c1530554ba3,
0x12d4010e0430b93,
0x6134848a1108438b51,
0x41c2067815c04bc139054c155]

def learnedCode16 : Array Nat :=
#[0x41c207001be057011504bc1c5,
0x10718153055419f,
0x41c6070815c054c155,
0x614484ca12083fa0ec83a8ba42dc8b6007181be,
0x1851213284820fe83b0ba42e081c206f815404d8153962e59b,
0x659c851213284820fe83b0ba42e08b6007181c207001be05e015a0550153,
0x107081c005e0154054e58d,
0x1851213284820fe83b0ba42e08b6007181c207001be05e015a0550153,
0x107081c006f815c04541c5,
0x41c207001be05701c5,
0x66aa07001be05701c5,
0x67349c8a7109bfa6dc973a59c46901a507166ed,
0x12e901be05d8152069658d,
0x107001be05701c5,
0x196701be057015a06941c5,
0x106f81a405701c5,
0x106f815c05681c5,
0x41be05701c5,
0x19c927129c026fe07181c407081be,
0x183281c206f819e0570134044c177,
0x106f815c056c1a5070658b,
0x183f8b9406f81760570136054c15b069658b,
0x196301be05d815c044c15b069658b,
0x614484ca120843a10c83f8ba42e081c0067012f,
0x4f0407081c006f819c05d815c054811204bc15b,
0x13c101c006f819c05d815c0548112056c1a5,
0x19630f0406f8176057015b069658b,
0x191281c4070015c04dc153056c1a5,
0x644a071019c056c17b,
0x644a07101a00670158,
0x41be0570112056c177069658b,
0x41c407081a0067015c056c177,
0x106f815c056c177069658b,
0x417a0570153056c1a5,
0x196301be057015b069659d,
0x41be05d8152069658d,
0x41c4070015c04dc153056c1a5,
0x41be057015b069659d,
0x670007001be067819c057011104bc153,
0x19c001c006f819c06681760570111054c15b,
0x66cc91281c006f81a4067819c0570153,
0x644a07001be0570137054c15b,
0x4ba22e10bb5,
0x12e48b602e8e0ff,
0x4b502e4e0dd,
0x4b922e10ba5,
0x18370b842ed6111,
0x12e10b502ed6111,
0x1844024e08181e2,
0x12f90ba22e40b7e0468118045a101,
0x184d21228400be42e88ba0078811a0460116,
0x61348488bc42e48b702d781e20468118045a0dd,
0x18370b702d781102e860ff,
0x6134848a10083f8bc42e8824e078811a0460116,
0x60dc2dc0b5e2e860ff,
0x6134848a0dc2f10ba22dc0b5e078811a0460116,
0x184d21222f10b922d80b5e078811a0460116,
0x12dc0b5e2e460dd,
0x184d21222e48b842d78b50078811a0460116,
0x61442f90be2,
0x61328440be408181e2,
0x614483ba0ec2f10b9208181e20468116,
0x4ab22a90ac5,
0x66bc2f501a4067815305641bf,
0x657a06f811583be59d,
0x198125f297825ce96f0115047c19b,
0x41c407001be067419f071e0dd,
0x19b7a6bc07101a0067819c04e20ef,
0x184d212283b8b9207881be04681180458114,
0x41c40670158044c177,
0x1912823008b81c407081c00678153,
0x63a4067815305741c5,
0x19aa81c4068019e06720ef,
0x61448508be4,
0x41c40560113046c177,
0x41c40678119047e0ef,
0x4be4071019e04660ef,
0x12f9019e04660ef,
0x198125f29780be4046419b,
0x1071011904760ef,
0x12f901c404660ef,
0x12f901e204660ef,
0x4a822548844071019e018c11504660ef,
0x647c2e4820c071011405dcbc3,
0x66aa071019e054c159,
0x12e48a822548844071019e018c1192f960ef,
0x107101580454119067e0ef,
0x41c40454119067e0ef,
0x191f0bc42e4820c071011405dcbe5,
0x417a05e011704660dd,
0x4b922a0895221101c4018c1192f960ef,
0x4b92057011404641c5,
0x12e48a822548844078806304660ef,
0x193524d22f90177,
0x107081c0067811f04d60dd,
0x4be4071019e04560ef]

def learnedCode17 : Array Nat :=
#[0x12f90b92071019e04620ef,
0x10710115067419f83be48b,
0x12f901c40560115067e0ef,
0x18d301c407081c0067013404760ef,
0x107081c0067011f05660dd,
0x4be40710115067e0ef,
0x1928249e2f90bb20460177,
0x624088f8bb2094011804bcbe3,
0x19aa8135067e0ef88fe48b,
0x624088f8be42ec811804bcbf5,
0x4be42e481c404620ef,
0x647c91e8be42e481180450177,
0x66aa2f5015804d41c5837623f,
0x12f90b92056011805dc1c52fd60dd,
0x12f90b92067811805dc1c52fd60dd,
0x12fd0be42e48158046017707160dd,
0x4be42e4819e046017707160dd,
0x12f90b9204620ef,
0x41c40678115046e0ef,
0x41c40678115045e0ef,
0x12e481c4067811804560ef,
0x10710158045411b067e0ef,
0x12ed01c40560118045419f2f960ef,
0x107081c0067011b05660dd,
0x4b92071011804560ef,
0x64d4930a4b09278bb42ec811805dcbe5,
0x12e481c40560118045012f05dcbe5,
0x12e481c404620ef,
0x19af0bb42ec819e04601530714be5,
0x66bc2f5019e044c1530714be5,
0x4b92067811804501530714be5,
0x4b922a0895221101e2018e0ef,
0x633c071019c0454119054c15b,
0x60ee07881c40454119,
0x60ee2f901e20710119,
0x4b920710158045011905dcbe5,
0x18e4a3708d7a0ee2f501e20710119054e3b3,
0x657a912a20a3c1097420d01c405d815804ce22d,
0x6274898a25088f8117046412f,
0x184d212283b8b9225d0834071019e05d81140448119054cbc3,
0x19aaa274898a24088b81a4045c11904bc1bf,
0x66aa87e821008281a4067819c054e23f,
0x19aaa31a082819e05566dd,
0x19aaa1fa082819e067015388f66dd,
0x60ee2e4897420d01e2071019e0464153,
0x65be83b8bd407881c40464177,
0x657a8992252890222e88720ee054811704660ff,
0x66aa08401ec04d41c1,
0x183b8b9207881c405481120464177,
0x60ee2e481e207101520448119,
0x183b8b9225d083407881c40678119,
0x197ca5e0973a0ee2ec81e206f81192f96613,
0x196fa0ee2ec8b9207881c4046415305dc1bf,
0x65f297820ee0788119046e613,
0x65f297825ce045c119066e613,
0x66bc08401ec067c1c7,
0x60ee2e481e20710119054c19f,
0x60ee2e4897420d01e20710119,
0x60ee078811504641c5,
0x4b920450119054c1c5,
0x19aaa57a83b91642ec81e206f818005e8152046415d,
0x18e923928e0236e8db0e040678152,
0x60ee4590b92078818005e8152045010f046415d,
0x63a48e4a3808dba34c38101c20678152,
0x60ee4590b92078818005e81520450112046415d,
0x183b8b9225d08340788119,
0x18e923928e0236e890223e2f90bb2046012f054cbc3,
0x41c2067817a0570154054c1a5,
0x198125f297825ce96f0be4045419b,
0x41c607101c206f819e0570137054c15b83b659d,
0x18c681c2067817a056015d,
0x657a07181c407081be067815383b659d,
0x657a83b8bc407881c406781180454153,
0x4aa42a48964211070407981c4070819e0194153,
0x183b8b9207881c4067811804581120454153,
0x60ee2e48a942a4896421107041c081e2071019e04600650454153,
0x660497ca5e0973a5bc2ed0118045419b,
0x63a48e4a3808df8db40550df5,
0x12d801532e4634d,
0x18e923928e0237e37001c6054c19f,
0x183b8b922a50a9225908441c1070207881c404600650454153,
0x18dba34c37901c20678152,
0x614484ca12083b8b9207101c206781520460112045419b,
0x183b8b922a5096421107141c081e207101c2067815204601120194115,
0x60ee2e48a9425908441c5070207881c4070819e05481180194115,
0x18c6a1fa071019e05701520454137056e0ed,
0x183b8bb42e88a9425908441c5070207881c4067815c05481180448065045419b,
0x60ee2e48a9425908441c5070207881c4067815204601120194115,
0x183b8b922a5096421107141c081e2071019e05481180194115,
0x183b8b922a5096421107141c081e2056815204601120194115,
0x60ee2e48a942a4896421107041c081e207101180194115,
0x183b8bb22e481e206f81180458114,
0x660497ca5f02f5019b,
0x67349c8a7109bfa6fc458915007101be,
0x18e923a22f90153,
0x67249c4a7009b7a5be2f50117066c1bf]

def learnedCode18 : Array Nat :=
#[0x67249c4a7009b7a5be2f90be2066c1bf,
0x1848a11083f8b922a90a9225908441c101e207101be06781140194153,
0x185121322f50bd2,
0x66aa9128bd407101c2069015c05601bf,
0x644a2f901c40680158044e0ed,
0x19aa8be42f50b7207101c20678113054c1bf2e460ed,
0x6274898a25088fa21c461011304e418106860ed,
0x65bc83b8bb22e481e20460114066c19f,
0x183b8b9207881c406f819e05481180450112,
0x19aa8bd4071019e054815905dc1bf,
0x4bb22e481c40678152046011406fe0ed,
0x60ee2e481e2071019e05481180450112,
0x612284420fe2e481e207101be06681520460114,
0x1851213284820fe2ec8b9207881c4067819a054811804501bf,
0x1851213284820fe2f10b9207881c406781520460114044c1bf,
0x12e481ec07101a4067815204601142f960ed,
0x4844041422b093c273,
0x12dc0b5e054810e2e460eb,
0x183b8b922a5096421107141c081e2071019e05481180450065,
0x60ee2e481e20460114066c19f,
0x184020fe2e481e207101be06681520460114,
0x19aaa57a912a1fa2f501ec071015c067c1bf,
0x1851213284820fe2e481e2071019a05481180450112067c1bf,
0x193524c2928249e2ed0bb20460177,
0x66aa89d2262894223e88b0bd407101a4057013505641bf,
0x66fe9aa81c607101c20690135,
0x19aaa14484ca12083f8bc407881c406681520460113067c1bf,
0x66aa91281c607101c20690152044c117067e0ed,
0x19aaa134848a11083f81c607101c2069019a05481100438113045c19f2e4610d,
0x60ee2e481e20460115054c1c5,
0x1067815305741c5,
0x67249c88be408d01bf,
0x60ee2e481e20678118054c1c5,
0x183b8b920788118054c1c5,
0x183b8b9207881be0460114043c19b,
0x183b8b9207881be067811804501c5,
0x419e054815d06fc1c5,
0x19c927229c4a7009b78b920460114066c1bf,
0x19cd27229c426fe85121322ed0bb204601bf,
0x60ee2e481e2067811804501c5,
0x1848a11083f8b922a50964211070407881be06681520450065,
0x1851213284820fe2e481e206681520460114044819f06fc1c5,
0x19aaa14484ca12083f8bc4078819a0548118044c19f06fc1c5,
0x19aa81c406f815c071e0dd,
0x66aa97ca5e0973a5bc07101be057019f83be613,
0x415c054c15b06841a5,
0x198125f297825ce96f118407281a5,
0x66dc9b3a6ef,
0x195e8133067659b,
0x191281c40570158071e6df,
0x4aa40664233095c27b,
0x10710158044e0ef,
0x67349c8a7109bfa6dc978257a45901c607101c1,
0x4974065c233095c27b,
0x66aa87e81c607081c0057015306941c5,
0x66aa97821fa07181c0057015306941c5,
0x67349c8a7109bfa6dc87e81c607001a4054c1c5,
0x66aa87e81c6070015c054c1c5,
0x19aaa1fa070015c054c1c5,
0x658c06f815c069659d,
0x195ea20c882902240401c2070019e0670152414e59b,
0x657a4089010070819e054819d414e59b,
0x48440654233095c27b,
0x198125f297825ce9730aa425d0844069019e0670065,
0x60ee83b01e20430115056cba3,
0x657a2a9097421101c607081a40678152019419d,
0x41c6071019e0570115054c1c1,
0x60ee07881be0668b93,
0x1963244a2a9097421101c607101a4067819c019417b,
0x1071015c04dc153056c1a5,
0x195e81c40570153069659d,
0x644a071013304dc179,
0x19c927129c026fe07181c407081c0,
0x60ee07881130694b93,
0x183b81e207101be067815204dc15b0574b93,
0x660497ca5e0973a5cc4090aa425d0844069019e0668065,
0x658c37d0aa425d084407181c407081a4067819a0560065054c17b,
0x19b381c607101c207001a4056015305ee58d,
0x516245001c407081a0067819c05481390605193,
0x1071019e067018005e0158054c15d,
0x184d212284420fe06f8176054810e2e4e10d,
0x66aa84d212284420fe45501c407081c0069019c054810e0444b93843632b,
0x66aa83b915407881c407001a40670152044415d2e4e32b,
0x66aa071015805741c1071e32b,
0x19af116207101a00670139060419f06fe6dd,
0x660497ca5e0973a5cc40d0aa425d0844069019c0668065,
0x19aa81c607101c207001a40670137067c1bf,
0x41c6069015c05481c5,
0x4b922a0895221101c4018e0ef,
0x19aa81c407001be067819c057011304dc153070e0ed,
0x66aa07101c006f819e067015c06941c383b658d,
0x10570136069659d,
0x1071019e0670153056c15d,
0x60ee2e90b9207181c407001be067819c04dc15b057419b,
0x183b8ba42e481c607101be067819c0458112056c15d069658b,
0x41c4067010f044c177]

def learnedCode19 : Array Nat :=
#[0x614484ca12083f8ba42e08b6007181c406f819c0548113057632d,
0x41c4070019e0670153057658d,
0x644a8512132848210e8370ba42e481c406f815804581140438113,
0x60ee3c10ba42dc81c607101c2070019e067015c05481120454137056c19b,
0x183b8bc42e90b7207181c407081a4067819c0570152044811504dc15b,
0x198125f2978214484c8bc42f0819b,
0x197820ee2e90ba22dc81c607101a4067819c057015204581120454137056c19b,
0x197820ee2e90b9207181c4069019e067015c05481160448115056e58b,
0x1851213284820fe2e90b822d801c607001be067019a05d8152,
0x614484ca12083f8ba42e08b6007181c407081be069019c0570152044c15b,
0x66ce07181c406f81a405641c3,
0x658c83b8ba42e48aa425d084407181c4069019e067015c05481160194115,
0x614484ca12083f8ba42e08b6007181c407081be069019e067015c0548113,
0x657a83b8ba42e48aa425d084407181c4069019e0670065057419b,
0x658c84d212284420fe3790bc42a9097421101c607101c2069019e067019a05480650454137,
0x6134848a1202f50bc2,
0x60ee2e90b922a9097421101c607101a4067819c0458112019415d,
0x12a9097421101c607101a4067819c0668065054c15d,
0x184d212284420fe2e90b8207181c4067819c0548113045415d,
0x6134848a11083f8ba42e081c607101be069019e0670152044c15d,
0x183b8ba42e48aa425d084407181c4069019e0670116019415d,
0x19630aa425d084407181c4069019e0668065054c15d,
0x19c927129c026fe07101c207001be,
0x41c407081c006f819e057015205dc1c7,
0x66fe07101c206f81a4060015c,
0x614484ca12083f8ba42e0819c06681760548115,
0x41c4070819e0670152044c177,
0x67249c4a7009bfa14484ca12084381ca07101c20548115,
0x514007281c40680158054811506060ed,
0x189d2262894224e2f1012f,
0x183b8de42e90b9207101c2067819c054811604541c7,
0x66aa45901c407081be0690180,
0x137901c407081a0067819c0548177,
0x60ee3790bc42e481c407081be067819c054811604501c7,
0x10710158054c17b06041c7,
0x614484ca120843a0dc2f101c406f81a00668158,
0x18512132848210e2e48b602c78b0c2a5095221106f206f819a054819d078cba3,
0x66aa071019e054815d07041c7,
0x6274898a25088fa22c8512132848210e2f1019a0548115,
0x60ee2e48b8407101c2067019a05701520458115056419f,
0x184d2122848210e2e90b922d801be06681520458112044010e,
0x4bc42e481c60568116045019b,
0x6134848a1202f10bc2,
0x6134848a11083f8bc42e481c406f819c06681520458114,
0x184d212284420fe2f10b9207181c406701520458114067c1a5,
0x12e90b92071815a045419b,
0x184d2122848210e2f10ba42e48b60071019c0668152045811505dc19f,
0x184d212284820fe2e48b842d801c4067019a0548116045419f,
0x60ee2e48b842c78b0c2a5095221106f207181c40548115067c1e3,
0x184d212284420fe2f10b922a9097421101c6071019c05481160450065057419f,
0x4b600670154043811504bcb91,
0x107101c206f81a4060015c,
0x4b6007101a00438177067cb91,
0x12e90b92071810f045419b,
0x4ba42e50b92071819e04541c5,
0x4bc42e481c60458114043c19b,
0x4bc42e48b1e2c30a9425488441bc81c606f819e054811407141e3,
0x12e90b922c78b0c2a5095221106f2071815a054811507141e3,
0x4bc42e48b1e2c30a9425488441bc81c606f815a054811407141e3,
0x66aa2a9097421101c607081a4067019a019419f06fc1c5,
0x183b81c4067815c054811504dc15b066cba3,
0x1851213284820fe2e0819c06681520454b93,
0x183b8b322c78a822548844067019a0548115078cb93,
0x184d212284420fe06f819a05d81140438b93,
0x4b722d801522e4e0ed,
0x184d212284420fe066817605481140438b93,
0x60ee2cc8b1e2c30a8225488441bc81be0668152078cb93,
0x184d212284420fe06f817605481140438b93,
0x45e4040422b093c273,
0x183b8b922a5096421107141c085e407881c6071019e06701540460115054c17b,
0x18e923928e0236e8db0db40560154,
0x183b8b922a5096421107141c085e407881c6071019e05501180454153,
0x60ee2e48a942a4896421107141c085e417501e207181c406781180454153,
0x1851213284820ee2e481c4070819e0548118045419b,
0x183b8b922a5096421107141c085e407881c4070819e06701520460115,
0x183b8b922a5096421107141c085e407881c6071019e067015c0548118045419b,
0x60ee2e48a9425908441c5070217901e207181c4067819c05701520460115,
0x60ee2e48a9425908441c5070217901e206f819a054819d,
0x183b8b922a5096421107141c085e407881c60548118045419d,
0x183b8b922a50a9225908441c5070217905d407881c6071019e0460115,
0x12e48aa425d084407181c407081be067819c0570114018c153,
0x183b8b9207881c606f8118045019b,
0x183b8b922a5096421107141c085e407881c606f8118045010e,
0x12e481c6071019e05701180450153066c1bf,
0x193524c2928249e89d2262894223e848a12083f8bb42ec81e20668118,
0x612284820fe2e481e207181c4070819e067015c0460114054c1bf,
0x66aa848a12083f8bb42ec81e2071019c066815c056011806fc1c3,
0x1848a11083f8b9207881c6071019e067015c0460114054c1bf,
0x1071a5d1,
0x13c90f35,
0x197425e3,
0x1978a5f5,
0x196fa5d1,
0x1966a5ab,
0x13c88f33,
0x1967a5af]

def learnedCode20 : Array Nat :=
#[0x19128f0406801760560179,
0x196725ad,
0x1837019e04d815306041c18d2e6cb,
0x12a9097421101c6067819a018c13306741bf,
0x18e923928e0236e8d701c6070815c0560153,
0x63a48e4a3808dba134848a1202ed0bb20460153,
0x60ee2e48aa425d084407881c6071019e05701180450063054c1bf,
0x4b9207181c406781180450153057419b,
0x19aaa14484ca12083f8bc42dc81e2071019e067019a0460113054c15d06fcb91,
0x19aaa14484ca12083f8bb42dc8aa42a48964211070417501e2071019e067019a0460113054c15d06fcb91,
0x183b8b922a50a9225d096421107041c085e417501e207181c40678118018c153,
0x12e48a922a08974254884420d07041c085e417501e207181c40678063,
0x65cc95e8aa425d084407181c2067803f018c153,
0x12a9097421101e207181c4067803f018c115054cb93,
0x658c2a9097421101c606f819e067015c00fc063066c1a5,
0x657a4050aa425d084407181a4067819c0568179,
0x1912a33c07101c2067819c054815b,
0x631a070819e0548155,
0x660497ca5e0973a5cc4050aa425d0844069019e0670063,
0x657a071019e0570152045419b2e8e59d,
0x195e8aa425d084407181c4067815c054803f018c115066cba3,
0x657a4190aa425d084407181c2070019e067015a0550152018c19b,
0x657a84410642a9097421101e207181c406f819e067015204380630574b93,
0x50642a9097421101e207181c4067819c00fc0630454b93,
0x657a07881c406f819e054815d2e4e59d,
0x4aa425d084407881c6071019e00fc0630454b93,
0x12a9097421101c6067803f018c153066c19d,
0x19aa81c607101be069015c,
0x12a9097421101c606f819e057003f018c153066c1a5,
0x4aa425d084407881c607101be067815c00fc063054cb93,
0x4aa425d084407181c4067803f018c153057419b,
0x12a9097421101e207181c406f819e00fc063054cb93,
0x19128aa425d084407181c4070819e057015800fc063054c19b,
0x4aa425d084407181c4070819e057015800fc063054c19b,
0x66bc2a9097421101c6071019e057015800fc063054c19b06941bf,
0x66aa2a9097421101c6071019e057003f018c153066c1bf,
0x195e8aa425d084407181c4070819e067015c056003f018c153,
0x19af25ce9730aa425d084407181c4067819c0668158018c15306fc1c3,
0x19aaa57a2a9097421101c6071019e067015c00fc063054c1bf,
0x19aaa1348488aa425d084407181c4067819c057003f018c15306fcb93,
0x658c96290242a9097421101c6067819a018c1c3,
0x12a9097421101e207181c4067815c00fc063054cb93,
0x657a2a9097421101c6070819e056803f018c153,
0x66aa2a9097421101c6071019e067003f018c15305741bf,
0x12a90a9225d096421105d407881c6071019e00fc063054cb93,
0x183b8aa425d084407881c607101be067819c057003f018cb93,
0x198125f297825ce97310644048aa425d0844067819c00fc063,
0x660497ca5e0973a5cc4190aa425d0844067819c00fc063,
0x19aaa58c2a9097421101c607101c2067819c057015200fc06306941bf,
0x66aa95e8aa425d084407181c4070819e067015c054803f018c1bf,
0x19aa8aa425d084407181c4070819e067015c054803f018c1bf,
0x4aa425d0844071819e067003f018c1a506fc1c3,
0x4aa425d084407881c6071019e067015c054803f018cb93,
0x4aa425d084407881c6070819e0570152018c19d0694b93,
0x19aa8aa425d084407881c607101c2067815c05480630674b93,
0x183b81e2071815c04d81a5070cb93,
0x12a9097421101e207181c4067815c054803f018cb93,
0x4aa425d084407881c6071019e067015200fc0630694b93,
0x657a2a9097421101e207181c406f81a4067819c05480630574b93,
0x66aa95e8aa425d084407881c607101a4067819c05480630574b93,
0x12a9097421101e207181c4067819c054803f018cb93,
0x12a9097421101e207181c20678152018c19d0694b93,
0x657a2a9097421101c607081a40678152018c19d,
0x4aa42a48974259084417501e207181c4067803f018cb93,
0x12a48a8225d095221108341c1070217905d407881c6071019e00fc063,
0x60ee2e481e20718118066c19f,
0x660497ca5e0973a5cc40d0aa425d0844067019a00fc063,
0x610083f8b9207881c4067019a046019f069658d,
0x183b8b9207881c407081be067019a0570118067e58d,
0x60ee2e481e207181c4070819c0570118067e58d,
0x66ce84020fe2e481e207181c406f81a4067019a0548118044c1c3,
0x183b8b9207881c6071019c0570118067e58d,
0x610083f8b9207881c406f819c0668118067e58d,
0x60ee2e48aa425d084407881c6071019c046003f018c19f,
0x12e48aa42a08974254884420d07141c085e407881c6071003f018c19f,
0x4aa425d0844071819c00fc063054c19f,
0x4aa425d084407881c6067003f018c19f0694b93,
0x12a9097421101c6069019c00fc063066c19f,
0x107181c4069019c0570137067c1bf,
0x4aa425d084407881c6071019c00fc063067cb93,
0x4a922a08974254884420d07041c085e417501e207181c400fc063,
0x12e90b92071819e04541c5,
0x4b922a08974254884420d01e2071819e018c1c5,
0x4aa425d0844071819e067003f018c1a507160ef,
0x4df407181c2070019e054c1c5,
0x41c607081c0067819c04dc15b066c1c5,
0x12a9097421101e2071819e067003f018c1a50714b93,
0x1069019e054c1c5,
0x4aa425d084407881c6067819c00fc0630714b93,
0x4aa425d0844071819e00fc063054c19d06941c5,
0x4aa425d084407881c6067803f018c1a50714b93,
0x12a9097421101e2071819e00fc0630714b93,
0x12a90a8225d0952211083407881c6067803f018c1c5,
0x1851213284820fe2e901e2066815405481a5071658d,
0x183b8b9207881be0668154046015d071658d,
0x183b8b9207881c6046019f071658d]

def learnedCode21 : Array Nat :=
#[0x4b922a90a8225d095221108341c5070217901e2071803f018c1c5,
0x12a9097421101e2071803f018c19f0694b93,
0x12a9097421101c600fc063054c19f,
0x4aa425d084407881c6067003f018c19f0714b93,
0x12a48a8225d095221108341c1070217905d407881c600fc063,
0x196710642a9097421101c6067819c00fc063,
0x41c4067819c054c15b069659d,
0x107181c4070819e0670153069658d,
0x183b8aa425d084407181c4067819c00fc063054c1a5,
0x198125f297825ce97310644088aa425d0844067819a00fc063,
0x60ee2a9097421101c6071019e00fc063054c1a5,
0x658c83b8ba42e081c6071019e067015204d8116069659d,
0x60ee2e90ba22e481c607101c2070019e06701520458137056c19b,
0x658c2a9097421101c6071019e067015c054803f018c1a5,
0x658c83b8ba42e48aa425d084407181c4067819c045803f018c1a5,
0x183b8ba42e48aa425d084407181c4067819c045803f018c1a5,
0x198125f297825ce97310644088ba42e48aa425d0844067811600fc063,
0x60ee2e48aa42a5097425488441bc81c6071019e00fc06306941e3,
0x198125f297825ce9730aa425d0844069019e0670063,
0x41c607101be069019e0670113054c15b,
0x107181c4069019c05701bf,
0x12a9097421101c607101a4067819c00fc063054c15b,
0x107181c4069019e067015c054e58d,
0x4aa425d084407181c4069019e067003f018c153,
0x197820ee2e90b9207181c4069019e067015c0548116056e58b,
0x60ee2e90b9207181c406f819e067015204dc15b057419b,
0x183b8ba42e481c607101be067819c0548116044815b057658b,
0x183b8ba42e481c607101be069019e0670152045815b057658b,
0x658c83b8ba42e48aa425d084407181c4069019e06701520458063,
0x184d212284420fe2e90b8207181c4069019e067015c0548113,
0x183b8ba42e48aa425d084407181c4069019e067011600fc063,
0x184d212284420fe2e90b922a9097421101c607101be069019e057011600fc063054c19d,
0x6134848a11083f8ba42e48aa425d084407181c4069019e057011600fc063054c19d,
0x198125f297825ce97310242e90b922a90974211019e066811600fc063,
0x183b8ba42e48aa425d084407181c4069019e045803f018c153,
0x614484ca1208438ba42e48b602c78b0c2a5095221106f207101be068019a056015206741e3,
0x183b8b922a90a9425d095221106f207181c4070819e057003f018c1e3,
0x12e90b920718136045419b,
0x183b8b922c30aa42a5097425488441bc81c607101be069019e0570152018c19d070c1e3,
0x60ee2e48aa42a5097425488441bc81c6071019e057003f018c1e3,
0x4b922a90a8225d095221106f207181c4067803f018c1e3,
0x4aa425d084407181c4067819c00fc06306960dd,
0x60ee2cc8b1e2c30a8225488441bc8152044c1a5078cb93,
0x60dc2cc8b1e2c30a8225488441bc81c407081c006f819e067015204dc15b078cb93,
0x12a90a8225d095221106f207181c4067819c00fc06306941e3,
0x14190aa425d0844071819e00fc06306760dd,
0x4aa42a0897425488441bc81c6071019e00fc06306941e3,
0x107181c406f81a4067819c054815b066cb512e8e59d,
0x41c607101a4067819c054815b066cb93962e59d,
0x658c2c30aa42a0897425488441bc81c607101a4067819c0548063078cb93,
0x4aa42a0897425488441bc81c6071019e067003f018c1e3,
0x195e8aa425d0844071819e00fc063054c19d,
0x184420fe2dd01be06681140438b93,
0x18e523828dc235e8d70aa42a48964211070417501c6070815800fc153,
0x12a90a9225d0964211070417501c607101a4067803f018c1530674b93,
0x4b642a9097421101c607101a40678152045803f018c19b0674ba3,
0x19aa81c607101c2069015c,
0x4b322a9097421101c607101c2069019e0668152018c19d06fcb93,
0x4a922a0897425488441bc85d407181c4067803f018c1e3,
0x4aa425d0844071819e00fc063054c1c5,
0x12e48b742c78b0c2a5095221106f207181be067815207141e3,
0x4b0c2a90a8225d095221106f207181c206f819e0670152018c1a507141e3,
0x4b0c2a90a8225d095221106f207181c2067819c054806306941c5078e59d,
0x12a90a8225d095221106f2071819e067003f018c1a507141e3,
0x4aa42a0897425488441bc81c6067819c00fc06307141e3,
0x4b322c78b0c2a0895221106f207181be067815206741a507141e3,
0x4aa42a0897425488441bc81c6067803f018c1a507141e3,
0x12a48a8225d095221106f217501c6067803f018c1e3,
0x18440b922d90b1e2c30a9425488441bc81c6071019c054819f06941e3,
0x4aa42a0897425488441bc81c607101be067003f018c19f06941e3,
0x12a90a8225d095221106f207181c4067003f018c19f06941e3,
0x12e10b322c78b0c2a0895221106f207181c406f819c0668152067c1e3,
0x4aa42a0897425488441bc81c6071019c00fc063067c1e3,
0x12a90a8225d095221106f207181c400fc063067c1e3,
0x12a9097421101c6067003f018c19b067c1a5,
0x4b642cc8b1e2c30a8225488441bc81c606f819a056815206941c5078e58d,
0x4aa42a0897425488441bc81c6067003f018c19f06941e3,
0x4b942cc8b1e2c30a8225488441bc81c606f819a056815207141e3,
0x12a90a8225d095221106f2071819c00fc063067c1e3,
0x4a922a08974254884420d07021bc85e417501c600fc063,
0x19738b922a08974254884420d01e206f8114018c19b,
0x12a0895221101e2071019e018c113054e0ef,
0x66aa07101a4060015c,
0x1071019c056018106fc1c7,
0x195e8aa425d0844069019e067015a04d8063,
0x41e207101c006f819c05d8152045015d071cb93,
0x41c4067819c057015206fc1c7,
0x107101be067815c04e0136054c1c7,
0x41c406f819e04e0136054c1c7,
0x66bc9ae81c4057015806fc1c7,
0x66bc9ae81c4067815306fc1c7,
0x19aaa20c45c81c006f81a406701c5,
0x19aa81c406f819e067015c054c1c7,
0x41c406f819e067015c054c1c7,
0x13790b922e101c407081be067819c054811604501c7,
0x19aa81c406f819e054813805741c7]

def learnedCode22 : Array Nat :=
#[0x19aa81be067819c07141c7,
0x66aa067819c07141c7,
0x66aa07101be0670153067c1c7,
0x4a9225d0952211070217501c6071019e067003f018c065,
0x66aa2a48974254884407881c607101c206f819e067015c018c153,
0x19c927129c026fe07181c407001be,
0x19aa81c607101c0067819c057015a055015306960ef,
0x60fe83b8a9225908441c101e207181c406f819e0570114019415306941c3,
0x66aa2a4897425488441c101e207181c407001be067819c05700630194153,
0x19aa8a9225d0952211070407881c607101be067819c05700630194153,
0x12a9097421106f207181c4070819e067015a019415306841a5,
0x12a9097421106f207181c4070819e067015c0194153,
0x4aa425d08441bc81c607101c2067819c0194153,
0x183b81c607001be067819c057015a056015404581140444153,
0x41c607101c0067015c0568154054c19b06841a5,
0x12cc81c607101c006f819e0670116054c1c3,
0x4a9225d095221106f207181c406f819e06700630194153,
0x11bc819307ac20f08cc27b,
0x19630aa425d08441bc81c606f819e067015c01941a5,
0x66aa2a9097421106f207181c406f819e067015c0548065,
0x198125f297825ce97310644108aa425d08441bc819e0670065,
0x107101c206f819e0670152069658d,
0x660497ca5e0973a5cc4190aa425d08441bc819e0670065,
0x65ce2a08974254884407881c406f819e0548114018c15d066e59d,
0x19738a8225d0952211070407881c406f819e0548114018c065057659d,
0x41c607101be067819c05601520458114044810e056c15d069658b,
0x4de42e10b7207101c206f81a0067819c066815805481160450112,
0x12cc81c607101c006f819e067015805481160450112056c15d069658b,
0x12a0895221106f212901c607101c006f819e06701580548114040015b05741a5078e58b,
0x4a8225488441bc84a407181c407001be067819c0548114040015b05741a5078e58b,
0x66aa2a4897425488441bc84a407181c406f819e067006301941a5,
0x19738a9225d0952211070407881c607101be069019e06701520450063019415d,
0x12a4897425488441c081e207181c406f81a4067819c0450063019415d,
0x4a8225488441bc84a407101c206f819e06701520450100044c1e3,
0x195e8aa425d084407181c4069019e0670152019415d066e59d,
0x4b922e101c607101be067819c0548116044815b057658b,
0x12a4897425488441bc84a407181c406f81a4067819c0448063019415d078e59d,
0x19aa8a9225d0952211070212901c607101be067819c018c065,
0x12e90aa425d08441bc81c607101be067819c057015201941a5,
0x4a9225d08441c081e207181c406f819e067015c05480630194115,
0x195e8a9225d095221106f207181c406f819e067015c018c06504541e3,
0x12a4897425488441c081c607101be067819c05700630194115,
0x12a48964211070207881c406f819e0548065045415d069659d,
0x4ba407101c206f819e067015204dc15b066cba3,
0x4b0e2a0895221106f207181c406f819e06701520448115056c15d078e58b,
0x12a4897425488441c081c607101be067819c018c06504541a5,
0x12a48974211070207881c607101be069019e0670152018c065045415d,
0x4a9225d0952211070212901c607101be067819c018c065,
0x4aa425d08441bc81c6071019e067015c01941bf,
0x4aa425d08441bc81c6071019e067006506941bf,
0x12a4897425488441c085d407181c4067819c018c065,
0x14088aa425d08441bc81c6067815c04d8065054c1a5,
0x1963258a41910222a9097421106f2071819e019417b,
0x12a4897421106f207181c406f819e0560114019415306741a5,
0x19aa8a9225d08441bc81c607101be0678065054c19d,
0x65cc2a9097421106f2071819e054806506741a5,
0x4a9225d095221106f207181c406f819e0548114018c06506741a5,
0x66aa2a4897425488441bc81c607101be0678063019419d,
0x12a9097421106f2071819e0560065054c19d06941bf,
0x66aa07181c4069015c05601bf,
0x19aa8aa425d08441bc81c6071019e019415306741bf,
0x4aa425d08441bc81c60678152019419d06941bf,
0x19aa81c607101a405701bf,
0x19aa8a9225d095221106f207181c40678063019419d,
0x198125f297825ce97310644088aa425d08441bc819e0668065,
0x12a9097421106f207181c4070819e019415306741a5,
0x4aa425d084407181a4067806504cc19d,
0x12a4897425488441bc81c6071019e018c065054c19d,
0x4ba42a9097421106f207181c406f819e054806506741a5,
0x195e8aa425d08441bc81c6069019e0548063019419d,
0x112900ff081c22b093c273,
0x4a9225d0952211070217501c6071019e018c065,
0x12a9097421106f2071819c0194153067c1a5,
0x195e8aa425d08441bc81c60670065067c1a5,
0x198125f297825ce973106440c8aa425d08441bc819c0668065,
0x12a9097421106f207181c40670065067c1a5,
0x660497ca5e0973a5cc40d0aa425d08441bc81a40670065,
0x12a50964211070407881be06681520450065,
0x184d212284420fe2e48b842a9097421101c6071019c05481160450065057419f,
0x66aa2a4897425488441bc81c607101be0670063019419f,
0x12a4897425488441c081c607101be0670063019419f,
0x4a9225d0952211070207181c40670063019419f,
0x12a4897425488441c085d407181c4018c065,
0x4aa425d08441bc81c6067819c019415306941c5,
0x6134848a1202e88b840458114,
0x12a4897425488441bc85d407181be067819c0450112018c06506941c5,
0x4a9225d095221106f217501c606f819e0670112018c06506941c5,
0x12a4897425488441bc85d4071819e0670112018c06506941c5,
0x196b10642a9097421106f2071819e0670065,
0x4bc407001be067019a0550152,
0x12a4897425488441bc85d4071819e0670114018c06506941c5,
0x4a9225d095221106f217501c6067819c018c06506941c5,
0x41c606f819c066815204541c5,
0x66aa88301c006f81a406701c5,
0x12a4897425488441bc85d4071819e067006301941c5,
0x14088aa425d08441bc81c60678136019415306941c5]

def learnedCode23 : Array Nat :=
#[0x12a9097421106f2071819e019419d06941c5,
0x4aa425d08441bc81c6067806506741c5,
0x4a9225d095221106f217501c6067806301941c5,
0x12a4897425488441bc81c60670063019419f06941c5,
0x188301c606f81a4067019a05481c5,
0x4a9225d095221106f2071819c018c065067c1c5,
0x4a9225d0952211070217501c6018c065,
0x4aa425d08441bc81c6071019e0670065054c1a5,
0x4aa425d08441bc81c6071019e0670065066c1a5,
0x12a48964211070207181c406f819e067019a0548112018c065045415d069659d,
0x12a48974211070207181c4067819c044806301941a5,
0x12a9097421106f207181c4067819c019411304541a5,
0x4a9225d08441c081c6071019e067006301941a5,
0x4aa425d08441bc81c607101a4067819c0194153,
0x19630a9225d08441bc81c607101be069019e0670152018c115078e59d,
0x658c2a48974211070207181c406f819e06700630194115,
0x12a48974211070207181c406f819e0670112018c065,
0x184d212284420fe2e90b8207181c406f81a4067819c0548113,
0x4ba407181c406f81a4067819c0548113,
0x4a9225d08441c081c607101be067819c018c065,
0x12a48974211070207181c4067819c018c065,
0x4a9425908441c101c606f819c0548112018c065043c133071659d,
0x12a0896421106f212901c606f819e0670152018c065071659d,
0x12a4897421106f212901c6067819c018c06506941c5,
0x12a48974211070212901c6067819c018c065,
0x12a9097421106f2071819e019415306741a5,
0x12a4897421106f2071819e018c06506741a5,
0x4a922590844208870407181c4070819e04c80630194153,
0x4a9225d084420886f2071819e018c065054c19d,
0x614484ca12083fa0fc8368b842dc8b602a0896421106f212901be0668063,
0x12a4897421108221c084a4071819e018c065,
0x4aa425d08441bc81c60670065054c19f,
0x18438a9225908441c081c406701520194113045419f,
0x12a48974211070212901c607101be0670063019419f,
0x4a9225d08441c084a407181c40670063019419f,
0x12a4897421106f212901c60670063019419f06941c5,
0x12a9097421101c607081a4067019a019419f06fc1c5,
0x12a48974211070212901c60670063019419f,
0x12a48974211070217501c6018c065,
0x41c6071019e067015c0454153066c1a5,
0x198125f297825ce97310644048aa425d08441bc819e0670063,
0x658c071019e0670153069659d,
0x19630aa425d08441bc81c6071019e0670063054c1a5,
0x41c407001be067819c044c137054c1c3,
0x4aa425d08441bc81c6071019e0670063054c1a5,
0x12a9097421106f2071819e067015c018c19b06941c5,
0x658c07181c2067819c054c1c5,
0x12a9097421106f2071819e0670063054c1a5,
0x195e8aa425d084407181a4067819c018c153,
0x41c6069019e0670113054c15b,
0x4aa425d08441bc81c6067819c018c153,
0x660497ca5e0973a5cc4190aa425d08441bc819e0670063,
0x107181c407081c006f819e067015204dc15b057419b,
0x18368a9225d08441bc81c607101be067819c066806304541a5,
0x12a48974211070217501c607101be067819c044806304541a5,
0x4b922e1097420d01c607101be067819c0548114044815b057658b,
0x4a9225d08441c085d407181c406f819e0670112018c1a5,
0x41c607101c2070019e067015c0548137056c1bf,
0x12a48974211070217501c6071019e0670112018c1a5,
0x19630a9225d08441bc81c6071019e0670063044c1a5,
0x4a9225d08441c085d407181c4067819c018c1a5,
0x1848a12083b8b922e1019e046011404481c5,
0x13790a8225908441bc81c607081c006f819e067019a0548112018c1c5,
0x12a0896421106f2071819e06701520448063056c1a5071658b,
0x60ee2e48b8406781140714bc5,
0x658c2a4897421106f2071819e067006306941c5,
0x12a48974211070217501c6067819c018c1a5,
0x658c2a48974211070217501c607101be067819c018c115,
0x12a48974211070217501c607101be067819c0448063,
0x4a9225d08441c085d407181c4067819c0448063,
0x4a8225908441bc81c607101be069019e0670152018c113,
0x12a48974211070217501c6071019e0670063,
0x4a9225d08441c085d4071819e0670063,
0x657a2a9097421106f2071819e018c15306741a5,
0x198125f297825ce97310644088aa425d08441bc819e0668063,
0x1924248e923248a07101a0054c17b,
0x12a9097421106f2071819e018c15306741a5,
0x195e8aa425d08441bc81c6067806306741a5,
0x4a9225d08441bc81c6067806306741a5,
0x660497ca5e0973a5cc4090aa425d08441bc81a40678063,
0x18d701c6070819e0570153,
0x66aa07181c4069015c,
0x18d701c6069019e0570153,
0x107181a40678132054c15b,
0x12a48974211070217501c6018c4a5,
0x1379019e054813205741bf,
0x12a48974211070217501c60678063,
0x12a9097421106f20718063054c19f,
0x195e8aa425d08441bc81c60670063067c1a5,
0x198125f297825ce973106440c8aa425d08441bc819c0668063,
0x184020fe07101be067011305dc19f2f1658d,
0x60ee2e48b840718114067c1c52f1658d,
0x12a4897421106f212901c60670063067c1a5,
0x4a9225d08441bc84a40718063067c1a5,
0x660497ca5e0973a5cc40d0aa425d08441bc81a40670063,
0x41c406f819c0548115067e58d]

def learnedCode24 : Array Nat :=
#[0x12a0896421106f212901c607101be069019c0548063067e58d,
0x4a8225908441bc84a407181c4069019c0548063067e58d,
0x4a9225d08441bc84a4071819c018c19f,
0x4a9225d08441c085d40718063,
0x41c607101c2070019e06701520448137056c19b,
0x12a4897421106f207181be067819c044806304541a5,
0x4a9225d08441bc81c606f819e0670112018c1a5,
0x12a4897421106f2071819e0670112018c1a5,
0x4a9225d08441bc81c6071019e0670063069658d,
0x4a9225d08441bc81c6067819c018c087069658d,
0x12a4897421106f2071819e06700630694703,
0x660497ca5e0973a5cc41910122a90974211019e0670063,
0x658c071819e0670153069659d,
0x198125f297825ce97310642a90974211019e0670063,
0x107181c2070019e06701520448137056c19b,
0x610c2a0895221101c607101be067819c06681520448063045415b057658b,
0x41c607101c206f819e067019a0548112056c15d83b658b,
0x12a0895221101c607101be067819c0448063069659d,
0x12a08974254884407181c4067819c0448063069659d,
0x107181be067819c04481a5071659d,
0x12a489742548844071819e0670112018c1a5,
0x107181c4067819c044c153069658d,
0x19630aa425d0844071819e0670063054c1a5,
0x12a9097421101c6067819c018c113054c1a5,
0x658c2a48974254884407181c4067819c018c1a5,
0x12a48974254884407181c4067819c018c1a5,
0x4a9225d0844071819e06700630694703,
0x657a2a9097421101c6067806306741a5,
0x660497ca5e0973a5cc41910222a90974211019e0668063,
0x1070819e04c8153056c15d,
0x12a4897421101c606780630694703,
0x41c607101c206f81a4067819c0548112066e59d,
0x65e02e481c607101c206f81a4067819c066815c0548137056e58b,
0x19780a82259084407181c407081be069019e067019a0570152018c137056e58b,
0x12a0896421101c607101c206f81a4067819c0548112018e59d,
0x4a82259084407181c407081a4067819c0548112018e59d,
0x107181c4069019e0670152044819b070e59d,
0x19780b9207181c407001a4067819c066815c05601540548137056e58b,
0x12a0896421101be067019a05480630454b93,
0x12a0896421101c607101a4067819c0548112018e59d,
0x4a9225d084407181a4067819c0448063,
0x12a9097421101c6069019e0670063044c153,
0x659c2a9097421101c6069019e0670063,
0x107181c4069019e067015c0548113,
0x4a82259084407181c406f81a4067819c05d8152018c113,
0x4a82259084407181c407081a4067819c0548063044e59d,
0x12a0896421101c607101a4067819c0548063044e59d,
0x12a4897421101c6069019e0670063,
0x657a2a9097421101c6069019e018c19d,
0x198125f297825ce97310242a90974211019e0668063,
0x60da83281c607101c2069019e0570113,
0x60ca2a0896421101c607101c2069019e04c8063044c15b,
0x18328a82259084407181c4069019e04c8063044c15b,
0x4a9225d0844071819e018c703,
0x1064c1eb083c233095c27b,
0x657a2a9097421101c60670063067c1a5,
0x660497ca5e0973a5cc41910322a90974211019c0668063,
0x12a4897421101c60670063067c1a5,
0x4a9225d08440718063067c1a5,
0x198125f297825ce97310342a9097421101a40670063,
0x4a82259084407181c406f81a40670063067e58d,
0x12a0896421101c607101a40670063067e58d,
0x4a9225d0844071819c018c19f,
0x12a4897421101c6018c19f,
0x12a4897421101c6018c1a5,
0x4a9225d08440718063,
0x107181c4067819c057015204dc15b069659d,
0x12a0896421106f212901c607101c206f819e067019a0548112018c15b057658b,
0x4aa42a0897421106f2071819e0670112018c1a5,
0x1071819e067015204481a5071659d,
0x12a90a8225d0844071819e0670112018c1a5,
0x4a9425481c607101c206f819e067019a0548112056c15d280658b,
0x4aa425d0844071819e0670112018c1a5,
0x198125f297825ce973106425d0844067819c018caa5,
0x125d083407101c2067819c0668152044815b05741bf,
0x125d0844071819e0670112018c1a5,
0x659c4190aa425d0844071819e0670063,
0x1963096421101c6071019e0670152018c113069659d,
0x496421101c6071019e0670152018c113069659d,
0x12a9097421101c6067819c018c1a5,
0x659c419097421101c6067819c018caa5,
0x1259084407181c4067819c018c113069659d,
0x497421101c6067819c018c1a5,
0x4aa425d0844071819e018c1a5,
0x657a25d0844071819e018c1a5,
0x660497ca5e0973a5cc419102225d0844067819a018caa5,
0x125d0844071819e018c1a5,
0x495207181c407081a4067819c05701520448063280659d,
0x41c607101c2069019e0670152044815d066e59d,
0x4a9425d095220d01c607101c2069019e06701520448063280659d,
0x197801c607101a4067819c066815c056015204dc15b83b658b,
0x4aa425d084407181c4067819c0448063,
0x12a9097421101c6067819c0448063,
0x1967097421101c6067819c0448063,
0x41c6069019e0670137054c15b,
0x495207181c4069019e067015c0448063280659d]

def learnedCode25 : Array Nat :=
#[0x125d084407181c4067819c0448063,
0x497421101c6067819c0448063,
0x659c25d0844071819e0670063,
0x41c6069019e0670113054e59d,
0x125481c607101be069019e0670152044ca01,
0x1259084407181c4069019e0670063044e59d,
0x125d0844071819e0670063,
0x660497ca5e0973a5cc409097421101a40678063,
0x183fa0ec836a0ca07181c4069019e0570113,
0x60ca259084407181c4069019e04c8063044c15b,
0x497421101c60678063,
0x106641eb083caa5,
0x657a25d0844071819c018c1a5,
0x198125f297825ce973106440c8974211019c0668063,
0x125d0844071819c018c1a5,
0x660497ca5e0973a5cc40d097421101a40670063,
0x495207181c406f81a4067019f280658d,
0x496421101c607101a40670063067e58d,
0x497421101c60670063,
0x106641eb083c233095c27b,
0x125d08440718063,
0x660497ca5e0973a5cc419097421105d4067819c,
0x497421101c6067819c04481a5,
0x659c419097421101c6067819c,
0x41c6067819c044c153069659d,
0x1963096421101c6071019e0670113069659d,
0x658c2590844071819e0670113069659d,
0x107181c407001be067819c054811304dc177,
0x125d0844071819e06701a5,
0x65ce967097421101c6067819c,
0x107181c406f81a4067819c0548112066e59d,
0x65e0259084407181c407081be069019e067019a0570137056e58b,
0x496421101c607101c206f81a4067819c0668112056e58b,
0x1259084407181c406f81a4067819c044a59d,
0x497421101c6071019e0670112,
0x125d0844071819e0670112,
0x1967097421101c6067819c,
0x1259084407181c406f81a4067819c0548113,
0x496421101c607101a4067819c044e59d,
0x497421101c6067819c,
0x195e9010071819e06741a5414e59b,
0x1973097421101c606781a5,
0x497421101c606781a5,
0x657a25d0844071819e,
0x660497ca5e0973a5cc409097421101a4067819a,
0x60ca379096421101c607101a4068019e056015204c8113,
0x1832896421101c6069019e04c8113056c17b,
0x125d0844071819e,
0x11750191083c233095c27b,
0x195e897421101c606701a5,
0x198125f297825ce973106440c897421105d4067019a,
0x497421101c606701a5,
0x660497ca5e0973a5cc40d097421105d4069019c,
0x41c607101a4067015c067e58d,
0x125d084407181c406f819c,
0x497421101c6071019c,
0x125d0844071819c,
0x497421101c6,
0x41c607101c2070019e067015c0568153066c1a5,
0x41c607101c006f819e067015c0568116054c19b0695141,
0x195e81c607101be067819c0568153066c1a5,
0x1071019e0670153056c1a5,
0x107181c4070019e067015c054c19b06941bf07ac20f08cc25709ed153,
0x195e81c6071019e0670153066c1a5,
0x657a071819e0670153066c1a5,
0x1065c1eb083c975,
0x660497ca5e0973a5cc4191012211019e0670975,
0x4844071819e0670112066c1a5,
0x198125f297825ce9731064211019e0670975,
0x484407181c407081be067819c0668152044815b057658b,
0x121101c6067819c04481a5,
0x1967106421101c6067819c,
0x121101c6067819c069658d,
0x121101c6071019e06701a5,
0x4844071819e06701a5,
0x19670844071819e067019b,
0x121101c6067819c054c19b,
0x65ce9670844071819e067019a,
0x195e8844071819e0670153,
0x4844071819e0670153,
0x41c607101a4067819c0548112066e59d,
0x4844071819e067019b,
0x195e884407181c4070819e067015c,
0x484407181c4070819e0670112,
0x121101c6071019e0670112,
0x4844071819e0670112,
0x121106f207181c406f819e06700cf,
0x121101c6071019e067015a,
0x41c6069019e067019a05481c5,
0x121101c6067819c,
0x41c6067819b06741a5,
0x657a21101c606781a5,
0x660497ca5e0973a5cc4191022211019e0668975,
0x121101c606781a5,
0x121101c6067819b,
0x660497ca5e0973a5cc4090844069019e0668975]

def learnedCode26 : Array Nat :=
#[0x484407181c4067817b,
0x121101c6067817b,
0x4844071819e,
0x4844071819c066c1a5,
0x660497ca5e0973a5cc4191032211019c0668975,
0x121101c606701a5,
0x484407181a5,
0x121101c6067019b,
0x660497ca5e0973a5cc40d0844069019c0668975,
0x484407181c406f819c,
0x121101c6071019c,
0x4844071819c,
0x121101c6,
0x106541eb083c845,
0x106441eb083c233095c27b,
0x198125f297825ce9731064404819e0670845,
0x41c6067819c066c1a5,
0x107181c407081be067819c0668152044815b057658b,
0x1071819e0670112069659d,
0x41c6067819c04481a5,
0x65bc41901c6067819c,
0x196301c6071019e06701a5,
0x658c071819e06701a5,
0x1071819e06701a5,
0x195e81c606781a5,
0x198125f297825ce9731064408819e0668845,
0x41c606781a5,
0x1071819c066c1a5,
0x198125f297825ce973106440c819c0668845,
0x41c606701a5,
0x107181a5,
0x65bc071819e067019b,
0x1071819e067019b,
0x196f01c6067819c,
0x1067819c06681eb08cc25709ec6932115055,
0x12a0819907ac233095c27b,
0x11bc819307ac233095c27b,
0x13fc819e067019a07ac233095c27b1f0d055,
0x419e067019a07ac233095c27b2115055,
0x660497ca5f0067819c06681eb2115055,
0x11c50702064c20f095c27b,
0x1067819c0668194083c25709ec845284d055,
0x12a90a92066420f095c27b,
0x4ff22a0819e067019a083c25709ec6932115055,
0x12a0819907ac20f095c27b,
0x6604980819e067019a07ac20f2115055,
0x47021bc819307ac20f08cc257,
0x1067819c06681eb083c233095c845284d055,
0x12a90a92066420f08cc257,
0x4ff22a0819e067019a083c233095c6932115055,
0x12a0819907ac20f08cc257,
0x419e067019a07ac20f08cc2572115055,
0x1067819c066819407ac20f08cc27b284d055,
0x12a0819907ac20f08cc27b,
0x660497ca5e0067819c06681eb2115055,
0x419e067019a083c25709ec845284d055,
0x12a50199083c233095c27b,
0x1067819c0668198083c233095c27b1ec5055,
0x660497ca5e0973819e067019a2115055,
0x125d0962065c20f08cc257,
0x41eb083c233095c845284d011,
0x41eb083c233095cfe1,
0x19781084071819c06681eb9676615,
0x125d0962065c20f08cc27b,
0x41eb083c23309ec845284d011,
0x41eb083c23309ecfe1,
0x19781084071819c06681eb9676603,
0x41eb08cc25709ecfe1,
0x41eb08cc25709ec6932115011,
0x1170819107ac233095c27b,
0x419207ac233095c27b1f0d011,
0x419406481eb08cc25709ec7c1284d011,
0x5084071819c06681eb08cc25709ee59d,
0x117905d2064420f095c27b,
0x41eb083c25709ec6932115011,
0x11bc819307ac20f095c27b,
0x4ff007ac20f095c27b158d011,
0x1170819107ac20f095c27b,
0x65e041d01c6067019a07ae59d,
0x420f08cc25709ecfe1,
0x1067819c066820f08cc25709ec6932115053,
0x11c10193083c233095c27b,
0x1067819c0668192083c233095c27b1f0d053,
0x4ff0067819c066820f08cc25709ec5631f05053,
0x197381c6067819c,
0x41c4067819c0668176054815b057610d,
0x12e901c6067819c,
0x41c6067819c,
0x1071819e056c1bf,
0x41c6067a59d,
0x41c606781eb,
0x1071819e,
0x504240d1055,
0x423207181eb,
0x425607181eb,
0x1071819c07ae5f1]

def learnedCode27 : Array Nat :=
#[0x1071819c066c1eb,
0x107ac233095c27b2115011,
0x41c606701eb,
0x107181eb,
0x10718193,
0x10718199,
0x107188d1,
0x10718197,
0x10718ff1,
0x41c6,
0x5185,
0x41a5,
0x5175,
0x66f3,
0x5165,
0x6703,
0x5155,
0x6715,
0x19c4a725,
0x66fe9aa81be060017a05741c1,
0x19b726ed,
0x19c02713,
0x10715173,
0x1070d163,
0x106fd143,
0x1057419f,
0x19b6a6eb,
0x14191075,
0x19b7a6ef,
0x10705153,
0x106041a1,
0x1045419b,
0x104e419d,
0x19b826f1,
0x107101c207001be067815c0548177,
0x41c407081be060015c,
0x644a071015c05626df,
0x41c4056015305ec181,
0x60ee3790ba42e481c4070819e06701520458115,
0x66aa07101c206f8180,
0x19aa81c4067815205741c1,
0x19af26ba071019e054c1bf,
0x107101be067819c0570153,
0x19aa81c406f819c054c19f,
0x19aa819e06701c5,
0x1071019e067015c05481bf,
0x41c4067015806041bf,
0x19af26ba071015c05601bf,
0x4de42e48b8407101c206f819e06701520458114,
0x66aa07101be067815204e015d,
0x107101be067813804d8153,
0x19aa81c4060015c,
0x107881c407001be067017605481140574b93,
0x41c006f815c04e0153,
0x660497ca5e0973a5bc06f819c0570136054c19f,
0x198125f297825ce96f01be067015c04d8153,
0x41be057015a04d8153,
0x41be067015c04e0153,
0x614484ca120843a10c83f8b842e08b60044810e,
0x4b9407001be067019a05501120438111,
0x106f819c0570153,
0x41be0570153,
0x66ba05701bf,
0x10570153,
0x41c405701bf,
0x105701bf,
0x41800570139,
0x1057010d04e66ab,
0x415c04e66ab,
0x10570139,
0x419c0570111,
0x1067015c,
0x105d815c,
0x644a057010d,
0x10570110,
0x415c,
0x4e05,
0x41c3,
0x419f,
0x4df5,
0x4de5,
0x61208370bb407101be068019a0560177,
0x41520564177,
0x612007101be068019a054a0ed,
0x612006f819a054810c04560ed,
0x66aa84801c406f819a054a0ed,
0x184801be066815204320ed,
0x612006f819a054810c,
0x184801be0668152,
0x12f10b92054810d044c1bf2f0e0eb,
0x61228480b922e10b60054811606fe0eb,
0x4b60054810c044c1bf2e460eb,
0x6122848210e2e48b842d8015206fe0eb,
0x184820fc0668152,
0x41c4054811304bc177,
0x19aaa57a071019a04cc19d]

def learnedCode28 : Array Nat :=
#[0x61200668152,
0x10668152,
0x66aa07101c0067015805501bf,
0x105481bf,
0x60ee2e481e207101520450112,
0x4b920710152,
0x41c00670154044412f,
0x614484ca1208478b842dc8b60066c1e3,
0x10710152,
0x4152,
0x410f,
0x41c5,
0x4159,
0x631b,
0x64a3,
0x646f,
0x417a,
0x64b5,
0x647f,
0x4f05,
0x4111,
0x4181,
0x6491,
0x644b,
0x64a1,
0x645d,
0x64b3,
0x646d,
0x64c5,
0x647d,
0x648f,
0x649f,
0x64b1,
0x64c3,
0x64d5,
0x419d,
0x4178,
0x4135,
0x4ef3,
0x645b,
0x646b,
0x647b,
0x648d,
0x649d,
0x64af,
0x64c1,
0x64d3,
0x64e5,
0x4278,
0x64e2,
0x418b,
0x4254,
0x64d0,
0x4f84,
0x4189,
0x4230,
0x64be,
0x4f74,
0x4187,
0x420c,
0x64ac,
0x4f64,
0x4185,
0x4e9f,
0x41e8,
0x4f54,
0x4eb1,
0x4183,
0x4171,
0x4175,
0x416f,
0x4f44,
0x4ec1,
0x4eaf,
0x4f34,
0x4ebf,
0x4f24,
0x4ed1,
0x4f14,
0x4ee1,
0x4f02,
0x4ef0,
0x4ede,
0x4ece,
0x4172,
0x40cf,
0x40d1,
0x4974,
0x4965,
0x1]

def learnedCode (i : Nat) : Nat :=
  (if i < 1344 then (if i < 672 then (if i < 288 then (if i < 96 then learnedCode0 else (if i < 192 then learnedCode1 else learnedCode2)) else (if i < 480 then (if i < 384 then learnedCode3 else learnedCode4) else (if i < 576 then learnedCode5 else learnedCode6))) else (if i < 960 then (if i < 768 then learnedCode7 else (if i < 864 then learnedCode8 else learnedCode9)) else (if i < 1152 then (if i < 1056 then learnedCode10 else learnedCode11) else (if i < 1248 then learnedCode12 else learnedCode13)))) else (if i < 2016 then (if i < 1632 then (if i < 1440 then learnedCode14 else (if i < 1536 then learnedCode15 else learnedCode16)) else (if i < 1824 then (if i < 1728 then learnedCode17 else learnedCode18) else (if i < 1920 then learnedCode19 else learnedCode20))) else (if i < 2400 then (if i < 2208 then (if i < 2112 then learnedCode21 else learnedCode22) else (if i < 2304 then learnedCode23 else learnedCode24)) else (if i < 2592 then (if i < 2496 then learnedCode25 else learnedCode26) else (if i < 2688 then learnedCode27 else learnedCode28))))).getD (i%96) 1

def chainCode0 : Array Nat :=
#[0x80f000c042,
0x80f400c043,
0x80f800c044,
0x80fc00c045,
0x810000c046,
0x810400c047,
0xa4ec00e048,
0xa4f000e049,
0xa4f400e04a,
0xa4f800e04b,
0xa4fc00e04c,
0xa50000e04d,
0x528204e,
0xa50928204f,
0xa50d284050,
0xa511286051,
0xa515288052,
0xa51928a053,
0x5290055,
0x5290056,
0xa525290057,
0xa529292058,
0xa52d294059,
0xa53129605a,
0x529e05d,
0x529e05e,
0xa54129e05f,
0xa5452a0060,
0xa5492a2061,
0x52aa064,
0x52aa065,
0xa5592aa066,
0xa55d2ac067,
0x52b406a,
0x52b406b,
0xa56d2b406c,
0x401006d,
0x401006e,
0xa57801006f,
0x4012070,
0x4012071,
0xa584012072,
0x4014073,
0x4014074,
0xa590014075,
0x4016076,
0x4016077,
0xa59c016078,
0x4018079,
0x401807a,
0xa5a801807b,
0x401a07c,
0x401a07d,
0xa5b401a07e,
0x52e0081,
0x52e0082,
0x823c01c095,
0x824001c096,
0x824401c097,
0x824801c098,
0x824c01c099,
0x825001c09a,
0x52e609b,
0xa5d12e609c,
0xa5d52e809d,
0xa5d92ea09e,
0xa5dd2ec09f,
0xa5e12ee0a0,
0x401e0a1,
0xa5e801e0a2,
0xa5ec01e0a3,
0xa5f001e0a4,
0xa5f401e0a5,
0xa5f801e0a6,
0x53000a8,
0x53000a9,
0xa6053000aa,
0xa6093020ab,
0xa60d3040ac,
0xa6113060ad,
0x530e0b1,
0x530e0b2,
0xa62130e0b3,
0xa6253100b4,
0xa6293120b5,
0x531a0b8,
0x531a0b9,
0xa63931a0ba,
0xa63d31c0bb,
0x53240be,
0x53240bf,
0xa64d3240c0,
0x40200c1,
0x40200c2,
0xa6580200c3,
0x40220c4]

def chainCode1 : Array Nat :=
#[0x40220c5,
0xa6640220c6,
0x40240c7,
0x40240c8,
0xa6700240c9,
0x40260ca,
0x40260cb,
0xa67c0260cc,
0x40280cd,
0x40280ce,
0xa6880280cf,
0x402a0d0,
0x402a0d1,
0xa69402a0d2,
0x53500d6,
0x53500d7,
0x83a402c0ef,
0x83a802c0f0,
0x83ac02c0f1,
0x83b002c0f2,
0x83b402c0f3,
0x83b802c0f4,
0x53560f5,
0xa6b13560f6,
0xa6b53580f7,
0xa6b935a0f8,
0xa6bd35c0f9,
0xa6c135e0fa,
0x53640fd,
0x53640fe,
0xa6cd3640ff,
0xa6d1366100,
0xa6d5368101,
0xa6d936a102,
0x402e103,
0x402e104,
0xa6e402e105,
0xa6e802e106,
0xa6ec02e107,
0xa6f002e108,
0x537e10b,
0x537e10c,
0xa70137e10d,
0xa70538010e,
0xa70938210f,
0x538a112,
0x538a113,
0xa71938a114,
0xa71d38c115,
0x5394118,
0x5394119,
0xa72d39411a,
0x403011b,
0x403011c,
0xa73803011d,
0x403211e,
0x403211f,
0xa744032120,
0x4034121,
0x4034122,
0xa750034123,
0x4036124,
0x4036125,
0xa75c036126,
0x4038127,
0x4038128,
0xa768038129,
0x403a12a,
0x403a12b,
0xa77403a12c,
0x53c0130,
0x53c0131,
0x84f803c144,
0x84fc03c145,
0x850003c146,
0x850403c147,
0x850803c148,
0x850c03c149,
0x53c614a,
0xa7913c614b,
0xa7953c814c,
0xa7993ca14d,
0xa79d3cc14e,
0xa7a13ce14f,
0x53d4150,
0x53d4151,
0xa7ad3d4152,
0xa7b13d6153,
0xa7b53d8154,
0xa7b93da155,
0x53e2157,
0x53e2158,
0xa7c93e2159,
0xa7cd3e415a,
0xa7d13e615b,
0x403e15c]

def chainCode2 : Array Nat :=
#[0x403e15d,
0xa7dc03e15e,
0xa7e003e15f,
0xa7e403e160,
0x53f8163,
0x53f8164,
0xa7f53f8165,
0xa7f93fa166,
0x5402169,
0x540216a,
0xa80940216b,
0x404016c,
0x404016d,
0xa81404016e,
0x404216f,
0x4042170,
0xa820042171,
0x4044172,
0x4044173,
0xa82c044174,
0x4046175,
0x4046176,
0xa838046177,
0x4048178,
0x4048179,
0xa84404817a,
0x404a17b,
0x404a17c,
0xa85004a17d,
0x542e180,
0x542e181,
0x863c04c195,
0x864004c196,
0x864404c197,
0x864804c198,
0x864c04c199,
0x865004c19a,
0x543419b,
0xa86d43419c,
0xa87143619d,
0xa87543819e,
0xa87943a19f,
0xa87d43c1a0,
0x54421a1,
0x54421a2,
0xa8894421a3,
0xa88d4441a4,
0xa8914461a5,
0xa8954481a6,
0x54501a7,
0x54501a8,
0xa8a54501a9,
0xa8a94521aa,
0xa8ad4541ab,
0x545c1ad,
0x545c1ae,
0xa8bd45c1af,
0xa8c145e1b0,
0x404e1b1,
0x404e1b2,
0xa8cc04e1b3,
0xa8d004e1b4,
0x546e1b7,
0x546e1b8,
0xa8e146e1b9,
0x40501ba,
0x40501bb,
0xa8ec0501bc,
0x40521bd,
0x40521be,
0xa8f80521bf,
0x40541c0,
0x40541c1,
0xa9040541c2,
0x40561c3,
0x40561c4,
0xa9100561c5,
0x40581c6,
0x40581c7,
0xa91c0581c8,
0x405a1c9,
0x405a1ca,
0xa92805a1cb,
0x549a1ce,
0x549a1cf,
0x877405c1e3,
0x877805c1e4,
0x877c05c1e5,
0x878005c1e6,
0x878405c1e7,
0x878805c1e8,
0x54a01e9,
0xa9454a01ea,
0xa9494a21eb,
0xa94d4a41ec,
0xa9514a61ed]

def chainCode3 : Array Nat :=
#[0xa9554a81ee,
0x54ae1ef,
0x54ae1f0,
0xa9614ae1f1,
0xa9654b01f2,
0xa9694b21f3,
0xa96d4b41f4,
0x54bc1f5,
0x54bc1f6,
0xa97d4bc1f7,
0xa9814be1f8,
0xa9854c01f9,
0x54c81fb,
0x54c81fc,
0xa9954c81fd,
0xa9994ca1fe,
0x54d2201,
0x54d2202,
0xa9a94d2203,
0x405e204,
0x405e205,
0xa9b405e206,
0x4060207,
0x4060208,
0xa9c0060209,
0x406220a,
0x406220b,
0xa9cc06220c,
0x406420d,
0x406420e,
0xa9d806420f,
0x4066210,
0x4066211,
0xa9e4066212,
0x4068213,
0x4068214,
0xa9f0068215,
0x406a216,
0x406a217,
0xa9fc06a218,
0x550421c,
0x550421d,
0x88b4458232,
0x88b845a233,
0x88bc45c234,
0x88c045e235,
0x88c4460236,
0x550a237,
0xaa1950a238,
0xaa1d50c239,
0xaa2150e23a,
0xaa2551023b,
0x551623d,
0x551623e,
0xaa3151623f,
0xaa35518240,
0xaa3951a241,
0x5522245,
0x5522246,
0xaa49522247,
0xaa4d524248,
0x552c250,
0x552c251,
0xaa5d52c252,
0x553425d,
0x406c268,
0x406c269,
0x406c26a,
0x406c26c,
0x406c26d,
0x45902c6,
0x55422c3,
0x55442bd,
0x55462b6,
0x55482af,
0x554a2a8,
0x554c29e,
0x554e292,
0x8b285922cf,
0x8b2c5942d0,
0x8b305962d1,
0x8b345982d2,
0x8b3859a2d3,
0x55522d4,
0xaaa95522d5,
0xaaad5542d6,
0xaab15562d7,
0xaab55582d8,
0x555e2da,
0x555e2db,
0xaac155e2dc,
0xaac55602dd,
0xaac95622de,
0x556a2e2,
0x556a2e3,
0xaad956a2e4]

def chainCode4 : Array Nat :=
#[0xaadd56c2e5,
0x55742eb,
0x55742ec,
0xaaed5742ed,
0x557c2f6,
0x407031b,
0x407031d,
0x407031f,
0x4070321,
0x4696349,
0x5588347,
0x558a345,
0x558c342,
0x558e33e,
0x5590339,
0x5592333,
0x559432b,
0x5596322,
0x5598319,
0x8d34698352,
0x8d3869a353,
0x8d3c69c354,
0x8d4069e355,
0x8d446a0356,
0x559c357,
0xab3d59c358,
0xab4159e359,
0xab455a035a,
0xab495a235b,
0x55a835c,
0x55a835d,
0xab555a835e,
0xab595aa35f,
0xab5d5ac360,
0x55b4362,
0x55b4363,
0xab6d5b4364,
0xab715b6365,
0x55be368,
0xab815be369,
0x55c436f,
0x407238d,
0x407238e,
0x4072390,
0x47523a7,
0x55ce3a5,
0x55d03a3,
0x55d23a1,
0x55d439f,
0x55d639c,
0x55d8398,
0x55da391,
0x8eac7543b0,
0x8eb07563b1,
0x8eb47583b2,
0x8eb875a3b3,
0x8ebc75c3b4,
0x55de3b5,
0xabc15de3b6,
0xabc55e03b7,
0xabc95e23b8,
0xabcd5e43b9,
0x55ea3bb,
0x55ea3bc,
0xabd95ea3bd,
0xabdd5ec3be,
0xabe15ee3bf,
0x55f63c5,
0x55f63c6,
0xabf15f63c7,
0xabf55f83c8,
0x56003cf,
0x56003d0,
0xac056003d1,
0x56083db,
0x56083dc,
0x4074416,
0x4074418,
0x4866431,
0x561242e,
0x561442a,
0x5616426,
0x5618422,
0x561a41d,
0x561c419,
0x561e414,
0x562040b,
0x5622400,
0x90d486843a,
0x90d886a43b,
0x90dc86c43c,
0x90e086e43d,
0x90e487043e,
0x562643f,
0xac51626440,
0xac55628441]

def chainCode5 : Array Nat :=
#[0xac5962a442,
0xac5d62c443,
0x5632445,
0x5632446,
0xac69632447,
0xac6d634448,
0xac71636449,
0x563e44e,
0x563e44f,
0xac8163e450,
0xac85640451,
0x5648458,
0xac95648459,
0x564e462,
0x40764a1,
0x40764a3,
0x49764b9,
0x56564b6,
0x56584b2,
0x565a4ad,
0x565c4a8,
0x565e4a4,
0x566049e,
0x5662496,
0x566448b,
0x566647f,
0x92f40004c3,
0x92f80004c4,
0x92fc0004c5,
0x93000004c6,
0x93040004c7,
0x93080004c8,
0xacd40104c9,
0xacd80104ca,
0xacdc0104cb,
0xace00104cc,
0xace40104cd,
0xace80104ce,
0xacec0204cf,
0xacf00204d0,
0xacf40204d1,
0xacf80204d2,
0xacfc0204d3,
0xad000204d4,
0xad040304d5,
0xad080304d6,
0xad0c0304d7,
0xad100304d8,
0xad140304d9,
0xad180304da,
0xad1c0404db,
0xad200404dc,
0xad240404dd,
0xad280404de,
0xad2c0404df,
0xad300404e0,
0xad340504e1,
0xad380504e2,
0xad3c0504e3,
0xad400504e4,
0xad440504e5,
0xad480504e6,
0xad4c0604e7,
0xad500604e8,
0xad540604e9,
0xad580604ea,
0xad5c0604eb,
0xad600604ec,
0xad6406c4ed,
0xad6806c4ee,
0xad6c06c4ef,
0xad7006c4f0,
0xad7406c4f1,
0xad7806c4f2,
0x56be4f3,
0xad816be4f4,
0xad856c04f5,
0xad896c24f6,
0xad8d6c44f7,
0xad916c64f8,
0x49784f9,
0x56cc4fb,
0x56cc4fc,
0xad9d6cc4fd,
0xada16ce4fe,
0xada56d04ff,
0xada96d2500,
0x56dc506,
0x56dc507,
0xadbd6dc508,
0xadc16de509,
0xadc56e050a,
0x56e8511,
0x56e8512,
0xadd56e8513,
0xadd96ea514]

def chainCode6 : Array Nat :=
#[0x56f2520,
0x56f2521,
0xade96f2522,
0x56fa52b,
0x56fa52c,
0x4a86541,
0x951400254b,
0x951800254c,
0x951c00254d,
0x952000254e,
0x952400254f,
0x9528002550,
0xae04012551,
0xae08012552,
0xae0c012553,
0xae10012554,
0xae14012555,
0xae18012556,
0xae1c022557,
0xae20022558,
0xae24022559,
0xae2802255a,
0xae2c02255b,
0xae3002255c,
0xae3403255d,
0xae3803255e,
0xae3c03255f,
0xae40032560,
0xae44032561,
0xae48032562,
0xae4c042563,
0xae50042564,
0xae54042565,
0xae58042566,
0xae5c042567,
0xae60042568,
0xae64052569,
0xae6805256a,
0xae6c05256b,
0xae7005256c,
0xae7405256d,
0xae7805256e,
0xae7c06256f,
0xae80062570,
0xae84062571,
0xae88062572,
0xae8c062573,
0xae90062574,
0x574a575,
0xae9974a576,
0xae9d74c577,
0xaea174e578,
0xaea5750579,
0xaea975257a,
0x406e57b,
0xaeb006e57c,
0xaeb406e57d,
0xaeb806e57e,
0xaebc06e57f,
0xaec006e580,
0x4a88582,
0x5764584,
0x5764585,
0xaecd764586,
0xaed1766587,
0xaed5768588,
0xaed976a589,
0x577458d,
0x577458e,
0xaeed77458f,
0xaef1776590,
0xaef5778591,
0x5780597,
0x5780598,
0xaf05780599,
0xaf0978259a,
0x578a5a3,
0x578a5a4,
0xaf1978a5a5,
0x57925ae,
0x57925af,
0x971c0045cd,
0x97200045ce,
0x97240045cf,
0x97280045d0,
0x972c0045d1,
0x97300045d2,
0xaf300145d3,
0xaf340145d4,
0xaf380145d5,
0xaf3c0145d6,
0xaf400145d7,
0xaf440145d8,
0xaf480245d9,
0xaf4c0245da,
0xaf500245db]

def chainCode7 : Array Nat :=
#[0xaf540245dc,
0xaf580245dd,
0xaf5c0245de,
0xaf600345df,
0xaf640345e0,
0xaf680345e1,
0xaf6c0345e2,
0xaf700345e3,
0xaf740345e4,
0xaf780445e5,
0xaf7c0445e6,
0xaf800445e7,
0xaf840445e8,
0xaf880445e9,
0xaf8c0445ea,
0xaf900545eb,
0xaf940545ec,
0xaf980545ed,
0xaf9c0545ee,
0xafa00545ef,
0xafa40545f0,
0xafa80645f1,
0xafac0645f2,
0xafb00645f3,
0xafb40645f4,
0xafb80645f5,
0xafbc0645f6,
0x4b8a5f7,
0x57e05f8,
0xafc57e05f9,
0xafc97e25fa,
0xafcd7e45fb,
0xafd17e65fc,
0xafd57e85fd,
0x57f0600,
0x57f0601,
0xafe57f0602,
0xafe97f2603,
0xafed7f4604,
0xaff17f6605,
0x4070606,
0x4070607,
0xaffc070608,
0xb000070609,
0xb00407060a,
0xb00807060b,
0x4b8c60c,
0x580a610,
0x580a611,
0xb01980a612,
0xb01d80c613,
0xb02180e614,
0x581861a,
0x581861b,
0xb03581861c,
0xb03981a61d,
0x5822625,
0x5822626,
0xb049822627,
0x582a630,
0x993c006655,
0x9940006656,
0x9944006657,
0x9948006658,
0x994c006659,
0x995000665a,
0xb05c01665b,
0xb06001665c,
0xb06401665d,
0xb06801665e,
0xb06c01665f,
0xb070016660,
0xb074026661,
0xb078026662,
0xb07c026663,
0xb080026664,
0xb084026665,
0xb088026666,
0xb08c036667,
0xb090036668,
0xb094036669,
0xb09803666a,
0xb09c03666b,
0xb0a003666c,
0xb0a404666d,
0xb0a804666e,
0xb0ac04666f,
0xb0b0046670,
0xb0b4046671,
0xb0b8046672,
0xb0bc056673,
0xb0c0056674,
0xb0c4056675,
0xb0c8056676,
0xb0cc056677,
0xb0d0056678]

def chainCode8 : Array Nat :=
#[0xb0d4066679,
0xb0d806667a,
0xb0dc06667b,
0xb0e006667c,
0xb0e406667d,
0xb0e806667e,
0x4c9867f,
0x5876680,
0xb0f1876681,
0xb0f5878682,
0xb0f987a683,
0xb0fd87c684,
0xb10187e685,
0x5886687,
0x5886688,
0xb111886689,
0xb11588868a,
0xb11988a68b,
0xb11d88c68c,
0x4c9a68e,
0x5894692,
0x5894693,
0xb12d894694,
0xb131896695,
0xb135898696,
0x4072698,
0x4072699,
0x407269a,
0xb14407269b,
0xb14807269c,
0xb14c07269d,
0x4c9c69f,
0x58ae6a5,
0x58ae6a6,
0xb1618ae6a7,
0xb1658b06a8,
0x58ba6b0,
0x58ba6b1,
0xb1798ba6b2,
0x58c26bb,
0x58c26bc,
0x4da86d2,
0x9b600086de,
0x9b640086df,
0x9b680086e0,
0x9b6c0086e1,
0x9b700086e2,
0x9b740086e3,
0xb1940186e4,
0xb1980186e5,
0xb19c0186e6,
0xb1a00186e7,
0xb1a40186e8,
0xb1a80186e9,
0xb1ac0286ea,
0xb1b00286eb,
0xb1b40286ec,
0xb1b80286ed,
0xb1bc0286ee,
0xb1c00286ef,
0xb1c40386f0,
0xb1c80386f1,
0xb1cc0386f2,
0xb1d00386f3,
0xb1d40386f4,
0xb1d80386f5,
0xb1dc0486f6,
0xb1e00486f7,
0xb1e40486f8,
0xb1e80486f9,
0xb1ec0486fa,
0xb1f00486fb,
0xb1f40586fc,
0xb1f80586fd,
0xb1fc0586fe,
0xb2000586ff,
0xb204058700,
0xb208058701,
0xb20c068702,
0xb210068703,
0xb214068704,
0xb218068705,
0xb21c068706,
0xb220068707,
0x4daa708,
0x5912709,
0xb22991270a,
0xb22d91470b,
0xb23191670c,
0xb23591870d,
0xb23991a70e,
0x4dac710,
0x5922713,
0x5922714,
0xb249922715,
0xb24d924716]

def chainCode9 : Array Nat :=
#[0xb251926717,
0xb255928718,
0x4dae71a,
0x5932720,
0x5932721,
0xb269932722,
0xb26d934723,
0xb271936724,
0x594072b,
0x594072c,
0xb28594072d,
0xb28994272e,
0x407472f,
0x4074731,
0x4074732,
0x4074733,
0xb294074734,
0xb298074735,
0x595673d,
0x595673e,
0xb2b195673f,
0x595e748,
0x595e749,
0x9d8800a768,
0x9d8c00a769,
0x9d9000a76a,
0x9d9400a76b,
0x9d9800a76c,
0x9d9c00a76d,
0xb2c801a76e,
0xb2cc01a76f,
0xb2d001a770,
0xb2d401a771,
0xb2d801a772,
0xb2dc01a773,
0xb2e002a774,
0xb2e402a775,
0xb2e802a776,
0xb2ec02a777,
0xb2f002a778,
0xb2f402a779,
0xb2f803a77a,
0xb2fc03a77b,
0xb30003a77c,
0xb30403a77d,
0xb30803a77e,
0xb30c03a77f,
0xb31004a780,
0xb31404a781,
0xb31804a782,
0xb31c04a783,
0xb32004a784,
0xb32404a785,
0xb32805a786,
0xb32c05a787,
0xb33005a788,
0xb33405a789,
0xb33805a78a,
0xb33c05a78b,
0xb34006a78c,
0xb34406a78d,
0xb34806a78e,
0xb34c06a78f,
0xb35006a790,
0xb35406a791,
0x4ec0792,
0x59ac793,
0xb35d9ac794,
0xb3619ae795,
0xb3659b0796,
0xb3699b2797,
0xb36d9b4798,
0x59bc79c,
0x59bc79d,
0xb37d9bc79e,
0xb3819be79f,
0xb3859c07a0,
0xb3899c27a1,
0x4ec27a3,
0x59ca7a8,
0x59ca7a9,
0xb3999ca7aa,
0xb39d9cc7ab,
0xb3a19ce7ac,
0x59d87b6,
0x59d87b7,
0xb3b59d87b8,
0xb3b99da7b9,
0x59e27c3,
0x59e27c4,
0xb3c99e27c5,
0x40767c6,
0x40767c7,
0x40767c9,
0x40767ca,
0x40767cb]

def chainCode10 : Array Nat :=
#[0xb3d40767cc,
0x59f67d6,
0x1599121491448c,
0x246323711688ce45222f112c8aeb23,
0x245222f112c8aeb23,
0x248f24e921092a47824511bc8fc468239917c8d6b28,
0x8fa07f03dd1f60f4c7c43ca1ec0f0479caff,
0x13af9d60ebc75c,
0x1598924092a497,
0x34471918c91014ac06050c3461c6184030c00c48bfd3fe98bd808bf731b1838bfe6166019888c1a62d30a98d0c4063e315990cc6263b,
0x13251904c90646,
0x1a7e0c8e9b54fb1922b0061ba4bd248c3863830f1818be45e02e855e8bd45fc30918a2b0957e2ff1858c6158632a1930cc9a083004071ff4680bf719e17fc66ec034061834c3e6153159878c6a62931f18c8c8663b,
0x12e215096fd4b6a359ff6f2b5dfc0896b0b6e5952d116aa903bf02cf946cb505252d994c0b765382e094f4b865402df94ecb725362d894b8b4c5232ce145cb2650d2c61414b064fa5d8ad957567fc,
0x24a02539261654d00,
0x245c23511548c2b26,
0x25c42a12dfb7e3a4cc0896b0b6e5a12d552069c08086481654ffe59f28796a0a365b329296eca605c129c170ca7a5bf2a016e4a765b129b1698a5c59c291964ca2e58c286960ca0abb127d2ead6ca7fc,
0x26d363158458c06b93625698d6f4bf403a421891a4d35ab154d806a13641aa8d9c6b33689af8d986c6,
0x41d00dc06f83941c60e7,
0x10c7062c31218d,
0x1b18d44e9f68ff45f98857ee62d2ff98dd806640307b414c2c64230f98f8c56635,
0x26d3a48b1218a15ef4036fcd7ef888343300cd2260d62aa028d4868f3563150d706a2df91b28d6c6cd3601b44d906cb,
0x4ffa8cc5fb9834bfec03,
0x1d271c6d920711,
0x1d279e919ba79a,
0x8771124893c44e9403aa1d8,
0x431da51c456fd030e18a,
0xa245a26a4e,
0x222b45522af4a588b11222b844e229,
0x213d42fa18329e9e109984ec26c139,
0x12e21700b865be,
0x2acd3250d281d1a531862331a2060ea6d985ad034ce323a04311c6281a4654711a33c19bb452be0abc17a0bf4616317561b45d5702e91788be8613bf51950cc864cac11880c145f02ef1738b81566846ca85d1c1cc0e4,
0x41d0846ca85d1c1cc0e4,
0x77ea32a188695066433719c23f865e5ff191b00d01460d,
0x2acd1a51b4d01dbf84080d1901f88da1e8c32e4c33c55e0bd05faab81858ba45e22fa1848c61586d1ac478b9c5de2f8182b46c62880656117fc654c03306a02864a68f19931506706a21971aa922c6b6dfb9aa4d906b4dfb1b44d8c6cc,
0x22f017f0ba05eaabd,
0x4456d1d1788bd5a262fd527a2af7f2a4c114a92444ea46112290c440a4054228f5502a3953f1fed4f6a6b53c29bd4eaa72,
0x8638456abd68f0ba50f388a0c6062830e18450ce27afd09ff5339fe6f2da82542293149ed1317a0bf5157bf911008a4448227,
0x83a027ad1f55c2ae50c194f55984ef2a013907304d81c813307027881b49df4d57073837c1ae0cf06382fc16e0af0538267f2,
0x2acd1a5192cda680ed299924c88643dfc204068c30c40798f068663331d8d00c64d1c3146d229b66a2e0e9b474ac6b3354a468d4033c48b0cdc6623295618c5c616d20,
0x222be0f229d1508a9c4588a4448227,
0x427a9e242fa18311969909d84c8272137,
0x10ee2a0d5088aa5408bf6afb678e12f093847c22d2c293eaf8d2355c2af45e9c21e0fe9434ae1d6,
0x427b651e13654c276139,
0x10ee063957a2f517a0ba5123c20e13a93b4a1bf40ec06283aa18744721d44ae24d,
0x83a011ca94559f0a908f74855726a41b40e6d2ee0541c995404670a5086087547a0ab85024e11e096048424b,
0x87715735c3e12f093847c22d2c293eaf8d231700ba85e3c21e0fe9434ae1d6,
0x2acd1a50b1cc96aa5e1c88aeb6d955a84dbc8c92644321a3685888d8160efe102034668c8c329f280e46a3484c74635c49a0378714dbe1bf0db86bc34e19f0cb863c30b7a1b14d7c91c35a0d0cd523403500cf122c33738d8cc4e223296482b0cfffc2f18bdd2461760068ede63125c2ee16d419007a5e291e243859c2bbcbb4884c2d24692aa51a4eab96930bf51548ab4568881a508ae53788a54e422753a88954f021e53d88694fca81,
0x222b54222ab7f221a114888444e224,
0x21dc0c72af45ea2f4174a24512788943c622949c1da50c06303b018a0ea861c3a4184446a1d04ae24d,
0x21dc527a245127c1f0ed074c3b01d5,
0x10c73475a562fd6952a06b915e0b29d94ad35a8350b2865a582f1174a1e311417e0c60614314187,
0xab34c9634a163aa978720e80472368589bf8324e555a33a5318653e50208d83220d1858264369498d299c80f46b18c46862bbc49a0378714dbe1bf0db86bc34e19f0cb863c30b7a56a52366b41a01aa46786a019ba45866271b1949c45586c9018b9fff85e30bcabe24b85dc2da835231005c3aa6e0ab5529c2ce15e97da5aab9559f0ab026aae4d4839905b95607225c4119c2906d021d084084547a0a785024e11e096048424b,
0x43b888c446a23911e89052769403aa1d8,
0x1163aa9787218ecaab4674a74f946d0b11a5c64231e98f91adc3d46a624f8708fee1bf0db86bc34e19f0cb863c30e1e245adeb4c2e17e55f125c2ee16d0d1009427160e97b8754dc156aa53859c2bd2fb4bc4ae24de1defd030e18a,
0x13252a978722c70c76555a336f3e1f53e5a606473231914c7a63e46c235b87a8d4c49f0e11fdc37e1b70d7869c33e1970c7861c3c48b5bd6985c2fcabe24b85dc2d402d0d0589427160e97b8754dc6978ab5529c2ce15e97c4ae24de1defd030e18a,
0x13699929946caaba5d24ab7e813a48a41d890c50af7d6db2ab509b793466e95c3f6989c64e4a71f653e564e70745d4bd5fac6492b350f074da3c3cb7b202aae7681a67191da42631,
0x411c08c,
0x411c08d,
0x41d00e6,
0x41d00e7,
0x427a13b,
0x427a13c,
0x431c18c,
0x43b81da,
0x43b81db,
0x4456229,
0x445622a,
0x5550286,
0x554e293,
0x554c29f,
0x554a2a9,
0x55482b0,
0x55462b7,
0x55442be,
0x458e2c4,
0x458e2c5,
0x559a30c,
0x559831a,
0x559432c,
0x5592334,
0x559033a,
0x4694348,
0x55dc38c,
0x55d8399,
0x55d639d,
0x47503a6,
0x56243f4,
0x5622401,
0x562040c,
0x561e415,
0x561a41e,
0x486442f,
0x4864430,
0x5668474,
0x5666480,
0x566448c]

def chainCode11 : Array Nat :=
#[0x5662497,
0x566049f,
0x565c4a9,
0x49744b7,
0x49744b8,
0x570053e,
0x4a8453f,
0x4a84540,
0x4b885c2,
0x4b885c3,
0x4c94647,
0x58c86cf,
0x4da66d0,
0x4da66d1,
0x4ebe75d,
0x4fd87ea,
0x4fd87eb,
0x150ce25f12da630c1061c30cd0d,
0xe9950b7c26547b4df4c813969a84d81c813307027881b49df4d57073837c1ae0cf06382fc16e0af0538267f2,
0x50b7c26099b4dc26c139,
0x1457a2c11628b2459e22f880227,
0x150ce9850efa63e20861c30c18b,
0x28abdfc8883880227,
0x389f4043444e50ca8a81606902490548a9a83032c54,
0xa01b0228beb2b656ac6d51cc4fb5c8b27c43d3323eb1646a04092418e4ed116541c94e6eca73a19cd8e9a7413aa9d2ceb4753,
0xf112f32d3950c0628308187,
0xe9a7134d3a52707603a41d5,
0xe9aae9cd3c541889c440224,
0x14387117136d374f084e4266136,
0x7166490484a4d88f24a667eaca892849c,
0xde6cf4c7b1,
0x1591115c8ac44ce22222163ad39ba7a158314d350c383903080e050c836942c9aa509a69d4209a4506a68541499e503a66d40899850026553f69914fb262d3de7f3,
0x788888869c8610314187,
0x16bd33fc8bba69450b4e83b01d50e9293f2baa2d4ffa8994087f4503a641414995e23a841336a134cf69ad43379c4d535ef3bc85669a83681c80e0,
0x74d28a169d07483b01d5,
0x16be69c34d48ba69e7120440a84caf298ed35a6f3fad5674dc998aaba66f4db6384d0e9b1af69a74d535f753085669a83681c80e0,
0x74d48ba69e088044e224,
0xf12f895c49058253414fa714aca5e52ba7ed4b0251d2c60544b301712d20634b601a52de95f4b92588108965043a5a011696b04325b8106080,
0x4fda9474a725512b3c4c042021c11608604182012dc96b4b425952c495f034818c0b80543f720953620fc,
0x27f207e26c4fdc8244a6a51d2a80544ac81712ba0634b001a52c695f4b325892d29654b625a12de96b4b925b8108080043820c116086,
0xb60137c9c44e4f136d8a13a09a84c825e9de4eda7613aa9d24e7845c22210a4deb6052f297f6c1261814e0b0,
0xa1c9a6e86f43869cd0ae85942b2c61a6a83d41fa0f1a66d8305726313220b705ea65532e9984cd266d33a99e4d026853469a44d3269c1aa9aa06de9c81bc0e5,
0x27f34f7a7d93f6a00502713830e18b0c3060b2c41680b127e82ac7f6420270d36e9c94df27342129d0088a74c22e9d64e7a7653a49dc4eaa77d3b09e24ed84cd3bc13609784e8264135,
0x20fb4dea6e137c9c408527242229cd08ba74139e9d34e927593aa9d94ec27713b69df4ef278825e13309904d826a13a,
0x9fb929a9544acf13010808704582181060804b725ad2d09654b1257c0d206302d9fbd04e9e94faa7c13f615650027e940816250385a1414a06506a825420a0c509a83d42ca1250ca85430817f0c38608316186,
0x5b0e9b14dc26f93889c9e26db1427413509904bd3bc9db4ec27553a49cf08b84442127f64faa7ed400a04e27061c3161860c165882d01624fd05593e09e93f7a0992a694d4ac816d2ba0634b001a52c695f4b325892d29654b625a12de96b4b925b8108080043820c116086,
0x50c88674f084e4266136,
0x512c89952707603a41d5,
0x50fa88050c0628308187,
0x1425a13109a84e427dd1c1c8d35,
0x287f440b4e50fcd8b,
0x286543321a1b12d37,
0x58a1589a841a8eb7c691ac45a0ee67c4f1d256a502d6c935a5be8d528146b78e78d416f64052455b18ad86c6ab795c23675718db86e83731bdb6386c23661b60dc46f43831c52b9872c39b1c92b9470e3801bc0dc06d489744c2269b14d3a,
0xa01d77cbc4a4471546f037d1c42b9472e39a1cda41c72659f57216ac7083852daa3ec6f85bd5dc0dd8b168c02c9aeaf8a85a92c196ccb15c53e2971478a05b9,
0x281740c35407488144039b0389e6bd40b2056fd43a256c2b855ba3611d02b8c6ce3661cf0dd06dc36c1b98dc46f637a1c10dfc716ae66c80dc06d489744c2269b14d3a,
0x5040823b0992d10424b0255e2cc92081fe2c9299af8d7e595342493847124a33f48f4cfee2c715f8ac0e0,
0x526292435a98a8d8063536418f8d9c6436b418ecd9863236318a0d7c61f359985cd5460d35120298a868f,
0xdbccc1f9644050ca0c1a31e193185c624ac130f8c1c62062b18298d6caf53431459bda342f85598bbc5c02e7,
0xe9d2ad3c4fad49acefd4ad8570ab7703a3661b70db06e63711bd0dfc71037d1bc0dc06d489744c2269b14d3a,
0xd6cedf955ce3111f0f347bf3d3b3e0f627d3e30f182c29639e2ff17b8bbc5ce2ddd40956cf640ff165a107bac5adb28932d12d3a92148f4cfee2c715f8ac0e0,
0xd6d8c1e61931250c901460d30b988aa35c63b09595ea68628b37aae05d22f117d0c277ea32a198b65067032e,
0x28136ad9221a247ae3ded6aac29639e2ff17b8bbc5ce2d9f3495681fe2ce9dd654499d3a92188eccfee2c715f8ac0e0,
0x27d1b0a58e78bfc5ee2ef1738b67cd255a07daeed0825335f1afcb29595342493249c238b40c8f2485,
0x4fa2d993ed11f2ad5639e2ff17b8bbc5ce2d9f3495681fe2ce9dd654499d3a92148f4cfee2c715f8ac0e0,
0x16be35f9a12471,
0x2d9b43871150ded8469bac8c272b2609b04cd3c58a0e3235fec70d7d50c9181af646922b11c48ba466,
0x2a84caddd39a7822010d089c43c225,
0xb4248cc471,
0x36f942b34d71700e1,
0x3a674447104314188,
0x2a4f451a293134d3ad3c87603a01d6,
0x29aac0e03681a8d9f,
0x6fbe9c4b7ea6faf489b7ba91fcaea2985bd1a632f44991bd0a656f40998bcfa66f4dba6b50cde71b3ad9e6d09175b44b1d591915b534da0,
0x14f17117136d37e3284e4264137,
0xb3fc8ba4536d0de65498a18524861148cda052185f9480a1651ea84d474a1051b2835462a0a3fca81d3fea04,
0x16d1dc91b48b23226115db4ba9b6ce919d5035c8af0594eca569ad41b68542c45b50c914f534da0,
0x5b4da736d12c6134e83e41fe9e9348d334b8a6841140844cf02213360834cc01fd32a96f4c8a5b13189694c325992fe9634bca580fda95d4a3a56529c954,
0xb5adad579e6ce1f7f2cada7,
0x1d39a15d0b381c58c658d07a83fd3d0369a6697107002101ca08706f022c1b208606a020d34e07f4d271bf8ddc6de3671af8d5c69e34719f8cc7ed,
0x145da2f517422469e0878450223,
0x145122911421d569d07403b21d4,
0x1527e26b4f2dab,
0x28894458619a7218b,
0x143821c90de13669b84c8274135,
0x5432889d4d061c304dad,
0x16d4ea6ee9c467c45b6a843595e53171d38e7c72e38f1c1b5958a22da77d3c4dafc5a626f8cadae,
0x5b5379d51627fcfeea044e4281d39bb496d7a77c8a69e2226626f8cadae,
0x5ad4da8e3b6595b52b236d833fdb62a36e3ab6b08ba45622bb6bc898a16c4da84d3c2a10099a835b5ca0a097281d3bea044ee28013b29fb4eb27d53a67f64e8270d39a9c9,
0x53c5c46c4df19426c13209c84d5a70138,
0x3a73b6360716309a9e3be9e81b497107002101c808769b02281c4d3406f02241b208606a020d34e07f4d271bf8ddc6de3671af8d5c69e34719f8cc7ed,
0x14d55b1b0380da06a03835380e2,
0x16da113089adb3e3ca71137dc4be25712531894d4c8a55132a959e3c69fb4fba7cd3da69ee5cdb52222c638efa7a04201fc10e0830450219a68089,
0xf1dc10c089,
0xe9a030cd0d,
0x1cae22e844822710f34f4446226,
0x5b6da9bba7119f116db910d5c9f84bc24e11f08b4b0a4fabe36cc89445422df1e83a5a80d2b8751a761d7]

def chainCode12 : Array Nat :=
#[0xb6d9b74cff22991511137992252861b661844ef861d3b8db84ec86093ac17e4e9a8593a0a134e6a841392a0d4e1a828feca074faa8113f6a00,
0x141f20f4108083043b6dc114d34,
0x5432889d4d061c304db8,
0x5b6c95c4ae9fc52b2a564a9a974fdea634f4a9a13e0a6c4fb29bd3f6a7250029d540996653da8294fca0d540a8415096c86de914d9fed9eba70880434db9,
0xb3ff53774e233aa0c8b6220e3d36e549c21a0e92a043aaa7e0ec29eda76a780eba9d43a8a720e829bc398a6b5261fed492a3952328f5486a40,
0x16d91fa4fd1c76cb2b6d9b76dbecafb6fc8a6dbdda527ed3ec9ef3f9a62d322995e3ef1f1b6a44458c69e9b7807f,
0x2972e3ba0fd076d3303f822810a087,
0x2870e2284d9a6e139,
0x29e2437370825c134,
0x48a6454e22221da72a180c5061f2cfb4acefa7c2ea89e9c101fbf174953b66a566a9695daa52582a92963aa4259aa8e9694d3a5b135496f6e0ac61b8644a2225d3d0aad3506a03901b60e0,
0x74e774f42aac632c6dc107225bc1c096c06da5a41a89664d3a58d3489604d0a57533c9594cda55133094e4caa51d3227ed4c625e530c97f,
0x14d55d3d0aad3506a03901b60e0,
0xb714898dc3e3ca71137dc4be25712531894d4c8a55132a959e3c69fb4fba7cd3da69ed3adc158c371889a444,
0x5b807d9b2c5e78fc07df3eb9f41b8edc467fea6f4d48b9233b4f150645b113e9a514022469d29384421d810d07555021d353f07314f6a4c53c29254eaa46539290d4dea40535a8f4ff6a39,
0xdbcf53d822c10a44d25064231f18d7900617b7f22faeae58b5d89658b07c7e2d5965353a5bd2d4b460b665bb,
0x9ad9b2bc813640e5cd9c39aa9f5ccf89e3a4ad4a05b04639e,
0x4fa27dab2c5e78fc07df3ec1f5cf9ba996db114c8b6464,
0x2dc76e233ff4e1a6a45c916da78a83d34a28044ed3a52708903b02210ea88683a6a810e629f9498a7b524a9e148ca75521a9c9480a6f51ea9ad4727fb,
0x2d7e437b611b84b23099a78b141c646bfd8e08ccd7d50c9175af6456,
0x4fc27e06e61f40faedcd,
0x2b22591b69163a9df6d17073837c1ae0cf06382fc16e0af0538267f2,
0x2dcf22b115ef338126d005fb695a9fc1062eb266da44d39131b44b1d,
0xb6948bada1e42720f904da44d39131b44b1d,
0x3aa1bcf3738fbe7dad503741ba3a706cee57aeb3c89e44721f90dc856d0dc0c8b78bc6d2269db44b1d226114f534da0,
0x2da9591915c8bba70ba7116d50645311036bdb54a1610d284d502a1053f28354f6a0acb329d5406a723fd29bd4cea6c,
0x1d42b6c54decff53911994eb74e53c2a0d4f622053f36a950221a,
0x16d4ac8dba97e06d6374c89989b4f084cdb5c12ec505b2d392a624e1a9a0feca6c4faa9bd3f6a7250029d540996653da8294fca0d540a8415096c86d791588ba466ba70880434daa,
0x16db69c2e9d88b6dc88695035c8af0594eca569ad41d8e1b7a45322df1e83a5a80d2b8751a761d7,
0x16e971d8fb5aa06eab5a8fd0db46db2c8c8aedd667f91748a7c7a6dea93942c1d250987554201d8506b4ed4141d750387514081d04ff8730ff2a4c518a92546ca4651d290d47aa40,
0x1c59e08b914bb8b67e27cfa07d140fb3dc94c7bc59524a8938727681b2a090c73723b1d0c8da74d4621d5575675a5d89d4cb0674b2c51d04b287362ce329cb527252d9b444b768082e09649ac859b2df969cb725b1,
0xe2cd03e7cf253372d654cfe24e11d9a06486,
0x16ebe08b914bb8b67e27f166dd8cb4b764f9b4b949565a2be4740e46f233916d1124e2021a0659324316708ec5a923696cd1885bb5d59705762d642c196fcb145b92c916c4b365a7,
0x36146b5da7cfbe7d7410a0809604ab,
0x16ed9f4697292acb41d6a85a9383a512c126e4ab,
0x5a0492ab4dd12e9f4d6949ca4e8968d5e,
0x6e096fc6ade27d01848847fe5a9bb4ddc6eef23f91c4b4,
0x16811ef1bb8ddd,
0x1b79e2fb045821494a45392064631f18d7900617b7f22faeae58b5d89658b07c7e2d5965353a5bd2d49704b665bb,
0x12d9d8d6d409122d812c12224ab,
0x389fa6ad625010d726889a798b472834b9a8d95068d3579cdcd226ba3a1b154d8874d3509d54d5a6ab3ad1ae0ea66c23a59b28e82dca39b353994e725,
0x2809a20204ea187d3c9a1216ab8d9a67bb75e927c8ab50dbcdbbe7b13d32460c1cdc9cb23781abc4b46ede5adbc25a9b82962d770bb94032ec4bfebab601a310c1a46d30b91d8c3e4823159244c6a49931f2ca4c864a531d12b124e4b0,
0x1c11722ad43704b7e356ed44dd7d51121492b8bf6f1e9dd2204992d41244b664822dd91d8b8246d6b22310b7ebab2dcaec4b62bb92d3162cb38593,
0x1675d65713f5b6d522f1d77cbcba8b377aa12de2b50b792b2e7c04951ec4e4e7a6654352d2307371981838e8632730c9d346406213aa8c54c5baa318518ddad2922a169901246921a18b415a989203a09d0068c73648f8d0d94e3403928cf1a2233847e8cb977058b2c9f10cb1596c45f5804c1ad9730b8c94c3eac23158c4cc6a309b2bd4d0c5166f17d2ae05e22e9,
0x3c91409d432a558a5a62d57313ed9aa5cb77d254d08393aca5950499a8157c8e81c8de46722da2249c6cb340c8f2485,
0xe27eb676fc6f2ea96b92de66893660f5cd963deb4459ee7283e8b2a0fb47373f19d0cfd274d6b59d54fce75a3f01d4cfb074b3e71d059ec7363dd329d254725,
0x4fa27dab2c5e78fc07df3ec1f5cf9ad92,
0x3704b30b569019c93bad7248f787ae68920248f248a24a62fd27293a49c357926e4b449b12c094c4ab,
0x149ca4e92709376af12ac9684b0,
0x2c49403a418d0cd8f,
0x917c8d6b28,
0x2d956e50e195cc37e1c58de47043721bd8db46eaae3,
0x281248a9a84d20c55,
0x2d086ede5af9284b0258a49c95463d493190cc6863a,
0x49684b54941908c7a63e493f0f495c92631512a92484a5,
0x1a4e5d69bd1935d531ec89327a4594b7bdbe0d5e6afa08dad47e93f471db4ec7da3ec92cc95c7d0410207c9544a5,
0x6d44dd7,
0x6e0eb72a852db29c251cacc2022ad6bbee2aaee0b165932d05c191c890928b9670a4c5a929816cca705bb29e9705ac4d6429d96fca6c5b929716c4a485a728a966ca1659228096289f45835b2aec4ff8bab,
0x1d53a3ba868d56476509c8588ea29690a11d0424,
0x47ec3ea1f00f58798b035836ab07c83f31f7e306d49709207580901671ea7065c920cc905e1eaaf2e08dc5e46aa96eeb6c5b91411797aa95be143ca1b6a35bf947ca39aa8afa96f792adf320d9081be852628c142f1816562c51648b3a5a9cb7a43921e5bf6ab5a8085890d2d810a1218424,
0xe316c31973e4b62c8d406abd3a5beef4f75cbad9ad2df46a940a630d0278c2d570e586ccae61b60e2f55a377,
0x3aaf405233189ec4262b3124d466903563154d706a1df91b28d6c6cd36035a0d906cb,
0x2ce3b8253cd22ed126bc9eb8f807bd67c33ded44de8,
0x3ab4a7fe9278c7681cbb65d4c3dab31a31857564343306e5d0680c03d588cf0bffab040322f91f430917c5d5d77c313182962d762bc45610c41a365962c1af20654ac1c631629796326b5196506645b7d4e8ce0b7a5a919716cd1f9c53e2971478a05b9,
0xd24cb035bcd5ab3bef5550ca9564d3191979cbbd56f930dd9e4bb449a0090a248164d21059c2c516a4b245b32cd96ecb4e5c12d8b590b725bf,
0x25a9cb7a44d2285bf6af16e49685b16f0969894c910,
0xa455bf2d5a48bb3bef5550cd5cb5e6a55934245524f5694ffd24f18cb02bb7a4516335718c6da5b7eb56e91d6fc125317fab62c523eac0260d30a9882ba3976af15c9868cab81a18ba46802f119e0be866e3091988c4c654ac2,
0x16fca45ea477aab30eae5af35c9d5a53ff493c636fc37a11fecf72c19ef176291d5d5a2fac0260d30a9882ba3976af15c9868cab81a18ba46802f119e0be866e3091988c4c654ac2,
0x16fca45d9df7aaa866ae5af352ac9a37f50338c8cbce5deab6490b853402ebcb2abf21f3494c81f,
0x522adf948bb3bef5550cd5cb5e6a559346fe37f92558c8cbce5deab7c98e4bb449a008ff248960c906bb123aaeac8d88c4,
0x522adf9bcda3419d4cef3da33759e87c267233e99f2d7967e1f54f807dea8837ff2aa7ae3ded6ab2d27ce67b1eeb56edf8,
0x1d5d9ebf1935c940cf249ab2dc823f37cb2f4909a496aeab5d79b48e9eb8e3c7a43951e69952cdd39ca00118a74523694796ca74f23d14a89f475724514d0a0ad0224a144093851b59514a094c53247824d8a725253a114c0e9a5383aa94f4eb4d623a994ece965363a014b8e6e523654145ce5050d38d9ffce22c90,
0x69f8c0aa7dd7311fc9245fe98a980863530718f8c2c64330f98ecc50632,
0x75767afc64d725033c926acb7208fcdf2d57a02b166490700922490a49423d12708dab2a400129b578e023d21eb91ba907498dc30d6e6866281b08d22c563653154d466a13561aa8d6a6b33601afb698d68,
0x755e8dd483a4cae186c13433140d9469162b3154d466a13561aa8d706b635f9af7698d68,
0x50134fc60553ecc4248531691e8c6e46d3202001a0babc7021eb8f488fe4932ff4c68c0431f1838c8661631d987cc6262b,
0x1701eaecf5f8c9ae4a067924dc86f965e9213492d5d56b9015658b85584cfbe4b441092c1bb64ab2561f4126e81f3a71294eaeb296811264920e05bcda474f5c71e3d21ca8f34ca966e9ce50008f24629d14a3c5335b29d30a544fa3aa94c4a0a75a29c9440ea651b3a514a0e8652f39b94e195053d3943588e3653b38894d992052d3ff9498a1a517,
0xa0672f5492d5d1c78e55416a78a4e11e875429b9d68a7a7526b11d34a7674329a9cdca60ca82931ca0a2e71b2869c44ffec90,
0x16816af5bd474a,
0x361b40ce5e9213492d5d202501891d3d21c78f3472a66eb2a518a7395b29d149f474f2829d5ca2152070392c1c10743a211ca2deb4c2a54d2b6a1a8f829d35791ec4b4,
0x125ab579abe823259b5a90447e8,
0x1258b82895c8213f16a8791c4b4,
0x1236b8248f4485,
0x2809a7e302a9f6e0ca6f1e68f4880cdf818857fabf7316b010bfe637307300cc80616306b414c3e6153159878c6a62931f18c8c8663b,
0xa06755fabb4051ebe9087c0cbe65ef57cdf23f2b7a1b9196e701b818fb5aa0410207c956e0b2551296f344907069eb920e91762412158a047a62b11b4d468dd3563108d706863611a44d95588c9b9b16ebe4b0,
0x350d47c50d1abc8f629a92d11e84b0,
0x9e9cf647a4,
0x501c80f4082045a98346c46b480611ab319e6ac866f974d58eac06082f818a0c055843111952b04664326,
0x361b2829442a41ab4ae6352757f63dcc0348101cd4c1840d1b11ae1131457c72fe313465ab08a0232a28765fb2fa5232922344a2a33c2858cdd19a331,
0xd36922a618b0cb5e4c4352ba846608f4ce10ad6b53d20ecdd1cab1210008c562814796cac5629513e8d465342829ab0a206b828d9b08a506caa12b84b126919c6623e97ee8cbc65e5fb69a8dbba55622d07825c12660473781d1c98d995c836c1c20dc46fa377,
0x3619700566b18ed79ae6384da968fe1982ff4650c04ab9da072ed5e2d598d1b564343cba0d0356233cd580ce06082f81808c474a832f6830bdc5dc2e616f8b6555da5dcab655319a08a,
0xeaedc009154093850f5ee0e3da9f04f7e7bccbe33df2f67d1d5f660cfc6dc86e59fa59fd55b23d726316cb2a680124090a486bcd91dcf5c46c3d22000f34cdd,
0x3619675d98ab2b5e3aae11f2b5d660c645ea48f5aa1e4c62db308cdd40023151bc51e2362d94a0852a23b93e8a205342431404a3649528714a0938517299239702dac028a94e0a4853d2973588a6c53b,
0x5c0159ac63b855254e16a50a3f86606215fe8ca0c5ac0431b9838c80616682da072ed5e2d598d1b564343cba0d0356233cd580ce06082f81808c474a832f6830bdc5dc2e616f8b6555da5dcab655319a08a,
0x1407203d0208116a60d1b11bab319e6ac8671974d58eac06082f81808c474a832f6830bdc5dc2e616f8b6555da5dcab655319a08a,
0x3ac2a49e0875836cf47e2334b2650d2ce145cb525262d994c0b765382e094f5ac8d622df94ecb725362d894b8b4e5242cd9454b2450b2c51404b064fa5d8ad957567fc,
0x5ada24d12beb1514c8a9d618951a7824ae24088150966d53629a2eb27f852e5e953a0994c525a95adc9aacc2e992f580e4]

def chainCode13 : Array Nat :=
#[0x514c8a9d618883880227,
0x2d6d126b86911bac844734e83b01d50e9293f58fa8551929bed9ca72b8129d6e02a78b8029eed9aa7eaa5aa06a94a84bac5a95adc9aa70d89844b024acc2e992f580e4,
0xa23759088e0e934e83aa1d8,
0xb5b5c39a6069c862830e18450ce27b3b3756abddd56af5754abce082af18baabbdb36aed54babad529508a4caa4b86d49f548130d51ed4ad6e4d538744ae24ecc2e992f580e4,
0x2a19439a1d712a17e69c8614314187,
0x50c194f099b4dc26c139,
0xa16b84c12e69b84d0272136,
0x154a2a644b626554fdeb75959e0d2f895c49a24e70f890d42ca8f509a106e98a104d4b4d541a0e4505038140e0db50203514009a74fda6913ec9a14f7a678fe699b4c5a661322995,
0x1542707b58821ae21087844e225,
0x2a984f0a7890b49df54a277049a9d912e275aea763ab2f5972cb765ad41293149ee23132aa7ef5bacacf0697c4ae88dd6422303a4d3a0e607603a01d6,
0xd974fee9c35161fd9465acb4fda8e9400a3d5026a0ec70d1350c8bc45d2879c45061319e18a,
0xaae05d22ea43ce2285c0d39559862b2a018769a86101c8a1907028581b4a134d5284134ea0d4d22829342a074cf2811336a004cc27ed32a9f64c8a7bd3167f3,
0x50b7a5b09934dc26e139,
0x549e88dd6422303a4d3a0e607603a01d6,
0x44b826554fdeb452025714e098454ea9e14c09c4518281,
0xaa1383dac310d088044821e113888da7a226,
0x1178b899c409e2e3cb895388ab94df2acd36f9503f934d530a0e44c603813220da4caa6a93309a74cda69133c9a1,
0xe22b59818a,
0x1ca8559c1c8d35,
0x5c562fa17db5c45dea84b36eb3aeb369e52e281ef4b58b4ca6b371796a571026a9c5b88f173a1e5c58184,
0x5c5c2f3689a93f58fa85b63a9bcff36ce53966314eb98b53c66294f798953f5ec15037af5425eb9ae370317d62f05e56a571026a9c5b88f173a1e5c58184,
0xd3a865031e1890c185f9ab440657329275aed5fe5d9a98346c46b860c51b4ed55a33d197ab828f141318c52a2885a8ca6851bd5414a0b7b42570cb8bc608310d2a0cb867033c4802344b505252d994c0b765382e094f5ac8d622df94ecb725362d894b8b4c5232ce145cb2850e2c51404b064fa5d8ad957567fc,
0x55739d94fad5ecfed57a4e1d5e53935784e6d5dd3a15764e9d5d53acd2ad2c0be9a589dc178a77c5d49e2170217f29e12e69b84d0272136,
0x8b805c285fca78b653c2d3755704e505b95609b25c5a6613404504b810e9df042a7700fe9d94b7a7592d89d34b4a7412cc9cd4b1a7252c09c44aea6f92b29b84aa26c529a7ee,
0xd8eacbd65cb2dd96b504d2a5260be9a582f1,
0x2a1943c38b02fc185,
0x1718e271c68ab91750b9c5e42fa17db4a85dea8169629f9498a7b524a9e148ca75521a9c9480a6f51ea9ad4727fb,
0x2ab9718e271c68e35cba38cd0bf94f4e82785a6e9d309ca75826c9d909a277025c9df,
0x5c6cab3e15604d55cd35416e5581c8971699f0a410e08503fa5bd2d89694b3258d2c095d4aca55129c9473f6a6a41b697906a25fd34e9864d226313429914cf2655336998,
0x2ab3e15211ee90aae4d48369a6ba5dc0a83932a8d3307082281b208806a020d34e07f4d271bf8ddc6de3671af8d5c69e34719f8cc7ed,
0x5157a5510f34f044a227,
0x549fc21e0f874b69e1d8,
0x2e3817d0bed1548abc45b8e443595e53171d38e7c72e38f1c1c7558a177a8653bed231700b9f84fa630c134e431018a,
0x2e3855c8ba45d5c271706049a72d230c5277c3109dc0c127642fc9d650b274d4269d0508273541a9c9505270d40e7f650227d54009fb,
0x171e38e05e22f271d65754589ff3fba811390a074e6ed254329df6918b805cfc27d31f104314188,
0x4b8363c481a41068cd4c,
0xb497310a63501a97140e7f5505265388ea104cda84d33da6b6b62690495acfcc6e992f580e4,
0x3760ba626a6f580e4,
0x75847fc13beb40a2f4ada86a016868d45402509c582803d2f2009c3c5232920ad153c801c14145455a2762858a1704facacf009c953a25f12a390151f4e2e1de04b59818a,
0x1e1de04b59818a,
0x1d6114e28c558d70f2a784e22606b6aa644ac25c1332a7c4ea281402201705280315da0085685232922007050e4028a8ab6d08e4212558744dc27d1468a7719d4eb285ad94a024fa,
0x6a2b436a6c946e894538a3814e4a7b466402358500b829a2da00c576536720d231004d6d70f0ad15338d013889704cca9fbd68a04522e43a9c943b04e50114e0a309f42985b28a9d18c2ad,
0x2a4fd64223111cd3a0e607603a61d5,
0x758a8a5454eb0d506d3ce24088443595ebacf227911c87e437216e06e1faa3a789c429a74d539175a2243cc75d336a00e0,
0x225712c39172bb6cecc6662f315989d66b87ea8e24a4f1388759e9aacc75d336a00e0,
0x5a7c29a1538a3853028314609cc50226b138898d53ce46132391c4b4e2242d2785c43c794e1a710fec9be4faa6dd3f67f2500261540898c503a645414995e23a841336a134cf69adc3e9a4126a69d52a9aacc75d336a00e0,
0x2e0b70794bca608f229312a8a2e4a5286aca51ca499,
0x2d3e720eb08a70e4429e9494a4d426400945d00b4342869439a8a80429ae09ca022c1401b9209f42bb156ad945688c7,
0x29aabb0211108a0d406d34d71700e1,
0xa86712f895d31f104314188,
0x112bb8a44c4e2312a59b759d759b4f297140f7a5ac5a65330ea16b7feb4951ee4c125090f31ee27,
0x2e4d7146b1f50b6c75379fe6d9ca72cc629d7316a78cc529ef312a7ebd82a06f5ee23bd70986e06258726551dc4824a4d3b92f5a6e27,
0x8935c49a65b28aa3c266e4b713a69c25c9a44efa6853b899e4eca66d3ac9984e9a6553a09914e6a6313929854e21fc937c9b7,
0x2e4e727893dc9824eda56a7f0418bac99eb4b5a6e27,
0x53c5651d2e04bad8a13209c84d5a70138,
0xa93d11a88f44622383a5a80d2b8751a761d7,
0xb5b049f89ececdd5aaf7755abd5d52af3820abc62eaaef6cdabb552eaeb54a7152932eb09a74d53945ca4e29127090f31d74d06a559f5380e2,
0x74cae51547a77d08374d4ee5d1d3b20e44eb34d93a60e24e8037939a0d94e483513889a74df269136e9a13f9267930a99b4c62661322995,
0x2e5372a0936c7565eb2e596ecb5a827152931c52e52,
0x5cab724728b94dca824d714895dc5426254089514fc24a53d890d4f0a8f53aa106e9aa72ba3a9bc1c8a6c69b29a01c4a6306f29701b27f506a265134e9984d2266d34299e,
0x17283584a7a537729b95049ae55b923945cace52d63ea15464a6f516a9c944ca753fa29e1320a7b4caa9f9330a814cdb8a933c2614d0896134824ad67a6ab31d74d06a559f5380e2,
0x29aabb0210d08a0d4bd603641ca0de,
0x5509c1e454a29c434220e200878450223,
0x1d42db1d4de7f9b6729cb318a75cc5a9e3314a7bcc4a9faf60a81cc335c2a8f6a572c2a3dcb226112c092848765142e217825d6c569b84c8274135,
0x549fac944622383a4d3ad4007403b21d4,
0x5cb57e072db8a44aee591312a044a957dae3eb3aeb369e52e281ef4b58b4ca6b35ae15471255a95cb199042e217825d6c569b84c8274135,
0x551ea9072c2a2934e828414a0a90589a4caa633534208b4cf02193360834cc01fd32a96f4c8a5b13189694c325992fe9634bca580fda95d4a3a56529c954,
0x172e397552a24d12735c0486a16b28a1710bca13ca9b4dd42013a50684d541413250384b94089df50027713f69d94faa758fec9d34e1a7413929cd,
0x2e5729e6b50a6ee5e,
0x169f3907585685141d4b9c9452f2982008a4a526400d4e4a1d827bb12322ec3829d6ae782f2ee5f,
0x2a9572a3974a78d61,
0x5530a9954aaa3dcc2537aceb92dc989a750b26914269a1508267941a99b505266140e995502264540098b4fd9fcd3ec9ef,
0x683b4bba6cd13ca60e44,
0x2e6272fd2344b8266,
0x89584cc25c,
0xde754589ff3fba811390a074e6ed25c3e9df126a789528e21,
0x2e65723b99946dc75722896c4ca8a5454eb0d506d3ce24088443566dd67298ad3ca074e66d25c3e9df126a789528e21,
0x1733aa61532e1f54a28590b4a134f0a841c42a0d4efa8293b8a074eca8113aca004e9a7ed3a09f54e69fd93929c3,
0x5cc852f29c518ab1ae68,
0xd7933054da48a986101862171818af69daab69f233d197ab828f141318c52a2885a8ca6851bd5414a0b7b425720d95b325991d6b5ec4b4d69c7300a91cc7686c138a7052028513aaa7dcd2525,
0x94c2b9bad76b68981532e65,
0x5a0b5d1af2d4d1c22628,
0xd6f9bda6aa,
0xded9cd4e00a0edcd6ec9827bdab1091964fa624afdc508b656282ff8520c566020a70d4660e3579858d74622362666305badbcca6b6ac79ad6bd8eb64b4e8c6b19eb61cda8c946f0a9855a2b446535170542bb,
0x6ce56d2ae4ded9c01735d6feb79892bfe62830118ac60e3519858d5e62235d18b4d8956cd6eeb6f329adac0deb61cda92ae47e4d9bb27ba4851eb8f347a4,
0xd4ad8937b7ad5d9cada55c9bdb6b6f329adac0deb61cda92ae47e4d9bb27ba4851eb8f347a4,
0x352b624dedeb57672b695725c2f992e21eb61cda92ae47e4d9bb27ba4851eb8f347a4,
0x1c1857252549083de1e699ee7a43e89eb8fb47ba3f1b3d8fd27ce6b59f60fce7e0,
0xd9cb0635b2bdb5872e6ad4ed70b56922ed7923d9f008e4cf8c6891e5cdf4e1287236ca02c4227d31256cb7b7ad5b9c349561fd6eafdd17e583d5ab9c792d993bd439cad07ae0d570e5c6ccae51b60e1f55a377,
0xdea0d54e6d35b3655a9fc81ae5eb8073781d1c98d995c836c1c20dc46fa377,
0x37b6b393802e6a51c28de0c6b64e73ccced3b32c8cb141e651a7f7b262160b189376362816f4b76c562e09a8dac86af2df9ae8b726c42d8da735b0e746add7d890e7b13df91edce0cf823911e5be4471,
0x1139aa7f30546b13bdee1cebae229294c9cd6539,
0x1cc151aece4e17b9aaa7dcec28269f0a39a7ebf714d31097fcd41624b0119bac5030733918ac6163d31a8cc447b535798b4f846ba31bb3e4d886403eab9b0fbc61f310245daf26153e018359f0c033e997fcfb88fab68b9c2f4d832288577dcd652528e146ca1c8c42809e691807a43431eb8d227bd62ab3dcd427d17369f692547e33dd1fa59ecd6b3e71f9cfb07e0,
0x2e00a0ee0c8a21672b9a9472c0050ed71a36ca0399ac69232d1807a6c1a31257ee6863da9f018a0bfe3489f099f0c5660231570666a33071a86c2c6af30b1f78fca6ba3111b133306153d71834f7ac0367b97fcfa28fa3ed39b4fc692a3f49ee9ad6cf63f39f38fc07d8,
0xeb92b2b5e3465a378500cdd146339053a7a61531ec71a67bc15133dc5307d13ff9f68a1a7e328b9fa51e2d6b3e69f9cfb07e0,
0xeb93337ae3ccd6b98f5c7bc3dd33dd9ec7d13e71f6b5cad6b]

def chainCode14 : Array Nat :=
#[0x450b61cc1939aabece7a7209ff9cf2290,
0xeabcffc8c0d743140d22c5662a9a8cd42e6d,
0x6ce4e004095985cf8e41d71b9eb5ce819c1a1eb8f807bd67c33ded44de8,
0x5cf0e00b6a59cacd4917cccd552974bfe5fba32dc82501d7194691bbae728c0a40f4ce102859ed4f807ffc6a1f099f0c9014e325ce22c9e38f1c6f0662a66521ca8e51616156b2a9952ca83ef1f951e28e76571cf0e747d06581d18e887423ed1d470307e3c0b9fa5a0475a6b59d4cfce74b3f01d00fb07373e6a0659ee7bc,
0xdfb330546bb3959ab064510aefb9e0a4baa7402d4e9a8b4274020b05007a5e401387b875ae973db9f8f68e7d3e123e99f2bfd3eab010fbd5ffc1760b57ee8cb720eb8dcf5ae740cb5e4f487c03d733e0f7a7d367b9f71bd07e5,
0x51b68c1285ad94a024fa,
0x148aa0291f5631ab9b525c00e6aa53188981e624316b050c5f939736187eb614f3ad751af6a35dfbd6a001ce6cdd28e14619c85256bc94c0f8053867c14f4fa74263ee54e8fcb427d6baa7b1aa2917400a3053a2a6c69a3c45447d014c1f691c87e33de1fa59eed6b3e69f9cfb07e0,
0xe672c067b4a95d421014d4ed70f2598917b7adf3a06a728dbba55622d07ae0d570e5c6ccae51b60e1f55a377,
0x1af239fece6e82b67e672a57508a7cd1aefd8e6eaefdeb5cd566a6210a418937b77369a873c69052c9f10cb14583403692ac3fadd5fba2ff5a051cd751495001ac03ff94e053853db028abaa742a2a138a60a5a28c70f0a0553c271,
0x96531325a62d3a318b362ad2c90a9918629c,
0x73395e473fd9ce9f346bbf639babbf7ad73559a9d056cf741a36ebf1aea292a003581aeb27d14f56cb836d6baa7b1aa2917421628b0680645faff57eec042ff98398066163069888c2a62d31018ddcd8640,
0x9458a4651c29294c0a5c53829b14f4a76d62,
0x1d53a016a74d45a13a0105828032968aed0042b4,
0xd9cacc3b5170053e36a4e17b351411d0b6aa28e5801000e7346db374c42c4267218b4f4c6373d89900f80e6c67c187cfa66163ee1838fcac046e42ff48f2e70,
0x6a57508af239fece6e6a70059a9d11adfd6f31257fcc506023158c1c6a3aa2587f5bb997736e654d425942cfb154b385ab34896a4b6a6862d996f520bc53e2971478a05b9,
0x1da8b8029f1b52bdb39aae6b508744a45f333b4ebd9a32f32a5042ca6b6b5b8c48bdbb9d0d439e3d76a374a1a517,
0x399cb393a29255500acad78f6a3423da95edaf5a8dbafc6ba8a4a800285ba02954cdd280962ca70ce427d1658a7a7a65b2967e84c7b12d5d4e8f785b5a13b3dcb7a52d3e8b878fb4a9e3f189c4fd22816b58a44fcee843f01628fb05833e6a2fd1e227c1568a3454c29d,
0x3aeed725a8a847b52a7e574d00da4ac1723fcc2ace3306b5e58067bc2ffb3dd7ee7d145f9f696ca7e327d1fa4a02d6b2871f9ca39aea3f0149500050b3ec3a1cffe7cd14e23c454c2ad,
0x170bb9aa88892aa34d656a2f93467239c4f4c7b1,
0x5cff44e48ab801cd57ec7373a29254ceaacad272f5ae8b1483a30b06c42bdb5b3f3258992d35a71d1acdd400146dcc6525,
0x170bb9aa888e8a49551a6b2b517c9a37cb6a2e00a7c6d48a08e8e484338ecc0e723de33759ee8003e8b72eeca46d2361494a1a47623a94c11ca486241b83c9224af24cb76d652d08,
0xd9c9c2ee7fa273a2abec7b43e09eff2f997bd5f5b45d1e8dea2fb9bcf4c7b1,
0x1b395b4abc95f63d89efdce58d65df33dcfa6bc4d7796873065ad3f1b721b965b73f491e59fd55b23b5c2890d75ec53207dbb3c973d23400f34491485120890659547f91d4b3ebb82365ee91897665d5e0dd7625a92c196ccb15c53e2971478a05b9,
0xea88fa370bcbce5deab6490b853402ebcb2abf21f3494c81f,
0x1232b4248d0dec23991f491449440ce2ff2f5493d3ba44126c4992d61d189205b73a8921490c8ff48e91d9770c9e236aefd9488c44722f11954bab6481684e76bb164c16a8e8858338f16d4e9e58c39516f4eae596654b408b3e7396fd9d08b3874d2c99d5501075a3889d4ce3674b3941d01950737,
0x27da6edd96391c4b4,
0xea8791c4b4,
0x140ce5ea92648524323fd23a4765dc32788dabbf65223111c8bc46552ead9205a139daec59305ad3a3960ce3c5b73a89630e54596654967ce725ab3a296d4e9e5bd3abb821bf67432ce1cdcb26ca84041ca0e2271b,
0x754446568491a1bd847323e9228928819c5fba4dd2996b74b1240932b29e4a382c9548203ecd5a9d2ad6b2581f9d0427df,
0x1c181f02b3f6d174952e4f7a81974b9e68f487ae48b9214920499594b421d2996be4a382c9548203ecd5a9d2ad6b2581f9d0427df,
0x5188e41,
0xb9aabc8e00a0edcd69d8e91a843a61af27b17081884f3561fda76aada7c8cbd5c141318c510da5ba66cad992c4c969ad389056245eddce86a1cf1ebb51ba50d28db98ca2e526,
0x1bdb6679000d417006b6f329adab1e6b5af625a62d3b980b36592,
0xba6ac7f685141d4bb3394f9b438a0af715207482004a1a50ec13dd891928c8463a32b053ad5cf05e5dcbe52fa86d4e8a6ae48,
0x35e4b39ead5d3563fb428a0f30568714139baa40e90400964f323ad6bd8da70b14e9ca37db5454f836a466d4eaa4a9ea7689c5d00254140897c518a9d14c89b851027d,
0x6c37598a96e29e918e43,
0x6a56d4ed70d422b7ce743550e074e9ae0d570e5c6ccae51b60e1f55a377,
0xe6729f399eb43b5071af7b8a903a41002e6ab350a0ea5ce9bd255ed11fe58374ea021214c97656b27d963aba74f54e704faf0bde1ca8e36ca93946a18e867573a6deee9ea8eda16a3bd1d674a6a2a3a4583ad5cf05e5dcbe52fa86d4e8a6ae48,
0x1af259cf33c8006a0e35dcdc51bb395872e6a5047505682bff99847f9854f685833069f08b18c0367c9658bfe7d52cfa3e8fbc5ab2c516d4b285bdb2ab7ecb66b2a2ddb400b83adc4853a7989049c28bb141a0650d62b236cd46c423579a18d746913625621cdad5b4951220f7e48667c11d9be446d,
0x399e7355791c01735b39ba875be8ded6f63617fc6ba6283010d88c563071a8ea8999847f9854b0660d2c6300cb2c5ff2cfa3e8b5658a73696d4b286a1c1bb154b526912d99a18b769052e09649ac859b2df969cb725b1,
0xba6ac7f8d740039a9c0166a720a32d1bd5a0affe660c2ae7d306a3e98065ff,
0xd791d47673ccf39a9c01735d6fa37b5bd8d85ff1ae98a0c043623158c1c6a3aa2666305badb736e650d437b262ae0b0d2376334316f4b769052e09649ac859b2df969cb725b1,
0x1d511218fa2dcb74a11b094c475595120da00491,
0xd871d48504b393a8dd44ce3ad953e733d6876a0e35ef7152074823c1c2ed5a6bc9f02b3f76723b6a8891448624aba96973ab724e1241654499724e2d49584a5,
0xd81922ac0a607986182862460b50c9c00e6a751d139d48ea6ccce331d36bf7,
0x280074a65adc924ab25623c894a52f59494e093253d472b588a1a53b28b94d8a4c52d,
0xa000a37af13e41ef8f854223e9eaf9be47e5236b7208ec479241121492399f75469dd1e04997432394a2e50d,
0x946da0a525a64945ca7050d29ea33684c33146cd4e866ed4ca13a35c68c8d52968d0d1a634019e0cf501a3353150cb8c6a32531f2b0aabe313af28c20c62d20,
0xd7d8f687bf,
0xd6c31937bd3d8b85b1b27d367b9f70fa34c53ed3a51b964793f1b3f890a7e923b35ac9047e72489f81a007d85951f3494c81f,
0xed511b75f8acc34fc504e4128be36f1b5838a7209d706d48cda9d54953d4ed138d50050356d148dcbc4dc8c513e8a9851a29d,
0x35b0d793ab50008dd66ed6b4f807a467c1eb8fa67bdc0f71832d27ce67b1eeb56ede8,
0x13ded6ab2d27ce67b1eeb56ede8,
0x1daa35050008c514d146d6ca28e29413e8504532280b904a7250e28be36edab836a4634969a65247111454ffe50b,
0x1ad85cdb5e4eaea5e6311d60cddd7357273408134839aa8d0c6b63479b018a86c83501b38d52d6835a1b30d7c6c6,
0x3af3b41f16b0286b3d3160e920ad91,
0xe0c2927af37595ef5d587b1c6b39c99ee7d35df37b75debc4355e60cb426a03f1babdb965ad62a1fa4f5ccfe2db9a3dad67a423b1a18fce79a4829f811fe5953ec2ee0b3e7cd2c596ad03e5932daba94b385bd46216a57565b35d896ecb065c12c53590b245bf2cd96e4b4e5b1,
0x1a49d6f2888ce4a839ec6a55af1d7a5b45be446568491a1bd847323e922b3417ab4953ab1ce47bc47f962d9ee5832cb372cb1459f67f1650b564762ce16d490c5a92de9254b66dfb2ddaca8b8249c6b22428b7e5922dc966cb625a7,
0x2eb1759da20505830d7ad1c68ab9a0bd5ba6689ceb47493a5d9ee7bc,
0xbac76a8cdd759da211b6282afc5661d6a8dd720945f1b78dac1c53904eb605b5494b76a624354f09284e2254140897c522a9d14e89b851a27d,
0x69278d7720d9cf6a9520d7b52a6f7ce9e400d2a8b2b4d72cf94f454e5aba1316d6a745bda13d2336a755254f53b44e250b7405638b1625f27d164ed5659c13716a44fa5b314696ec5325c1144b5904f45bf45f96e4b065b12c5169cb2459b,
0x1c6be36edaa2a7c1b14b76a624354f388849427114d895053225f1442a744fa26e,
0x68c38a729a94e9ac2e0f6ad925717e800d7c1f073459a1b516bdece6d41b8714b553ee1e47909d553c4ab138b420502b291461264530491153920f1a64754630a8c8d85aa14ab72cb6a28867b96f44f87bc45f9ec4b067a62c6338cb2c908e3f37ecb2859c,
0x2d5b24420035f07c1cd1668490c495c5fda8b5ef673707bae4a4a8f075292999ee4ab3de1ec6ed1af9488962cb065b42cb1628b7a59f2ca16adbf659c,
0x6b61b54758d24dd6cd414000a68a3628e2940a08a64e4129cd9cdd6ec427596bf35f7833754d8589107de3f2e68490c49575c54e4a1c7ff47294049384fa5952d95d74530292a3c1d4b620bb46be4b165832cb1628b3e594cd216d5bf65bd,
0x1ccfa0035f07c1cd16686d45af75dfd458a5e53047914951e0ea525333dc9567bc7059ec49547a6252b38d65290824c962d2145962c9decae0cdfb,
0xe67f5f07c1cd16686d45af75dfd459d4a4a667b92ac9587bc2529ec56527a624cb38d2149084889654b165b4cd296f7348dfb,
0x1a2251a4fa7af1d7a5b4490a800cd0920892399fd7bd9cef82d4128cd661d52504a633af0a70e0f29ee0d9d7a81f4781f40a4a7dab8714b4fc6a9f70f1fa44eaa9e6b58a004e27e714609f0fc02883ec0a64f9a2a767be34cf788c61519ec4b542953d316d5186ce32de965521059f2c5b7ecb2659c,
0xd24ece6ebb4682000ffb5b05b95cda978eb23486bf18aa487d7d9a870666adb0b1ae0fbd4c536137c88f26ca23692148ec482248e67dd7c51b287a395b3449967baca4f78d083d8ba50f4c7d0671a07d210ebd252b7b4b16e0b35596589546a02cfa4458a85ab2da1a3cb7a6866fda414b38593,
0x1b79a33353cd484030c29a202fc30bebf4c539a630f65446306151a1ab0d0163401948cf0662337,
0x689cea775da341d7eec02c1db5ad0e8dbb03e69c51e8cc5dc9ff6b6152bb0c664b323ad62d85be0b4d633482b122ebae744953aaf5f7833754d858a087dea62adb5be44795b291b490a8c3bb0a3235fe4766a2920858249115dbaf0568538707d391d7a2a7a1323c053153a2928a3684e52d13e38784e2a9e,
0xe36edaa2a7c1b6b5ef86a9e12189c449427c12a0a344be29954e8a244dc27a,
0x6dad687cd3baed1a14933feba9ece6ebfd7b581dd805837611632a725045b696596ca59f460d275d825bd,
0xbaeeb6cd47a225b59d4e8004681478c4652a31794d0c72ec33fe22f96ca5ff5b6b00ca0860f2881864a3662129418b4a6463729c9901d52d0567c3aadd64c4276034435fc80fb78b4832ea30b30f654462e6151a1ab0d0163401948cf0662337,
0x4a36d3f46d8a08a1a27728be36e9556d8b54eb5ef86a9e12189d849428012a0a444be29d54e8a344e427c,
0x34f0c64d481d8ac427595ef4f638d9a38b3def887d13f291d8fb4ea53f1a07cfd27cd6b59f60fce7e0,
0x1ad83b128bf5b275d9ff6dac7fcbb4d366f7eec64626b9ab939a0409a375d64c42,
0x3830d7e121cf638d623db3de8e24723e8dc3f3064793f1babdb96e943f49eb99fcd6b3d211d8fce79a2435b40f9a81f2532ca9a0049124137e91fe583,
0x1c183b21d64c4246eebd68e3455757ba48f5ccf73d21ef0f34e97,
0xb421d2996be4a382c9548203ecd5a9d2ad6b2581f9d0427df,
0x69275bcb0411b698a47623d3a4890ccf7248667dd9579a24d206491a7bc2411ec9a248ff485160cb2a58ccd2e692902dfb,
0x91948dad0923b11c090c479,
0x1c6de36b0714e413ad81450153ad800a74a5a28d70f09f153c271,
0x34935dfd45b56b9922ce1648b5259b2d9969cb765b12e096e5ac85bf,
0xdb59d76ec466ebb1e89cec9ac7aee70607fdb9b3acad108db466581dd979a8be2bb36a72504a632305ce86a162a9a41890905767160d1feec0,
0x175dd6c1d8945fad93b1e89cec9767def4f638d9a38b3def887d13f291d8fb4ea53f1a07cfd27cd6b59f60fce7e0,
0xdf06b60ed0d793aecffb73666eeb9ab939a0409a41dd64c486211a41a7e8db4663154a1e6a128db9d0a508c12992d94a72b6d7669410a2e50d,
0x4a3629ad7b1435d84517,
0x1ad83b435e4ebb3fedf05da2d41cd4dda704ced2d80bac8a2fafc286921cf638d6472b3ded44d9a,
0xd6c19c75b2a6f6b9ab939a0409a375d64c42,
0xbb52b60ce3ad93375d8b8d2c1a3ac8f8081367c1ebad44eaf,
0x1a7863275f84873d8e3588f8cf7a38ebbeece47a6cd372dd2848547291b0a1a47728b9209d0c491478340094cb2a,
0x36d6753b3a9d76d47adb3b42c327a676a1479da652a3fe22f8a68b652ffadb58065043079440c3251b31214a0c5e53231c94e5daa8d0ae63b59d64c4276034435fc80fb78b4832ea30b30f654462e6151a1ab0d0163401948cf0662337,
0x1aa6a2fac63482a84d0f6d1596428d8a6b5ecd1028689f8c2e51713a187ef7c62b400d2a8c6b4d731f14f454e643a1318eea74632a1398a4a5a61ebe198544868ce1250a604a828d12f89f153a272,
0x38d7be0bb5eac1659b563a9cff8e415b2ec0d17cb6d5fb8bf17fa5ff2823011806510605983ca36c1030c94a0c4662129918bcc5a53931c98de936ed86213ac923060d30bebf4c539a630f6794c2b9ab405e6ab3c83381828cbb604ac2,
0x16828bf1018d4b30bebf4c539a630f6794c2b9ab405e6ab3c83381828cbb604ac2]

def chainCode15 : Array Nat :=
#[0xebcdd648136f6bb38d569053501a198a868f,
0x3af376bbac92308136a76b8792d8b23501aaf4e9ae0d570e5c6ccae51b60e1f55a377,
0xdab36097c1ab00c8100c3165fe8c198098be76d56597ee7fd45fadb16ca50427d1440a0251b2875e6284aeb8,
0x5a82ed9cd6bb5eac1659b563a9d882eb248c6c11db8edd2c1bb6d1fceb05feec0d808bf730717fcc32c033109836abaeda,
0x1ab0607da20eda,
0x2ede6213505d5aeb7,
0x2ad856ca13109a84e427ab4da6a832419a0d106a0e4699f0a41b40874d5021134e9724d271bf8ddc6de3671af8d5c69e34719f8cc7ed,
0x513089944d0755a741d8,
0xa1f90fe880440861359818a,
0x1d53daa5c3c52d,
0x1d32a16951e9e1420a11735ce214d4b4d53be0e44ee03813b20db4eb03513a69a74e8269139a9a14e4a67938899b4df266136e9953f9264530a98c,
0xb91ddca24d127387f695a9fc1062eb2676a5710a6a848798e422e6bb6a00e0,
0x5c8cee6,
0x1a86d4e8a6aee7,
0x2e5a12ba8f5cb6a40526290d492a46,
0x53c569909904d826a13a,
0x282941620a9b10d33,
0xb97449a24e43a21dd0ea24312234e50b685e42e34ddb0aeeb4c5aa2932223c4cab9613309a74cda69133c9a1,
0xb975dd8e5a774a8f758aa4072ca90d502a4653f29254f6a4c53c396d4ea254aaaeb394c569e503a733692d704ef892848765142f2171a6eeea,
0x3a8471555584c2e5250b095dad824d,
0x895c4b0e521252930486a49547a91aec19ae521dd1d4800e451eb4d94740e251b03794640d9516835144c9a73fa26913209a14caa67933099b,
0x2eeeb92394449aeefd62b8ab8f6a6351ea9714807f5521a65148c998524a66f60ae524d0895134824ad67e636ec19ae06a559f5380e2,
0x5ddd724728bbc1ad989ececa7daaf69efabd1fceaf298babc2646aee995abb2662aea99b7156c144c2e524d0895d34824ed67e636ec19ae06a559f5380e2,
0x2e61776b584a78ef1,
0x1cecdd5aaf7755abd5d52af3820abc62eaaef6cdabb552eaeb54a711a932a9226171455204af5471276b4b5a6e27,
0x44ae258714092b909c83e416b4b5a6e27,
0xbbcf138e4c126bbd358ae23e3ddd6547a7f852e2902f4aa434e8265148d54b524d52949954971455204a95471256b4b5a6e27,
0xbbd74cb651547a784266e4b713a69c25c9a44efa6853b899e4eca66d3ac9984e9a6553a09914e6a6313929854e21fc937c9b7,
0x17721495dd052f77914deb3aef6,
0x1be0bb5ed58ea7cd3bb6735b53176f310b5ed60777050f5da4bfe282301298c8c1462bbdd198c0b307162cb42a9e6081867360271311988735e27c31798b4b5628d31c98dcb6a6402debb7d00c5832c53b38b288c32ce0a60b522a7b846d56f622bbd6c8ad118c2ad,
0x2bbe5e25222a837c6be0d095df0ed7a6d960f8fcece2d59651187a9d14e16f5d085a975bba1cb667fd29296ec4f88012e0b46051ad636b223245308ca2df8a89a8a5b8155e0a856a2bb,
0x2ed7b566c13277ae9753d2cc4e38dc5dc8a45df3631c5f3b7dd5aeb714e0a7518628d76709f0b068bf,
0x51b6519be0d095df0b6d2825dab69a50127d1ff5d9aec5,
0x393bd74bbee9408c177d5c411998dc756badd77229114e0a7518628d76709f0b068bf,
0x280ce48d1a4fa7af1d7a5316d1247a242a02754b6156cd372dd2891e23638088ee4a62412ca8922d00,
0x393bd74bbe2b9ced74065cd9884290624bac9db86906add7d9230eab5df315490fafb5e21a87066bc8356d8597966b83ef5314d84df27651b288dab296f691e8d5648535060e920bc5577e91d8b3e4822d59244b6ad0024d16f565448e24091d48d8dcbb10568736258b5dcde99c82ed93fe8a7450028c,
0x3b0777f236ea5eefc,
0x2ef8a923b5eac1659b562dc9d4f76446d94118858dd7593b73606b656add7d9230eab5fb9ff090ec0a67c2ff9756c1077eb0117626233072ee4c5e61976d98e4c42583316a018c6e5ff320300ddb460d,
0x37c177fbc02a40ef7,
0x1b565daf17d560190201862c5ff183300ddb460d,
0x6cb08f93f31f9da8a8f73ef8b051ea2bb,
0x57708094623b6f078bb1,
0x38dec9d8a1306a280148dc457eeea76210a31d64edc14ed7d9230eab1536bef0676163ef1f95e04f04d52e2f4fc6f033f4dcd0fae7cd479a3c45682ad,
0x1cb4ba51daf6acbb62fdeed7a9e753a4a8f78cf76cd372cf9ad5c48f33f903e49330b1298c3eb2a315b400c6a49131f120aabe476af2a3f8c62d202ffbb6980660d,
0x5b9080c6f43a49b9691e70133f894c47a5951215a00490,
0x5dae80c244bb29652dc8aa6ddb17ef76bd4f3a9dd28f0624a3c1e97281924e1265654490253121524847931523f8c6a5ff31f300eabe60daf2bb68c62d20,
0x1682a030c2eedab40d794c62d20,
0x2d05d5fd794c62d20,
0x1682d4cab04e37,
0x1682d219acae3d,
0x38dead05f1f6aef0a315ec26ac181f753ed59a0af025dc5c469a2519d712df0a557b9d843c151bb66146de4ec5098351400a44a3552bb0c39d1bdcc48482bb3b2d87fc74cad94f344fa3d3b7c4a028e42858a70a302a6a4fba1d0022ad,
0x921f023b0ac18b669b90cf723c9ef090a7b124a9e9c93879a5952311bf6babe2a1650b0658a,
0x71bcbf7753d0cef8fb57dab3c0ae234d128ceb896f852abdcec21e0a8ddb30bc28c57b09786b56d254eab67c51a1e1c7e5,
0x8bf1a0b5d1c1de4eb34d9e5189e6ad5859aa192e7906703051978c40646ac1,
0x8bf3023b0a682eafef84631c9d35306123461898d0d5843401928cb867033c19ea40066c5a819696cc6465bb5609704620d6418216fd17c5b95d596c57625a62c19670b14594,
0x1406e047614d0531f3c2eabe309ac120406276d7561353064a3461970d0c67033c1a00d0520233b2d90cd8b7632d2e08c8dac8ac12df8c40b723042d822f8b52babe2a1650b0658a,
0x501c80dc08ec29a0b4867863595020e3b4088c25a983131a32b0864a32e19c0cf06803431a2240867e5ba19d970466cd6419696fc6465b856096cc6205a9182167117c5945d59629762583,
0xe3797eeea7a19df1f6afb567815c46cc2d5b4953aaea20f0e,
0x38de5fbba9e8677c7dabed59e05811a6894675c4b7c2955ee7610f0546eb52ea57618d853c3de21554405a479e2262a406bc48c6880e78998f501ef1473a37b98909052c9bb38b385832d4aec4b66bab2dda2f9c7c3081a18c4c680ac219e0c9467032e,
0x1780dc469a2519d712df0a557b9d843c151bb6614093a9eb58f15403b122ebae9f6ada4a9d56908243b3e0f347d33d39f70f627e53de3c219ee7d1,
0x5def93b14260d450029128ce0fb07b53a146d09c4f9b0bbe1aa76e5224a,
0x1c6f2002dad73628c946a8b4528e4abbdf1a1b0ca2809d8508280148bc151b68dd78b2331230f1728c142dd005015df39b49f4bc4350ad95790c553fe2f2cd21710624638120a8fb5dc960c51a5952c5962853a5a22c9964854c5ad2d01674b6f9e1b1e6d56f622bbd6c8ad118c2ad,
0x98ade20f0a,
0xbb735da8c1286ad94a08b6d,
0x5e14f11,
0x1c6f5682f8eea76a5bc0b6aef19d84ed59770f1a40956b11b68dd286bc50a08e9f5b637b917cc485d5a41707e583,
0xbc69daf6acbb62fdeed6d4b7539839e04619aa83c67612f1c6213ac9026f14,
0x2ed778ea461d65aed46614356d8504,
0x56e4f1878f1430a38510,
0x72788de66ea4a9d66e16,
0x6d5993c48c6c111bd524755b3e2ab892a409ba9d1fcefd5fea33d808bf730717fcc32c033109836abaf09,
0x735942bc9e24aa9fd4caa80237aa48eaba885571d4f4a1790a33cc46bf7317aff9e0463960262f9e33b097873669210cf73cd1ef0f4e7b1,
0x1c9e23799ba92a409b9e9e40ed45d5a025762ec9,
0x1c9e3c8d230f22,
0x1c9e532925546946f5491d5743ea7f6bd298adf279211b48f4eca594ebcd018f21242af1c8ecbcb2411245a0049924d2ca891c48123a91b1b97620ad0a421214bbe6f6af0cb2a6abc631a82d46c54d541a3cb7a6866fda300b38bab2c9aec4b16bb9,
0xe4f2bec8de677b3cf366cfac70b3f33ceeab67c51c68aaf24236bc96cc07bc757b3dcf5c7d16e59e90fb446c3cd1f8c8ee8093f4ba95ad681f3f39f34fc07d8,
0x5e4cca3,
0x5e4ecaa,
0x5e50cae,
0x5e52cb1,
0x9f45d4a7da40f9f8cf9a7e93ec35acfc07e7,
0x692782148816aa902d5d5dcd544b3f9b12ca2428b144992c192451fe482,
0xec351e15457965e98ff9769a6cba19d5251746814389f4501,
0x761ad0024e12451ca90a241143d1a08ff28dadb17705282823b38a6450d2c194e4a2ebb12932eaca607fc29c2d94a7a4fa6b11404a7650b29b1454a5c524,
0x3b0d5b6e099d528d027d632e8df47370794f4956d6247914eca5a536,
0x1a49e389ab76ae236bb3336a47624aaca5e57620bb43391210cdd5df237aa2cf2d7972ca894cf2f5b2d506d9f9b12ca2428b144992c192451fe482,
0x1b045d9dd944765949208932491,
0x3518a499ff2ce79b6ac0638894449b249bcc761dafab67e6c50108c364bb24193e7113949c7d952727d431d0ceae74d7045eec94c75a49b1d4ce8074b,
0xd53581f5095fed0dede432719022fda1c3165fba04336f58773618d5bf230731f5226bcb534407dbc6bc59e5cd5e6ab3c83371828ccb604ac2,
0x354d607d4257fb437b790c9ecb3b03cdc0bf336f58778c98d466463e192d57d5855e518998c5c5e309,
0xd460ff8b72aa6d6010108c364bb24193e7113949c7d952727d431d0ceae74dbdde068e36d4a405a3f064ec0f5fe988d80862f60598e787cf3379a2db1cd850430f9440c2c51b307ba798065172ff94357ee8cd,
0xd2baa84510a903bdf1a027112609f153344913a8a0051aec214c145cffe50d,
0x695d5423ff8a6d19c50f14cb7e4a36ec02940a20a6427c29c89c5deea9e,
0x71a027112609f153228d7328a0153e276,
0x6b30ef7,
0x5a9030aaa6e92e90550945fafded159647999859bf232930fab0cc5631831a8c24c7cf0b32198a0c76632]

def chainCode16 : Array Nat :=
#[0x6a308de5b9669f36d580a49e388ff96737992ca9a01a7576637cb61dafab67bcd4b26ece2ce160cb528bfb846d56f622bbd6c8ad118c2ad153bcd8a08b6c79bd53b0814f179d202d1fad1138f1ca0e4aca86539cdce6c7433a0ec3f37275a,
0x6a31580405a3f5a22c9e64b9c94e5271e653b2a4e4e736d431d0ce82757d87deecea675a,
0xd537497482a84b523606bf717e5a2b2c8f3c30b37e75fb9a6cf28c63356ac3cd50ca73c83371828ccb604ac2,
0x6a3051bac01438a2f9ba153e0d8a5c52d2925f0ca2a2432858928ffe254aa7897d930a9d64f89c8e522816548a34e7227c13e9d1519a26e3a79c791847573939c45a04ca838d9cdce4a7436539d34e6c7553a09d68e96753,
0x1dac351ca36711688b240c30df93ff9884a1a62d28b98ddd8464045f6c40652c03561983c62e616185987de1462b,
0x3518ac0327b0814f15dc1ff4a3671ccb46068e36f3f4041c49d9cc8fcb6230a9539ba153d09853153a146d09c4f9b0bbe1aa76eda254,
0x76b0bb86a3d381010c907672338b066186fcaec4c42bab316a2f8c6e5ff79a1901806329307ab0cc2c31730f8c2cc56f0a,
0xbd05e8071e,
0x1cdb33aab2acf0a576c47368f3bbb4d364a378e375489599f024c3e02a64f62e653d32a7d9c62764843cf8a024fa3febcf4500bb87a13529016f3445f23f33d0583,
0x39b6c713d0d9bb4ecd7ab7c9e62ecc,
0x6a319b6ac03d1123ac9ec2053c69278e26add3b0f627c0acf91b5d987e523b1255e5649c67baca8f7a7aebd5ebe577cbb85e2162cb439b0cd7dc1b36347e38f1c9dbbeca82531cdd26c7433a06c3f37275a,
0xd461033580a789c9dbbeca82531cdd26c7433a06c3f37275a,
0x3b07d8951c307372a40cd661e7d8c0c6ad3829854a97613ae37e6df3,
0x3518c7152bb36d5807a2247593d840a78bd16c7e8de4682dc96d8b782821478a2052a28d94d2cccf3ebb15505e8e71e393d60dc107556841d6965275324c9d2ce82740e46f23391671bd3abb31be5b0ebb46be4b06ece404230ce22c90,
0xd46337969bcdde389e91619cb53b2965355c23e5a248f54ae40ca4249327376ee9d0dbb942aaf91d0391bc8ce459c6c938711681b24090a4863ff91dd6ee46c28f372ca54cf729a1ef4f5c7a46891e696d8cdd5b9ec4518a50f14d94116ca51b14513ea87027e280d2ade7c539,
0xd571e9047cd7c204e93d9a2b0cf24ed1247ab51385b190e942361f8c8ef977b9a5fad03fc976893400904491,
0x5e90f4a484b25de9271e,
0x179356c295d604243d985e9080923e338ecc07c0acfdd9c8f4f4a40ca42592ef4b64fb27523a7296cd1215952cf724a9ce4f7b9be3d23d18f3471f66e9c476228c56480a6d6e4b653ff8a2b37ab6d13f5888a095f5b10db6553cf3e28093e9e7ef3d,
0x1b045d9dd94dc823d6390932490,
0x5e994916243142bdf7c86211a8cd0c6ac348e7073806cae0eb5a38796f640537e6edc4fac20b84b37e62b602187cc1c616,
0x762680b64ebd32b614aee31338ce227a66481ed4ffe7c25bbb3e4a3c7d52951f78a68f4dd87384120e79ab1fa3156ca29b5b68a296e627ec213d38a08f3e28093e9e7af3f,
0x1d83ec4a8e051bb31bd3e927b13405b275a947fd79e8a01770f345dfa2f91f8bc4b883ce0b2a5a1c700a74b3e5ad2c1bcfcb565b72c63b38a097665b6e0dd6ca5a946096cc5105bb14c9705a302a76b1ed56f622bbd6c8ad118c2ad,
0x3b0d7a7b50191e7ff389610dea0b6cb89d436d5252e2969492f86515121942c49450112a13e84beb6554eec504e426e5d58a044fabb1146aee453aec275c6fccb06ece,
0x6a82ec275c6fccb06ece,
0x5e4db07d8951c30734bdc9deba6b318e5a84d352966271c6e2ee452229c7a954e519b5a0a396666be260fb8a537500c5837672305becc42,
0x761bb13c1cdf25ea7ad0ce13504a4cf1729823377f4536,
0xbc99e9f8e548ed4250334d4b2cbd473888087aa670de7a30a5fbaee1e682fc5ff22f9808bab605aec4c30583310bb38c5a9066fb18dd8846404663416ae758778c98d466463e192d57d5855e518998c5c5e309,
0xa02292353fa846c4d016d4a6fcbcf4d20bb879a315517c6a45d59ab17626b82c19b09d9c6ca403a418d0c6a13479aa98a86b6dfb9aa4d906b4dfb35a0d8c6cc,
0x3491a9fd422e28690351b154d586a135c1aa8d846b63651b02b97c5ac0a1accd52d913501a198a868f,
0xd246a7f508b581a86d07c5ac0a1accd52d913501a198a868f,
0x691ef4fc72a476a134d47a652bb3888087ab5829eaf4a6cccd7c72febb869f232d19b843142eb29eb090676765b306450d755145d002526b6a8a9e84c298a9d0a3362bb0bbe1aa76e5224a,
0x348fc72d4269a8f577ac3029bf28cb30c2fdcc42bfe316b010c6e60e32039b0c2c61f,
0xec4d016d4a7a652b8ffcf59a5aa3716ef58f7ad23f11877697a72dcd181b161388932a162811460a75d7153928293e9e7af34,
0x1c72a476a12c0ab7920669a9659ce1bcf4614bf717e50ceae758778c98d466463e192d57d5855e518998c5c5e309,
0xe39523b50940cd351e995b0a571c7de9ef5b5b93d45eaab786480e25a9a51e3888e3d81452a4040e50c305346a79884f6862d3e118dd9f2640a10bd3761c7a667258fed0af5c5b639b0a0861f2881858a3660ea1c3012956bfd5ff14e57eee19141a3e9e7d7624833d61182c42,
0x69974e928f6c496e5b17c22325d6d8f47282350453b4a9a4fbc5f54f6a929714b4a497c328a890ca1624a28089509f425f5b2aa7517e2726f98a0518228c,
0x17ab3d718848cc,
0x17a63d7592ec96484bd6debcf5f,
0xd6c2842f4c3fe230735aece2c1b7f9d808d047feb9cf4ce103dabb2cf80cf8,
0x27fdd83ec4a8e19c51405661016d4a7b0dda4a094a978bb5051a0ec26fca2f9d80f34,
0xeb91e987b5a4e51c5d967dc766160736a4906ff3a49652f58be51ef12567b1,
0x164b1c75ec0808405d99e9a981f17e3d31eafa497b19e999c8cddce36bf734d9e5cd5e6ab3c83371828ccb604ac2,
0x22971538a2853a291,
0x1bb7dc556e4b733ff63745107fd5b289f0ff8271,
0x38dd3fead95e707fc,
0x8a2853a291,
0xadce97651f4005d9054c7ff2820a70ffc290,
0x2a9e7b2bda5ece2987b31ffca3eb77,
0x15bf14cca3a5275be14bca5362329c14f0a74d62,
0xaddd6f07ff5b90a54ffc2a31438aac5282b21508ae45542c2158b5185702c0,
0x8a8f6302b9ce3a01457e2c06b0a01057053c15894e4554532150149d00051e,
0x115a0aef1ba7fd5b289f0ff826e13d0a24532f6c7b68a5852a2873ff9ff96e450faefec650002a2d8c0ae738e80515fb58500853c,
0x1a561440ffe50514a8a204fa27c1371ff7390b65,
0x115a0aeebbee8729e1495ac251b402a001a8a2a21610aac5722b2,
0x2b732883dbca087fe,
0x68462b415dbdb5ee251f7b8149dac08042993a1c5825256a3146c57e80015c8a885642ab,
0x44e4f6ea11bdcaedef663ffd77ed55b1ace48a204fa27c1371ff7390b65,
0x1c6e9ff56ca27c3fe0a244dc27a,
0x2a9e1393da1ee62ad7b2bda854d76f7b3149d0007ffa12ba1aa72f74ce48a204fa27c1371ff7390b65,
0x738e80515fb58500853c,
0x2b7e29994e4a4ef6b297a010a702c129eb515ac2805,
0x2b78a3194c4a214c87bbba1c57652515adc585568002868a88ffe298,
0x8888450225,
0x1a7f5909bf2d7948b9ef0f68cf7a8bebbf306f03,
0x593160b462adb11a0b7246f550687b48fa4d202ce22df94043d91eb0f577812418b06ece,
0x1472a3bce6ed693a19d70e9a755,
0xe72e89cb6cce524299e6cea671b3e99e07a667e1f04f6acf93dfdf2cfbcecb,
0xdc129e7562b21bd61bf2df86bca45da248193e01ebb1ac7ba67b9f4d9edaef3e7660f5cad6b,
0x36651568ad05774bbaa2bdd9d0e2b92928ac8a362ab2878a88ffe298,
0xdf21884f58,
0x76b063f682d246a7f508364b51dbf261834818858aa62d35218dcd5863d35c557cd85582363f0f4d9d8936b438f4c3e6cc68eb8ecc2c6c51858c271d06c018c300cd6cac32ff9aa8652806c73a4598a83317899a3d00e686,
0x9ff6a514a830c5166ba86216fc9838c5af0230b18dcc3ef19,
0x1ab1590e872f586fca031af291774c1ed1012f7e,
0x94f684c80529d35150082c1,
0x6ee17c8470b108d466c9624e9373839c03639aa8d9c6b66b41b00d986c5,
0x393dd8d9862f98640471a369aced653671918d9063e35f98d0d7062d3561888d4861662a9838d2080a,
0x7636618c74e4f5f0d8294712360d9a6426b418f8d9663436418b4d7e62235c1858d5860e35220298aa690,
0x4575b1b5b91862f986407c3a04d1bcf82677e121e98cf4c23a3cd9f584667e5f38fbb9cc3ed9f4edb47d9,
0x5a048e93a61d56850d69476a3bc582d45,
0x1c9edb6f638b6cbe6a3891b08c9366b5a0d966c835f9ae0d586a462a9a40d2280a343183900e6192c59890b2c62f2d118d8b5a6402da3414b7a64268c63a8c685b231696acc445a030b9650c1a58a601960cbfe806,
0xdb6f638b6cbe6e4f5f142c16a2a38d1b48ca6b3f240d9c6c835f9ae0d586a462a9a40d2280a343183900e6192c59890b2c62f2d118d8b5a6402da1918b7a63e2e098d0b7662d2d91888b566172d01834b28c032c517fcb06806,
0x1d8ed259005562b218ae9f11a4e64f3240e52c986549c78e787273a3b2a0ea273ac24be256ef463298bddca3c800479d738fbaf8b409b79cf688193e11eff2f997b3ed9f64fcaf03,
0x3b1b30c63a727b4c66a3e6a4c42df93169a40c68c5531f1a92abe6aca961ae0c62e2c35fe24cd90f0b42334b1a5461f3670be5566e3230b35a1a3a2e7c741b30616309177b00cd8c31817c17fcd7aac3182a018d6c32918a1aa95858e7192a4598a83327891a3d00e686,
0x6bab7ee35254d8d7f5466b45bd0d7a6b535b237cd542ab3508a891b8298,
0x6b66df940635e522ee983da2024f847c068937e32f87ae40ce5ecf7a7ba3ef60799edc603e71f6b5cad6b,
0x393d6a1d90df1b772b04be38d582b535c0aecd7e8e13641b17194d68,
0x6db7b1c462d1b8b685bd40064f56d9609a9b1afea8cd68b7a1af4d6c6aac73b16b63f551a6216caa6f634d8f5c15efad72,
0xec6ebd156240066a6932636a4dbe4589c80a34b9838d3c619a4198d299fb20e40185edfcd7347d160defaece,
0x6bab7ee3523e38d582b535c0aecd7e8e13641b17194d68,
0x7643b1caa89688b5a5b42deadb2f9b65fc74a34918c62c2d518d0b658ea3219704c76d6431896fcc545b931116c0c2e5a830696818065942ff962900c583,
0x36dbd8e2db2f9ab72470350f1d6f904670a61f242a27c9b154d206914051a18c1c80730c962cc485963179688c6c5ad32016d1a0a5bd7ca0aac56a2bb46b2320c7a5ba3219704c74d6431a16fcc5a5b831116c8c2e5ab30696818065942ff962900c583,
0x7644d43c7623ccf627db3e01f9687c7d93f1bc0cfd22b56b5da7cfae7d03e8a3c59ee2ab3de0a891c8298,
0x1b21d6daac57177c63e551bccdd7cb20329326363203e09bce91e,
0x9b3aa7c8e3365b5151c42c1,
0x1d90d75d00f6cf5b65f3eaa08da4657240c8c5c1c756c8cc565a930f9670c2c59430716291f6583,
0x1b21df3f39bb21cd4ddd0b4269031696b58aa6372db9a90c806ac682d46df306c83601ad8d546a2d8fdb3df3382946c2324c84d18c756c8cc565a930f9670c2c59430716291f6583]

def chainCode17 : Array Nat :=
#[0x39cdb21be6aee56b07cc1b1cd908e13601ad4d6c8df3551a851b9b24d8c0ae738e8e315fb59d1c46cd,
0xd82d18a800ab12db1efad72,
0x1b6da316baf9cdb583e60d906c035b1aab1cec5ad8fdb3df38593cc8dd84582d45,
0x1b6dd75ed435e7b2865916e48e246c2324c84d18c756c8cc565a930f9670c2e5932c59631a1e583,
0x3b21aebda86bcf65040562f91b48cae481918b838ead9198acb5261f2ce185cb2660d2c5b00d1f45ff,
0x1b6dd79f3535d77ceb1390146973071a79f396a17cfe0a5192f9e68c201cb7658b2d9964cb5259c,
0x6bab467a8dbe60d8e6c84709b00d6a8dfd8c0ae738e8e315fb59d1c46cd,
0x35d6a2e5c19a305ba2dda320b662b92d40ac918c2ab,
0x2b73ce5d7dd00f551ad9d5896d85a0cd2ec95ae479a3da6729c207a43e11efcf787aecbe33dcf7597b3e8b3db57c7da3e71f94fc67d83f49f81ad67e7,
0x11608b09192fa2,
0x6db7562a9fadb0d5cf9b4670a61f40cdd1513e84d586a3352316b3c6807be33e8ee0cfa4c22a329ac65c02e0a324b745bb15fa320b662b92d40ac918c2ab,
0x35d535256acd446ad35c3e84d842a23650a61f308dc3646fdcd566b6,
0x1ce5d7dd00f551ce75644b4059f2ca2024b1479a2c19e9d1f67b17811f01e987a467c1eb8fa67bdc0f5b68fa27da,
0x34c6160a326b768debb98aeabad591c75d4e1f4db1fbe33e9cb56fa42da8a88b7a29868c230cb765932d996a4b3859d4049648f3458a3d3960cf628fb3e03c099f0f4c3e9a390fb87bcb6d33dcfb47d1,
0xadb2f9f5bb46f5dcc5742c11612361f5080a6fcdf1daf26167a61f00c44f7a67c18b51c87d331b8a60fb86401515b69a0a7da3211f40c7a8f146b0aac5722b2,
0x34c66a2a329ac6d46adda37aee62baaeb56471d75387d36c7df4e58b2cf168b6965c02e0a324b745bb15fa320b662b92d416a45648c6155df411865932ce16750125923cd1628f4e5833d8a3ede047c07a633e11c87d3e30db68fa27da,
0x6b768debb98ae96d97cf7d4e1151b4d657d52029bf37c76bc9859e987c03113de99f062d4721f4cc6e2983ee19005456da3229918fb48d831e9f4057e8d64788ae45562b2,
0x6ac564315d3e950268de677b3759e8ce467d33ad9f96617d5b79f3947bfc7633e0f627d3e30db68fa27da,
0x1b05a3156d88d0ab123851acf81,
0x739b643ce35ac34a74c6462b51d1be8d235a98a8d8184a3646c98d9d55f6b454b0d9953436338bcc506be184987cd6631830b1aa95878e8c738ca522cc0362a0cc4bfe68f4031a19e36807,
0x6c868d07d653196e5529a985451bf2fad15d8ad1f5c2ad7b28a61186f80,
0x739b6b0b6da316bae8e14641b1cb786ce6b41b30d8a6c035b1aab1cec5a62a3e70d1e595343167d00f84b2dd1670b825a96b216ccb7e5b8,
0x6db68c5aebe736d60fb0d6aa37d18c6b52d51b00b6a6c82de9b39ad16f435f1accd558e762d3151f3868f2ca9a18b3e8072d4162cb665932dd9670b825a66b216c4b7e5b9,
0x76435d7b50d79eca080ad4f235919063d2dd190cb8263a6b218d4b7e62b2dc187cb666172d49834b38c032c997fcb168fa,
0x17d65b6d6d95b6b3266a4c465a131796b4c725b77d7a33b1dcfb16272028d2e60e34f1865f386212ca98b4b3e6372d59900b6ad052debecb5aa8d246318a8b51b23c75190cb8263b6b218c8b7e6282dc987cb626172d31834b38c032c997fcb168fa,
0x6fa22bb15e23845646c71559b391bed6835a9b30d806c5,
0x1b32d756a116b07da5f41186f80,
0x2facb6dda356d9664a843ecf39efb56273e3cd2e8ce34f6c92fa22bb15e23851902b23648aad1be8c635b96b0d845b77da16f0d586a4cf1be8cb3c5a82d116aaec65ba2dc1704b7ed64,
0x1be7d6ed9d7661be88aec5788d615918fc556f82c7623d51e27b13f21f48f807dc67c3c0cfa07da,
0x6f9f5bb675d9845768d631fbe0b1d88f54721ec4fc87bc3dfb3dd9f07d13e99f68fb8f03,
0x3b22b32df3df6f7d07dc62411a462ca233e0b1d88f14721ec4fa47bc3dfe0799f1c603e69f6b5cad6b,
0x1b322dc96e67fe5b63109f2efac7db204d1bccefce7b3d19c8cfa675b3f2cc2fb9467379c5319ca1511eff1d82ae67c1ec45687d3e30db68fa27da,
0x71cac0ba7da3511a06363109900c5ad0531a533f64062baf8a331eaec42,
0x2f2aa483c9a923738a71949f6337643ffa3a51cac903a81ced93074764f9d38e52757654b40a83474c3aad3a0e94743a216c9f098bf740423097fcbc35d5b011790bb15e5d22b8aafbb5b667251c04fa6211b0d6cac49463a3158a05b42cfb158b7a5ab62e16c8d5c5bb35d1704d82d6436516fcb73b1eb82962d00e9063431a8cd226ac62a9ae0d426bf3551b20d6c6ce35eb5a0d8c6cc,
0x2f2aa483c9b3a0b78a31d890574f7728f9478a1e8f33ffa3a4fbac903a851f69714b73a71d5df12745d95eca8f8272767cd268faa80bc261f6d7ee808b6d2ff8fb2c043e9b02d9f06183df9ed0f6a8dd4959ebcf4c7a7d94b5e4f34f577c7988501260e7181858c5661f,
0x16a19ff91c0c427c9b1258aa690,
0xd2c69208d47dee742b6367a15da00d1ac53731e94f4c86d6231d14ecc6853531694bcc42527406147ca3c7a6287a3cd1ea7b53ffa3a51d67dd3f21f099207503ab33e5930d023eab27cfb6729781b2a4fb273c3e99d1d9f074e3df9d5103275a39c9d48e8a74c,
0x1a8c5dc18936b0d6096333a45932ca20211f858a3889c7900edf61c09c6ce4e686392b2a0d1eca739d3150e707453511d0ce9e6aa3a69d5cd6d8983606a8cd90d69497d0b4d9c93049750c6a7cd504969d04e815691d21cd92595991d124addc55a91d03b85dc66b31cf2b786ced6f1cd0dac6e23961bbab9870038b,
0x3aff2d916a0b765b02e096e5ac85bf,
0x3b2da7e5c5e9ff472c74ddcab66b78cea0aac5587294690a8195262c14a9cf0c6874731f1d44c87b203151884c4480c30b1e9b1d07b56a6ecb0f84c4214417fd9f227c40322f8faa271bab9f7953cbbf5d8af10b06bc82c62f2cb2d6367e01682e0cfc1bb4df01e739d34789434fb67d2474a39cfca7d93a71d10fc67573a61fa6f76d6b3ad1f9cea67e03a51f5ce847d039cb3e10327bf,
0x35b34799f77347b2e478a318fa45aa3ecbf04fc659f3f4a025ad679a3f39e9cfc07b53eb9efcfa0cf8,
0x1a451656b667ddcd1ecba9f8638a7fd1cb1d25a0cd2a024b1879a2c19e9d00c7b52ff9efd806cf83079f4cc2c7d93111f8cc5a7e931a35acc7c7e73219f80c767d73189f44c56cf730f9ef1a247b2,
0x34fc31c50ce8e58e9672201b65e62d31a533f641c8040623fdc2079a,
0xaee687ace47e2960cb185932ce2024f34e10a50a3f8660f34,
0xd3f1f7b9d0b9c1ff51a9b3031c50ce8e58e97df3efc56afc2b8ad322d559d34721434fba7c128233e56da7d55b29f6f3ac8c33f2e3c31df9d55df96d8b2a5a22d696d0b7afc42d596caa6f634d8f3f18f5e7bc3dab3dea2e7d13ec9f5f3c4d6b,
0x6fa54914701b0e91f53fa3dddc4e794747dee742b6367a15da00d1c253736394f4d9cd626b414ecd9853536294bcd7e52735c147ca3c6ac287a3cd1ea6a3474a3acfba7e43a71d58ea8d023ad1d48e9874539ca0652567c13da33e4f7f7cb3ed9f4de067d9,
0x7662b6cbb223a51ce5053a71d109f47573a62d96f77aff3ad16d0b547532debf04e945a03a1164ce748086541c44e4e71f,
0x6b667dd3ea6cbb64a79ac789f0b3ae7d267c6a80fc67d73f49f81ad67e7,
0x3b2dd993ef3648b6c7ded73a922d43ad89ff91c0fbe6211b0df268cb624b1558a069162b1a198b88074601abb09a6ba5e22ec4d82bc85dc9b297977c67e40ad45562ac46f8a80d6e29535f8a20d9027c36709c5ad0a9eb7a1af4d6a6ac351bf24a3ef39ce9a3c4fba7d4d973f2aa38fc1b6994351d28e73a71d10eae74cbddd3a0e9474239ca0652567c13da33e4f7e7d267c6a80fc67d73f49f81ad67e7,
0x6a30b6c7de3376e71b327e5d366990e872979494a7171629e9438a1ad62280a3a4a764fa3a714d56ca757401e759a04f785d5a39d18cbb13a22f2977274c2db2efceaabc43ad2f20ea65ac3a516d0e845bdd95eca8e4f4ee4041654b44fc3,
0x17dee742e714fc7e3adb1f99715a645aab3a68e42869f74f837b567c9ff91c0fbe27d1f55884f93b03232d6ca7db624b155814bf7ceb230cfca69130c2ffb1e068631230131de807317983b3ab97131c9858b6daaa3116aa4c5b6a331b96d0b64640c15d8d363c59c2ceec94b2479a3da1628f4e7bf2c19ec59f08063de1f4cbfecf76019f44c1ae9430abc1cc40e6c,
0x373828f149dd0e52f29294e0a3653d287b5891d253b3a614d4eaa8033ad0aecea62b53a50aace848e7,
0x1479a352b6c638ce8d17da867fe4703ef9f90c427c9a02856ac4962a983855669130ca3491e268631218b8c58fca31b18d0c8063e682990f64062a310a031af2e98,
0x35b1b3d200ca6e53d6b1516ca5e52728f943d1d28eb3a61d50ea475a,
0x1474a39ce987423aa9d28eb4753,
0x6e087dd3ea6cbb3947c13d35c636667d967c1f8cfa07e93ebb5acfc07e7,
0x6a3184ece8d17ee708cec795a6f376fce479bf3dfa02bb15a8aad1e2fd1287d321fa4f3ca816069d0ebb8688949577e80828e2f10b2a50d5e41688a08bcb2d6adb4b6eb65d7f96d0b545bd7e1bf0521259f,
0xdce33a0fcd7e9adb1f99715a645aab3a68e42869f74f8355367cd7e51b87d5be99f6f3ac8c36249f971e0d8fc779a1b3aa8075df96d8b17aaad54da8cb685b2c15d8d363c59cd929e6b1e27bf3d8e364fa6cf73ec9f44fc67d73f49f81ad67e7,
0x5e554907935ce10008ded9a2031230527609b029d0ec166081494c4651b317dd90c727ff474a394a08c903a81ced6d8c983a3a35193e74e31b1ca4eae640654b409f047394059d14e3c74c3939d5595075a39b9d4ce8674a,
0x5f2d6ac48c6c11a867fd46a2fdcc6cbfe3203011a0af823072338c322983108a88c5a634b2ba3611ac63146d18a9a8a8d21608aac5762b5,
0x7662b6cac95ce0a3c5277bbba1ca5e52529c146ca7b7646b123a4a0a53b3a713e8a6a7575b2a00da059d615daeac56abb1155aee518c8e75dfaf28e88bc42db3f39791b2b2d66ca8b687bf39396f59f071f77e9c44b428082d51655f8259f,
0x5a0b58678563b461155fa9654d1c5e6281823860628ac2,
0xb376e7028a13fa33c4e051e293ec64a1ef663ff8a89920fd7,
0x9859fb061f,
0xbca9e53b1da50bf66b4060e6056a1dfb491e39dd14a97141a3a39d3cea342e7e82db19bb738c793f5f2d14e8a18a3a4e8250f39b147d94e5277bb9c95d0e2bb38d949456a71128e0aaf2e450d5e1aee0a0abc85df93e97965955b2968b5fe5ad2db16d0b545bd7e1bf0521259f,
0x1ad8b50ecf4fd4b02121ea46fd566ebe599c95d4675b04d8147b460b3040f8462367c98bcfaa6393ef3f596d8fd9ad062f9fb491e7eddc569916aace9a390a1a7db3df9414fcacf827d1f4db90d9a5b2b3df3ac8c33de63c0f638ef3d3e754f34bbf2db6a90b2b8c623c962ed464852c996d092a59c2de9271bf6b2a,
0x5f482ab6a2a3491b462a6b298d4c8c63e,
0x76b1c3e6fcb51deb9573ac3bc65e143311858ca462eac3,
0xb4091ca7377be1d0da8a74d1609d551da759,
0x50115b07b05402e33768404bd918847fe7b094116cab6d,
0x2d4baa6ddaf87c60e7811859e3261f,
0x5930df9a1e9c7a9dc8087f06761eaec42,
0xecc51a167b15a6c66ec88e5b2a3f88e4f4517ef9d0c57674d4759d54ea475a,
0x1dac5bc9bf2d47315612b64d55fb1eecd501c847c79b881c5f5e2c478c24c3e3461738c60c2c343177ab0f1d034017c0ca7658305c440c5100cac21880c955823321918cbc67033d19b0cb5eae8fc,
0x3664aa7bf8c54e2ad,
0x51a167ba94d4c2a2822109a3f911a4fe5b8ad2f4a4b4aa29c0acca7ad44a133dd6868a9da1394b76b2a8fb94892b51018a,
0x2d02472bf7ea0475aa16a3ace962bb3a00ad11ce2ad,
0x2d05c256c9aabe317a962b0cc6232a717ab08612313,
0x1a7fe3a36582882ff89f117c271,
0x1d96bc2a9ce6466b2b414c842fc321d338c62e2f184e13adef69bcddb51de795b749150b5246921a18b5312407401a3247f11a33c7f40cc467032edfa8c99582310,
0x3b1da4b5f50442d473fea3417eec135ff3059809482a84bf9b49cc9eaa79ca59302a76549c78e787273a3b2a0ea273ac24bf9ca1f4bd292aa79d0f8d34690a8cc5829531bd26dfd35f4315612b64d55fa9654d1c58847c79b881c5e628c478c24c3e2e730b8bbc5f03057f5204101f6f118c0c5123cd4c561ab0868c32a1a18cc468033719e8cd465c325193202958260d188300d00c5ff,
0x1a7e5426aba6167ed187da96e6c,
0xd463665664c772db10008e5a793f9d951b276a561333d48084612ff9756c045d8b02d7739e97abb00f1107fe145a018a0827b2c194404e0f3ebb12315182ece,
0xecdf1dcfeddad52a8a1b8f4aa994f45475f9a130a5766c2883fe67aca5a27ddac89bad08a9d12feb4751018a,
0x56d967b7f75c55d0d539aa9d341186f80b0367b36b660e,
0x34fc5ff50de9f6bb940453516d9851be9a315eaf5ffb0fe0bedfc58376724191f4f58,
0x6a31b32b3da3969e4fe76546c9f098bf74615139fe0510a5e949553d4aa138e3d04f853d151d09852b434144d09c4f452d1376d6553aa8fb896b4751018a,
0x2fef4066cdf1dcff1dad52a8a1b8f4aa994f45475f9a130a5766c2883fe67aca5a27ddac89bad08a9d12feb4751018a,
0x2b6cb3dd3f1fde80c7f95c55d0d539aa9d85d18a8c35d5be01763606465aee58158415ff189180862f30718e6a8961fd6edaa0b06ece,
0x3518cde6cdec4a2a738f6567092fe7dad52a8a1b8f4aa994f45475f9a130a5766c2883fe67aca5a27ddac89bad08a9d12feb4751018a,
0x35b1b3204d2c4cfeb5b63fcd016ff43ffed6b67185146e5f4cff88c5461b126e20bc75e1be01b1ebb15e596851966865dc96b44f88075df96dc51058b2ca8a64b2659f1539670b562ad2d496d518c5b32de9698b765b12e096e5ac85bf,
0xd6c7499665be8bdfc55680315914dc578f84,
0x37bba7aa3b4ea48ef475b5145762c1,
0x27d1b85ba508d87e323be5ddad64903f3b400fc0b2a3ec1298f9a81f,
0xb41690cd6546c2368582d45,
0x1be91cf28e88f14739f48e887dc3a7db68eaeff73ed1d34fa074267c1ce4f7e819]

def chainCode18 : Array Nat :=
#[0xdf48e79474ce3a3e51de2bf6b535a51ee8ed3f41d6cfca7573ee1d3cfa674567c1ce4f7e819,
0x1b6e5516f9f7726a3d6ceccb4bd292aa79d0f8d34690a88c58fe414c98dd018fe93201e98c2cd053da9888f8462a67ce128fabb263ef557ec7a80f318a04767280e423b881c5ed4cc478c2468c2e718c0d0c5deac31a00be065230518a2b0864a33219b8cf067a92519a9f4865c32f3ee24746467e53dfab059f03106f937211fe46d3cd5a3b3dc7bc,
0x4578f767c20ae4a6e803,
0x73df465af1bc0db90eca3ed2ca4fa3620d9d11e490a49024ca4ad214f58,
0x6ee0c49b583d60d428c33552d94d6cb6d3601410d90f98,
0xdf3eaa08e47c7bfe4c7c635315d7c4c1efe9d9609d3110bab4032ec57705835df9633570bc82d12f2e8b8ffe47f5471ffe8dc2825319186593cc8dd84582d45,
0x1404a37125650424e2db5654b656fda30cb38593,
0x765b84ecddd996fa35ce7fb9d34e847434739cddfec2abce50ac8f827a615e5c62eeb8527fd9f4c5727dc47aa3acfca7e23aa1fa4eb2d6a476a3e4582d45,
0x3518d9959976497d15b6573b3daff6aa2ec66ec88e72821d10ffc74f6211d5dfee74d3a16cadab9b2a2491f04e4ecf9a4d1f55a9584c3ef67a9010bfe7abb01181460e30c5511fd880c2446ceeeceff8b1035e5256f58,
0x35b3b0367b28675ff7f65e6daf27b43e03a60f84cf8404e0ccf356163d21f7adb47ae3ed1ef4fa2cf7,
0xd996fa2b6c66ee146fa74d5aba4011f6a6907d0b154d586a4,
0xd462b9d665ad8e75055c72915a547e007005288577dd0effd2928ac8a382ab286a3c51ce7d43a21f7a82aff73a69d0b657b2a3e09c9d9f349a7fd352b0987b43dae7a90108dd4959ebd7fdb296bcb011eaec0b3071861fd8621,
0xea256d9665bb2df54a1aa9ea55554f1e95f97c20a896cafb5c7b232f1ea27c,
0x6cca2ae802ece0a4a51c,
0x13ffadb19ba2b4b556c6b0a28dc8025f4df6afff,
0x1a925988fa54555b6554e9a0fb5b0367b28675ff7f6245daf27b43e063599ee7d03e69f6b5cad6b,
0x751018a,
0x227c1440a24ffc27a28089bb678b65,
0x35ceb32d6c600d715aefba1a00e8e4a8040205442998048acc55a2ba4789f4a8ab00aafc1462faa50b54f14c2b9a52d4215f5ad0900b1250952bf500c467d1969387d0cb49f369736454620a204dc27d,
0xbc990167ffc794008e4eca8,
0xd18ca3d007,
0x35185dcd6ccfa87dec27530ed379bba839f4a8aaf03cb2d65cf808197081cdcf34743404d0ab0356f5cb937acb06ece,
0x6a3184e5b659959bb8f21571c9c568e876543ff4a4a73a1591470e8a2ab2869d3d1e35533abd7e5a057d33fe2319756bca5d8d22a9b05ac2dbc04123d502c0d5bd72e4deb2cadeccb4458a2c996a8b245a02da9674b505bd2d316ccb625bb2dc9704b7ed64,
0x9ae1f42fb4,
0xe7be8cb5e3781b720fb47d1a5cd631af279a48396708f2dfb242aca8920d00,
0x39efbad3b29bd0b29be56a9890a479d929e68f627a7,
0xa3916d943915a5aab63585146e5f4f628c49c783e01b1f8ef343675500ebbf2c5eaab553b4b809a03123d014acb9ed120f991cf316e30542bb,
0x5892b6ca1cd54c9f48dc5b2b63f6288c634363c179480780a63bd77ccf85dc96b0b2a7bf2c596dcb447b42c996a920e5a02ce16d4b505a62de96ccb625bb2dc9704b7ed64,
0x2c4214431244f9016afc1461e7250b54f09c6da850146e2301b1e686,
0xd462b6d5b1b3220011bc8d0d9a188d2305273179838a6463930c94e6aa0f82d27247993d54f39dbcf0e52c981539d1d770ca938f1d44e727273a2b2a0e9e7373ab9d0da04fe73a6943ceaa51b7431d6afaa5173a9aa7b67074b1571410e822a35b69cd852ab656539ff118a725b8834471c08082c18a21d9c8c1,
0x343d4062461bf2fe1,
0x13f21f8b5428f93f335151ee2c1,
0xbc9ab77018bb9d6c5f722ba159c065e99c93a34406adb48f5cb29f451e34b9472675055672915932a4572f767fdb580a1ef70,
0x35bbad8d992b6d018ce7d8320368ce8070a60a1e2a228f8ab8a4e2b4a12bff5d0e2b22928aaee2c8d24789434c5c7d231cd155e07965acb9f010327b16f3bcf0f4c7a76212ee10189183cd1ff977e6233076a90a08bc43161864b16b6d2d098dcc425965b29900c5459f68298d5fba63e15d990d1ac63a,
0x765b665d9ed53d93cc981511ca4e3c2ae7fb32a4e4e2b44739cf19507463a21ce8ea274f3a11d5dfee74d,
0x1b32c0716d95b1d9a5750a4f5e92995f5ca72621a53e5fe03b850292945f6718d32828a889f42985b2a30d18cd07,
0xd75119f5e95fbdf5f6b660e,
0xbc9acca7ffcea0ab8e522b4654bfeb6302bc7fdc0685728f5,
0x1be8bc0dffa7da1591f405568f1,
0x3b22b32c072b6301e80fe5aa04050faefc086fa08e4c5e9f8de067e915a35ac55a7e74789f80f9a7d8,
0x3a89b32adb2ecb7d5286aa7a955553c7a57e4a7a2a25b2d09b1ed434c7ad09c4fb4981372109add64454eaa3eeda254,
0xd46309db22b32adb31e42ae3938ad1d0eca87fe9494e742b228e1d1455650d3a7a3c4a0a7573e913e9a047dc5b29f94ff90215d5b3e17627bf3e02ee50327b139b9e9ce8679a3a6ea90eab81ab7ae5c9d9c583,
0xe7391c95e3aae614f1a2b6c15a3a1de065253ed1470fa250d67b9414f784fa3d8ad94f4c7a7d8a203123c79ac786a931de5a123caefb3aa5ad2429654b165b724ae6949399a459516d5bf65bd,
0x36b1ce5d1396d8d5c40c9248f7e487a1f3b2e96080923e5d9cf3447a7083fe0f78cf7,
0x179356cd6e75e8ab12db2b6502679e1cdcb06743a156069a228086f5bb3b8c479a3dfb8431b27d367b9f71bd07e5,
0x5eb8916,
0xa064e6e49c3a1aca9c104a6,
0x9ebcf807b5,
0x140423f0e2271b,
0x16751ed0f6a92b3d33d619c690a,
0x516c8b745c0891a78227,
0x1b05adc9186f80,
0x766377639cdb752135eacb455fa8ee93639b40a594e4943929224e3691d,
0x289dc7b87543b0d3a,
0xbc99e988e4aa76102ab9853a65507e87349ecd1724f1a2479b512ee490af3d6cd1254b06cf724e1ef56547ae7a31e90e3e79a388a421010ece,
0x6a31580bbb673b2d4f4c5dca392a9d840818b66123a8ff4841c78b06ece393a02195071139b9c6ce867253a6b29ceaa7363ad1d04ea674b,
0x355c4099ef19eed9a6cc37e91fe583,
0x3b1dce765a8e77033818c0c923a74564f1ce4e52ca9,
0xe73b2d50346ae20649278c874a5ea72f17343e69f3903ecf62531ee96547ae6801e9092279a24137e91fe583,
0x4e3cf60,
0x5d9c3fa202e1548047111fb9c6c7d6d4a466a45b3d59f2cf81884c1cfec,
0xa0220567115fe9c6d808d4a6058c9f3d29166019038bfe4055fb8fed19a3eb,
0x2884442a21b59818a,
0x1aa1dc6afb274aa1dac1560481b428d28c7cc3d9d9fecf88483f31e690807fc3d720d90247c2b082098fbc80a3fa,
0x1b3db504a20f367432334a2e50d,
0x7663654da057ab2d171abec9d2aac681b428db787b356fa3cecfafb4725a4a5c6ec8c3ff81c102481a413,
0xbc9ab61af2462dda59b87993d120011a0f3d7a6dc70f7e7b1484bf79a64c09,
0x35b1d266d69ecee6b286aa7eaa62763ff0a305002813fe89c7678b65,
0x6a30c9fadfd3ca074f5739b9c79950727,
0x5ebe909,
0xd30e9dd040,
0x140424191f4f58,
0x375acf9e390932490,
0x768303e,
0x5010b6cb13e7b607d9f45fbbce17fcf39602146d81651030c1410c427fe7f63108c1cf57,
0x2d02b3e5acd0a36b2d9fecf88483ee1e690807fe3d720d90247c2b082098fac80a3fb,
0x1a8c5dc11994bcb58560193f03f394b54ad1f046d941c7922c8fc350bcd0d548fb35b62a32626be,
0x1793325d198c424043d6120d770624dac2cc50437a0b3e11f67bf3431ed0d1ed4f62a1a8ab4ed95e409b207246ce1cdd4fb27039e,
0x1c112f0ebae4852483400934b2a24692088ec46d46ee159eb0bb1b032ee5814bbf30c1654c4259f7f616acc1c5b560216f5bf6bfd2ce23e8b2658b,
0x1a66a03287b9d8a5e5826922c5ca8453a9cda6a2c1d23ed770f3445f23fb3d0583,
0x1d775d95e7250e79c1407390b65,
0x13ff55aebaf9ef5fb97ff583b4382591c91ba7b4da13a4b26baa63d8b400f4f9f56fda310b38bab2c9aec4b18583,
0x56d880cad89ffa9b35df743413119e51728763011828bf5d5aee307e583,
0x377040656cd033500dae61608f98573d3afdcf6a8cfb575d9ed1c48567b9240f78d00bee24ad20e6a362469373839c036567db7f64a6,
0x1ab5a026bae8ddc2b3125eb0bb16c7b5e5772686242aefd00e4902ca962da019a55956692902dfb,
0x2d02b3e5acd0a36b2d9fecf88483ee1e690807f43d720d90287c2b082098fac80c3f7,
0xa3f69fcce4b216ff2b45856a4737acb06ece,
0x35bba8061519d4f4c70b1ed10004723dfb3759f0ce4a389e9ae1e7b13f291e717ae946ec9f8cf9a7e93ec35acfc07e7,
0xbed9f16f95,
0x1c183e3df00504ce5bd85756c425d8bd61772ecb48333e1d9d02a2c1b8411fe79a,
0x1a65b25d9c90547af3e01d30d79,
0x592e71f81b1c451c8c90,
0x50187fdcdc6761eaec42,
0x182badb2c81627a356d7f6babfe5dcd0df3d2f57601e220ffc28b40314104f658328809c1d9c51b46094a16ca53227d14e5e7c501,
0x60aeb6cb20589f6c02a74848ab60b1607b9667249f4c425b2bd5cff8c0a5d598617626215dcd4cf7faece,
0x5f008cb]

def chainCode19 : Array Nat :=
#[0x946cffeb6c13f2ff57fc8fe5fbc16a9c39c2280bd489f4b65,
0xbc9992e80ca489ff73716dfcfc5ddf1b0f5835d1a4120c6c462abd060946a447db53cd5868635c1a3cd84c543651a8ab4ed95e409b207246ce1cdd4fb27039e,
0x13ff8a99e2e2ada9c94111b8f857ff8aedf7c2b4,
0x1a6a564ed0fb5fdaeaff9fe0c04288302ca36618a1c1886956fec29cbcf8c1c9167ad3d4f6c24fa,
0x3859b43e7e6e327b43d3353d9c6394404eb860bd607b965ed5eb44fa4832d96a82ff07672fdcb068bf,
0x456aff77fe9d305648e9,
0x37d2c7c417eb01415ac9da1f3f38d4daf5239fe0510a27dabc4e2f3e13e41805562a314a8a20ffd762462a305d9c58347fb38f676ecccda9241652499,
0x70b3687a356d831f1061b03dcb33924fa621528118b9ad7f82fdd17e8cb2c1bd61d9c906,
0x251b5b609fa9c39c2280bd489f4b65,
0x13ffe7e6e33768404c18d1b8f5a,
0x34fe678540122e7b4b5711b698aecab472ca6f95aa66bcbb319c6809,
0x1a8c6166d0eceaac051a993f4b8a7940ea885b278311fff085064832be00a0906379f23176c24fa,
0x4fff9f9b8cdda1013063c2d58197ef9f2cf81884c1cfec,
0x5e54f29d8ed1f708073b3a29d1ce9e7513abc0eb65171e82bd89e9fc8cda9467a607ec03c4423fa0b080046eb3759dece43e0b3ad9f27b4bba9f7a086cf8,
0x15b62002a4172cce493e9884b6581f9ff118ac0a5d598617626215dcd4cf7faece,
0x1a12bff4564802297d185f08d6215d94ed006535,
0x6a31627ac0564ec4a2a764f8ab69714f281d510b64f057cfd41a2a1506966e8a885562b583514a2e2c8cf286afdca087fe8023109fc303f,
0x1a7e2032a134eaa489ff73716df5ff6a2a08ec04bbbc1718178d847f1860d74690d881884d88c5547db00cc5a6a4343183cc6e6ac30b1900d7061f6829b08c566ca31ad95da42631,
0xadb0fff62713f200289f6af82dd0dea3c80a7c0418ca088c579f2d94a024fa,
0xd3fa0db45fb211ffec4e51b7a6d0e19f14ab3df94e4f6b05b3d3b010f34c0b40498620c66217c03fb101460e,
0x3627a7f6d8a0d67ffa8541b20db45fb2141b919f528a8f5b129bb4db5dc6ff11bb8d246240fdeb0bab64ba41b07e583,
0x69d480cce1c11d7eefe1,
0x6c1046d76666d48ec490594920893448d,
0x691f778b7041c6b2f02cb0367b36b660e,
0x1a2251a4fa74fed7a5315be5071236a026d1cce367b9e98f787b1,
0x1400146f5dd76ada6dd89ea48c5,
0x1c2d58197ef9f2cf81884c1cfec,
0x375a6f920008da47a5b641c490a8c52482d95a004fa595141494cea8,
0x1a48ed8eb595be5b620030a37d3462b125d986902483155a006a15951aa894da74c9f1af6fb64ab,
0x3708daa96c360c2b4,
0x2b6cab5ed890008e528f143ca5451b29a56620e907514c63e36c88c55d596857625ad5dc96df6870782d4dc14b1858340322fd7fabf760217fd816c0330c183cc42fec,
0x34fe6725908f6949ca38c1c6f8880923e1f96d1c79a67b9e9cf787b1,
0x691ef5840567b36b660e,
0xb3756d9b5c40cd9020f492b83de09ae587ffd920aac56b06a,
0x17935dc11994bcb58353d256df7350a05ed068183663542b3375cbad9accd683a040a1aa473c6a01cdb15072468f5729a19b2a807,
0x6923b63ad656fae58504c75dd7783af986b41b32b328e135e8aed1c02b4,
0x15b6278aede8c3b69ddaae3f85b1210929c36524124dad44a76b412f5b855382723ff09bc51027d,
0xd89d1fcbfda1bd47b2a504e,
0x14002db33f74d0462c1e0b385a9,
0x1aa6d36b1bf59eab5d64ed0ef68145610a0e9adfd6f312686765fa41d878c2f596b546aaf555aa9da5c20455af65bb7a370510d8f13e1a184e28c0,
0x34255b60a631f1b6413889f05102951518aac56b06a,
0x3518cde53c8fff8f21559c9c56aca87fb9cdce9a743,
0x456b06a,
0x56d944fb57dcb30a34a0138c2145562a2bb7c16851027c,
0xd461017084cde59516d908647263c8556727842b2a0a5073728e1d0ca1a74daa99d56bf275abe99d4cff874b5d59d057627365dcb29ce4b6f5aecb7acb06ece,
0x1a8c66f2ca87ffb128a9ce3c727a28bf9ce868e93a69d2b37275a,
0x38ebab5d095000b6cdb223157565a15d896b57725b7da1c204b2658b2c6201cb0668645fb63e1068dc,
0xd09500051b7b40a2a0e98eb8448ab5ecb76f46e4168510d8f13e1a184e28c0,
0x1a8c613aca98597b42006d0f088c21422a0fe808153b25c55a71e7439c9ca4cca828b9cdca1a7432829d349f47555b29d691867536481d2ce2274138d9cd8e4aca7,
0x3518ae7202e10880ccde53c96d8d53843c218f83050467b3e4e6e7d56541f78e4e71ea704145920809cb69ed6a2f0143ee3120fcade8b1023758846866c7a3729c3779a42c216900f17155946054450b14c94045104fa13e2d944e27fc,
0x2bb83fe2316e218e02c18a21d9c8c1,
0x2cea8399ed19f07bf,
0x1a478a2189227c6c789c4d0c8c0,
0x61108cd,
0xd1a90008de5bdbd316e4b7faea40656f15e95b6147afae5042951884a205347f6146cc1d43860252ad7fc5395fbbcfb181090286c1d0a2ee9e,
0x519b084,
0x6b5c28a400ecd2ba852aaf494d064f8f95dc2f1c4febbf5e589c2a2d092a2b512a10a539155ba1c54452683f945cb2a50d2cf9414b564fa2daad94b7a7fc83c2eacb52bb12ce160cb2658c,
0xd6b8514801400237a11051e282143ca5450d28d94d0a2f43829314ca901074743c1fc55a2a7,
0x5e4db22ad7200610950a64f6102ab8f4c28db3a5018918a1c1eb4a65085a400aadd0e2a22930a660fe5175e194357915535e5d7e56ca288a5989c71c0bb945faefcb065952c61688b265ad2d016dee0d0782d4967101247ccb6ebd68e2efdbe21eed2127e523d325c90a71e24abd18938b2a,
0xd46339d84eb14d570f7f05067c1cdcfa6ca83ee1c9cfca71e6cd325d9ee8fd3de1ec6fbcf0e,
0x140035073e8bf75d5bcd9762ff0,
0x16a08a320e87fe,
0x3859b43d15b6cb09814089c6dc6a9db6994373f977a12539644a825f,
0xd13e90af67c2e9410a2e50d,
0x56d98515b28a32dc8271,
0x15b65386ef348579c6174ff85185b2942c9f4501,
0x36404f1515b6cb9ffb8fdde848424a72c8926b3825354e89784e4a9c14089bc51a27d,
0xd482096f17,
0x2845cd734d41c00e4,
0x69f88d0a84d3fe8e55506a3df51199b66844515b0bda0129c0acca7ad44d005262fad09f547d3884a95fa7ba89f1a848d21440a9455c62a151bfa052cf34143a2f84f426e,
0xb414c56f19c253fa06658ed192d57d58552c18998c4612e2f,
0xd3f11a1509a7fd1caaa0df96a3df521435f1307a3321414dd45f23f2111456c2f6804a70fe929e8a6684c2a7a1a0aba84e2a3805e3ec52d8fa143890c4f424a137095153a25f,
0x34fca488884ffa8d0cdc188d89ebfe317b15980863962e302cd5c61835d1884d8951a8512019e7af0247d97fda968cc624300c660c42348183c64e68662a985864068f352187c62cc5435618ac60e6a235c18d4d546c231f1ad8d9555f36058f4d91980d9c9b3901ce2daf135a1566e32ca89b305ce3433630bbc6806be17c0cf0d6830519c1aa46286a0561245864a32e,
0x4ffefed,
0x766f0a4287c1d0a36e863ff41d76ce298d00943454e5382828ab8a7a4fa151d0996ca295a1a1ff05119eb13ec02f1f626ec7d2a76eda254,
0xd46214b7d4ac01ffe111090aa7a4757eec98153b27e9714f27f3b2a0e4e71f8311c451ce8c23a12eace9abb17fbbfc0568510157146dd0c2a3db38a54a60a9e28714e04e253d806509953bb68c7de3eaeda254,
0x3b37853143e0e851b7431ffb6cfa0128694e056650529eb5109f5426d9b1ff33d700bc7de3eafdef7513735084fa2a51570a2054629514b416850e27a,
0x15b656c7499664c286d9f40250d29c554ca7b5f9a136cdb6299eb14c402f1f62a7c7d0ab84862a31250a544a828812f89f553a26e,
0xd461001664ac058ae9714f28541fff6c02a738fbf9ce4eca8,
0x30a3854c29614e80c,
0xd462ad7b6ab33be3da8f665ac01885e7af4d316aee19f06375dfc0a8f7e6402cab841aaafde8509688f34417466187cb5a8096211858b6e59f7abbd60c1e5ab64f10458065b539497fcb7aca945f1ce57567455d89d3cb067572c63b39a0459348316720ac5a939396cd9505bb39b9705c7c7436b21d34b7e755b506a8d2057b1a908d0d2025a640f5176a22340480355a8ae33c216533066f4e619890915fefe82100f34c55b694695ad855b0842078fac8043f7,
0x6a31665ac01fff3a82ae7fb1ca45688e76549d10e7274f3a11d5dfee74d,
0x1b32d6c74990acc286d9f40250dc7a14f454542614ceda31f78faa710952bf4f7413e14105107fe,
0x1db55994fff02014c1f705447d33e90ab99f08f18151efe1087b1b5bbd711baf3d6213cd1eae8fc,
0x6db94251574049d0f0852928aaf634504a6341e118c5a8,
0x1ab5c2bb6d5667a48be3ed18d47b329885e7a62d5dc18dd77e6402cac284b4461f2d69858b6f8e8d9662218928be3482ead8aabb1352160cd5858c35c164cd845a03655c1a15f7d04726daf7fc7bc,
0x6ad76dca12dac6ee02ae8428aad1e27d2a2ac086e3977bc2f9685770c492d6aefcd205b72cab154b3e6a42d59ab0b6a6b82de9b0a15e6ca,
0x1293c2bb6d4f8f3fed996db956b858356b0a70b11515dbd1c9b42c7e23fee3a2882d091e6eaef5813e16b4914bbf5d889c4b6e4942ca960d53c59f2c63ce4b5651c2da9434b7b001,
0x5e5073b,
0x5e4c396,
0x5e52747,
0x5e54751,
0x5e5073c,
0x5e4c725,
0x5e4c392,
0x5e4c729]

def chainCode20 : Array Nat :=
#[0x5e4cdf6,
0x5e4c727,
0x5e4cd32,
0x71fc8fcc7eedb76d94781f757687fe3cd81590247aec901f0a3907d641b1fdac2080a413,
0x16a3bcf4c3f0a1,
0xb416fa3085155a348c555357fc98e85768d6,
0x6ccf772ad9d996b635b2857143e9910b285f6cbeabb0bf6ad614e1802a2bb7a3911867bf5b2b3e16db721c7e23fee3a2885e391e6eae27c5e5922977ebb1138925178858354f1270b4258c79caca8b5a59628e16dcb3e50d2d59410b6a8dc7c296f5ffedfb15d967056859415696291bed0b,
0x1b32edbb3a82ae85d0ad2d1eff73a69d08e868e739bc21195105785e2020e3e711,
0x356b7c7be02cce80cae63a1c568525d8d1412000b6d15dad951ac8c83fe18f57566435d898e97726355df98acb2a61f2d11858b5a60f2dbb00cb785ffa6df1fcb185ab2c9ea760f05a9,
0xd58303e2fcb33a032b98f8f82bc30c55a8d23156afec7b980d9ca039c5ae20717d78b11e30930f8d185ce6161a18bbcc1e34017c300c60a5ff18a2019584310192ab0465c32319c0cb467a336,
0xd9902690aa1533376b634fc1109ff6b830ad860a032b990c2a26d2561805391515dbe1890becdbd61ea6aff9a672358c642bb3140ad11a42ad,
0x56fc134542293c514fba13f2de1fb82735be09aca5226329a096689953b855673eb670c58031ffe89b00f293a390a647c129cc022012cf97430a885662ad3ea8a645748f13ef4028fa450d3ee1470a307e5c2f6b0153c538b1563ef1f54e212a57ea0188cfa32d272dbb6454620a204dc27d,
0x687adf9d4650d6d71692582ac0aaca3e61eca06ad223e3b480fcc7755da1e1d30697d4c7db86dbd60e40eb010fdd01071138da45a050fe1,
0x5a8229ba1fa00052e8d0863d7adef6fe2388c0fa0768c2,
0xd3beb68d5581b105e178410654101ce6e3fc3a18fc4e9b42fa916fff6e4b07db8dce71fe40f,
0x1d4663f70c03d940d51e47c74781f9d1fc7fd722204e82520c412,
0xb02e8f8d4a7ab8c9cc1cfec,
0xd3f2a13433a395541a90806cdbbfb0c3eac33158c61e14308,
0x16815cc3200428b9010907e6aff2100ff879a41b2048f5d6103e12098fbc80a3fa,
0x341d64c526a12e711,
0x5aa3a8c400433b6e63d940d5a447c76901f98eeabb43c3a60d2fa98fb70db7c32560e80881c1c4523a71b,
0x2bb8a9e0ff07e3a8cc80e82ab463d7388dad91843ef5d5c0dd762583,
0x36275bf2dee8d7545a0ec0fb6eb437cf4edd21a091683dd365d0d04b,
0x8a5da8229b648432100141d81f433c54b6857b4ea32a783fc1f8c34519b8fdaec6fff6e4b07db8dce71fe40f,
0x341d64c526a08a711,
0x114bd3bda8280014de19619141d81f354619e80c869edcc7b281ab488f8ed203f31dd57687874c1a5f531f6e17098691072070b07,
0x76dd865da00fc6bd550e863d86ab757e1c811c6ed7291dc33106c7bc3ef5840fb3404413,
0x36b1a4e51c68aaeca6f42ca6f95aa67083b30f34809,
0x27ff86ab242192c98,
0x30d4bb953be1ad4a586bc0fa05d43f820b27e17872a65432a4e747373a29d0e18f81848ee563547731d05568c7ae711b5b20207d6f831fb904480440f,
0xa030fff0d5648415d9310c738f1cde178ca8,
0x186a5dc96d70d8406436607cb72817140d920fe2863c2f0e6eca8,
0x1c33c356cce62186398b4e6e63765419021790bf38f1859eae60e,
0xd99cc430db316b108c6e8cc320183a17e616,
0x30dcdb761961aad55820905efe3b766f4e81d1bba05621680deb1b72208ac1f0cc40f1ef10087d83f7,
0x6d62f8fa77edde1ab67686e437619a7bf39bb3e19507d385e1f70e3e7e5388b7a1184cf75d59ef176358c5dcd68901385f2c1bd61d9c906,
0x164c599cc430c73169cdcc6eca832042f217e71ead42331eaec42,
0x34efa78d0d6d71692582dc8c7cd4cc6f490a219aaf946e9091aaaaff621108082e3cd7ac1070823b782078fac8043f7,
0x30deb58be3d9314fd86fc382a3271f8209c46bc78fcd05aead770f585d8a418b06ece,
0xc3796ef6b16ac3e3cffb56b870b24205c8e42879efca3f59f232d315a12de8239b3dc8fc7bcbbddc74b43043bfa3ce1eb05ad47fdfcde725b75dc5fc8a38bbf2c61436d43001,
0x69df5b438fdfc76dbb6ca3c0fbabb43ff1e69c6c8123d748e8f848363eb5840fec826405,
0x61b566762fc352ee5611a3db51eb66b7ead9437a96d46b8716d0217cc97d97d57617ed5ac29c38ce22c90817239118650f3dfad94a3ecf85b6dc871f9a0bd06bce17710a1624e831e72bbf3101a42fe451c5e218558ab8692869684c1a6a45951658a085ad356167d1b85b7dbd37dcd43b796b324d0d545bd35b37ecd8059c3641650d9c58aa9f342d26a6cc498b57ab324a6baf9af6fb64ab,
0x59310c738f1cde178ca8,
0x6922f8fb4650f50199d8a5e5ac29f8bfea1bd3eeb98c09a7533a69df0577ac3279aa90ba203b2a47f87391f861261cac904724336a0ac9782e24191fd04a2ffbcd0f60907601bf14d0c60f30b5a06b04d21,
0x30d466ed3f29227fdd98313d7fcc5660231718166ae30c1ae8c486c4a19436a1c94a186c8cc1fc2621193a330c5a32062118dd892640348341787f0e685f17fde68c0318b23ecc1e3073431858d1e61f62a18acd4463535518f8d6d55f36058f4d91980d9c9b3901ce2daf135a1566e32ca89b305ce3433630bbc6806be17c0cf0d6830519c1aa46286a0561245864a32e,
0x186a337607d0d63ffc325920c98,
0x2d02aec6fff6e4b07db8dce71fe40f,
0x69490e9dbddf6741c3d9,
0x3a0fb58b5561d550582b24276f9645c2b432d762c045dcaff77faece,
0x1b58c2ce8fb4f6875ea2f0d54c53cd11f9c2102f,
0xdac61d8c904726daf7fc7bc,
0x3b7d4722475920c9e64c42e8e3cca985e6a1a1d4757,
0x61a9b6aa0ed5ae1d10ed6ad614e1ddb42b6eeceb0d05a1bfa2ee0b5b7f35df96defe4595c34967d654593cd216d5bf65bd,
0xd9d683ad55822415b6fd0bc20832a080e7371fed0d6a4b731d0510736f1038,
0x36b18786daf7fc7bc,
0x69dec97ada247608905664842f0e22ca838d9cde1707436539d34e6c7553a09d68e96753,
0xd0761a95cea48d6ca1de808878b5688f70f286b1efc8e559fafddb76b18d79ad1313d013a0b62b6835770c4962e683177e6903575fc9788c5535d61a4b426a43622cab3606accd7edeb6f26ca2deeadb4cd8b235167db7f64a6,
0x1879a0316fdbf186a6df608967687557ae1a6711467a4276eb86bb731ffaf8109c4612eade70bb179c960ca38ece28723076c24fa,
0x69df5fca0ec0fa1a6d5185e4335950737,
0x39efb13c3d519fb75c35b02ea3d6c4dba6ff11bb8d24623d62196bab6aa2ec480e5831fe3b387e10ca,
0xc3cd018b7edf8c3519bb0f487b530a0eb03e287a33ca3f09c,
0x1b3ad075aab04420bedfce2240738f8ff61797e5d0510736f1038,
0x38feaf55fc76dbb6ca3c618c8363d75840f847df0381ff9034812413,
0x61cf41d879ee0064f0f787c43e698503e85f233d7fabf760217fd816c0330c183cc42fec,
0x1a22a93e18d0fa,
0x1b32202e01d088,
0x168159f2d676b240d68207c7a061f768107f56932050f2e97d4c71f58fa751a413207ac2160e41c,
0x6feab6cbbe518ca3fa89a94d4c2a28909472342a01f76579c943553c50584513e918cb65,
0x1bfaadb2ef850f5bc518ca3fa89b32403ca2f074286be00a0b082a68231518cd0a,
0x6b60b78dc0c3faa017f564badf96f946baefd9921ff4de15361b202a2ad3d320251e27b53cd6ccdc207dcc6c9f959eede8,
0x2b7e5be51aebbf664807c1960e8f80,
0xade37030febfaddf1770b7e5be51aebbf664d7244022034de153339202a2ad3d323c4f6bb333ee33e0fcb8fcc2b37af07e583,
0x1bfaadb2ef946328fea26a53530a8a403eecaf39286aa78a0b08aa68231518cd0a,
0xee056f146328fea26cc977d87ed41592f7f587f44099e680ca0bc40ec8f9cfc36405455c2ad675a0245448f16781e685327d4bfb405cfbd71846eecccf627dcc6c9f959eede8,
0x7420b7e542293df74b787ee2df28d7b81aefc413800d11b5cc2a21538668088f787d68e41f48fec836d012052c2080c413,
0x3a101fe2339e7977ea61d43a1fa74d1f89d569eb5babf0e409a236b946161997563de1f7aec47d83fa2c18fded49b6f484ac1f704906,
0xc41a83ba106aac11082fb7f64c1020e3c3f9a8743f78034f5add5f868fe3c3ad18f2ed283d447ea3092123debab8fb17623f72c1901b704906,
0x3a101fe641687f8fdaec6ffc8376b95846dc7208413,
0x1a7f60c6c848fd5dc5196bc78fcc2b37af07e583,
0x6efab7e8836fc620f10881f143e1fa800dc1b375950ce485e33ace3cc97a65c426e7505184e2026f918d23d3b124f6ad8f3df9a199f1014,
0xd3be88a13487ddcee20b10ae006e16d73b84c3368487bc7ff8220fb07d241bd08ac22d48413,
0x612229a,
0x2fba7ee4089a8310c,
0x2b725b9a37b1bacdd80cad95e987fc8772391756c905d8c31e06a737484b2a20ad0bc,
0x6032f3d7a63cd10008be66eaeae06abb1,
0x2d4a8878c9eb779f45fbaeaf426bb1c35960d816ece30c2420c42ce37f633acc1c7b448c1f0b1d8cf94001ec4faacdd3e01f78f34cf83d21f4cf5c7dc3de9f95b32cf7,
0x6ad7b8adbec43a08967687557ada95a15aebc43e22103edc4e11f711b866cce4d4f7a4953d71270f499f5ced16f5bf659c,
0x1addd402032cea7a639e8f688005d59efd9babb167c339206a7d33d32024fb95ad3f29ef0f48cf73d71f44f747da67b1f8cf9c7e93ec35acfc07e7,
0x34ef888c4496d90525b9d75203f5e981f5f5f6ee6216483fb193060e64fb012174bfe654afdce728cd3a29c78e9f0bc3abc335950737,
0x68fcd5280cc355e9905647242f1920ca83889cde1c70c7,
0x1889a022228b6c87c2dcd0190f2,
0x1889c456224b6c8292dcd01901f87cc0f99207ff,
0x621b116,
0xd32d92ee865b624251c8d0a7af5d951bc5252868a99d0e50515693e918cb65,
0x523101c287ade333a532b6e14e6cc91187432db2ab8813bb29494a1ae87aa98acc9f48de6a22d959baf7f67223199d6d0a3da3bf4f7ecf8,
0xd992b63b81aefc072b7755ca7023f59211183e0c1499f280ca10c4669bc2a6672409455aceb4789ed36667dc67c1f97152f0e]

def chainCode21 : Array Nat :=
#[0x1a77c45ecd6d535bf2a1149efba5bc3f716f901c87e14a56d9a16aefba1a23471ea8743f4e9a3fd854c2a0eab024d51a30d1c95215b2a07a8bb51127d355a8ae5052165330a1b4e628c10915fe50b2100f34a0241b1eba3716103e12090fac8143fb,
0x6cd3107a3f1c7ab73a17dc2ee13425044,
0xd9a519d1066482021930d1138f42e2178ca76541ce0e6c7433a0ec3f37275a,
0xc47223b0524065076b77500bbed57221103e87ea000e6ecdd6543392178ceb38f1ed192e7bf47ed443152f0e,
0x34efa2284d16fd10b88bdcee23711c88eadb20a4b73a81c47b801722b5ce8270ccc901ef52d45363ec14740f8a1e2a46a08feded28cf84e10291b8412,
0x74310ea,
0xc15e0ad040,
0x592e90982e532de7adf97ef3d05f00d4d466241a176c42,
0x27fd6aad64e24112138f538343305cda0943ec455f5e4ac4891a0cdd78bc154a2e50d,
0xb40abb1bffdb92c1f6e23eb1f4e8471fe40f,
0x6b88c5fa77d0f62475ec86ad24ab71124dc59c7aff2df979a5b7d1f79f848b3122eeedf73519a40d5c6866b31ab18aa6ba3479ae0d42c54df91a80d6c6a93601ad368c6cc,
0x1bfd1c7f0b3056388d30a0ea8e4ba4947ac015f528bd884a4d06d29cba1c54c2ad,
0x1c7c53530b346adafed77426bb92c1b011d9d0cb483310a0f628b46094104f6b6528809c09f451f28094a8a1c53428e512a10a539155bcf8544800,
0xb5562417fa81b20021dacdd,
0xb556241125c2c8a2a93491d8931c49212c8f14c63e224f50a8944166c8e2a25fb8aad7fd08560214a219651c6211434ffc504,
0x624b4fc894d3834328e47af1ffa0eb85a46e3109019b8d5fbe7cb3e062430718bcc2db8cb0fe0bedfd0425dc39f3210bb1,
0x69491243a69ffceaaff714c1d6854e7531569d285688e9,
0xd1ab212273dc7564d0034efae244956d912aaf6524ab7112bdc5d26aff2711b5db241809b41605943ec44618afa9886c42fecb6c983953d71483fc1f854e2ad,
0x69490cddbdd1747ccb05,
0x13ffc15e889469b33c3599ba8d081eddd1f0062d7b118dd8846407abc2fcc1c616,
0x1cfcd5adab1831d9d919698ad096f411cd9ee47e3de6ce91885a1821dfd0b5a8ffbf996dd7717f25dfe1a4b2ab2a2c9decae0cdfb,
0xc15f71f12e66eb24338d0df,
0x36676a3b3ab71ecdd46840f6ee8f3d82418b4c1c63730b190214261f,
0x69234fca779ff6b8313064f56e225b505898d2860b8330bba23fadbe62dd886a28c6e8fb601dddcc80c483079ab8d0cd05348185b72261fdc818acd5863535c18f8d8555f36554b0c62d21,
0xed899d512f28f4358a54cdd29a4188fff84283241d20caf80,
0xa0329a9058466a3f97eebfd2ffb011806c0b3079861fd8621,
0x6c8080ca6a2db0515b60c7c44d3085b64a27421a0e88c55dc9ffa0f708348322fdd9c583,
0x76c558f89a9ffe0dc50f,
0x1a7f683e25b5eba6a44cd019136b23ee499c990bc85302e1967c130c31099f262146e9f55fd87b43ef183cf7ec0367c17fe0868fe,
0x9ffd9d5b8f28db374a516af833c1d20caf80,
0x1a7f6d8a264b6c89bdcf2a15138a50c1b60ddb93ce7a33c64e5046720ab57ee50d675aff8a38cf060250e0f82c0b299421553ccf930c14e45567d5310bc5c5447de7f6146053260f285b00ca025ff27d23f96cb0433fe33e04e27bf13e1ed05108dd,
0x366786a8a2a1ac51b66ed0e11a14abbba14e6abb0bf30b183dfd2c0314c97fc54e8be47e0ab5d850e528bb240a1a8c3bb4c1f8a088dc,
0x1b33c3577296e089d200217ccdd2ffb391f1ec033d3313cc1e7b562b1858f7ec5c31133e0d5c62d3e99ae8c6e7dc362190298b0bf6f4356a97377bd05e835770c49d062efcd217f25e231570d25a13522cab3606accd7edeb6f26ca2deeadb4cd8b235167db7f64a6,
0x1aa1d8fafb274bdcaa142e403ee57f8ffe2563cd204ac207ae4131f090147d63fb,
0xd3be27367f6a9564e9227fd86aafdea1513bdc037e6dbf9f8bbbe360d7469036270fe27950547e2459e686a147d9aa8d0c6b63479b018a86c83501b38d52d6835a1b30d7c6c6,
0x56d880183fc1f854e2ad,
0xc4b33f2801a3564244e7b8e89eadb29df139b3fb54ab270f9dcb143e278b65dc193e8a54ca8c8642f0a1a71e28e58b68716bba55b010a72c0ba8f5c5227d831a32edaf7fc7bc,
0xd3bd92f5b43ffed8054e71fbf8bf9ce868e93a69d2b37275a,
0x2cea5b651f9aa546aae789130e0273dc7549e1ad0652953374a69140287c38ca36711a1c32429568c329cad9627c4fa46e1414a02f3e,
0x500346ac8489cf71d12c89ec4e77296e089fb5688f714140011ca8bf465da15b76b18d79ad1313d013a0b62b6835770c4962e683177e6903575fc9788c5535d61a4b426a43622cab3606accd7edeb6f26ca2deeadb4cd8b235167db7f64a6,
0x3909400d3bd50828a82989f96f02735be09e56ff47589644e743513d5b6450b7010f9193ee58a1f13c5b2ee0c9f452a654643217850d38f14711f94385fed2ad808539605e7a6e28c0389f17fd19ebf7,
0x2d558902db0a0512138f325e244909d27c3ba0aacdd,
0x768309d,
0x1a6a2dcea4f09d2956350a68bab79c6d75e730cc5dc960ca36ece2882418a0907b,
0x16aac50ee4b1208a2508e24b4208a2d0fe25149a4061c45213146b23edd70d76e63ff5366f7f09c4612eade70bb179c960ca38ece28723076c24fa,
0x3b97b0863761aab65892230ce6ec906541c4617871f,
0x3143b92d3beb89147b3f56d2290b73892c51773150e892700721bc02ad1a47560f038,
0xa336b407ff648586de7251b288141291f0cb406433a1accdd,
0x69a94fe14b9fff5e0bf7388aff9184c0479c51ca2957fb4063392196621675b109fd8cf046e983cf827b4601b3e4f7e5ffbe5a3f8fbd043,
0x6b5d5cf122683e25b5eb8a5943e13b09928fc4bca5573a29a2fde138bfe3ff30118850cb,
0x31498a1dc962655ae8a65cf0a1f09d84c947e25e52ab9d14d20eb09c,
0x30d5a3f354abd50e385e431d950737,
0x1b745090a3709a79c9ff953cf3814609dc500276,
0x2d47ae6187e17e62b850b52cc6a33031f0c9eabe320b1e8c5b301b39183a039c5ae20af12acdc6480d4168d185ceaae1a18bbc5b234017c0b7c6783051730ce06282ee5610bdc64a3021978c44646ac1,
0x1a7f317e9f8d473fec3557eeb775ff2df1808b7f605d3ee29d64814da30c51c2a46a0ad94504cdd5b6b391f1eb737b4b3ad89e50f29533c18ac5343e0b1719f26ae3ea9ae8fbd14f85f66de2a06226ad2030c5a47b3d318dc8e47b53206d0b1f9a0bd06bce17710a1624e831e72bbf3101a42fe451c5e218558ab8692869684c1a6a45951658a085ad356167d1b85b7dbd37dcd43b796b324d0d545bd35b37ecd8059c3641650d9c58aa9f342d26a6cc498b57ab324a6baf9af6fb64ab,
0xd9d69fc7ff64843e4e2280c38fb3aa19f0bc67833759507c16724358e6ecf93d31d0cfaa7b53a69f78f7e7557fbb3e0eb47d33a99f728627e54749d05bd02b439b33dc55aca73de0a9a17158c14e1c6eb44290466a310508278,
0xd3f99c9642a32edaf7fc7bc,
0x1b9ed37a1f2c90461db4ebf0f39a3267f62a68cf84e0a00ffc28c,
0x1c84a00688aa4f4f1450c52f149a7f4535aa547e8a8d6ba2a509d287a000a3ecdd2953390a696428aa20321c67a63889ed59207bf461b3e16ca7d327d1f70a0a7e5286b7a0a38cf779c9ef28c958c732d68953e8c414609d84e2281,
0x60331127a635562290ee4724481921056872a425a9510f,
0xa0068d54758860a9a1262ad,
0x2d55a0ed73c488a847a6352d231872c7cb4fa2af14584eb2421a08cd,
0x6ad7b8a8ac6e260ad847484e118b437ce2d69f00faa5b767c6419b339353de9254f5c49c3d267d7732dfb,
0x62ac841414583daab1208aca0321dcf4c,
0x3156a0edc969dea848ad414aba901faf4df5e95f4ba5ff2fdda7d15784eeddf5e0c9e64c42e8e3cca985e6a1a19a757,
0xd9d683aa847a66e6afba8fc5fb9c79a7d0bc8abb2a228a7376481d0e05674d85c1d5594e75a39b1d4ce8274b,
0xd3be2b790e8ab5c96cef15c80fa3920acc9085e1c4595144b892700721bc02ad1a47560f038,
0x1b92d1162ab156a0ec56e2bb052406407e1f3a1b1474274505157,
0x1ad75091016801a94ee3a1162a6156c21e10850f,
0xee76cd311da7c642550851e8afc51613ac901f6d30e8c1903a3f8f0eb463cbb4a0f537383debab8fb17623f72c1901b704906,
0xe84373b16047255fea1d0fde00d3d6b757e1a3f8f0eb463cbb4a0f537383debab8fb17623f72c1901b704906,
0x373d400aa1213af688458a9a10c2ad,
0x6ff911dad7354ee4a8018b0b3ce210cfa287c3f59f9b8329532a0a6945e64bd32eae5162d0e61b19d68096781e6afed718bba9f7a87d0143ee3120fcade8b1023758846866c7a37321ef6828e0a9a8702ad29942169002ab78b8a88a302992858a20a0227c27d09c56ca7fc,
0x366988ed6b9aa7725400aa122c7c0038ddae4e238666480f7ac5c3ec1f48a3affba1128f93ead4852a282904ca69c0320d94a11c9145299145ded108bdcf0a99d0e2ad,
0xee76cd27ff1f6d5fe8c1903a3f8f0eb463cbb4a0f537383debab8fb17623f72c1901b704906,
0x341d400aa1213b52913cbd7850a8de7b4425454c2ad,
0xc592ff911d6a9e4262cb0fda82d32e2cc8e4,
0x341d400aa1213a29d84a425454c2ad,
0x18b256eeab97fc88eb54ee4b1678294420f8280c87eb3e4e6e7d56541f7a8bd4e047ed9222d14deac9578f152f0e,
0xd1153c54ef88fa0a1082a8a54788f152a24454cc57adcf11dadac5922d3c0038ddae4e238666480f7a96a3ec1f4c5a34228e4b52106c826b08,
0x13ffd7f743b8497dd0a61fb82a27fb35091ce2ae3a10ad0e9aff7,
0x5f7502e14dbe3da82cdd,
0x69fcce4b215196bc67b1b0aba48fb48093f19e68fd27a46b59eb8fce7ba3f033d8fb07ce,
0x1495a375eb0c42,
0x3570d0ed838e747453889d3ce36757896c2e0e70ca7,
0x34f8a31947adb94d928dd25ea8a525735d14dd0c51728763031aacdddae11ed03309e5fb17fa09a28c,
0x1bbc60c6c85b5cc29d2462da7a6495a3762dc7b562db10b71a7bfc6c41ed814cf835d3140c314713623158c4370f351bfb336a60e594d2d11f4e74350e78d20ee9823cb84209279a,
0x3667bbc338ec85b3b236d316d1d4b97081ecab5ad1266eddd20e307d316a314c1c6375b29858c80b6d30fb41617a62b30a98d4c3c63e314990cc6463b,
0x3778671d90a9236678b96e02ee96df316ea2a0fa637bbb9ed0c818d83dfb414d7469067c1b118ab07135223f8d59b1035c23ed8066c2343183cd94616b09595cc62d21,
0x6ee1778b211e9cf6b5e3a6f45b5c2092b46e9ef0d46c4267b9ab1892e9235c1a4120e6c262a9a18d946a13479aa98a86b6dfb9aa4d906b4dfb35a0d8c6cc,
0x1bbc5908f4e7b5af1ed730a78d1a6f1ff76611744063f860fa7b1c643a52f5247a3f49215ad64903f3b400fc0b2a3ec1298f9a81f,
0x356baebed0de9880ca7f532aa01592b575d9c8ecf2b24133dc9227bc6805f72b429086fd962cb38593,
0x3778b70599da8ece48b6be3cf4c92b83e9ed5eb060e3dfb108c2ccf831151c4c5b7c431bd316d1c640a5cecea0e2ecb47faec6142bab31022f8c2ad10,
0x1b33b51d03317766ee71a11c62183ea4acc5a60e7ac18dcc2cc42320187dd810a1,
0x341d7b441f054c2ad,
0xa032ef0ce3b211e6a1007a78389ed59f07bf]

def chainCode22 : Array Nat :=
#[0x5032813ac95272224d5c249e7df736efdaf4c5dafaebb8310a01b808c04,
0x3778a655402b255e3889357092717b80fb858f4ce7a3d8aeacf78bb167baee4fa370b74a5ea72f17343e69f3903ecf62531ee96547ae6801e9092279a2416be5d9c583,
0xd4f743b6f7a3066ecffb4aebbc247adc0cdc67245b604d0273d324ad6f07b528f1efca54cf829a58208db4c5b4752e7675071765a45d762f585d5b10add228228209dca2144fb57bc5c4ec51714014345228c214e344454d0b86539ce0e8742a7fbd3a28628e93a00ad11ce2ad,
0x1c8804d2bba1838a6c3e9f74fdc7fac03624b132,
0x1b58c359f1ecdcb33e1ce244f3d8559885e9ac9f81b2ee1fbc62d67c42ea1788cc31bc0a9952ca86211901c2073939bbd61eaf0bf3cd1d14e86616404e060c1f817601b408eb45ff3a9a2f8e96bab3a0aec4e6c583653bb3a170906b7ab24208916c,
0x6c10ecccda9241652499,
0x15dc53beb6af8f5b9c0b9f06b6d6482d960827fc85e2ead950bb139b960ce86ece3a6a418eaa7113ad1c6cea70b83a5b29ce82736,
0x1a5dd2ba8d67fda7b946dff8f3981f43c9e708c2,
0x30d68bfa476a036b17c7b3704338748c05c72f8a8ff5dc46063057648b5c3c91857fe4833d618847fe7b094116cab6d,
0x6b66cdc10c87461670d6ad945fdab491d64f53da3068093cd3842b9302fa6145b0a1f182,
0x34efadab55624441738f10468c173fa51ecfd5ffa1edcfd80af0373ec88a1b5dd4d37,
0xd99eaa0df985fd6a1199b297abc61607f131,
0x1a1eb7e630d057cec6ca630b03f8363260ffec90,
0x1a57550a88945fa83d99da8f6e94663d84c1cb6530b2db4c445043169440c6e51b320428687062029918570bad1028ba2f8a1af388423da055a2a6,
0x2bb8a77d6d4ffec90820d6e742f6f5461241b3d0583,
0x140656c35735b254dc35923af8f3fed2ba30171cbe2a3fe3035428c46ca6313b16b56e87c5002791460a129ca2ad8428aac54429914c0a220ba27c5b689c56ca7fc,
0xa78b0e71876ad693d9d4cdd67833923090d667a1e9a9be91d67d1ed551ec9e67e1f0952b0ba67caa659527d539c9f7a9e318ae3111f0f3505670842f0f80ca867c1cddbe47432369d348f47552451d689287538149d2d26c740,
0x1c88a1b5dd4d37,
0x1c89327e06d0ba85e32a595073939b9d1752f4f5dd0ecfd5ffa1edcfc6316043da1e10f8c7963ef1ea0fe87bc4051f6103c7ee402,
0xb3921ad18da703d79921075484be01af2e98,
0x35bddd0ee8acd97401f6103c7ee402,
0x164c3d79921075,
0x694918f3a69014eaa3fab1f5f64e94b024288f655f3b3e1f78f347c23d7,
0x21833ffc5ad9210d3,
0x2b7ba7c50d95081d18c9143e07d023,
0x3627bc12fddfc2f5748b310a0f6d3fa6cc27a0b2f68,
0x3782b03d25e0f707e2820ab4a1a2a628b8a70a4c2912980a04a7027129e9ff1ac4b6529d93e8a6c501297142ca48515,
0xd89ef059c48ca34f919b456db28a1632a9164835e0dc327fed650a9a0b22ad84dece0a4c517,
0x551f571400ee9232d4b57c0655ca65816a5560f774652d121c514478a8a414a0b105682a04234cc10e08a,
0x1b13c65e9b57dd47d2fddc328cb,
0x69ef18b8c720319b9ba4dbec642dcb191af5c64e9bea8f8cc23f9212bfd388b0119210cba5ac1d5885749147d80224d79814ee24a13828dc4889fc4fb461b8fe16e9c4e59bf309bb678b65,
0x38733a2c64ce9f0bc3abb2a225a737,
0x212d8c5d0753c4134a2461d2334739654c2e993cc9f64bc115fb900d,
0x2a8fab8a0077494b583ae55ca65816a5560f774652d121c274478a8a414a0b105682a04234cc10e08a,
0x5931741406507519b14b8342fdded0bfe69fb0118850cb,
0xd07626af68,
0x343fae7aa6d0034ae8c5d82a9ef49a8ceec5ad5bba58cf453213623c286aa28a2f4ada86a0b2868d33415d09c11482a296821d052084,
0x212d8c5e1cd9b918e40646663368418ce50fe33ec9f85e42e9950ca939b9ceb09303a,
0x35b0a7e4635e8f4e08c86865f008dc82d6e357eec0a3da67c4f84c0431233e4c1c62f3ea9858c727de3114600c5acf831bc0a8c80e6c6bc98819c661547f98357714dd47d39f3210bb1,
0x1b4b350634341d4f15925f78ff514bc0f8536d51a1fc33993f0bc85d32a195273739d506219a757,
0x35cf400d3de316d418d0ee929df47d83342e852f68f896d46619c50f84c946c487b65cffd449c42535,
0x5a834ae096c62ec154f78d0c68a3474c214d943c515138,
0x1a0ee442890fbc7fac1121a6c90,
0x683b9f45fbbcd97fc5046021ffa196c42,
0xd5c500280c6a0ee919211353888a5e34c50f84c946c487b65cffd449c42535,
0x634880c6a084b631741da7bd925aab190b72c646bd71a5a6faa3e34ec8f14d9c48515126,
0x2d41a0e84b7228fbc7fa8a6e1eac90,
0x6ddb4ef8c5d07634163f8d246a23528018378a6d92119f64c61bb15503a,
0x1b88d3be25e7a66aaa390f6ac903e132619f2c9f3eac2e8fbd68f8c8ee2e08271e484a4776f9645c2b432d762c045dcaff77faece,
0x63568cfad0589e30f472a57983f6e860ead74331771711dbea392ced191af5c32d22c71162141eda7e8dd2821ed0a207c228fb3e4a547d529a1f7b6f87b1ad0a31374dad0bbcd215e7053914c3da1e2ef65151146055c50b743c49ca4a801,
0xdbb62fc9718d55c463574a14678cc230ebf7193e84f0d6c0ba8f5b136e91aca806ff11bb8d246240fdeb0bab64ba41b07e583,
0xe44992f5b482b51832817401f60fec80b7d88141008e36d013888fa59207ff,
0x34efada1c7e8c1940ad1d31d22cb071f610387f6405,
0xd0f695d47ec8a59de35c80c7f0bf911988d262146bce238018176882ffa282b112db629f5f57b458860ba539,
0x166e63fa9ee7fdd9846c21ac80c8383f8720bb98a306002adf47957fe2b374e916b2310487fe409,
0x3677dcbd6f6f098abba00fb351c7ffce240e0e3691d,
0x1bc157153c54f78d9546606d49a8c9dfe4e234dfb5db24151ec04b172a558177fd54c9860a364fa310d0e0a0afecb179434c1c539732945ee28a9f29341f84ec53015694e054c53d14edc7f0b74e272ce28775028c,
0x59b9b976a9278a9ef4ae8d8d82a3670d640643e7003a228232d94a3673727d50e1950505a55c2f344319328bd37ca4cf17547d2a850783ddd1c02f0b74e272ce28775028c,
0x343da3f35551c8417dbf9c4480e3fd8d746bd018fe1,
0x39efbb8454cf4d16d6ad1ed51ba47b3dfb1088e4cf8624d1c4d2170f62a9f94d48de835633dcd707bc3613840d9556ec346835771a0c5dfdfc97898692d0acab3619afb836adb4cd8b235167db7f64a6,
0x71fc7fdd9846d636c80c8383f8720bb98a306002adf47957fe2b374e916b2310487fe409,
0x347e47246c9920737388b2a0e3f0bc,
0x18a9c5b636c917,
0xd3de3691b78dc46e69428cf19843e57ee3276482ff8ffec0485f302cbfe6186019884c1efec,
0x1adeee8774566cca0e8471fe40f,
0x34916fcda3287bb97b3bc6b9a96fe1198233235ec42388b1259206903fff0fe37750547e2459e686a147d9aa8d0c6b63479b018a86c83501b38d52d6835a1b30d7c6c6,
0x38fe47e63f608c7433ff9d359207558159d6a1707536539d2ce6c741,
0x31ba66ed3f29239146a39ff51a0bf7311bf91bf2bfe317a03508cc4f60218e5566c56605b170c306ae3109ae8c5a6c431bd26e3791bdcdb987e17e62b850b52dfc2edfc2523ed88463e785dc36abe309c8b58f5a55915407b4b1c64631408b8b0d486a2173a039a986ac3550bbc68c6b835b0be06866c23600c146806ca3640c506786ce5610ce1ad03253660cb8d8c91635f1a80d686a9,
0x3782a3f524636551981b526aff2711b5db2418094eb14db02effa28a30c146c9f427e310d0e0a0afeca559434c1c539ce15c50a02c4f62d9ff98ac6aed80e4618928c0c8b9a40d0d9c1347e7018a86ca3551a80d6c6a93601ad368c6cc,
0x38fe81e57aa1c70bc1f8b2a2e7f4a3dd1650b6e0413,
0x141620ad0548296998210114087,
0xe4429ef1ad8dd58fd0014ae8df582a37f1c0dcb0a6effa51b27d50e0a0b4abd10945f75315ea6baa3d2e253d153d8a0a5a2438e0c1fd51423c,
0xe88d19cf3cbbf530e8c1940688dbb1212b071f664673b6bab,
0x74474c3a306502b474c7b4a0fb2bb23f75dc101b3b6bab,
0x6b7bba1dd159b375440f,
0xdff2bb91c38e253091c91c5e02df217714bc6f5b63dd9c6862c1a301762bab,
0x16810ff0e870503a68fc4eab4f5dd0ee8b756413,
0x34b6bcad16a04703e,
0x17b4423054c2ad,
0x1405d3df51f1c68e3e89296c8cec8d146f0f164a66e435a3914df8b22a3d2e31c9cffd8a0a5a2438e0c58951423c,
0x5017696d47c71a38f505ca1d5cac9544fa4bc72ac7e29b8452005f78ff5,
0x377da48dbb638d4fe8e3d41592f4cba5aa33b440b6c5be2dcd6ff50a8e5e8730d8c13d13648182da25c8fb01323cc0bc8eb043238623c8d98bf288639da24270d591c935c23c4d847d03653a51b264a6,
0x36eda77c70ae771ccc36e50370b4c7dc20fb34243fb5bc53ac814b7c1f4dff56fed0128f93e880c52a282904ca69c03c3094a11c8b07299145c81db9e46e6bb37f4536,
0xe44a032f4c47259da32350582b5add21310f,
0x2f651510ab4557085,
0xd3de39d515a1fe83daab191dd6444344fa90acc592a3914df8af45652e223c545473c53109ba54de1a38252d,
0x34f78e756ba87fa0f6aac647759110a855f263a1b1183a1410502f3e1389407390b65,
0x69ef1ce6aad5af7158048c8d7af42b5d78e8ee2708fb88dc36ecf763bafdd696f5bf659c,
0xd3bce4cca838e1cdedcb191,
0xd5aebaebb8da1d86ec0fb6483c2eacb52bb12ce160cb2658c,
0x69ef1ce8e96d05e98918b13e8a23a95725ff2fdc507515a1b6c5e92f598b2547229bf15e8ac25c4478a8a1568a9853b09ba54de1a38252d,
0x31d28eab50621829b,
0x56f74f8aff515acc7b1183a1410502f3e1389407390b65,
0x6b7750067245d99d6ecc3da37c8f7ecf8,
0xd3de3ad112829575203f872c7caee23b0cdd8ebeddf5e116f865230b210bb1,
0x60331ae]

def chainCode23 : Array Nat :=
#[0x347eb3bc76a3711b27a61cdeba8ca8af4c2f2fae71e310a3f3808c04,
0x18edc6f62250525fed7518095e93075f5dfd8621,
0xd3de3b31dc,
0xdff3228d558e1c71082eb6cdbfadce96a8e420466f63aeb7b8e2d88a390b7f39bd7d69beca8b10aa3e1796d954a9c7a8c8a99b25b996bb27fe54fc7504ec2ad1530a7613628cd14d186e3f77aa7139644a825f,
0xdb06ab88138ebd17e3b0ceb77e9ed19f07bf,
0x1bbed3de3bd1c7d1565c20a480c8efa00212ccdd,
0x6ddb4ef8e6c776e771e0c36e50370b4c7dc20fb34243fb5bc53ac814b7c1f4dff56fed0128f93e880c52a282904ca69c03c3094a11c8b07299145c81db9e46e6bb37f4536,
0x63594ae6aac74e1787fd8c3c48749e71e82b41059bba197c7c154fff02e28814356ee51fbb2d7d792af17,
0x63594ae8f15829aab1d385e619e93518d48ee1317ee90946150cef194d9a5ebce1ed1058,
0xd0fee82b7ba7c57fb38ba90acc64404331a5a6fc67951f09b84c68a68c3628a4c5a604a825f,
0xda5a358b7b8f153e2bfd1e3ce2ea41aab1d385e592a87f49a8c6b52ad74327484c7923908018cf465a29e80a465de0d1f4e19,
0x18f150763c650f8d652baa84d418d08a6e0da28a,
0x212dc8a46b295d1e2b05478f0871e56a047999bb1c88c7537d018a8fb77d1be95583ddd1e48f80c26e,
0x18c3e93f71ecdd,
0x2d41ba0d86f2294df89baa3e296a95287aa64a379fe84c514e136281286ea4aa5b628a4c5a604a825f,
0x34f7a7ed652e871e7b2640eaa3212d8f447a63451a9,
0x36968f3c7a2c369e2b24d9da0755eb8f533761ad19d287c720a374dfa1c2a3ec5ea95a512a66b20e65cd96ed68a919e84d94368df4aab6c0a72868291d8ab886930272b4c2a744a825f,
0x60dd138,
0x683b715b200a6c5151ec,
0x1b4b479e3d15aeb25563e3d74b5d110a0af931ed6a08a7639114f84da1060b587acbf68af80c26e,
0x1b76c79e9fd1e88f720023568cf66ed2857eece4198684d9d6327c35b3c18167c130c33e4c427d57f61f78c1d6c4dba6ff11bb8d246240fdeb0bab64ba41b07e583,
0xb4f9e988fe403586d0195bbabfa334a1f1d48eb946d9bb1c879cb3929bf464675eed8f682a654a9f08538a9967cb994faaa9f3ef09d850a2903ff386521196dd7ab7c9e62ecc,
0x35ae4f12a136695d429557a4a68327c7cc7c296ba228ea475c50651b8e450e29bf4abddb14e454c29dcffd8a29316988e0895151425f11e2a744842721248a044a628d12f09f553826f,
0x1dc555aebbad558e7474e1791f1c83a393429056648611d212c98c231684e3d7ce2d6a474f807d52dbb3e3769bb2dd86ebb732dfb,
0x6ddb6498f7c7ca22505280fc7c727f03a,
0x6cef1dc40446f235c80c,
0x1a3f53de3b964a8fa2db23711b28dfadcd6f67376a0ade16feca828f42f0a5471f29a1c4700228e14e943e390b65141146d0824fa8a7d0e151e505141d2af44397ed15e28775028c,
0x1a7e2ff686f4fba1eecbea34d47a48d3ddfc8df930fc2fd01a846b6fbb7cc570a16a5aacd8acc42c2523ed8b8c4931f3c2cd0c6ae348557c61268fdc8d8f5a54c54dc8203dc64e34318a045a266a23560b9d01cd4c3551ae05de34635b1b085f03433601b2860a3403640c506786ce5610ce1ad03253660cb8d8c91635f1a80d686a9,
0x69ef1f58dec772c951f646833763631b7,
0x94713c4517b45eedf0f6f65d15c706d80a8ab5f88f2d7c24228089c8493ba81298a304bc29954e0a204de27d,
0x6ddb6498f9ed023b9492adc47d637b631a3947dd6d91c0d092de2c5cb7cd1141196cab7fdc193e8a54ca8c8642f0a1a71e28e352a870327a43d7023f14de8dcdce8c42bf77f617fcc1ec03,
0x6efa8ce8e1b24238ec9839b9c799510bc,
0x6a2b715ac2525ca51572c885121a8229b8452005f78ff5,
0x6d2d1faad7202e9dec9ea0dd8a638d1c7d12542aae577c5dc53fac957c98fdb376390ce486b20077711c9678426cf8250d67cc7e0faa4fa3ef2d95e9a7fc67c5c40f7f8dc3da960c5187a74609e69d9c809,
0x1b4b47eab5d77d62fc7198c6cf38e3b3e8e6ecfc654517992f4cba5a8a3aa151fcd0e3391827051d13305b241a25c8fb01323cc0bc8eb043238623c8d98bf288639da24270d591c935c23c4d847d03653a51b264a6,
0x34f78fd56baff964a6aac71082fb7fa5aa390811a2228f475ca371c52954720a5073729a537ca64ca879caa3ca730bca322a54e3ca99b25b996bb2a9f8ea09d855a2a614ec26f7731f8,
0xc259000cdd,
0x1bbedbb63f51fd8ff471e0a473740632a28bd4e0c911ffe3bf1ff,
0x6ddb6498f0e57545a9ff513a811440a073f828292b0a0d4aea8412c0a134b1a85afd31f9b9dc8030db940dc2d31f7083ecd090fed6f162e2052df34443e95b2adfca3ed0127d14a880d90c209f00c83743847252aca2fb9e8fc39ac4eca9f,
0x1ce340f5e7afde4666d99eb1189,
0xea4e31987cba05ce71fe40f,
0x624271e,
0x3912ada4812a1d203dbddf6741c3d9,
0x14685dca05d4e94061ff695d05428f1440a1a52abb294d2b30f17,
0x640b4e0891686640c8e4,
0x34ef7a62392ced5c41fe0fc640750582b2475213110,
0x1d07d6ee032ceab30bd329bd4ec3d8d726ab8d9acb71eb8f4956e6f2443ce3cd4a,
0x6b883fc903a04e032cef6753d319e87b440023919f47c266eb2419f98e164c1f54f4c7de3d8d7264112098719c452130356cc2ec5188bab,
0x6225667a77d7f225b5eb82b9c4771ecdd46840f6ee8f64316b108c6e8cc320183a17e616,
0x1889415e25d12f,
0x1a7e53bcffb5c1905444a92320b648483193d5b8896d4162634a182e0cc2ee88feb6f98b4bfef34d4518dd8068fbbbb9900c1f70d3573414c2c69035d187d8aa6c43159a90c6a6ac31f1ae2abe6c2a961b28c62d21,
0x6949203dbddf6741c3d9,
0x1b0de7d30fd4d9a5ebce1ed1058,
0x2d41c4068b338ba90acc0744a0b4a98fc527d2e2530a6fc4a905187f84c2a28a7a28111e50984e4244a1a2a7684f49812556144a825f,
0xda5a41ba2ca1fb5569fb7e79076eb206d20fce2ea42b3120106d27882681d1908585f1ab0988cf2005f790aa,
0x341d8cf2005fb9006,
0x1a1fda59aab4fdbf3c83aa3378838f535123b8050c1d63e06d20f287d2f71a17eddd2c84642503e8a7a00632c80a465de0d1f4e19,
0x1a6f5ac76f9645c2b432d762c045dcaff77faece,
0xb556d2d805c02483abd7a15909dc464288cfdbae1aef188dd2821ed0a207c228fb3e4a547d529a1f7b6f87b1ad0a31374dad0bbcd215e7053914c3d945451cf1572005d0e525,
0x3880a8aa39286c7ffd8bd98d91ed406aaa78ac92c9f38956e241d921d16d37ca7187bd15ea4624c7fc14e89b851a27d,
0x6d2d80590083693c41340e8c85696bbbbb115091e73464af3485ac97190ddd616af3628067533bcf6828c67a1f099f4cf967e508630171c6bcb38d9c88ff66ec752420d4327d429d6ca8018468ab4532f65,
0x683347014c408a39e801,
0x1b9ea78b77851b48c50e181562f30c5288c4224c7f62a64c1d73760261d97fb87540309e63a82856a1c86207d09ba6f943776c517153149853853014894e050253d139509953bba3a4c5a604a825f,
0x1a6a247771556bce22424b43110a2e4867713847c236e1f769bb2dd86ebb732dfb,
0x5a86f688110a990022ad,
0xb5569ef8054f15926dcb20eaf5dadc64f21aa5aeeef77962248c57d581562130c5b64c42a9ea53d606dc51d4141dcc908387acbf68aed816bfb5f6ef4ffce19280a3049f4b65,
0x3696c02874642f21ca702427437bbbdde5889ebd5d4afa9ffabd3621bebdb64c42a9ea53e5fe3a8283b990a31083bb9140aa3ca2f1f8bc525c6f1282829c2a28a7a23ca130912a0d49812556144a825f,
0x69ef4fdaca507282b21d896d466e8212d906d0764020da4f104d03a31e97de42aa07d14b,
0x687f4f7a7ed65283941590ec4b6a3371ea7f04b700b64a0c1d63e43d45f86b6ee19e1500d17483f62d7eddd2c84a1eb09ba6fe1ea8df4aab6c0a72868291d8ab886930272b4c2a744a825f,
0x321da7f5a5a41b804896d4169a921fd0e339344da256021f058170cb67c98618847d5310a374fbcfec3da183cf7ec0367c17fe0868fe,
0xd6b8fff50aab90a093c51ed28db50453b43881f453e956841141c168a72a8fcffe8af80c26e,
0x190ed3fad2d805ab587464414b5147542a4437fba50a33d9c9b93d130c9ed79a136781435ed186b3e0947054cc0b5dfb3e68706182ca9f569566212d11f78a72fec2d6bc5cc1e5b728c300ca165ff280a3f89f50432cfad959f05ab3fe1efcb6a2713da16f44f88dd1440a645451cf1572005f83009,
0x6ddb20d90ec88a0a55d480fe1cb1f2bb88efeddf5e116f865230b210bb1,
0x687b677b3ad7aa1797e58c665160575a3a63dadd60e3ec6fcbcd07f6f3d202bf8481c916,
0xea4e31987cca0e8471fe40f,
0xb17dbee6ae3563598d754c03551aa4d6c6b43601afb698d68,
0xd9df72f43d912530a44b50582b5add1f8df979a5b7f3f08fb48b5ddee1a6a3ddfeefa44c918,
0x3227b3bd9d6bd550e912f00721bc02ad1a47560f038,
0xe45244f5ae9146006b4b7fdb1113eabebbc2286db6709f924b87537f071bb6c40bd9684d1f8a1a25c684e828710dbb951569829208f2d6a242b5a0926dc3bc13ff6f00518a9c14c89bc51027d,
0x5a05730c804630851720ad2650b6e0413,
0x36673115575bf30bf,
0x61ad1b9,
0x3112915a3419bb22c,
0x2d4aab0c44ab83b2faaec8b5018df979a5b7ddbe8fb62b245b5d0c5c351eeff77d226,
0x320106d04b44321834b8a5ca2d496f52625b14929695232599486963520258147a95d51d256146c7f0519288145aa27,
0x3631a395ce8c42bf77f617fcc1ec03,
0xc8beddb649911e86a45322aaf5d8b4e22327c00e8816cab7c5b6adfd6e750a91768beccd1f8a6f48c20a522c,
0x1d082339e7977e64c63f76db18cdb65692ce0d11a63a023209b6f484ac1f3b6bab,
0xe88d9319018c66516b474c7b4a0fb2bb23f75dc101b3b6bab,
0x3a938c661f375440f,
0x16a1a370ffcb7ca1b146e8e0f39b3a55c8fff05a8478a0051910314ca005eca2ad,
0x5a86f6888d0a990022ad,
0x6bb94f791956baff81d1919e86f777622afad886db3464af348d380b806de1c26f7731f8,
0xd3de4655aeb348746bb9237a3f640631960d1e151e079747f1ea568c7bd694c00eeec7d2b65b110a09a024faafa901b78440e286db651b984f74f47e04ee276,
0x2d02b986402318428b905693756413,
0x3515b9e5e1ca3749729455c9a8229b8452005f79103]

def chainCode24 : Array Nat :=
#[0x1ad75cf2a15572bbe2ee29fd7c991d517e459bb86785403788504a54c7e1d0c4fa400ad9455a7fc1535c4053b8dc2c18a31d9c8c1,
0x6b5d73ca856f1b72923bd0e3391827051d13305b241a25c8fb01323cc0bc8eb043238623c8d98bf288639d40f033817c0ae04f02380e27c,
0x64714fea7bc8caefa1d191ce8a8fff23ce07f03b81af0e,
0xe1cc25b22f918dcee47123db3f6406319945b91531f4123ec6480fecffe40a1f4904da02406,
0x34d4a77e196b5db5fdaee84d7725836023b3a19690662141eda7e8c12822d94a204fa28f9404a5450e29a14728714ab79c14e45142987b409fa24ef3e400bf45001006,
0x7101515a1fc871aab41ea1853d2c9920edd648fef0e51bb31d351a83210a6852cc4e38dc5dcc1d0ffd07b621241a196ece602160d7fa806,
0x1a7be01687f21c6aad07a8614f4b26483b75923fa85535030651b81b3ce71a17eddd2c90242503e8a7a00632c80a465de0d1f4e19,
0x1a7be015aaa183a77d53a4395b890757af42b23fa854905001214467e1fb78f006,
0x1c4049091c8f5ea47b25d2127ffa7e46430b579bb032fdd9d4cef3da67c99e87c2cf833e99f262430733f0faa62f30b1f7b719180316b3e0c6f02a32035e5cd8ce367218811fecdd30aaee242060d27d300d6ca5ff3fe410b3d0583,
0x1c4054564848e4a1b1fff62f8780e8d92f7752438ebbd33735695403601c51884142d6ee450368428bc7e2f14971bc4a0a0a70a8a29e88f284c242a1a092e84f498124b9644aa25f,
0x212e9214912439216,
0x1d49d398848aff2100f34839b78de45e06e7d911c94654c272d37,
0x138f481123b209,
0x6949246dbddf6741c3d9,
0x647f110,
0x16a0d456f0f4bda8ed6632494df29c44d70f7099a13090e86885aa13a785adc52d,
0x1a8ae89f52050584d94109f519e3ff2d950028c6621432f2fed07,
0x343f923d6baf117fade4946e06c528a42e39afdbba5925d2a693f24aa556edf0f760514e50d0523b15805dde84e4e59692aa76e5224a,
0x687f247ad75e22ff5bc90c1c931001214467e1fb78f006,
0x687f247ad75e22ff5bc9a6a146e06d1d7a1c2462c5ec0aa51186049862154cbfb2e6e60ec3b30130eabfd5ff09e500cbf7142de3607d09b400943455a517153149853853014814e0ffc53d70cb58918253b5b294d89f452e2809490a16515,
0x6ad6d55a7be0124915eb923e856baf24db02121d9de47bd78c93b713847c236e1f769bb2dd86ebb732dfb,
0x28e464bc489213206,
0xe44993f24785d42f1952ca839c9cdf093248,
0x28e4928c942032f4c,
0x649fa94a7bc94b106c8f6a0644993e712adc4923243a2da6fe1fec5585b72cb49782028d,
0x69ef24f92923929f9253b25c6412128dcc2d5e6ec0cbf767533bf3e47b467a67c0f84cfa31218399f2cfc3179858fabb8c3ef18b630063767c1902054e6c6bc98819c661547f98357714dd47d39f3210bb1,
0xd3de48ba7fb2e9fdd388a2c4df28c9370a364d8a8e8fdca3d4a6a9012a8a434aca9192baa494b0293314524fa5ade3ac9ab7fa12494ad8766692a475de99b9ab4ad36f00e841c3d67f2ef4e59692c70785024a11e095048425f124aa77783bc054e0a344de27d,
0x1b3ad9debd50bcbf2e82a0575a31ebdaded6d0383febcd3370f3d627bc0a0339f848b23ed8b86a3d746eff77d226,
0x1d49d398848aff2100f34839b781f5ea3ae7d911c94654da6e139,
0x16a550f6032f346fcb13de059f848b23ed8b86a3d746eff77d226,
0x1c39d7124aa808914d8b13bec9f4ee42e93b2ca94eb1ce53a67454e81d3d39a757b2e9fdd388a2c4df28c9370a364d8a8e8fdca3d4a6a9012a8a434aca9192baa494b02933145256c00de396cb64d5b6de3f79584392bd41606c91d47e496324d4a9b45eedf0f6f65d6a55930b6e59692c706aa4a8aa7688f2a80242ab68924ffca9dde0ef0153828c1378a644fa288,
0xef2e83b4fe466c926296bf7404aff99c6c04675c32d9e0c423e0b4fd9f2f683eac4d0fbc7a67a69ed59f07bf,
0xd1128d346c3ead8eee33768404ef32c37607a4bd350515133831a004ffd07b743310920c51786594358085055fe93e900cb655dc1ff3210bb1,
0x3a2ca2b598e458cdd92dc0fa13109b4208a070f5a92de6e4aae5224a,
0x3bcbad768c2b1f25ad8b6c3376b45492e492e95368bddbc67b0f7a00a4c64ab79c2a6,
0x1abfd3529fd25dbfda33e460ce45fba3f99d7a256021f06196cf96211f551ba7de3da410cf7ecf8,
0x34fe4065b83799685ad744beb1fbcba77d6d33e914b8672fdd75628a899bd9576227e400bf451ceff02939d08a205323a6946f610ff754f0ad04e2f3e15709f05462951441ffaec508d462a3fe300ce367c1e98f7e7b5,
0x2bb8ad744beb1f607de60a2a2670744009ff9d0cc4228bbd60a1a906282bb389f45835b2aec4ff8bab,
0x7459456b31c0fa137098420e1e551f8adbc864aae5224a,
0x1de5d6bb46125ebd560260ca51e66e94a9a82534b42c97f0852611450a622670747b2a004ffc5257433a1ca2e2ae2868a8ca0a29527d0a229408c5138c9804f88bf,
0x34f7b24d0fe4176e5896d7ada94711193c98b25701fd142ee24931df,
0x1a7e53bcffb1129062fdd8bec9e5ff318e174c04654b02ce726183a29890e9e62f3ab98e625b505898d2860b8330bba23f9e696df31697ff5148fb31bb00eeef70d320183cd5c690682985b72261fdc818acd5863535c18f8d8555f36554b1a42631,
0x743112d,
0x1c04c7b59bad41,
0x1c05646a9c251cc2247b4a2e29dc9221070ff62aa4664ab46227d,
0xc99aac1707b4bef3eb3126740048c119f6e278baee17fc518602142d81650130c13e8c42b657f61ff0c1dba6db34108e3cc97,
0xc99a4d080c,
0x35dd9319ffe4c9265934db0694301fd19c77f464bb8310a01b808c04,
0xe3fa9f95eabf8edb76d9478c31c0aee443d75feb52a45cb081f0b01064f0f91f7b02d0190e31ff986119a4093122fdc82462f2ffa458c72c033071834c2c6153111882abae6c,
0x1aa1d8fafb274bdcaa142e403ee57f8ffe4ae3cd204ac207ae4131f090147d63fb,
0x380a5b6dd0b24b663de620033845013ff3d39d708c0,
0x1a48e0296db74291768becc7631a395352ae4621a53dc5189ec5b62b1abb231917a8dc9b6461641420e1fec5548cc9559c768a6be,
0x380a5b6dd0a45da2fb31d2464dd7aade62001e7d06528b940589f7c862b6c058b66a3624a300d5da4d3431aeb38268f36267018a86ca3551a80d6c6a93601ad368c6cc,
0x1a7bd9264b326ad0d49af72cb659365416c5b22e193d8c68e526fc959838c42fec,
0x3911c94654da6e139,
0xe88d931901d05568c7ae711b5b57657712711e10f2c7a83de1f664673b6bab,
0x3a93938e1f375440f,
0x35dcbfe57764e5a1b4675e396d964d5b9de3f42d7c9939f014ffd806de1c11051909b4208a070f5a92de6e4aae5224a,
0xd9a69ef5dc93a51fb203271b068f0a8f03cba3f8f537a241c1ef67e960fbd0a75a39337a3e95b2adeec44d0127d2dfebea406de1103b4428dc28b9404a4dac028a94e0a4853d2973588a6c53b,
0x2d02b9864024e2428b905693756413,
0x7286d40bbe53f8a3723aa1c3376c5ece4916528b77024c6782a64f82e6567caa7cfaa2763ef6f12e27bb7c3dd81453bb68a4664ab46227d,
0xe50f78db9493be8730d8c13d13648182da25c8fb01323cc0bc8eb043238623c8d98bf288639d40f033817c0ae04f02380e27c,
0x193ad3faefb5dd93b68ab2e1278e07f03b81af0e,
0x1c39dcee4eb279b3f64064e3945b91531f4123ec6480fecffe40a1f4904da02406,
0x327a93848f93549a74d2268533c99b4cc265532298c4c325fd2f27ed4a3a5392a8959e262640fe8a26516a8c946dc75096d77645320d92149516d94b54724871e989185b9e882c9b1d7b25d28581450fbc7a42466061828d94d064e621a1c3fb295660e29ce5fe3a828390dc26f7731f8,
0xd9269ef27a93dc9ab68126b64bb24193f4eb85d2d96d1f26ca82d8b6d7722e937b012d82c0bbe39861fd8621,
0x1484a475ec1214,
0x373d28dc92e87050db17945e94549f1265c39002a99c960ab5536276a8a467a3f126127d0a996ca29c3fe0a444e2281,
0x64f821b54029f54f4a7753a29c54dd43f928d6ba83d430a7a5931aab248a8cdc7923a909de4e1d243524daf9eb18ff61ff534298d4baa563f8a5732bf27d93f6f4b78f006,
0x356ba1fde22baf7fab02493890ecefc8391ed9e984823933eb08ecfcc236e1f769bb2dd86ebb732dfb,
0x1a1fc94683d430a7a5931aab248a8cca024f821b93fc9355009df52629f53b8a4953d276548ca774eb290d4e89d352029c53a0a3d53727314727f83fda9883fea68,
0xdcf4a3724ba1c1436c5e517a51527c4998da400aa674682ad54de2044cf42655050d04f3427142ddea33ce1b71fd87715c2a6,
0x7008d550c1887e4a32485b61cdd6e6ca85bc42f16f949a5bfe85779328093eca06e4fbd39416f4b78f006,
0xd9a2b95900938e1f08383e41f12c1f7917811ef6f51506220,
0x1b9eef4b78f006,
0x2d55c3a6012507284a8cc91e9352805b65aea4fab73484ade2492b7c287adfef7f28528dc92e87050db17945e94549f126636a9bea99d1a6ed9537881133d09954143413cd09c50b4988cf57b779c2a6,
0x7431248,
0x7529883647b500e257fad16d37f0ff62aa4657b782028d,
0x147253f251164b8c824251b985a4066e357eecea60533bcf699f167a1f0980862467d33e4c1c62f67e1f54c2c6393ef188a30062d67c18de0546406bcb9b19c662047f985577159647d39f3210bb1,
0x328647252ba9d358fab935543a3252b61d99a50f289dde6e6ad2b4dbc03a1070f59fca466f56b8d59bdde8a34ffc27d28089bb678b65,
0x7431284,
0xca2648f250,
0x16aa874650d4b5bc759356ff4249454a2e518f4ca50c0652303305b6475d8143275b99860a1e62128dbfb287060ea55b010a72bfd5ff5b8a3a8283b9921070f59fca466f56b8d59bdde8a34ffc27d28089bb678b65,
0xd3be51b67fb3b87464ad801bc7495d6cb64d39badb6f1eca8de542f0a1f05638f146eff3438dec58bf7af4a2deb0930c3050d54c9884a2ee657f6527d53e60e29821044ec80a48c245b0fec4f62fb16ca7ac566319aba84d918a1a645e84e6b8b771b0b7aa6caab3574368a6be,
0xd3be51b90eb3bd7aad01443b3ec9c728b02bad18f8ad6eb0781c4961e68f3d,
0x6cd1a35a8261f64e387c20e0f8af0ba8e1ef6f51506220,
0x3649ae24a36bd9492adc4a3a51f801bc72d96c9ab6dbc7ef2b087290dc59c7aff3bd8debef58c3050d310945dfd949f30714c108280a48c245b0fec4f62fb16ca7ac566319aba84d918a1a645e84e6b8b771b0b7aa6caab3574368a6be,
0x6b5dbcbd186024a3d25a66e94a8a1f25b29a146e07d438420d8bd51e53954ac262a1709b1409437525786bbd68d84be254,
0xd5fe9a94ee92d49264608fe,
0x687f49a9494a4e50b282,
0x6a2b12fa1b6c5de736749163374a0b09bb0ba3157572605d8a2fdfe0bf7,
0x16484a464175ae64c4996e3c21fd1861d24c5727de9ca5101925f6756024a1f06528f3374a3652a6a094a2c436d9a32579a52a50db20a004a7113729ec26284c281a1a09ca84ea9dbbd68d84be254,
0x343f948c82e4cb92da6a4a5b25701fd142ee24931df,
0x194bd3bf0cb0bc945b2a1611502b1f510e862b05dcaa1424e23e757cd6929834be1f20f887e63ef1ff0feb0c4413,
0x9ff6224bf782baffb01322d6023374c2d03d3073d91198c42,
0xd5fe9dd299ad768c19d580994914799bb25f83294a9a8250f94a94d2c01bd9a55949b122e6b74360e1003881899d09a131434140d09c4e577a54ee8d84be254]

def chainCode25 : Array Nat :=
#[0xca4687f29838f53ba5335aec3a498ae4fbd394d2032527294942943e496a8328f5802bea517b10949adb38da54f3a1b46880145294f44b2276156d099537434133d09d54177a13cb8fc50a2548cf566f15c2a6,
0x3291a1fca6325b4d494cca6f25701fd142ee24931df,
0xca70fff291a77e1be4cb28bbfc2c22feeca9a0d6a5ec7d443a18ac1772b2711f3abf87e43cd1ff0f5c8123e42098fb880a3fa,
0x6ac31129062fdd8be71e5ff318e262c04a50c171816330311b7e51fc618317db7f62062131cea291f6c03316dddee1a60f31b9ab8d206163206e44c3ed05dc818acd5863535c18f8d8555f36554b1a42631,
0xe02b2352664066f3f0891ed28b8a772495cdc2de8db80c26e,
0x1b83ca7ad2f266934d285503b9353f0c9ca08a7b286a9e0a38a7529429c8a64a6f29cd70f7a729f40048c119f6e278baee17fc518602142d81650130c13e8c42b657f61ff0c1dba6db34108e3cc97,
0x65221d194e1ffe53b29e9505b0694301fd19c77f464bb8310a01b808c04,
0x6cd15cac8049c6c618771f20f8ac8c3ffb968fec7d83dedea40b5506220,
0xd247015584afc598d9d522c936d8fd0019c2832940589f7c862b6c058b66a3624a300d5da4d3431aeb38268f36267018a86ca3551a80d6c6a93601ad368c6cc,
0x380a917646b45f878a6a49bf8f775951e9fe14baa404e629594869d03f8e9692b9a594b069612c69dc4b3277d2d29e2b974a8e460517dd4d579ecbad4ab23915c4348cd1b4706d80a8ab5f88f2d7c24228089c8493ba81298a304bc29954e0a204de27d,
0x1b24ca46543a1a951546725b62d6485aee45c8c36022d968e52a4c959838c42fec,
0xef51506220,
0x32a5d11b2624e471eb40510ecfb271ca2d68c7c5694aecaee254c3de1f664673b6bab,
0x1a5249ce8555afd1ad4130fb27195361f375440f,
0x69df2a5ae10746bb92a7d0da33af1cb6cb26adcef1fa16be4caa380a7fec036f0ed8428c420e1e551f8adbc857b6e5224a,
0x1a5249da8555afae564024e32a6b180f8f756413,
0xe50da8177ca7f146e47543866ed8bd9c922ca516ee0498cf054c9f05ccacf954f9f544ec7dede268df07b506c2de8db80c26e,
0xe50eae5bc562fc9e18c7727de9caaeefe8cf66ea0317ef86c609e42f240c16c85647d81791e6086474c4791c317e46cc73944d40f033817c0ae04f02380e27c,
0xd3be54b53db1487465534fe95568ab2e12ace07f03b81af0e,
0x605b2a6,
0xd3be54b73b956d9f8e3d680a21d9f64e3945de88f8b3f5bd0a75e6f47d6b655be147c7f64fabc7902b2195f8acc4ab87bc3e9680901b6de8e4583945c81c52646e6bb37f4536,
0x3668b59dacb4737441f1e87b73fbc81fbde02f256f0d1c559c1c8d35,
0xb557019874c024ac2a33247a4d2db25016ba5b9a4264fab78924adf250a50fa6b146e4975f5286d884a2f6d9a4faa7b1b4801d1a53904b2276a132a6e868267a13aa82930279c970a1448719e125587715c2a6,
0xe0334312b0,
0x28e4923c941e99019,
0x37fa6479c4b52980dc2241d746e538b156f6b82028d,
0x752980dc3c1c7a06d6b7193cad12311d760563e700e50dcfe593b7ab5c6acdeef4ffce19280a3049f4b65,
0x1a47a3729f9075c2d203371abf767530299debfe3da18619e8c043e118919f460e67c98bd9f86163eaee30fbc62d8c018dd9f064081539b1af262067198551fe60d5dc5376084ece73e160d756bb1,
0x8745aab2b1a5ade3ac9ab7fa124acb01b66695ad92f7752b67a624623af4a1d19e8c8c43533403601c519a29bc864bae5224a,
0x69df4f185e4ac9950b08a8158fa887431582ee569a43e757f0f8c79a3f31eb8ff87c24091f7904c7f4405,
0x64b525f,
0xca67459456b31c8b24b6cdd81f426e131a29bc864bae5224a,
0x39c494ce8b338ba3aacc42ce8fb4f695d492e95383ea6bc678a7ba00a4c64bb79c2a6,
0x1abfd3ba5335aed18563e57384395ddeaa45906566eca55a8250db20a004a7106229ec26284c281a1a09ca84ea9da4c64bae5224a,
0x32b7a1fd3f657071ea774a670e92bc897a032527285,
0xcade87f4fd95c64b5a95299193caf725701fd142ee24931df,
0x4e392b864f9ce6174ca9,
0x701591a933203379f8448f6945c53b49fc2e6f6b46227d,
0xdc1e53d6979335287726327a709472b312c0b23c8c17eef17a6daff8a30bb8602142d81650130c13e8c42b657f61ff0c1dba6db34108e3cc97,
0x43a32b795f1ffe57f29e960db0694301fd19c77f464bb8310a01b808c04,
0x6cee808388c0ace376b781c4961e68f3d,
0xcb0acef675c061d0e8555af81868ee9a5bdbdcfcb0e9843ebd47577af256f0d1c559c1c8d35,
0xcb0a8fc1d19625464e3f056bde5fe5921bd8b172391808b6cd102d96c9ac0b5b993eaf1e618287e430c436007f66f64c1d4ab2932029230916c48b9ad89ec5f62dba1b070c566319abb103918a13645e8686b8a139b0addc6cac9759c768a6be,
0x32c5a77cb0b21cd52a7e57aad015caab28f6747392f1f1e2b2057ba75fec8b9a956466020c9c7fec0b2049860824413312245881a405317983a0703fb31c98590183eb3112334c5abf731b97fcc80c037361834c40615,
0x3668b59dacb4737441f1d22c7dd4941ffdc6c812b081f5904c7f6405,
0x1c62d863014b6dba168bf0f12a335648c0d70517361527cd9585cded59c768a6be,
0x645d4d4b8a4b220a4918,
0x6c932c2d0d4b1658db96bb4d2b258f505b16daee45dbd7deb18625935ff7f620320a52a3,
0x36f0d1c559c1c8d35,
0x6595a23c06530ed01030d1dd34b7b75a31f0da52bb2bb8965ef707a83de1f664673b6bab,
0xd9a346b504965d28eadf4d2c89d9b375440f,
0xd3be5955c2c060746bb92ccd0da33af1cb6cb26adcef1fa16be4cb3780a7fec036f0e08828c84d8a04a1ba92de6e4bae5224a,
0x6cd16b3965dacaadf4d2c898f8f756413,
0x1bfae026474cdd,
0xcb2a59c80bc066a3e59f5059682033286d40bbe53f83a251b91d50e19bb62f67252899d624c6782a64f82e6567caa7cfaa2763ef6f1346f83ddb46f6b46227d,
0x659480bc066a3e59d2cfa82e50f78db949685ab25a3647dc961b3217920c85647d81791e6086474c4791c317e46cc73944d40f033817c0ae04f02380e27c,
0xd3be59553db14e03259d4fe967e8ab2e12d2e07f03b81af0e,
0x1a77e03259573b969d9f8e3d680d1ad4125976deab7d34a8f37ffde8d31f3f43ecde80fee9d79bd2050fa56cab7c28fb4049f578f2036430827c03c3094a11c8b07299145c81db9e46e6bb37f4536,
0x19015dc9e7b1897ef3d61198c42,
0x2cea90133c19bacf46723e3d9f47a667e6325be571cbe2cb551ff1898c0bd62310c42,
0x349164c491efe34fd3a1e77342ee08c599d0126d029681a39ce94752c429d6687b6f5484a309d999ad96b2031bf2fe1627a3318acc4262e3125eb06ae348241925e93049724b5259b917674129aa1b902c1b53c7486ac47d8e88d706861d01b08d1e39e36531507366a285c9aa95cad95,
0x148ec15dbf30287ae3d61198c42,
0x37117c7cb625aa7a66ad37a4f6a47b46e9f088e4c4267c91c5eb07d58c49f791fedf268933e0f6502a,
0xb26248f7f1a7e9d0f3b9a173a01d28ea58853acb82287b49196c1c6e5ae7114002425af08c266eaeadf1ebb1627aee6bdf2d94066762978f58348241925e93049724b5258c557674129aa06a42c1b53c7486ac47d8e88d706861d01b08d1e39e36531507366a285c9aa95cad95,
0x1d46491eb73a1796d40664128d048eb376dea90946140d5756bb1,
0x144da27149c1d2,
0xef7728d4d2ba2522c84041c583cb707ae3e1de45e0752a9a9,
0xe012b883fc96a0fc65b72ddaf5daea492909,
0x69492ddd5ec0e68638719574b707c63d9,
0xdba2d2f24bb006f66c5e526a5152a9cd6e8612668d1002a99c408ab5537426133d0d154142713cd26050ae5dc14467b79c2a6,
0x2d5596a60125bd6e896fd46648f49a9402db2d74b7393ed42a5c1bd284e14105315f8294649df99006,
0xcb534312df,
0x65c3a946aacb8b01b878b25eeea56c8de7a66e6ad2a806c038a3345379072ee0a2e5224a,
0x16aacb8a5c32e395aa93f176a2c3fba72389b7fa527323ce25a94c06e1120eba3744614e2c54e21b27348b82028d,
0x16aacb8696b78eb26adfe8492e2c06d99a5c72b538f40d949ca4fb5ba93064ea49af0da094656ce3fba89d390a204e69fc13a09584e9a5753ac9604eca58d3b89664efa5a53c572e972475d231a28c03a230a1b9fc71094b5cbae40691470785024a11e095048425f124aa77783bc054e0a344de27d,
0xedbb0cad5196a42f25c4ca8584540ac7d039a18e1c6f26afe1ec8f347c63d71f98f847fc3ef2048fe8826405,
0x32e5c33cb9b25b299,
0x34efa78cb521792e26542c22a0563e81cd0c70e2b069574b707cc3d91f90f8c7fc3ee2048fe8826405,
0x65cf2e564c6f7b25b299,
0xcb965cf2e9648483253cc9e97442e8e72ca9,
0x195cc97e25f293,
0xcbaa5ca7ff97355fda948cd193d6828e52ebc959838c42fec,
0xb2625d9bdeb8f56525d573d972e02657525b28db37549d03ea1c2232c5f4a284c0932a1709b1409437525bcd72ed372eda254,
0x343f9766f78e3d4d438fcbaa5cb4fe976cb82c8f230dc923f99c990bc85432cf82c4267ca374faa7b43ef1efe086cf8,
0x1a1fcbb37bd71eaca4baae7b2e59775eab0132bc28dc1959baa4ea1c4a55a834abd10d905cd680144660e20c588184c5098503434139509d53b49872ed372eda254,
0x65d92ea972d0ff7bc71ea6a4bbe0a501f48c20323bec0a5dc186100c6215febfb180860e,
0xa78a5d55159765e1e5e12e5933203379f8448f6945c53b92444614e2c54e21b27348b46227d,
0xcbb2a032e838f325e5e12eab9ecb964cd2c1a50a93949fb935260c9ca08a49286a918a38a432942900a64a3d29cd8dd464a2c3fba7232c32f1b23c8c1e2f4db28c2ee0a178c0bff4109182c42,
0x60a501f48c52863bfa335dc68c900c6215febfb180860e,
0x32e5a7f4baa5d92f06479c3e5e72669792031a9471d193cb0549ca4fc5da8b0fee9c8cb0cbc6c8f230dc923f99c990bc85432cf82c4267ca374faa7b43ef1efe086cf8,
0xd9decea7ff1f6ee62b7390de014b0c838b07,
0xe44a5e990e96a57aad01a3bbc9ef6f73f2c3,
0x1deee51b7bfba0bc2ea3b52a9a9,
0xd3be5e967f96a59de5eb6e897b59211875a55b294796da52ade5610e5ef51981b1c7aff3bd8debef58c3050d310945dfd949f30714c2e2891829c313d8b6c5f29eb158d5cc63a136462869917a139ae2ddc6c272ee0a0a486caab3574368a6be,
0x65f14ef97a6439aa54fc96a6417731680d1dde4f7b702bdd3aff5a948cd91759198099ea1ffb02cbfe40930c300c824413312183d22c40d3179858c1b038dc6185501862d31018ddcd8640,
0xef76875563a2bd1b77be3d9a458f8e9283eeb8d8ffd6103eb2048fec826405]

def chainCode26 : Array Nat :=
#[0xcbd28fd2d46a953f6fcf2f897ccbeaa0a8fca773241186b65964a93f176a2d513a880fe0958e2628b0fee9c8e26a93922c80aa5b48bb235a2fc3c535254723028bc1fb2488014465579ecbad4ab23886c9ce406914706aa4a8aa7688f2a80242ab68924ffca9dde0ef0153828c1378a644fa288,
0xcbe25e947e96a354a9fb7e797ccbeaa0a8fc9174bee0a4918,
0x32d4a77cbd34352f897ccbeaa3392db16c8b99216bb5b6230d808b735b2b02ca1e4fa30c14165f95ff7f620320a52a3,
0x65fbb9db34cb50ffe3edabfda03477793e01568ed29b9c5dc5ff920c40e2035e0752a9a9,
0x1deee51b7bfba0bc2e46481e4031fa8fa752a9a9,
0x65fb5dcbfe4b525fd6e897fde2ebb364846756956d851e8ea3d78504b732951ffb42c51b91ad0e37874ab822453c5185391418a06136272286aa74a2fbcd72ee0a2eda254,
0x34ef97ed9ae60147e38f56e742fbd1cfd6f42c5c8e4cde8a396cab7bb1113e96ff5f5de11436db384fb45b9ad003838a7209db5a9564b2760a2ce37c8c578a329caeb846f2301b1e686,
0xcc069df2fdb35b54c7f92d4c82d5fed01039ca36f7f43d71bb230fe88144132035e0752a9a9,
0xef76875563a2bd1b77be3d9a458f8e9283eeb8d8fe96103eb2050fdc826406,
0x65fb301405cb5351f302981d4165a080cb74532f006d40bbe53f8a3723aa1c3376c5ece4a5133ac498cf054c9f05ccacf954f9f544ec7dede268df07bb68b2760a346227d,
0xcc0add12fd405cb5351f301981d416997803ab96f158bf2d0631dab2609647dc961b3217920c85647d81791e6086474c4791c317e46cc73944d40f033817c0ae04f02380e27c,
0x1980d3fa9df2fda9ed8a65a9302981e8a919d305e07f03b81af0e,
0xd3be5a92fdb9dcc0660d67e38f5a03477793dedee9f4134c21f58fec814413203600b52a9a9,
0x1441220d430184,
0xa1425969a9,
0xd9a328d4d2ba2109084041c583cc2079b309dee0f607c3bc81fbde020612dc,
0x1ae20ff3479905a1fcb6edcb30aaf5daea492909,
0x6dd1697925d8037b362f293528a954e6b743093346880154ce20455aa9ba13099e868aa0a1389e4a5a285ca3c67b79c2a6,
0x1a1fcc2edd149a923dae96d92805b9c9f6a1530cb23ed1df99006,
0x5aaba3cc32cc36a1d30ad5ed0c4e8180e57f683879a3da,
0x1d1e1cc0e6e72638e621352f30ab1f50c4e8180e57f683879a3da,
0x16aacc3d95145e48ecc3991e712985d2d91c95fec06e1120eba37ae6ef8382028d,
0x330ba5b4c391c95fe6aacc3e88380dc3c1c7a06d6b7193cc423ae91860563e700f4a9bc36f80a495c6acdeef4ffce19280a3049f4b65,
0xb5566176e89873502b4b58f987d10701b666988d92f7752b6dde2462943a33d191886a66806c038a334535cd296e51eeda254,
0xd3be62590e6aacc1ebd55b9c86e8f725fbe1a3c0f0a8fe3cb20e0f62d6d2c3,
0x3668ca368f6e89be12120f088403cb20e0f62d6c3ebd47577a0612dc,
0x6b89a3c98957b25eac975bbb27d6f90ba5bfda3e627648461d6956ca51e5b694ab79584398a6e2ce3d7f9dec6f5f7ac6182869884a2efeca4f9838a6171448c14e189ec5b62f94f58ac6ae631d09b231434c8bd09cd7148c361651ca486caab3574368a6be,
0xd3be62b66bdcecc1cffe3edabfd6e721ba3dc320f0a8fe3cbad1da53738bb8bff241881c4061fbde020612dc,
0x3668ca368f6e89be12120f088403cb20e0f62d6c3ebc8c903c8063f51f4d77a0612dc,
0x1a77cc56b855dc983cc5add1317bc5d766c908cead2adb0a3d1d47af0a096e652a3ff6858a37235a1c475e95723629cc11229e28c1418a06136272286aa74a2f786296e51eeda254,
0x747950f98aa02c8115b598c51f8e3d5b9c86e8f70c83c2a3f8f2f7a241ccfd2c1f7a14eb4722de2ffab7bb1113e96ff5f5de168872fdb4d280a37081c406c01577a0612dc,
0x1db76195aa330739bcc3ce86b08d5ed0c4e81a3d57f2c0b7c23da1e10f8c7963f31ec0ff87c24091f7904c7f4405,
0x663386798d5106934d4ac2667aa532bfe975b012d82c0bbe39861fd8621,
0xcc6f47873039bcc3ce4cb0838e621352f63ea189d0301cafe5810f3560c3da1f30f8c7e43ee1ff0feb0c4413,
0x3c64df1659c2fe88250aac09424b06b3c859c2d07fa0b087e8ff22000d629b946aa710db29d1478a7751fa9e9484a7d522aa0149021b525888439b02d0e98f9a0603f21ec8ff87c64091f7104c7f4405,
0x2a8445a40b4434221,
0x29e2434a1af25012e69b84d0272136,
0xac1afd09ff5339fe6f2da82526293e63d9481ece8f83981d3,
0x198edc9263eafe581ac1a641932cb3a20879baacc580f9263c3d7540e8f94fca4e0e9a9ec398a7852629d5492a7252329bd486a6b5201fed47aa39,
0x1bddd3d4ea5321,
0x50d592809934dc26e139,
0x3949df2298b8e9c73e3971c78e0a4fac528653be1854f165882cfc11d659fd836a9c351e272547e116521273d48a9d252427554969d80e6a76c3a69de09784d2647be3d565d1afc43e41ebe8ff69e1d8,
0xa2d516e8b810f34f044a227,
0xaa1160d8a35196b2d3f6a3a50028f5409a83df106172c41670b41fe82c21fa3fc8800358a6e51aa9c436ca7451e29dd47ea7a52129f548aa80524086d4962210e6874e64b9481ece8ff69e1d8,
0x145a4a98435325,
0x661194968150a1ad3324c4ecc9b2c1327ca40f6879aafe434a1aad33323,
0xa1a725213277504d5a70138,
0x3308ca4ef914c5c74e39f1cb8e3c70527d6294329df0c2e5882cfc11d659fd836a9c351e272547e116521273d48a9d252427554969d80e6a76c3a69de097cca77c7aacba35f887c83d7df2a2783a01d50ea07603aed3b,
0x28b545b22dc43c224111889c44cd3d,
0x15422c1b146a32d65a7ed474a0051ea813507be20c2e5882ce1683fd05843f47f910006b14dca3553886d94e8a3c53ba8fd4f4a4253ea915500a4810da92c4421cd0e9ccaf2903d9df2a2783a01d50ea07603aed3b,
0x145a4a9843532b,
0x66119499956276659724996e5207b43cd57f21a665212e,
0x1ca4d70f84bc24e11f0894995d28c66f8f559746bf10f907ae89bdf2a27e5b9a8069d07403b21d4,
0x3bd445b22e254c21a69e0879ef2223,
0x664474c98465266507549971d6dad332fc4eccc32903da1e6ef9edd486d57cabe9a6e850df32bd1b0c9a9bd620dd07083a072b4cc1bcd8206ca6141a898c4d3a6453489954d0a66133c99b,
0x54d9324533a20cff4184501a86540ea16505284d41aa10,
0xa2d605a220,
0x3c114fb28d93dea3a3f9a8f5316a404c8a90d32aa464cc2925337b05527e2e53552cb57cabfd606b06ca40f677d01d2,
0xb40a662742d5e9d2a66589d5424cce668a04e27220f2933261f327407e49d31ff27588129d9209a77080a9df1fd27887dc3e31ed0f355fd6eac945b14272d37,
0x1df2a2783a01d50ea07603aed3b,
0x6611be4bacf227911c87e437216c71548c5e652f2957e30b3f046eaca36baa86d6ea8a3cc1028fc22c991521273c178a454e9265d4909d54cd292d3b099d0e6a76d3401d34ef268c25e9a699483555fc0db1e6ccd87ae3e21ea5af77d20d3d390361a180dd,
0x3be7434e4a55f395309ca142de085369c5d1c1c813869b04d41c413206f04b81b29df06a7073837c1ae0cf06382fc16e0af0538267f2,
0x281aa77d056c9e75b3ae2074ea875540e1d3103730821210a0858d57215909c84641fca6e53266f89d9968f866703cd1ebe9025b83cb99b07332bb6cecc6662f315989d66e2f329794abf185a02c3a9f088262c22e0b64e782f53a49974eaa6693b099d4eda6813bc9a3097a69a6520d51e1036f7d20d3d390361a180dd,
0xef9513e1d00eab4e83a81d9,
0x19846f92eb3c89e44721f90dc85b1c55231781858c6269c2feafe4d5285479b7280b3f0453eca364f786d4fe6a3c4c5a8fd322a4205e291532ea484cd292d33a1cd4d0074d3469a606a836e6743d71f10f52f25be6d3934d41bc0e5,
0xef9edd486d57cabe9a6e850df32bd1b0c9a9bd620dd07083a072b4cc1bcd8206ca6141a898c4d3a6453489954d0a66133c99b,
0xcce5ad388640d5078e9f64f3aa1d5503874c40dcc20848428216909c84641fca6e53267789d9980f866783cd1ebe9025b83cb99d0733909c83e41463134e3c24d55d177cc0d4bd603641ca0de,
0x77cf31f57ca77d0a0852d1c2771352d354ec83913ac0e04e9836d3a00d44e6a69d3929a44e2268537c99e4dba66cfe49984c2a655318991,
0x333ed424c7aaac3e1df1659d1043cd1ebe8f83981d3,
0x535485042968e36a00e0,
0x333ececa7daaf69efabd1fceaf298babc2646aee995abb2662aea99b98f6c147c2a4fc5ccd032603ce1ebe8f83981d3,
0x667c3cddf2298d47a16752e29013fe7f55219fe5328a46518a661492a364cda93036a99e527a8f1342a3f4d2290934ea459a029215f2a4b1e107347961d31ec40c07c43d4,
0xe21903b46db27a07085042520fe53729933e99fdc9263f341c99659c2fe88250a8f36e51342c4ecc7b29c3d8d1f0f2d49c1d31e107315f2a4c9a0292534ea464d2290d342a404cf28f5336a3a4cc28d932aa324c828b4fe8a26,
0x50a3a3806cb4d41c20e4,
0x19845f7d3896fd4df5e9136f7523f95d4530b7a34c65e893237a14cade8133179f4cdcc9f4da3e1b1c26874d994bca55f8c2d01610b11fe53f41ac0ab28d53de1b63f9a8f015ea3f05ba90817aa454cba921334a4b4ce87353401d34d1a6981aa0db9a22be55fe3cd1ebe8ff69e1d8,
0x29e2434a1aad33323,
0x29944ca9fd5320a5c3fa298d44ca68516d96b5053275266539137a3f96e073369e1d8,
0x535485042883501b5344,
0x34efbbb593d03442099cb5a710d33da14a0748593433a91d3103730821210a484641fca6e53268b7249a36f8e68fc7de3e4d237b83d81f08f8a64e3d4540a26f47ea7e69d29ec3b1568af01fed4736cc96e07594861d05230731492a4c,
0x1df3dba90daaf957d34de596af44d520dd07083a4d3b4cd348d834d082b933c98c4cda645330995,
0xe9078c9333df106111063cd1ed0f8c7dd882bca653b7d01d2,
0x6dd5928099b4dc26c139,
0x74839d94fb55ed3df57a3f9d5e53175784c8d5dd32b5764cc55d5336a84d82cccd49f8b94d54b2f2603ce1ed0f8c7dd882bca653b7d01d2,
0x3a411ed265132a7f54c826454b87f44c5a98d44c7f353428b53df65a4fb62deaf2168abc0586aee7f9abb06b2aeaa35542293036d333527a8f07c6a3f1f729087f4a45202a92081ea4b20107347ee1d31f5c0c07c23d7,
0xcc7288331bb27d3be9e3335584106e6927423a6d0bea447533a92078e9481ca2c6fa884394dd20cd2f2c134c9a6f13830a8830bf8f3542a3dab944d3b8fbc7c4d54b2f7b83d81f20fbb1057941f08f8a6663d45426fa15021d253f293d4f6a4c53c29254eaa46539290d4dea40535a8f4ff6a39,
0xadb29c280ca6a6ba919f230285afde9b65015ff2ee09f4c045b2c32cff8c425d5a30707e583,
0x331ba5b4c6669e739654c2e993cc9f64bca672352f3a65c999019bcfb31cd40a4d473aceba18a77427296b489a5f54c72ed38b0108017438ab454d06d,
0x663331bb744d3ce72ca985d327993f4e094cb2416d92f36a02dce4cc50f406147e0ea52a28214d2bf16669a86492b9bbe0292538b0113516a08a75e2e28d46789f4a2a26e2859ff36c24fa,
0x663335247e48ba9a880091833760a522c,
0xcd4a8fd319a4d23f0e2322e6482db2c5cb73d102d94a1eb7c27d147d6fe5052951434a6851cb334d4ca2f9ba7b2e8037c1671be45e458b780b6300a058a0c631463159ed02993518a9a218eb88061abcd588c04659ae8d706863481b10d8468f62a9b298a9bbe3551aa4d6c6b43601afb698d68,
0x19a957166a950ecee53a37d875240e1d6503b885c436fa9aa564f40d4cf9607308d216f847b43c21f18f2c8403d8b8dd9187ff72d1fdde020612dc,
0x1a77cd4b21d354adcd5fa6aa740,
0x901082640a,
0x5035a44b35e90cea94f53a91d30e9b3083a1de2d0114c29a4906d611357206e53268b7249a36f8e68fc7de3e4d237b83d81f08f8a64e3d4540a26f47f2dc53f34e94f61d853c07594ea1d053907314dea4c535a924ff6a4651ca90d47aa40,
0x335840d6912cd7a433ad9d65ad27553a61d3661133c3a18f36f16808a614d24836b089ab903729933bc4eccc329da4096e0f2e6741cce42720f90518c4d38f09355745df303501b40d969a83801bc0e5,
0x19accd610350b39ab514a9eda433a61d366113383a18f3744934920dac226ae40dca64cdf13b32dca769025b93361e587332bb6cecc6662f315989d66e2f329794abf185a02c3a9f088262c22e0b64e782f53a49974eaa6693b099d4eda6813bc9a3097a69a6520d51e1036f7d20d3d390361a180dd]

def chainCode27 : Array Nat :=
#[0x19ac20726b281dd22570a6b542f6b4efae67cd02a742069aa63fcb27e416aff50edf64c2348548b57c908078441b1e5ac207b13571f08fbc7f44061fbde020612dc,
0x333e99fdc9263f341c99659c2fe88250a8f36e51342c4ecc7b29c3d8d1f0f2d49c1d31e107315f2a4c9a0292534ea464d2290d342a404cf28f5336a3a4cc28d932aa324c828b4fe8a26,
0x19accd6348953db14d93e6b542f6b4ccf960735b9ae0f807d63d61fb8f687c83ee1fd5a92fe13179a49cde178ca8,
0x3a44b35e90d03535840e4d6503b35db3f63f6a4d42ca1e4d72a09308d2151e95f34791e151e079747fb9168259213573ff8fac7f6406c01577a0612dc,
0x19ab202e6bd5013a16772afc740d12325d011bec3a92070eb281dc42e21b7d5a41d21cd307889e2c505f7d3896fd4df5e93897752e255d478937a34c62536f449914aa5e8532a959bd071e2f3fa7ed3c69f6667638d3e28674f6184ca5a5b110794a4b78f3542b2cb4b90f694243e35078fb94183fa504902940c1680b08588ff29fa0d6055946a9f00db27a54787ef51f816d48406352281a549095f525a58839a9650e9ccd92d03d74b58f852dc3eb0400fdc10a406bf8108729a40f2018fd47d36eb1e18ee95e883841ca0eb19a08a,
0x66bf356405cd7aa02742cee55f8e81a2464ba0237d875240e1d6503b885c436faa694d531fe0fc2c9f3331f2aa132bca63b4d29714bb55a3faa95aab29943f8d56133095caabe9faaada7db1c69f1433a7b0c2652d2d8883ca525bc79aa15965a5c9424af95078f094183cb5048f6140c3e40b38fbad4e3fab5310294629f651b27c036a9e951e1fbd47e953521256548a068524257d4969620e6a5943a73364b40f512d63e24b70fac1003f7042901afe0421ca6903c8063f51f48f7c7a43c91e00ee95e883841ca0eb19a08a,
0x66c135f9ab202e6bd5013a16772afc740d12325d011bec3a92070eb281dc42e21b7d5a41d21de7545a9ff513289d4087f4510281d3207f050526552b0a0de3c28434fca13d3ea85b4f8a19d3d861329696c441e5292de3cd50acb2d2e43da5092be47c6a0f1e10fb94183cb1fd28247b040a5030f842d03eb0b08fdd3f64064fb104d3e0b084f4906cfde4214a990680c4b07034903d2be4034b10fd52ca3e94b40f792d63d54b70f241003c00428ee95e883841ca0eb19a08a,
0x19b0a8db8eaa4f9ab576e6bc742cee53a0e94752c429d677d01d2,
0xcd7f48966b9af1d0a854759c429d6a85a74a9a54c1c79a3ce4418f08308af950ccb2d42c9aa509a69d4209a4506a68541499e503a66d40899850026553f69914fb262d3de7f3,
0x34ef98ccd5ae7735e3a150aae355049a5528d60673721432a084945ea7065c9920bc35dc65c1790bbf5bbadb17965955be2dccb44b7f28796b4a3e5b7a124d826c43d91f18fb87f440a9b18f5c7c23ebc8cdfc0840421485a3988345aa293ac1cb6a53220716f4a7290646e3a18b165042c99434b405182d4142cb665012dd93e8b82b656b21ff0b7ebab2dcaec4b625832d31628b3a592,
0x66c8d5c,
0x66c8819,
0x66ca492,
0x66cccf3,
0x66ce487,
0x66d0cfa,
0x66d247b,
0x66d4cfc,
0x66d87de,
0xcda66ccefd,
0x66cc7bc,
0x66d47d5,
0x66ca493,
0x66ce488,
0x66d6472,
0x66c891e,
0x66cc7ba,
0x66cc41b,
0x66cc7bf,
0x66d247c,
0x66c892b,
0x66c88e5,
0x66c890a,
0x66cc7c1,
0x66c9072,
0x66cd08e,
0x66c902c,
0x66c907d,
0x66c9079,
0xcda66cd07a,
0x66c9080,
0x66c9175,
0x66c9178,
0x66c917d,
0x66c917c,
0x66c9171,
0x66c916e,
0x66c9174,
0x66c9179,
0x66c917a,
0x66c9173,
0x66cd16d,
0x66c9170,
0x3a45671e2c68e3071be24dc9a247e57fc1ec99ef36f,
0x5a04f4c6a9b446170ca739c1d0e85571aa824d2a946b0340d690a9cc4241e1108079d3761ed2c207c7386c43a3407dd37e1fd4de4814412,
0xbd32723385,
0x34ae7a6327a837a1db95b25ec1c73ac24ce4a6f6ce39c6ce40f4d3783dacddeb3f767d4b3840f655ad6894de520ecdd242b1226f48c5248363d6eeb656801a18a3cb6d5953108a54b733ff14d32af4257543a1894c8f0,
0x1a573d3270b386c43addeb1e8d09bf4de6e56ce39c81e9a6f08c54839ed56cac489bbadb5b1ecf85b99a1a8e250f6215f10a367fe3f291e8a5050424294c8a1a49029c945da00ea87432ca894c8f0,
0x39ba7b2d098531434146d09c4f9b0bca3aa76eda254,
0x1a572ddeb1e28e5dc1ff851eb72c214e56a72504ce5a3073d0583,
0xd2b9e987fd9c2ce1b49ccdd9c9b5066f48d047e8a696ef37e5dc0a38a3d37914150927288099cb52f1bd6d8f7671a1b2d87fc46009dd6cab725b6e2537b2532a4009da72a280,
0xbd3272e8089bdce4e71a80b,
0x6e57831c0854426e78d17081e926df5aab85ba52f5247a3f4dcd0f9a7ce40fb3d894d3755951eb9a008132484e2890a917,
0x372b9cc20026e745fc58e3467327a2ab74ded188479a2740d671d3799c49ec209ef8f,
0x34de9ccd5ba6e772b67262c71a24799bd9e8a73538e9c44de4f6104f,
0x372b4004e67578ce4404cded1887a65e3af0d7567b55e596857633772d6aee59f05b75df9f4cb2a7dc2cf9f96e0d39b409cdc52107b12c5bb3a6de5932c1b3dcb388ff6e5b7ed9fcb2a23b3400904491,
0xe08a6f6bc3aebe77748b37e3da4e391ff37766eaee19f137a5dfd1c4a1e5953ee3b30a3659f3f29240a505ab68014c8b6ab2a29c96f736258ccb660c8a1aea828b9299d0c8f0,
0x73bba469ce9e6cf4a7b39bccdede99832bb56d34a027fe4605c326fe6866a4a45db1f07b,
0x673b379c114ded7875d7ceebd319ba79b6a0cde8f4a29a2879ecc51d7c99cf5c431b8bb983a426177e7fe2caec04b3ec499bf945cb5691728696d66fa5052deb63e1144fa3432d9500e8c62c596a0b265b32ce16ecb4c5c12d8b590b725bf,
0x19ce3d3292372b404cded78ebc35e5d75e73b379db1ce7d9c98b16f941c5d988ff48b9241770c4f6802efd8acb2a2ca9a8cb3e6ac2d59ae0b6a6c22deb7ecd957052c5a01da16c484989a4094d588cfb1af6fb64ab,
0x73bbbeed22e2c7825bedcd39ff851f074,
0x1ceeefbb48b8b1e096fb5a827b19bcce86978f586a4a45e0e3076483a3c0d0d03e6c78a2a0f7074,
0x33a2ceeefbb48b8b1e096fb734f4e1a37ba78a607fc29c2d94a7a4fa6b11404a7650b29b1454a5c524,
0x19ce3d32923bee3d35cacf6b80fe091ec66f3b63624dedeb7d3a39cd586f7da7fc4602d94d0c4fa34894158aa50d350945cd54e8635b23c0d81076364245cd9c68f6b43150d986a03631aa4d7c6b4,
0x39dddf76917163c12df6d244f63379db1b5069797b7adf4e91d71539282d34118b07148b9a420eec554989a84d6a6aa3601acf68c6cc,
0xce8e74a7fe,
0x674cd4b,
0x674c80c,
0x674d374,
0x674e330,
0x6754327,
0x35d5a841a8eb7cb73a2b564ef7f42583f1a4055ac5546f9a84d6a6aa3601acf68c6cc,
0xcea67573a840567b36b660e,
0x3bef9d5ebba75a505a682dce833a27d1d426ded107b9d6230c54e298,
0x33ab9d4cea35dd8eba594eb6c12c5ca3b14169a0b73a0ce89f47509b7b466b6a6227146f2314d5c5a135d16b4d885b7adf4eba6f28dc6778a626f8f6567cd7ba0e2cf89bb9ed19d6ce39bd965670259f400a318b565a87de5d8e0245bd2dd8a8cb822956b20a20b7e27c2dca2fcb625832d31630b38593,
0x19d44e0a75d379,
0xcea6a2ba27d1d5094a0b09ba684ebd9bb3b09c3c86d186e8714c149639e801,
0x6a2ba27d1d50971aa2919d8d2a7375a00296e51efde26e13e8a35ed0eb81531ffa0e8e9e,
0x1b9ed09697b8d0d866ed68a93b2c1952a7374f65d006f82ce27fe9d6a302f22c4fb8689c98ad916140b17322a28c6301a90d44f6814c318cd5e6ad1532370d746b846f1a80d89bf23549b28d6c6b43601afb698d68,
0x33a89d5e91d19f528a8f202a03e800b6a1404ffc8c07c2eba377ef8e4700ad1f4c2bb,
0x19d5e9210014e59186b077e1515a380ab639f08514c8a62769710c70160c5107febb12305186ece,
0x6757a489186b077e1710c70160c5107febb12305186ece,
0x19d44eaf49101fa48a33ea5151e4055a31001515a3850969cb3b54009495d0ed4315740185442999db5b50a028c046e237d8906a335b9a40d586c262a9ad4d946a13601aa8d906b3dfb35a0d8c6cc,
0x674d3b3467a002e7b42528e3ce5e2f46428c0958a17b0cdda89e45002859dbc2705187fe,
0xefbe0ea8c3,
0xe922ae1a1de48d9b91fcd529bda3f205679a38f42e0f4f0bc6539ed59507389bb9ce8e86cf83a29d34fa674f3aa9f70eae75c3f2ba49a04d6967bd0a503d36f40ed0b5aac7b140e50c485937940dcd28e80428581a06b4844242102be66ec3c25840f388243da2048f8c7fe3ee]

def chainCode28 : Array Nat :=
#[0x74913ab9d42db27668009b9c8c203e8cf66edb899c8bb85e3e42d77ebcbc852f1181737c2d098619f25ad310cdc0b6efec9b698390153b8286d54ec2f656d5acee59213ba9c4964cf6859c9bbd67ebf6e92c9acdbc9207b16801e9f3eadfb,
0xceaf48f3a8a7c5136776528b8b20026e723080f94359bb4dbaa9b391770bc727d4eb59d6bbf5e5ad959e0bc43fe4ee66f85a15d5b2419f25ad5d8ceea6e05b72c1965671336d2c6167cf685932d5cddcb385b567c16f6e42e92c9acdbc9207b16801e9f3eadfb,
0x33a8a49aee177f5169b9f246cdc5959c4967cf685ab9bb96d59f05bdb90ba4b26b36f2481ec5a007a7cfaa311bf6babe2a164cb0658c,
0xce9a757bef9de4dea8bf440b371ffebfba1d918407d19f4dba9454790153bd6a94ded1f902b1f89e68e3d0b83d3c2f194e7b56541ce26ee73a3a1b3e0e8a74d3e99d3ceaa7dc3ab9d70fcae9268135a59ef42940f4dbd03b42d6ab1ec50394312164de503734a3a010a1035a4221210815f33761e12c2079c4122048ffc7df35c1f0c0e47b03cb,
0xcea600cfcc,
0x3a489d5cea2a2b3beaff4ef26f4cdd9c64dee70537983dd366e55a3a3ffce2d0033bf,
0x2bb83fe23073d0583,
0x500337a3ffd2aadb029ca1a0a4762bb0bca3aa76e5224a,
0x77df3ab9d356ba77d58f9de4de99bb3829c64e0e6f337b83dd36689f485c736c3376b4549e04e3e13d3c2293145ca1d8c0c6aa2fe78228c,
0x748f3bc9bd517e88166e9df4f0d0269189c39ed26f73773cd33e0f4f4719b71ec6f8936f3f291d99eef2b,
0x67887fd,
0xcf1348f019,
0xcf137dedf9,
0x678abf7,
0x678cc5f,
0x678ec4f,
0x33c89e3e91e750fe1,
0x6792c63,
0x6794c56,
0x6796d4d,
0xcf2e7888cc,
0x33cb9e3cf1278d380,
0x679ac5c,
0x679ec42,
0xcf4678c6ae,
0x67a4c49,
0xcf4e7926ba,
0xcf5278e690,
0xcf567986c4,
0x67acc55,
0xcf6279a6a4,
0xcf6678c6ac,
0xcf6a7a66b8,
0xcf6e7aa6c2,
0xcf727ae6ca,
0xcea678d3c44044ded9c738d4004e119ba79a,
0xcf7a78fa479e84f1278d04a,
0x67be807,
0xcf7e79c381,
0xcf827a4686,
0xcf8a78e68f,
0x67c6c54,
0xcf927b06a2,
0xcf9678c6aa,
0xcf9a7b46b6,
0xcf9e7b66c0,
0xcfa27b86c8,
0xcfa67ba6ce,
0x67d4d67,
0x67d4d68,
0x67d6818,
0xcfb27d26cb,
0xcfb27d26cc,
0x67dad50,
0x67dc817,
0xcfbe7d06c5,
0xcfbe7d06c6,
0xcfc27e23a4,
0x67e4816,
0xcfce7ce6bd,
0xcfce7ce6be,
0xcfd27ea3a2,
0x67ec815,
0x33f69f94fba7d6ee1,
0xcfde7cc6b3,
0xcfe67f03a0,
0x67f4ade,
0x67f6814,
0x67f73eb9f74fca7ecd8d,
0x67f73eb9f74fca7ecd6f,
0x67f73eb9f74fca7ecd8e,
0xcff27fc39e,
0xcff67fe367,
0xd0067f4361,
0xd00a7a039a,
0xd0127fe366,
0x680b0b4,
0xd01a80636c,
0x680eae6,
0xd022800371,
0xd02679c38b,
0xd02e7c2380,
0xd032814378,
0xd036800370,
0xd03a80c36a,
0xd03e7f6896,
0xd03e7ec897,
0x340f9f94fae7dcee2,
0x6820a4e,
0x1a08d04a8261d2]

def chainCode (i : Nat) : Nat :=
  (if i < 1344 then (if i < 672 then (if i < 288 then (if i < 96 then chainCode0 else (if i < 192 then chainCode1 else chainCode2)) else (if i < 480 then (if i < 384 then chainCode3 else chainCode4) else (if i < 576 then chainCode5 else chainCode6))) else (if i < 960 then (if i < 768 then chainCode7 else (if i < 864 then chainCode8 else chainCode9)) else (if i < 1152 then (if i < 1056 then chainCode10 else chainCode11) else (if i < 1248 then chainCode12 else chainCode13)))) else (if i < 2016 then (if i < 1632 then (if i < 1440 then chainCode14 else (if i < 1536 then chainCode15 else chainCode16)) else (if i < 1824 then (if i < 1728 then chainCode17 else chainCode18) else (if i < 1920 then chainCode19 else chainCode20))) else (if i < 2400 then (if i < 2208 then (if i < 2112 then chainCode21 else chainCode22) else (if i < 2304 then chainCode23 else chainCode24)) else (if i < 2592 then (if i < 2496 then chainCode25 else chainCode26) else (if i < 2688 then chainCode27 else chainCode28))))).getD (i%96) 1

def phraseCode0 : Array Nat :=
#[0x4e9e757,
0x5952739,
0x59f4cfc,
0x4e8a74f,
0x56f0b7c,
0x4e72745,
0x6174ca9,
0x616b0b6,
0x56d8b73,
0x61670b5,
0x59e8cfa,
0x56f8b7f,
0x4faa7de,
0x59f27d5,
0x56e6b78,
0x4a54534,
0x4a64539,
0x5ac2d62,
0x4a6a536,
0x4eb8759,
0x4eb275a,
0x4e9a755,
0x5828c16,
0x4eb4d69,
0x4ea4753,
0x4eaed02,
0x4eaa75c,
0x593f0ba,
0x4e9474b,
0x4c5e639,
0x57fcc04,
0x4a7453b,
0x4e8674d,
0x4a3c52a,
0x5808c0b,
0x4a50f39,
0x59c8ceb,
0x503874a,
0x4e96d56,
0x4ea681e,
0x4ffabf7,
0x59f07d3,
0x5920c98,
0x59d6cf0,
0x59510bc,
0x4e6eca8,
0x6061039,
0x59d4cf0,
0x5508221,
0x4c6e640,
0x581ec14,
0x4432a84,
0x5ccaa9f,
0x4a50532,
0x4e6e743,
0x5536267,
0x4a1e51f,
0x5756bb1,
0x4a36528,
0x5540279,
0x5950737,
0x5016c9e,
0x553e276,
0x44f2285,
0x4fb87e5,
0x4a1e51b,
0x5036740,
0x5aac81b,
0x4c4862f,
0x4a3e52a,
0x4a76535,
0x4b5a5b7,
0x605b030,
0x617871e,
0x59bace4,
0x6178ca8,
0x4a7053d,
0x4a7ad61,
0x56f8529,
0x44c0a9e,
0x4f4c7b5,
0x5ac453a,
0x4d746c4,
0x4fa67dc,
0x4f82cf9,
0x451427e,
0x4a52534,
0x59e6cfa,
0x485881a,
0x4b425ad,
0x4a2e526,
0x56fe534,
0x4fa6df2,
0x5816618,
0x4a60538,
0x4e8e751]

def phraseCode1 : Array Nat :=
#[0x450af68,
0x58c0c63,
0x4e80741,
0x594e424,
0x4e6c428,
0x4e8242c,
0x4d5c6ba,
0x4c30621,
0x5930c9f,
0x5010c97,
0x6170420,
0x553c539,
0x4b6a5bd,
0x5816c10,
0x4c4262d,
0x4f6a7c2,
0x5e72532,
0x4c8c642,
0x4a64260,
0x5790bcb,
0x4c86646,
0x5772bbf,
0x48483cd,
0x4a5a52e,
0x44c0256,
0x5762bb9,
0x4ffcc42,
0x5e50f29,
0x58bec63,
0x592ec9f,
0x578ebcb,
0x48403d7,
0x4a4e532,
0x5e52f2a,
0x5e72a9e,
0x601652d,
0x4c4662f,
0x4e3c71f,
0x4c80d05,
0x4f7ecf8,
0x4b565b5,
0x4f687c2,
0x4a4ce86,
0x56ca7fc,
0x5a9680c,
0x4a72256,
0x4e8042c,
0x5a04743,
0x5aaa417,
0x5814618,
0x5fd860e,
0x5820c14,
0x4a1a517,
0x4a60e87,
0x4a64a9e,
0x56e650f,
0x4a4c530,
0x56f6b7f,
0x4c42fec,
0x5be47dc,
0x5e54f26,
0x58a0c56,
0x4ff8bab,
0x5808bfd,
0x5a807ff,
0x56eeb7c,
0x4e78747,
0x4e52ca9,
0x59ee7bc,
0x4c1cc04,
0x56f051e,
0x5884c49,
0x4a36f39,
0x47ae3d4,
0x4d846ca,
0x4d706c2,
0x479a3cb,
0x59207ff,
0x593071e,
0x4b3e5ab,
0x4fcadc8,
0x56dab65,
0x47c23de,
0x4a3e527,
0x5d0c530,
0x5026cef,
0x5930c90,
0x5034850,
0x589ec56,
0x4c7463b,
0x4c7c643,
0x49f4b65,
0x56e4b78,
0x64e32ae,
0x5a5ed22,
0x5a94327]

def phraseCode2 : Array Nat :=
#[0x5892c50,
0x56fe51e,
0x4a702ad,
0x5788bc8,
0x4a08510,
0x5014c0a,
0x500c8fe,
0x5a44d25,
0x58065ff,
0x5000cdd,
0x5002841,
0x592ec98,
0x4a0850d,
0x448624a,
0x500051e,
0x455a53d,
0x5ed02a6,
0x4850af9,
0x4c6a63e,
0x4eb4753,
0x4ffeb77,
0x5a96330,
0x4ffe8c3,
0x59c87a6,
0x4a2a24a,
0x4e3e711,
0xc2ce16b0b6,
0x167833d19f4cfc,
0x13a29d3ceaed02,
0x139c9d14e9e757,
0x13e133e4faa7de,
0x16549ce4e8a74f,
0x13ae1d64eb4d69,
0x185d32a4e72745,
0x8865508221,
0xadb16e6b78,
0x15b9ade16f8b7f,
0x13a69d54eb8759,
0x130c1890c5e639,
0xb03d828c16,
0x164fc2e9952739,
0xb3cd9f4cfc,
0x13feafdd7fcc04,
0x13e0b3e4faa7de,
0x164f42e9952739,
0x139b9d0ce9a755,
0x15bc2df0a52534,
0x13a51d2daac81b,
0x139bb2a217871e,
0x129d14eca6a536,
0x13d31ed4f84cf9,
0x9ab8d746c4,
0x988cc5e639,
0x1287947ca54534,
0x154cb99553e276,
0x9ed0f84cf9,
0x129c14f5ac2d62,
0x185e32a0e6e743,
0xb55482e410,
0x167c1f4cfb87e5,
0x181ca070e9474b,
0x16b0b588a7453b,
0x1605b041828c16,
0x1133aa804f2285,
0x15b62dcd6f0b7c,
0x15e21684b5a5b7,
0x9efd9f07d3,
0x17943ca5e54f26,
0x9cdd9510bc,
0x131698dcc80d05,
0x9ae0d846ca,
0x12cf96acb6a5bd,
0x11300958498a99,
0x130c1885fd860e,
0x16549cf0e8e751,
0x128d94a0a64539,
0x16b4a074ea4753,
0x13ac9d69ad281d,
0x1677b3d19f4cfc,
0xb3759c8ceb,
0x13aa9d70eb275a,
0x13a19d34eaa75c,
0x15bc2df16fe51e,
0x15fbaff9808c0b,
0x8a284fc273,
0x9f019f07d3,
0x1409316d8c0c63,
0x98e8c76d65,
0x129314c0a7053d,
0x113989ac4c6259,
0x943ca36528,
0x1135898c4b2a9b,
0x15dfaf11790bcb,
0x131f190cc8c642,
0x17f61839808bfd,
0x4c62632]

def phraseCode3 : Array Nat :=
#[0x98d4c7c643,
0x4d586b8,
0x4b765c1,
0x4d20c55,
0x4a2e50d,
0x4a7653a,
0x155009e450af68,
0x905c820407,
0x1405b27a174ca9,
0x5aced68,
0x1624b1418acc5c,
0x4a16254,
0x13fe2ead762bb9,
0x15bc1478a54534,
0x16811d0ce9a755,
0x4c2c622,
0x949ca64539,
0x4d906ce,
0x53be9a4,
0x53b89a1,
0x53b299e,
0x53ac99b,
0x53a6998,
0x5c84d25,
0x5826c16,
0xb241930c9f,
0x5920298,
0x131098b4c6e640,
0x4b16596,
0x4a48243,
0x4a0a504,
0x4c3e616,
0x54e4a6f,
0x5498a13,
0x5492a10,
0x548ca0d,
0x5486a0a,
0x5480a07,
0x5ad4d6b,
0x5ab6487,
0x98b4c6e640,
0x94e055a53d,
0x990cc8c642,
0xb52c660327,
0x1607b05182c7fd,
0xadc8ffcc42,
0x9d2daacb02,
0x129d94d4a6d00b,
0x140d9d00e8242c,
0x890ca2a24a,
0x41b40e0,
0x54f0a75,
0x4d966cc,
0x4fc67e9,
0xaf0d790bcb,
0x98dcc80e6c,
0x4a0225f,
0x4f34809,
0x55f281a,
0x164c327e174ca9,
0x552aa99,
0x5a8028e,
0x4c1c616,
0xb1598b86ae,
0x5502a49,
0x54fca46,
0x54f6a43,
0x54f0a40,
0x54eaa3d,
0x54e4a3a,
0x54dea36,
0x53b89df,
0x54fca7b,
0x9d68ea674b,
0xb24193071e,
0x9cece8e751,
0xb0117fabfe,
0x4c74d65,
0x16541cdce8674d,
0x128f94a96fe534,
0x5cb2e1d,
0x4c56635,
0x4c3e62b,
0x58aa6a1,
0x162b31718c0c63,
0x542c9dc,
0x54149d0,
0x5c207b1,
0x16b114e8a76535,
0x44a8501,
0x9478a54534,
0x44b8a9b,
0xadb0ffabf7,
0xb3919d67b4,
0xade16f8b7f,
0x6166745]

def phraseCode4 : Array Nat :=
#[0x50267b4,
0x98358065ff,
0x59f07bf,
0x94a0a64539,
0x4d8a6c6,
0x522ac0f,
0x44bea9d,
0x44a825f,
0x129eb585ac453a,
0x98bcc72d49,
0x167c1f4dbe47dc,
0xafdd7fcc04,
0x4f4e79a,
0x4f348dd,
0x4e3641c,
0x55fc3c2,
0x51c828e,
0x4d466af,
0x4d546b6,
0x4c2c60e,
0x4d7a6be,
0x59ee7d1,
0x9abcd746c4,
0xb13d8ac6a3,
0x4f6279a,
0x2b6c5b9ade16f8b7f,
0x13ae1d64eb4d6940e9d48ea681e,
0x2cea67833d19f4cfc,
0x2b7e5bc2df0a52534,
0x4f4c7b53e133e4faa7de,
0x59c8ceb67833d19f4cfc,
0x164fc2e99527393a29d3ceaed02,
0x164f42e99527393a29d3ceaed02,
0x13feafdd7fcc04605b041828c16,
0x139b9d0ce9a7553ae1d64eb4d69,
0x6174ca939c9d14e9e757,
0x6178ca839b9d0ce9a755,
0x140e9d48ea681e816c0c207281c,
0x2813677b3d19f4cfc,
0x5772bbf5e21684b5a5b7,
0x16811d0ce9a7553ae1d64eb4d69,
0x13561ae0d846ca,
0x27296549cf0e8e751,
0x154f14e44ac24c54cb99553e276,
0x15fbaff9808c0b30c1890c5e639,
0x1405b27a174ca939c9d14e9e757,
0xa9ad4d87fb,
0x16aa905c820407,
0x5010c9764fc2e9952739,
0x224328a8928a16254,
0x153c29d54e4a6f,
0x153f29ed4f0a75,
0x27c067c1f4cfb87e5,
0xc0c207281c3a51d2daacb02,
0x13641b39aced68,
0x262131698dcc80d05,
0x129c14f5ac2d6229d14eca6a536,
0xb3759c8ceb67833d19f4cfc,
0x1420aa3d52aa99,
0x12858950a0225f,
0x4c5663531f190cc8c642,
0xa7653b89df,
0xa02981461831218bcc72d49,
0xb52d018918,
0x13ff3109892c5062b31718c0c63,
0x13fe2ead762bb95dfaf11790bcb,
0x9684b5a5b7,
0x13a19d34eaa75c3ac9d69ad281d,
0x51fa909,
0xabfe170420,
0x280b64f42e9952739,
0x16aa905c820408,
0x110caa104421d1,
0x47bc3d4,
0x128f949ca64539,
0xa9c94dea6b,
0x548ca43,
0x4c50d4c,
0x27bf67c1f4cfb87e5,
0xb85d78ebcb,
0x98ecc74d65,
0x44ac24c54cb99553e276,
0x2b6c3feafdd7fcc04,
0x56dab653fe2ead762bb9,
0x4660c0a,
0x4e2271f,
0x273765442f0e3c71f,
0x50103fd,
0xb875a44d25,
0x66e136d,
0x2c5662e1ab8d746c4,
0x5a2ad16,
0x987cc2c60e,
0x13ad1d4ce96741,
0x5498a49,
0x4c32621]

def phraseCode5 : Array Nat :=
#[0x4a54528,
0x502692a,
0x15d5aec5772bbf,
0x4a1a51c,
0x49f47fe,
0x897d53a272,
0x48e27e5,
0x164c327e174ca939c9d14e9e757,
0x2c9064c327e174ca9,
0x128f14a96fe534,
0x9838c2c622,
0x4a3650d,
0x4bfec03,
0x481e402,
0x5cd4cea,
0x5ab6813,
0x8a99ac2d62,
0x5a9280a,
0x250f28d94a0a64539,
0x9f4dbe47dc,
0x9a418aa6a4,
0x56d8b735bc1478a54534,
0xadcd6dab65,
0xb3919d67b43e133e4faa7de,
0x9cd8850af9,
0x9c7a178ca8,
0x551423c,
0x120b904080e3fd,
0xb13d8acc5c,
0x987cc56635,
0x5abc822,
0x9f68fc67e9,
0x9ef19ee7d1,
0x4faa7dc,
0x93e96ca7fc,
0x589ec563519abcd746c4,
0x5012ce3,
0x4e9a7553ae1d64eb4d69,
0x15b62dcd6f0b7c5bf9478a54534,
0x5c00b6c,
0x89504bea9d,
0x131b9901cd861f,
0x131698dcc80e6c,
0xb3dcf787b1,
0x4a68532,
0x4a3c51b,
0x4a62539,
0x5004531,
0xb240530c98,
0x280028f149ca64539,
0x16a58cc064e80c,
0xb585ac453a29d94d4a6ce21,
0x27393a29d3ceaed53,
0x129eb585ac453a29d94d4a6d00b,
0xa02192ec9f,
0x47fac97,
0x5a948fc,
0xb500ffe8c3,
0x94c84c0a9e,
0x12142be55fc3c2,
0x57fac04,
0x4e82736,
0x4b36592,
0xb590b7e5b9,
0x12dd9705ac85bf,
0x9688b5a5b7,
0x5474a36,
0x549ea16,
0xb5a9ad6823,
0x53989cd,
0x59f87de,
0x5a30d63,
0x131d18edaca810,
0x4eb87593ad35a4ea4753,
0x59bad41,
0x56f0b7c5bf9478a54534,
0x128b9499d0c530,
0x59d6cf03e0b3e4faa7de,
0x56e6b6c,
0x5c3ae1b,
0x17081ec4f348dd,
0x56103ef,
0x50008cf,
0x5920d40,
0x10e8c2ce16b0b6,
0x53c41d1,
0x592ef5e,
0x616c757,
0x56f651e,
0x94b4a5ce5d,
0x6633307,
0xb02d820c1460b188cc5e639,
0x50b485b,
0x54727fa,
0xa9b0ff6a67,
0x27393a29d3ceaed02]

def phraseCode6 : Array Nat :=
#[0x4b385a9,
0xaead762583,
0x98f8c8664632118e8c76d65,
0x13f19fa5ad4d6b,
0x4640315,
0x54d8a32,
0x54d0a2c,
0x54c47f7,
0x53909c9,
0x4ff09c8,
0x4c1c619,
0x4f4c7b1,
0x27b43e133e4faa7de,
0x167833d19f4cfc3e0b3e4faa7de,
0x179caa784c02561262a65ccaa9f13b14a0a64539,
0x114509f84e626b131896553626755009e450af68,
0x228a13f09cc4d626312caa6c4ceaa013c8a15ed02a6,
0x12943ce4a6426054f14e44ac24c54cb99553e276,
0x1607b05182c7fd5fbaff9808c0b30c1890c5e639,
0x16811d0ce9a7553ae1d64eb4d6940e9d48ea681e,
0x1859c2d616c80b64f42e99527393a29d3ceaed02,
0xa45581ec1460b202981461831218bcc72d49,
0x280b64f42e99527393a29d3ceaed02,
0x48483cd1e590807ae3d4,
0xaa054fca7b53c29d54e4a6f,
0x19be33e66e136d,
0x168a3455a2cd17,
0x1653909079a3cb85c10807ae3d4,
0x1292090ca2a24a2858950a0225f,
0x5cd4cea67833d19f4cfc,
0x15d5aec5772bbf5e21684b5a5b7,
0x154f09804ac24c54cb99553e276,
0x30b385ac2d9010c9764fc2e99527393a29d3ceaed02,
0x2c9064c327e174ca939c9d14e9e757,
0x2d5520b904080e3fd,
0xa9e14eaa72537a9ad4d87fb,
0x1507a831412a06,
0xa008a62539,
0x56fcb785be14a4a6880028f149ca64539,
0x13a19d34eaa75c3ac9d69ad281d3a91d4d03d02d,
0x503874a3a5b5590367403a090b1034850,
0xa0207fac97,
0x280864bb27e174ca939c9d14e9e757,
0x6178ca839b9d0ce9a7553ae1d64eb4d6940e9d48ea681e,
0x987cc5663531f190cc8c642,
0x152028f5474a36,
0x9aa8d6c6c03641b39aced68,
0x551e243,
0x453428e,
0x9498a2e50d,
0x14001478a54534,
0x5884d3f,
0x5be446d,
0x97fd80660f,
0x12933a18a60e87,
0x589ec5662e1ab8d746c4,
0x2b723ff3109892c5062b31718c0c63,
0x48f4ff8,
0x2ca939c9d14e9e757,
0x157a2be594e424,
0x141b2140e6c428,
0x140f40b606103940e1d28e96d56,
0x47863cd,
0x4e22b07,
0x4c306217f61839808bfd,
0x110caa1044212d,
0x56d8b73287947ca54534,
0x11218929cb2e1d,
0x425c133,
0x547aa03,
0x4e4eca8,
0x969cb36592,
0x52d896f,
0x54067f8,
0x4fce7e0,
0x4b705b9,
0x25952cf96acb6a5bd,
0x9f4cfb87e5,
0x4b5a5ab,
0x4814406,
0x53c49a7,
0x4ff29fb,
0x53fea00,
0x500c8fa,
0x129d94e8a6a536,
0x5d0e525,
0x553ab65,
0xa031826c16,
0x5cca25c,
0x27bf67c1f4dbe47dc,
0x179c94c953c539,
0x9a418aa6a43561ae0d846ca,
0x167233ad9e0cf467d33f0f4c7b53e133e4faa7de,
0x9d008583d9,
0x181840e503874a3a5b55960481b,
0x44be50b]

def phraseCode7 : Array Nat :=
#[0x44a8515,
0x560e3e1,
0x5a9491d,
0x13aa9d70eb275a6b4a074ea4753,
0x47963d7,
0x523a711,
0x464ebfd,
0x4a0909c,
0x47963c2,
0x4a16a9d,
0x4a2a25f,
0x4a48254,
0x60a4918,
0x608909b,
0x15b62dcca1e51b,
0x4c1e80a,
0x4266136,
0x50ae858,
0x5462a32,
0x5426a16,
0x4744815,
0x4f5cb2a,
0xa73139a7f8,
0x547aa40,
0x53a0995,
0x5458a2d,
0x4b165962cf96acb6a5bd,
0x4fc07d8,
0x9f95b90479,
0xb390f4c7b53e133e4faa7de,
0xad949f4505,
0x9ff16ca4fa,
0x253074394e055a53d,
0x15b92de16f8b7f,
0x501e811,
0x4a702ad29e8a99ac2d62,
0x5e72539,
0x4fcaf03,
0xadcd6dab653fe2ead762bb95dfaf11790bcb,
0x56fc534,
0xb7a19ee7bc,
0x9d00e8242c,
0x589efe1,
0x59d4cf03e0b3e4faa7de,
0x553a501,
0xa0191fcbf7,
0x44e47fc,
0x4ff8281,
0xb27e174ca939c9d14e9e757,
0x6196c42,
0x5aa680b,
0xaddd6f8b7f,
0x5a7e7fe,
0x50d486b,
0x8f787a83cb,
0x90707c23de,
0x10968865508221,
0xc02ca5a52e,
0xc1d4a0850d,
0x50a2852,
0x502280e,
0x4c3062131698dcc80d05,
0x9ff57eebfe602302d820c1460b188cc5e639,
0x4d986c6,
0x4e36711,
0x58a868f,
0x1467324193071e,
0x4b625a7,
0x50b0859,
0x4d663a0,
0xa060d966cc,
0x50267b43e133e4faa7de,
0xa9a14587f6,
0x1306b00cbfe806,
0x14ee26853be9a4,
0x539a990,
0x53907f4,
0x4feea26,
0xa8593b89a1,
0x2ceb67833d19f4cfc,
0x4b38593,
0x96acb6a5bd,
0x13ffaddd6f8b7f,
0x25b32dd9705a30d63,
0x4826b08,
0xa08cfcc7e7,
0x5b967da,
0x5884c48,
0x5890686,
0x5cd6e87,
0x4fb8471,
0x5756271,
0x140033759c8ceb67833d19f4cfc,
0x448625f,
0x4a0850d28b9499d0c530,
0x5014916]

def phraseCode8 : Array Nat :=
#[0x4ffe50f,
0x4a3651c,
0x51a8638,
0x59f27b5,
0x17a6b3e0f7e7b5,
0x275c3ac9d69ad281d3a91d4d03c81c,
0x48363e1,
0x59f102a,
0x5188c42,
0x9c7ce2271e,
0x16b0b588a7453b29a94d9c4300b,
0x47c6af9,
0x27d36f91f708e27e5,
0x4e3641b,
0xa06ce8042c,
0x53a09d34eb27653b89df,
0x1420aa3d52aa994142a28478244,
0x280d68a3455a2cd17,
0x5502a7e53da9e14eaa72537a9ad4d87fb,
0x2a12507a831412a06,
0x897c486254,
0x4a36f3954f09804ac24c54cb99553e276,
0x59d4cf09be33e66e136d,
0x17439498a2e50d,
0x9024826405,
0xa5b12de972,
0x93e953ab65,
0x9d0ce9a7553ae1d64eb4d6940e9d48ea681e816c0c207281c3a51d2daacb02,
0x5ad281d3a91d4d03d02d81840e503874a3a5b5590367403a090b1034850,
0xc86e08909b,
0x28183659b31aa0817,
0x16b59f9cfc07d8,
0xa45581ec1460b202981461831218bcc72d49409316d8c0c63,
0xa0498b6c60631ba9d89ec563519abcd746c4,
0xaa6dcca25c,
0x2b7e5bc2df0a5253440114c4a72d43,
0x11f78fb07f43f7,
0x50188cf,
0x5aa680b64f42e99527393a29d3ceaed02,
0xb2619207ff,
0x2b6c5b9ade16f8b7f287947ca54534,
0x11ef0f507963c2,
0x27373a19d34eaa75c3ac9d69ad281d3a91d4d03d02d81840e503874a3a5b559036851,
0x120e0f847bcb07,
0x4e3e71e,
0x56e650f28f94a96fe534,
0x616a74f,
0x4850afe,
0x55f2850,
0x47e43fe,
0xa6a41b40e0,
0x509284a,
0x4a1e504,
0xb108d0c691,
0x595ccb1,
0xa10d088845,
0xa109086844,
0x51748b9,
0xa15d0b0859,
0x4f9c7cd,
0xa9c9474a00,
0xa9bd46c9fb,
0x53a69d0,
0x53867f3,
0x4fec9ef,
0x53ea9f6,
0x5770bab,
0x53b299e4ee26853be9a4,
0x54c4a63,
0x13e99f70fcadc8,
0x135e9af8744815,
0x4748816,
0x9a418aa6a1,
0xb5790447e0,
0x4968933,
0x5082842,
0x51928ca,
0x94049f4b65,
0x4b6a5b3,
0x4a1e510,
0x4a36517,
0x4b6a593,
0x48da7e5,
0x4f4cce3,
0x56cab6d,
0x4a1a51729314c0a7053d,
0xaff9808c0b608188cc5e639,
0x5e028cf,
0x890c4be24a,
0x5196c0a,
0x4530299,
0x162fb18d89ec5662e1ab8d746c4,
0x4d826ca,
0x59baf8f,
0x166eb3919d67b43e133e4faa7de,
0x5bf2621]

def phraseCode9 : Array Nat :=
#[0x4faa7bf,
0x9d3ceaed02,
0x58b8c42,
0x140cb3cd9f4cfc,
0x4a38528,
0x5c8a52d,
0x2e103d89e691ba809,
0x592e8fd,
0x1859c2d616c80b64f42e99527393a29d3ceaed53,
0x5920bb8,
0x500112f,
0x8fb07bc3d4,
0x47ee3ec,
0x15bdadfd6d8b735bc1478a54534,
0xb028c306217f61839808bfd,
0x140e9d48ea681e816c0c207281c3a51d2daac81b4289d00e8242c,
0x560e3eb,
0x4a4c53029c14f5ac2d6229d14eca6a536,
0x250f28f94a96fe534,
0x9c7ce22909,
0x553a530,
0x44e4526,
0x4e6eca885e1c7992ec98,
0x1865b109a7e7fe,
0x63a921b,
0xa39051cb77,
0x56fe52a,
0x4a7053d6b0b588a7453b29a94da01652d,
0x553ac42,
0x8f2c784af9,
0xc9c655d2dc,
0x47ee3eb,
0xadb16e650f,
0x54d8a31,
0x44e2a9e,
0x4a50517,
0x5110887,
0x5652499,
0x5018917,
0x53489a7,
0xa8c54647f9,
0x4fce7e6,
0xaa05492a10,
0xa9f948ca0d,
0xa9ed486a0a,
0xa9e1480a07,
0xa9d547aa04,
0xa9b14649f5,
0x53987f5,
0x5762bab,
0x16a8205cd8a6c6,
0x13569ae0d846ca,
0x59fc7e3,
0x5018cea,
0x4f4879a,
0x83681c0d35,
0x44ea285,
0xa84d3b299e,
0xa8413ac99b,
0xa8353a6998,
0x4b605b1,
0x4b3e59c,
0x4b0658b,
0x262d31b9901cd861f,
0x4a08505,
0x2e175e3af2d772bbf5e21684b5a5b7,
0xb1418ac6a3,
0xaead762e6e,
0x94c96fe534,
0x4b5658b,
0x5a04755,
0x4e3c711,
0xa04d254eab,
0x5d0c526,
0x947ca54534,
0x9410a2051f,
0xadc96f0b7c5bf9478a54534,
0x131d98e9aca810,
0x2d2f6913909a4ae5d,
0x4fb846d,
0x5c2079a,
0x258b2cb1688b5a5b7,
0x4c1c80c,
0x4ffc8dc,
0x251b2943ce4a6426054f14e44ac24c54cb99553e276,
0x59ee499,
0x4faacf8,
0x9890c5e636,
0x4ffabf75ff3011816c1060a30591a8638,
0x4f62cf9,
0x13feafdd7fcc04605b041828c1630c1890c5e639,
0x4544298,
0x455c2b4,
0xbca1e52f2a,
0x56cac42,
0x56fcb785be14a4a6880028f149ca6453914509f84e626b131896553626755009e450af68]

def phraseCode10 : Array Nat :=
#[0x5e72525,
0xb89dc3ae1b,
0x464e618,
0x481c40f,
0xc0b6061039,
0xb29c8483cd,
0x4960932,
0x4f62b2a,
0x9860c42fec30730117fabfe,
0x13d39e69012908,
0x14e62734ff09c84e4a988fee9c3,
0x547aa40521a919492a4c,
0x274a3a5b5590367403a090b10348364281cd8850af457cb29c8483ba,
0x240920990147f43ee,
0x542aa12507a831412a06,
0x92d0fb0ddb,
0x59507373a19d34eaa75c3ac9d69ad281d3a91d4d03d02d81840e503874a3a5b5590367403a090b1034850,
0x94904a851512f942d53a501,
0x616674585a9d3e16c757,
0xa80d4087fa,
0x29664b4a5b12de972,
0x16b7b631b1ad8e,
0x9f38f9acf6,
0x173b89ac4c625954d899d540279,
0x224c54caa6dcca25c,
0x26c33571ae8d826ca,
0x224312509504bea9d,
0x904d61041b,
0xc2f1950737,
0x4928583,
0x4914bb1,
0x48f2bab,
0xb2619208ce,
0x4f827a7,
0x6174737,
0x593eca8,
0xa031a948fc,
0x4e3c91d,
0xa00225ecdd,
0xc2ce16b0b6405b27a174ca939c9d14e9e757,
0x4a1eb65,
0x15d5aec4b06ece,
0x55fe3c2653909079a3cb85c10807ae3d4,
0x139b9d0ce9a7553ae1d64eb4d6940e9d48ea681e816c0c207281c3a51d2daac81b4289d00e8242c,
0x16483500ffe8c3,
0x5a023e9,
0xa3396d8b73287947ca54534,
0x1859c2d616cc9064c327e174ca939c9d14e9e757,
0x641ab6c5b9ade16f8b7f,
0x63a9235,
0x18ea486e08909b,
0x225412faa744e4281,
0x625f22c,
0x9ffd6eeb7c,
0x44e4c49,
0x655e9a9,
0x32b35b62dcca1e51b,
0xc9c655d308,
0x66eecf8,
0x9e98f6b377,
0x2bb85dfaf11790bcb,
0x5430184,
0xa12109284a,
0x4d7c6b4,
0x5060831,
0x4a4c539,
0x4eae755,
0x4e9e74d,
0x4d0c68f,
0x9d68ea674b3a09cd994e725,
0xb590b7e5b92d8969cb36592,
0x50ac855,
0x46c2367,
0x4fb8cf7,
0x8c8062a30a,
0x539298b,
0x2bbe5e21684b5a5b7,
0xa02578ebcb,
0x23a240a9acc740814,
0xa058d7a6be1d12054d663a0,
0x140c1b2cd98d5040b9b14d8c3a4,
0x4a0851028d94a0a64539,
0x4ffe8db,
0xb4bda44d25,
0x5a8a2c1,
0x45828c8,
0x96f4b765c1,
0x4b565a9,
0x130a98358065ff,
0x4c5a63732039b0c3e620,
0x4c40615,
0x167533c19e8cfa67e3390f4c7b53e133e4faa7de,
0xa0019bace4,
0x13fe2d949f4505,
0x59f27d3,
0x4f48e10]

def phraseCode11 : Array Nat :=
#[0x553c276,
0x5ac2d6229d94e8a6a536,
0x4b7a59c,
0x4a70a9f,
0xadb0a08510,
0xb150d1e686,
0x4c7663a6b2a040c62632,
0x5756583,
0x94e055a53d1533585ac429d,
0x252674314c1d0e801,
0x5762ece,
0x9ca5952739,
0x57ee618,
0x943ca3652879c94c953c539,
0x4a1e51b2943ce4a6426054f14e44ac24c54cb99553e276,
0x2f3954f09804ac24c54cb99553e27629414c8a72d40,
0x5a8ad46,
0x4f4c7c2,
0x59c87b4,
0x59bacea,
0x9d14e9e757,
0x4c6af0a,
0x12d5962cb6a593,
0x519a711,
0x577cbab,
0xa02d93c7296549cf0e8e751,
0x4a2ea9e,
0x943ca36e86,
0x128294109f47fe,
0x4fbccf8,
0x48f6472,
0xb56c90e47b,
0x903881e906,
0xa311884bab,
0x4f345ff,
0x50128fe,
0x15b62de16f8b7f,
0x5f0105a,
0xb914a5a52e,
0x4a6053829eb585ac453a29d94d4a6d00b,
0x4a72f17,
0x4a4af39,
0x51fec42,
0x9d0ce9a7553ae1d64eb4d6940e9d48ea681e816c0c207281c3a51d2daacb0240d9d00e8242c,
0x483641c,
0x4812405,
0x157fc2e08403cd,
0x27362142be594e424,
0x5920c9864fc2e99527393a29d3ceaed02,
0x47a83e1,
0x9ffd920c98,
0x51888ff,
0x493858c,
0x5ab2809,
0x5808bb8,
0x59c9051,
0x50103fd64b9c7a178ca8,
0x6178c9f,
0x4e390bc,
0x224e12e2a6c4ceaa0,
0x5604740,
0x8cc1814327,
0x4432a84110c2ce16b0b6,
0x43a2183,
0x44ecaa0,
0x553e267,
0x909079a3cb2100f5c7a841b,
0x5e72a9e1300958498a99732aa7c4ec52829914e5a8028e,
0x4a1a281,
0x4a1aa8f,
0x551e53d,
0x4850af957f0f088483cd1e590807ae3d4,
0x13a010b1034850,
0xafdd7fcc04865b109a7e7fe,
0x4a70a8f,
0x110caa1044320d,
0x4a7a276,
0x11fd101481e402,
0x15b62dcca1e51b79caa784c02561262a65ccaa9f13b14a0a64539,
0x2c9f85d32a4e72745,
0x4eb8d69,
0x503cd56,
0x59bb37a,
0x58845ff,
0x5128895,
0xa1e90f687c,
0x5506220,
0x50c4863,
0x4686340,
0x280f31898c902280e,
0x55662e0,
0x45682ad,
0x4a72530,
0x4a64526,
0x4c5462b,
0x12879410a3650d]

def phraseCode12 : Array Nat :=
#[0x50ec877,
0x50ea876,
0x50e6874,
0x4eaad02,
0x259c2d496ccb765c16b216fcb725b1,
0x51428a0,
0x50de86e,
0x540ea0a506a841426a16,
0xa9bd4e4a7553c29ed4fca81,
0x542ca135082835414a07,
0x1405b279948caa65732c519cc9064c1c78e54ca939e1d1cea27393a29d3ceaed02,
0x53be9dc4eca7593a69d0,
0x12920950a2a25f285aa74a02272,
0x52c69664b4a5b12de972,
0xa73139a7f84e427254c47f74e1a9a14587f6,
0x53a69984eb266d3b299e4ee26853be9a4,
0x59e8cfa3ea9f719f87de,
0x49687d86ed9f38f9acf6,
0xb588a76536,
0x13431b00d1e6c8,
0x16cd33dcf787b13d39e69012908,
0x165442e8e6eca939c9d14e9e757,
0xabe503518c39b10a15fe3c2653909079a3cb85c10807ae3d4,
0x594e4241e6c2e08403d7,
0x2517139149953a530,
0x22721408a4613029c,
0x2a9d62109c9892281,
0x11f90ff88124132028fe87dc3e3,
0x13d31ed66eecf8,
0x9a18d1ec54,
0xb421652499,
0x48a644c,
0x494cb29,
0x4f744a6,
0x54dea364fda9c9474a00,
0x41b20e4,
0xa6853489a7,
0x539a991,
0x2a4c524a919486a4051ea8e946ca32,
0xa8653be9a4,
0x13de33dcfa27da,
0x4c1c61931098b4c6e640,
0x4938b2a,
0x128093e96ca7fc,
0x47fe3fb,
0x55b0add,
0x2d6f6c63635b1c39e,
0x9a418aa6a13569ae0d846ca,
0xb16d8c0c63,
0x4b4259f,
0x160a3059014c0a30c1890c5e639,
0x27bc67b9f45b967da,
0x27b53e133e4faa7de,
0x4d9c6cc,
0x4a0250e,
0x4c3e61630730117fabfe,
0x410ed33,
0x454e298,
0x5a72187,
0x898153c256,
0x5be4471,
0x4f34c42,
0x455a2ae,
0x51848cd,
0x44e2281,
0x4f78cf8,
0x8a6851c282,
0x4d5cc49,
0x59f07bc,
0x94c1cd6e87,
0xba18a4c801,
0x5762281,
0x56d8b6d,
0xbb5de028cf,
0x5820623,
0x576227c,
0x59f2ce4,
0xb3a99e0cf467d33f10267b43e133e4faa7de,
0x4a50f39299098153c539,
0x5652485,
0x1405b03d828c16,
0x11302a78a72256,
0x4d426a2,
0x4c1c60f,
0x262431798d8c80d05,
0x4c7c5bb,
0x9ff9884c49,
0x5e987a6,
0x4c7c2fc,
0x45302a7,
0x5762bc8,
0x5756bc3,
0x4f687a7,
0x2c9014c326054471e,
0x5c72d13,
0x4a702ae]

def phraseCode13 : Array Nat :=
#[0x4510271,
0x45327fc,
0x513c89f,
0x454e2ad,
0x4c306217f61839808bfd5ff20191fcbf7,
0x1547b89dc3ae1b,
0x613e52d,
0x16f433dcf78e103d89e691ba809,
0x138f42f1950737,
0x61670b585b202192ec9f85d32a4e727453a79d5da04d52,
0x480a402,
0x50367402160f65034850,
0x138f42f19507373a19d34eaa75c3ac9d69ad281d3a91d4d03d02d81840e503874a3a5b5590367403a090b1034850,
0x2aff85c10807863cd,
0x27373a19d34eaa75c3ac9d69ad281d3a91d4d03d02d81840e503874a3a5b5590367403a090b10348364281cd8850af457cb29c8483ba,
0x47de3ec1fd0fdc814406,
0x4ffe3f1,
0x4fbc7d36f91f708e27e5,
0x500101f,
0xbb39756583,
0x2841547aa5553282854508f048824e12e2a6c4ceaa0,
0x5808cf0,
0x57fcceb,
0x4a0a534,
0x275c3ac9d69ad281d3a91d4d03c81c3a51d2daac81b3a01d0485881a,
0x5010c9764fc2e99527393a29d3ceaed02,
0x941213850d,
0x425a9e2,
0xa1a50d486b,
0x16aac2ce16b0b6,
0x90a15fe3c2,
0x29e210caa104421d1,
0x58aac54,
0x4d2068f,
0x4d586c4,
0x4d466ba,
0x47ee406,
0xadb16e650f28f94a96fe534,
0x9f799f0621,
0x9f54f7e619,
0xb3e4f6a60f,
0x9f04f4ec03,
0x91c8f345ff,
0xb5650128fe,
0x273765442f0e3c91d,
0xa3f5920bb8,
0xc02ca5a52e1218929cb2e1d,
0x9499d0c530,
0x9414a1a51c,
0x49f4505,
0x639e801,
0x50d886d,
0xa1a90d686c,
0xb965c3ad25,
0xc14923080c,
0x44c6a9f,
0x9c7ce3c711,
0x172eb875a44d25,
0x9cd8850afe,
0x55f23c2,
0x162a1b38d40d683549b30d686c6,
0xa81d414a0d508284d42ca19,
0x14e826553a69984eb266d3b299e4ee26853be9a4,
0x2cf467d1f54fb8cfc3ef1f95b90479,
0x91e59ee485,
0x14119f98fced5e4111f809687d86ed9f38f9acf6,
0x13551ad8d806c8367359dad09353659b31abc934,
0x140c1b2cd98d5040b9b14d8c3a440b1af4d7c3a240a9acc740814,
0x131bb058c72640,
0x1407a045c5e80e,
0x89804ac24c54c8971536267550399553e279,
0x178f9ff9884eb2,
0xadc8ffcc42624b1418acc5c630318d1c06c33571ae8d826ca,
0x29353659b31abc9343629b18968933,
0x9c72178c9f65442e8e6eca939c9d14e9e757,
0x9cdce8674d3aa9d70eb275a6b4a074ea475340f40b606103940e1d28e96d5640da144e807412162be503518c39b10a15fe3c2653909079a3cb85c10807ae3d4,
0x48383e11ef2c1c7d63e9,
0x48483cd1e590807ae3d420d8f847bcb08,
0x2c986481ffd6eeb7c5bfa3396d8b73287947ca54534,
0x13e9b7ca02862d,
0x27362142be55fc3c2653909079a3cb85c10807ae3d4,
0x140e1d28e96d5640d9d0085881a,
0x2e5d697b489c84d25,
0x23e61f90ff88124132028fe87dc3e3,
0x5604b06,
0x42fe9aa,
0x430a9a7,
0xb7d47ee3eb,
0x4834b07,
0x47c23d7,
0xa1850c4863,
0x1423a12109284a,
0x501a346,
0x983d014c03,
0xa784266136,
0x52e2084]

def phraseCode14 : Array Nat :=
#[0x5012d12,
0xa0bd060831,
0x4a1e50428d9434a50517,
0x9d5ceaad02,
0x9c9d95073a,
0x4b18596,
0x51788bd,
0x51768bc,
0xa931492a46521a90147aa3a51b28c54647f9,
0x5502a7e53da9e14eaa72537a9ad4d87fb533a9a14727fa,
0xa5812c69664b4a5b12de972,
0xa7413a69d64eca7713be9e2,
0xa7353a09d34eb27653b89df,
0x85fd42aa12507a831412a06,
0x5a6a9a9,
0x4c3262131698dcc80d05,
0x4fb47d0,
0x54f0a07,
0x430a17e,
0x4e4eca839b9d0ce9a755,
0x9f68fc67e96b59f9cfc07d8,
0x9e98f627c067c1f4cfb87e5,
0x4fa081f,
0x960d762bab,
0x4f347a7,
0x59ee7bd,
0x4b665bb2e0b461ac6d64,
0x4ffe8ce,
0x577c58b,
0x50108fd,
0x16249a418aa6a13569ae0d846ca,
0x45d22e0,
0x98a4c50d4c,
0x263a31db59502080f31898c902280e,
0x4fd2486,
0x48ec7e9,
0xb3f8fc6476,
0x595acb1,
0x4faa7d3,
0x59f2cf8,
0x16b114eca6c52e,
0x251729314c0a7053d,
0x2c045feaff900cbf7,
0x140798c4c64811,
0xb5bdb18d8d6c70e795b0add,
0x5c00b6c5b9ade16f8b7f,
0x4fb47e5,
0x13d72ca8f4879a,
0x4486a8f,
0x2a104eb266d4269d94cf28593b89a1,
0x2a0d4e9a6614209d64cda84d3b299e,
0xa99d4d07fa,
0xa8293a0995,
0xa81d39a990,
0xa8113907f4,
0xa7fcfeea26,
0x5354a8f,
0x551e841,
0x142d216c25c133,
0x1547890d0b485b,
0x9670b525b32dd9705a30d63,
0x4b14594,
0x13431a458aa6a1,
0x4b2c594,
0x4b14596,
0x960cb1658a,
0x140323e8b0658b,
0x98b4c6e640736187cc40917,
0x262131698dcc80e6c,
0x59bace3,
0x4f687bf67c1f4cfb87e5,
0xb8016d8504,
0x128f949d6f8529,
0x5d34cdd,
0x5a00b2a,
0x5d5e7ae,
0xb7c88da476,
0x167c9f559f87de,
0x9f059f27d5,
0x4b5659c,
0x4b3e593,
0x98a1a98309,
0x5a8229a,
0x59f07c0,
0x51a08c5,
0x45ce340,
0x45c0343,
0x5814c10,
0xaead762bb9,
0x5088843,
0x4b3e5b7,
0x4b2c5ad,
0xb7ecb38593,
0x44cea9f,
0x4f82cdd,
0x2b725bc1478a54534]

def phraseCode15 : Array Nat :=
#[0x4fcaeca,
0x5e60819,
0x12ffb00cc1e616,
0x5bf2bf7,
0x4eaa753,
0x12933a18a60e8740094e055a53d,
0x273a3a29d3ceaed02,
0x593c7296549cf0e8e751,
0x56f050f,
0x9270f5cb2a,
0x57fc621,
0x4d846a1,
0x4d70c55,
0x5e7c517,
0x4ffadf9,
0x5920711,
0x943ca36f3954f09804ac24c54cb99553e276,
0x51a0df9,
0x8b09a8ad46,
0x4ff84fa,
0x9410a0a7fe,
0x503291e,
0xadb56ca7fc,
0x9f00faacf8,
0x15b91ff9884c4962831598b8c606319ab8d746c4,
0x1409b3bd9e8cfa67e33919d67b43e133e4faa7de,
0x59ba2a6,
0x17de33759c8ceb67833d19f4cfc,
0x5f7afbc,
0xb26193e7296549cf0e8e751,
0x946ca388f3,
0x2c9014c3260544c9f,
0x5772bcb,
0x4ff88c7,
0x9ec59f27c0,
0x5fc28cc,
0x5406a043fd27fd400a673fca7ed4d8a31,
0x1484231177cbab2caaec4b3ebb92d5962cb6a593,
0x481c40f483100dd9c3f52c18fa57628c2,
0x30b33a29d3616b0b63a79d5da04755,
0x6734b6c5b9ade16f8b7f9ce1478a54534,
0x48a644c58ea15d0b0859,
0x29fb4faa7d8fec9ef,
0x11538a60518281,
0x96acb525b52d996f4b765c1,
0x13f19f80fd27e7,
0xb154d22686,
0x8bbc6782f8,
0xa035a28d1568b345dc70346,
0x2d64464a328b7ed45,
0x9f559d67de,
0xaeadd9cbb1,
0x2618310bfb0c1c60f,
0x464ebf7,
0x94d4a6c271,
0x1465b0297ee618,
0x56fcb785be14a4a6851e,
0x5c20cf7,
0x59c8ceb67833d19f4cfc3e0b3e4faa7de,
0x4c30c04,
0x57fc618,
0x5814bfe,
0x5d94479,
0x519a8c2,
0x565479a,
0x13551ad8d806c8367359dad09353659b31abc9343629b18968933,
0x4924487,
0x58ac8cc,
0x2cf367d33f19d4cf03e0b3e4faa7de,
0x4e22b6c,
0x2e87293145ca1a505,
0x128b9498a6053829eb585ac453a29d94d4a6d00b,
0xb99553e276,
0x94a1e725321302a78a72e65,
0xc26ca1a51729314c0a7053d,
0x5ac2d6229d14eca6a536,
0x94c1d0ea9e,
0x11ff8fec812405,
0x90807863cd,
0x8ee95fe420,
0x9090774aff,
0xabd15f2424,
0x90a15e8af9,
0xa0d90a0428,
0x4e22b08,
0x27362142be594e42457fc2e08403cd,
0xa3111fec42,
0xaf2c914bb1,
0xaf1c8f2bab,
0x47c6b02,
0x61670b585b327e174ca939c9d14e9e757,
0x30b385ac2d9016c9e85d32a4e727453a79d5da04d53,
0x47f6d01,
0x56e6c90,
0x57fd0cc,
0x91c99bacea]

def phraseCode16 : Array Nat :=
#[0xa474e22909,
0x4a1e534,
0x9d68ea674b3a09cd994f0b8,
0x61670b585b1c72178c9f65442e8e6eca939c9d14e9e757,
0x5212c90,
0x5aa480864bb27e174ca939c9d14e9e757,
0xb241a807ff,
0x2800897b3750188cf,
0xc2de16b0b6,
0x12120f348403d7,
0x154f899c4ecaa0,
0x451cb77,
0x4a1a539,
0x451c50f,
0x16aa905c820408859c2d616c80b64f42e99527393a29d3ceaed02,
0x9cdd9510bc38f32619207ff,
0x57fccf0,
0x57eeceb,
0x943ca3e52a5bf94d0a36f3954f09804ac24c54cb99553e276,
0x2c0a30c1885fd860e6022ff500c8fe,
0x9434502517139149953a530,
0x273765442f0e3cc9764c23f5920bb8,
0x5ac2d6229d14eca6a536710c02ca5a52e1218929cb2e1d,
0x15b62dcd6f0b7c28f14a96fe534,
0xc1d4a0850d28b9499d0c530,
0xbd359f07bf3da9e9cf34809,
0x127d1414a1a51c,
0x6166c9f85d32a4e72745,
0x1292090ca2a24a2858950a0225f27d2a756ca2723fe0a044dc28d,
0x4c30327,
0x5814330,
0x94e04c6a9f,
0xc0c207281c,
0x5a44e3f,
0x9410a1a5172933a18a60801,
0x50a6854,
0xa06a4e32ae,
0x44b8a9b133aa804f2285,
0x607281c3a51d2daac81b3a01d0485881a,
0x1983c2ce16b0b6,
0x1938caba611309,
0x5137030,
0xa27113c89f,
0x47b089b,
0x6694b03,
0xc9c655d309,
0xb54e633307,
0x1859c2d616d356,
0xbd319d4cf09be33e66e136d,
0xb3766f450f28d94a0a64539,
0x67533a6,
0x674d3a9,
0x9838c2c62231698dcc80d05,
0x2bfd6021838c2c622,
0xa0197fac04,
0x128f149ca64539,
0x4d58690,
0x50168ce,
0x50188d0,
0x43a41da,
0x50f0879,
0x51588ad,
0x27fd5fbaff9808c0b608305182c62331798e4c3062131698dcc80d05,
0x5582326,
0x515a8ae,
0x13661b18d7c6b4,
0x43a01d8,
0x54989d9,
0x54929d6,
0x548c9d3,
0x50ba85e,
0x50b885d,
0x505a82e,
0x94b4a5c2bb,
0x89c553c261,
0x143a21d50ec877,
0xa1cd0e8875,
0x4d526a0,
0x42fc184,
0x1421210d088845,
0x5528a95,
0x4b14807,
0x511488b,
0x511288a,
0xa2891468a4,
0xa2ed1788bd,
0x542c9a1,
0x54329a4,
0xa93142699e,
0xa65148ca0d,
0xa971480a07,
0x48cc467,
0x52a897f,
0x41b20e0,
0x563ab1e,
0x4d6c6c03641b39aced68]

def phraseCode17 : Array Nat :=
#[0x4938d03,
0x5044821,
0xb42094cb29,
0xaa11498a13,
0x43a41cc,
0x507883b,
0x5348969,
0x5342966,
0x533c963,
0x5336960,
0xa77d3b89d94eb274d3a09cd,
0x43981d5,
0x9f708e2c4831b9f948fcc5032037a0912c56,
0x54dea3653928e94eaa3d53c29014f6a4353f2919502a49,
0x5480a07521a82948ca0d524a841498a13,
0xa73139a7f84e427254c47f74e1a9a14587f653628c93eaa6f51b27ed4e4a3a50029d547aa0453c290140ea7b521a8294fca46506aa05492a10,
0x2a3951d1fed46ca6b,
0x27396541d14e6e74f,
0x9864c42c1031198b582662f31bb058c72640,
0x287743b21d5a72187,
0x4a4e5325bf14d0a72e86,
0xb1598128cc,
0x27bf67c1f4e0867dc,
0x1859c2d616cc9864fc2e99527393a29d3ceaed02,
0x11fb8fd480c403,
0x47f64052079009a023e9,
0xb54d93d0ba6549ce616674585a9d3e16c757,
0x553625c133aa804f2285,
0x94904a851512f942d53a50113913e8502b65,
0x89c8a2ea9d,
0x16811d0ce9a7553ae1d64eb4d6940e9d48ea681e816c0c207281c3a51d2daac81b3a010b1034850,
0x14722decffeb7728f14a96fe534,
0x8f787a83cb1e12be50a12cb,
0x123d3fe19ef36f,
0x4e8674f3a69d5ceaad02,
0x916c8a644c58ea15d0b0859,
0xb5d1aead76,
0x1444221c30817e,
0xb425b3c471,
0x106c83901bcd36,
0x4b6a59c,
0x9838c3262131698dcc80d05,
0xa7ed3ea9f63fb27bd3867f3,
0x4fb27d0,
0x9fa5ad4d6b,
0x5b90479,
0x9d70eb275a,
0x5012908,
0x9e68f4e7b1,
0x4f78490,
0x253029c14f5ac2d62,
0x4b6e5b5,
0x4b445a0,
0x4b2a593,
0xaee177c58b,
0x47b43e7,
0x46e2380,
0x8e686c2367,
0x58b6c606319ab8d746c4,
0x45f42ef,
0x45e22e7,
0x5570ab3,
0x501ad1468ab459a2ed1a,
0x2c0f60a3059014c0a30c1890c5e639,
0x4b185962cf96acb6a5bd,
0xb7ecb38594,
0x503292a,
0x5788596,
0xa3419bace4,
0x2ca46551cece8e751,
0xa0259c6ceb67833d19f4cfc,
0x59ba79a,
0x13a69d54eb87593ad35a4ea4753,
0x4fbc7dc,
0x263531f190cc8c642,
0x4a16530,
0x500cbb8,
0x56d8b735bc2df16fe51e29514d0a0851028d94a0a64539,
0x51508a7,
0x51528a8,
0x44c2262,
0x2a46521a90147aa39,
0x5498a49523290d480a3d,
0x512088f,
0x511a890,
0x452029c,
0x53eaa36,
0x430ed39,
0x1506a74d330a104eb266d4269d94cf28593b89a1,
0x1536299d4d07fa,
0x534e243,
0x15b293e8a0250e,
0x44a824a,
0xa78934ee4b,
0x551e24342d216c25c133,
0xb585ac453a]

def phraseCode18 : Array Nat :=
#[0x8aec5682ad,
0x16b216fcb705b9,
0x4a5ae1e,
0x29053431a458aa6a1,
0x518e5a6,
0x259f2ce16acb525b52d996f4b765c1,
0x280647d160cb1658a,
0x16b216fcb725b12d3966cb24905,
0x262030a98358065ff,
0x5884bf7,
0x4ffc8cb,
0xa060d966cc6a8205cd8a6c61d22058d7a6be1d12054d663a040a35bdb18d8d6c70e795b0add,
0x471e389,
0x4a3e528,
0x50008c4,
0x2cea67833d19f4cfc3e0b3e4faa7de,
0x27d83f19f80fd27e7,
0x9e68f48e10,
0xb3759c679a,
0xb109890686,
0xaa784ec285,
0x4a2e518,
0x4a02538,
0x4a60501,
0x58848db,
0x56d8504,
0x4fa27dc,
0x519ac90,
0xb3d19f4cfc,
0x1404b38cf4c7b53e133e4faa7de,
0xa0498b6c60631ba9d89ec563519abcd746c46249a418aa6a13569ae0d846ca,
0x9f54fbc7dc,
0x9ec4f80cf8,
0x51b628f,
0xa04d78ebcb,
0x167533c19e8cfa,
0x52108ff,
0x9e999c6908,
0x4f82cf8,
0x16ada04d254eab,
0x261f31598d4c7c6433231908c7663a6b2a040c62632407a045c5e80e,
0x4c2e61f31598d4c7c6433231908c7663a6b2a040c62632,
0x518e8c6,
0x8a44a6a536,
0x5884eb8,
0x4628325,
0x4ffa30a,
0x2c0a608188cc5e639,
0x549899e,
0x45768c7,
0xadc96f051e,
0x4a72ef7,
0x987cc2c91e,
0x258b2cb1688b5a5b72cf96acb6a5bd,
0x4a5a272,
0x8931532a9b73289704cea9f,
0xaded6feb725bc1478a54534,
0xb3e0f807b1,
0x4e9a74b,
0x5e685ff,
0x5a828de,
0x56f652a,
0x523a819,
0x4ff88c3,
0x94d4a6c281,
0x250f28d94a1e725321302a78a72256,
0x1287946d6fe534,
0x45562b2,
0xba1ca4a51b,
0x4a3850d,
0x15b9adb0ffabf75ff3011816c1060a30591a8638,
0x518e5b6,
0x5e50f26,
0x4b605a9,
0x162a1a3cd0c807,
0x4c76631,
0x56dab653fe2ead762bb95dfaf11790bcb,
0x2813677b3d19f4cfc66eb3919d67b43e133e4faa7de,
0x4c6a5b3,
0x45302a2,
0x5012907,
0x98f85f830b,
0x9c9ce3c71f,
0x9cdd950727,
0x5884f58,
0x5032ca8,
0x4e7273a,
0x5198c03,
0x17933ca1e52f2a,
0x4fb67e5,
0x25ff601983cc2c622,
0x5f1ebf7,
0xbca1e52f2a793326193e7296549cf0e8e751,
0x1648326193e7296549cf0e8e751,
0x4fa47bf,
0x5e9851e]

def phraseCode19 : Array Nat :=
#[0x280f31898c9022e2c,
0xad94a7453b,
0xadb16fcb785be14a4a6880028f149ca6453914509f84e626b131896553626755009e450af68,
0x5d0e50d,
0xb8b1c72d13,
0xb840f34809,
0x9e98f6a7bf67c1f4dbe47dc,
0x49f47fc,
0x4ffe8cd,
0x47c6aff,
0xabe5034428,
0x5aa4808,
0x4ffe8e4,
0x9efd9f07d36f91f708e27e5,
0x577e5952cf96acb6a5bd,
0x4fb847162418dcfca47e6281901bd048962b34159ee49462e1ef09386ae3d8aca8d748dd3623108d0c6916c7b1551b86a4,
0x9ff953ac4213931245026901463155ed06a175c1aa91806b63431b00d1e6c862a1b38d40d683549b30d686c6,
0x26c835f1b38d8cd68,
0xafdd7fcc04865b109a7e7fe2824270a1a29828e14a239e801,
0x261f30b1838c1e80a6019a3cbfec54,
0x54149d0506a74d4209d6509a76542c9dc,
0x150b284d420a0d505281d408a00,
0x25ad2d596dcb6a5bd,
0x13641b18d9c6cc,
0xb588a765362971490a2a50b,
0x261f30b1839808bfd5ff20191f4bf7,
0x8741a741d6,
0x106a34d41b60e4,
0x173b89ac4c625954d899d54027973faead762e6e,
0x251f293adf0a525325bf94d0a72e86,
0x5c84d2570f34bda44e5d,
0x56e4b785be2dfd6d8504288147ca54534,
0x2d64464a328b7ed452dc16e45828c8,
0x2f09306b00cbfe8fe,
0x16059864c42c1031198b582662f31bb058c72640,
0xb04d82c7fd5fbaff9808c0b608188cc5e639,
0x14213875c36e27,
0x943ca36e8679c9494a2ea9e,
0x15ff1885808fec,
0xb570924487,
0x57eebb1,
0x5756bf7,
0xa30919abab,
0xb240530711,
0x4a02b65,
0x15bc2df16fe28a,
0x162d9ab8d746c4,
0x17439498a2e50d28293e96ca7fc,
0x252879c94c84c0a9e29cb99553e276,
0x5884f57,
0x9495e72517,
0x253a29d94d4a6d00b,
0x48383d7,
0x2cdd67233ad9e0cf467d33f0f4c7b53e133e4faa7de,
0x4f7ecf83e9c10cfb8809,
0x139b10a07c6af9,
0x4e8674d3aa9d70eb275a6b4a074ea475340f40b606103940e1d28e96d56581206ce807412160f65034850,
0x1859c2d616c7ff,
0x1209ac2083641c,
0x47de3ec1ff8fec812405,
0x8f507c23de,
0x90707963d7,
0x6178ca839b9d0ce9a7553ae1d64eb4d6940e9d48ea681e816c0c207281c3a51d2daacb0240d9d00e8242c,
0xb00cbfe8fe,
0xafdd7fd0cc,
0x13a19d34eaa75c3ac9d69ad281d3a91d4d03d02d81840e503874a3a5b559036740216206906c850,
0x5aa27ff,
0x8f5d60e3e1,
0x4d845b5,
0x4d705ab,
0x9d34eaa75c3ac9d69ad2752,
0xc10d9f102a,
0x1859c2d616cd55,
0x482ec90,
0x5920410,
0xb52d018330,
0x61f850f,
0x5d9c40e,
0x4a3e737,
0x56d8711,
0x5a2271b,
0x27c03eab3e0fbc7d36f91f708e27e5,
0x27b167c9f00faacf8,
0x13d31f08f62cf9,
0x280080f91c99bacea,
0x1409b3bd9e8cfa67e356c90e47b,
0x139bb2a2179056,
0x4c72622,
0xb525014917,
0x89e450af68,
0x625f0d6,
0x4d886a4,
0x4d74c55,
0x59babf7,
0x4661075,
0x2cf367d33f18bec63]

def phraseCode20 : Array Nat :=
#[0xac08e803d9,
0xb240ffe8c3,
0x1859c2d616c80864bb27e174ca939c9d14e9e757,
0xb240e2271f,
0x52108c45df2eacb2abb12cfaee4b5658b2da964cb7a59c,
0x5a9680c48c0cc1814327,
0x17a6352d018918,
0xa3f52128c2,
0x2d5520b90408103f9,
0x4a72526,
0x90707c2b07,
0x48483cd2100f5c8383e1,
0xa074ea475340f40b606103940e1d28e96d5640da144e8042c,
0x55f281a8c610a15fe3c2,
0x253a29d94d4a6ce21,
0x2b7b5bfadb16e6b7828f14a8a689e2,
0x553e26713b2a804f2285,
0x2bab5d8960dd9c8c1,
0x9c6c8363e1,
0x4ffc281,
0x4a4ce862983a1d002841,
0x48383e11ef2c1c7d63e91fb8fd480c403,
0x12120f347964201eb8f508363e11ef2c207de3ec1fd0fdc814406,
0x139bb2a217871e48e9c7ce22909,
0x13d72ca8f4879a484231177cbab2caaec4b3ebb92d5962cb6a593,
0x4f7a49c3d72ca8f4879a,
0xb40cf7a49c,
0xb3dc932d03,
0x159492159ee499,
0xb669652485,
0xbb288f2d9a,
0x13ef1f4dbe47dc2389f95d94479,
0x5540276,
0x455aa8f,
0x1400a104a702ad,
0x59d680c,
0x4a1a503,
0x52127fe,
0xa39051c50f,
0x5e991d7,
0x89c850228c,
0x4d426a0,
0x13481a3d8aac54,
0x44bc281,
0x44a6272,
0x9414a68532,
0x63af236,
0x2f4d67c1efcf6a7a73cd20263a9235,
0x164bb3cd9f4cfc,
0xb50051cc97,
0x250484e143453051c294473d002fdc,
0x23ef1fd101481e402,
0x3249287947ca54534,
0x56e6534,
0x2c9064c1c7ce2271e,
0xc8b19bad41,
0x129314c0a7053d6b0b588a7453b29a94da01652d,
0x448624a12a097d53a2721408a4613029c,
0x183a9410a1a51c,
0x5920b73,
0x4e36d11,
0x2800467afdd7fcc04865b109a7e7fe,
0xa8e547aa40521a919492a4c,
0x51688b5,
0x170eb489a4a524,
0x5816505,
0x58084fa,
0x8c9d7fb258,
0x94a1e72517,
0x4a5a52e72eb875a44d25,
0x27362142bf994e4241e6c2e08403d7,
0xabe47843cb,
0x2d023a19d34eaa75c3ac9d69ad281d3a91d4d03d039,
0x2c9f85d32a4e732e8,
0x32719574b70850afe,
0x94b4a5ce5d697b489c84d25,
0x479aaf9,
0xa93d42ca19,
0x55fc3cd,
0xa9ad4d87fb533a9a14727fa,
0x513889d,
0xa1450a4854,
0x55fcaff,
0x5139030,
0x157ca1410a2852,
0x90b0850424,
0x140f3558858428,
0x4e9481b,
0x2e103cd33766f450f28d94a0a64539,
0x6740ce3,
0x67513a9,
0x51fc8cf,
0x56d8b735bc2df0a52534,
0x4d846aa,
0x517e8c1,
0xa86030818c]

def phraseCode21 : Array Nat :=
#[0x4626ac2,
0x4d9c6be,
0x4d406c0,
0x5022348,
0xa2b115a8ae,
0x129c142ca7a5156b11490a7652e,
0x9af4d7c4b04991acc956931,
0x6086cf83df9ed4f687a7,
0xa01a084583,
0x27e53cd37a1c20cf7,
0x27523a9a07a05b03081ca070e9474b6ab206ce8042c40d20d90a042857a2be48483ba57f90807863cd,
0x14040ff592e71e85e32a0e6e7433a69d54eb87593ad35a503a7523a9a07a05b03081ca070e9474b6ab206ce80741216206906c85039b10a15e8af96539090774aff85c10807863cd,
0x9d347da755,
0x4e6c4286539092170420,
0x943561051c,
0xbfb17fa60e,
0x139bb2a217871e64bbd791fa909,
0x4a4825428a897ca16a9d28089c89f42815b28a34ff827d,
0x639eb6514c9ff0510271,
0x13e814051e24fa,
0x12531461d2850b,
0x4d9453254f364ca72f17,
0x26b828e1b08a50f39,
0xb4159ee49462e1ef09386ae3d8aca8d748dd3623108d0c6916c7b1551b86a42824270d5850d,
0xb3e59c87d56759f78f687bf67c1f4cfb87e56cd33dcf787b13d39e69012908,
0x490ecef4062000f82cdd,
0x16ada04e0a51df,
0x4a4824328a8928a16254280897c9f4a9d5b289c8ff828113744984fa29d,
0x29ff5001fe53f6a31,
0x4fa67dc3f2b721be446d23d3fe19ef36f,
0x536e985,
0x537c98c,
0x5388991,
0x5392995,
0x539a998,
0x53a099b,
0x53a699e,
0x53ac9a1,
0x53b29a4,
0x53b89a7,
0x26aa35b1b00d906ce,
0x514a8a6,
0xa25112a1cc,
0xa249128895,
0x5122892,
0x1523274d4929d6,
0xa7314869d0,
0x4ff0a40,
0x153428e54c4a3d,
0xa1710ba85e,
0x143c21e50f687c,
0x4486a8a,
0x41c008a,
0x5568846,
0x451027c,
0x454e299,
0x4a7e540,
0x129c94c0a7053d,
0x45368dc,
0x4da2534,
0x4d9c52a,
0x4d9051e,
0x4552800,
0x59ba6c0,
0x4f346b6,
0x4f486aa,
0x517c6a2,
0x51a461f30b1838c1e80a6019a3cbfec54,
0x4da6542,
0x4a462b4,
0x287343a21d50ec877,
0x4d986c635f1ad0d526a0,
0x4c68635,
0x261831098b4c6e640,
0x58aa6a43561ae0d846ca,
0x5a78224,
0x5a72182,
0x4440d3c,
0x12ce16a4b665bb2e0b590b7e5b92d8969cb36592,
0xa22511488b,
0x50e2872,
0x50e0871,
0x541a998,
0x444e224,
0x530a7ee,
0x4fe49b1,
0x536e9b8,
0x14aea5812c69664b4a5b12de972,
0x14e6a7413a69d64eca7713be9e2,
0x1503a82941aa10509a859432184,
0x4d8c6c5,
0x4b7e5b1,
0x5ac85a7,
0x4b8259b,
0x4b76592,
0x4b38bb1]

def phraseCode22 : Array Nat :=
#[0x12ca9688b5a5b7,
0x41c80da,
0x142b2155a6a9a9,
0x1232116c8a644c58ea15d0b0859,
0x16ba35d5aecd77,
0x9b2cd986c6,
0x4960820,
0x4fb04b4,
0xa0890427d7,
0x4fbe7e0,
0x9f9cfccd5e,
0x4fca7d1,
0x9ef0fb8cf7,
0x5012909,
0x16a48c8062a30a,
0x53989cd3fc2721392a623fba70d4d0a2c3fb29b14649f5537a8d93f6a7251d28014eaa3d50229e1480a0753da90d414a7e5232835502a495082a11498a13,
0x426612e,
0x52f2947,
0xa5512fe94e,
0x52b2986,
0x52ba98c,
0x52c0991,
0x52c6995,
0x52cc998,
0x52d299b,
0x52d899e,
0x52de9a1,
0xa9314269d9,
0xa9254209d6,
0xa91941a9d3,
0x14e6290d4149d0,
0x2a3d5019fe1480a07,
0xa8e947aa40521a919492a4c,
0x4fc47e3,
0x507a83e,
0x533095d,
0x14efa7713b29d64e9a74139a9c9,
0x1451228d1428a0,
0x1540a9f94f6a7853aa9c94dea6b5361fed4d0a39,
0x14cf26853489a7,
0x533099b,
0x4b3e58a,
0x4b0659f,
0x4c5661f,
0x4d80ae5,
0x539a9904e826553a69984eb266d3b299e4ee26853be9a4,
0x13fba8993907f4,
0xa931492a46521a90147aa3a51b28c9458a2d,
0x1526284d3b299e,
0x1524a8413ac99b,
0x299452328353a6998,
0x29cc3faa90d4149d0,
0x547aa033fc2971480a07,
0x5210bbe5e21684b5a5b7,
0x4e4ab2a,
0x594e4a6,
0x4e6c936,
0x14119f99abc822,
0x13de33dcfa27da3f19fa5ad4d6b,
0x5acad63,
0xb3919d6cf0,
0xb7a19ee7bd,
0x13d31ec4f80cf8,
0x494a4ac,
0x94d0a64539,
0x500e381,
0x13dd1298f5cb2a,
0x28233f31f9dabc8223f012d0fb0ddb3e71f359ec81f]

def phraseCode (i : Nat) : Nat :=
  (if i < 1056 then (if i < 480 then (if i < 192 then (if i < 96 then phraseCode0 else phraseCode1) else (if i < 288 then phraseCode2 else (if i < 384 then phraseCode3 else phraseCode4))) else (if i < 768 then (if i < 576 then phraseCode5 else (if i < 672 then phraseCode6 else phraseCode7)) else (if i < 864 then phraseCode8 else (if i < 960 then phraseCode9 else phraseCode10)))) else (if i < 1632 then (if i < 1344 then (if i < 1152 then phraseCode11 else (if i < 1248 then phraseCode12 else phraseCode13)) else (if i < 1440 then phraseCode14 else (if i < 1536 then phraseCode15 else phraseCode16))) else (if i < 1920 then (if i < 1728 then phraseCode17 else (if i < 1824 then phraseCode18 else phraseCode19)) else (if i < 2016 then phraseCode20 else (if i < 2112 then phraseCode21 else phraseCode22))))).getD (i%96) 1

end OMA.SixCycleBound.Compact

namespace OMA.SixCycleBound.Compact

def fixed : Certificate := ⟨2363, 5141, inputCode, learnedCode, chainCode, phraseCode⟩

private theorem checked0 : window fixed.check 2363 96 = true := by decide +kernel
private theorem checked1 : window fixed.check 2459 96 = true := by decide +kernel
private theorem checked2 : window fixed.check 2555 96 = true := by decide +kernel
private theorem checked3 : window fixed.check 2651 96 = true := by decide +kernel
private theorem checked4 : window fixed.check 2747 96 = true := by decide +kernel
private theorem checked5 : window fixed.check 2843 96 = true := by decide +kernel
private theorem checked6 : window fixed.check 2939 96 = true := by decide +kernel
private theorem checked7 : window fixed.check 3035 96 = true := by decide +kernel
private theorem checked8 : window fixed.check 3131 96 = true := by decide +kernel
private theorem checked9 : window fixed.check 3227 96 = true := by decide +kernel
private theorem checked10 : window fixed.check 3323 96 = true := by decide +kernel
private theorem checked11 : window fixed.check 3419 96 = true := by decide +kernel
private theorem checked12 : window fixed.check 3515 96 = true := by decide +kernel
private theorem checked13 : window fixed.check 3611 96 = true := by decide +kernel
private theorem checked14 : window fixed.check 3707 96 = true := by decide +kernel
private theorem checked15 : window fixed.check 3803 96 = true := by decide +kernel
private theorem checked16 : window fixed.check 3899 96 = true := by decide +kernel
private theorem checked17 : window fixed.check 3995 96 = true := by decide +kernel
private theorem checked18 : window fixed.check 4091 96 = true := by decide +kernel
private theorem checked19 : window fixed.check 4187 96 = true := by decide +kernel
private theorem checked20 : window fixed.check 4283 96 = true := by decide +kernel
private theorem checked21 : window fixed.check 4379 96 = true := by decide +kernel
private theorem checked22 : window fixed.check 4475 96 = true := by decide +kernel
private theorem checked23 : window fixed.check 4571 96 = true := by decide +kernel
private theorem checked24 : window fixed.check 4667 96 = true := by decide +kernel
private theorem checked25 : window fixed.check 4763 96 = true := by decide +kernel
private theorem checked26 : window fixed.check 4859 96 = true := by decide +kernel
private theorem checked27 : window fixed.check 4955 96 = true := by decide +kernel
private theorem checked28 : window fixed.check 5051 90 = true := by decide +kernel

theorem refute {e : Cert.E} (m : Cert.Model e) : False := by
  have covers (j : ℕ) (lo : fixed.base ≤ j) (hi : j ≤ 5140) : fixed.check j = true := by
    change 2363 ≤ j at lo
    by_cases h14 : j < 3707
    · by_cases h7 : j < 3035
      · by_cases h3 : j < 2651
        · by_cases h1 : j < 2459
          · exact window_sound _ 2363 96 j checked0 (by omega) (by omega)
          · by_cases h2 : j < 2555
            · exact window_sound _ 2459 96 j checked1 (by omega) (by omega)
            · exact window_sound _ 2555 96 j checked2 (by omega) (by omega)
        · by_cases h5 : j < 2843
          · by_cases h4 : j < 2747
            · exact window_sound _ 2651 96 j checked3 (by omega) (by omega)
            · exact window_sound _ 2747 96 j checked4 (by omega) (by omega)
          · by_cases h6 : j < 2939
            · exact window_sound _ 2843 96 j checked5 (by omega) (by omega)
            · exact window_sound _ 2939 96 j checked6 (by omega) (by omega)
      · by_cases h10 : j < 3323
        · by_cases h8 : j < 3131
          · exact window_sound _ 3035 96 j checked7 (by omega) (by omega)
          · by_cases h9 : j < 3227
            · exact window_sound _ 3131 96 j checked8 (by omega) (by omega)
            · exact window_sound _ 3227 96 j checked9 (by omega) (by omega)
        · by_cases h12 : j < 3515
          · by_cases h11 : j < 3419
            · exact window_sound _ 3323 96 j checked10 (by omega) (by omega)
            · exact window_sound _ 3419 96 j checked11 (by omega) (by omega)
          · by_cases h13 : j < 3611
            · exact window_sound _ 3515 96 j checked12 (by omega) (by omega)
            · exact window_sound _ 3611 96 j checked13 (by omega) (by omega)
    · by_cases h21 : j < 4379
      · by_cases h17 : j < 3995
        · by_cases h15 : j < 3803
          · exact window_sound _ 3707 96 j checked14 (by omega) (by omega)
          · by_cases h16 : j < 3899
            · exact window_sound _ 3803 96 j checked15 (by omega) (by omega)
            · exact window_sound _ 3899 96 j checked16 (by omega) (by omega)
        · by_cases h19 : j < 4187
          · by_cases h18 : j < 4091
            · exact window_sound _ 3995 96 j checked17 (by omega) (by omega)
            · exact window_sound _ 4091 96 j checked18 (by omega) (by omega)
          · by_cases h20 : j < 4283
            · exact window_sound _ 4187 96 j checked19 (by omega) (by omega)
            · exact window_sound _ 4283 96 j checked20 (by omega) (by omega)
      · by_cases h25 : j < 4763
        · by_cases h23 : j < 4571
          · by_cases h22 : j < 4475
            · exact window_sound _ 4379 96 j checked21 (by omega) (by omega)
            · exact window_sound _ 4475 96 j checked22 (by omega) (by omega)
          · by_cases h24 : j < 4667
            · exact window_sound _ 4571 96 j checked23 (by omega) (by omega)
            · exact window_sound _ 4667 96 j checked24 (by omega) (by omega)
        · by_cases h27 : j < 4955
          · by_cases h26 : j < 4859
            · exact window_sound _ 4763 96 j checked25 (by omega) (by omega)
            · exact window_sound _ 4859 96 j checked26 (by omega) (by omega)
          · by_cases h28 : j < 5051
            · exact window_sound _ 4955 96 j checked27 (by omega) (by omega)
            · exact window_sound _ 5051 90 j checked28 (by omega) (by omega)
  have sat := fixed.entry_holds m 5140 covers
  have last : fixed.entry 5140 = ⟨0,0⟩ := by decide +kernel
  exact not_empty _ (last ▸ sat)

end OMA.SixCycleBound.Compact
end

namespace OMA.SixCycleBound

theorem triangle_case : Regular18 := by
  intro V _ _ G _ n hl hd _
  by_contra hf
  obtain ⟨e,m⟩ := Cert.model_of_order18 G hl hd hf n
  exact Compact.refute m

theorem fixed_six : FullSix := full_of_h4 (core_of_triangle triangle_case)

end OMA.SixCycleBound

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1.H4 :=
  OMA.SixCycleBound.core_of_triangle OMA.SixCycleBound.triangle_case
