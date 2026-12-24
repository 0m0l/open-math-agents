import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R5

/-!
# A degree-sensitive cut bound for directed girth at least five

The four-free estimate is due to Liang and Xu (arXiv:1204.4516, Theorem 1.4).
Credit to @LAPRAI for the statement and @zxcipo753 for R5 (#286131).
Related work includes @Air-crypto's cut induction in R4 (#155774),
@AlexZander-666's four-free strict-core proof in R4.H2, and @zxcipo753's
return count in R4.H1.R1 (#286999).

This direct proof for R5 uses ranks and signed costs. For any positive
common upper bound d on the in- and outdegrees, it gives the refinement
(4d+2) times the number of arcs deleted at most d times the number of
ordered missing pairs. For every exit from a two-step ball there are two
ordinary charges on the reverse cut. The missing pair between the ball
center and the exit tail provides a third charge, used at most d times.
-/

namespace GirthFive

open Finset
open scoped Classical
open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

noncomputable section

variable {V : Type}

private def mark (P : Prop) : ℤ := if P then 1 else 0

private lemma mono_mark {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  unfold mark
  split_ifs <;> first | contradiction | omega | tauto

private def back (R : V → V → Prop) (x y : V) : Prop := R y x

private def reach (R : V → V → Prop) (x y : V) : Prop :=
  R x y ∨ ∃ a, R x a ∧ R a y

private def straight (R : V → V → Prop) : Prop :=
  ∀ x y, reach R x y → ¬ reach R y x

private def gap (R : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ R x y ∧ ¬ R y x

private def leaves (R : V → V → Prop) (v x y : V) : Prop :=
  reach R v x ∧ ¬ reach R v y ∧ R x y

private def missing (R : V → V → Prop) (v x y : V) : Prop :=
  reach R v x ∧ ¬ reach R v y ∧ gap R x y

private def bounded (R : V → V → Prop) (d : ℤ) : Prop :=
  ∀ S : Finset V, ∀ x, (∑ y ∈ S, mark (R x y)) ≤ d

variable {R : V → V → Prop} {d : ℤ}

private lemma reach_back (R : V → V → Prop) (x y : V) :
    reach (back R) x y ↔ reach R y x := by
  simp only [reach, back, and_comm]

private lemma straight_back (h : straight R) : straight (back R) := by
  intro x y e f
  exact h y x ((reach_back _ _ _).mp e) ((reach_back _ _ _).mp f)

/-- The two distinct ordinary reverse-cut charges and one charge at the center. -/
private lemma images (h : straight R) {v x y : V} (a : leaves R v x y) :
    ¬ R v x ∧ missing (back R) y x v ∧ missing (back R) x v y ∧
    missing (back R) x v x := by
  obtain ⟨t,u,e⟩ := a
  have vx : ¬ R v x := fun g => u (Or.inr ⟨x,g,e⟩)
  have xv : ¬ R x v := fun g => h v x t (Or.inl g)
  have yv : ¬ R y v := fun g => h v x t (Or.inr ⟨y,e,g⟩)
  have ne : v ≠ x := by rintro rfl; exact h _ _ t t
  have ny : v ≠ y := by rintro rfl; exact xv e
  have nn : ¬ reach R x x := fun g => h _ _ g g
  simp only [missing, reach_back]
  exact ⟨vx, ⟨Or.inl e, u, ne.symm, vx, xv⟩,
    ⟨t, h _ _ (Or.inl e), ny, yv, fun g => u (Or.inl g)⟩, ⟨t, nn, ne, xv, vx⟩⟩

private def reserve (R : V → V → Prop) (v x y : V) : ℤ :=
  if y = v then mark (missing R v x v) else 0

private lemma payment (h : straight R) (v x y : V) :
    mark (leaves R y x v) + mark (leaves R x v y) + reserve (back R) v x y ≤
      mark (missing (back R) v x y) := by
  by_cases a : leaves R y x v
  · have b : ¬ leaves R x v y := fun e => (images h e).1 a.2.2
    have e : y ≠ v := by
      rintro rfl
      exact h _ _ a.1 (Or.inl a.2.2)
    simp [reserve, mark, a, b, e, (images h a).2.1]
  by_cases b : leaves R x v y
  · have e : y ≠ v := by
      rintro rfl
      exact b.2.1 b.1
    simp [reserve, mark, a, b, e, (images h b).2.2.1]
  by_cases e : y = v
  · subst y
    simp [mark, reserve, a, b]
  · simp [reserve, mark, a, b, e]
    split <;> omega

private lemma extra (h : straight R) (hd : bounded R d) (S : Finset V) (v x : V) :
    ∑ y ∈ S, mark (leaves R v x y) ≤ d * mark (missing (back R) x v x) := by
  by_cases b : missing (back R) x v x
  · rw [show mark (missing (back R) x v x) = 1 from if_pos b, mul_one]
    refine le_trans ?_ (hd S x)
    exact sum_le_sum fun _ _ => mono_mark (fun u => u.2.2)
  · rw [show mark (missing (back R) x v x) = 0 from if_neg b, mul_zero]
    exact le_of_eq (sum_eq_zero fun _ _ => if_neg fun u => b (images h u).2.2.2)

private def triples (S : Finset V) (f : V → V → V → ℤ) : ℤ :=
  ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, f v x y

private lemma exchange (S : Finset V) (f : V → V → V → ℤ) :
    triples S (fun v x y => f x v y) = triples S f := by
  unfold triples
  rw [sum_comm]

private lemma reverse (S : Finset V) (f : V → V → V → ℤ) :
    triples S (fun v x y => f y x v) = triples S f := by
  refine (exchange S (fun v x y => f y v x)).trans ?_
  refine Eq.trans ?_ (exchange S f)
  exact sum_congr rfl fun _ _ => sum_comm

private def exits (R : V → V → Prop) (v x y : V) : ℤ := mark (leaves R v x y)
private def holes (R : V → V → Prop) (v x y : V) : ℤ := mark (missing R v x y)

private lemma charge (h : straight R) (hd : bounded R d) (hn : 0 ≤ d) (S : Finset V) :
    (2*d+1) * triples S (exits R) ≤ d * triples S (holes (back R)) := by
  have a : triples S (fun v x y => exits R y x v) + triples S (fun v x y => exits R x v y)
      + triples S (reserve (back R)) ≤ triples S (holes (back R)) := by
    simp only [triples, ← sum_add_distrib]
    exact sum_le_sum fun v _ => sum_le_sum fun x _ => sum_le_sum fun y _ => payment h v x y
  rw [reverse S (exits R),exchange S (exits R)] at a
  have b : triples S (exits R) ≤ d * triples S (reserve (back R)) := by
    rw [← exchange S (exits R)]
    unfold triples
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    simpa only [exits, reserve, sum_ite_eq', if_pos hv] using extra h hd S x v
  linarith only [mul_le_mul_of_nonneg_left a hn,b]

private def cost (R : V → V → Prop) (d : ℤ) (S : Finset V) (v : V) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ S, ((2*d+1) * exits R v x y - d * holes R v x y)

private lemma total (h : straight R) (hd : bounded R d) (hn : 0 ≤ d) (S : Finset V) :
    ∑ v ∈ S, cost R d S v ≤
      d * triples S (holes (back R)) - d * triples S (holes R) := by
  simp only [cost, sum_sub_distrib, ← mul_sum]
  exact sub_le_sub_right (charge h hd hn S) _

private def cheap (R : V → V → Prop) (d : ℤ) (S : Finset V) : Prop :=
  ∃ v ∈ S, (∃ x ∈ S, reach R v x) ∧ cost R d S v ≤ 0

private lemma positive {S : Finset V} (a : ∃ x ∈ S, ∃ y ∈ S, R x y)
    (hh : ¬ cheap R d S) : 0 < ∑ v ∈ S, cost R d S v := by
  have pos (v : V) (hv : v ∈ S) (hx : ∃ x ∈ S, reach R v x) : 0 < cost R d S v :=
    lt_of_not_ge fun h => hh ⟨v,hv,hx,h⟩
  apply sum_pos'
  · intro v hv
    by_cases he : ∃ x ∈ S, reach R v x
    · exact (pos v hv he).le
    · apply le_of_eq
      symm
      apply sum_eq_zero
      intro x hx
      have h : ¬ reach R v x := fun g => he ⟨x,hx,g⟩
      simp [exits,holes,mark,leaves,missing,h]
  · obtain ⟨v,hv,x,hx,e⟩ := a
    exact ⟨v,hv,pos v hv ⟨x,hx,Or.inl e⟩⟩

private lemma choose (h : straight R) (hd : bounded R d) (hr : bounded (back R) d)
    (hn : 0 ≤ d) {S : Finset V} (a : ∃ x ∈ S, ∃ y ∈ S, R x y) :
    cheap R d S ∨ cheap (back R) d S := by
  by_contra! fail
  have b : ∃ x ∈ S, ∃ y ∈ S, back R x y := by
    obtain ⟨x,hx,y,hy,e⟩ := a
    exact ⟨y,hy,x,hx,e⟩
  have pf := lt_of_lt_of_le (positive a fail.1) (total h hd hn S)
  have pr := lt_of_lt_of_le (positive b fail.2) (total (straight_back h) hr hn S)
  rw [show back (back R) = R from rfl] at pr
  linarith

private def tariff (R : V → V → Prop) (d : ℤ) (x y : V) : ℤ :=
  (2*d+1) * mark (R x y) - d * mark (gap R x y)

private def bill (R : V → V → Prop) (d : ℤ) (r : V → ℕ) (x y : V) : ℤ :=
  (4*d+2) * mark (R x y ∧ r y ≤ r x) - d * mark (gap R x y)

private def box (A B : Finset V) (f : V → V → ℤ) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, f x y

private lemma turn (A B : Finset V) (f : V → V → ℤ) :
    box B A f = box A B (fun x y => f y x) := by
  unfold box
  rw [sum_comm]

private lemma gap_symm (R : V → V → Prop) (x y : V) : gap R y x ↔ gap R x y := by
  simp only [gap, ne_eq, eq_comm, and_comm]

private lemma split_cost (R : V → V → Prop) (d : ℤ) (S : Finset V) (v : V) :
    cost R d S v =
      box (S.filter (reach R v)) (S.filter (fun x => ¬ reach R v x)) (tariff R d) := by
  unfold cost box
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : reach R v x
  · rw [if_pos hx,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : reach R v y <;>
      simp [exits,holes,leaves,missing,tariff,mark,hx,hy]
  · rw [if_neg hx]
    simp [exits,holes,leaves,missing,mark,hx]

private def partition [DecidableEq V] (R : V → V → Prop) (d : ℤ) (S : Finset V) : Prop :=
  ∃ A B : Finset V, A ⊂ S ∧ B ⊂ S ∧ Disjoint A B ∧ A ∪ B = S ∧
    box A B (tariff R d) ≤ 0

private lemma part [DecidableEq V] {S : Finset V} (h : straight R) (p : cheap R d S) :
    partition R d S := by
  obtain ⟨v,hv,⟨x,hx,e⟩,b⟩ := p
  rw [split_cost] at b
  refine ⟨S.filter (reach R v), S.filter (fun x => ¬ reach R v x),
    ⟨filter_subset _ _, ?_⟩, ⟨filter_subset _ _, ?_⟩, ?_, ?_, b⟩
  · intro sub
    have u := (mem_filter.mp (sub hv)).2
    exact h _ _ u u
  · intro sub
    exact (mem_filter.mp (sub hx)).2 e
  · exact disjoint_left.mpr fun _ a c => (mem_filter.mp c).2 (mem_filter.mp a).2
  · ext z
    simp only [mem_union, mem_filter]
    tauto

private lemma part_back [DecidableEq V] {S : Finset V} (p : partition (back R) d S) :
    partition R d S := by
  obtain ⟨A,B,ha,hb,disj,eq,q⟩ := p
  refine ⟨B,A,hb,ha,disj.symm,(union_comm _ _).trans eq,?_⟩
  rw [turn A B]
  have ht : (fun x y => tariff R d y x) = tariff (back R) d := by
    funext x y
    unfold tariff
    rw [show gap R y x ↔ gap (back R) x y from by
      simp only [gap, back, ne_eq, eq_comm]]
    rfl
  rwa [ht]

/-- Put B first, then A. Only the arcs A to B violate the new rank across the cut. -/
private lemma concatenate [DecidableEq V] {A B : Finset V} (u t : V → ℕ)
    (hu : box A A (bill R d u) ≤ 0) (ht : box B B (bill R d t) ≤ 0)
    (disj : Disjoint A B) (bound : box A B (tariff R d) ≤ 0) :
    ∃ r : V → ℕ, box (A ∪ B) (A ∪ B) (bill R d r) ≤ 0 := by
  let r (x : V) := if x ∈ A then B.sup t + 1 + u x else t x
  have ha (x : V) (hx : x ∈ A) : r x = B.sup t + 1 + u x := if_pos hx
  have hb (x : V) (hx : x ∈ B) : r x = t x :=
    if_neg fun e => disjoint_left.mp disj e hx
  have ba : box A A (bill R d r) = box A A (bill R d u) := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [bill, ha x hx, ha y hy, add_le_add_iff_left]
  have bb : box B B (bill R d r) = box B B (bill R d t) := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [bill, hb x hx, hb y hy]
  have cross : box A B (bill R d r) + box B A (bill R d r) = 2 * box A B (tariff R d) := by
    rw [turn A B]
    unfold box
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have hr : r y < r x := by
      rw [ha x hx,hb y hy]
      have q : t y ≤ B.sup t := le_sup hy
      omega
    simp only [bill,tariff,hr.le,not_le.mpr hr,and_true,and_false,gap_symm R x y]
    rw [show mark False = 0 from if_neg id]
    ring
  have expand : box (A ∪ B) (A ∪ B) (bill R d r) =
      (box A A (bill R d r) + box A B (bill R d r)) +
      (box B A (bill R d r) + box B B (bill R d r)) := by
    simp only [box, sum_union disj, sum_add_distrib]
  refine ⟨r, ?_⟩
  rw [expand,ba,bb]
  linarith only [hu,ht,cross,bound]

private lemma order_exists [DecidableEq V] (h : straight R) (hd : bounded R d)
    (hr : bounded (back R) d) (hn : 0 ≤ d) (S : Finset V) :
    ∃ r : V → ℕ, box S S (bill R d r) ≤ 0 := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases e : ∃ x ∈ S, ∃ y ∈ S, R x y
    · have q : partition R d S := by
        rcases choose h hd hr hn e with p | p
        · exact part h p
        · exact part_back (part (straight_back h) p)
      obtain ⟨A,B,ha,hb,disj,eqt,b⟩ := q
      obtain ⟨a,ua⟩ := ih A ha
      obtain ⟨t,ut⟩ := ih B hb
      rw [←eqt]
      exact concatenate a t ua ut disj b
    · refine ⟨fun _ => 0, ?_⟩
      refine sum_nonpos fun x hx => sum_nonpos fun y hy => ?_
      have f : ¬ R x y := fun a => e ⟨x,hx,y,hy,a⟩
      simp [bill,mark,f]
      split <;> omega

private lemma four_free {G : Digraph V}
    (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle G c) :
    straight G.Adj := by
  have ne {x y : V} (e : G.Adj x y) : x ≠ y := by
    rintro rfl
    exact hs 1 (fun _ => x) (by decide)
      ⟨le_rfl,fun i j _ => Subsingleton.elim i j,fun _ => e⟩
  have two {x y : V} (e : G.Adj x y) (f : G.Adj y x) : False := by
    apply hs 2 ![x,y] (by decide)
    refine ⟨by decide,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ne e, ne f]
    · intro i
      fin_cases i
      · exact e
      · exact f
  have three {x y z : V} (e : G.Adj x y) (f : G.Adj y z) (g : G.Adj z x) : False := by
    apply hs 3 ![x,y,z] (by decide)
    refine ⟨by decide,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [ne e, ne f, ne g, (ne e).symm, (ne f).symm, (ne g).symm]
    · intro i
      fin_cases i
      · exact e
      · exact f
      · exact g
  intro x z a b
  rcases a with e | ⟨y,e,f⟩ <;> rcases b with g | ⟨w,g,k⟩
  · exact two e g
  · exact three e g k
  · exact three e f g
  have h1 : x ≠ z := by rintro rfl; exact two e f
  have h2 : y ≠ w := by rintro rfl; exact two f g
  apply hs 4 ![x,y,z,w] le_rfl
  refine ⟨by decide,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ne e, ne f, ne g, ne k, h1, h2, (ne e).symm, (ne f).symm,
        (ne g).symm, (ne k).symm, h1.symm, h2.symm]
  · intro i
    fin_cases i
    · exact e
    · exact f
    · exact g
    · exact k

private lemma marked (S : Finset V) (P : V → Prop) [DecidablePred P] :
    (∑ x ∈ S, mark (P x)) = ((S.filter P).card : ℤ) := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [mark,h]

private lemma count [Fintype V] (P : V → V → Prop) [DecidableRel P] :
    (∑ x : V, ∑ y : V, mark (P x y)) =
      (((univ : Finset (V × V)).filter fun p => P p.1 p.2).card : ℤ) := by
  rw [← Fintype.sum_prod_type' (fun x y => mark (P x y))]
  exact marked univ (fun p : V × V => P p.1 p.2)

private lemma of_degree [Fintype V] (R : V → V → Prop) [DecidableRel R] {k : ℕ}
    (hd : ∀ x, (univ.filter (R x)).card ≤ k) : bounded R (k : ℤ) := by
  intro S x
  rw [marked S (R x)]
  have h : (S.filter (R x)).card ≤ k :=
    (card_le_card (filter_subset_filter (R x) (subset_univ S))).trans (hd x)
  exact_mod_cast h

/-- A degree correction to the four-free estimate, valid at every graph order. -/
private lemma degree_bound [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle G c)
    (k : ℕ) (hd : ∀ x, (univ.filter (G.Adj x)).card ≤ k)
    (hr : ∀ x, (univ.filter (fun y => G.Adj y x)).card ≤ k) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      (4*k+2) * F.card ≤ k * orderedNonEdges G := by
  obtain ⟨r,b⟩ := order_exists (four_free hs) (of_degree G.Adj hd)
    (of_degree (fun x y => G.Adj y x) hr) (by positivity) univ
  let F := (univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1
  refine ⟨F,fun _ f => (mem_filter.mp f).2.1, ?_, ?_⟩
  · rintro m c ⟨hm,_,e⟩
    have nonempty : (univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0,hm⟩,mem_univ _⟩
    obtain ⟨i,_,maxi⟩ := exists_max_image _ (fun j => r (c j)) nonempty
    exact (e i).2 (mem_filter.mpr ⟨mem_univ _,(e i).1,maxi _ (mem_univ _)⟩)
  · simp only [box, bill, gap, sum_sub_distrib, ← mul_sum] at b
    rw [count (fun x y => G.Adj x y ∧ r y ≤ r x),
      count (fun x y => x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x)] at b
    have hb : (4*(k:ℤ)+2) * (F.card:ℤ) ≤ (k:ℤ) * orderedNonEdges G := sub_nonpos.mp b
    exact_mod_cast hb

end
end GirthFive

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R5.H2 := by
  intro V _ _ G _ hn hs _
  obtain ⟨F,hedge,hacyc,b⟩ := GirthFive.degree_bound G hs (Fintype.card V)
    (fun _ => Finset.card_le_univ _) (fun _ => Finset.card_le_univ _)
  refine ⟨F,hedge,hacyc,?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < Fintype.card V by omega)
  calc
    _ = 4 * Fintype.card V * F.card := by ring
    _ ≤ (4 * Fintype.card V + 2) * F.card := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ ≤ _ := b
