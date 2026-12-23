import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @sturdy4days. H2 of @ordinarybob's reduction #187624,
-- following @Dugongue, @dogaozden and @Balllvin. The sparse threshold
-- discussed by @TheBeems explains the split.

/-
Any triangle-free three-colorable graph with at most 13 n² / 100 edges
admits the required cut. Starting from the cut with one class alone,
allow moves in both other classes. The loss from double counting moves
is at most twice the product of the two set sizes. Extend this bilinear
inequality to the unit boxes and cap the move fractions at one. For
the signed neighbor-color differences d this yields
  5000 sum (3 n² d² - 4 d⁴) ≤ 59 n⁵
if every cut misses at least n²/25 edges.

Related work includes the stronger informal three-color result of
Cinna Davis, A sharp cut in every three-colourable triangle-free graph
(review of scope dated 12 December 2026),
https://itsdavis.com/solved-conjectures/results/erdos-23-vega/three-colours/
which also uses switching moments, with six samples and additional
inputs. The estimate above also follows by taking v=0 and s=1/2 in
Davis's switching inequality (2),
https://itsdavis.com/solved-conjectures/results/erdos-23-vega/three-colour-imbalance-moments/
and using J ≤ H². Here we prove this bound directly and combine it
with a five-sample integer certificate computed for this range.

The method is flag algebras (A. Razborov, JSL 72 (2007), 1239–1282).
See also Balogh, Clemen and Lidický, Max Cuts in Triangle-free Graphs,
arXiv:2103.14179. The packing, cancellation and summation lemmas adapt
our earlier three-color proof for the separate Erdos128 problem.
Sample five vertices independently with replacement, subtracting the
first color modulo 3. A weighted sum of eight rooted cuts, 62 squares
and one moment term has nonnegative total. The sign test adds three
differences that cancel over ordered tuples for a coloring and its
reflection. The corrected score is strictly negative at every valid
assignment, a contradiction.
-/

open SimpleGraph Finset
namespace ColoredFive
variable {V : Type} [Fintype V]

private def obj (a b : V → ℤ) := ∑ x, a x * b x
private def mass (a : V → ℤ) := ∑ x, a x
private def vec (u : V → Bool) (x : V) : ℤ := (u x).toNat
private def cap (n d : ℤ) := min n (max 0 (3*d))

/-- A binary linear inequality extends to the box by selecting all
positive coefficients of the underlying linear form. -/
private lemma affine (n M K : ℤ) (a q : V → ℤ) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ n)
    (hn : 0 ≤ n)
    (h : ∀ u : V → Bool, 50 * obj (vec u) a ≤ M + K * mass (vec u)) :
    50 * obj q a ≤ n * M + K * mass q := by
  let u : V → Bool := fun x => decide (K ≤ 50 * a x)
  have point (x : V) : 50 * (q x * a x) - K * q x ≤
      n * (50 * (vec u x * a x) - K * vec u x) := by
    by_cases hx : K ≤ 50 * a x
    · simp only [vec,u,decide_eq_true hx,Bool.toNat_true,Nat.cast_one]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hq x).2) (sub_nonneg.mpr hx)]
    · simp only [vec,u,decide_eq_false hx,Bool.toNat_false,Nat.cast_zero]
      nlinarith only [mul_nonneg (hq x).1 (sub_nonneg.mpr (le_of_not_ge hx))]
  have hh := Finset.sum_le_sum (s := univ) fun x _ => point x
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hh
  simp only [obj,mass] at h ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left (h u) hn]

/- a and b are the savings for moving vertices of the two merged
classes, each extended by zero. L is 25 times the ordered cost of
the initial cut minus 2 n². -/
private def Bounds (a b : V → ℤ) (L : ℤ) : Prop :=
  ∀ u v : V → Bool, 50 * (obj (vec u) a + obj (vec v) b) ≤
      L + 100 * mass (vec u) * mass (vec v)

/-- Extend the two-set inequality to simultaneous fractional moves
with denominator n. Fixing one side makes the other side affine. -/
private lemma both (n L : ℤ) (hn : 0 ≤ n) (a b q r : V → ℤ)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ n) (hr : ∀ x, 0 ≤ r x ∧ r x ≤ n)
    (h : Bounds a b L) :
    50*n*(obj q a + obj r b) ≤ n^2 * L + 100 * mass q * mass r := by
  have one (u : V → Bool) : 50 * obj r b ≤
      n * (L - 50 * obj (vec u) a) + 100 * mass (vec u) * mass r := by
    apply affine _ _ _ _ _ hr hn
    intro v
    linarith only [h u v]
  have two : 50 * obj q (fun x => n*a x) ≤
      n * (n*L - 50 * obj r b) + 100 * mass r * mass q := by
    apply affine _ _ _ _ _ hq hn
    intro u
    have aux : obj (vec u) (fun x => n*a x) = n * obj (vec u) a := by
      rw [obj,obj,Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
    rw [aux]
    linarith only [one u]
  have aux : obj q (fun x => n*a x) = n * obj q a := by
    rw [obj,obj,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [aux] at two
  linarith only [two]

/-- For q = min(n,3 max(d,0)), the two one-sided inequalities give
25 sum q ≤ 3 L. The product in the two-sided inequality is then at
most one quarter of this mass squared. Use 2 L ≤ n². -/
private lemma capped (n L : ℤ) (hn : 0 ≤ n) (a b : V → ℤ)
    (h : Bounds a b L) (hL : 2*L ≤ n^2) :
    2500 * n * (obj (fun x => cap n (a x)) a + obj (fun x => cap n (b x)) b) ≤
    59 * n^2 * L := by
  let q := fun x => cap n (a x)
  let r := fun x => cap n (b x)
  let u := fun x => decide (0 < a x)
  let v := fun x => decide (0 < b x)
  let z : V → Bool := fun _ => false
  have hz (f : V → ℤ) : obj (vec z) f = 0 := by simp [obj,vec,z]
  have hzm : mass (vec z) = 0 := by simp [mass,vec,z]
  have ha := h u z
  have hb := h z v
  rw [hz,hzm] at ha hb
  have small (f : V → ℤ) :
      mass (fun x => cap n (f x)) ≤ 3 * obj (vec (fun x => decide (0 < f x))) f := by
    rw [mass,obj,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : 0 < f x
    · simp only [vec,decide_eq_true hx,Bool.toNat_true,cap]
      omega
    · simp only [vec,decide_eq_false hx,Bool.toNat_false,cap]
      omega
  have hq (x : V) : 0 ≤ q x ∧ q x ≤ n := by dsimp [q,cap];omega
  have hr (x : V) : 0 ≤ r x ∧ r x ≤ n := by dsimp [r,cap];omega
  have hzero : 0 ≤ mass q + mass r :=
    add_nonneg (Finset.sum_nonneg fun x _ => (hq x).1) (Finset.sum_nonneg fun x _ => (hr x).1)
  have hsum : 25 * (mass q + mass r) ≤ 3 * L := by
    dsimp [q,r]
    dsimp [u,v] at ha hb
    linarith only [ha,hb,small a, small b]
  have h2 := mul_self_le_mul_self (by positivity : 0 ≤ 25 * (mass q + mass r)) hsum
  have h3 := mul_le_mul_of_nonneg_right hL (by omega : 0 ≤ L)
  have h4 := both n L hn a b q r hq hr h
  change 2500 * n * (obj q a + obj r b) ≤ _
  linarith only [h2,h3,h4,sq_nonneg (mass q - mass r)]

private lemma minorant (n d : ℤ) (hn : 0 ≤ n) :
    3*n^2*d^2 - 4*d^4 ≤ n^2 * (cap n d * d + cap n (-d) * (-d)) := by
  have aux (x : ℤ) (hx : 0 ≤ x) :
      3*n^2*x^2 - 4*x^4 ≤ n^2 * (cap n x * x + cap n (-x) * (-x)) := by
    have hneg : cap n (-x) = 0 := by unfold cap;omega
    rw [hneg]
    rcases le_total n (3*x) with h|h
    · rw [show cap n x = n by unfold cap; omega]
      linarith only [mul_nonneg (mul_nonneg hx (sq_nonneg (n-2*x))) (add_nonneg hn hx)]
    · rw [show cap n x = 3*x by unfold cap;omega]
      linarith only [sq_nonneg (x^2)]
  rcases le_total 0 d with h|h
  · exact aux d h
  · have hi := aux (-d) (by omega)
    rw [neg_neg] at hi
    linarith only [hi]
private def mono (p q e : Bool) : ℤ := if p = q then e.toNat else 0
private def base (i a : Fin 3) := decide (a = i)
private def moved (i a : Fin 3) (u v : Bool) : Bool :=
  if a = i then true else if a = i+1 then u else v
private def pm (c : Fin 3) (b : Bool) : ℤ :=
  if c = 1 then b.toNat else -(b.toNat : ℤ)
private def lval (i a : Fin 3) (d : ℤ) : ℤ := if a = i+1 then d else 0
private def rval (i a : Fin 3) (d : ℤ) : ℤ := if a = i+2 then -d else 0
private def changeAt (i a b : Fin 3) (u v e : Bool) : ℤ :=
  (u.toNat : ℤ) * lval i a (pm (b-a) e) + (v.toNat : ℤ) * rval i a (pm (b-a) e)

/- Move vertices selected by u in the next color and v in the
previous color. The last term pays for moving both ends of an edge.
The Boolean selectors on vertices of the wrong class are ignored
by the cut and can only increase this upper bound. -/
set_option maxHeartbeats 900000 in
private lemma edgeMove : ∀ i a b : Fin 3, ∀ u v w z e : Bool, (e = true → a ≠ b) →
    mono (moved i a u v) (moved i b w z) e +
      changeAt i a b u v e + changeAt i b a w z e ≤
    mono (base i a) (base i b) e + 2 * ((u.toNat : ℤ)*z.toNat + (w.toNat : ℤ)*v.toNat) := by
  decide +kernel

private lemma baseCount : ∀ a b : Fin 3, ∀ e : Bool, (e = true → a ≠ b) →
    mono (base 0 a) (base 0 b) e + mono (base 1 a) (base 1 b) e +
    mono (base 2 a) (base 2 b) e = (e.toNat : ℤ) := by
  decide +kernel

private def term (n d : ℤ) (i a : Fin 3) :=
  cap n (lval i a d) * lval i a d + cap n (rval i a d) * rval i a d

private lemma term_sum (n d : ℤ) (a : Fin 3) :
    term n d 0 a + term n d 1 a + term n d 2 a = cap n d * d + cap n (-d) * (-d) := by
  rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 from by decide) a with rfl|rfl|rfl <;>
    simp +decide [term,lval,rval] <;> ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]
private def bit (x y : V) : Bool := decide (G.Adj x y)
private def Proper (c : V → Fin 3) := ∀ x y, G.Adj x y → c x ≠ c y
private def cost (b : V → Bool) := ∑ x, ∑ y, mono (b x) (b y) (bit G x y)
private def Hard := ∀ b, 2 * (Fintype.card V : ℤ)^2 ≤ 25 * cost G b
private def gap (c : V → Fin 3) (i : Fin 3) :=
  25 * cost G (fun x => base i (c x)) - 2 * (Fintype.card V : ℤ)^2
private def delta (c : V → Fin 3) (x : V) :=
  ∑ y, pm (c y - c x) (bit G x y)

omit [Fintype V] in
private lemma bit_row (S : Finset V) (x : V) :
    (∑ y ∈ S, ((bit G x y).toNat : ℤ)) = (#(S.filter (G.Adj x)) : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [bit, h]

private lemma bit_edges :
    (∑ x, ∑ y, ((bit G x y).toNat : ℤ)) = 2 * (G.edgeSet.ncard : ℤ) := by
  have hd (x : V) : #(univ.filter (G.Adj x)) = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext
    simp
  simp only [bit_row, hd]
  rw [← Nat.cast_sum]
  have h : (∑ x, G.degree x) = 2*G.edgeSet.ncard := by
    simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using
      G.sum_degrees_eq_twice_card_edges
  rw [h]
  push_cast
  rfl

private lemma monochromatic (b : V → Bool) :
    ∃ S : Finset (Sym2 V), cost G b = 2*(S.card : ℤ) ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v), w.IsCycle → Even w.length := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ b x = b y
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hadj (x y : V) : H.Adj x y ↔ G.Adj x y ∧ b x = b y := Iff.rfl
  refine ⟨H.edgeFinset,?_,?_⟩
  · have point (x y : V) : mono (b x) (b y) (bit G x y) = ((bit H x y).toNat : ℤ) := by
      by_cases h : b x = b y <;> simp [bit,mono,h,hadj]
    simp only [cost,point,bit_edges]
    rw [← Set.ncard_coe_finset H.edgeFinset,coe_edgeFinset]
  · intro v w _
    have coloring : (G.deleteEdges (H.edgeFinset : Set (Sym2 V))).Coloring Bool :=
      Coloring.mk b (by
        intro x y hab heq
        obtain ⟨had,hn⟩ := SimpleGraph.deleteEdges_adj.mp hab
        exact hn (by simp [hadj,had,heq]))
    exact (coloring.even_length_iff_congr w).mpr Iff.rfl

private lemma gap_sum (c : V → Fin 3) (hc : Proper G c)
    (he : 100 * (G.edgeSet.ncard : ℤ) ≤ 13 * (Fintype.card V : ℤ)^2) :
    2 * (gap G c 0 + gap G c 1 + gap G c 2) ≤ (Fintype.card V : ℤ)^2 := by
  have h : cost G (fun x => base 0 (c x)) + cost G (fun x => base 1 (c x)) +
      cost G (fun x => base 2 (c x)) = 2 * (G.edgeSet.ncard : ℤ) := by
    rw [← bit_edges]
    simp only [cost,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact baseCount _ _ _ (fun e => hc x y (of_decide_eq_true e))
  unfold gap
  linarith only [h,he]

private lemma change_sum (c : V → Fin 3) (i : Fin 3) (u v : V → Bool) :
    (∑ x, ∑ y, changeAt i (c x) (c y) (u x) (v x) (bit G x y)) =
    obj (vec u) (fun x => lval i (c x) (delta G c x)) +
    obj (vec v) (fun x => rval i (c x) (delta G c x)) := by
  unfold obj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [vec,changeAt,lval,rval,delta,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_neg_distrib]

private lemma mass_prod (u v : V → Bool) :
    (∑ x, ∑ y, ((u x).toNat : ℤ) * (v y).toNat) = mass (vec u) * mass (vec v) := by
  simp only [mass,vec,← Finset.mul_sum,← Finset.sum_mul]

private lemma cut_bound (h : Hard G) (c : V → Fin 3) (hc : Proper G c) (i : Fin 3) :
    Bounds (fun x => lval i (c x) (delta G c x))
      (fun x => rval i (c x) (delta G c x)) (gap G c i) := by
  intro u v
  let f := fun x => moved i (c x) (u x) (v x)
  let a := fun x y => changeAt i (c x) (c y) (u x) (v x) (bit G x y)
  let p := fun x y => ((u x).toNat : ℤ)*(v y).toNat
  have hh : cost G f + (∑ x, ∑ y, a x y) + (∑ x, ∑ y, a y x) ≤
      cost G (fun x => base i (c x)) +
        2 * ((∑ x, ∑ y, p x y) + (∑ x, ∑ y, p y x)) := by
    simp only [cost,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have sym : bit G y x = bit G x y := by simp only [bit,G.adj_comm x y]
    dsimp only [a,p,f]
    rw [sym]
    exact edgeMove _ _ _ _ _ _ _ _ (fun e => hc x y (of_decide_eq_true e))
  rw [show (∑ x, ∑ y, a y x) = (∑ x, ∑ y, a x y) from Finset.sum_comm,
      show (∑ x, ∑ y, p y x) = (∑ x, ∑ y, p x y) from Finset.sum_comm] at hh
  dsimp only [a,p] at hh
  rw [change_sum,mass_prod] at hh
  unfold gap
  linarith only [hh,h f]
private lemma moment_ineq (h : Hard G) (c : V → Fin 3) (hc : Proper G c)
    (he : 100 * (G.edgeSet.ncard : ℤ) ≤ 13 * (Fintype.card V : ℤ)^2) :
    5000 * (∑ x, (3*(Fintype.card V : ℤ)^2*(delta G c x)^2 - 4*(delta G c x)^4)) ≤
      59*(Fintype.card V : ℤ)^5 := by
  let n : ℤ := Fintype.card V
  have hn : 0 ≤ n := by unfold n; positivity
  have hL (i : Fin 3) : 0 ≤ gap G c i :=
    sub_nonneg.mpr (h (fun x => base i (c x)))
  have hs := gap_sum G c hc he
  have hi (i : Fin 3) :
      2500*n*(∑ x, term n (delta G c x) i (c x)) ≤ 59*n^2*gap G c i := by
    have hsmall : 2 * gap G c i ≤ n^2 := by
      rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 from by decide) i with rfl|rfl|rfl <;>
        dsimp only [n] <;>
        linarith only [hL 0,hL 1,hL 2,hs]
    simpa only [obj,term,Finset.sum_add_distrib] using
      capped n (gap G c i) hn _ _ (cut_bound G h c hc i) hsmall
  have sum_bound :
      5000*n*(∑ x, (cap n (delta G c x)*delta G c x +
        cap n (-delta G c x)*(-delta G c x))) ≤ 59*n^4 := by
    have aux (x : V) := term_sum n (delta G c x) (c x)
    simp only [← aux, Finset.sum_add_distrib]
    have ht : 2 * (gap G c 0 + gap G c 1 + gap G c 2) ≤ n^2 := hs
    linarith only [hi 0, hi 1, hi 2, mul_le_mul_of_nonneg_left ht (sq_nonneg n)]
  have point := Finset.sum_le_sum (s := univ) fun x _ => minorant n (delta G c x) hn
  rw [← Finset.mul_sum] at point
  change 5000 * (∑ x, (3*n^2*(delta G c x)^2 - 4*(delta G c x)^4)) ≤ 59*n^5
  linarith only [point,mul_le_mul_of_nonneg_left sum_bound hn]

/- In the Lean tables bit j(j−1)/2+i indicates adjacency of i and j.
A three-position tag appends two base-three colors to three edges.
An extension appends its color to its three edges into the roots.
Each function f stores signed 21-bit entries with offset 2^20. -/
private def bit3 (x y z : Bool) : ℕ := x.toNat + 2*y.toNat + 4*z.toNat

private def ext (c : Fin 3) (x y z : Bool) : ℕ := bit3 x y z + 8*c.val

private def tag (b c : Fin 3) (x y z : Bool) : ℕ :=
  bit3 x y z + 8*(b.val+3*c.val)

private def side (m x : ℕ) : Bool := m.testBit x
private def cut (m x y : ℕ) (de : Bool) : ℤ :=
  10000 * mono (side m x) (side m y) de - 800
private def moment (b c d e : ℤ) : ℤ := 118 - 30000*b*c + 40000*b*c*d*e

private def f2 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000084318c9a892840d392ea880000400001f4f8517eda80000400001468029f644800003f483600001361db800002982f600000cdb14 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f3 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000271522c757100000800004000020000163ab88000040000138a910000080000400002000009c5488000058eae20000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f9 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000009ef65c73c015f6ed1d8f480000400000e1a9f400e9800004000026d4f0bba8c80000544f9a00000ac68880000440e860000126c80 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f18 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000007141821125598084ce12e80000400001ef964b30f08000040000238172f21b180000496c7a000015fab280000603b3a000013fd21 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f37 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000533e04c479ecba48fecae80000400002ec4bca75218000040000122eb9019808000038d78a000013d6be800003cb6ee00000ff9d2 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f38 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000bf2dfb66249b3124e14c480000400002fcb7ed989280000400001b3124e14c4800005f96fe00000d98928000036624a00000e14c4 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f47 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000040bc64c33be32dd689ff680000400002d4108cccd880000400001e9f7362e3380000451fc200000da358800004670f600001131d7 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f57 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000b6a7ab16c1e345931d555800004000027daa4c42a78000040000252b9310dc78000014f6e60000110f3080000486a4200000d1ce3 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f68 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000003fd9ec7f2263f9132540080000400000ff67b1fc89800004000023f91325400800001fecf6000011fc898000047f2260000125400 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def b3_56 (x y : ℕ) : ℤ :=
  553615 * f2 x * f2 y +
  2919143 * f3 x * f3 y +
  302253 * f9 x * f9 y +
  1122865 * f18 x * f18 y +
  2854519 * f37 x * f37 y +
  4948301 * f38 x * f38 y +
  68853 * f47 x * f47 y +
  4274758 * f57 x * f57 y +
  2786448 * f68 x * f68 y

private def f5 (x : ℕ) : ℤ :=
  ((((0x800005b30de06970cb41d47f8840634266627000008000024cf25f969134be3b80783f9cc1999db00000800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f62 (x : ℕ) : ℤ :=
  ((((0xbbf7d3940e1ca070bd9a57281c2f66957b34b02aa54408346bf2235f914265b8d7e450996e84cb6fd55b800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def b3_0 (x y : ℕ) : ℤ :=
  4585371 * f5 x * f5 y +
  10916 * f62 x * f62 y

private def f8 (x : ℕ) : ℤ :=
  ((((0x800004a182a000017c3056bcfb400001079f700000800004000020000170e97800004000011e2d300000800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f21 (x : ℕ) : ℤ :=
  ((((0x800001814be000010e985cfd68c00001e2cf7000008000040000200000c0065800004000027ff3700000800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f24 (x : ℕ) : ℤ :=
  ((((0x3ec125bddaead968db391b7bb5c0fc05b6722ff81f8000040000203694d332880000400001a665127e9e8000040000200001000008000049592e00000ea6c9 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f31 (x : ℕ) : ℤ :=
  ((((0x2ad79d05d4220ff128b5ca0ba851d586516b92402480000400001c0bc2c5ed3800004000018bda73dd5f800004000020000100000800003c2bba00000f021e : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f32 (x : ℕ) : ℤ :=
  ((((0x800003885860000089bab8ef4fc00002ec8ab00000800004000020000085dac80000400002f44a900000800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f43 (x : ℕ) : ℤ :=
  ((((0x3041e5455c6b08bf24356a8ab8bd7e62486ad01c8c800004000029a7aed4be780000400001a97cf0f0af800004000020000100000800003a8d7a00000fcebe : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f54 (x : ℕ) : ℤ :=
  ((((0x3e0615aac860f6db22548b5590d275c244a9115e7d8000040000208d72c60ef800004000018c1df31d02800004000020000100000800004282b200000d60b4 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f63 (x : ℕ) : ℤ :=
  ((((0x299dc561f9df41ef02952ac3f3c69aa2052a4fadf080000400002237acb8c1b8000040000171837202f9800004000020000100000800004aa6fa0000101df3 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f64 (x : ℕ) : ℤ :=
  ((((0x800002068aa00000cb6c8bf2eb4000026927100000800004000020000096c9380000400002d26db00000800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def b3_8 (x y : ℕ) : ℤ :=
  506010 * f8 x * f8 y +
  3307796 * f21 x * f21 y +
  2645746 * f24 x * f24 y +
  1336882 * f31 x * f31 y +
  3738202 * f32 x * f32 y +
  15494066 * f43 x * f43 y +
  6161899 * f54 x * f54 y +
  7893569 * f63 x * f63 y +
  4044939 * f64 x * f64 y

private def f13 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000007d031bacfc1d67e11d459800003e7ae60c28f00000800003faa3a02ae5000008000037321600000929f480000399b5200000f4b438000041851df3d7300000800004055c9fd51d0000080000400002000010000082fcec5304229820e2ba78000048cdee000016d60c800004664b2000010b4bd80000400001b990a929f480000400001ccda8f4b4380000400002466f76d60c80000400002332590b4bd800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f20 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000083d0bc772ee3b976ff2f280000419afdf3283000008000042a0edeaf8b000008000057bf5200001382068000035daee00000fc7e4800003e65060cd7f00000800003d5f1615077000008000040000200001000007c2f4b88d15c468b00d0e800002840b200000c7dfa800004a2516000010381c80000400002bdfa93820680000400001aed76fc7e48000040000142058c7dfa800004000025128b0381c800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f23 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000779e937bf25bdf930d766800004ccf4a667a5039b0bffb8c1767a0bb3cf1a24800003438c2000010a059800003cde7a00000f5c0a800004ccf4a667a5039b0bffb8c1767a0bb3cf1a24800004000020000100000779e937bf25bdf930d766800003438c2000010a059800003cde7a00000f5c0a80000400001a1c610a05980000400001e6f3cf5c0a80000400001a1c610a05980000400001e6f3cf5c0a80000400002000010000080000400002000010cdce : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f30 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080025b70fa5b87d2ff3cf800004af7b5a8427000008000036a8724abc900000800003bd43a00000a1dfd800003f5d1200001220378000035084e57bdb0000080000495791b5439000008000040000200001000007ffdac8f05e4782f00c3180000442bca000015e2038000040a2f200000ddfc980000400001dea1ca1dfd80000400001fae892203780000400002215e55e2038000040000205178ddfc9800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f42 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000079dbc40b19e058cf02879800003963a234e31000008000044f411d85f900000800002ba0de00000bf8cd80000395b8a00000d0d9780000469c61cb1d100000800003b0bf227a0900000800004000020000100000862443f4e65fa732fd78780000545f2600001407338000046a47a000012f269800004000015d06ebf8cd80000400001cadc4d0d9780000400002a2f9340733800004000023523d2f269800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f52 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000007c11b36d301b6980f25ff80000312a958954ad39d27b252b7f6e5bfb7312177800005321ba0000121beb8000045eb7a00001078a880000312a958954ad39d27b252b7f6e5bfb73121778000040000200001000007c11b36d301b6980f25ff800005321ba0000121beb8000045eb7a00001078a880000400002990dd21beb800004000022f5bd078a880000400002990dd21beb800004000022f5bd078a88000040000200001000008000040000200000ef803 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f53 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000007e6924a132e50996e1182800003cabbde55df12dc03770c45065a2832d0ff3780000436aee00000e540580000449bce000010b87b800003cabbde55df12dc03770c45065a2832d0ff378000040000200001000007e6924a132e50996e118280000436aee00000e540580000449bce000010b87b800004000021b576e54058000040000224de70b87b800004000021b576e54058000040000224de70b87b8000040000200001000008000040000200000fc706 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f59 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000007f860bcca45e65230188b800002e1a2570d132a3354f726bd9f85ecfc321b6e800004d0d0e00001164a38000042a8ae00000fecbd800002e1a2570d132a3354f726bd9f85ecfc321b6e8000040000200001000007f860bcca45e65230188b800004d0d0e00001164a38000042a8ae00000fecbd8000040000268687164a38000040000215456fecbd8000040000268687164a38000040000215456fecbd8000040000200001000008000040000200000fa189 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f60 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000007f1afc030c601863015d1800004562b22b158a3b5b7cf0c2c3399619ccdf048800004c38a2000010583a80000478cc20000100dc6800004562b22b158a3b5b7cf0c2c3399619ccdf0488000040000200001000007f1afc030c601863015d1800004c38a2000010583a80000478cc20000100dc68000040000261c510583a800004000023c66100dc68000040000261c510583a800004000023c66100dc68000040000200001000008000040000200000fa53d : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f61 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008016032db6996db5116a88000035e269af134fad44bac843e83a5f41d3177d980000431b2a000013003c8000040bb1e00000e69b48000035e269af134fad44bac843e83a5f41d3177d98000040000200001000008016032db6996db5116a880000431b2a000013003c8000040bb1e00000e69b48000040000218d953003c8000040000205d8ee69b48000040000218d953003c8000040000205d8ee69b480000400002000010000080000400002000010089b : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def b1_0 (x y : ℕ) : ℤ :=
  288059 * f13 x * f13 y +
  222138 * f20 x * f20 y +
  1971774 * f23 x * f23 y +
  2260515 * f30 x * f30 y +
  715887 * f42 x * f42 y +
  737007 * f52 x * f52 y +
  1344396 * f53 x * f53 y +
  629222 * f59 x * f59 y +
  245940 * f60 x * f60 y +
  1218019 * f61 x * f61 y

private def f14 (x : ℕ) : ℤ :=
  ((((0x8000051ed3ed25ef1c0a5800005dfcc258ddb4bdc68000040000118b9edd57180000400001f3f32d6792800004000020000100000800004220ca00000c00d9 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f17 (x : ℕ) : ℤ :=
  ((((0x8000020cd4a07037702628000051e269c86c5419d4800004000019ef70ffe6c80000400001e1b8f2ccc18000040000200001000008000023fdae0000140115 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f25 (x : ℕ) : ℤ :=
  ((((0x8000045b3066d8d17c42580000486fede4a510aa5280000400001bb5e8e810b80000400000e04baa2d1e80000400002000010000080000434aaa0000158e91 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f33 (x : ℕ) : ℤ :=
  ((((0x80000481b1a5d158808da8000031de871637ef69b380000400002277d4bdaf980000400002bd5a8f125680000400002000010000080000412df200000c4b41 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f34 (x : ℕ) : ℤ :=
  ((((0x8000061d2b5afc6afb57680000623ae203b2318df5800004000021fe73227ba800004000022b93d3a201800004000020000100000800002d2e12000009f5f3 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f44 (x : ℕ) : ℤ :=
  ((((0x800005df4b99452901121800005005d1bdf0701bef800004000016ff94cf15380000400001325c2c234a800004000020000100000800005ec93a00001036c3 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f45 (x : ℕ) : ℤ :=
  ((((0x800002bb6913598caa2f9800004e35a5542b6ddcc18000040000193d1afc1ab80000400002a37c55cf3d80000400002000010000080000507b2600000e003e : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f55 (x : ℕ) : ℤ :=
  ((((0x800005976f213f84ac06c8000024d5be34484e617a80000400001c9334d9b188000040000198aec97ce9800004000020000100000800005b9aae000011f551 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f65 (x : ℕ) : ℤ :=
  ((((0x8000022957a3b63b8940c800004ccd862cd2f5ed4980000400001ab0cae6a6f80000400001ec2bd2e24f8000040000200001000008000028cfd2000011962e : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def b3_9 (x y : ℕ) : ℤ :=
  5328469 * f14 x * f14 y +
  785865 * f17 x * f17 y +
  3626989 * f25 x * f25 y +
  2681274 * f33 x * f33 y +
  1722455 * f34 x * f34 y +
  8408958 * f44 x * f44 y +
  1730099 * f45 x * f45 y +
  2922962 * f55 x * f55 y +
  7951591 * f65 x * f65 y

private def f15 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000043f651e04d900000800004000016e7e558ba480000400001b52f88594f8000052303a00000a745c80000495a12000017a6b1 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f19 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000516a0e8b5075acbf80000400000e65c9049ef80000400002267c2e75f5800001ccb9200001049ef8000044cf8600000e75f5 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f26 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000037c7fa41c050000080000400001c4b5c5b77680000400001faaa51ba548000047694a00001a488a8000040aaba00000e45ac : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f27 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000044731a2398d042fc80000400002a76d878b5a8000040000183863111408000054edb20000078b5a800003070c60000111140 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f39 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000054f7ed5840b00000800004000015fbb4a1ced80000400001546ef0ab9b8000054089a000015e3138000055722600000f5465 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f40 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000800005a118d2f73b0000080000400001f93e14b15a8000040000248ad56d5c38000040d84200000b4ea68000036ea5a0000092a3d : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f48 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000035f3edaf9f75fa8280000400000f643b3fc4e800004000021ba53293d3800001ec876000013fc4e800004374a600001293d3 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f49 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000800003a0dc5d06e2b9e7080000400001ab8648e82480000400002abfdd44b43800003570ca000008e82480000557fba0000144b43 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f58 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000800003ef1c9f78e4d75af800004000010f26912bec80000400002e9bcd1522c8000021e4d20000112bec800005d379a000011522c : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f69 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000021c996f1b370000080000400002a3004c9b928000040000295810fb622800002b9ffa000013646e800002d4fe200001049de : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f70 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000038cf1dc678ed450980000400003142b4bb4318000040000183acb131678000062856a00000bb431800003075960000113167 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def b3_57 (x y : ℕ) : ℤ :=
  1628438 * f15 x * f15 y +
  6171566 * f19 x * f19 y +
  7501009 * f26 x * f26 y +
  3026749 * f27 x * f27 y +
  949686 * f39 x * f39 y +
  1431874 * f40 x * f40 y +
  2764292 * f48 x * f48 y +
  5288001 * f49 x * f49 y +
  2401525 * f58 x * f58 y +
  4123478 * f69 x * f69 y +
  9662591 * f70 x * f70 y

private def f22 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000800003d888cebbf2b54e2800004000020000109ddd800004000031440f4ab1e8000040000200000b8f5d8000051c28e0000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f28 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000800002fa5a31e5d2e9a1e80000400002000014169880000400000e1a2f165e28000040000200001433f6800002f302a0000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f29 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000572711eb9cd192f480000400002000015c9c480000400001eb9cd192f4800004c53be00000884ff800002213fe000009c88e : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f41 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000535ad520772d2d728000040000200000b294b80000400002df88f2d28e80000400002000009fae7800005814660000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f50 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000800003ff93a937d33d4868000040000200000ffe4e80000400002937d33d4868000014e1ca00000c34248000030d09200000c0096 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f51 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000607cdd6ede51961d800004000020000181f37800004000016ede51961d8000045206e00000db0658000036c1960000097cfe : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def b3_59 (x y : ℕ) : ℤ :=
  6249089 * f22 x * f22 y +
  2843275 * f28 x * f28 y +
  12507260 * f29 x * f29 y +
  2676722 * f41 x * f41 y +
  2448242 * f50 x * f50 y +
  1105495 * f51 x * f51 y

private def f35 (x : ℕ) : ℤ :=
  ((((0x80000400002d632cf6d3e8000014c701eda7cf662980000400001cda150f4a7800004000021e94ec38858000040000200001000008000041a53a0000172cf0 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f36 (x : ℕ) : ℤ :=
  ((((0x800004000026cba696c11800004869892d822ffef280000400001834bf72eb480000400002e5d6921664800004000020000100000800003d81e200000d5029 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f46 (x : ℕ) : ℤ :=
  ((((0x800004000024960b5ee7e800002ff6f6bdcfcac6fc8000040000300b84b91e880000400001723d0cf5488000040000200001000008000040c186000010fa77 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f56 (x : ℕ) : ℤ :=
  ((((0x80000400001ad1aa8e0e3800004d04451c1c6f98d380000400001a3599635f980000400002c6bf34612980000400002000010000080000413f1600000cfaa3 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f66 (x : ℕ) : ℤ :=
  ((((0x800004000015b1af0e594800002789561cb2896cab800004000035eafefb07780000400001f60ef1c007800004000020000100000800004118c2000010c5dc : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f67 (x : ℕ) : ℤ :=
  ((((0x800004000020000075f6780000400003141330000080000400002000009853e80000400002cf58500000800004000020000100000800004000020000100000 : ℕ) >>> (x * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def b3_13 (x y : ℕ) : ℤ :=
  1928312 * f35 x * f35 y +
  5906538 * f36 x * f36 y +
  3120518 * f46 x * f46 y +
  1698209 * f56 x * f56 y +
  1088543 * f66 x * f66 y +
  9168805 * f67 x * f67 y

private def b3 (r x y : ℕ) : ℤ :=
  if r = 56 then b3_56 x y else
  if r = 0 then b3_0 x y else
  if r = 8 then b3_8 x y else
  if r = 9 then b3_9 x y else
  if r = 57 then b3_57 x y else
  if r = 59 then b3_59 x y else
  if r = 13 then b3_13 x y else
  0

private def cuts (r x y : ℕ) (de : Bool) : ℤ :=
  (if r = 43 then 6763805000000000000 else (0:ℤ)) * cut 131605 x y de +
  (if r = 41 then 6486586000000000000 else (0:ℤ)) * cut 2294528 x y de +
  (if r = 65 then 6425836000000000000 else (0:ℤ)) * cut 143953 x y de +
  (if r = 41 then 652327000000000000 else (0:ℤ)) * cut 196869 x y de +
  (if r = 64 then 2677600000000000000 else (0:ℤ)) * cut 196609 x y de +
  (if r = 0 then 156433000000000000 else (0:ℤ)) * cut 5889 x y de +
  (if r = 67 then 341642000000000000 else (0:ℤ)) * cut 131605 x y de +
  (if r = 67 then 1853154000000000000 else (0:ℤ)) * cut 197120 x y de

private def score (b c d e : Fin 3) (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool) : ℤ :=
  let r := tag b c e01 e02 e12
  let x := ext d e03 e13 e23
  let y := ext e e04 e14 e24
  b1_0 r (tag d e e03 e04 e34) * 10000 +
  b3 r x y * 10000 +
  cuts r x y e34 +
  243579000000000000 * moment (pm b e01) (pm c e02) (pm d e03) (pm e e04)

private def bad (b c d e : Fin 3) (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool) : Bool :=
  (e01 && e02 && e12) ||
  (e01 && e03 && e13) ||
  (e01 && e04 && e14) ||
  (e02 && e03 && e23) ||
  (e02 && e04 && e24) ||
  (e03 && e04 && e34) ||
  (e12 && e13 && e23) ||
  (e12 && e14 && e24) ||
  (e13 && e14 && e34) ||
  (e23 && e24 && e34) ||
  (e01 && 0 == b) ||
  (e02 && 0 == c) ||
  (e12 && b == c) ||
  (e03 && 0 == d) ||
  (e13 && b == d) ||
  (e23 && c == d) ||
  (e04 && 0 == e) ||
  (e14 && b == e) ||
  (e24 && c == e) ||
  (e34 && d == e)

/- Compress admissible four-position prefixes, then complete states.
The low two bits of each potential select a swap, a rotation, or
reflection. The upper bits give its signed value after recentering.
Only the sign checks and cancellation identities are required. -/
private def index4 (x : ℕ) : ℕ :=
  let k := x / 320
  let p : ℕ := (if k < 3 then
    (if k < 1 then
    0x1409c4c250000000000000000000000000001208c44210000000000000000000000000001007c3c1d0000000000000000000000000000e06c341900000000000000000000000000000000000000000000000000000000060001700058001500000000000000000000000000000000000000000000000000000000050001300048001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200f000001c0d00000000000000000000000180b000001409000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001007000000c05000000000000000000000000803000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
    (if k < 2 then
    0x7a000000000000000079000000000000000078000000000000000077000000000000000076000000000000000075000000000000000074000000000000000073000000000000000000000000000391c4e06f000000000000000000000000000371b4d86b000000000000000000000000000351a4d06700000000000000000000000000033194c86300000000000000000000000000031184c05f00000000000000000000178ba5c2d968b2580000000000000000000015cac552a14ca451000000000000000000001409e4e26930964a0000000000000000000000000000000000000000000000000000000012400480011c00460000000000000000000000000000000000000000000000000000000011400440010c0042000000000000000000000000000209007e3e000000000000000000000f4783b1d0e47037000000000000000000000d86a34198c86230000000000000000000000bc5c2d160ac5429 else
    0x35000d30034800d1003419ece66b3196ca0032590c76331588c30030982c05faf97abc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dae972b80000000005bad96ab4000000000000000000000000000000000000000000000000000000000000000000000000002cc00b2002c400b0002bc00ae002b400ac002ac00aa002a400a80029c00a60029400a40000000000000000a30000000000000144a100001409f000013c9d00001389b000013499000000098000000097000012c9500001289300001249100001208f000011c8d00001188b000000000000000000000000000000000000000011489000011087000010c8500001088300000000000000000000000000000000000000001048100001007f00000fc7d00000f87b)) else
    (if k < 4 then
    0x140000000000000027f3e000027b3c00002773a000027338000026f36000000135000000134000026732000026330000025f2e000025b2c00002572a00002532800000000000000012700000000000000012600000000000000012500000000000000012400000000000000012300000000000000012200000000000000012100000000000000012000000000000000011f0000000008f476391b0000000000000235190000000008c45e2d1500000000000450011300000000089446210f00000000087436190b000000000854261107000000000000000000000000000000000000000020d050000209030040a03007fbf9fafc000000000000000000000000000000000000003edf4f97c3ddecf5003d1e6f278bc1deee0000000000000000ed000000000003b000eb0000000ea0000000e9003a000e70039800e50039000e30038800e10038000df0037800dd0037000db0036800d90036000d70035800d5 else
    (if k < 5 then
    0x6ac01aa006a401a80069c01a60069401a40068c01a20068401a00067c019e00674019c00000000000000000000000000000000000000003379a0000333980065f2d95ca64f2591000000000000000000000000000000000000006431f8ec6e33178a006271187c36170983000000000000000182000000000c0e02ff7e00000000000002fb7c000000000bddeaf378000000000005dc0176000000000badd2e772000000000b8dc2df6e000000000b6db2d76a000000000000000169000000000005a0016700000016600000016500590016300588016100580015f00578015d00570015b00568015900560015700558015500550015300548015100000000000000000000000000000000000000002a14f000029d4d00002994b000029549000000000000000000000000000000000000000029147000028d45000028943000028541 else
    0xe672f95c9000000000e471f8dc50000000000000000000000000000000000000000000000000000000000000000000000000071001c30070801c1007037fbedeef377ba006e771b7db6d769b3006cb63b0d7ebb5bac)))
  (p >>> ((x % 320) * 9)) % 512

private def index5 (x : ℕ) : ℕ :=
  let k := x / 280
  let p : ℕ := (if k < 40 then
    (if k < 20 then
    (if k < 10 then
    (if k < 5 then
    (if k < 2 then
    (if k < 1 then
    0x46022c114089044021c10c08500000001080830000000104081000000010007f00000000fc07d00000000000000000000000000000000000000000001f000007b00000000f407900001e00ee07600000000ea07400001cc0e407100000000e006f00000000dc06d00000000d806b00000000d406900000000000000000000000000000000000000000001a000006700000000cc065032018c0c406100000000c005f02f01740b805b00000000b405900000000b005700000000ac05500000000a80530000000000000000000000000000000000000000000148000051000014009e04e000013409804b0000128092048000011c08c04500000000880430000000084041000000008003f000000007c03d00000000000000000000000000000000000000000000f000003b01d00e407003701b00d406803301900c406002f01700b405802b00000000540290000000050027000000004c02500000000480230000000000000000000000000000000000000000000088000021010007c03c01d00e006c03401900c005c02c01500a004c024011008003c01c00d006002c014009004001c00c005002000c0040010000000000000000000000000000000000000000000000000000 else
    0x212108083841820a104000000020610208084001fe0fe00000000000000000000000000000000000000000003f40000fc00000001f60fa00000001f20f800000001ee0f600000001ea0f400003cc1e40f100003c01de0ee00003b41d80eb00003a81d20e8000000000000000000000000000000000000000000039c0000e600000001ca0e400000001c60e200000001c20e000000001be0de06e83701b60da06c83601ae0d606a83501a60d2068834019e0ce00000000000000000000000000000000000000000003340000cc00000001960ca00000001920c8000000018e0c600003141880c300000001840c100000001800bf000000017c0bd00000001780bb00000000000000000000000000000000000000000002e80000b900000001700b7000000016c0b500000001680b305902c41600af000000015c0ad00000001580ab00000001540a900000001500a700000000000000000000000000000000000000000002980000a500000001480a300000001440a1000028013e09e000027413809b00000001340990000000130097000000012c09500000001280930000000000000000000000000000000000000000000248000091000000012008f000000011c08d) else
    (if k < 3 then
    0xbe05ec2f4179000000000000000000000000000000000000178000000000017700000002ec17500000002e817300000002e417100000002e016f00000002dc16d00000002d816b00000002d416900005a02ce166000000000000000000000000000000000000000000059400016400000002c616200000002c216000000002be15e00000002ba15c00000002b615a00000002b215800000002ae1560aa85502a61520000000000000000000000000000000000000000000544000150000000029e14e000000029a14c000000029614a0000000292148000000028e146000000028a144000050c284141000050027e13e00000000000000000000000000000000000000000004f400013c000000027613a0000000272138000000026e136000000026a1340000000266132000000026213009784b825a12c09584a8252128000000000000000000000000000000000000000000049c000126000000024a12400000002461220000000242120000000023e11e000000023a11c000046c2341190000000230117000045822a114000000000000000000000000000000000000000000044c0001120000000222110000000021e10e000000021a10c000000021610a else
    (if k < 4 then
    0x1fc00000000001fb00000000000000fd07e43f01f700007d80001f50fa07cc3e41f100000000000000f807bc3dc1ed00000000000000f607ac3d41e90000000000000000000000000000000000001e800000000001e700000000000000f307943c81e30f107843c01df0ef07743b81db00000000000000ed07643b01d700000000000000eb07543a81d30000000000000000000000000000000000001d200000000001d100000000001d00e7873839a1cc00000000001cb0e507243901c700000000000000e307143881c300000000000000e107043801bf0000000000000000000000000000000000001be00000000001bd00000003781bb0dd06e43701b7000000036c1b50da06cc3641b100000000000000d806bc35c1ad00000000000000d606ac3541a90000000000000000000000000000000000001a800000000001a700006980001a50d2068c3441a1000068000019f0cf067433819b00000000000000cd066433019700000000000000cb065432819300000000000000000000000000000000000019200000000001910c8063c31c18d0c6062c3141890c4061c30c1850c2060c30418100000000000000c005fc2fc17d else
    0x9dc00027600009d400027400009cc00027200009c44e026f00009b800026d00009b04d626a000000000000000000004d2268000000000000000000004ce266000000000000000000000000000000994000264000098c000262000098400026012f89784ba25c000096c00025a12c89604ae256000000000000000000004aa254000000000000000000004a6252000000000000000000000000000000944000250000093c00024e000093449824b0000928492248000091c48c2450000910486242000000000000000000004822400000000000000000000047e23e0000000000000000000000000000008f400023c00008ec00023a11c88e046e23611a88d046623211888c045e22e11688b045622a000000000000000000004522280000000000000000000044e226000000000000000000000000000000894000224000088c0002220000000000000110888043e21e000000000021d10e086c434219000000000000010c085c42c215000000000000010a084c424211000000000000000000000000000000000000210000000000020f0000000000000107083441820b0000000414209104081c40c2050000000000000102080c404201000000000000010007fc3fc1fd))) else
    (if k < 7 then
    (if k < 6 then
    0xb7c5bc2dd0000b705b62da0000b645b02d7000000000000000000005ac2d5000000000000000000005a82d3000000000000000000000000000000b480002d10000b400002cf00000000000001670b345982cb1650b245902c71630b145882c3000000000000000000005842c1000000000000000000005802bf000000000000000000000000000000af80002bd0000af00002bb00000000002ba00000005722b80000adc0002b60000ad45682b3000000000000000000005642b1000000000000000000005602af000000000000000000000000000000ab80002ad0000ab00002ab00000000002aa00000005522a80000a9c0002a61528a905462a2000000000000000000005422a00000000000000000000053e29e000000000000000000000000000000a7400029c0000a6c00029a0000000532298000000052e2960000a545282930000a485222900000000000000000000051e28e0000000000000000000051a28c000000000000000000000000000000a2c00028a0000a24000288000000050e286000000050a2841418a0850228013f89f84fa27c000000000000000000004f627a000000000000000000004f227800000000000000000000000000 else
    0xd0000033f0000cf867a33c0000000000000000000067633a00000000000000000000672338000000000000000000000000000000cdc0003360000cd4000334000000000000000000006663320000cc40003301978cb865a32c0000000000000000000065632a00000000000000000000652328000000000000000000000000000000c9c0003260000c94000324000000000000000000006463220000c8464031f0000c7863a31c0000000000000000000063631a00000000000000000000632318000000000000000000000000000000c5c0003160000c54000314000000000000000000006263121888c4061e30e1868c3061630a000000000000000000006123080000000000000000000060e306000000000000000000000000000000c140003040000c0c00030200000000000000000c046002ff0000bf80002fd0000bf05f62fa000000000000000000005f22f8000000000000000000005ee2f6000000000000000000000000000000bd40002f40000bcc0002f200000000000001788bc05de2ee0000bb40002ec1758ba85d22e8000000000000000000005ce2e6000000000000000000005ca2e4000000000000000000000000000000b8c0002e20000b840002e0) else
    (if k < 8 then
    0xe9874a3a400000000000000000e8c7443a10000000000000000000000000000000000003a00000e7c00039e000000073a39c000000073639a0000000732398000000072e39600000000000001ca8e5072639200000000000001c88e4071e38e00000000000000000000000000000000000038d0000e3000038b000000000038a00000007123880000000000387000000070c38500000000000000000e1070638200000000000000000e0470037f000000000000000000000000000000df800037d0000df000037b000000000037a00000006f2378000000000037700000006ec37500000000000001ba0dcc6e437100000000000001b80dbc6dc36d000000000000000000000000000000db000036b0000da800036900000006d036700000006cc36500000006c836300000006c436100000000000000000d806be35e00000000000000000d746b835b000000000000000000000000000000d680003590000d6000035700000006ac35500000006a835300000006a435100000006a034f00000000000001a70d3469834b00000000000001a50d24690347000000000000000000000000000000d180003450000d1000034300000000000000000000684341 else
    (if k < 9 then
    0x204101c80c405000000000000000000000000000000000000404000100c000402000000000040100000008003ff00000000003fe00000007fa3fc000000000000000000007f63fa00000000000000000fe47f03f7000000000000000000000000000000fd80003f50000fd00003f300000000003f200000007e23f000000000003ef00000007dc3ed000000000000000000007d83eb00000000000001f50fa47d03e7000000000000000000000000000000f980003e50000f900003e300000007c43e100000007c03df00000007bc3dd00000007b83db000000000000000000007b43d900000000000000000f607ae3d6000000000000000000000000000000f540003d40000f4c0003d200000007a23d0000000079e3ce000000079a3cc00000007963ca000000000000000000007923c800000000000001e38f1878a3c4000000000000000000000000000000f0c0003c20000f040003c000000000003bf000000077c3bd00000000003bc00000007763ba00000000000001dc8ee076e3b600000000000001da8ed07663b20000000000000000000000000000000000003b10000ec00003af000000075c3ad00000007583ab00000007543a900000007503a7 else
    0x11a00004670001198000465000000000000000000008c8463000000000046200000008c2460000000000000022f91788ba45c000000000000022d91688b245800000000000000000000000000000115c0004560001154000454000000000000000000008a645200000008a2450000000089e44e0000000000000000113489844b0000000000000000112889244800000000000000000000000000000111c0004460001114000444000000000000000000008864420000000882440000000087e43e000000000000021e90f087643a000000000000021c90e086e4360000000000000000000000000000010d400043400010cc0004320000000000431000000086042f000000000042e000000085a42c0000000000000000000085642a000000000000021490a084e42600000000000000000000000000000000000042500010900004230000000844421000000084041f000000083c41d000000083841b000000000000000000008344190000000000000000106082e41600000000000000000000000000000000000041500010500004130000000824411000000082040f000000081c40d000000081840b00000000000000000000814409)))) else
    (if k < 15 then
    (if k < 12 then
    (if k < 11 then
    0x13180004c500013100004c3000000000000000000009844c100000009804bf000000097c4bd000000000000000000009784bb000000000000000012e89724b80000000000000000000000000000012dc0004b600012d40004b4000000000000000000009664b200000009624b0000000095e4ae0000000000000000000095a4ac000000000000025592a89524a800000000000000000000000000000129c0004a600012940004a4000000000000000000009464a200000000004a1000000094049f000000000000024f127493849b000000000000024d12649304970000000000000000000000000000000000004960001254000494000000000000000000009264920000000922490000000091e48e0000000000000000123491848b000000000000000012289124880000000000000000000000000000000000004870001218000485000000000000000000009084830000000904481000000090047f000000000000023f11f48f847b000000000000023d11e48f047700000000000000000000000000000000000047600011d4000474000000000000000000008e6472000000000047100000008e046f000000000000000011b88da46c000000000000000011ac8d4469 else
    0x29c94e0a6e536000000000000029a94d0a66532000000000053129814bca5c52d000000000052c29594a8a52528000000000000000000000000000000000000527000000000052600000000000002929490a4652200000000000002909480a3e51e0000000a3a51c28d9468a325180000000a2e51628a9450a26512000000000000000000000000000000000000511000000000051000000000000002879438a1a50c00000000000002859428a12508000141c0005062829410a06502000140400050027f93f89fa4fc0000000000000000000000000000000000004fb00000000004fa000000000000027c93e09ee4f6000000000000027a93d09e64f227893c09de4ee27693b09d64ea27493a09ce4e627293909c64e20000000000000000000000000000000000004e100000000004e0000000000000000000009be4de00000000004dd00000009b84db000000000000000000009b44d9000000000000000013609ae4d60000000000000000000000000000013540004d4000134c0004d2000000000000000000009a24d000000000004cf000000099c4cd000000000000000000009984cb000000000000026513249904c700000000000000000000000000) else
    (if k < 13 then
    0x16b4b585ab0000000b545a90000000b505a70000000b4c5a50000000b485a30000000000000000000000000000016880005a1000168000059f00000000000002cf1674b3859b00000000000002cd1664b305970000000b2c5950000000b285930000000b245910000000b2058f00000000000000000000000000000163800058d000163000058b00000000000002c51624b1058700000000000002c31614b0858300000000000002c11604b0057f000000000057e2be95f0af657a000000000000000000000000000000000000579000000000057800000000000002bb95d8aea57400000000000002b995c8ae257000000000000002b795b8ada56c0000000ad656a2b495a0ace566000000000000000000000000000000000000565000000000056400000000000002b19588ac256000000000000002af9578aba55c00000000000002ad9568ab2558000155c0005562aa9550aa6552000000000000000000000000000000000000551000000000055000000000000002a79538a9a54c00000000000002a59528a9254800000000000002a39518a8a5442a19508a8254029f94f8a7a53c00000000000000000000000000000000000053b000000000053a else
    (if k < 14 then
    0xc266120000000c226100000000c1e60e0000000c1a60c00000000000000000000000000000182c00060a000182400060800000000000003039818c0a60400000000000003019808c0260000000000005ff0000000bfc5fd00000000005fc0000000bf65fa0000000000000000000000000000000000005f900017e00005f7000000000000000017d8bea5f4000000000000000017ccbe45f10000000be05ef0000000bdc5ed0000000bd85eb0000000bd45e90000000000000000000000000000000000005e8000179c0005e600000000000002f29790bc65e200000000000002f09780bbe5de0000000bba5dc0000000bb65da0000000bb25d80000000bae5d60000000000000000000000000000000000005d500017500005d300000000000000001748ba25d00000000000000000173cb9c5cd00000000005cc0000000b965ca00000000005c90000000b905c70000000000000000000000000000017180005c500017100005c300000000000002e11704b805bf00000000000002df16f4b785bb00000000005ba0000000b725b800000000005b70000000b6c5b50000000000000000000000000000016d00005b300016c80005b1000000000000000016c0b5e5ae else
    0x6700000000cde66e00000000000000000000000000000000000066d00019b000066b00000000000000000000cd4669000000000000000019a0cce6660000000cca6640000000cc66620000000cc26600000000cbe65e00000000000000000000000000000000000065d000197000065b00000000000000000000cb4659000000000000032c195ccac6550000000ca86530000000ca46510000000ca064f0000000c9c64d00000000000000000000000000000000000064c000192c00064a00000000000000000000c926480000000000000000191cc8c64500000000006440000000c8664200000000006410000000c8063f0000000000000000000000000000018f800063d00018f000063b00000000000000000000c74639000000000000031c18dcc6c63500000000006340000000c6663200000000006310000000c6062f0000000000000000000000000000018b800062d00018b000062b00000000000000000000c54629000000000000000018a0c4e6260000000c4a6240000000c466220000000c426200000000c3e61e00000000000000000000000000000187400061c000186c00061a00000000000000000000c32618000000000000030b9858c2a614))) else
    (if k < 17 then
    (if k < 16 then
    0x6cf0001b380006cd00000000000003661b2cd946c900000000000003641b1cd8c6c500000000000000000000d886c30000000d846c10000000d806bf0000000000000000000000000000000000006be0001af40006bc00000000000000001aecd746b900000000000000001ae0d6e6b600000000000000000000d6a6b400000000006b30000000d646b1000000000000000000000000000001ac00006af0001ab80006ad00000000000003561aacd546a900000000000003541a9cd4c6a500000000000000000000d486a300000000006a20000000d426a0000000000000000000000000000001a7c00069e0001a7400069c00000000000000001a6cd3469900000000000000001a60d2e69600000000000000000000d2a6940000000d266920000000d22690000000000000000000000000000001a3c00068e0001a3400068c00000000000003459a28d1268800000000000003439a18d0a68400000000000000000000d066820000000d026800000000cfe67e0000000000000000000000000000019f400067c00019ec00067a00000000000000000000cf2678000000000000033b99d8cea67400000000006730000000ce4671 else
    0x1cac00072a0001ca400072800000000000000000000e4e72600000000000000001c94e4872300000000000000000000e4472100000000007200000000e3e71e000000000000000000000000000001c7400071c0001c6c00071a00000000000000000000e32718000000000000038b9c58e2a71400000000000000000000e2671200000000007110000000e2070f000000000000000000000000000001c3800070d0001c3000070b00000000000000000000e1470900000000000000001c20e0e70600000000000000000000e0a7040000000e067020000000e02700000000000000000000000000000001bfc0006fe0001bf40006fc00000000000000000000df66fa000000000000037c9be0dee6f600000000000000000000dea6f40000000de66f20000000de26f0000000000000000000000000000001bbc0006ee0001bb40006ec00000000000003759ba8dd26e800000000000003739b98dca6e400000000000000000000dc66e200000000006e10000000dc06df0000000000000000000000000000000000006de0001b740006dc00000000000000001b6cdb46d900000000000000001b60dae6d600000000000000000000daa6d40000000da66d20000000da26d0) else
    (if k < 18 then
    0xf3e79e00000000000000000000f3a79c0000000f3679a0000000f327980001e5cf2c7950001e50f26792000000000000000000000000000001e440007900001e3c00078e00000000000000000000f1a78c00000000000000000000f1678a0000000f127880000000f0e7863c29e10f067823c09e00efe77e000000000000000000000000000001df400077c0001dec00077a00000000000000000000ef277800000000000000000000eee7760001dd40007740001dccee47710001dc000076f0001db8eda76c000000000000000000000000000001dac00076a0001da400076800000000000000000000ece76600000000000000000000eca7640001d8c0007623b09d80ebe75e0001d7400075c3ad9d68eb2758000000000000000000000000000001d5c0007560001d5400075400000000000000000000ea675200000000000000000000ea27500001d3ce9c74d0001d30e9674a0001d24e907470001d18e8a744000000000000000000000000000001d0c0007420001d0400074000000000000000000000e7e73e00000000000000000000e7a73c39d9ce8e7273839b9cd8e6a7343999cc8e627303979cb8e5a72c00000000000000000000000000 else
    (if k < 19 then
    0x100a8040000000000000000200d00480100020000007ff0001ff8ffa7fc000000000000000000000000000001fec0007fa0001fe40007f800000000000000000000fee7f600000000000000000000fea7f400000000000003f99fc8fe27f00001fbc0007ee3f69fb0fd67ea000000000000000000000000000001fa40007e80001f9c0007e600000000000000000000fca7e400000000000000000000fc67e200000000000000001f84fc07df0001f78fba7dc0001f6cfb47d9000000000000000000000000000001f600007d70001f580007d500000000000000000000fa87d300000000000000000000fa47d100000000000003e81f3cf9c7cd3e61f2cf947c93e41f1cf8c7c5000000000000000000000000000001f100007c30001f080007c100000000000000000000f807bf00000000000000000000f7c7bd00000000007bc0000000f767ba0001ee40007b80001edcf6c7b5000000000000000000000000000001ed00007b30001ec80007b100000000000000000000f607af00000000000000000000f5c7ad00000000007ac0000000f567aa0001ea40007a83d39e98f4a7a4000000000000000000000000000001e8c0007a20001e840007a0 else
    0x43621ad0d4869434219d0cc865000000000000000000000008640000000000000000000000086343121850c085f42f21750b885b42d21650b085742b21550a88530000000000000000000000000042921450a084f427213509884b0000000000000000000000084a00000000000000000000000849000000000000000000010908470000000000000000000108c845000000000000000000010888430002108000841000210107e83e0000000000000000000000000000020f400083c00020ec00083a000000000000000000010728380000000000000000000106e8360000000000000000000106a83400020cc000832418a0c105e82e0000000000000000000000000000020b400082c00020ac00082a000000000000000000010528280000000000000000000104e8260000000000000000000104a824000208d044821000208103e81e00000000000000000000000000000207400081c000206c00081a000000000000000000010328180000000000000000000102e8160000000000000000000102a814409a049022810407a03901a80c00000000000000000000000000000202c00080a00020240008080000000000000000000100e806))))) else
    (if k < 30 then
    (if k < 25 then
    (if k < 22 then
    (if k < 21 then
    0x47523a51d08e747323951c88e3000000000000000000000008e2000000000000000000000008e1000000000000000000011c08df46f23751b88db46d23651b08d70000000000000000000000000046b23551a88d346923451a08cf000000000000000000000008ce000000000000000000000008cd000000000000000023300008cb46523251908c746323151888c30000000000000000000000000046123051808bf45f22f51788bb000000000000000000000008ba000000000000000000000008b9000000000000045c22dd16c8b545a22cd1648b145822bd15c8ad0000000000000000000000000045622ad1548a9454229d14c8a5000000000000000000000008a4000000000000000000000008a300000000008a200000000008a1450227d13c89d44e226d1348990000000000000000000000000044c225d12c89544a224d124891000000000000000000000008900000000000000000000000088f000000111c88d000000111888b4452225110887443221510888300000000000000000000000000441220510087f43f21f50f887b0000000000000000000000087a0000000000000000000000087900021e000087700021d800087543a21cd0e487143821bd0dc86d else
    0x257400095c0000000000000000256c00095a0002564000958000255c0009564aaa5512a69524a8a54129e94e00000000000000000000000000000000129a94c000000129694a000000000000000025240009480000000000000000251c000946000000128a944000250d284941000000128093f00024f927a93c00000000000000000000000000000000127693a0000001272938000000000000000024dc000936000000000000000024d40009340000001266932498a4c125e92e000000125a92c495a4a925292800000000000000000000000000000000124e926000000124a9240000000000000000248c00092200000000000000002484000920000247d23c91d000247123691a0002465230917000245922a91400000000000000000000000000000000122691200000012229100000000000000000243c00090e0000000000000000243400090c485a429212908483a41920a904481a40920290047fa3f91fa8fc0000000000000000000000000000000011f68fa00000011f28f8000000000000000023dc0008f6000000000000000023d40008f4000000000000000000000008f347923c51e08ef47723b51d88eb00000000000000000000000000) else
    (if k < 23 then
    0x27140009c400000000000004e1a7093829c0000000137e9be4dea6f13769ba0000000000000000000000000000000013729b8000000136e9b6000000000000000026d40009b4000000000000000026cc0009b2000000000000000026c53609af00026b935a9ac00026ad3549a90000000000000000000000000000000013509a7000000134c9a5000000000000000026900009a3000000000000000026880009a100000000000004d0267d33c99d4ce266d3349994cc265d32c99500000000000000000000000000000000132899300000013249910000000000000000264000098f0000000000000000263800098d000000000098c000262c00098a0000001312988000261d30c98500000000000000000000000000000000130898300000013049810000000000000000260000097f000000000000000025f800097d000000000097c00025ec00097a00000012f29784bba5d92ea9740000000000000000000000000000000012e697200000012e2970000000000000000025bc00096e000000000000000025b400096c00025ac00096a00025a4000968000259d2cc96500025912c69620000000000000000000000000000000012c296000000012be95e else
    (if k < 24 then
    0x1450a27000000144ca250000001448a230000001444a2100000000000000000000000000510287d43ca1d50e286d434a1900000000000000002860000a1700000000000000002858000a1500000000000000002850000a130000001424a11000284141ea0e00000000000000000000000000000000141aa0c0000001416a0a00000000000000002824000a080000000000000000281c000a0600000000000000002814000a040000001406a02500a8013fe9fe0000000000000000000000000000000013fa9fc00000013f69fa000000000000000027e40009f8000000000000000027dc0009f6000000000000000027d40009f400027cd3e49f100027c13de9ee0000000000000000000000000000000013da9ec00000013d69ea000000000000000027a40009e80000000000000000279c0009e6000000000000000027940009e44f1a7893c29e04efa7793ba9dc0000000000000000000000000000000013b69da00000013b29d80000000000000000275c0009d6000000000000000027540009d40000000000000000274d3a49d100000013a09cf000273939a9cc0000000000000000000000000000000013969ca00000013929c80000000000000000271c0009c6 else
    0x151aa8c0000001516a8a000000000000000000000000000000001512a88543aa1950aa8400000000000000002a0c000a8200000000000000002a04000a800000000000a7f0000000000a7e00000014faa7c00000014f6a7a0000000000000000000000000000029e54f0a7700029d94eaa74000000000000000029cc000a72000000000000000029c4000a700000000000a6f0000000000a6e00000014daa6c00000014d6a6a00000000000000000000000000534a9a14cea66532a9914c6a6200000000000000002984000a600000000000000000297c000a5e00000014baa5c00000014b6a5a00000014b2a5800000014aea560000000000000000000000000000000014aaa54000294d4a4a5100000000000000002940000a4f00000000000000002938000a4d0000001498a4b0000001494a490000001490a47000000148ca45000000000000000000000000000000001488a435212905480a3f000000000000000028f8000a3d000000000000000028f0000a3b0000001474a390000001470a37000000146ca350000001468a330000000000000000000000000000028c9462a3000028bd45ca2d000000000000000028b0000a2b000000000000000028a8000a29))) else
    (if k < 27 then
    (if k < 26 then
    0x5772bb55d8aeb5752ba55d0ae700000000000000000000000ae600000000000000002b94000ae400000015c6ae200000015c2ae000000015beade00000015baadc0000000000000000000000000000000015b6ada0002b655b0ad700000000000000000000000ad600000000000000002b54000ad400000015a6ad200000015a2ad0000000159eace000000159aacc000000000000000000000000000000001596aca564ab2158eac600000000000000000000000ac500000000000000002b10000ac30000001584ac10000001580abf000000157cabd0000001578abb000000000000000000000000000002ae9572ab80002add56cab500000000000000000000000ab400000000000000002acc000ab20000001562ab0000000155eaae000000155aaac0000001556aaa00000000000000000000000000554aaa154eaa6552aa91546aa200000000000000000000000aa100000000000000002a80000a9f0000000000a9e0000000000a9d0000001538a9b0000001534a99000000000000000000000000000000001530a970002a5952aa9400000000000000002a4c000a9200000000000000002a44000a900000000000a8f0000000000a8e else
    0x5a82d3d69cb4d5a62d2d694b4900000000000000002d20000b4700000000000000002d18000b4500000000000000000001688b430000001684b410000001680b3f00000000000000000000000000000000167cb3d0002cf1676b3a00000000000000002ce4000b3800000000000000002cdc000b360000000000000000000166ab340000001666b320000001662b3000000000000000000000000000000000165eb2e596acb1656b2a00000000000000002ca4000b2800000000000000002c9c000b260000000000000000000164ab240000001646b220000001642b20000000000000000000000000000002c7d63cb1d0002c71636b1a00000000000000002c64000b1800000000000000002c5c000b160000000000000000000162ab140000001626b120000001622b1000000000000000000000000000587ac3961ab0c585ac29612b0800000000000000002c1c000b0600000000000000002c14000b040000000000b030000000000b020000001602b0000000015feafe0000000000000000000000000000000015faafc57dabe95f2af800000000000000000000000af700000000000000002bd8000af50000000000af40000000000af300000015e4af100000015e0aef) else
    (if k < 28 then
    0xba400000000000000002e8c000ba200000000000000000001742ba0000000173eb9e000000173ab9c000000000000000000000000000002e6d734b990002e6172eb9600000000000000000000000b9500000000000000002e50000b9300000000000000000001724b910000001720b8f000000171cb8d000000000000000000000000005c62e2d714b895c42e1d70cb8500000000000000000000000b8400000000000000002e0c000b8200000000000000000000000b810000001700b7f00000016fcb7d0000000000000000000000000000000016f8b7b0002de96f2b7800000000000000002ddc000b7600000000000000002dd4000b7400000000000000000000000b7300000016e4b7100000016e0b6f0000000000000000000000000000000016dcb6d5b62dad6d4b6900000000000000002da0000b6700000000000000002d98000b6500000000000000000000000b6400000016c6b6200000016c2b60000000000000000000000000000002d7d6bcb5d0002d716b6b5a00000000000000002d64000b5800000000000000002d5c000b5600000000000000000000000b5500000016a8b5300000016a4b5100000000000000000000000000 else
    (if k < 29 then
    0xc190000000000c18000305c000c160003054000c14609b049822c10607b03981ac0c000000000000000000000000000000000000000605b029812c080000000000c070000000000c060000000000c050000000000c040000000000c036013005800bff0000000000bfe5feaff17f6bfa0000000000000000000000000000000000000005fcafe17eebf60000000000bf50000000000bf40000000000bf30000000000bf200000017e2bf05f7afb97dabec00000017d6bea5f4afa17cebe60000000000000000000000000000000000000005f2af917c6be20000000000be10000000000be00000000000bdf0000000000bde0002f74000bdc5edaf697b2bd80002f5c000bd65eaaf517a6bd20000000000000000000000000000000000000005e8af4179ebce0000000000bcd0000000000bcc0000000000bcb0000000000bca5e4af2178ebc65e2af11786bc25e0af0177ebbe5deaef1776bba0000000000000000000000000000000000000005dcaee176ebb60000000000bb50000000000bb40000000000bb30000000000bb200000000000000000000000bb10000001760baf000000175cbad000000000000000000000000005d62ead754ba95d42e9d74cba5 else
    0x1902c8000000018fec7e00000018fac7c63db1e98f2c7800000000000000000000000000000000000000063bb1d98eac740000000000c730000000000c720000000000c710000000000c700000000000c6f00000018dcc6d00031b0000c6b63531a58d0c6700000000000000000000000000000000000000063331958c8c630000000000c620000000000c610000000000c600000000000c5f00000018bcc5d00000018b8c5b62d31658b0c5762b31558a8c5300000000000000000000000000000000000000062931458a0c4f0000000000c4e0000000000c4d0000000000c4c0000000000c4b0000000000c4a0003124000c480000000000c476233115888c430000000000000000000000000000000000000006213105880c3f0000000000c3e0000000000c3d0000000000c3c0000000000c3b0000000000c3a00030e4000c38000000186ec3661ab0d1866c32000000000000000000000000000000000000000618b0c185ec2e0000000000c2d0000000000c2c0000000000c2b0000000000c2a00030a4000c28000309c000c260003094000c24611b089842c2000000000000000000000000000000000000000060fb07983ac1c0000000000c1b0000000000c1a)))) else
    (if k < 35 then
    (if k < 32 then
    (if k < 31 then
    0x672338d9c4ce1670337d9bccdd00000000000000000000000000000000000000000000019b8cdb0003368000cd90003360000cd70003358000cd50003350000cd30000000000cd20000000000cd10000000000cd0667b33999accc000000000000000000000000000000000000000665b329992cc80000000000cc70000000000cc60000000000cc50000000000cc40000000000cc30000000000cc20000001982cc065fb2f997acbc00000000000000000000000000000000000000065db2e9972cb80000000000cb70000000000cb60000000000cb50000000000cb40000000000cb30000000000cb200032c4000cb0657b2b995acac000000000000000000000000000000000000000655b2a9952ca80000000000ca70000000000ca60000000000ca50000000000ca40000000000ca30000000000ca2650b28193ec9e64eb271936c9a00000000000000000000000000000000000000064cb26192ec960000000000c950000000000c940000000000c930000000000c920000000000c910000001920c8f0000000000c8e646b231916c8a000000000000000000000000000000000000000644b22190ec860000000000c850000000000c840000000000c830000000000c82 else
    0x1ac0d5f0003578000d5d0003570000d5b0003568000d590003560000d570003558000d550003550000d530003549aa2d50000353da9cd4d0000000000000000000000000000000000000000000001a98d4b0003528000d490003520000d470003518000d450003510000d430003508000d410003500000d3f69f34f5a78d3b69d34e5a70d370000000000000000000000000000000000000000000001a6cd3500034d0000d3300034c8000d3100034c0000d2f00034b8000d2d00034b0000d2b00034a9a52d28000349c000d260003495a48d230000000000000000000000000000000000000000000001a44d210003480000d1f0003478000d1d0003470000d1b0003468000d190003460000d1768b3455a28d130003448000d11688343da1cd0d0000000000000000000000000000000000000000000001a18d0b0003428000d090003420000d070003418000d050003410000d030003409a02d0000033fd9fccfd00033f19f6cfa00033e59f0cf700000000000000000000000000000000000000000000019eccf500033d0000cf300033c8000cf100033c0000cef00033b8000ced67633ad9d4ce9674339d9ccce5) else
    (if k < 33 then
    0x6e8b741b9edce0000000000dcd0003730000dcb0000000000dca0003724000dc80000000000dc70000001b8cdc50000000000dc40000001b86dc20000000000000000000000000000000000000000003705b80dbf00036f8000dbd00036f0000dbb00036e8000db900036e0000db70000000000db60000001b6adb40000000000db30000001b64db10000000000000000000000000000000000000006d836bdb5cdad00036b0000dab00036a8000da900036a0000da70003698000da50000001b48da30000001b44da10000001b40d9f0000001b3cd9d0000000000000000000000000000000000000000003671b36d9a0003664000d98000365c000d960003654000d94000364c000d920000001b22d900000001b1ed8e0000001b1ad8c0000001b16d8a0000000000000000000000000000000000000006c4b621b0ed860003614000d84000360c000d820003604000d8000035fc000d7e00035f4000d7c00035ec000d7a00035e4000d7800035ddaecd750000000000000000000000000000000000000000000001ae8d7300035c8000d7100035c0000d6f00035b8000d6d00035b0000d6b00035a8000d6900035a0000d670003598000d656b2358dac4d61 else
    (if k < 34 then
    0x38d8000e3500038d0000e3300038c8000e3100038c0000e2f0000000000e2e0000000000e2d0000000000e2c0000001c56e2a000000000000000000000000000000000000000714b8a1c4ee260003894000e24000388c000e220003884000e20000387c000e1e0000000000e1d0000000000e1c0000001c36e1a0000001c32e18000000000000000000000000000000000000000000385dc2ce150003850000e130003848000e110003840000e0f0003838000e0d0000000000e0c0000000000e0b0000001c14e090000001c10e070000000000000000000000000000000000000007033815c08e030003808000e010003800000dff00037f8000dfd00037f0000dfb0000000000dfa0000001bf2df80000000000df70000001becdf50000000000000000000000000000000000000006fa37cdbe4df10000000000df000037bc000dee0000000000ded00037b0000deb0000001bd4de90000001bd0de70000001bccde50000001bc8de30000000000000000000000000000000000000000003789bc2de00000000000ddf0003778000ddd0000000000ddc000376c000dda0000001bb2dd80000001baedd60000001baadd40000001ba6dd200000000000000000000000000 else
    0x3a4c000e920003a44000e900000001d1ee8e0000001d1ae8c0000001d16e8a0000001d12e880000000000000000000000000000000000000000003a1dd0ce850000000000e840000000000e830003a08000e810003a00000e7f0000001cfce7d0000001cf8e7b0000001cf4e790000001cf0e7700000000000000000000000000000000000000073b39d5ce8e730000000000e720000000000e7100039c0000e6f00039b8000e6d0000000000e6c0000000000e6b0000000000e6a0000001cd2e68000000000000000000000000000000000000000733b999ccae640000000000e630003988000e610000000000e60000397c000e5e0000000000e5d0000000000e5c0000001cb6e5a0000001cb2e58000000000000000000000000000000000000000000395dcace550000000000e54000394c000e520000000000e510003940000e4f0000000000e4e0000000000e4d0000001c98e4b0000001c94e49000000000000000000000000000000000000000724391dc8ce450000000000e44000390c000e420000000000e410003900000e3f0000000000e3e0000000000e3d0000000000e3c0000001c76e3a00000000000000000000000000000000000000000038e5c70e37))) else
    (if k < 37 then
    (if k < 36 then
    0xeee0000000000eed0000001dd8eeb0000001dd4ee90000000000000000000000000000000000000007743b9ddccee50000000000ee40000000000ee30003b88000ee10003b80000edf0000000000ede0000001dbaedc0000000000edb0000001db4ed900000000000000000000000000000000000000076c3b5ddaced50000000000ed40000000000ed30000000000ed20003b44000ed00000001d9eece0000001d9aecc0000001d96eca0000001d92ec80000000000000000000000000000000000000000003b1dd8cec50000000000ec40000000000ec30000000000ec20003b04000ec00000001d7eebe0000001d7aebc0000001d76eba0000001d72eb800000000000000000000000000000000000000075bbad9d6aeb40000000000eb30000000000eb20000000000eb10003ac0000eaf0000000000eae0000001d5aeac0000000000eab0000001d54ea90000000000000000000000000000000000000000003aa1d4eea60000000000ea50000000000ea40003a8c000ea20003a84000ea00000000000e9f0000001d3ce9d0000000000e9c0000001d36e9a00000000000000000000000000000000000000074cba61d2ee960000000000e950000000000e94 else
    0x7a73d35e98f4b000000000000000000000000000000001e94f497a43d1de8cf450000000000f440000000000f430000000000f420000000000f4100000000000007a03cfde7cf3d000000000000079e3cede74f39000000000000000000000000000003ce0000f3779b3cd5e68f330000000000f320000000000f310000000000f300000000000f2f00000000000007973cb5e58f2b00000000000007953ca5e50f27000000000000000000000000007933c95e48f237913c85e40f1f0000000000f1e0000000000f1d0000000000f1c0000000000f1b0000000000f1a0000000000f190000000000f180000001e2ef1600000000000000000000000000000000000000078abc51e26f120000000000f110000000000f100000000000f0f0003c38000f0d0000000000f0c0000000000f0b0000001e14f090000001e10f070000000000000000000000000000000000000007833c15e08f030000000000f020000000000f010000000000f000003bfc000efe0000000000efd0000000000efc0000000000efb0000001df4ef900000000000000000000000000000000000000077c3bdddecef50000000000ef40000000000ef30003bc8000ef10003bc0000eef) else
    (if k < 38 then
    0x7d83ebdf5cfad7d63eadf54fa90000000000fa80000000000fa70000000000fa60000000000fa500000000000000003e90000fa300000000000007d13e85f40f9f000000000000000000000000000000000000f9e7cebe71f36f9a0000000000f990000000000f980000000000f970000000000f9600000000000000003e54000f9400000000000007c9be49f22f90000000000000000000000000000000001f1ef8e7c6be31f16f8a0000000000f890000000000f880000000000f870000000000f8600000000000000003e14000f8400000000000007c1be09f02f80000000000000000000000000000003dfc000f7e7bebdf1ef6f7a0000000000f790000000000f780000000000f770000000000f7600000000000000003dd4000f7400000000000007b9bdc9ee2f70000000000000000000000000007b7bdb9edaf6c7b5bda9ed2f680000000000f670000000000f660000000000f650000000000f6400000000000007b1bd89ec2f6000000000000007afbd79ebaf5c000000000000000000000000000000000000f5b7ad3d65eb0f570000000000f560000000000f550000000000f540000000000f5300000000000007a93d45ea0f4f else
    (if k < 39 then
    0x201f00e806c03201700a0000000001009000000000100800000000010070000000001006000000000000000000000010050000000000000802400e005001000000000000000000000000000004000000fff7ff3ff5ff8ffb0000000000ffa0000000000ff90000000000ff80000000000ff700000000000000000000000ff600000000000007fabfd1fe6ff2000000000000000000000000007f8bfc1fdefee7f6bfb1fd6fea0000000000fe90000000000fe80000000000fe70000000000fe600000000000000000001fcafe400000000000007f1bf89fc2fe0000000000000000000000000000000000000fdf7ef3f75fb8fdb0000000000fda0000000000fd90000000000fd80000000000fd700000000000000000001facfd500000000000007ea3f4dfa4fd1000000000000000000000000000000001fa0fcf7e73f35f98fcb0000000000fca0000000000fc90000000000fc80000000000fc700000000000000000001f8cfc500000000000007e23f0df84fc1000000000000000000000000000003f00000fbf7df3ef5f78fbb0000000000fba0000000000fb90000000000fb80000000000fb700000000000000000001f6cfb500000000000007da3ecdf64fb1 else
    0x106a000000000106900000000010680000000000000833c19a0cb0640000000000000831c18a0c306000000000000000000000000000000000000105f82f41760b905b0000000000000000000000105a00000000010590000000001058000000000000082bc15a0ab0540000000000000829c14a0a305000000000000000000000000000000000209f04e826c13209704a0000000000000000000000104900000000010480000000001047000000000000082341160890430000000000000821410608103f0000000000000000000000000000040f800103d81e40ee0750390000000000000000000000103800000000010370000000001036000000000000081ac0d20670320000000000000818c0c205f02e00000000000000000000000000816c0b205702a814c0a204f0260000000000000000000000102500000000010240000000001023000000000000000000000010220000000000000810c08203f01e00000000000000000000000000000000000101d80e406e0350190000000001018000000000101700000000010160000000001015000000000000000000000010140000000000000809c04a02301000000000000000000000000000)))))) else
    (if k < 60 then
    (if k < 50 then
    (if k < 45 then
    (if k < 42 then
    (if k < 41 then
    0x433c0010ce00043340010cc0000000000000865c32a1930c80000000000000863c31a18b0c40000000000000000000000000000000021870c200000021830c000042fc0010be00042f40010bc00042ec0010ba00042e40010b8000000000000000000000010b7000000000000085b42d61690b30000000000000000000000000085942c61610af85742b61590ab000000000000000000000010aa00000000010a900000000010a80000000000000000000214f0a60000000000000852c2921470a20000000000000000000000000000042840010a084fc27a13b09c0000000000000000000000109b000000000109a000000000109900000000000000000002131097000000000000084b425612909300000000000000000000000000849424612108f847423611908b0000000000000000000000108a000000000108900000000010880000000000000000421c0010860000000000000842c21210708200000000000000000000000000000000210308083fc1fa0fb07c0000000000000000000000107b000000000107a0000000001079000000000000000041e0001077000000000000083b41d60e90730000000000000000000000000083941c60e106f83741b60d906b else
    0x89a44ce265131000000000000089844be25d12d00000000000000000000000000000000000112c000000225712a000000000112900044a0001127000000000112600044940011240000000000000000448e2451210000000000000000448223f11e00000000000000000000000000000000223b11c000000223711a00000000011190004460001117000000000111600044540011140000000000000889c44a2231100000000000000887c43a21b10c00000000000000000000000000000000221710a0000002213108000000000110700044180011050000000001104000440c001102000000000000000044062010ff000000000000000043fa1fb0fc0000000000000000000000000000000000010fb00000021f50f900043e00010f700043d80010f500043d00010f300043c80010f1000000000000087843be1dd0ed000000000000087643ae1d50e90000000000000000000000000000000000010e800000021cf0e600043940010e4000438c0010e200043840010e0000437c0010de000000000000000043761b90db0000000000000000436a1b30d80000000000000000000000000000000021af0d600000021ab0d4000434c0010d200043440010d0) else
    (if k < 43 then
    0x4656329193000000000000000000000000000000002325191000000232118f000000000118e000463400118c000000000118b00046280011890000000000000000462000118700000000000008c34616309183000000000000000000000000000000002305181000000230117f000000000117e00045f400117c000000000117b00045e8001179000000000000000045e0001177000000000000000045da2eb17400000000000000000000000000000000000117300000022e517100045c000116f00045b800116d00045b000116b00045a8001169000000000000000045a000116700000000000008b345962c916300000000000000000000000000000000000116200000022c3160000457c00115e000457400115c000456c00115a00045640011580000000000000000455c001156000000000000000045562a91530000000000000000000000000000000022a515100000022a114f000453800114d000453000114b000452800114900045200011470000000000000000451800114500000000000008a2450e28514100000000000000000000000000000000228113f000000227d13d00044f000113b00044e800113900044e000113700044d8001135 else
    (if k < 44 then
    0x23e31f000000023df1ee000000000000000047b40011ec00000000011eb00047a80011e9000000000000000047a23cf1e6000000000000000047963c91e30000000000000000000000000000000000011e200000023c31e00000000000000000477c0011de00047740011dc000476c0011da00000000000008ecc7623af1d600000000000008eac7523a71d20000000000000000000000000000000000011d100000023a11cf000000000000000047380011cd00047300011cb00047280011c90000000000000000472238f1c6000000000000000047163891c30000000000000000000000000000000023851c100000023811bf000000000000000046f80011bd00046f00011bb00046e80011b900000000000008dc46de36d1b500000000000008da46ce3651b10000000000000000000000000000000023611af000000235d1ad000000000000000046b00011ab00046a80011a900046a00011a7000000000000000046980011a500000000000008d2468e3451a10000000000000000000000000000000000011a0000000233f19e000000000119d000467000119b000000000119a00046640011980000000000000000465c001196 else
    0x249f24e000000249b24c0000000000000000492c00124a00000000012490004920001247000000000000000049180012450000000000000922490e48524100000000000000000000000000000000248123f000000247d23d000000000000000048f000123b000000000123a00048e4001238000000000000000048dc001236000000000000000048d6469233000000000000000000000000000000002465231000000246122f000000000000000048b800122d00048b000122b00048a8001229000000000000000048a000122700000000000009134896449223000000000000000000000000000000002445221000000244121f0000000000000000487800121d000487000121b0004868001219000000000000090c485e42d215000000000000090a484e425211000000000000000000000000000000000001210000000241f20e0000000000000000483400120c000000000120b00048280012090000000000000000482240f2060000000000000000481640920300000000000000000000000000000000240520100000024011ff000000000000000047f80011fd00000000011fc00047ec0011fa00000000000008fcc7e23ef1f600000000000008fac7d23e71f2))) else
    (if k < 47 then
    (if k < 46 then
    0x4ae00012b70004ad80012b50004ad00012b30004ac80012b1000000000000000000000012b00000000000000000000255f2ae00000000000000000000000000956cab25572aa954caa254f2a60004a940012a40004a8c0012a20004a840012a00004a7c00129e0000000000000000000253b29c0000000000000000000253729a000000000000000000000000000004a640012980004a5e52d2950004a500012930004a480012910004a4000128f0004a3800128d0000000000000000000251928b00000000000000000002515289000000000000000000000000000004a200012879434a165092830004a080012810004a0000127f00049f800127d00049f000127b000000000000000000024f5279000000000000000000024f12770000000000000000000000000000049da4eb27400049ce4e527100049c000126f00049b800126d00049b000126b00049a8001269000000000000000000024d1267000000000000000000024cd26500000000000000000000000000932498e4c5261930497e4bd25d000497000125b000496800125900049600012570004958001255000000000000000049500012530000000000000000494a4a325000000000000000000000000000 else
    0x4c600013170004c580013150000000000000000000262931300000000000000000002625311000000000000000000000000000004c4000130f9874c3661930b000000000130a00000000013090004c200013070004c180013050000000000000000000260930300000000000000000002605301000000000000000000000000000004c025ff2fe0004bf65f92fb00000000012fa00000000012f90004be00012f70004bd80012f5000000000000000000025e92f3000000000000000000025e52f1000000000000000000000000009784bbe5dd2ed9764bae5d52e900000000012e800000000012e70004b980012e50004b900012e3000000000000000000000012e2000000000000000000025c32e0000000000000000000000000000004b7c0012de0004b765b92db0004b680012d90004b600012d70004b580012d50004b500012d3000000000000000000000012d2000000000000000000025a32d0000000000000000000000000000004b3c0012ce966cb325972ca0004b240012c80004b1c0012c60004b140012c40004b0c0012c2000000000000000000000012c1000000000000000000025812bf000000000000000000000000000004afa57b2bc0004aee5752b9) else
    (if k < 48 then
    0x26eb374000000000000000000026e7372000000000000000000000000000004dc40013709b7cdba6db36c00000000000000004dac00136a0004da40013680004d9c001366000000000000000000026cb364000000000000000000026c7362000000000000000000000000000004d866c135f0004d7a6bb35c00000000000000004d6c00135a0004d640013580004d5c001356000000000000000000026ab354000000000000000000026a7352000000000000000000000000009a8cd4269f34e9a6cd3269734a00000000000000004d240013480004d1c0013460004d140013440000000000000000000000134300000000000000000002685341000000000000000000000000000004d0000133f99f4cf667933b000000000133a00000000013390004ce00013370004cd8001335000000000000000000000013340000000000000000000266733200000000000000000000000000998ccc265f32e996ccb265732a000000000132900000000013280004c9c0013260004c940013240000000000000000000264732200000000000000000002643320000000000000000000000000000004c7c00131e0004c7663931b000000000131a0000000001319 else
    (if k < 49 then
    0x27a33d0000000000000000000000000000004f3c0013ce9e6cf327973ca000000000000000000000013c90004f200013c70004f180013c5000000000000000000027893c3000000000000000000027853c1000000000000000000000000000004f0277f3be0004ef67793bb000000000000000000000013ba0004ee40013b80004edc0013b60000000000000000000276b3b4000000000000000000027673b2000000000000000000000000009d8cec275f3ae9d6ceb27573aa000000000000000000000013a90004ea00013a70004e980013a5000000000000000000000013a4000000000000000000027473a2000000000000000000000000000004e8674139f0004e7a73b39c00000000000000004e6c00139a0004e640013980004e5c0013960000000000000000000000139500000000000000000002729393000000000000000000000000009c94e4672138f9c74e3671938b00000000000000004e280013890004e200013870004e180013850000000000000000000270938300000000000000000002705381000000000000000000000000000004e0000137f0004dfa6fb37c00000000000000004dec00137a0004de40013780004ddc001376 else
    0x14430000000001442a20d10287f43ea1ed0f287743a000000000000000000000014390000000000000000000000143800000000000000000000000000a1bd0da86b434a19d0ca863430000000285f42e000000285b42ca15d0aa853428a13d09a84b424000000000000000000000014230000000000000000000000142200000000000000000000000000a10d08283f41ea0ed07283741a0005064001418000505c001416a0ad052827412a08d04281f40e0000000000000000000000140d0000000000000000000000140c00000000000000000000000000a05d02a813408a03d01a80b404a01d00a8034009ffcffa7fb3fc9fdcfea7f33f89fbcfda7eb3f4000000000000000000000013f3000000000000000000000013f2000000000000000000000013f1000000000000000000027e13ef000000000000000000000000009f74fb67d93eb9f54fa67d13e7000000000000000000000013e60004f940013e40004f8c0013e2000000000000000000027c33e0000000000000000000027bf3de000000000000000000000000000004f740013dc0004f6e7b53d9000000000000000000000013d80004f5c0013d60004f540013d4000000000000000000027a73d2)))) else
    (if k < 55 then
    (if k < 52 then
    (if k < 51 then
    0x29714b7000000296d4b5000000000000000052d00014b3000000000000000052c80014b100000000000000000000000000a5852be95d4ada5652ae9554a900000029514a7000000294d4a500000029494a300000029454a10000000000000000528000149f0000000000000000527800149d00000000000000000000000000a4e526e935499a4c525e92d49500000000000000000000001494a49d24a923490a47d23a91b48c0000000000000000000000148b0000000000000000000000148a00000000000000000000000000a44d22290f486a42d21290748200000000000000000002903480a3fd1fa8fb47ca3dd1ea8f3478000000000000000000000014770000000000000000000000147600000000000000000000000000a3ad1d28e7472a38d1c28df46e000000000000000051b400146ca35d1aa8d3468a33d19a8cb464000000000000000000000014630000000000000000000000146200000000000000000000000000a30d1828bf45ea2ed1728b745a0000000000000a2cd1628af456a2ad1528a7452a28d14289f44e0000000000000000000000144d0000000000000000000000144c00000000000000000000000000a25d12a893448a23d11a88b444 else
    0x546c00151a00000000000000005464001518000000000000000000000000000000002a2f516a8ad452a27512000000000151100000000015100000002a1f50e0000002a1b50c0000000000000000542c00150a0000000000000000542400150800000000000000000000000000000541ea0d5050005412a075020000000001501000000000150000000029ff4fe00000029fb4fc000000000000000053ec0014fa000000000000000053e40014f800000000000000000000000000a7bd3da9eb4f4a79d3ca9e34f000000000014ef00000000014ee00000029db4ec00000029d74ea000000000000000053a40014e80000000000000000539c0014e60000000000000000000000000000000029cb4e4000538e9c54e100000029c14df00000029bd4dd00000029b94db00000029b54d9000000000000000053600014d7000000000000000053580014d50000000000000000000000000000000029a94d3a6953469a14cf000000299d4cd00000029994cb00000029954c900000029914c7000000000000000053180014c5000000000000000053100014c300000000000000000000000000000530a9834c000052fe97d4bd00000029794bb00000029754b9) else
    (if k < 53 then
    0x55f800157d00000000000000000000000000abe55eeaf5579abc55deaed575000000000157400000000015730000002ae55710000002ae156f0000000000000000000000156e000000000000000055b400156c000000000000000000000000000000002ad756a00055a6ad15670000002acd5650000002ac95630000002ac55610000002ac155f0000000000000000000000155e0000000000000000557400155c000000000000000000000000000000002ab755aaacd562aaf5560000002aab5540000002aa75520000002aa35500000002a9f54e0000000000000000000000154d0000000000000000553000154b00000000000000000000000000000552aa93548000551ea8d5450000002a895430000002a855410000002a8153f0000002a7d53d0000000000000000000000153c000000000000000054ec00153a00000000000000000000000000a9cd4e2a6f536a9ad4d2a675320000002a635300000002a5f52e0000002a5b52c0000002a5752a00000000000000000000001529000000000000000054a0001527000000000000000000000000000000002a4d5250005492a47522000000000152100000000015200000002a3f51e0000002a3b51c else
    (if k < 54 then
    0xaeed772bb75daaecd762baf5d6000000000000000000000015d50000002ba95d30000002ba55d1000000000000000057400015cf000000000000000057380015cd000000000000000000000000000000002b995cb000572ab935c800000000000000000002b8f5c60000002b8b5c40000002b875c2000000000000000057040015c0000000000000000056fc0015be000000000000000000000000000000002b7b5bcaddd6eab735b800000000000000000002b6f5b60000002b6b5b40000002b675b2000000000000000056c40015b0000000000000000056bc0015ae0000000000000000000000000000056b6b595ab00056aab535a800000000000000000002b4f5a60000002b4b5a40000002b475a2000000000000000056840015a00000000000000000567c00159e00000000000000000000000000aced672b3759aaccd662b2f59600000000000000000002b2b5940000002b275920000002b235900000000000000000563c00158e0000000000000000563400158c000000000000000000000000000000002b1758aac4d622b0f586000000000158500000000015840000002b075820000002b035800000000000000000000000157f else
    0xb1cd8e2c6f636b1ad8d2c67632000000000000000000000016310000002c6162f0000002c5d62d0000000000000000000000162c000000000000000058ac00162a0000000000000000000000000000058a6c51627000589ac4b62400000000000000000002c476220000002c436200000002c3f61e0000000000000000000000161d0000000000000000587000161b00000000000000000000000000b0d5866c31617b0b5856c2961300000000000000000002c256110000002c2160f0000002c1d60d0000000000000000000000160c0000000000000000582c00160a000000000000000000000000000000002c13608000581ec0d605000000000000000000000016040000002c076020000002c03600000000000000000057fc0015fe000000000000000057f40015fc000000000000000000000000000000002bf75faafcd7e2bef5f6000000000000000000000015f50000002be95f30000002be55f1000000000000000057c00015ef000000000000000057b80015ed0000000000000000000000000000057b2bd75ea00057a6bd15e7000000000000000000000015e60000002bcb5e40000002bc75e2000000000000000057840015e00000000000000000577c0015de))) else
    (if k < 57 then
    (if k < 56 then
    0x5ab40016ac0005aac0016aa0005aa6d516a70005a9ad4b6a400000000000000005a8c0016a200000000000000005a840016a0000000000000000000000000000000002d3f69e0000002d3b69c0005a6c00169a0005a64001698b4bda5ad2b694b49da4ad2369000000000000000005a3c00168e00000000000000005a3400168c000000000000000000000000000000002d1768a0000002d136880000002d0f6860005a16d096830000002d056810005a02cff67e000000000000000059f400167c000000000000000059ec00167a000000000000000000000000000000002cf36780000002cef6760000002ceb674b39d9cace36700000002cdf66eb36d9b2cd766a000000000000000059a40016680000000000000000599c001666000000000000000000000000000000002ccb6640000002cc76620005986cc165f000597acbb65c000596ecb56590005962caf656000000000000000059540016540000000000000000594c001652000000000000000000000000000000002ca36500000002c9f64eb26d932c9764ab24d922c8f646b22d912c87642b20d902c7f63e000000000000000058f400163c000000000000000058ec00163a00000000000000000000000000 else
    0x2e257110005c42e1f70e00000000000000005c3400170c00000000000000005c2c00170a000000000000000000000000000000002e137080000002e0f7060000000000000b82dc12e077020000002e03700b7fdbfadfb6fc00000000000000005bec0016fa00000000000000005be40016f8000000000000000000000000000000002def6f60000002deb6f400000000000000005bcede56f10005bc2ddf6ee0005bb6dd96eb00000000000000005ba80016e900000000000000005ba00016e7000000000000000000000000000000002dcd6e50000002dc96e30000000000000b715b86dc16dfb6f5b76db96dbb6d5b66db16d700000000000000005b580016d500000000000000005b500016d3000000000000000000000000000000002da56d10000002da16cf00000000016ce0005b340016cc0000002d976ca0005b26d916c700000000000000005b180016c500000000000000005b100016c3000000000000000000000000000000002d856c10000002d816bf00000000016be0005af40016bc0000002d776bab5cdae2d6f6b600000000000000005ad40016b400000000000000005acc0016b2000000000000000000000000000000002d636b00000002d5f6ae) else
    (if k < 58 then
    0x177200000000017710000000001770000000000176f00000000000000000000000000bb75db6ed976bbb55da6ed17670000000000000bb35d96ec97630000000000000bb15d86ec175f000000000175e000000000175d000000000175c000000000175b000000000000000000000000000000002eb57590000002eb175700000000000000005d580017550000002ea97530005d4aea375000000000000000005d3c00174e00000000000000005d3400174c000000000000000000000000000000002e9774a0000002e9374800000000000000005d1c0017460000002e8b744ba1dd0ae8374000000000000000005cfc00173e00000000000000005cf400173c000000000000000000000000000000002e7773a0000002e7373800000000000000005cdc0017360005cd6e697330005ccae6373000000000000000005cbc00172e00000000000000005cb400172c000000000000000000000000000000002e5772a0000002e5372800000000000000005c9c001726b92dc92e47722b90dc82e3f71e00000000000000005c7400171c00000000000000005c6c00171a000000000000000000000000000000002e337180000002e2f71600000000000000005c56e29713 else
    (if k < 59 then
    0x17d700000000017d6000000000000000000000000000000002fab7d4be9df4afa37d000000000000000005f3c0017ce0000000000000be6df32f977ca00000000017c900000000017c800000000017c700000000017c6000000000000000000000000000005f140017c4be1df0af837c000000000000000005efc0017be0000000000000bdedef2f777ba00000000017b900000000017b800000000017b700000000017b600000000000000000000000000bdaded2f677b2bd8dec2f5f7ae00000000000000005eb40017ac0000000000000bd5deaaf537a800000000017a700000000017a600000000017a500000000017a40000000000000000000000000000000000017a3bd15e86f4179f0000000000000bcf5e76f3979b0000000000000bcd5e66f317970000000001796000000000179500000000017940000000001793000000000000000000000000000000002f25791bc85e3ef1d78d0000000000000bc65e2ef157890000000000000bc45e1ef0d7850000000001784000000000178300000000017820000000001781000000000000000000000000000005e0000177fbbf5df6ef977b0000000000000bbd5de6ef17770000000000000bbb5dd6ee9773 else
    0xc1b60d7069833c1960c706182f0000000000000000000000182e0000000000000c16e0b305782a0000000001829000000000182800000000018270000000001826000000000000000000000000000000000001825c12608f0458210000000000000000000304181f0000000000000c0f607703981b000000000181a00000000018190000000001818000000000181700000000000000000000000000000000302d815c0a604f0258110000000000000000000302180f0000000000000c07603701980b000000000180a000000000180900000000018080000000001807000000000000000000000000000006018001805c02600f005801000000000000000000030017ff0000000000000bff5ff6ff97fb00000000017fa00000000017f900000000017f800000000017f700000000000000000000000000bfb5fd6fe97f3bf95fc6fe17ef00000000000000000002fdd7ed0000000000000bf65faefd57e900000000017e800000000017e700000000017e600000000017e50000000000000000000000000000000000017e4bf1df8afc37e000000000000000005f7c0017de0000000000000beedf72fb77da00000000017d900000000017d8))))) else
    (if k < 70 then
    (if k < 65 then
    (if k < 62 then
    (if k < 61 then
    0x312f896c4ae2531278920000000000000c48e24311f88e0000000000000c46e23311788a0000000000000000000000188900000000018880000000001887000000000000000000000000000006218001885c42620f1058810000000000000c4061ff0fd87d0000000000000c3e61ef0f5879000000000000000000000018780000000001877000000000187600000000000000000000000000c3ae1d30e7872c38e1c30df86e0000000000000c36e1b30d786a0000000000000c34e1a30cf8660000000000000000000000186500000000018640000000001863000000000000000000000000000000000001862c30e1830bf85e0000000000000000000000185d0000000000000c2e616f0b585900000000018580000000001857000000000185600000000018550000000000000000000000000000000030a9853c2961470a184f0000000000000000000000184e0000000000000c26e13309784a0000000001849000000000184800000000018470000000001846000000000000000000000000000006114001844c21e10b0838400000000000000000000000183f0000000000000c1f60f707983b000000000183a000000000183900000000018380000000001837 else
    0x18ef0000000000000c7763b71d98eb000000000000000000000018ea00000000018e900000000018e800000000000000000000000000000639c0018e6c72e3931c78e2000000000000000000031c38e00000000000000c6fe37b1bb8dc000000000000000000000018db00000000018da00000000018d900000000000000000000000000c6c635f1ad8d5c6a634f1a58d1000000000000000000031a18cf0000000000000c6763371998cb000000000000000000000018ca00000000018c900000000018c800000000000000000000000000000000318f8c6c62e3131878c2000000000000000063040018c00000000000000c5fe2fb17b8bc000000000000000000000018bb00000000018ba00000000018b900000000000000000000000000c5c62df16d8b5c5a62cf1658b1000000000000000062c00018af0000000000000c5762b71598ab000000000000000000000018aa00000000018a900000000018a80000000000000000000000000000000000018a7c5362971498a30000000000000c51628714189f0000000000000c4f627713989b0000000000000000000000189a0000000001899000000000189800000000000000000000000000) else
    (if k < 63 then
    0x32bb95c000656c00195a0006564001958000655c001956000655400195400000000000000000000000000ca9e54b2a3950ca7e53b29b94c0000000000000000000000194b00000000000000000003295949000652000194700065180019450006510001943000650800194100000000000000000000000000000650000193f00064fb27b93c0000000000000000000327793a0000000000000000000327393800064dc00193600064d400193400064cc00193200064c40019300000000000000000000000000000064bc00192ec96e4b325792a000000000000000000032539280000000000000000000324f9260006494001924000648c0019220006484001920000647c00191e00000000000000000000000000000647723991b000646b2339180000000000000000000322f9160000000000000000000322b914000644c0019120006444001910000643c00190e000643400190c00000000000000000000000000c85e42b213908c83e41b20b904000000000000000000032079020000000000000000000320390000063fc0018fe00063f40018fc00063ec0018fa00063e40018f800000000000000000000000000c7be3db1eb8f4c79e3cb1e38f0 else
    (if k < 64 then
    0x19bd00000000019bc00066ec0019ba00066e40019b80000000000000000000000000000066dc0019b6cdae6d33679b2000000000000000000033639b00000000000000000000335f9ae00000000019ad00000000019ac00066ac0019aa00066a40019a800000000000000000000000000000669f34d9a500066933479a2000000000000000000033439a00000000000000000000333f99e000000000199d000000000199c000666c00199a000666400199800000000000000000000000000ccbe65b32b994cc9e64b3239900000000000000000000331f98e0000000000000000000331b98c000000000198b000000000198a0006624001988000661c001986000000000000000000000000000006614001984000660f30598100000000000000000000001980000000000000000000032ff97e00065f400197c00065ec00197a00065e400197800065dc0019760000000000000000000000000000065d4001974cb9e5cb2e39700000000000000000000000196f000000000000000000032dd96d00065b000196b00065a800196900065a000196700065980019650000000000000000000000000000065932c796200065872c195f0000000000000000000000195e else
    0x6870001a1b0006868001a19000000000000000000000000000006860001a17d0b6857429a1300000000000000000003425a1100000000000000000003421a0f00000000000000006838001a0d0006830001a0b0006828001a0900000000000000000000000000000682340fa060006817409a0300000000000000000003405a01000000000000000000034019ff000000000000000067f80019fd00067f00019fb00067e80019f900000000000000000000000000cfc67df3ed9f5cfa67cf3e59f1000000000000000000033e19ef000000000000000000033dd9ed000000000000000067b00019eb00067a80019e900067a00019e70000000000000000000000000000067980019e5cf2678f3c59e1000000000000000000000019e0000000000000000000033bf9de00000000019dd00000000019dc000676c0019da00067640019d800000000000000000000000000cebe75b3ab9d4ce9e74b3a39d0000000000000000000000019cf0000000000000000000339d9cd00000000019cc00000000019cb00067280019c900067200019c70000000000000000000000000000067180019c500067133879c2000000000000000000033839c00000000000000000000337f9be))) else
    (if k < 67 then
    (if k < 66 then
    0x69d8001a75d3a69cf4e5a71000000000000000000034e1a6f000000000000000000034dda6d00000000000000000000001a6c00069ac001a6a00069a4001a6800000000000000000000000000000699f4cda6500069934c7a62000000000000000000034c3a60000000000000000000034bfa5e00000000000000000000001a5d0006970001a5b0006968001a5900000000000000000000000000d2c695f4ada55d2a694f4a5a51000000000000000000034a1a4f0000000000000000000349da4d00000000000000000000001a4c000692c001a4a0006924001a4800000000000000000000000000000691f48da450006913487a4200000000000000000000001a4100000000000000000003481a3f000000000000000068f8001a3d00068f0001a3b00068e8001a3900000000000000000000000000d1c68df46da35d1a68cf465a3100000000000000000000001a300000000000000000000345fa2e000000000000000068b4001a2c00068ac001a2a00068a4001a2800000000000000000000000000000689c001a260006897449a2300000000000000000003445a2100000000000000000003441a1f00000000000000006878001a1d else
    0x1ade00000035bbadc00000000000000006b6f5b5ad900000000000000006b635afad60006b54001ad40006b4c001ad20006b44001ad00006b3c001ace000000000000000000000000000000000001acd0000003599acb0000000000000d656b27591ac70000000000000d636b17589ac30006b08001ac10006b00001abf0006af8001abd0006af0001abb000000000000000000000000000000003575ab90000003571ab700000000000000006adb56bab400000000000000006acf565ab10006ac0001aaf0006ab8001aad0006ab0001aab0006aa8001aa9000000000000000000000000000000003551aa7000000354daa50000000000000d526a8f545aa10000000000000d506a7f53da9d0006a70001a9b0006a68001a990006a60001a970006a58001a9500000000000000000000000000d4a6a4f525a91d486a3f51da8d00000000000000000000001a8c00000000000000000003517a8a00000000000000000000001a890006a20001a870006a18001a85000000000000000000000000000006a10001a830006a0b503a80000000000000000000034ffa7e000000000000000000034fba7c00000000000000000000001a7b00069e8001a7900069e0001a77) else
    (if k < 68 then
    0x6d08001b410000000000000da06cff67db3d0006cf0001b3b0006ce8001b390006ce0001b370006cd8001b35000000000000000000000000000000003669b330000003665b3100000000000000006cc0001b2f00000000000000006cbb65bb2c0006cac001b2a0006ca4001b280006c9c001b260006c94001b24000000000000000000000000000000003647b220000003643b2000000000000000006c7c001b1e0000000000000d8eec73637b1a0006c64001b180006c5c001b160006c54001b140006c4c001b12000000000000000000000000000000000001b110000003621b0f0000000000000d876c37619b0b0000000000000d856c27611b070000000001b060006c14001b040000000001b030006c08001b01000000000000000000000000000000003601aff00000035fdafd00000000000000006bf35f7afa00000000000000006be75f1af70000000001af60006bd4001af40000000001af30006bc8001af10000000000000000000000000000000035e1aef00000035ddaed0000000000000d766baf5d5ae90000000000000d746b9f5cdae50000000001ae40006b8c001ae20000000001ae10006b80001adf00000000000000000000000000 else
    (if k < 69 then
    0x6e7b73bb9c00000000000000006e6c001b9a0006e64001b980006e5c001b9600000000000000000000000000000000372bb940000003727b920000000000000dc8ee4371fb8e0000000000000dc6ee33717b8a00000000000000006e24001b880006e1c001b860006e14001b84000000000000000000000000000000000001b830000003705b8100000000000000006e00001b7f0000000000000dbf6df76f9b7b0000000001b7a0006de4001b780000000001b770006dd8001b750000000000000000000000000000000036e9b7300000036e5b7100000000000000006dc0001b6f00000000000000006dbb6dbb6c0000000001b6b0006da8001b690000000001b680006d9c001b660000000000000000000000000000000036cbb6400000036c7b6200000000000000006d84001b600000000000000dafed7b6bbb5c0000000001b5b0006d68001b590000000001b580006d5c001b56000000000000000000000000000000000001b5500000036a9b5300000000000000006d48001b5100000000000000006d4369fb4e0006d34001b4c0006d2c001b4a0006d24001b480006d1c001b46000000000000000000000000000000000001b450000003689b43 else
    0x6fec001bfa0006fe4001bf80006fdc001bf6000000000000000000000000000000000001bf500000037e9bf30000000000000df96fc77e1bef0000000000000df76fb77d9beb00000000000000006fa8001be90000000001be80006f9c001be60000000000000000000000000000000037cbbe400000037c7be200000000000000006f877c1bdf00000000000000006f7b7bbbdc00000000000000006f6c001bda0000000001bd90006f60001bd70000000000000000000000000000000037adbd500000037a9bd30000000000000de96f477a1bcf0000000000000de76f37799bcb00000000000000006f28001bc90000000001bc80006f1c001bc6000000000000000000000000000000000001bc50000003789bc300000000000000006f0b783bc000000000000000006eff77dbbd00000000000000006ef0001bbb0006ee8001bb90006ee0001bb7000000000000000000000000000000000001bb6000000376bbb40000000000000dd9eecb763bb00000000000000dd7eebb75bbac00000000000000006eac001baa0006ea4001ba80006e9c001ba600000000000000000000000000000000374bba40000003747ba200000000000000006e87741b9f)))) else
    (if k < 75 then
    (if k < 72 then
    (if k < 71 then
    0x1c5f0000000001c5e000000000000000000000000000000000000000e2ef1738b7c5a0007164001c58e2bf15b8abc54000714c001c52e28f14389fc4e0000000001c4d0000000001c4c0000000001c4b0000000001c4a000000000000000000000000000000000000000e24f12388fc46e22f113887c42e20f10387fc3ee1ef0f3877c3ae1cf0e386fc360000000001c350000000001c340000000001c330000000001c32000000000000000000000000000000003863c30000000385fc2e000000000000000070b4001c2c000000000000000070af855c29000000000000000070a0001c270000000001c260007094001c24000000000000000000000000000000003847c220000003843c200000000000000000707c001c1e0000000000000e0ef073837c1a00000000000000007064001c180000000001c170007058001c15000000000000000000000000000000003829c130000003825c1100000000000000007040001c0f0000000000000000703b81bc0c0000000000000000702c001c0a0007024001c08000701c001c0600000000000000000000000000000000380bc040000003807c0200000000000000007004001c000000000000000dffeffb7fbbfc else
    0xe657327991cc70000000001cc60007314001cc40000000001cc3e617307981cbf0000000001cbe0000000001cbd0000000001cbc0000000001cbb000000000000000000000000000000000000000e5d72e7971cb70000000001cb600072d4001cb40000003967cb2e58f2c395fcae0000000001cad0000000001cac0000000001cab0000000001caa000000000000000000000000000000000000000e54f2a394fca60007294001ca4000728c001ca20007284001ca0e4ff27b93bc9c0000000001c9b0000000001c9a0000000001c990000000001c98000000000000000000000000000000000000000e4bf25b92bc94000724c001c920007244001c90e47f23b91bc8ce45f22b913c880000000001c870000000001c860000000001c850000000001c84000000000000000000000000000000000000000e41f20b903c800000000001c7fe3f71f78f9c7b0000000001c7ae3cf1e38efc760000000001c750000000001c740000000001c730000000001c72000000000000000000000000000000000000000e38f1c38dfc6e00000038dbc6ce35f1ab8d3c6800000038cfc66e32f1938c7c620000000001c610000000001c60) else
    (if k < 73 then
    0xe99f4cba63d300000000001d2f0000000001d2e00074b4001d2ce95f4aba53d280000000001d270000000001d260000000001d250000000001d24000000000000000000000000000000000000000e91f48ba43d200000000001d1f0000000001d1ee8ef473a37d1ae8cf463a2fd160000000001d150000000001d140000000001d130000000001d12000000000000000000000000000000000000000e88f443a1fd0e0000000001d0d0000003a19d0b0000000001d0ae84f423a0fd060000000001d050000000001d040000000001d030000000001d02000000000000000000000000000000000000000e80f4039ffcfe00000039fbcfc00000039f7cfa00000039f3cf8e7bf3db9ebcf40000000001cf30000000001cf20000000001cf10000000001cf0000000000000000000000000000000000000000e77f3bb9dbcec0000000001ceb00000039d5ce900073a0001ce7e7373979c9ce30000000001ce20000000001ce10000000001ce00000000001cdf000000000000000000000000000000000000000e6f73779b9cdb00000039b5cd900000039b1cd7e6b73579a9cd3e6973479a1ccf0000000001cce0000000001ccd0000000001ccc0000000001ccb else
    (if k < 74 then
    0x1d990000003b31d970000000001d960000003b2bd94000764c001d920007644001d90000763c001d8e0007634001d8c000000000000000000000000000000000000000ec5f62bb13d880000000001d870000003b0dd850000000001d840000003b07d820007604001d8000075fc001d7e00075f4001d7c00075ec001d7a00000000000000000000000000000000000000000075e7af1d770000003aedd750000003ae9d730000003ae5d710000003ae1d6f00075b8001d6d00075b0001d6b00075a8001d6900075a0001d67000000000000000000000000000000000000000eb37597ac9d630000003ac5d610000003ac1d5f0000003abdd5d0000003ab9d5b0007568001d590007560001d570007558001d550007550001d53000000000000000000000000000000000000000ea97547aa1d4f0000000001d4e0000000001d4d0000000001d4cea5f52ba93d480000000001d470000000001d460000000001d450000000001d44000000000000000000000000000000000000000ea1f50ba83d400000000001d3f0000000001d3e0000003a7bd3ce9df4eba73d380000000001d370000000001d360000000001d350000000001d3400000000000000000000000000 else
    0x1dfd0000003bf9dfb00077e8001df900077e0001df700077d8001df500077d0001df300000000000000000000000000000000000000000077cbbe3df00000000001def0000000001dee0000003bdbdec0000003bd7dea00077a4001de8000779c001de60007794001de4000778c001de2000000000000000000000000000000000000000ef0f783bbfdde0000000001ddd0000000001ddc0000003bb7dda0000003bb3dd8000775c001dd60007754001dd4000774c001dd20007744001dd0000000000000000000000000000000000000000ee7f73bb9bdcc0000000001dcb0000003b95dc90000000001dc80000003b8fdc60000000001dc50007710001dc30000000001dc20007704001dc000000000000000000000000000000000000000000076ffb7ddbd0000003b79dbb0000003b75db90000003b71db70000003b6ddb50000000001db400076cc001db20000000001db100076c0001daf000000000000000000000000000000000000000ed776b7b59dab0000003b55da90000003b51da70000003b4dda50000003b49da30000000001da20007684001da00000000001d9f0007678001d9d0000000000000000000000000000000000000000007673b37d9a))) else
    (if k < 77 then
    (if k < 76 then
    0x1e590000000001e58000795c001e560007954001e54000000000000000000000000000000000000000f29f94bca3e500000003c9fe4e0000003c9be4c0000003c97e4a0000003c93e480000000001e470000000001e460007914001e44000790c001e42000000000000000000000000000000000000000f20f903c7fe3e0000000001e3d0000000001e3c0000000001e3b0000003c75e390000000001e3800078dc001e360000000001e3500078d0001e3300000000000000000000000000000000000000000078cbc63e300000000001e2f0000000001e2e0000003c5be2c0000003c57e2a0000000001e2900078a0001e270000000001e260007894001e24000000000000000000000000000000000000000f11f88bc43e200000000001e1f0000000001e1e0000003c3be1c0000003c37e1a0000000001e190007860001e170000000001e160007854001e14000000000000000000000000000000000000000000784fc25e110000000001e100000000001e0f0000000001e0e0000003c1be0c000782c001e0a0007824001e08000781c001e060007814001e04000000000000000000000000000000000000000f01f80bc03e000000000001dff0000000001dfe else
    0x7adc001eb60007ad4001eb4000000000000000000000000000000000000000f59facbd63eb00000000001eaf0000003d5dead0000000001eac0000003d57eaa0000000001ea90000000001ea80000000001ea70007a98001ea50000000000000000000000000000000000000000007a93d47ea20000003d43ea00000003d3fe9e0000003d3be9c0000003d37e9a0000000001e990000000001e980000000001e970007a58001e95000000000000000000000000000000000000000f4a7a4fd25e910000003d21e8f0000003d1de8d0000003d19e8b0000003d15e890000000001e880000000001e870000000001e860007a14001e840000000000000000000000000000000000000000007a0fd05e810000000001e800000003cffe7e0000000001e7d0000003cf9e7b0000000001e7a0000000001e7900079e0001e7700079d8001e75000000000000000000000000000000000000000f3a79cfce5e710000000001e700000003cdfe6e0000000001e6d0000003cd9e6b0000000001e6a0000000001e6900079a0001e670007998001e650000000000000000000000000000000000000000007993cc7e620000003cc3e600000003cbfe5e0000003cbbe5c0000003cb7e5a) else
    (if k < 78 then
    0x3e3ff1e0007c77e39f1b0007c6be33f180007c5fe2df150007c53e27f120007c44001f100007c3c001f0e0007c34001f0c0007c2c001f0a0000000000000000000000000000000000000000000003e13f08f83fc1be0bf04f81fc0be03f00f7ffbfbdfbefcf7dfbebdf3ef80007bdc001ef60007bd4001ef40007bcc001ef20007bc4001ef0000000000000000000000000000000000000000f77fbbbddbeec0000000001eeb0000000001eea0000000001ee90000003dd1ee70000000001ee60000000001ee50000000001ee40007b8c001ee2000000000000000000000000000000000000000f70fb83dbfede0000000001edd0000000001edc0000003db7eda0000003db3ed80000000001ed70000000001ed60000000001ed50007b50001ed3000000000000000000000000000000000000000f697b47da1ecf0000000001ece0000000001ecd0000000001ecc0000003d97eca0000000001ec90000000001ec80007b1c001ec60007b14001ec4000000000000000000000000000000000000000f61fb0bd83ec00000000001ebf0000000001ebe0000003d7bebc0000003d77eba0000000001eb90000000001eb8 else
    (if k < 79 then
    0x3f35f990007e60001f970007e58001f950007e50001f930007e4bf23f900007e3c001f8e0007e34001f8c0007e2c001f8a0007e24001f880000000000000000000000000000000000000000000003f0ff860007e14001f840007e0c001f820007e04001f80fbffdfbefbf7c0007dec001f7a0007de4001f780007ddc001f760007dd4001f740000000000000000000000000000000000000000000003ee7f720007dc4001f700007dbc001f6e0007db7ed9f6b0007dabed3f680007d9c001f660007d94001f640007d8c001f620007d84001f600000000000000000000000000000000000000000000003ebff5e0007d74001f5c0007d6c001f5afacfd63eaff56faafd53ea7f520007d44001f500007d3c001f4e0007d34001f4c0007d2c001f4a0000000000000000000000000000000000000000000003e93f480007d1c001f460007d17e89f430007d08001f410007d03e7ff3e0007cf4001f3c0007cec001f3a0007ce4001f380007cdc001f360000000000000000000000000000000000000000000003e6bf340007ccc001f32f98fcc3e5ff2e0007cb4001f2cf95fcabe53f280007c9c001f260007c94001f240007c8c001f220007c84001f20 else
    0x0)))))))
  (p >>> ((x % 280) * 13)) % 8192

private def packed (x : ℕ) : ℕ :=
  let k := x / 140
  let p : ℕ := (if k < 29 then
    (if k < 14 then
    (if k < 7 then
    (if k < 3 then
    (if k < 1 then
    0x810bbe1fa9dd57ed2b3a0543ea80eac59fc16217f6cfe5fb67da7c44fc5573d257fe49f5fb0a027ef70c5fc4a1981a1cd60769127f4edd60512ee823c0f1ad9a608309639fbe07a812fe860af5217c0aba9a114647f7c45a0bf2da7e2c819fad8ce7ebb82a092f987dbe1960e59cc7e1929a006e1682c4a6a5f5d097e72959fde3aa7e729525e3bbd7e72959ff78f27b6daf1ff78f28036669fef1e1824cb6603592a6fa7ce203592a8d0a1068031dd7ce9642014b9186477a60006227d5f685ef1faa801dae5ffd94d7d97d21f77de2830a6d1ef70d87f7d5ba17492e7d13239f6e29480000020431528018979e7828984e9db2009c7c7df6871eb62b48000001ff7aa680000020920e07b82d31f529187efa7d21e7b907e09b060c67287fbf13a0bb5e97918c75f59b517f22489d896057e2ce01fd54767e62ad1ffad5e80f167a066eee787de35ff4f8681b77b63104e07e80891ff14ad80515a5fa33097fe7ee1fd88107f01361f9ee398091896090e887ff3f7a3bfc217fdbd0600bdd57fede8a1bcd8d7fede89ff9dee7fede89ff24527ff3f79ff2452809d929ff2452809d92a01cabe7d9e1f5ff9dee7fede89ff9dee7ee09f5ff9dee7f79bc1ff3bd88000002000000 else
    (if k < 2 then
    0x7ffd119f01f2d80316b9f837617df64660a6d2d90b95160938be81ac9460938be8029729fe26768029729fe26767f78ea9c830107ef1d45f9ca557f78ea99a58b99f6853600d99a7fbc785f169b57fde3ca00d99a7f4e4b600062270cfdf5fca4fd805796a00a5ca8031ada0071ee8031ada0071ee7c75dd600c5ae7fde3c9ff78f27d624a5ff78f280dac75fa574883eda91f78698800a985fffb327ee6935ffd4327eb21a2178190820d441fe26767f39c560199ca801c7ba0199ca7ffd11a00d99a7ffd11a00d99a7ffd11a00d99a7ffd119ffcee17ffecc9ff2fde7ffecc9f5dd557ffecc9ff2fde7e65751ff2fdc7ffb7a9ffedea8063ba1d30c3c72e1cb1fd792e792c97201aeba7fa59fa0280227fe272a06ec5e80616ba03ac7680a96ca02cac67fbf129ff8ade8007139ff920e801b859fde3aa7e7295a2bfc8c7391465ff78f076b43f600c82d8036669ff78f2803666a03592a80bba7603592a79965d600a5ca7888be600a5ca7f899da0006228001889ebfeae85e6a31e7e26c7a69df6343f007581eb5d7feee7ebcbe9ea87dd79ea579ef8d4a7c6951a1475ac769a235eef5a67c5c5a985c555763b2ca49a9c27fdea99fa8ffd7f3d229fc0f3680166b1f9c546 else
    0x7dee59600c5ae7fbc781fffb317ffecca002a627f0454600ddb88066626015e5a802972a02bcb18052e42018d697f4b7c6011fe481462b5ffd4327faf43616dd3983fc135d221c0806ccc1f1138d806ccc5da8928803666a3263f17f97ee5fc56cd7be1e06413de57fcbf79fffb327d7990200cfc67f899da00cfc67ca62060071ee8eaedc200e3d9814a7e1fd174480484e60c6c487c2dc91df03b8945a8c5ef6ac072dde25ec2ad8803b0460118fa7f78eaa0118fa6d52ff600c5ae729b605fe8ac179c3f71ff7e0d7fbb285ffc8a981ac9460938be65a7f220938be8052e45fe267679ccb061a16ed7ef1d45cef3dd7f78ea9f9ca567fde3c600d99a7fde3ca2723f97a48d2201b3318003106000c417c3ae85d43ebc805796a00a5ca7c52465f3d11c8031ad9d95e9d7b31165ff78f280316b9ff78f27ffecc9ff6b4571dcb25faee29800a989e7a48d9290f25ff4ed57f65875fe26768033f19fe26767e159660199ca801c7ba0199ca7ffd119fb58f175a415600d9997d80c05fee63d7ffecc9f1c7f5829f8c5de5cf57ffecc5ff2fde85b9935ffedea845cb15fc0b2c9982ec5f5a774805796a00cfc68057969f93469818af95fde3a97f78eaa6fe6858de62a600c5ac)) else
    (if k < 5 then
    (if k < 4 then
    0x7df7b05fbd3dd77057760045c47ff0e59fbd3dc7fd231a0063527fe7ba9ff97b67f35f65fc15507f35f65f795ad81355c5e161f8712ee35fde3aa7ffd11a4b6f257ffd11a00c5ae7ffd11a057fee80d64aa057fee80d64aa015e5a8033f1a015e5a8033f19ff5a967fd6a59fde3aa7f72b6679f3bc7fa27214345658036669ff78f29d13c65ff78f2803666a03592a8c23bb603592a825a77200a5ca6dfe26600a5ca7f899da000622800188a00c5ae7f45be2018b597fbc785fff6617ffecc9ec09397ffecc9d6cf617ffecca015e5a802972a02bcb18052e4600c6b6801c7ba117901801c7b9ffd4327ff50c9ffe8888036669fff4467ce4485fffb327fcbf7a35fe357fcbf79fff6607cb83f5fd6c997f97ee200cfc67f133a584928d7a348660071ee81ad905fddd5980cce41ffedea7c9c2d66330bc80463e9fde3aa7c479c5fde3aa7ffd119e285ac7ffa225d63f397ffd11a057fee80d64aa057fee80d64aa185a948067e25cba2398033f19ff5a967fd6a59fde3aa75492c1fbc7517e72959fbc7517e72959c55ec18036669ff78f278b7de592b080806ccc603592a7ae311203592a87aefe5ef291d77bbe563275907f133a60006228003105ff78f2832da01fcde7d else
    0x7c19565f34f6a7a2a835c6c2047ce76b9f39dae7ce76b9b4f62579bd235eb41a563ae6e1cbab7d7cf70b9f394fe7ce53f9f394fe6fd7b25f564597fe7e59f870918a911e6019e46849d442019e46800e526019e468063306024258807b72600070a7ff8b89ffe2e27ff8b89ff03917fe7e59cf0ad87103e625b4e517c595a1ee3d217b39176019e468050c46019e46803198a00af42801447a00070a7ff8b89ffe2e27ff8b89ffe2e28a1b30600e4667fe1f2a2c41707ff0e59fdc9047ff0e59ffba6e7d80225ffba6e7ee2085ffba6e7fd2319fd25a57fe7ba9ff97b67efb2e5fc15a9800f1a9fc15a99d170b5f34f6a7cd3da9f3b0527cd3da9f39dae7ce76b9f39dae70858920000007ad0695e49ba178cb6020000007939b45e4eed877e6e120000007ef6659e47d507f5c9e5f082857fe7e59fafe6080cf226019e468012eba019e467e51852056a19803198a00af427f2c24200070a7ff1705ffe2e27ff1705fef5297ef665a265671db1b1e5fe23b47fe7e5a19a5cc7c2bdc2004bae806791a019e4680eda2203f309803198a00af427dfb34200070a7de2b45cc3ba97ff8b8a21ae597edba5200e4668194a1200e4667aca3c200e4667acbbd200e4667ff0e59ffba6e) else
    (if k < 6 then
    0x8000eb9ffd7c181573f1ffd7c27efa3f5b27130cb47ad1f39dae7ce76b9f39dae6423d05e441e08aa33d1eef4047af6145f3dc2e7ce53f9f394fe7ce53f9dfcc507845de1f7b329806791a019e468025d66019e4667cc366019e458063302015e81787cec600070a7ff8b89ffe2e27ff8b89ffc5c179b4d61ed77a18067919ab5da1806791a019e467c6f9a6019e468f5d1b1fb65c9754932200070a7ff8b89ffe2e27ff8b89f89d197fe1f2a4a3b257ef98c5ffba6e7ff0e59ffba6e7ff0e59ffba6e7ff0e5a1394a566205d5fa4b497ee73661595817f35f65a560d97f99261f91d4180c28719d334d81867d5f39dae7ce76b9f39dae71d9045d20ca97575d658fed79744ce85f3dc2e7ce53f9f394fe7ce53f9ca7dd97fe7e59fb7870781a865f7b32980cf226019e466ec8485fc01847ee1986019e46803198a00af42801447a00070a7ff8b89ffe2e27ff8b89ffe2e27ef6659ff9f966fdac427025a87df87c2019e46806791a3f408d7ea1c8265b2f987eafb1f760458001c29ffe2e27ff8b89ffe2e273e704228cad18039199ff87ca90276f5ffc3967dadd25e40f797fee9b9ffc3967fee9b9d6cfd17fee9b5ff48c6803d985ff9eea7fe5ed9e38218800f1a9fcd7d9 else
    0x88e9945ffb0e17f070b60542818046afa0071ee79b6ea6027741802f5a60528c975aa9d6008c917e365460ce0f1822b3360003ae7ff5f09ffc4d184560b5ffd7c281929d1fce1d6805549a0398dc9491f25fec2067f3b8f9b124217f3b8f9fcdfe27fcf289e49c407fcf28a0130ea802cda9f77530802cda9d86bcd7f37f8a0ddacd82bd6a1ea1af5804c3a9ed56907cc49960155267be8d55c0efb97fb0819ff1a167cf0c5600b36a87bb7b605667d7fd9679ff9bf67fd9679fce5747ff43e9f7b9547c285260012627fb2ce5ff37e97fbedd5ff9bf67fe87c60012627ff43e9d341f0800c63a008290800c6360754419c4858a06f58e77af4720136d28036f5a06f58e9ee2ac60a9f358036f5a039c147dadf56048aa286ba702048aa28122a89fd6eba7fbd729fd6eba7ae0a55ffde628362375ff3cf28061fb9ff3cf28061fb9ffba7a7fc60f9ffebe87d55426006e11800dc2a00370980db185e5142d9445f65da34c180ba0999351097e58355f60daa7d5adba5413a17bb7545f15d697d7ab11f0b0957ddbda9f68a3a7da28ea1670cd7da28e9d07edc8153fb200604c801c7b9f3ec7d8000eba0075598000eba011abe801c7ba011abe7be27f6005eb680cb1b6005eb6))) else
    (if k < 10 then
    (if k < 8 then
    0x7fcf3ca0187ee7fcf3ca0187ee7fee9e9fe30797fafcd5ff183e800dc2a00370a800dc2a00370a7d64089f7db2291d01d1f56b6e7fa5045f56b6e9b2c81a1a21dd7cf07b9f76f6a844d7a5fdad8d7da28e9f68a3a79436e5f68a3a8046afa0071ee8017ada0003ae8017ada0239818046afa0071ee7b1f615fc5f498017ada0003ae8017ada0003ae7657511ffd7c27ff5f09feef39805549a03d761772a2b1f57dc17fc6859fec2067f3b8fa21e87886f3eb60130ea7fcf289f930419017c0600b36a7fd4505f5047873bde632d202c948e9265674b5804c3aa7a03f08098745fce1d68087ea5fec206810d881fd8409802cdaa2fdf998059b467d7945753b641ee13549e77545ffd0fa800498a09e3157e49dc67b932d7fe6fd9ffd0fa800498a740f60800498a06930d8a82c462566c9798c75671216281bd63a00dbd6804db4a00dbd696608d606f58e7a2d9060136d28036f5a048aa28d1f9765bd2c58122a89bd28fd7fbd729f90de87e88885ffde6280470d9fe79e181a7601ffba7a7f87155ffba7a7f9642600370a800dc2a0375818009065b91c61b7d72e6009d2686b1e65b891517d5adb9f60daa7de6345eba1b57fb3bca0614d57d8c649f794957440261ff95dc else
    (if k < 9 then
    0x7ffd119fdf5bd7ffecc9ff2fde7ffecc9ff2fde7ffecc9f545307ffd986024dc07ffb7a9ffedea7fa303a798ae294c7e960136d28036f59fb2801a171fe600dbd6754df65d5b5a98122a85eb14318122a8a048aa27fbd729fadd7180470d9b0e0e1808e1a5fe79e080c3f65ffba7a777edf5e3b7f07f8c1e5e32eb9800dc2a003709801b845f590227df6c8a554de97d5adb9f60daa7d5adb9de8f557cf07ba03a02d7d8c649f76f6a7da28e9f68a3a81fecc5f68a3a8046afa0071ee8017ad204fe398017ada0003ae95452d5dba6e18017ad60003ae7b68555ed36687ff5f05b83d197ff5f09ffd7c27292a560155267fb0819ff1a167fb0819fcee3e7f37f89fcee3e7f37f89ff3ca27a96831ff3ca2804c3aa00b36a8253db200b36a7f3b8f9f0dc9d7fcf28a0261d17b872560130ea7421bb5fce1d68055499fec2067e8f3f5fd84098059b4600b36a802cda9ff659e7f2efc1cbe8617f6a321d59ed5802ec75ff659e7fe6fd9ff659e7fe6fd9edfdb598ecd81ffd0fa800498a00318e800c63a00318e9c4858a0f42ad8036f59aa25718421b8606f58dccd0ed5ef481d767f996539b4182117860475dc8122a8a347e5d9726e05fef5ca7eb75c6011c3689a7c66011c36 else
    0x80b93620938be9a798720938be79c8165fe267689c0b560d7499801d3f1f460e57f78ea9f9ca567fde3ca0cf40d8fe828600d99a7fbc78600fc997ff53a609d4817d0bb11f8f1fc805796a00a5ca6a8786600e3d98031ada00e3d87ef51c1d43a7080316b9ff78f27ffecc9fff660800a989e80b88800a989fbd9607fed285fce18c8067e21fe26768033f19fe26767f311720199ca801c7ba0199ca7ffd11a01b3315d2e5e600d99a8fbe4e1fd51987ffecca23d9697ffecc9ff2fde7ffecc9ff2fde7ffa045ffedea81d0a45e15179774dfe5e962fc805796a00cfc6805796a1a07157f78ea9f14b998b0dd760118fa6d259d5fafe7980316b9fff44680316ba00cc498fe1cc5fa4f7581ac9460938be81b6e760938be8029729fe26768029729fe26767a84085f9ca567f78ea9e314d87f78eaa15903d7fde3c9ed81847d89d3600d99a7fde3ca00d99a7fd6c52000622805daf6014b91805796a00a5ca8031ada0071ee8031ada0071ee7fbc785ff78f280316b9ff78f28062d65ff78f27ffecc5fff6618015305fff6608040fe1fffb3284dc0e5ffd4327fa5f05fc0e597bcb5b1fe267694325a60199ca801c7ba0199ca7ffd11a00d99a7ffd11a00d99a7ffd11a00d99a)) else
    (if k < 12 then
    (if k < 11 then
    0x8dfd1c60130ea7f9e505ec4a598055499f9c3a9802fc45fec2067fc6859e357c57dfd1f600b36a834e755da30947f3875a0155268a839663629207fb0819fcee3e7e6ff01fcee3e7f37f89ff3ca27157a65ff3ca2804c3a9e63b2d802cdaa00b36a7fd9679ff9bf67fd967a208a1c7ff43ea12a76d98e1c56001262859d1f5c4f59d7fb2ce5ff9bf67d92de60012627ff43e9d8d6c58018c6600318e800c636156329829a54a03a9aa71d4b620d14167f63fc9fa3bb89c12f260a9f357941fea0e4ae580000021bed618efc38a30202c8000001eefd8180c3f65fc5f6d8101f81febcfd7f8c1e5ffba7a7fc60f9fadd717f7ae45fadd7180470d9fc354880470da00370a87819b6003709800dc29f2a8027e659b9f28e7a7974ef5fa7f06762c81601d59a7f6e14a02521a7db77420253227ed2279f8dd487c17f05eed3619b969460926aa8591746472e147f1e2261a37dc7fc649a1c8ded80ca30a0163b58147685f3bd42813780a02e64a82530a5f3013a82a20f6022a3e81ba72201575180acb1a03ccf9838ff464514f57e918b1d7c1757d94356048ec17bace5202bcb18f96c720118fa7f78eaa0118fa804b3362cec1080316b9ea3e308062d66229edc7f68725f68e40 else
    0x8ec0c925c6c4181337da9fc1787d304660991508038e3a033066805c651f1cef07d3777609b6a182e7b06031601815cf41e55e8581b8d960235d67c5562a0e0f897f596e602b2c6cdd2e21fcdfe27fcf28a0261d180000020130ea8b6d565dc1e1d8055499fec2068000001fd8409802cdaa0166d1802cdaa3056b08055499a35a257fc6859fec2067f3b8f9fcdfe27f3b8f9fcdfe27fcf289df19717fcf28a0130ea762062600b36a802cda9ff659e81bc6960545d97af341203d9397fe6015ff659e7fe6fd9ff659e7fe6fd9ffa1f17745781ffd0fa800498a354da0800c63a00318e7a1835a26cb087a46719dcb7a1773c485df3c4aa7139961475b5767f9961688818b0509601572d8bfcefa574dae9c3a2e5ff3cf28061fba12f20c7fc60fa015d617fc60f9fd6eba7f7ae45fd6eba80470da02cc99801a38614febd80120c600370a8009065f658be7fc38660ea56e70bf32600252e70e310a0a3fb27e491b2049d1a7102729fe98c88cc8e96022d6676516aa04cdf68b4868a0926aa824288a001aa67e9ae59f22c368213869ffd89d7dfc66a06a01e7c44b8604e9517dcd63a0631de801aa1604092678a44e5fd7b0984c620a03a7197e771e5fcdfe2e7454d60cfd20) else
    (if k < 13 then
    0x81149f5fe6bd47fcf3ca0187ee7fdd3c1ff183e7fee9e9ff183e7f7ae45fd6eba81268e5ffde6280470da00370a80552a6003709800dc29de395a71cc555f8498665d1ce1ce8c4d41dd351fa74f59a6088a09cf81d5cb291f595919f0e7e60ffbdd76516a9faf6197b7faa9f096da83c6826033e447b50a89f028967554ab5f3865d84bb0a604037e7c564d5def43592420b5f1558a7bc6ed1ffafdd767e7f5b4bb4853961d56709752a39c760130ea7f9e5060d9ed47f3875a170ea968378b1fe342989e4982028099802cda9e0756080554996602716f75bf6100e197fc6859fec20657f7ba1fcdfe27f9e5060130ea7fcf28a0261d1802cdaa0166d18059b46730f1c78540c1a5ba4c8cd7da5ffd0fa800498a10702d7f4bba1bca2347fe6fd9ffd0fa8004989ffd0fa800498a017ce18d6c2e6017ce177cf1262b2d068382ce9d922928b75f2a07f18296608d5f701f27bcedc5eb0b9a7c3a0e9ffc7de9083b762ff3be8efc38a163a4c5beae21dfd8317b74c45ff74f17fc60f9ffba7a7f8c1e1fdeb917f5baea0238687ff798a14dfd4801b846005539801b846006e109600ce219cbe26b44221d75e1586ad1fa19d5a67f6134606039c7567e89e66a6d821c8fa543b1c else
    0x8012eba033c898012eba0602b978c6205e6c4297ff1705ffe2e27ee5022ecf3757eaa601f758a97da2705f3242e7dba8ba5fffce7e3a379f796467e3a379fa87217de5919fa87217e300c21523097dd86c5f710597f0f075fcc2567dce6c5fe0b358a50c2a5549819f7b2862a9fa67dde065fc19727deaaf5d6082d7f08a7a16b9b57f08a79fa48f97f26dc9fc9b727db4165fc9b727dc23a9f0d1167c33899f0e2b683eead9fafe3c80c2875ea30cd80c2875e441e177a3985df8cc17c2bf19f0a4367c26e19f09b867c26e19f09b8678cf3060814c0801447a000e117decca5fbd9967fe7e59fbd9967fcfca5fbd996806791a033c898025d66033c898012eba019e467ff8b89e7b9317ff8b89ffe2e28591105f686707de6ed9f83c817a9228663c5ce97fff39f3242e9971cc5f3242e7e3a379f521307ea1c85f8e8007de5919f801197dcb5e9f72d7a7de2b45f72d7a8447b922a81e19132665fb8e6d7ef9b39fe27cd7ef9b3a17d7a87ef9b39fda39d7ef9b39b9ff457ef98c5fbd3dd7f08a79fc19727f08a79fc19727ef98c5fc19727f26dc9fc9b727f26dc9fc9b727f26fda0d596286fde15ff46ba81cfea9d521fc4bf2d721b1bb27e96806400fec8acba25ffc7de)))) else
    (if k < 21 then
    (if k < 17 then
    (if k < 15 then
    0x9650ec60572018012eba033c898012eba019e45797a105fe57497ff1705ffe2e2993b269f7f9da7de6ed9ac2dc198f1739f3242e94e25b5f79646885b285c973457de5919f1e8997dc416654cba17a480a5f72d7a7ee9f29fcc2567eff7c9fbf6ba66315062a9fa67f08a79e2a5417ef98c5fe09547ef98c60735fd7ef98c5fc19727f26dc9fc9b727f26dc9fc9b727dc23a9f0d1167c33899d3e7fd83eead9f6807e83eead9e441e1997b105e441e17c2bf19f0a4367921f01d22f25790c205f09b868c86eb5b74f9180288e5defda48018ac1fbd9967fe7e59fbd996806791a033c888012eba019e468012eba00f7b47ff1706008c6179c7981eb6518993b269f7f9da7de6ed9f758a97febba66365617cc90b9f8e8de7de5919fa87217ea1c85f796467e3a37a5dbb487dc4165f710597dcb5e9faf08d7f3095a1a58d17d1966629430a8ae1025e195ed8aa7e99ddee587f065c9fc229e78ba4865139a87cb8495fc229e7f065c5fc9b727f679e5fc9b727f26dc9f708ea7c34459f0ce2679931261253e57da01fa0fbab67910785e441e17810ae5f0afc67c17ab5e6ef69790c205e481d97c26e1a00c662802bd0a00511e7f52845e6e6257fcfca5fbd996806791a00f8bd else
    (if k < 16 then
    0x7fba061ff452e7febefa1071057feb239ff24527fe77b9f8c7da8009885d51c797ffedaa3de45481c67ba0039527e6bbc648ca887fd519607268985cf101ffa64a78f5965c64bc580e81860761e27ff72e5f0ad318781d0202764a7fdee05e9c96980c8e7a01208a83f89b5fe5f817e12dfa2beb2d801ca82101eb18000349ffbd367bf2bc9ff452e81d878a1fd0197fba061f1da397feb239ff24527fe77ba007a0280039064963e57ffedaa01a7a97fd9f29fee8617ffadf600395280a7f65fab1c57f9f385ffa64a8074b41ffafbe8021946008ce17fe6815fe9959803ef6602764a7f04cf5f93a1e80ff9ca005f26801f51a036e497c6c1a600e44280e084a08966a7ff8b15fdb021801a165ffb97681bbe89fc05a07e15a61f08ea97fe54c2065b3980756c601cabe7f9dec6665da980a745608f4c982e417204c0917ff900605ddc97fae566466d757fd0c4601b4d17fe8689f5ac657fe868a0000ea8000001ffacde8001859ffac8e96bdda5ffac8e803bf61ff58e98000001f4b6d880241e1f13f467da6ae9f0ce26792fb85f0b6da8561169e441e198ab3d5e441e17c2bf19f0a436790c205b586a5790c205f09b86803198a00af42801447a01ad997fe7e59fbd996 else
    0x8fc23c5f040fa68b9f22066eee7f128663787e17e2b9a9c851d085be131b7aa5d6c9c4e5e334917d324960c67129f0a3b203e59e7e219ba0b99328345b3a07dfce80a96c9faee0a8007139f864a675a5cd5ff9bf68055499d6d1d48055499ff9bf67f5baea0ebf087c6b7160071ee81d7ed60071ee802bd09da253c802bd0a006352849c5e62a5e207f899da2494807436ed9c8f4c926714658c80447f3634a05cdea6decd81f7eac679cc6c602b706801b7c2000000842f14a0d8c9a892582628a8b27239626312a01763b2c9c24c5c69d56961a0a9a89d40a602ead4862e8fa098d16810c32a02a2397bcf1d619fbe2880ed9605726e861859628345481a2bea0505f58187979efd1a67c103ea09e8da7fe49f5f604e0819e49601f66980c8d3a3410298001aa5cd4e618001c5a637c898001c5a01244a8000209ffcb367fea829ffbd367fe9929ffbd367fe9929ffb9767feb379ff24527fe77bac9e2bd80a870a000356781b1e5ff88a183871820fe26d7bb02a5f8bdbe7fe8629ffaa0a87b8b260024be7caebc1efcaf27f267e606efa28001859ffcfde7fede8a039a6d80c8e7a01208a7fa6785fbfdd5801ca825e6b017fff689f2c6c98000349ffbd3680092f9ff87f9)) else
    (if k < 19 then
    (if k < 18 then
    0x7ed9f69ffad5e7ec2809ff4f8682c7a79735049811a32a69d07581eab460cd3be6d4be36061dea7aaff163a1add9ac75d60b993280616b9f8b2067fbf129f6f8657dacf11ff9bf68055499ff9bf67f5baea1ff6317f5baea0071ee7f5bae9fe60d987e7ae601b2b18057a05d4204582ef911dbf2a57fe2721f71b096b43365f804f27dedf99f256627e9be9a0e28017dd51b9d1eaa17cb423612a6907d4b8d61b5a098363269f1a5468018979f1716a7e76425b3aaaa7d286b59a01b17f6342a43a7dc7bf1a79ed2c8281675d5a035c07d20259c386797bb1651eeabc295f5325fa10be7bf4699f7b32c80f1679fff8508266565b7cdc68229cfa01f16a75228356ab34182bd7ca0000008000001db52407d96b760000008345b3a03ac767eb6339ff8ade8000001ea22517dc0095fcdfe280efcaa030fd984625f20187ee7c181860187ed8015d02015e817f3f0f600af4280d64aa03592a802972a014b915ebcb35dfbf167b150f9f983d6775d339ffe7f2780f3b9ecd216838cb75fcf97985dd372067f088ef3e16217d1d8567795ec91fd7057771e2a2ad6d86639e115117db7af5feab926d120a5b400de7a6d6e9dce3b97b5a189f3952681ebf05fc92e27bb87e9fa10be else
    0x877ca0607ba215d44271fff4467ffecc5f6e5797abb2b603ce657f191d5ff659e7fcf3c63a5c497fcf3ca0500597fb1451ff87ca81efac5ff9f96822ff25f4027093a032222b6557f79565f59f457a33a15f9bfc17fcdfa60187ee801c7ba0187ed7c50e65cbe5058072325f7b329768c355f7b3298039199f9ca566be9541fbe301803666a22a36d7a388468ba9b183209161ecda180324e1ffba7a8017ad9ee68d182c750208f8f87bd075209b6857ff0e59ff78f27fde3ca00e3c17ffecc9f8911d7724e7202f279800498a033d558000eb9f212b98000eb6019e467fee9ba019e4682f65f6019e46817ae860259247fee9ba00d99981e99d1ff2fde80c7795ee05327b7f9c9cb36a585eff75f053e270fae75dfd739884f235eabfc575cae95f8866e81bb17a0bf2da80b2b1a0babfd7f37f89fcdfe281df9462786d081df9460187eebc89ef63d6c208015d05ccd608802ba0600af4280d64aa03592a802972991f2d8765fb59e9034a7af179a58f89d7a74335d9fcae7a9a225e981228bfd7862698b19d0e38610bc527be352a0431527bbd699d91acd7fef87601547a705865a0ffac58c54e660a565c6a5b855f66a347f3ca35ff3bca86e8989eeabc27bb87ea061e5e) else
    (if k < 20 then
    0x80470d9fffebe8955805fffebe8067919fffebe86248a1fffebe8067919fff446814fc61fffb327abcdb604de38992b495ff659ea2f7cd22476f99e9faa21bccb17fe7e59ca84d97fe1f2a20461c810aa05fde3aa8b40e260826dd7e6ff05ff37e97f37f89ff9bf685e16322cf7fc842fb95f39d957decca600e4667ef665a00e4667ff875200e4657e7295a2570c8806ccc5d6a7057ff43e9e97c6d7ff43e9b159d97e9fee1ea781c8376cc5ffc39682fbed6156b3d7ff0e5a004bae832ba25ff78f27ec57c5ebce55804c3aa001262804c3aa099f757fc60f9f4ed20780e0c60003ae74b55a627edb180a6355ffba6e8b57365ffba6e806791a030a188036669de518c7fcbf79fce1d67f38759fb55a67fbd729fb55a67fbd729c18bc47fe7e5a11bf718004599ff9f9680463ea0d3e857a956a600c5ae6dbc565e914b580efca9fadd7180efca9fd6eba7fd83c5f7b3297fec1e9f794fd7fec1e9f7b3297f78ea9fde3aa7a054a5ff78f28282cb5fbf2e57f801b9ffde627f801b9ffde628012eba0079cc78dd542004bae8687f5602261d80316b9f8438d800a98a002a627fb0819f47d917f695ca011c367f695ca1eb24d7fffafa019e4680291b2019e467fffafa019e46 else
    0x7e86b75ff9f9671bf6c5fc6de180463ea04adad80316ba00cc3d805549a03bf2a767db820efca1700f021ff60f17decca1ffb0797a5ca85ff60f17d80181fa49197f78ea9d4c1817a98151ff1a167f801b9f43df98338305d799ed8012eba24696d86a5c260552bd82c7e267327a17b39ee600c5ae800a985ef80317fb0819fda5727b922d18a860180470d9fffebe8067919fffebe8067911fffebe802c1960cfded8067919fff4467ffd119fffb327ffecc9b4bc017fd9679ff3cf28046af9ff3cf28046af9fa1add7fe1f29f149b97fe7e59ff87ca7f78ea9fde3aa8068bf5fff4467f37f89dc94e98061fba0071ee8061fba0071ee684d025fed2f17ef665a00e4667decca5fed2f17db5841bcab51803666a00d99a77beed5ffd0fa7fee9ea005eb66c2c3e6005eb67ff0e5a044d3c7ff0e59ffc39577a94263229c17fde3c9ff78f275fe876283141804c3aa0012627fc60fa0003ae7fc60f9de4cdc8067919ffba6e79f63161bf4558067919ffba6e8067919ffba6c7f7388200d99a7eec3a1fba0258055499f1e5b980efca9d4dbd580efca9fd6eba7fec1e5fbd9967fd83c5fbd9967fec1ea03bfa98fc0b65ff78f27fbc78569739185df105fda57280470d9e5eb41))) else
    (if k < 25 then
    (if k < 23 then
    (if k < 22 then
    0x69c018200cfc67f3e60200e3d96be24a1fce1d675e5356661d21800b7d6011abe5f5437202357996709a6011abe8031989ff48c68031989ff48c680d64aa03592a8033f1a00cfc68055499e1554480aa925ff9bf68055495ff9bf691a79760071ee7f5baea0451f982910620071ee802bd09eb9f59802bd0a006352851e1b61271787f899da1dfb417ff43e9c4879089bfbe5ff65857fc6859ffd0fa802f5a6005eb67ff7989fca39995e08e20216198014479ff9eea7f71f71ff9eea8052e45ff6ef9801c7b9fdbbb07e962c60012627fb081a00126283a26860024c17fb0819fde62589e05960003ad80c7335f5ff1886edf360003ae80470da0000008001c29ff97b68001c29ff97b67d5a8a1ecb240809f325fff3357fb0815f8411180470d9fda57280470d9fffebe8067919fffebe8067919fffebe7a37241fffebe8067919fff4467f10a31fffb327fcf289cee0d576f625205c63575bcbb6005eb698a3546004bae7ff0e59ffc3968012eb9f1912d7c46ac5fffb327ffecca108b5186873e5ff183e7b53940b86a2d7f55d46019e467fee9ba019e467fee9ba25560183f9ad2019e467fee9ba00d99a7fcbf79ff2fde7d025f5fb55a67fbd729fb55a67fbd72a0f827d else
    0x801c7ba0071ee7fd967a4f6a417fd967a011abe7a071760235798000002011abe7b33995fe91898000001ff48c680d64aa03592a8033f1a019f8980aa925ff9bf68055499ff9bf67f5baea0071ee7f5baea0204597f5baea00e3d97b7fa9600c6a1797e88200c6a1849c5e1c87b956eeaec1fc4ce97253465ff1a157ff43ea232f858017ad9ffde628055305f6e5618096eb60278707ff80261e12b17fe7baa00a5ca802972a0071ee802a665fec20680a56658fdecd800498a02a4f98000eba0238698000eba011c367d857b607c3758000eba00070a7f2396600070a7fe5ed9fc12a97f899da0237208f390a5fcee3e7f3b8f5fcee3e7fcf3ca5ea2a87d96f45e5a6818005b8647969c71caff1f94fa1803198a057fee815ffba015e5a7e91e06ae11f579fa305fcdfe281df9420187ee80efcaa1be1e180000020000009994ec1e758a1800000200af4280d64aa03592a802972a0000007e362c5ff3ca27fcf289ff3ca27fee9e9ffba7a7f801b9ffba7a84eb2a5ffa70d80145661a70288014565f9f8817fe522602bcb17f5e881ff8525804c3aa0261d180987460130ea89056c5ff183e7f695c9ff183e7f695c9f73e617ed2b85fed2a9800f4fa00070a801e9e600070a) else
    (if k < 24 then
    0x710c6023743bd7926e85f3dc2e7cf70b9f3dc2e729d212009b227bfdba20894fd8026c8a052a517d28785ffd4297949e85ffbb317fedbb1ff5a607ffa85a09331c7fc4d9a015e81802bd0a030051802bd0a00070a8001c2a00070a8001c2a009b228030606009b229608d01feb40db3d3046073d707f11255f1d0857f668d5fc9ec07ffa859fe378c7fc4d99f81c017fe961600af42802bd0a00070a8001c2a00070a8001c2a008ce67ffce5a008ce67ffce5a008ce67ffce5a008ce67f118c5ffe0667ff6479ffe0667ea3871ffe0667f1e651e680717fec8e5ff1366802ed29fd25a47d97091fd25a58018d49fb8e6d7fe5ed9ff97b67fe5ed9fcee3e7f3b8f9ff3cf28000001e2d2e180000020000008000001e62281800000200c662815ffba057fee805796a0000007f37f89fcdfe2cf399d20187ee9a1fb56030fd88f656760187ee8015d06015e8099aabc600af4280d64aa03592a802972a014b907fcf289ff3ca28003125ffba7a2f26dc627a2f97ced0060158bd80afba5e352c1806bf6600511e805796a015e5a8031ada01532981c3ee60130ea7f695c9fe30794c86dd65424fd9af2895fe30787cbf825ff183e800f4fa00070a800f4fa00070a8033f1a00cfc6 else
    0x8061fba0454458061fb9fe30797fc60f9f8d7657d95e91ad3cc98336d167f17e19c0de19908f017d99de9f836f279e06c1f6339680ffeb5f633967cf07b9f3c1ee7fb3bc9ec04557ddbdaa0b8de87cfd665f76f6a7fa145a0064427fa1459fc7db18005129fe7fb878352c60306a57ffa85a02fe517ffa859fc113d7a20381fde85c7eccdf5ec649c7631bf60003ae8000eba0003ae801e6e5f361c67cd8719e3ca117ce70b9e5e68879eb4a200000080000020000008000001fecbb57aa56d1eb41a57ad0695e495c1797ae41e59f008000001fd0a3976fe7f5fd1ba97fd039a1166258060ee9f99ab67d2df61f8f83181c148600c5d983e3d56026d91803198a01d6398031989e03819801447a00a2397f57bc57da2ad988c285e921ed7fd0399e422017e66ad9f93a688060ee9ddf4c97f01b65f810717f4b3b64662fd997f1c600c6628031989c59f3d7e25f6200511e7ab62e600734e7f51675fd459d79f2d25ed08457ffb44a037e2d7ff6236036fed7f0e492033edd7ffb449fc4b797fc4d99a740147fd2319ff48c67fd231a19cdf17fe7ba9ff9eea7fe7baa834e7d80e4c361ed7097ccf249ea3169841d145f3c1527cf0549e92cbc8000001def8788000001b731fd)) else
    (if k < 27 then
    (if k < 26 then
    0x8a69fe5f78905a5bd54255e3399ee2ac5fb57cc89230620136d28323795c377b17fdc77a01e3be7b619260d02417ffe9e60307717ffe9e5fe67ed7de6ab5ff3cf276c65c5ff3cf27774f35fdc32c7fee9e9fcecd57c7177665f7767d6ce29ded2bc7d6ce29f63f0e7d839861d871d8007de5daf0598688775e802b97bb7d95f6319282cbba1f631927ad5e05fffded6ffb30655102174c4e15fe7b5d800512a0022627ffa85a16bfed7ffa85a8e98747ad068193a2e88046af9e6e91d8017ada0353b98017ad9c973d48260a264551417de452201c12e7f428a5ff40e67dc5801ff40e6801cd39fcdfe285254c5fcdfe2804c3a9f5b4a8804c3aa0539ba800012a6dd8d18000129ff71de7fa145a64aae87fa145a008ce6805043a008ce68055499ddd2807d681b1fd84097d60ba5f671018000129f4f6c8800012a074521803d0e9fb4fa0803d0e9f86559804d905fff3968026c89f707b97fe6fd9ff9bf67fe6fda0012628004989cb3199a11d8960761d29d0f9a601b1c280a5afa01b1c2819d50615807c892048683454582610a206f58e82a7cd6047c817f6407200dbd67edd206091e6c83e8545d461a985c2b55fd7b54800512a0183ba7ffb445ff4f407ffb44a030fd9 else
    0x8055499fec2067fb0819fec206800012a03d239800012a01871a803d0e9f0c2ed81b6bf60064428026c89fff3968026c89fff3967fe6fda3c9e8d91f6d16001262800498a743e6a87559b6743e6a8a0a2e60296be85a8d4635a8c57f3447a06618181bd63606f58e8036f59d9fe657aaa78600dbd664bfcd601c12e803d0ea0365187ffaf7a0365198060ee9ffed12810f6c5ffed118061fba0187ee7fc65a1fc78617ff4b65ff183e803484a7037867d71439f7476e7627595f6677a7c2f331f6677a7d8ce59f60e627d8ce5a6cb20695e4705f00f247ddbdaa06c91d78ebea5fe85168080a15fe85168088bd600144a822526600144a80333b9da6e417ff6479ffea1680b49e60071ee801c7ba0003ae8000eba035e787f5a4d64e2191814e6e9ff71de7ca7de5ff71de7ff0b69ff40e699caae5ff40e67f3b8f9fcee3e7f3b8f9ff3ca27fcf289ff3ca2809d3aa04e9d17fb826201c12e810adb9e40ca581fa275ff9da28050439fce1d67f38759f453017dc8486026a497fc6859ec70597ea1ec1fe72b2803d0e9fe72b27f1be420011b28026c89ea1fb18026c89ff659e7e56a41f45db87ff43ea73b1517ff43ea0761d281807e60b3858950e8f60c3a117f3447a2e78c9) else
    (if k < 28 then
    0x7857886030fd9801c7ba0187ee7d93d12447c19795e1c1de45b57b48121e3b77c8039199f9ca567e729520164108036669f785957fe87c5fde1b97fe87c5ffba798017ad9ffba7a8017ad9ff87297ff0e5a00975980b6b81fbcad47ff0e59ff78f27fde3ca0d27ed7ffecc9ddbd257e2baf60bd499800498a1d4c7d8001d65ff183d8000eba019e467fee9ba019e467f37832019e467fee9ba019e457fee9ba00d99a80289a1ff2fde7f59a65e41c2d7bad541e32599810adb9e325987ff0b69e2c0a97ff0b69ff40e67f3b8f9fcee3e7fcf289e371f17fcf28a655a9d997b345b077e9798a941d8c675781db460023618026c8a0011b27a0bff5ff659e70bf525e3e8547ff43e9e7984dab18b95ff71de8078ef9f673d18078ef9fffd3e8060eea0130b98060ee9ff3cf27fcf3c9ffba7a7fee9e9ffba7a7fee9e9ead4397d544c5e561817b68ed5fe7b5e7eeb0860022627baeb620022627ffa85a011abe8046afa005eb58017ad9fe0f088017ada5fb3056fb72d5e4427097c2246068c756c296e5e24bd9801cd39ff40e67b6ca35fcdfe27781891cd0319804c3a9c68f55814e6ea00004a814e6ea00004a7fdc779fe85167a45211fe8516802339a0566848023399d114f8 else
    0x7fe1f29fde3aa8c116b245f97d7ffd119fcdfe27b10c660187ee801c7ba0187ee801c7b9fbd994803919a6af1018395ab602525c7a97645f9ca548cd140600d99a8036665fe79417ff43e9ffba7a8017ad9f25d3d8017ad9ffc3969ca49e5dbb0c87ff0e59ec6c117ece5b5d3ea697fde3c9eb7769800a2660130ea8004985ff183e8000eb9ff183e8001d62019e467fee9ba019e467fee9ba019e467f186b6019e467fee9ba0221418036669ff53f57dc4525fce1d67f38759fb55a67fbd729fb55a67fbd729ff3f2976c4c81ff9f968004599ff9f9680463ea0118fa8062d6600c5ae72ed60601552680efca9f8c4fd80efca9fd6eba7fec1e9fbd9968660b31fa05857fec1e9db6aa57f78ea9fde3aa7fbc785ff78f284776e5fe34297f801b9ffde627f801b9ffde62802a982004bae8005265e780748005265d5292980275b6018b59800a98a0106197fb0819efa1cd7f695ca011c367f695ca0471e97fffafa019e467fffafa019e467fffaf6019e467fff5e6019e456e09681fff4467ff0005fff6616b0d9059b50b17e771e5ff659e7fcf3c9f843207fcf3ca17c0c981762b5e741e07fe1f29ff9f967cc14a603c2807835422462db58596555f9bfc17fcdfa649304d))))) else
    (if k < 43 then
    (if k < 36 then
    (if k < 32 then
    (if k < 30 then
    0x7382825e1d85160db7e5ff659ec912bd67ab2a87f9e7861eb71d7fe1f29ff9f96805e761ff3f297d249e5fde3aa972d0c61ed67572ee2d5e12af17f37f89ff9bf680c3f65ecb3a8741b546014f257ef665a00e4666f6ded600e4667ef6659ddb2397e7295a031a007d26cc5fe79417ff43e9cd85d97ff43e9c3b7e9802f5a5ff74f1802f5a5ffc3967ff0e5a0097599cce1e2004bae7ff0e59ff78f28a7df45fff661804c3aa001262804c3a9efc0617fc60fa034b398aaa0360003ae718e741e70d248ff6c51ffba6e80cf221ffba6e8067919c7847d803666a23c6807fd85a5f9c3a87ed5699fef5ca7ed5699fef5ca7fe7e59f7abcd95186265e7b2d7abf62605a399808c7c200c5ae80316ba01552680efca9fadd709d67a25fadd7081a9811d1b18c7fd83c5f7b3288638ef5f7b32879d41f5fde3aa8cdc0f1fef1e07fc6859fe006e89c1fc5f6de49807d4a6004bae8025d65f7af456e86fb60324717fb1f45e08e8180316ba002a628030b45fec2067f695ca0238687d8a146011c367fffafa019e467fffafa02f1717fffafa019e467fffaf6019e467ffd119fff4467ffecc9fffb32772b405ff659e7fcf3ca011abe7fcf3ca011abe7accd265522607fe1f29ff9f96 else
    (if k < 31 then
    0x7c3a0ea2489d4793fda200c215807a1c5e92065803d0e9faa635800512a01e3be800a245ffe0667de7481ffe0667f5bae9fd6eba7f5bae9fadd7180470da310fdd808e1a6011c367bf3b5237f4f999bb505e9e8897d49481f5340a81cdb29e17a54809290218771a76a553644d1f98127469f945b584b6b95fad781808b599fce8847db307a01beb6806226a0164b57e16d4a02276081338f6066f157e51e09fe28d8810a47a04be2d7c09bc6031601813a545fcece07caa7760235d6810249a0c996d7fb081a3581a980470d9fda57280470d9fffebe8067919fffebe659e5c5fffebe8067919fffebe8067919fff4469fd3a65fffb327fcf289ffa1f17fee9ea005eb57803466005eb678be465ffc3968012eb9ffc3968575ba5ff87297fbc785fffb327ffecc5c409e582b8fc5ff183e7b328a6bd2bf98000eba019e467fee9ba033c896b44546019e467fee9ba019e467fee9ba00d99a7ec0a45ff2fde805549a050c1880efcaa03c54980efca9fd6eba7fd83c5fbd99681959f5eed4497fec1e9f537307f4b881ff78f27fde3c9fd84097bee975fda57280470d60f25f580470d9fffebe80cf225fffebea2bcb85fffebe8067919fffebe8067919fff44681a38f5fffb32 else
    0x804d90548d2f57fd967a5989e97ff43e9ffd0fa7ff43ea15f49e81807e5c808686975875eba8457cfb68a2e78c988ef6669daf0196608d69c4e659ee2ac6007d897ac2e69f87c68800f2a6137d1d80704b9ff60567ffaf71ff60567ffaf79ffbb328009f25db769d3841a667680658a2e465fdeb917ff7989ffde627fef305fcb4f97abc5a5fe7ad27e51ada2c8a5184a0ab5c9ec487e23d822338497e8bf44f77a8d8a149663e8459809486adfd091821c8fa2789ec7f35d55ff480d90f4685e16f0d77d28b1ef7e418075569edf1767fb17ba193f35810a47a7b77f473f8f9200fe8480b9929fc7c31844b116006a85808a8fa0539ba8000129c1f3b98000129ff71de7fa1459fee3b97fa145a008ce6805043a008ce6811592201552689adad25100257f6102619a8857a9a4620274ea844b1360b3d0580704b9fd0a297fd0395eb6e757fd039a00734e7f37f85fcdfe27f37f8a5c5f19804c3aa0130ea800012a0187188000129f457a5803d0e9fdc1f8803d0ea051fc97dc2475fff396804d905ffe7297fe6fd9ff9bf67fe6fda001262800498a0024c19d6bc75fea02a8102106145a3a7e7545a000000863e1fa1807b18000001aaab617dc07ca1500c585708c684c08d)) else
    (if k < 34 then
    (if k < 33 then
    0x82f7f85fec2067fb0819547bfd4a20625a6ef156bc29d5bb2cb57f428a5fe81c9801cd39ff40e68039a65fcdfe293f96b60130ea80987460261d18000129e15e51800012a01871a803d0e9e8214d68c99d60064428026c89fff3968026c89fff3967fe6fd9f731688004989dd3aa1800498b3d6f118da4c2614518e899dbea11298681ee6f6433b897cfb68a18f87e77cf12a08cbcd86c6ec9df5de1767f995e507fa7fdc77a00f43a7fdc77a00f43a8a34e3600144a80f1de600144a7ff8199ffbb327ff8199fd6eba7eb75c6023869849cea6011c3680470dba95c457caf92a19adaa84cf585f0e8f688548d5dfbb329e3e89a54bca96f042a60a3fb27f6e14a3f66b094aa4c60810657ed2279f42c0a7fdaeb60178da8630135f5bb3e803e02603080e80da759b640a086055e9fec5ee81f424606a01e813780a04037e7cd4e720631de818f0d20274ea809d3a98349a480704ba042b6e80e09660282197fe768a01410e7f38759f9c3a97e70ea5fe34297b19501ff1a1682c4b260539ba7fdc77a0000007fdc779ffc2da75522460000007fd0398bb97cd7f3b8f9fcee3e7fcf289ff3ca27fcf289e9d15c838a245fe72b2803d0ea0000007a468860011b28026c8a000000 else
    0x77e4515f0ff9e7c299da15845a83eeada0fbab680c2875f0a4367c290d9f0a2f17c290da1b06f98026c8a0183ba7ff50a5ff23f67fc8fda01a2627fc8fda01b4c07e8f325fbd9967ef6659fbd9967ef665a019e4580257a6019e448067919947c799930569f8ce527dc5485f66e8e7e3b3e9f66e8e7d9ba39f8ecf97df2ba5f3242e7cc90ba5fffce7cc90b9f8e7987e3a379fa84997ea1c85fcd2527f14a7a03f8cd7f0e085faa6ed7f62ff5faa6ed7f64d51fd08bd7e09cb5fb82fa7f3d60a2a9fa68aa7e9a2a9fa6716b121fc19727f065c5fdb7b47f065c9e01d859d10f95bafb89810adb9e218497ff0b69fe81c97ff0b6a0341697f3b8f9fcee3e7f9e505ff3ca27fcf28a17c06d81ead81fe72b25b26ec5fce5617dac6520023618026c8a0011b2830ad81ff659e941dfc1ffd0fa71b32c5f79b7079c1731d68ed67849d39d7864d76402da8575fa77eecc9f8a59d81cdb29c38c42807566a68e3117567e89c409ca8094c89f344799534ed61f92ed7e5cae2014b467e1be6635c10a5e43495edf1767e51e09f7f19a7cef50a12ec2a808de05f7358e7cc04ea0539ba800012a0539ba8000129ff71de7fa1459fee3b97fa145a008ce680a0866008ce683c4e32015526) else
    (if k < 35 then
    0x78f2845f680ca7c28ad9e4dde57c299d9e446657811cf5f0ff9e7900c960fbab680e85d5dbf1257910785e4567979364e5ff40e5804d9060183ba7ffa859ff23f67fc8fd9fda4307f91fa601a2627fc8fd9fbd9967ef6659bd5875806791a033c8980cf225f68b7e9930569fbdd607b00e35f66e8e7e01c35f66e8e7d9ba39f8c3807d9ba3a04d4a87cc90b9fdab9079bccc5fa9bb97cdbc85fcd2527f118c5fc4c167f0e089f57d817f938f5fa48dd7f3d609f4c2c97f3d609fa48dd7f3d60a2b0b317f50da1fa9bac7dc3521d0fd047f065ca02e46d77cd0f9f0b95a793e2c5f0ff9e7c3fe7a0156867c3fe79f0b6da7da01f9f6807e7a8c335f0afc67c2bf19f0afc67c2bf1a01410e7e66ad9ffbb32806898a0344c1802d12601a261802d126035acd7fe7e59ff9f96809eec5ff3f298012eba004bae8012eba004bae7e22e99f0e54e7dc1729f8ecfa7b4d841fa092c7cd4b65f7fee17e3b3ea63c5ce99a87a5f6ea2e98d9585f796467de5919f796467de591a1eed5d7ff3bc9fc3f6a7f18019fb82fa7f18019faa6ed7f18019faa6ed7f18415fb82fa6fd1101d5dc20acef6c1fbe6ce7fb5e85fc229e7f08a79fbe6317c1a139f680ca7c28ad9f0c7d67c299d9e7f65d else
    0x7ea9bb1e943597d20d95fcf5827ee0be9fa460d7cae915e6d1647f065c9fc19727bb6415f88ba670671b5f705ca7e3b3e9f7a4be7ea3d65f8ecf976ca0e5f8ecfa7d7aac663c5ce7de5919f796467de591a317f398a564b6031c0d7f07f35fc61057727e45fc6105625f835fc60067ea9bb5fc60067ea9bb629430a7ef9b39fbe6317f08a79fc229c7f08a79c79ac98c0d4f5f0a2b676ac1c5f0a676710c845e446657c3fe7a3d66a585844c1bbc00d78e8b424f32e17910785c287957ce8726009b2280c1dc5ffea167fc8fd9ff23f68068989ff23f680d1305ff23f67aab771fbd99680cf22614cfbd7f50832033c8998d9c79f772b97e33949f734ae7d9ba39fa8f597d64a05f66e8e7d12d25f66e8e7cc90ba5fffce84dab71fa87217e3a379fa87217f3494a0f255d83855d5fc382290e6632009bd46f199a1fcf5827ea9bb1fcf5827ea9bb5ecd98d8ae1021f3b1ad7e774c5e6316c75cfa01fc19728050439f227497fed98601a262806898a005a26803a3c60056398068989e29af17fe7e5a004bae8012eba004bae8007a05fd78cd7ff3bc5fc162d7eb6915faa6ed7f18019f947c97f18415fa1bdc7f18019fb64558a50c29fbe6ce7f1f626bfb2517f08a79fc229e))) else
    (if k < 39 then
    (if k < 37 then
    0x82259aa0d298c7f7f50612ac108055746003fd6802ac25ffee5e7fdd03a000a727ff2a6a00060280a3136000e418017c99ffed308001c59ff92607fff689ffe1dc809c26600a3447ff8b19ffa1a28091895ffb7a28042505f24b9c7ffe5f9fc2b4e7e11d59ffca9a80cb679ffac769d1a4f202ff7081d321200fa898049129f8bdbe80fa702065814844b345ffa2c47f6c0860000ea8279695ff9dee8e0eeb6000c297ebfc66000602796d6960006027feb1da00062680c8d3a02a1c280c8e79fffb6a80c8e79fffb6a801f519ff5cac8000209ffa18a800034a0d90c98000349ff39a08000745fd08107ff3f79ffb7a27ebc665ffcef27dc7915fc61057ea9bb5fc6105a7dfc45fc61057e48331fc60067dde075fbe6ce7f08a79c507d17ec956201bedd7c1a139f680ca75629e5f0c7d67c299d9f0a6767c299d9ce6ab17c299da0fbab676fb6b5e441e17910785e441e17fd039a01364190293c5ffea167fc8fd9ff23f68068989ff23f68068989ff23f67decca6579e10806791a019e468067919f68b7e99b9f45f8ce527dcd2b9f66e8e7e3b3e9f66e8e7d9ba39f8ecfa7d9ba39ee3ce99640931f8e8de7e3a379f8e8de9fe8ff5f88c617478695fcdd857ea9bb5fcf582 else
    (if k < 38 then
    0x801c7b9f394a97e7295a00d99a841aa21ee4b4284f598a2784c687091f6096ada8000001e9034a7dedf99f983d681737a9e981227e40c11f9bc2581cbeb1d4b3e164efa85e7a95e7f3ad51f1f1c58030bc60b1cc58077b89e693a580c9c7a00406980f8df601547a7f63429feab928136ee5ff3bca7c5c165fc92e280a049200b3597fbf139fddfd17dad995eec6c17fd5045a33b996b13e25ddd8b58082501ff72e98dad83260545c81ad882000356804822a83ebf9804822a0199808092246462eb47efa9a23ec3087fd50460f716680125e5f88db677e5786003fd679d4205f936817e4e87a2173898001aa5f0363c7fe22820719ee83f89b5ff67ca7c5ede6159c657fcfdc5f9beb56fa60d20049797ff0ff9ff740eb0fb995ff5f797ffe5f9ff5918801e80a03a0cc7a64631ff88a280467020039528066249feed20803910a0001a17ee9665ff3bd8760b811f88db67fdd03a03a9be83b0f01ffee5e7f0ad3a0006027d0d87200131280ff9ca00225d8001c5a1c50398d0a905fcd7787e12df9ffb94680e0849ffa1a28207df5ffb7a27713871df95e17e236961e31198407729ff740e7e11d59f7f1207e31f6a2d989c78b3e420fe26d7560be224d8e97c57582003952 else
    0x82409b1e6909d8061fba0071ee8061fba0071ee8d8329600d99a803666a02c02c82086ca2561928afa6f659fd49876a489d97ed669de231ec543e6d46685d9fcae7dd51b9ecd21680adc19e13fd57ebcbe9f44c8e7a16a5a1148927fc488a0a48e184cb1ba19f7a16d7a17603271e7ea6e35f6da157c6f0b6098d167c7dbe5f480967ce549a3f3f397f01bd603ab167c49f25faed1a71cab05f1d9c28000002000000827c461ec575472436a1715c69784d33200000091c05260c258e80a008a0000007fec1e9fbd9967c49b31fbd996830f0d5fbd996805549a015526b9b6c21fd6eba96258a5f43e4575983f66b01b47fde3c9f52d517b8c4661577e27eb8dfa4fb60c868562a096ada7e013c9fcd8d27e1cae1df834482b4381f1d5e5783e955f77de2771db51e12c49725b745f8c6b0839752600dbb486ef205da4d1c877cf1a03c2ba784d6020430ca832cd11e362e881ebf06068afa7f03cda234ab97f05885fd54767fc9609f7f981820dbaa7740fc824e009edfe72811a32a01f16a800a8a1f04d2481877a9ddb1cc80f9679fd792e7ef81e9ff89ca7f7c459fbd9968039199fbd9968039199fbd9968072325fcdfe27fe6fd9fcdfe27fe6fda5b43917e1f2a20187ed)) else
    (if k < 41 then
    (if k < 40 then
    0x7ad8d91fdf56e87921e22acd898b04ec5febd3984ffb41ff12228316b1a047ce881a6662190dd87b4b209e9b5ba82d37e1f959bd7c4ac15f967957f2aa41fa7b4a946b2e5f1c1f297198b5f7f9816df3719a7cd4985eff7607aad171cd0d5f4c92570a26767e2c6d806baea0af5217ef665a00e466871e365e5d56c7ef665a00e4667aa7171ff9bf69f343c60345a880c3f6602b5457e72959f9ca567d0ffa1f07ae56bf3f121415b296afac62561917eb8dfa2784c677efc59db7ce07a74336074c31780f3b9f79ac97b2ea4617b7cc75ffbba17492e91f15e1fbacc4837e93a1daf7282c8bf60371e48019fc5fa44397845446093975a3a28260593a87738ee605726e7f3d229daa0a17ed2b39fc89227fd83c61fdbe07fec1e9f7b3289d3f785fbd996931f6c60155267b6c095fd6eba8817035fadd707f78ea9fef1e07fde3ca291e8c88edef9ce8c7d82c8bf63c952584cb1ba1bbe9587b6371b3aaaa862e8f9d7d2dc545e3b5ed686281eccd23a82b58150fa9c478708537f61f1c1f29b5f6b5f1d9c2820dba9ee053282c7a7a08a73e72cd525f053e28334efa0af5f28319c496ce01d7fa59f9f02aea7ef6659fe41857d5a1260e02d99c05ff600e4657f37f89ff9bf6 else
    0x7f5baea00e3d9824e2fa0938be8772811fe26767e62766097598801447a28479986e0515ff1a167ff43e9ffd0fa7741fd5e282998017ad9e985508017ada0ac5787ff798a005eb6802972a00a5ca8619e360071ee82f7515f5f08c72595e609808d7fb0815f1dd2d7fb081a00126285df106099f75830b10200126280470da19ff8d80470da23022d80470da0003ae8320b920003ad7f899d9fe2676806672a0199cab359414e31b098dba56688a6b17cfef15e85a9677a6665fca0957512741c16196a2b9f064ad49975f00d616f4b17e7151a0e3d1d98b26f961dc6d635962601ac01824a441ee4b42699f8a1d0dbb67be7515f25662775d339dbc3497bc7eaa67696d78640257ffab89e253562acd8971e21c623b7be845224a493aed80441f1b6198e8682a6a1d8f787bf1a79b400de867ef89d239398371285f4b35c83dc469fa7b4a831a515faed1a7fc9609f8ae6a7c086725b98057593b55e3d31980a8e060512ee7966aa60400857fec1e9fbd9967fec1e1fbd9967fec1e9fbd9968143062077e517f5baea03bf2a7f5bae9fde3aa7f2b7a1fd9e097fde3c9a9bbd08917a4a1415b282086ca1577e284f5989c228ec9b96441fa6fa67ff9fc9f7eac67affab9817c5c) else
    (if k < 42 then
    0x8014479ff9eea801447a17eca97ff43e9f71f057ea62d61311207e93812005eb692b2405ffde6280abf65c738498099a95e2b0ad801c7b9d50c3c7fe5eda2433f97f9df35b26cac8004989fec206773a126011c367746265c322058000eba011c36776be96011c368000eb9fe26767b637960199ca806672a0099d2803198a0099d280cf385a4594581655e1e8b0717ed5699ff3cf2a12c625fb55a67fcf3ca1825f980162e5ed140d805796a002ba2802bd0a002ba28057a05fcdfe27f37f8a010bf181df9420187ee80efcaa030fd880efcaa0187ed70fab25fbe0858052e4200a5ca800a2ba00511e800a2ba00511e7fcf289defbb57ae4376874a7c774bd15f883e8747b971d704a97f801b9ffba7a805796a015e5a8031ada00c6b6780cc95f5f3f4800f4f9f725ec908c8d20130ea804c3a9ffdc797f695c9049204778d4f1ff183e7ac3745f2ad607f695c9ed1b748033f1a674889801c7ba0071ee7e5333590a7497d57ed20728917d640f5ff659e7fd9679fce1d67fd9679fef5ca8046afa0d81cd7fbd729febc7d9e8dee20f48ad8f2ee561dca7175077c60063528057a0600c6a18055499dafb3080aa925ff9bf680aa925f6d2b15c0cc660071ee7f5bae9f2b9bc else
    0x7e7295600d99a85fe405ffc3967d29ec6004bae7ff0e5a004bae7e77885ff3ca27ff43e9ff3ca27ff43e9ffba798049fb6045e40802f5a5fef1e17ed25e5fffb3280f0d62598d917fdd36607d5a97fee9ba1a2c497fba6c6019e457eebd860130ea800498a0130ea8009301ff183e8000eb9ff183d832831201630c803666a00668980d57b60099d2803198a0099d27e53335eaf36d80ab225fb55a67fcf3ca7b70057ed5699ff3cf18e85475fc32897ce4f76015e5a800ae8a00af42800ae89f856e49555f16016a9080efcaa0187ee80efca98bf1cd80efcaa0187ee7c5c85640cd2c7de99b600a5ca800a2ba00511e800a2ba913f48780e7166510d86d42455fe006e7fee9e9d9b7247f801ba447f287c50b86252e607bef16600c6b687b38e5a5e1fd7bc7cd6062564804c3aa02856082e12d1ff183e7f695c9ff183e7f695c9ff183e7f695c9fe54057f0de75fcf8397f369b1ffc1718031989ff48c6803198a0ae1f5796c515fce1d672c0a65fef5ca8046afa0dee797fbd72a0738a573306766333cd7ff303600cfc6802bd0a006352802bd0a0063528055499e30b016a9de41f4010c68026660071ee7eb75c62ddbd57eb75c60071ee824e2fa0938be7f899d9fe2676)))) else
    (if k < 50 then
    (if k < 46 then
    (if k < 44 then
    0x7fe6fda81aa61804820218d2088038f65f9ca557e7295a729be88036665ee3cf17ff0e5a004bae7fbf066004bae7ff0e59ff3ca27fe87c6282e08801e8a5ffba7a80bd745fcc6f17fd7fc1fffb32800c8e604f2517ec7f26064c617f695460679117fee9ba0b8aa57fdd361fd3f418004981fa4c817f2f141f90de88000eba00d99a806ccc5ff53f47fcbf79ff9f9680045993187fc71345a5cb48c198a9ae1f9c3a83b89752ddbc20745025610c6759f9afa60231f080316b9f05eb9aca0801f7b3287fec1e9fbd9968000001fbd996805549a5553798bf42a1fd6eba9314122000000a16dba65833917fde3ca00000083d96d60793b0800293a004bae800293a004bae7fc6859ff1a167f00365fc38f07b09f2249e8d5927376600c5ae78b97e2025f697d2fa4611bd9084e75e5ee32107fffaf603aa687fffafa019e457feee21fec2067ed2b861364ac7f98386011c367ffd119e881397f5d8e1fffb327fe1f29ff9f967fc3e45f6e6cd7fe1f29fcee3e7fd9679fcee3e81b6e723cfe388046af9fe79e18046af9fde3aa7f78ea9fff4467ffd119fbd9968039199fbd9968039199fbd9968072325fcdfe27fe6fd9fcdfe27fe6fda0187ee7f6ecb5fc558c801c7b9ed1489 else
    (if k < 45 then
    0x8046afa605edd7ffd119fff44666e0735ff4cd17ef6659b66ec57de370600e4667f37f89ff9bf692695b1e2eefd8061fba0071ee8061fba0071ee72880a600d99a803666a0170217ade3b6004bae7ff0e5a0762f17fe1ca1ff3ca2719ba81ff3ca26859085ffba7a8017ad9ffba7a8017ada4159197ffecc9fffb328067919ffba6e8067919ff99998067919ff74d981b0c75ffba6e80987420024c0809874600126295ee9820003ae7fc60f9f62b318138d05ff2fde7fd85a614c3a48004599ff9f968004599ff9f967f3875a945a487f9a46600000080000022c478180463ea02e2848000001deecc17ef6659ffb07a7ef6659ffb07a7ef6659e208299840211fd6eba80efca9fd6eba7f78eaa3dd62d7fde3c9ff78f280c14f2004bae800293a004bae800293a004bae801b244dd07707ff7989fe006e7ff798a00c5ae807e5a215537c800a989f5cc6c80ac5e58d47708067919fc035580cf221fffebd7f342020ff7b09c72d12011c367f695ca33484480496e6003dc1800d3c61dfccc7fe1f29ff9f967fc3e460000007fc3e45fcee3e76326729ac845808d5e6137aa5808d5e5e17bc57f78ea9fff4467ffa225fbd9956d297f1fbd9968039199fbd996803919a028b8c else
    0x812ea81ffea167decca5f7b3297ebbec5f226618067916019e4680679160226387a24221cb9bd97f557d5e66fe18068981ff23f67fd039a62c9107e94825ffea167bbece5ac2a2996f5b660f66a980674060098e5806791a033c887fc8fda00967e7fc8fda00967e7fc8fd9ff69247e23445fd8bfd7c35af1fc46317ffb449ffd91c8ae102613ca9095f15e600e4667ef4f75ffba6d80562c5f357197788156033c89876faa6019e46794e37601b5c87fff5e61c7c548258fa1fda572801b241fb4ae194ce2320269217ffecc9f7eadc7ff0e5a01e8f8cbd4fb5ff87298012eb9ffc3967f9e501ffd0fa7e4e266005eb57fee9e9fe41717fde3ca015d317ffecc5fd19017fdd366019e467fee9ba033c897f7b861fdc1597a11a260130ea8004989f7f4218000eb9ff183e866bf7601b3317fcbf7a0b998d7fec1e9f7b3287fec1e5fd527dad234e5fbd9968048e260155268000001fd6eba82f7206573c887f78ea9d77368794b4328affc48067919c4cbf580679195a850980cf225fffd7980240c1fec2067fb0819441dd480470d1fda572808e1a5d387297ffecc20059787f24e6638c64d7fe1f29ff9f967fe1f29fcee3e7fd9679fcee3e6c2d8c5ff3cf28046af9ff3cf2)) else
    (if k < 48 then
    (if k < 47 then
    0x8113295f071c97fd0396009b227bde2b5fb9c657cacb05f7b3288067919fe3a25806791a019e467a51a02025ed57b1df82093f298068989f592807dd5ee2944f198060ee9ffea167ef6659f48465806791a019e46806791a019e467fc8fda01ef387fc8fd9ffe7a97fc8fd9fd33097fc8fd9ff0b397f0ddf5fff3967e1c925fa2459803919a00e4657fee9b9ffba6e7fee9b9f5f7c17cfe459e79da882439820000008000001f33c92760fca20000005d3e2b5e749cc7a8c335f3b0527916405e94b507645e420000007713b3601a262801689a01a260801689a036d2d80a08620325b47f4c1e5e393297fad005ff9f967fe7e5a0348d07eedc820097597e549158d5745801689a03dac8806898a005a267fd3a162fcae47aa0001efb68599fdd85ff9f965fd9535ff9f967df87c5fe2e5082dfda2036e2180dc2f64ecbe87fbda75ff23f67fb0b55ff23f68000409faa6ed802339a033edd7ae9d31ff87ca7fe1f29ff87ca798dc85ffc3967e62e01fbe6317ff0e5a5010897ce7fc9f39ff27ce094200000078f2845ea316975549b225c708c6cad460646a549144a5f34f6a7121c55eabaf07ce71a1fe6e287f91fa5f6f7b58169a45f586488071c81ff23f67fd0399f4173c else
    0x6f07ee1ff9f967fb9cb1d6ceb07ae75d5f7e1f08012eba0001027fc8fda0001027fc8fdaaa72f97fc8fd9fc61057fc8fda008ce680dbfb9ffe0668a32b46010de97ff0e59fbe6307ff0e55fbe63093314e1f39ff27ce7fc9cf40a17ce7fc9f361c67cec289c5ecb97cf0549f2ffe17cd3da9f39dae7ce76b9f39dae7ce76b9fec549801310611a1c5868a72201a26280a6781fd0bbc995f1060183ba78ace81f92c1064a7cf6019e46806791a019e46806791a33281c8068989ff23f6788298606d24d7d64a0662a8018026c89ef53c17dc7b067295d194d9c82019e468067919fa87218067919ff23f680259f9ff23f67f9bf55ff23f67f62ff5ff23f680259f9fd459d7ffce59ffed127e14a2600e4668039199ffba6e7fee9b9ffba6e7f67296038405899d111f98cf9806898a005a2681008a60278787e66ad9ffb6617fe7e5a00af488025d65eed448889c876004bae8000409ff23f6716b875ff23f68000409ff23f67f18415ff23f6802339a036fed7ff819a28cad174841c5ffc3967ff0e59fbe6307c23780a0e1d57ce7fc9f39ff28541825f39ff27cd8719d63aa07232a15f3c152cd5a095f34f6a7ce76b9f39dae7ce76b9f39dae897ab8219c6718068989ff23f6) else
    (if k < 49 then
    0x7ff0325ff71de803d0e9ff71de77e605201e3be800a2460d66ec8005129fadd717eb75c5f49bbd7f5baea02386980470da011c368209022524d017d8edc5f7d6ea83add65f7476e997ddda7037867d99de9f63f0d74c74c5f7db227df6c8a14832880ba099f56b6e7d5adba158b517d5adb5f33cc17ff6479fdd2957ff6475f55131801dbe5dcf5f48019109f84c1180333b600144a80342620071ee801c7ba0071ee801c7ba0003ae808e6060bc6f08000eba0001027fc8fda0001027fc8fda0001027fc8fd9fc61057fc8fda008ce680cfb75ffe0667cdc305fbe6317ff0e59ffc3967ff0e59e446658649fe5e446657cfe459e446657a27e0235a08c7ce70b9e489258ef41a1f39dae7ce76b9f39dae7ce76b9e11ac9801f5820032fc86a3a65dad994801f585fe81c88026c8a0183ba7fef2c5fbd996806791a024c1980cf226024c197d64a0649f9998a2ea75c47f81982b1e237e5716ea1fb2009b227adc1e1d49b697ef665a019e469aab325b0bdf17887575ff23f67f62ff5ff23f680259f9ff23f67fe485649a0c980259fa00734e7ffce59ffed127ff647a00e4667fee9b9fae36c7139685ffba6e7ea3d65faa929806898a01a260801689a412db44f44851f99ab6 else
    0x7fe87c1ffa1f079b06f1f1c52e7f3447a1d566d81d874a0296be8a8f7920296be7fa303a7121629c4858a712162804db49bf17d0804db4a0136d27f972720013e67feecca01c12e7826bc1fec0a97ffaf75f09dd485d4a65fef5ca7fbd729fef5ca7fbd72a2512c189ea9c1ffde627ff7989f650727df5ba9f650727df5ba9f5c50e8c147f1e23a717d6ce29f836f27d64089f590228027499eac8007d836aa0118b87d836a5f60daa7a5b315f077f48008989f9f0847fa1459fe85167f9ed7a00144a7f9ed7624ebcc8046afa011abe8046afa2055a58017ada005eb68017ad20e626c7f01fc20282198046725d962857910c060539ba92b2641cd9a2d7503b41ff71de7f428a601552679296c60118b97fb0819fec2067fb0819ff40e5801cd39f40af080443e600004a7f0235600004a7fa1459e08a4c7fa1459fcdfe08137d21e35a71804c3aa1c81a58306156009b2279e2ed2009b227ffce5a0000918061c65f520f5810dbc201e8718019109e0da998019109ed85059c97e222e471d8334d22024adc800498a2a1cfc7f3447a06a6529d0f9aa0601f99d0f9a60119c984fa04201b1c29e62b8a234d7c81bd63a06f58e8036f5a1f20e48036f5a00dbd673d20e5ffbb32))) else
    (if k < 54 then
    (if k < 52 then
    (if k < 51 then
    0x9b9a13600734e800012a0274ea8000129fe851680704b9fe851663ed425fcdfe280987460130ea804c3a98225fd7fd94d60177f177ea8f602ad188031021cb03287fcf675d0c331801910a00f43a7eb5275d093597fe6fda01f809800498a009ddd81a9949d347c9922b6a6743e6a81d874a836d658a0a2e621a2e1806c709e5e24d81bd63a1b58748036f5a00dbd66f1504626e4c17de7545f12a7c950edf18dda3c787bae238e2b18078efa038da98078efa0028907914041fd6eba80470da011c367e73591dc693c75e48626f3a657df5ba9f640429c0de19f5dfad82f4a15f6677a7229415f6677a9bd7b525b29ad7d5adb9f56b6e7d5adb9e867317ffa85a19a1c562602b5ffd91e7cac4720064427fff7b60064427db6dd20254d87e7bc12039a5181c48260972c981f1b4200e8117f7a2c20003ae8050439f112b5817b4d5b9f2e4813a742042b6e782c67623d81d80704ba5c50f97f38759fce1d67fc6859ff1a167b273e5ec4a087fab0a5ffc2da7ca32e60539ba829cdc5e7f83d810adba638ea17f3b8fb4b66117e771e20a68f59e1f4c5ebcfd18008d81c8a90880046ca009b22800012a00004a76f845201e8707f9caca00f43a7fd967a0775957fd967a150d2c else
    0x7622ee5f778317d7cd25ff9bf6805549a30b7208055495f9bf087f5bae9f452f896481060071ee7f5bae9f1ba3d824e2fa0938be7cd7501fe26767ee4b15ff3dd18014479ff3dd17fe87c5ffd0fa7fc6859ffd0fa7f8d0a5ffa1f18017ada00bd697fef306005eb67ff798a005eb6802972a00a5ca7e260260071ee86f37a5ff2f698aa7805fabdd57fb081a01e39c7c0f931eefdc47fb081a0012617c4d6d200126280470da0003ad80470da0003ae80470d9fbf4e1808e1a60003ae7f899d9fe2676806672a0199ca7fe16c5ff40e67c7ee75ff40e6814e6ea0539ba7fdc779fcc7ad7fdc779fe636d7cfdd55ff3ca27f9e501fe794180046c9cba3c07f8a9a6009b22800012a00004a684fa9200f43a7f9caca00f43a7e39851ff659e7289b21ffd0fa7ff43ea778db96ba7485f650729f2bbf200d2127690241d95e3d7d6ce29416abc6e1f5459899c07d6f8820aa0e56e5e185c445cc8135d15ffea167b84f55f931947fa1459fe85167f9ed7a00144a7ff1a8600144a7e43155c429c984ea646005eb67bd1da1f528b57fe922601410e7b50395f566dc9edc251f024b475d8b75fee3b9a06eec1ff71de80874f60155267e8f9d5fec20683d0de208db957fd039a00e699) else
    (if k < 53 then
    0x6f9a951c1bf7d7f9fb91d270b977faeb60071ee7f79e320071ee824e2fa0938be7f899d9fe26768014479ff9eea8014479ff3dd17ff43e9ff1a157fe87c6005eb680fe7c60238708017ad9ffde628017ad9fa034d8052e4600a999801c7ba00be597fe5eda058f417fcf5e5f537318004989fec20680d8522011c368009762011c3580d0f8203aff98000eba011c368001d65fe26767f133a60199ca806672a0099d2803198a0099d28063305f9dc787f3b8f1f9dc797f9e785fb55a67fcf3c9fb55a67fcf3ca02103182bff6202bcb1805796a002ba2802bd0a002ba27dd4201fcdfe27f37f89f446e080efca9ea03089b880e20187ee80efcaa0187eeb159035fdc2a8859ba6200a5ca800a2ba00511e800a2ba00511e7fcf289fe79407e97dc5f856707efc9e1ff74f17f00365fe4c907f801b9ffba7a805796a015e5a8031ada00c6b67edac15fc3138800f4fa000e1071da6820130ea804c3aa0261d17f695cabde2c88995841fe30787ed2b85ff183e7f695c9fb31ad8033f19ee6b6d801c7ba0071ee7ee6f45f127d88063305fc45697fd9679e972017fd9679fce1d67fd9679fcd1317fbd72a011abe7fbd729fcba117bf49e1e725a58dd7155f92a598057a06006352 else
    0x803d0ea01c12e803d0ea00144a7ffaf7a0028918061fba02a1ec8061fba04a3b57fc60f9f993f97fc60f9ff183e82f4c160df14e8000001d68ed6866b6a9fe7ad28f46d31d900b682af541f923a47d4d029c4aea18026d95f7a7a57ca39e9cc0999867569a00252e798e1b1c4514980c94da06fa8981e38063f8c5485be8323f68f4802eb85f86f9980da75a01d55a805a489f096da80cc19a001aa67fc6499f028968074421fa56f97f0ea260099d2803198a0099d28186ee1d5ca247e771e1da6b047ed5699ff3cf27ed5699ff3cf27bcc1660affd87a6b062015e5a800ae8a00af42800ae89e6aa41778068248f2a180efca9e751b980efcaa0187ee80efcaa030fd96fc7735d8e175795f04200a5ca800a2ba00511e800a2ba00b0497f9e50601b5c97fee9e9bccd647f801b9ffba7a7f801ba0158bd7734ed602827079297a200c6b6883a80600b048801e9e5deb3c8804c3aa17318c7779741ff183e7f695c9ff183e7f695c9ff183e7f695c9fec6608065966022be9791b175e89d088031989ff48c68031989c506e978c3461fce1d678c3462613e997fbd72a011abe7fbd729eb1b89794a3f5eae2d075353d600cfc6802bd0a006352802bd0a0063528055499e379c8)) else
    (if k < 56 then
    (if k < 55 then
    0x7771c023cb39e86cda5a193c9c7fa80aa1129867fa01e9f9d5167f26fda2b2d067a1835a0a69527fd1aea2dd7ca7becc920d14167fff4fa0183ba7fff4fa0183ba7fdc779f59b0080f1de5ff60568078ef9ff3cf27f01775ff3cf27f9e781ffba7a7fee9e9ff74f17fee9e9f68cec89c802a0df14e7caf92a410160852b7b1f0e8f680a7451d8680d778e56a19cbe27d962f9f9966e4c923561ab47e7b1a601fa7f067be92b5fecb9085a763a055a2c805e36a01889a8052d1a03080e7bdf905fefff07b7faaa00e38e824288a1a1f417b50a8a006de18213869ffff807da673600734e7fa0725fe80cd800012a0274ea8000129fe851680e0965fe85166f8fd01fcdfe27a31d06193fcd804c3a9e8d1b177c3a4601362480467260a73717c6fbe20539ba8fd0471fee3b97f934e5ff71de7f428a602aa49805549a0827717fb0819fec2067fb081a009b227efb802c389157ffce59f523918061c6a0000918061c6a53e855801910a01e8718115d22371d587fcdfa61554857f54ea5ff7344800498a1c686886cda5a20c07e851463a2eccc981021060c0c817f1af45e1d888835658a0e0b3ab3cd5f603a9aa81cfeaa07f1827c21b81fd8ff28013435ffed118060ee9ffda21 else
    0x69e9af1b1cdb979e3711b2004c7fdc779fd0a298055499ac1b7d84a2841fd84097f61025e636917ff9ca5ec9de97ef54a60000918061c69efebe175a87c601e87179d633200f43a7fa29e5c4ce7d7fe6fda0012627afc7160024c18ef3439d71ab98d470569b440c857d27a43b114899dbe9d93b2185168e9df3c4980ee40215847d7648a49e919c66cb74d60023187ff68860183ba7ffb44600f43a80e096601e8718005129f0461980051298d49f980c3f65ff183e7fc60f9ff183e7f8c1e616184d7935176044a1471a35262b32b07340fd1de317d7849d3a118b247e51ad9f11c64acc8445f2a8027e12619edd55c83a95b9f6557e7af255a1d2a4d7c981d60325367abde8600a5b17dbecd601beb67a118a5ff701e786c2860a85c584e80060408f181bf165eaf5897d665860328c25f4a171e2a3c87ff0b69fe81c9814e6ea0a73707fb8ee6042b6e7fb8ee5ef6ef9caedd65f9dc787f9e5058bd0847f9e50601410e80000020000006c11dc20274ea810adb9f1bf798bab52201c12e90ef50224c3817f3875a0178e97fc685a000000989500201364080046c9f306c4800012a00004a7f39585eeccccda5476200f43a7350085ff659e7fd9679ffa1f07ff43e9fcf7e4) else
    (if k < 57 then
    0x7feecc5ffea167feecc9ffd429802bd09fdf878802bd0a094ff98003845dea5b98003842000e117eb0449f5716199e9425f88ba67a7f14664c15a7e22e9a64c15a7dcd2b9f705ca7dcd2b9f4e4cc7dc1729f720917dfe769f7f9da9d7d6f1dfdcb97a4cb81f5f2017f6cf85f6b19179c1a45fdd5957f5e331fc463087bb15211e2947f5e335fc47d17f66ca1fc529e7f07f35fc113d7f07f35fc38227f46955fc38227f0fda9fc38217f30959fcc2567f3095a2a81e17efdae9fc8a447f59071fb8e6d8000001ff40e680000020ef618814e6ea0539ba7fdc77a0000007fdc779de22dd7e771e49f5b147fcf28a4e89c880046ca01364099829b6009b22800012a00004a7f9caca00f43a7f9caca00f43aa2c0935ff659e7ff43e9ffa1f07ff43e9fd04b185242b5fffd3e80b6e65ff71de80881022e0bf07fd815a0704017d73bd5fd3f28809b795ff74f17bad725fdbcd9856be15ebc9567c97c45e0d6d07d0b029f6cc1e858b331f5bb3e80167f5f85b527d3046639d4b583c68260e81097e9ae59e7da007fd039a00e699800000200734e800012a0274ea8000129fe851680704b9fe851664b05b5fcdfe2804c3aa0261d1804c3aa0119c9805043a0119c9829cdc1908fd0 else
    0x201699e7c42199f0684e78f42e1e3ca117c1a139e43ee17c28ad9f0a2b677cd0f9f0a2b67c4fd19f708ea7dc23a9f708ea7c33899f0ce267c33899f0ce268018bba03767e7fd0399ff40e67fd039a1ad20084598920307717ccd5a60183ba7e66ada0183ba803198a206f898031989e56318801447a00a239801447a00511e7deb619fac1127da2dfa63671e7da2dfa29f6a07e33949ed0c4c7e33949f62f697c39539f8ce52993b26a64ec9a7cfcd662bfebc7de6ed9f79bb67ca5945f79bb67f15509f60848a04c651fcd2527f34949fcd2527ff3bca21120c7ff74c1fc4c147ff3bc5fc4c167ff3bca09c9ec7ee9f29faf08d7ebc2363d0c117eff7c9fc23297ee73625694407c42199f09bb27da032a0663347da032a02e46d7da0329f0c7d679be6f5f5b5f57c2e569f0c7d67da6ae9f0d1167c34459f0d1168123be5e54bc17553625f0e2b680dd9f9fe26c9804d906009b22805043a013641805043a009b227ffa859ffea16))))))
  (p >>> ((x % 140) * 26)) % 67108864

private def position (b c d e : Fin 3) (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool) : ℕ :=
  let first := bit3 e01 e02 e12 + 8*bit3 e03 e13 e23 + 64*(b.val+3*c.val+9*d.val)
  let lastBits := bit3 e04 e14 e24 + 8*e34.toNat
  index5 (48*index4 first + 16*e.val + lastBits)

private def potential (g : ℕ) : ℤ := ((packed g / 4 : ℕ) : ℤ) - 8388608
private def swapValue (g : ℕ) : ℤ := if packed g % 4 = 0 then potential g else 0
private def rotValue (g : ℕ) : ℤ := if packed g % 4 = 1 then potential g else 0
private def flipValue (g : ℕ) : ℤ := if packed g % 4 = 0 ∨ packed g % 4 = 1 then 0 else potential g

private def shifted (b c d e : Fin 3) (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool) : ℤ :=
  score b c d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 + 36028797018963968 *
    (swapValue (position b c e d e01 e02 e12 e04 e14 e24 e03 e13 e23 e34) +
      rotValue (position (c-b) (d-b) (e-b) (-b) e12 e13 e23 e14 e24 e34 e01 e02 e03 e04) +
      flipValue (position (-b) (-c) (-d) (-e) e01 e02 e12 e03 e13 e23 e04 e14 e24 e34) -
      potential (position b c d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34))

private def ok (b c d e : Fin 3) (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool) : Bool :=
  if bad b c d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 then true else decide (shifted b c d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 < 0)

/- Split the sign test by the second and third colors. The remaining
two colors and all ten edge bits are checked by kernel reduction. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check0 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 0 0 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check1 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 0 1 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check2 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 0 2 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check3 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 1 0 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check4 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 1 1 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check5 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 1 2 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check6 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 2 0 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check7 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 2 1 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem check8 : ∀ d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok 2 2 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  decide +kernel

private theorem allSigns (b c d e : Fin 3) (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool) :
    ok b c d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true := by
  fin_cases b <;> fin_cases c
  · exact check0 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  · exact check1 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  · exact check2 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  · exact check3 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  · exact check4 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  · exact check5 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  · exact check6 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  · exact check7 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  · exact check8 d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34

/-- Independent extensions of the same root give a square. -/
private lemma gram (f : V → ℤ) (w : ℤ) (hw : 0 ≤ w) :
    0 ≤ ∑ x, ∑ y, w * f x * f y := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [mul_assoc, ← sq]
  exact mul_nonneg hw (sq_nonneg _)

private lemma good_b3_56 (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b3_56 (x u) (x v) := by
  simp only [b3_56, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f2 (x u)) 553615 (by decide))
    (gram (fun u => f3 (x u)) 2919143 (by decide)))
    (gram (fun u => f9 (x u)) 302253 (by decide)))
    (gram (fun u => f18 (x u)) 1122865 (by decide)))
    (gram (fun u => f37 (x u)) 2854519 (by decide)))
    (gram (fun u => f38 (x u)) 4948301 (by decide)))
    (gram (fun u => f47 (x u)) 68853 (by decide)))
    (gram (fun u => f57 (x u)) 4274758 (by decide)))
    (gram (fun u => f68 (x u)) 2786448 (by decide)))

private lemma good_b3_0 (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b3_0 (x u) (x v) := by
  simp only [b3_0, Finset.sum_add_distrib]
  exact (add_nonneg (gram (fun u => f5 (x u)) 4585371 (by decide))
    (gram (fun u => f62 (x u)) 10916 (by decide)))

private lemma good_b3_8 (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b3_8 (x u) (x v) := by
  simp only [b3_8, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f8 (x u)) 506010 (by decide))
    (gram (fun u => f21 (x u)) 3307796 (by decide)))
    (gram (fun u => f24 (x u)) 2645746 (by decide)))
    (gram (fun u => f31 (x u)) 1336882 (by decide)))
    (gram (fun u => f32 (x u)) 3738202 (by decide)))
    (gram (fun u => f43 (x u)) 15494066 (by decide)))
    (gram (fun u => f54 (x u)) 6161899 (by decide)))
    (gram (fun u => f63 (x u)) 7893569 (by decide)))
    (gram (fun u => f64 (x u)) 4044939 (by decide)))

private lemma good_b1_0 (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b1_0 (x u) (x v) := by
  simp only [b1_0, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f13 (x u)) 288059 (by decide))
    (gram (fun u => f20 (x u)) 222138 (by decide)))
    (gram (fun u => f23 (x u)) 1971774 (by decide)))
    (gram (fun u => f30 (x u)) 2260515 (by decide)))
    (gram (fun u => f42 (x u)) 715887 (by decide)))
    (gram (fun u => f52 (x u)) 737007 (by decide)))
    (gram (fun u => f53 (x u)) 1344396 (by decide)))
    (gram (fun u => f59 (x u)) 629222 (by decide)))
    (gram (fun u => f60 (x u)) 245940 (by decide)))
    (gram (fun u => f61 (x u)) 1218019 (by decide)))

private lemma good_b3_9 (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b3_9 (x u) (x v) := by
  simp only [b3_9, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f14 (x u)) 5328469 (by decide))
    (gram (fun u => f17 (x u)) 785865 (by decide)))
    (gram (fun u => f25 (x u)) 3626989 (by decide)))
    (gram (fun u => f33 (x u)) 2681274 (by decide)))
    (gram (fun u => f34 (x u)) 1722455 (by decide)))
    (gram (fun u => f44 (x u)) 8408958 (by decide)))
    (gram (fun u => f45 (x u)) 1730099 (by decide)))
    (gram (fun u => f55 (x u)) 2922962 (by decide)))
    (gram (fun u => f65 (x u)) 7951591 (by decide)))

private lemma good_b3_57 (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b3_57 (x u) (x v) := by
  simp only [b3_57, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f15 (x u)) 1628438 (by decide))
    (gram (fun u => f19 (x u)) 6171566 (by decide)))
    (gram (fun u => f26 (x u)) 7501009 (by decide)))
    (gram (fun u => f27 (x u)) 3026749 (by decide)))
    (gram (fun u => f39 (x u)) 949686 (by decide)))
    (gram (fun u => f40 (x u)) 1431874 (by decide)))
    (gram (fun u => f48 (x u)) 2764292 (by decide)))
    (gram (fun u => f49 (x u)) 5288001 (by decide)))
    (gram (fun u => f58 (x u)) 2401525 (by decide)))
    (gram (fun u => f69 (x u)) 4123478 (by decide)))
    (gram (fun u => f70 (x u)) 9662591 (by decide)))

private lemma good_b3_59 (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b3_59 (x u) (x v) := by
  simp only [b3_59, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f22 (x u)) 6249089 (by decide))
    (gram (fun u => f28 (x u)) 2843275 (by decide)))
    (gram (fun u => f29 (x u)) 12507260 (by decide)))
    (gram (fun u => f41 (x u)) 2676722 (by decide)))
    (gram (fun u => f50 (x u)) 2448242 (by decide)))
    (gram (fun u => f51 (x u)) 1105495 (by decide)))

private lemma good_b3_13 (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b3_13 (x u) (x v) := by
  simp only [b3_13, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f35 (x u)) 1928312 (by decide))
    (gram (fun u => f36 (x u)) 5906538 (by decide)))
    (gram (fun u => f46 (x u)) 3120518 (by decide)))
    (gram (fun u => f56 (x u)) 1698209 (by decide)))
    (gram (fun u => f66 (x u)) 1088543 (by decide)))
    (gram (fun u => f67 (x u)) 9168805 (by decide)))

private lemma good_b3 (r : ℕ) (x : V → ℕ) :
    0 ≤ ∑ u, ∑ v, b3 r (x u) (x v) := by
  simp only [b3]
  split_ifs
  · exact good_b3_56 x
  · exact good_b3_0 x
  · exact good_b3_8 x
  · exact good_b3_9 x
  · exact good_b3_57 x
  · exact good_b3_59 x
  · exact good_b3_13 x
  · simp

private lemma psd1_term (c : V → Fin 3) (a : V) :
    0 ≤ ∑ b, ∑ z, ∑ d, ∑ e,
      b1_0 (tag (c b) (c z) (bit G a b) (bit G a z) (bit G b z))
        (tag (c d) (c e) (bit G a d) (bit G a e) (bit G d e)) * 10000 := by
  have hv := good_b1_0 (fun p : V × V =>
    tag (c p.1) (c p.2) (bit G a p.1) (bit G a p.2) (bit G p.1 p.2))
  simp only [Fintype.sum_prod_type] at hv
  simp_rw [← Finset.sum_mul _ _ (10000 : ℤ)]
  exact mul_nonneg hv (by decide)

private lemma psd3_term (c : V → Fin 3) (a b z : V) (r : ℕ) :
    0 ≤ ∑ d, ∑ e, b3 r (ext (c d) (bit G a d) (bit G b d) (bit G z d))
      (ext (c e) (bit G a e) (bit G b e) (bit G z e)) * 10000 := by
  have hv := good_b3 r (fun v => ext (c v) (bit G a v) (bit G b v) (bit G z v))
  simp_rw [← Finset.sum_mul _ _ (10000 : ℤ)]
  exact mul_nonneg hv (by decide)

private lemma chosenCut (h : Hard G) (r : ℕ) (f : V → ℕ) :
    0 ≤ ∑ x, ∑ y, cuts r (f x) (f y) (bit G x y) := by
  have one (m : ℕ) (w : ℤ) (hw : 0 ≤ w) :
      0 ≤ ∑ x, ∑ y, w * cut m (f x) (f y) (bit G x y) := by
    simp_rw [← Finset.mul_sum _ _ w]
    apply mul_nonneg hw
    have hs := h (fun x => side m (f x))
    unfold cost at hs
    simp only [cut,Finset.sum_sub_distrib,← Finset.mul_sum _ _ (10000:ℤ),
      Finset.sum_const,card_univ,nsmul_eq_mul]
    linarith only [hs]
  simp only [cuts, Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals
    apply one
    split <;> decide

private lemma expand_moment (f : V → ℤ) :
    (∑ b, ∑ z, ∑ d, ∑ e, moment (f b) (f z) (f d) (f e)) =
    118 * (Fintype.card V : ℤ)^4 - 10000 *
      (3*(Fintype.card V : ℤ)^2*(∑ x, f x)^2 - 4*(∑ x, f x)^4) := by
  simp only [moment,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul,Finset.sum_const,card_univ,nsmul_eq_mul]
  ring

private lemma moment_total (h : Hard G) (c : V → Fin 3) (hc : Proper G c)
    (he : 100 * (G.edgeSet.ncard : ℤ) ≤ 13 * (Fintype.card V : ℤ)^2) :
    0 ≤ ∑ a, ∑ b, ∑ z, ∑ d, ∑ e,
      (243579000000000000:ℤ) * moment (pm (c b - c a) (bit G a b))
        (pm (c z - c a) (bit G a z)) (pm (c d - c a) (bit G a d)) (pm (c e - c a) (bit G a e)) := by
  simp_rw [← Finset.mul_sum _ _ (243579000000000000:ℤ)]
  apply mul_nonneg (by decide)
  have hp (a : V) := expand_moment (fun b => pm (c b - c a) (bit G a b))
  simp_rw [hp]
  rw [Finset.sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
  have hi := moment_ineq G h c hc he
  unfold delta at hi
  linarith only [hi]

private def eval5 (c : V → Fin 3) (a b z d e : V) : ℤ :=
  score (c b) (c z) (c d) (c e) (bit G a b) (bit G a z) (bit G b z)
    (bit G a d) (bit G b d) (bit G z d) (bit G a e) (bit G b e) (bit G z e) (bit G d e)

private def normalized (c : V → Fin 3) (a b z d e : V) : ℤ :=
  eval5 G (fun x => c x - c a) a b z d e

set_option maxHeartbeats 600000 in
private lemma total_nonnegative (h : Hard G) (c : V → Fin 3) (hc : Proper G c)
    (he : 100 * (G.edgeSet.ncard : ℤ) ≤ 13 * (Fintype.card V : ℤ)^2) :
    0 ≤ ∑ a, ∑ b, ∑ z, ∑ d, ∑ e, normalized G c a b z d e := by
  simp only [normalized,eval5,score,Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact Finset.sum_nonneg fun a _ => psd1_term G (fun x => c x - c a) a
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun z _ =>
      psd3_term G (fun x => c x - c a) a b z _
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun z _ =>
      chosenCut G h _ (fun x => ext (c x - c a) (bit G a x) (bit G b x) (bit G z x))
  · exact moment_total G h c hc he
private def place (c : V → Fin 3) (a b z d e : V) : ℕ :=
  position (c b - c a) (c z - c a) (c d - c a) (c e - c a) (bit G a b) (bit G a z) (bit G b z)
    (bit G a d) (bit G b d) (bit G z d) (bit G a e) (bit G b e) (bit G z e) (bit G d e)

private lemma sum_swap (p : V → V → V → V → V → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, p a b c e d) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, p a b c d e := by
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_comm

private lemma sum_rotate (p : V → V → V → V → V → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, p b c d e a) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, p a b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_comm

private lemma negative [Nonempty V] {p : V → ℤ} (h : ∀ v, p v < 0) :
    (∑ v, p v) < 0 := by
  have hs : (∑ v, p v) < ∑ _ : V, (0:ℤ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => h v
  simpa using hs

private lemma splitPotential (g : ℕ) : potential g = swapValue g + rotValue g + flipValue g := by
  have aux (u : ℤ) (n : ℕ) : u =
      (if n = 0 then u else 0) + (if n = 1 then u else 0) + (if n = 0 ∨ n = 1 then 0 else u) := by
    split_ifs <;> omega
  exact aux _ _

private def SignTest : Prop :=
  ∀ b c d e : Fin 3, ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool,
    ok b c d e e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 = true

omit [Fintype V] in
private lemma pointwise (hcalc : SignTest) (hTF : G.CliqueFree 3) (c : V → Fin 3) (hc : Proper G c)
    (a b z d e : V) :
    normalized G c a b z d e + 36028797018963968 *
      (swapValue (place G c a b z e d) + rotValue (place G c b z d e a) +
      flipValue (place G (fun x => -c x) a b z d e) - potential (place G c a b z d e)) < 0 := by
  have hbad (x y z : V) : (bit G x y && bit G x z && bit G y z) = false := by
    classical
    by_cases hx : G.Adj x y
    · by_cases hz : G.Adj x z
      · have hy : ¬ G.Adj y z := fun hy =>
          hTF {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx,hz,hy⟩)
        simp [bit,hy]
      · simp [bit,hz]
    · simp [bit,hx]
  have hedge (x y : V) : (bit G x y && (c x - c a) == (c y - c a)) = false := by
    by_cases h : G.Adj x y
    · have hi : c x - c a ≠ c y - c a := fun q => hc x y h (sub_left_inj.mp q)
      simp [hi]
    · simp [bit,h]
  have hfirst (y : V) : (bit G a y && (0 : Fin 3) == (c y - c a)) = false := by
    simpa only [sub_self] using hedge a y
  have hv := hcalc (c b - c a) (c z - c a) (c d - c a) (c e - c a)
    (bit G a b) (bit G a z) (bit G b z) (bit G a d) (bit G b d) (bit G z d)
    (bit G a e) (bit G b e) (bit G z e) (bit G d e)
  simp only [ok,bad,hbad,hedge,hfirst,Bool.false_or,Bool.false_eq_true,if_false,decide_eq_true_eq] at hv
  have sym (x y : V) : bit G x y = bit G y x := by simp only [bit,G.adj_comm x y]
  have rot : ∀ x y z : Fin 3, x-y-(z-y) = x-z := by decide +kernel
  have rev : ∀ x y : Fin 3, -(x-y) = y-x := by decide +kernel
  have neg : ∀ x y : Fin 3, -x - -y = y-x := by decide +kernel
  simp only [shifted,rot,rev] at hv
  simp only [normalized,eval5,place,neg]
  rw [sym e d,sym b a,sym z a,sym d a,sym e a]
  exact hv

private def drift (c : V → Fin 3) : ℤ :=
  ∑ a, ∑ b, ∑ z, ∑ d, ∑ e, flipValue (place G c a b z d e)

/-- Swap and rotation preserve the sum over all ordered tuples.
The surviving reflection term cancels on adding the same inequality
for the reflected coloring. -/
private lemma transfer (hcalc : SignTest) [Nonempty V] (hTF : G.CliqueFree 3)
    (c : V → Fin 3) (hc : Proper G c) :
    (∑ a, ∑ b, ∑ z, ∑ d, ∑ e, normalized G c a b z d e) +
    36028797018963968 * (drift G (fun x => -c x) - drift G c) < 0 := by
  let p := fun a b z d e => swapValue (place G c a b z d e)
  let q := fun a b z d e => rotValue (place G c a b z d e)
  let r := fun a b z d e => flipValue (place G c a b z d e)
  let s := fun a b z d e => flipValue (place G (fun x => -c x) a b z d e)
  have hn : (∑ a, ∑ b, ∑ z, ∑ d, ∑ e, (normalized G c a b z d e + 36028797018963968 *
      (p a b z e d + q b z d e a + s a b z d e - (p a b z d e + q a b z d e + r a b z d e)))) < 0 := by
    refine negative fun a => negative fun b => negative fun z => negative fun d => negative fun e => ?_
    have hx := pointwise G hcalc hTF c hc a b z d e
    rw [splitPotential] at hx
    exact hx
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum _ _ (36028797018963968 : ℤ)] at hn
  rw [sum_swap p,sum_rotate q,add_sub_add_left_eq_sub] at hn
  exact hn

private lemma close [Nonempty V] (hcalc : SignTest) (h : Hard G)
    (he : 100 * (G.edgeSet.ncard : ℤ) ≤ 13 * (Fintype.card V : ℤ)^2)
    (hTF : G.CliqueFree 3) (c : V → Fin 3) (hc : Proper G c) : False := by
  have hu := total_nonnegative G h c hc he
  have hp := transfer G hcalc hTF c hc
  have hf : Proper G (fun x => -c x) := fun x y a => neg_injective.ne (hc x y a)
  have hv := total_nonnegative G h _ hf he
  have hm := transfer G hcalc hTF _ hf
  simp only [neg_neg] at hm
  linarith only [hu,hp,hv,hm]

end ColoredFive

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1.H2 := by
  intro V _ G _ ht _ hd _ _ _ hc _
  obtain ⟨c⟩ := hc
  have he : 100 * (G.edgeSet.ncard : ℤ) ≤ 13 * (Fintype.card V : ℤ)^2 := by
    have hreal : (100 : ℝ) * G.edgeSet.ncard ≤ 13 * (Fintype.card V : ℝ)^2 := by linarith
    exact_mod_cast hreal
  by_contra hn
  have big (b : V → Bool) : 2 * (Fintype.card V : ℤ)^2 < 25 * ColoredFive.cost G b := by
    obtain ⟨S,hs,hw⟩ := ColoredFive.monochromatic G b
    have hcard : 2 * (Fintype.card V : ℝ)^2 < 25 * (2 * (S.card : ℝ)) := by
      by_contra! h
      exact hn ⟨S,by linarith,hw⟩
    rw [hs]
    exact_mod_cast hcard
  have hV : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    simpa [ColoredFive.cost] using big (fun _ => false)
  exact ColoredFive.close G ColoredFive.allSigns (fun b => (big b).le) he ht c
    (fun _ _ a => c.valid a)
