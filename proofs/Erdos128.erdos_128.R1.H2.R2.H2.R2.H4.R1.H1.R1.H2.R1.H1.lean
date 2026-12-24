import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @sturdy4days, sparse-half proof for the four-color H1 of PR #301567.
-- Reduction and counting conventions by @bigdegenenergy. See their proposed
-- split #313320 and complementary case #313325. This proof covers H1 directly.

/-
Suppose every set of at least floor(n/2) vertices spans more than n²/50
edges. Weighted color-class cuts force 100000 e > 11196 n². The bound on
independent triples then forces every nonedge neighborhood union to have
size below 2n/5. Finally, count ordered six-tuples with repetition.

The finite certificate uses the flag algebra method of A. Razborov,
Flag algebras, J. Symbolic Logic 72 (2007), 1239–1282. The integer weights
below were computed for this branch. Every term in the total score is
nonnegative after summing the last positions, using the graph bounds or
a square. A finite check proves strict negativity after adding differences
under two permutations. Both differences sum to zero.
-/

namespace SparseFour

private lemma mulCross {s t u v e f T : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hs : T*s ≤ u*e) (ht : T*t ≤ v*f) :
    2*T*s*t ≤ v*(s*e) + u*(t*f) := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos hu hv)
  zify at hs ht ⊢
  linarith only [mul_le_mul_of_nonneg_left hs (show (0:ℤ) ≤ (v:ℤ)^2*s by positivity),
    mul_le_mul_of_nonneg_left ht (show (0:ℤ) ≤ (u:ℤ)^2*t by positivity),
    mul_nonneg (show (0:ℤ) ≤ (T:ℤ) by positivity) (sq_nonneg ((v:ℤ)*s-u*t))]

private lemma threePairs {s t r u v w e f g T : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hs : T*s ≤ u*e) (ht : T*t ≤ v*f) (hr : T*r ≤ w*g) :
    T*(s+t+r)^2 ≤ (u+v+w)*(s*e+t*f+r*g) := by
  linarith only [Nat.mul_le_mul_left s hs, Nat.mul_le_mul_left t ht, Nat.mul_le_mul_left r hr,
    mulCross hu hv hs ht, mulCross hv hw ht hr, mulCross hw hu hr hs]

private theorem weighted {n a b c d x y z p q r e T : ℕ}
    (hs : a+b+c+d = n) (he : x+y+z+p+q+r=e)
    (ha : 0 < b ∧ 0 < c ∧ 0 < d) (hab : a + b ≤ n/2) (hac : a + c ≤ n/2) (had : a + d ≤ n/2)
    (hb : b ≤ n/2) (hc : c ≤ n/2) (hd : d ≤ n/2)
    (pbc : T*c ≤ (n/2-b)*p) (pcb : T*b ≤ (n/2-c)*p)
    (pbd : T*d ≤ (n/2-b)*q) (pdb : T*b ≤ (n/2-d)*q)
    (pcd : T*d ≤ (n/2-c)*r) (pdc : T*c ≤ (n/2-d)*r)
    (tbc : T*c ≤ x*c + (n/2-(a+b))*(y+p))
    (tcb : T*b ≤ y*b + (n/2-(a+c))*(x+p))
    (tbd : T*d ≤ x*d + (n/2-(a+b))*(z+q))
    (tdb : T*b ≤ z*b + (n/2-(a+d))*(x+q))
    (tcd : T*d ≤ y*d + (n/2-(a+c))*(z+r))
    (tdc : T*c ≤ z*c + (n/2-(a+d))*(y+r)) :
    6*n*(b+c+d)*T + 4*a^2*e ≤ n^2*e := by
  have hp : T*(b+c) ≤ (a+d)*p := by
    linarith only [pbc, pcb, Nat.mul_le_mul_right p (show n/2-b + (n/2-c) ≤ a+d by omega)]
  have hq : T*(b+d) ≤ (a+c)*q := by
    linarith only [pbd, pdb, Nat.mul_le_mul_right q (show n/2-b + (n/2-d) ≤ a+c by omega)]
  have hr : T*(c+d) ≤ (a+b)*r := by
    linarith only [pcd, pdc, Nat.mul_le_mul_right r (show n/2-c + (n/2-d) ≤ a+b by omega)]
  have hw := threePairs (by omega : 0 < a+d) (by omega : 0 < a+c) (by omega : 0 < a+b) hp hq hr
  have hb' := Nat.mul_le_mul_right (y+p+z+q) (show 2 * (n/2-(a+b)) + 2*(a+b) ≤ n by omega)
  have hc' := Nat.mul_le_mul_right (x+p+z+r) (show 2 * (n/2-(a+c)) + 2*(a+c) ≤ n by omega)
  have hd' := Nat.mul_le_mul_right (x+q+y+r) (show 2 * (n/2-(a+d)) + 2*(a+d) ≤ n by omega)
  have ht : 2*T*(b+c+d) + ((b+c)*p+(b+d)*q+(c+d)*r) + 2*a*e ≤ n*e := by
    rw [← he]
    linarith only [hb',hc',hd',tbc,tcb,tbd,tdb,tcd,tdc]
  subst n
  linarith only [hw, Nat.mul_le_mul_left (a+b+c+d+2*a) ht]

private theorem window {n a e T : ℕ}
    (hn : 0 < n) (ha : 2*a < n) (hT : n^2 < 50*T)
    (he : 10000*e < 1145*n^2)
    (hw : 6*n*(n-a)*T + 4*a^2*e ≤ n^2*e) :
    59*n < 1000*a ∧ 1000*a < 203*n ∧ 11196*n^2 < 100000*e := by
  have hk := Nat.mul_lt_mul_of_pos_left hT (show 0 < 6*n*(n-a) by exact Nat.mul_pos (by positivity) (by omega))
  zify [show a ≤ n by omega] at hk hw hn ha he ⊢
  have hp : 0 < (n:ℤ)^2 - 4*a^2 := by nlinarith [mul_pos (show (0:ℤ)<n-2*a by omega) (show (0:ℤ)<n+2*a by omega)]
  have h1 : 3 * (n:ℤ)^3 * (n-a) < 25 * ((n:ℤ)^2 - 4*a^2) * e := by
    linarith only [hk, hw]
  have h2 : 916*(a:ℤ)^2 + 11*(n:ℤ)^2 < 240 * (a:ℤ)*n := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℤ)^2 by positivity)
    linarith only [h1, mul_lt_mul_of_pos_left he hp]
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    linarith only [h2, sq_nonneg (1000*(a:ℤ)-59*n), mul_le_mul_of_nonneg_left h hn.le,
      sq_nonneg (n:ℤ)]
  · by_contra! h
    linarith only [h2, sq_nonneg (1000*(a:ℤ)-203*n), mul_le_mul_of_nonneg_left h hn.le,
      sq_nonneg (n:ℤ)]
  · have hz : 0 ≤ 11196*(a:ℤ)^2 - 3000*(a:ℤ)*n + 201*(n:ℤ)^2 := by
      linarith only [sq_nonneg (11196*(a:ℤ)-1500*n), sq_nonneg (n:ℤ)]
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h1, mul_nonneg (sq_nonneg (n:ℤ)) hz]


open Finset

/-- Consequences for the four-color cut hypotheses. We use the same partition
and oriented edge counts as @bigdegenenergy’s merged reduction #301567.
The edge count and partition calculations follow the approach in #301567
and their proposed further split #313320. The weighted bounds are independent. -/
private theorem graph_window (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring (Fin 4)) :
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
    let a : Fin 4 → ℕ := fun i => #(C i)
    let E : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
    21 ≤ n → 10000 * e < 1145 * n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 356 * n) →
    Monotone a → n ≤ 2 * (a 1 + a 2) →
    (∀ i j, i ≠ j → a i ≤ n / 2 → n / 2 ≤ a i + a j →
      (n ^ 2 / 50 + 1) * a j ≤ (n / 2 - a i) * E i j) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i + a j ≤ n / 2 → n / 2 ≤ a i + a j + a k →
      (n ^ 2 / 50 + 1) * a k ≤ E i j * a k + (n / 2 - (a i + a j)) * (E i k + E j k)) →
    59*n < 1000*a 0 ∧ 1000*a 0 < 203*n ∧ 11196*n^2 < 100000*e := by
  intro n e C a E hn he hα hm hmid hp ht
  have hfiber (f : V → ℕ) : (∑ i, ∑ v ∈ C i, f v) = ∑ v, f v :=
    Finset.sum_fiberwise_of_maps_to (g := fun v => c v) (t := univ)
      (fun _ _ => Finset.mem_univ _) f
  have hs : a 0 + a 1 + a 2 + a 3 = n := by
    simpa [Fin.sum_univ_four, a, n] using hfiber (fun _ => 1)
  have hsym (i j : Fin 4) : E i j = E j i := by
    simp only [E, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [G.adj_comm y x]
  have hdiag (i : Fin 4) : E i i = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hxy
    exact c.valid hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hrow (i : Fin 4) : ∑ j, E i j = ∑ x ∈ C i, G.degree x := by
    unfold E
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have heq : G.neighborFinset x = univ.filter (G.Adj x) := by
      ext
      simp
    rw [← G.card_neighborFinset_eq_degree, heq]
    simp only [Finset.card_filter]
    exact hfiber (fun y => if G.Adj x y then 1 else 0)
  have hsum : (∑ i, ∑ j, E i j) = 2*e := by
    simp only [hrow, hfiber]
    simpa only [e, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using
      G.sum_degrees_eq_twice_card_edges
  have hedges : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = e := by
    simp only [Fin.sum_univ_four, hdiag, zero_add, add_zero] at hsum
    rw [hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2] at hsum
    omega
  have hI : G.IsIndepSet (C 3 : Set V) := by
    intro x hx y hy _ hxy
    exact c.valid hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hd : 1000*a 3 < 356*n := by simpa only [Set.ncard_coe_finset] using hα _ hI
  have h01 := hm (by decide : (0:Fin 4) ≤ 1)
  have h12 := hm (by decide : (1:Fin 4) ≤ 2)
  have h23 := hm (by decide : (2:Fin 4) ≤ 3)
  have hw : 6*n*(a 1+a 2+a 3)*(n^2/50+1) + 4*a 0^2*e ≤ n^2*e := by
    apply weighted hs hedges (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    · exact hp 1 2 (by decide) (by omega) (by omega)
    · rw [hsym 1 2]
      exact hp 2 1 (by decide) (by omega) (by omega)
    · exact hp 1 3 (by decide) (by omega) (by omega)
    · rw [hsym 1 3]
      exact hp 3 1 (by decide) (by omega) (by omega)
    · exact hp 2 3 (by decide) (by omega) (by omega)
    · rw [hsym 2 3]
      exact hp 3 2 (by decide) (by omega) (by omega)
    · exact ht 0 1 2 (by decide) (by decide) (by decide) (by omega) (by omega)
    · rw [hsym 1 2]
      exact ht 0 2 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    · exact ht 0 1 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    · rw [hsym 1 3]
      exact ht 0 3 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    · exact ht 0 2 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    · rw [hsym 2 3]
      exact ht 0 3 2 (by decide) (by decide) (by decide) (by omega) (by omega)
  rw [show a 1+a 2+a 3 = n-a 0 by omega] at hw
  exact window (by omega) (by omega) (by omega) he hw

end SparseFour

/-! A sufficient two-neighborhood condition under the independent-triple
hypothesis from @bigdegenenergy's #301567. The induced edge count conversion
is adapted from their two_mul_induce_edgeSet_ncard in that reduction. -/

namespace SparseNonedge
open Finset

variable {V : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma count (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ x ∈ S, #(S.filter (G.Adj x)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

private lemma row (R : Finset V) (v : V) :
    let S := R.filter fun x => ¬ G.Adj x v
    2 * (G.induce (S : Set V)).edgeSet.ncard =
      ∑ x ∈ R, ∑ y ∈ R.filter (G.Adj x), if ¬ G.Adj x v ∧ ¬ G.Adj y v then 1 else 0 := by
  intro S
  rw [count]
  unfold S
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : G.Adj x v
  · simp [h]
  · simp only [h, not_false_eq_true, if_true, true_and, ← Finset.card_filter,
      Finset.filter_filter]
    congr 1
    exact Finset.filter_congr fun _ _ => and_comm

private lemma average (hTF : G.CliqueFree 3) (R : Finset V) :
    let d := fun x => #(R.filter (G.Adj x))
    let S := fun v => R.filter fun x => ¬ G.Adj x v
    (∑ v ∈ R, 2 * (G.induce (S v : Set V)).edgeSet.ncard) +
      2 * (∑ x ∈ R, d x ^ 2) = ∑ x ∈ R, d x * #R := by
  classical
  intro d S
  let keep := fun x y v => if ¬ G.Adj x v ∧ ¬ G.Adj y v then (1:ℕ) else 0
  have one (x y : V) (h : G.Adj x y) :
      (∑ v ∈ R, keep x y v) + d x + d y = #R := by
    simp only [d, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ R, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hx : G.Adj x v
        · have hy : ¬ G.Adj y v := fun hy => hTF {x,y,v}
            (SimpleGraph.is3Clique_triple_iff.mpr ⟨h,hx,hy⟩)
          simp [keep,hx,hy]
        · by_cases hy : G.Adj y v <;> simp [keep,hx,hy]
      _ = _ := by simp
  have src : (∑ x ∈ R, ∑ _ ∈ R.filter (G.Adj x), d x) = ∑ x ∈ R, d x ^ 2 := by
    simp [Finset.sum_const, smul_eq_mul, d, sq]
  have dst : (∑ x ∈ R, ∑ y ∈ R.filter (G.Adj x), d y) = ∑ x ∈ R, d x ^ 2 := by
    rw [← src]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y x]
  have hs : (∑ v ∈ R, 2 * (G.induce (S v : Set V)).edgeSet.ncard) =
      ∑ x ∈ R, ∑ y ∈ R.filter (G.Adj x), ∑ v ∈ R, keep x y v := by
    simp_rw [show ∀ v, 2 * (G.induce (S v : Set V)).edgeSet.ncard =
      ∑ x ∈ R, ∑ y ∈ R.filter (G.Adj x), keep x y v from row G R]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hs, two_mul (∑ x ∈ R, d x ^ 2), ← add_assoc]
  conv_lhs => lhs; rhs; rw [← src]
  rw [← dst]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ _ ∈ R.filter (G.Adj x), #R := by
      exact Finset.sum_congr rfl fun y hy => one x y (Finset.mem_filter.mp hy).2
    _ = _ := by simp [d]


/-- Removing one vertex pays for its degree among the remaining vertices. -/
private lemma erase_cost [DecidableEq V] (S : Finset V) {y : V} (hy : y ∈ S) :
    (G.induce ((S.erase y : Finset V) : Set V)).edgeSet.ncard + #(S.filter (G.Adj y)) =
      (G.induce (S : Set V)).edgeSet.ncard := by
  let A := S.erase y
  have h0 : S = insert y A := (Finset.insert_erase hy).symm
  have hy' : y ∉ A := Finset.notMem_erase y S
  have hd (x : V) : #(S.filter (G.Adj x)) =
      #(A.filter (G.Adj x)) + (if G.Adj y x then 1 else 0) := by
    rw [h0,Finset.filter_insert]
    by_cases h : G.Adj y x
    · rw [if_pos h.symm, if_pos h, Finset.card_insert_of_notMem]
      exact fun bad => hy' (Finset.mem_filter.mp bad).1
    · simp only [if_neg (mt SimpleGraph.Adj.symm h), if_neg h, add_zero]


  have he := Finset.sum_erase_add S (fun x => #(S.filter (G.Adj x))) hy
  rw [← count G S] at he
  have hs : (∑ x ∈ A, #(S.filter (G.Adj x))) =
      2 * (G.induce (A : Set V)).edgeSet.ncard + #(S.filter (G.Adj y)) := by
    simp_rw [hd]
    rw [Finset.sum_add_distrib, ← count G A, ← card_filter]
    simp
  change (G.induce (A : Set V)).edgeSet.ncard + _ = _
  rw [hs] at he
  omega

private lemma pick (hTF : G.CliqueFree 3) (R : Finset V) (n : ℕ)
    (hR : R.Nonempty) (hr : 5 * #R ≤ 3 * n)
    (hd : ∀ x ∈ R, 10 * #(R.filter (G.Adj x)) ≤ n) :
    ∃ v ∈ R, 50 * (G.induce (↑(R.filter fun x => ¬ G.Adj x v) : Set V)).edgeSet.ncard ≤ n ^ 2 := by
  let d := fun x => #(R.filter (G.Adj x))
  let S := fun v => R.filter fun x => ¬ G.Adj x v
  let e := fun v => (G.induce (S v : Set V)).edgeSet.ncard
  have hv : (∑ v ∈ R, 2 * e v) + 2 * (∑ x ∈ R, d x ^ 2) =
      ∑ x ∈ R, d x * #R := average G hTF R
  have hb : 25 * (∑ x ∈ R, d x * #R) ≤
      (∑ _ ∈ R, n^2) + 50 * (∑ x ∈ R, d x ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 : 10 * d x ≤ n := hd x hx
    have h2 := Nat.mul_le_mul_left (d x) hr
    zify at h1 h2 ⊢
    linarith only [h2, mul_nonneg (show (0:ℤ) ≤ n-10*d x by omega)
      (show (0:ℤ) ≤ n-5*d x by omega)]
  by_contra! h
  have ht : (∑ _ ∈ R, n^2) < 25 * (∑ v ∈ R, 2 * e v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hR fun v hv => by
      change n ^ 2 < 25 * (2 * e v)
      rw [← mul_assoc]
      exact h v hv
  omega

/-- Under the independent-triple bound, a single nonedge covering at least
two fifths of the vertices by its two neighborhoods gives a sparse half. -/
private theorem sparse_half [Fintype V] (hTF : G.CliqueFree 3)
    (ht : ∀ a b c, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    {a b : V} (hab : ¬ G.Adj a b)
    (hp : 2 * Fintype.card V ≤ 5 * (G.neighborSet a ∪ G.neighborSet b).ncard) :
    ∃ U : Set V, Fintype.card V ≤ 2 * U.ncard + 1 ∧
      50 * (G.induce U).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let n := Fintype.card V
  let P := G.neighborSet a ∪ G.neighborSet b
  let R := univ.filter fun v => ¬ G.Adj a v ∧ ¬ G.Adj b v
  have hR : R.Nonempty := ⟨b, by simp [R,hab]⟩
  have hsurv (W : Set V) (S : Finset V) (hS : (S : Set V) = Wᶜ) :
      #S + W.ncard = n := by
    rw [← Set.ncard_coe_finset, hS]
    simpa only [n, Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard W
  have hs : #R + P.ncard = n := hsurv P R (by ext x; simp [R,P])
  have hsize (v : V) (hv : v ∈ R) :
      n < 2 * #(R.filter fun x => ¬ G.Adj x v) := by
    obtain ⟨_,hav,hbv⟩ := mem_filter.mp hv
    have hv' := ht a b v hab hav hbv
    have hk := hsurv (P ∪ G.neighborSet v) (R.filter fun x => ¬ G.Adj x v)
      (by ext x; simp [R,P,G.adj_comm x v])
    change 2 * (P ∪ G.neighborSet v).ncard < n at hv'
    omega
  change 2*n ≤ 5*P.ncard at hp
  have hd (v : V) (hv : v ∈ R) : 10 * #(R.filter (G.Adj v)) ≤ n := by
    have h := hsize v hv
    have hk := Finset.card_filter_add_card_filter_not (s := R) (p := fun x => G.Adj x v)
    rw [show R.filter (G.Adj v) = R.filter (fun x => G.Adj x v) by
      exact Finset.filter_congr (fun x _ => G.adj_comm v x)]
    omega
  obtain ⟨v,hv,he⟩ := pick G hTF R n hR (by omega) hd
  refine ⟨↑(R.filter fun x => ¬ G.Adj x v), ?_, he⟩
  rw [Set.ncard_coe_finset]
  exact (hsize v hv).le.trans (Nat.le_succ _)


end SparseNonedge

namespace SixTest

/- Encode a graph on positions 0,…,k−1 by one bit per unordered pair.
For i<j, bit j*(j−1)/2+i records adjacency. Each f is a signed table
of 21-bit entries with offset 2^20. Within a fixed root pattern, divide
the graph code by 2^(number of root pairs) to index the table.
The b terms are nonnegative combinations of outer products. -/
private def wtL (x : ℕ) : ℤ :=
  if x = 0 then 107786000000000000 else if x = 30 then 463671000000000000 else 0

private def wtT (x : ℕ) : ℤ :=
  if x = 88 then 1976338000000000000 else if x = 232 then 8020825000000000000 else if x = 592 then 1372270000000000000 else 0

private def wtR (x : ℕ) : ℤ :=
  if x = 24 then 76747000000000000 else if x = 56 then 1211437000000000000 else 0

private def f7 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000400001bd3ab560788000037a7560000156078800005581e2ac0f19770e800004000020000100000800003e54e211738fd06b80000422e71f2a70fd06b800003f41adfa0d6bc788 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f11 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000040000200001510508000040000200000aefb0800005441415df61000008000040000200001000008000020026a000010c3d780000400002ffeccf3c2980000430f5de785300000 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f20 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000400002000012c9108000040000200000d36f0800004b2441a6de100000800004000020000100000800004fd0be000009787b80000400001817a3687858000025e1eed0f0b00000 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f23 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000040000209af752d8a800004135ee0000152d8a8000054b62aa5b159a19a80000400002000010000080000487a5dfe61ce1499800003fcc3a43d2ee149980000385265c2932d0396 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f24 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000400000ed6a0e009f800001dad4200000e009f8000038027dc013f3b6c8800004000020000100000800004ba4167f7b10e8ba800004fef625d20b0e8ba8000043a2ea1d174e0b08 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f31 (x : ℕ) : ℤ :=
  ((((0x800004000020000100000800004000028a008c0a1c8000051401200000c0a1c80000302871814386d23a80000400002000010000080000427bf19088cf804f8000032111a13df8f804f800003e013df009f4c138 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bpsd2_1 (x y : ℕ) : ℤ :=
  if x % 2 = 1 then
    383179 * f7 x * f7 y +
    831669 * f11 x * f11 y +
    270897 * f20 x * f20 y +
    1442922 * f23 x * f23 y +
    819261 * f24 x * f24 y +
    566007 * f31 x * f31 y
  else 0

private def f8 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000400002000013fdad8000040000200000c0253800004ff6b5804a7000008000028e942b8b610000051d28304a3a00000ee1e5ae2d84000027dae511e1b800003b879623c3700000 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f13 (x : ℕ) : ℤ :=
  ((((0x8000040000200000a9e47800004000013bb1acacb38000027763600000cacb354f23b2b2cd95966d1fd58b6ecc6e44a372252772c8dc8945ec15ca3451a5428dc8939468a2f60b1a54293b9646950a34a850712b : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f16 (x : ℕ) : ℤ :=
  ((((0x80000400002000014c4418000040000287b20f51fe8000050f64200000f51fea6220bd47f9ea3fcf15b886ec1b4eeb9a775cd173f69dd72c3012a08310784669dd7541061618090784668b9fc1e11a0f08d06acb : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f17 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000040000200001477998000040000200000b88678000051de65710cf00000800002a9b6eab24b000005536dbab8ca00000d0989aac92c000022a39d2f677800003426265ecef00000 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f18 (x : ℕ) : ℤ :=
  ((((0x80000400002000010000080000400002000013b4308000040000200000c4bd0800004ed0c1897a100000800005029897eb3d00000a053121fb0600000ff6475facf400002f027f009b9800003fd91e0137300000 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f19 (x : ℕ) : ℤ :=
  ((((0x80000400002000010b3b280000400002ddf132c09e800005bbe26000012c09e859d94b027a5813d4f5c59f1f844e8e227470e1b2489d1c4e1175d13dcd9bd189d1c3a27ba708bad9bd170d92366f45b37a2f4899 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f22 (x : ℕ) : ℤ :=
  ((((0x8000040000200001000008000040000200001537be8000040000200000ac8428000054def95908500000800002eebea88a0d000005dd7d30234e00000dc9dfa22834000027ee5b236218000037277e46c4300000 : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f30 (x : ℕ) : ℤ :=
  ((((0x8000040000200000bdc968000040000190950b6908800003212a200000b69085ee4b2da4216d210e837f6e4da44727a2393d2993988e4f564a66099010b9f588e4f413202b25330b9f594c9cc2e7d6173eb0591d : ℕ) >>> ((x / 2) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bpsd2_0 (x y : ℕ) : ℤ :=
  if x % 2 = 0 then
    254715 * f8 x * f8 y +
    133654 * f13 x * f13 y +
    499064 * f16 x * f16 y +
    50644 * f17 x * f17 y +
    687463 * f18 x * f18 y +
    1123284 * f19 x * f19 y +
    522894 * f22 x * f22 y +
    1219606 * f30 x * f30 y
  else 0

private def f9 (x : ℕ) : ℤ :=
  ((((0x800001e467200000dc75328967ad7765cfc473b2e6 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f27 (x : ℕ) : ℤ :=
  ((((0x80000712b8200000eeac7c08f8b3341a3e3ceed010 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f28 (x : ℕ) : ℤ :=
  ((((0x8000050e80e0000110fa9385019695d57ee1f32c19 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f36 (x : ℕ) : ℤ :=
  ((((0x800003307d200000f97861b97f2d8a1557a9f3f4eb : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f37 (x : ℕ) : ℤ :=
  ((((0x8000070ee26000011ebc28a8c09f02799f19d0c218 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bu3_2 (x y : ℕ) : ℤ :=
  if x % 8 = 2 then
    3894376 * f9 x * f9 y +
    1517435 * f27 x * f27 y +
    853399 * f28 x * f28 y +
    1870494 * f36 x * f36 y +
    1570232 * f37 x * f37 y
  else 0

private def f10 (x : ℕ) : ℤ :=
  ((((0xae1ced05e1a82f0d6d6d7a0bc35b5b5edadaecfdd8 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f15 (x : ℕ) : ℤ :=
  ((((0x9b634d5bd6eadeb766c43ab7add9b10ecd886d0b84 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f29 (x : ℕ) : ℤ :=
  ((((0x5ef70a8f12d47896a061951e25a8186540c332fdb9 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bt3_0 (x y : ℕ) : ℤ :=
  if x % 8 = 0 then
    146035 * f10 x * f10 y +
    666053 * f15 x * f15 y +
    270839 * f29 x * f29 y
  else 0

private def f12 (x : ℕ) : ℤ :=
  ((((0x800001d4d5315959000008000059aa3d32ae300000 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bu3_0 (x y : ℕ) : ℤ :=
  if x % 8 = 0 then
    399335 * f12 x * f12 y
  else 0

private def f14 (x : ℕ) : ℤ :=
  ((((0x800001cac2a00000a37758000028ddd729c351295a : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bd3_3 (x y : ℕ) : ℤ :=
  if x % 8 = 3 then
    1596294 * f14 x * f14 y
  else 0

private def f21 (x : ℕ) : ℤ :=
  ((((0x8000040000200000e930080000427b6e000013e8e080000400001ec24b9ef758b68018422d82e4100000 : ℕ) >>> ((x / 64) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bpsd4_12 (x y : ℕ) : ℤ :=
  if x % 64 = 12 then
    1579131 * f21 x * f21 y
  else 0

private def f25 (x : ℕ) : ℤ :=
  ((((0x800005ec36909e4d00000800002bd1bea172300000800002bd1bea172300000800004a1631af4e900000 : ℕ) >>> ((x / 64) * 21)) % 2097152 : ℕ) : ℤ) - 1048576
private def f32 (x : ℕ) : ℤ :=
  ((((0x800004f59ca7ace48aa22800002ed2957694b570a9800002ed2957694b570a9800004a140e50a06e0578 : ℕ) >>> ((x / 64) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bpsd4_1 (x y : ℕ) : ℤ :=
  if x % 64 = 1 then
    1215164 * f25 x * f25 y +
    261734 * f32 x * f32 y
  else 0

private def f26 (x : ℕ) : ℤ :=
  ((((0x34105d118ceee7a8f0d83bb9ea3c360d9317301605 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bd3_0 (x y : ℕ) : ℤ :=
  if x % 8 = 0 then
    836521 * f26 x * f26 y
  else 0

private def f33 (x : ℕ) : ℤ :=
  ((((0x800006acfea00000b7acb800002deb2dcba151cc158000022c2a200000f3f21800003cfc8683750fc472 : ℕ) >>> ((x / 64) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bpsd4_3 (x y : ℕ) : ℤ :=
  if x % 64 = 3 then
    107672 * f33 x * f33 y
  else 0

private def f34 (x : ℕ) : ℤ :=
  ((((0x8000040000380e1951f5b800002e48bd30fcd0ae59 : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bd3_5 (x y : ℕ) : ℤ :=
  if x % 8 = 5 then
    203180 * f34 x * f34 y
  else 0

private def f35 (x : ℕ) : ℤ :=
  ((((0x8000079599600000ce1dd800003c647276074e3b1d : ℕ) >>> ((x / 8) * 21)) % 2097152 : ℕ) : ℤ) - 1048576

private def bs3_3 (x y : ℕ) : ℤ :=
  if x % 8 = 3 then
    1482841 * f35 x * f35 y
  else 0

private def bpsd2 (x y : ℕ) : ℤ :=
  bpsd2_1 x y +
  bpsd2_0 x y

private def bpsd4 (x y : ℕ) : ℤ :=
  bpsd4_12 x y +
  bpsd4_1 x y +
  bpsd4_3 x y

private def bd3 (x y : ℕ) : ℤ :=
  bd3_3 x y +
  bd3_0 x y +
  bd3_5 x y

private def bu3 (x y : ℕ) : ℤ :=
  bu3_2 x y +
  bu3_0 x y

private def bt3 (x y : ℕ) : ℤ :=
  bt3_0 x y

private def bs3 (x y : ℕ) : ℤ :=
  bs3_3 x y


private def bits3 (e01 e02 e12 : Bool) : ℕ :=
  e01.toNat + 2*e02.toNat + 4*e12.toNat

private def bits4 (e01 e02 e12 e03 e13 e23 : Bool) : ℕ :=
  e01.toNat + 2*e02.toNat + 4*e12.toNat + 8*e03.toNat + 16*e13.toNat + 32*e23.toNat

private def bits5 (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 : Bool) : ℕ :=
  e01.toNat + 2*e02.toNat + 4*e12.toNat + 8*e03.toNat + 16*e13.toNat + 32*e23.toNat + 64*e04.toNat + 128*e14.toNat + 256*e24.toNat + 512*e34.toNat

private def bits6 (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 : Bool) : ℕ :=
  e01.toNat + 2*e02.toNat + 4*e12.toNat + 8*e03.toNat + 16*e13.toNat + 32*e23.toNat + 64*e04.toNat + 128*e14.toNat + 256*e24.toNat + 512*e34.toNat + 1024*e05.toNat + 2048*e15.toNat + 4096*e25.toNat + 8192*e35.toNat + 16384*e45.toNat

private def score (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 : Bool) : ℤ :=
  let x := bits4 e01 e02 e12 e03 e13 e23
  let y := bits5 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
  let z := bits4 e01 e02 e12 e04 e14 e24
  wtL x * (100000*(e45.toNat : ℤ) - 22392) +
  wtT y * (50000 - 100000*((e05 || e15 || e25).toNat : ℤ)) +
  wtR x * (if e04 || e14 || e24 || e05 || e15 || e25 then 0 else 100000*(e45.toNat : ℤ) - 16000) +
  bpsd2 x (bits4 e01 e04 e14 e05 e15 e45) * 100000 +
  bpsd4 y (bits5 e01 e02 e12 e03 e13 e23 e05 e15 e25 e35) * 100000 +
  bd3 x z * (25700 - 100000*(e05.toNat : ℤ)) +
  bu3 x z * (40000 - 100000*((e05 || e15).toNat : ℤ)) +
  bt3 x z * (50000 - 100000*((e05 || e15 || e25).toNat : ℤ)) +
  bs3 x z * (50000 - 100000*((e05.toNat : ℤ) + e15.toNat))

private def bad (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 : Bool) : Bool :=
  (e01 && e02 && e12) ||
  (e01 && e03 && e13) ||
  (e01 && e04 && e14) ||
  (e01 && e05 && e15) ||
  (e02 && e03 && e23) ||
  (e02 && e04 && e24) ||
  (e02 && e05 && e25) ||
  (e03 && e04 && e34) ||
  (e03 && e05 && e35) ||
  (e04 && e05 && e45) ||
  (e12 && e13 && e23) ||
  (e12 && e14 && e24) ||
  (e12 && e15 && e25) ||
  (e13 && e14 && e34) ||
  (e13 && e15 && e35) ||
  (e14 && e15 && e45) ||
  (e23 && e24 && e34) ||
  (e23 && e25 && e35) ||
  (e24 && e25 && e45) ||
  (e34 && e35 && e45)

/- The following tables give integer potentials on the triangle-free codes.
firstIndex compresses the five-position prefix, secondIndex includes the
last vertex, and packed stores both a signed coefficient and a selector.
The low bit chooses swap or rotation. Only the checked pointwise identity
and the cancellation in total_negative matter, including for repeated
vertices. No ordering or bijectivity properties of the indices are needed. -/
private def firstIndex (x : ℕ) : ℕ :=
  let k := x / 256
  let p : ℕ := (if k < 2 then
    (if k < 1 then
    0x9300000000000248009100000009000000008f00238008d00230008b00228008900220008700218008500210008300208008100200007f001f8007d001f0007b00000000000000007a0000000003c9e0ee7600000ea7400000e672001c4e06f371b4d86b001a80069001a0006700198ca6431988c2600017cbc5d2e16cb45900160ae562a950a6520000000000000000510000000002813c9c4d00000984b000009449001208e46229108642001040040000fc003e000f4783b1d0e47037000d86a34198c86230000bc5c2d160ac5429000000000000000028000000000138984a240000046220000042200007c3c1d0e06c3419000600017000580015000502612088401e0e00034180b050241007000180a04018080200 else
    0xf60000000000000000f50000000000000000f40000000000000000f30000000000000000f20000000000000000f10000000000000000f00000000000000000ef0000000000000000ee00000000076bb1d6ea00000000000001d2e800000000073b99cae40000000000038c00e200000000070b81bede0000000006eb71b6da0000000006cb61aed60000000000000000d500000000000001a8d300001a4d100001a0cf000019ccd0000198cb0000000ca0000000c90000190c7000018cc50000188c30000184c10000180bf000017cbd0000000000000000bc0000000005dae972b8000016eb6000016ab4002cd64b1582bd5cad002b000ab002a800a9002a14ea652a9146a200285409f4f275389b0026932984ba592a94) else
    (if k < 3 then
    0x56401580055c01560000000000000000000000000000000000000000000000000000000055401540054c015200000000000000000000000000000000000000002a350000029f4e00536994ba552691470000000000000000000000000000000000000051a8b44a1d0a8340004fe7d3d9e4ee75390000000000000000000000000009c4de6d35000000000000000000004d2673298cc25f2e000000000000000000004b6592b954a651270000000000000000000049a4b2491c8a432000000000000000011f0000000008f476391b0000235190000231170045a2b1489c4a23100043c010e00434010c0042e15098441e0d0500412070280c01fefe003f5f8fb7d3e5f0f7 else
    0x183000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1607017f000000000bf5f6f97b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f57900002f17700000000000000000000002ed7500002e973000000000000000000000000000000000000000000000000000000000000000000000000005c80171005c0016f005badb6cb5daad3680059ecd65b258ec56100582bf5eaed72b75a))
  (p >>> ((x % 256) * 9)) % 512

private def secondIndex (x : ℕ) : ℕ :=
  let k := x / 256
  let p : ℕ := (if k < 24 then
    (if k < 12 then
    (if k < 6 then
    (if k < 3 then
    (if k < 1 then
    0x2ec0000ba00002e40000b805b82d816a0b405982c81620b000002bc0000ae00002b40000ac05582a81520a8053829814a0a400000000000a3051028414009f000000000009e04e827013609a000000000009904c025c12c09500000000000940498248122090000000011e08e000023411808b0000000114089000022010e086000000010a084000020c104081000000010007f00001f80fa07c00000000f607a03c81e00ee07600000000ea07403981c80e207000000000de06e03681b00d606a00000000d206803381980ca064000018c00006200001840c005f000017800005d00001700b605a0000164000058000015c0ac055000015000005300001480a2050000013c00004e026813009604a0000124000048023811808a044000010c000042020810007e03e00000f400003c01d80e807203800000dc06c03500000d006603200000c406002f00000b805a02c00000ac05402900000a004e0260000094048023000008804202000f807803a01c00d806803201800b805802a0140098048022010007803801a00c0058028012008003801800a0040018008002000 else
    (if k < 2 then
    0x2a615200000002a2150000053c29c14d000053029614a0000000292148000000028e14600005142881430000508282140000000027e13e000000027a13c09d84e827213809b84d826a1340000000266132000000026213009784b825a12c09584a82521280000000000127000049800012500000000001240918488242120000000000011f000047800011d000000000011c08d84682321180000000000117000045800011500000002281130000448222110000000000010f000043800010d000000021810b000042821210800000000001070000418000105000000020810308104042000ff00000000000fe00003f40000fc00000001f60fa07c83e01ee0f600003d40000f400003cc0000f200003c40000f000003bc1dc0ed00003b00000eb00003a80000e900003a00000e700003981ca0e4000038c0000e200003840000e0000037c0000de06e83701b60da00003640000d8000035c0000d600003540000d406983481a20d0000033c0000ce00003340000cc000032c1940c9000032018e0c600003140000c4000030c0000c200003041800bf00002f817a0bc else
    0x1df00000000001de00000003ba1dc0ed87683b21d800000000001d700000000001d600000003aa1d40e987483a21d000000000001cf00000000001ce00007340001cc0e587283921c800000000001c700000000001c600007140001c40e187083821c000000000001bf00000000001be0de86f03761ba0dc86e036e1b600000000001b500000000001b40d986c83621b00d786b835a1ac00000000001ab00000003541a900000000001a80d3869834a1a400000000001a300000003441a100000000001a00cf867833a19c000000033619a0000000332198000000032e19600006543281930000000324191000000032018f000000031c18d000063031618a0000000312188000000030e186000000030a1840c1860830218000000002fe17e00000002fa17c00000002f617a0bc85e02ee176000000000017500000002e817300005c800017100005c02de16e000000000016d00000002d816b00005a800016900005a02ce166000000000016500000002c816300005880001610b0057c2bc15d000000000015c00000002b615a00005640001580ab85582aa154)) else
    (if k < 4 then
    0x13889c04de26e000000000026d13609ac4d42690000000000000134099c4cc265000000000026413189884c22600000000000000000097c4bc25d00000004b825b00009684b22580000000000000000095c4ac25500000004a825300009484a22500000000000000127893849a24c000000049624a124892048e24600000000000001228910486242000000048224011f88f847a23c000000000000000008ec47423900008e000023700008d846a234000000000000000008cc46423100008c000022f00008b845a22c000000000000011588a8452228000089c00022611288904462220000000000000110888043e21e000087400021c10d88684322180000000000000000085c42c2150000850426212000084442020f0000000000000000083841a20c000082c414209000082040e2060000000000000102881040620210088003fe1fe0fe87f03f61fa00000000000000fc87e03ee1f60fa87d03e61f20f887c03de1ee00000000001ed00000000001ec00000000001eb0f507a43d01e700000000001e600000000001e500000000001e40f187883c21e0 else
    (if k < 5 then
    0x5ea2f40000bcc0002f20000bc45e02ef000000000000000000005dc2ed0000bb00002eb0000ba85d22e8000000000000000000005ce2e60000b940002e41718b885c22e0000000000000000000005be2de0000b740002dc16d8b685b22d8000000000000000000005ae2d60000b545a82d30000b485a22d00000000000000000000059e2ce0000b345982cb0000b285922c80000000000000000000058e2c61628b105862c21608b0057e2be0000000000000000000057a2bc15d8ae85722b815b8ad856a2b400000000000000000acc0002b200000005622b00000abc55c2ad00000000000000000ab00002ab00000005542a90000aa054e2a600000000000000000a940002a400000005462a21508a8053e29e00000000000000000a7400029c000000053629a14c8a6052e29600000000000000000a540002940000a4c5242910000a4051e28e00000000000000000a3400028c0000a2c5142890000a2050e28600000000000000000a140002841418a0850228013f89f84fa27c000000000000000009ec00027a13c89e04ee27613a89d04e6272 else
    0x38b0000e2800038900000000003880000e1c00038600000000003851c20e0c70438100000000003801bf8df86fa37c000000000037b0000de800037900000000003780000ddc00037600000006ea3740000dcc6e437100000006e036f0000db86da36c000000000036b0000da800036900000000003680000d9c00036600000006ca3641b18d886c236000000006be35e1ae8d706b635a0000d640003580000d5c0003560000d540003540000d4c0003520000d440003500000d3c69c34d0000d3000034b0000d286923480000d1c0003460000d140003440000d0c0003420000d040003400000cfc00033e19e8cf067633a0000ce400033819b8cd866a3340000ccc0003320000cc40003300000cbc00032e0000cb400032c0000cac6543290000ca064e3260000c946483230000c886423200000c7c00031e0000c7400031c0000c6c00031a0000c6400031818b8c5862a3141898c486223101878c3861a30c1858c28612308000000000000000000000003071830c146083031810c046002ff000000000000000000000002fe17e8bf05f62fa17c8be05ee2f6))) else
    (if k < 9 then
    (if k < 7 then
    0x4110000000000410000103c00040e000103400040c000000081640a0000000812408203901880a404201900880240000000000003ff0000ff80003fd00000000003fc0000fec0003fa00000000003f90000fe00003f700000000003f61fa8fd07e63f200000000003f10000fc00003ef00000000003ee0000fb40003ec00000000003eb0000fa80003e900000007d03e70000f987ca3e400000000003e30000f880003e100000000003e00000f7c0003de00000000003dd0000f700003db00000007b43d91ec0f5c7ac3d50000f500003d30000f480003d10000f400003cf0000f380003cd0000f300003cb0000f280003c90000f200003c70000f1878a3c40000f0c0003c20000f040003c00000efc0003be0000ef40003bc0000eec0003ba0000ee40003b80000edc0003b61da8ed07663b20000ec40003b00000ebc0003ae0000eb40003ac0000eac0003aa0000ea40003a80000e9c0003a60000e947483a30000e887423a00000e7c00039e0000e7400039c0000e6c00039a0000e640003980000e5c0003960000e540003941c98e487223901c78e3871a38c else
    (if k < 8 then
    0x4860000000000485000121000048300012080004810000000000480000000000047f00011f800047d23e11ec8f44790000000000478000000000047700011d800047500011d00004730000000000472000000000047123811bc8dc46d23611ac8d44690000000000468000000000046700000000004660001194000464000000000046300000008c4461000000000046022f91788ba45c000000000045b000000000045a0000000000459000116000045700000008ac45500000008a845300000008a4451000114089e44e000000000044d000000000044c000000000044b00011280004490000000890447000000088c4450000000888443221110488043f000000000043e000000000043d00010f000043b00010e80004390000000000438000000086e43600010d400043400010cc8644310000000000430000000000042f00010b800042d00010b000042b000000000042a0000000852428000109c000426212909084642200000000004210000000000420000107c00041e000107400041c000000083641a0000000832418000105c82c4150001050826412 else
    0x13e80004f900000000004f800013dc0004f6000000000000000013d49e84f300000009e44f100013c09de4ee000000000000000013b40004ec00000000004eb00013a80004e90000000000000274139c9cc4e500000009c84e327113849c04df000000000000000013780004dd00013700004db00013680004d9000000000000000013609ae4d600013540004d4000134c9a44d1000000000000000013400004cf00013380004cd00013300004cb000000000000026513249904c700013180004c5262130c9844c1000000000000000013000004bf00012f80004bd00012f00004bb000000000000000012e89724b800012dc96c4b500012d09664b2000000000000000012c40004b000012bc0004ae00012b40004ac000000000000025592a89524a8253929894a4a425192889424a0000000000049f000000000049e000000000049d000127000049b000000000049a0000000000499000000000049824b925892a494000000000049300000000004920000000000491000124000048f000000000048e000000000048d000000091848b2451224910487)) else
    (if k < 10 then
    0x568000159c000566000159400056400000000000000000000ac656200015840005602af9578aba55c0000000000000000000000055b0001568000559000156000055700000000000000000000aac5550001550aa65520001544aa054f0000000000000000000000054e000153400054c000152c00054a00000000000000000000a925482a39518a8a5442a19508a82540000000000000000014fc00053e000000000053d00014f000053b000000000000000014e80005390000000a7053700014d8a6a534000000000000000014cc000532000000000053100014c000052f000000000000000014b800052d0000000a5852b29514a4a5052700000000000000001498000525000149000052300014880005210000000000000000148000051f0001478a3a51c000146ca34519000000000000000014600005170001458000515000145000051300000000000000001448000511288143ca1c50d286142ca14509000000000000000014200005070000000000506000141400050400000000000002819408a0250000000000004ff27f13f49f84fb else
    (if k < 11 then
    0xbec5f50000000be85f30000000be45f10000000be05ef0000000bdc5ed00017b0bd65ea0000000bd25e8000179cbcc5e50000000bc85e30000000bc45e10000000bc05df0000000bbc5dd0000000bb85db2ed1764bb05d70000000bac5d52ea174cba45d100000000005d00000000b9e5ce00000000005cd0000000b985cb00017280005c90001720b8e5c600017140005c4000170cb845c100000000005c00000000b7e5be00000000005bd0000000b785bb00016e80005b92dc16dcb6c5b500016d00005b32d916c4b605af0000000b5c5ad0000000b585ab0000000b545a90000000b505a70001698b4a5a4000168cb445a10001680b3e59e0001674b3859b0000000b345990000000b305970000000b2c5950000000b285932c91644b2058f2c71634b1858b2c51624b105872c31614b0858300000000000000000000000582000160400058000015fc00057e0000000000000000000000057d2be15ecaf45792bc15dcaec5750000000000000000000000057400015cc00057200015c400057000000000000000000000ade56e00015b400056c00015acad4569 else
    0x66f000000000066e000000000066d0000000cd866b000000000066a00019a400066800000000006673331994cc8663000000000066200000000006610000000cc065f0000000cbc65d000000000065c000196c00065a0000000cb2658000195ccac655000000000065400000000006530000000ca46510000000ca064f000000000064e000193400064c0000000c9664a3249920c8e6460000000000645000000000064400000000006430000000c84641000190000063f00018f800063d00018f000063b00018e8c726380000000000637000000000063600000000006350000000c6863300018c800063100018c000062f00018b800062d31618acc54629000000000062800000000006270000000c4c6250000000c486230001888000621000188000061f0001878c3a61c000186cc34619000000000061800000000006170000000c2c6150000000c286130001848000611000184000060f3071834c1860b3051824c1060700000000006060000000c0a60400000000006030000000c0460100000000006002ff97f8bfa5fc00000000005fb2fd17e4bf05f7)))) else
    (if k < 18 then
    (if k < 15 then
    (if k < 13 then
    0x6f300000000006f20000000de26f00000000dde6ee00000000006ed00000000006ec3759ba8dd26e83739b98dca6e400000000006e30000000dc46e100000000006e00000000dbe6de00000000006dd0000000db86db00000000006da36c9b60dae6d60000000daa6d40000000da66d20000000da26d00000000d9e6ce0000000d9a6cc0000000d966ca0000000d926c80001b1cd8c6c50000000d886c30000000d846c10000000d806bf0000000d7c6bd0000000d786bb0000000d746b90000000d706b735b1ad4d686b300000000006b20000000d626b000000000006af0000000d5c6ad00000000006ac0000000d566aa0001aa40006a80001a9cd4c6a500000000006a40000000d466a200000000006a10000000d4069f000000000069e0000000d3a69c0001a6c00069a34c9a60d2e6960000000d2a6940000000d266920000000d226900000000d1e68e0000000d1a68c0000000d1668a0001a24d106870001a18d0a6840000000d066820000000d026800000000cfe67e0000000cfa67c0000000cf667a0000000cf267833b99d8cea67433999c8ce2670 else
    (if k < 14 then
    0xece7660000000eca7640000000ec676200000000000003b09d80ebe75e0000000eba75c3ad9d68eb275800000000000000000000eae75600000000007550000000ea875300000000000000001d48ea27500001d3c00074e0001d34e9874b00000000000000000000e9474900000000007480000000e8e74600000000000003a29d10e867420001d0400074039f9cf8e7a73c00000000000000000000e7673a0000000e727380000000e6e73600000000000000001cd4e687330001cc8e627300001cbce5c72d00000000000000000000e5872b0000000e547290000000e5072700000000000003931c94e487233911c84e4071f38f1c74e3871b000000000071a000000000071900000000007180000000e2e7160000000000715000000000071400000000007133891c44e2070f000000000070e000000000070d0000000e1870b0000000e14709000000000070800000000007070000000e0c7053821c0ce04701000000000070000000000006ff00000000006fe0000000dfa6fc00000000006fb00000000006fa0001be40006f837b9bd8dea6f4 else
    0xfac7d50000000fa87d30000000fa47d100000000000000000000fa07cf0001f38f9a7cc0001f2cf947c900000000000000000000f907c70000000f8c7c50000000f887c300000000000000000000f847c13e01efcf7c7bd3de1eecf747b9000000000000000000000007b80000000f6e7b60000000f6a7b400000000000000001ecc0007b20000000f627b00001ebcf5c7ad000000000000000000000007ac0000000f567aa0000000f527a800000000000000001e9c0007a60000000f4a7a43d19e88f427a00000000000000000000000079f0000000f3c79d0000000f3879b00000000000000001e680007990001e60f2e7960001e54f28793000000000000000000000007920000000f227900000000f1e78e00000000000000001e3400078c3c59e28f127883c39e18f0a78400000000000000000000f0678200000000007810000000f0077f00000000000003bf1df4ef877b000000000077a3bc9de0eee77600000000000000000000eea7740000000ee67720000000ee277000000000000000001dbcedc76d0000000ed876b0001da8ed2768)) else
    (if k < 16 then
    0x84f000000000084e000000000084d000000000084c000212c00084a0002124000848423a11908a844421a109082840000000000083f000000000083e000000000083d000000000083c000000000083b41d20e5070837000000000083641aa0d106683200000000008310000000000830000000000082f000000000082e000000105a82c415a0a9052828000000104e826412a09104682200000000008210000000000820000000000081f000000000081e000207400081c40da069032818000205c00081640aa05102681200000000008110000000000810000000000080f000000000080e406a03101680a404a02100e806402a011006802400a000ffe7fe000000000000000000000007fd0000000ff87fb0000000ff47f9000000000000000000000007f83fb9fd8fea7f43f99fc8fe27f000000000000000000000fde7ee00000000007ed0000000fd87eb00000000000000000000fd47e90001fa00007e70001f98fca7e400000000000000000000fc67e200000000007e10000000fc07df00000000000000000000fbc7dd0001f700007db3ed1f64fb07d7 else
    (if k < 17 then
    0x8bb00000000008ba00000000008b900000000008b800000000008b700000000008b645aa2d11668b2458a2c115e8ae00000000008ad00000000008ac00000000008ab00000000008aa00000000008a900000011508a700000000008a6452a2911468a200000000008a100000000008a0000000000089f000000000089e000000113a89c000000113689a000000113289844ba25912a8940000000000893000000000089200000000008910000000000890000000000088f000000111c88d000223000088b445222511088700000000008860000000000885000000000088400000000008830000001104881000000110087f43f21f50f887b43d21e50f08770000000000876000000000087500000000008740000000000873000000000087200021c4000870000000000086f43721b50d886b000000000086a0000000000869000000000086800000000008670000000000866000219400086400000010c6862430a1810be85e000000000085d000000000085c000000000085b000000000085a0002164000858000215c0008560002154000854429a1490a2850 else
    0x920000000000091f000000000091e0000000000000000247400091c48da46923291848ba45922a91400000000000000000000000913000000000091200000000009110000000000000488243d21c90d000000000090c485a42921290800000000000000000000000907000000000090600000000009050000000000000482240d20490100000012008ff47f23f51f88fb000000000000000000000008fa00000000008f900000000008f8000000000000047ba3d91ea8f400023cc0008f2478a3c11de8ee000000000000000000000008ed00000000008ec00000000008eb000000000000047523a51d08e747323951c88e347123851c08df00000000008de00000000008dd00000000008dc00000000008db00000000008da00000000008d900000000008d846ba3591aa8d400000000008d300000000008d200000000008d100000000008d000000000008cf00000000008ce000000119a8cc465a3291928c800000000008c700000000008c600000000008c500000000008c400000000008c300000000008c200023040008c045fa2f917a8bc))) else
    (if k < 21 then
    (if k < 19 then
    0x267533899b00000000000000002669332998000265c00099600026553289930002648000991000264131e98e00000000000004c6a63131698a00000000000004c4a62130e98600026140009844c1a60930298000025fc00097e4bea5f12f697a000000000000000025e52f0977000000000000000025d92ea97400025cd2e497100025c12de96e00025b52d896b00025a92d296800000000000004b3a5992ca96400000000000004b1a5892c29604afa5792ba95c4ada5692b29584aba5592aa9544a9a5492a29500000000000000000000000094f000000000094e000000000094d0000000000000000000000094c4a5a5292929484a3a51928a94400000000000000000000000943000000000094200000000009410000000000000000000128093f00024f800093d49e24ed27493900000000000000000000000938000000000093700000000009360000000000000000000126a934499a4c9262930497a4b925a92c0000000000000000000000092b000000000092a0000000000929000000000000000024a0000927000000124c925492248d244921 else
    (if k < 20 then
    0x2884000a20000000000000050fa87943aa1c0000000000a1b0002868000a190000001430a1750b2855428a1300000000000000002848000a110000000000000000284141ea0e0002834000a0c000282c000a0a0002824000a08000281d40ca0500000000000000002810000a03000000000000050128054009ff00027f80009fd00027f00009fb00027e80009f94fc27dd3ec9f5000000000000000027d00009f3000000000000000027c93e29f000027bc0009ee00027b40009ec00027ad3d49e900027a13ce9e6000000000000000027940009e400000000000004f1a7893c29e0000277c0009de00027740009dc4eda7693b29d84eba7593aa9d400000000000004e9a7493a29d000000000000004e7a73939a9cc00000000009cb4e527253909c700000000009c64e2a7113869c2000000000000000027053809bf000000000000000026f937a9bc00000013769ba00026e53709b7000000136c9b500026d13669b200000000000004d8a6c135e9ae00000000000004d6a6b13569aa00000013529a84d3a69934a9a400000013469a24d0a68133e99e else
    0x152ea9600000000000000002a55528a930000001524a910000001520a8f000000151ca8d0002a31516a8a00000000000000000001512a880000000000000543aa1950aa840000001506a820000001502a8000000014fea7e53ea9f14f6a7a000000000000000000014f2a78000000000000000029dd4eca750000000000a7400000014e6a7200029c4000a7000029bd4dca6d000000000000000000014d8a6b000000000000053529a54d0a670000000000a6600000014caa64000298c000a62530a9814bea5e000000000000000000014baa5c0000000000000000296d4b4a5900000014b0a5700000014aca5500029514a6a5200029454a0a4f0000000000000000000149ca4d0000000000000526292d494a490000001490a47000000148ca45522290d484a4152028fd47ca3d000000000000000028f0000a3b000000000000051d28e5470a370000000000a3600028d4000a340000000000a3351928c5460a2f000000000000000028b8000a2d000000000000000028b1456a2a0000000000a2900028a0000a27000000144ca250002891446a22)) else
    (if k < 22 then
    0x587ac3961ab0c0000000000000585ac29612b080000000000000583ac1960ab040002c0c000b02580ac015feafe00000000000000002bf55f8afb00000000000000002be95f2af800000000000000002bdd5ecaf50002bd15e6af20002bc55e0aef00000000000005772bb55d8aeb00000000000005752ba55d0ae700000000000005732b955c8ae35712b855c0adf56f2b755b8adb00000000000000000000000ada000000000000056cab615aead60000000000ad50000000000ad40000000000ad35692b455a0acf00000000000000000000000ace0000000000000566ab31596aca0000000000ac90000000000ac8000000158eac6562ab11586ac200000000000000000000000ac100000000000005602afd57cabd0000000000abc0000000000abb0002ae8000ab955c2add56cab500000000000000000000000ab40000000000000559aac9562ab00000000000aaf0000000000aae556aab1556aaa554aaa154eaa60000000000000000000154aaa40000000000000551aa89542aa00000000000a9f000000153ca9d0000000000a9c54daa69532a98 else
    (if k < 23 then
    0x2e14000b8400000000000000002e0d704b8100000000000000002e00000b7f00000016fcb7d0002df16f6b7a00000000000000002de4000b7800000000000005bbadd96eab7400000000000000002dcc000b7200000016e2b705b7adb96dab6c00000000000000002dac000b6a00000000000000002da56d0b6700000000000000002d98000b650002d916c6b620002d856c0b5f00000000000000002d78000b5d00000000000005ae2d6d6b4b5900000000000000002d60000b575ab2d556a8b535a92d456a0b4f00000000000005a72d35698b4b00000000000005a52d25690b4700000000000005a32d15688b430000000000b425a0ad0167eb3e00000000000000002cf5678b3b00000000000000002ce9672b3800000000000000002cdd66cb350000001668b330002cc9662b300000000000000597acb965ab2c0000000000000595aca9652b280000000000000593ac9964ab240000001646b22590ac8163eb1e00000000000000002c75638b1b00000000000000002c69632b1800000000000000002c5d62cb150002c50000b130002c49622b10 else
    0x2ff8000bfd00000000000000002ff0000bfb00000017f4bf95fc2fdd7ecbf500000017e8bf35f92fc57e0bef00000000000000002fb8000bed00000000000000002fb0000beb0002fa97d2be80002f9d7ccbe50002f917c6be20002f857c0bdf00000000000000002f78000bdd00000000000000002f70000bdb5ed2f657b0bd75eb2f557a8bd35e92f457a0bcf5e72f35798bcb00000000000000000000000bca00000000000005e4af2178ebc600000000000000000000000bc55e22f0d784bc15e02efd77cbbd00000000000000000001778bbb00000000000000002ee9772bb80000000000000000000176ebb60002ed4000bb40002ecd764bb100000000000000000001760baf00000000000005d72eb5758bab00000000000000000001754ba90002ea0000ba75d32e95748ba300000000000000000001744ba100000000000000002e8173eb9e0000000000000000000173ab9c0002e6d734b990002e6172eb960000000000000000000172ab9400000000000005c9ae49722b900000000000000000000171eb8e5c6ae31716b8a5c4ae2170eb86))))) else
    (if k < 36 then
    (if k < 30 then
    (if k < 27 then
    (if k < 25 then
    0xc6c000000000000000031ac000c6a00000018d2c6800000018cec6600000018cac64631b1898c2c6000000000000000000000000c5f00000000000000003178000c5d00000018b8c5b00000018b4c5900031618aec5600031558a8c5300000000000000000000000c5200000000000000003144000c50000000189ec4e000000189ac4c625b129892c48623b11988ac440000000000000000310c000c4200000000000000003104000c400000000000c3f00030f8000c3d0000001878c3b00030e9872c38000000000000000030dc000c36000000000000000030d4000c340000000000c3300030c8000c310000001860c2f61730b5858c2b000000000000000030a8000c29000000000000000030a0000c270003098000c250003090000c230003089842c20000307d83cc1d00000000000000003070000c1b00000000000000003068000c190003060000c170003058000c1560a304d824c11608303d81cc0d00000000000000003030000c0b00000000000000003028000c090000001810c07000301980ac040000001806c020003005800bff else
    (if k < 26 then
    0x3354000cd40000000000000000334c000cd200000000000000003344000cd0667b33999accc665b329992cc80000000000000000331c000cc600000000000000003314000cc40000000000000000330d984cc10000001980cbf00032f997acbc000000000000000032ec000cba000000000000000032e4000cb8000000000000065bb2d996acb40000001966cb2658b2c195ecae000000000000000032b4000cac000000000000000032ac000caa000000000000000032a5950ca7000329994aca4000328d944ca100000000000000003280000c9f00000000000000003278000c9d000000000000064e326d934c9964c325d92cc9564a324d924c9100000000000000000000000c900000000000000000323c000c8e0000000000c8d0000000000c8c0000001916c8a644b22190ec8600000000000000000000000c8500000000000000003210000c830000000000c820000000000c8164031fd8fcc7d63e31ed8f4c7900000000000000000000000c78000000000000000031dc000c7600000018eac7400000018e6c7200000018e2c7000031bd8dcc6d else
    0x1a80d3f00000000000000000001a7cd3d00034f1a76d3a00034e5a70d3700034d9a6ad3400034cda64d3100000000000000000001a60d2f00000000000000000001a5cd2d69634ada54d29694349da4cd25692348da44d21690347da3cd1d00000000000000000000000d1c0000000000000000346c000d1a00000000000000000000000d1968c345da2cd1568a344da24d1100000000000000000000000d100000000000000000343c000d0e00000000000000000001a1ad0c000342da14d090003421a0ed0600000000000000000000000d0500000000000000003410000d0300000000000000000001a04d0168033fd9fccfd67e33ed9f4cf9000000000000000033e0000cf7000000000000000033d8000cf5000000000000000033d0000cf300000019e4cf100033c19decee000000000000000033b4000cec000000000000000033ac000cea000000000000000033a4000ce800000019cece6672b3919c6ce200000000000000003384000ce00000000000000000337c000cde00000000000000003374000cdc000336d9b4cd900033619aecd6)) else
    (if k < 28 then
    0x1b62db000000000000000000001b5edae0000001b5adac0000001b56daa00036a5b50da70003699b4ada400000000000000000001b46da200000000000000000001b42da00000001b3ed9e0000001b3ad9c6cdb669b32d986cbb659b2ad9400000000000000000000000d9300000000000000000001b24d910003640000d8f0003638000d8d0003630000d8b0003629b12d8800000000000000000000000d8700000000000000000001b0cd850003610000d830003608000d810003600000d7f6bf35f5af8d7b00000000000000000000000d7a00000000000000000001af2d7800035dc000d7600035d4000d7400035cdae4d7100035c1aded6e00000000000000000000000d6d00000000000000000001ad8d6b00035a8000d6900035a0000d676b33595ac8d636b13585ac0d5f00000000000000000001abcd5d00000000000000000001ab8d5b0003568000d590003561aaed560003554000d54000354daa4d5100000000000000000001aa0d4f00000000000000000001a9cd4d0003530000d4b6a53525a90d470003518000d456a2350da84d41 else
    (if k < 29 then
    0x1c32e1800000000000000000001c2ee1600000000000000003855c28e130003848000e110003841c1ee0e00000000000000000001c1ae0c00000000000000000001c16e0a0000000000000704b821c0ee060003814000e04701b809c02e0000000000000000000001bfedfe00000000000000000001bfadfc000000000000000037edbf4df900037e1beedf600037d5be8df300000000000000000001be4df100000000000000000001be0def00000000000006f737b5bd8deb6f537a5bd0de76f33795bc8de300000000000000000000000de200000000000000000001bc2de00000000000ddf0000000000dde0003774000ddc6edb769bb2dd800000000000000000000000dd700000000000000000001bacdd50000000000dd40000000000dd36e93745ba0dcf6e73735b98dcb00000000000000000001b94dc900000000000000000001b90dc70000000000dc60000001b8adc4000370c000dc20003705b80dbf00000000000000000001b7cdbd00000000000000000001b78dbb0000000000dba0000001b72db800036dc000db66dab6d1b66db2 else
    0xe8000000000000000000000000e7f73f39f5cf8e7b73d39e5cf0e7773b39d5ce8e7373939c5ce0e6f00000000000000000000000e6e00000000000000000001cdae6c00000000000000000000000e6b73539a5cd0e677333995cc8e6300000000000000000001cc4e6100000000000000000001cc0e5f00000000000000000001cbce5d0003970000e5b0003969cb2e5800000000000000000001caee5600000000000000000001caae5400000000000000000001ca6e520003944000e50727b939c9ae4c00000000000000000001c96e4a00000000000000000001c92e4800000000000000000001c8ee460003915c88e430003909c82e4000000000000000000001c7ee3e00000000000000000001c7ae3c00000000000000000001c76e3a71cb8e1c6ee3671ab8d1c66e3200000000000000000000000e3100000000000000000001c60e2f000000000000000038b8000e2d00038b1c56e2a00038a5c50e2700000000000000000000000e2600000000000000000001c4ae240000000000000000388c000e22710b881c3ee1e70eb871c36e1a))) else
    (if k < 33 then
    (if k < 31 then
    0x778bbc1ddeeee776bbb1dd6eea774bba1dceee6772bb91dc6ee2770bb81dbeede76ebb71db6eda00000000000000000000000ed900000000000000000000000ed800000000000000000000000ed776b3b55da8ed37693b45da0ecf00000000000000000000000ece00000000000000000000000ecd00000000000000000001d98ecb7653b25d90ec77633b15d88ec300000000000000000000000ec200000000000000000000000ec100000000000000003b00000ebf75f3af5d78ebb75d3ae5d70eb700000000000000000000000eb600000000000000000000000eb5000000000000075a3acdd64eb17583abdd5cead7563aadd54ea900000000000000000000000ea800000000000000000000000ea70000000000ea60000000000ea57523a8dd44ea17503a7dd3ce9d00000000000000000000000e9c00000000000000000000000e9b0000001d34e990000001d30e9774b3a55d28e937493a45d20e8f00000000000000000000000e8e00000000000000000000000e8d0003a30000e8b0003a28000e897443a1dd0ce857423a0dd04e81 else
    (if k < 32 then
    0x3de1eeef760003dd5ee8f730003dc8000f710003dc0000f6f0003db9edaf6c0003daded4f69000000000000000000000000007b43d9deccf657b23d8dec4f610003d80000f5f0003d78000f5d7ae3d6deb4f597ac3d5deacf55000000000000000000000000000000000000f547a9bd49ea2f500000000000f4f7a73d35e98f4b0000000000f4a7a4bd21e8ef46000000000000000000000000000000001e8af440003d0de84f410000001e80f3f0003cf9e7af3c0000001e76f3a0003ce5e70f37000000000000000000000000000000001e6cf3579a3ccde64f310000001e60f2f7973cb5e58f2b0000001e54f297943c9de4cf25000000000000000000000000000003c90000f230003c89e42f200003c7c000f1e0003c75e38f1b0003c68000f190003c61e2ef16000000000000000000000000000003c54000f14789bc49e22f100003c3c000f0e786bc31e16f0a0003c24000f08783bc19e0af04000000000000000000000000000003c0de04f010003c01dfeefe0003bf5df8efb0003be9df2ef80003bdddecef50003bd1de6ef2 else
    0x3fc8000ff17f83fbdfdcfed0000000000fec0000001fd6fea0003fa4000fe87f3bf99fcafe4000000000000000000000000000003f8dfc4fe10003f81fbefde0000001fbafdc0000001fb6fda0003f65fb0fd70003f59faafd4000000000000000000000000007e9bf49fa2fd07e7bf39f9afcc0000001f96fca0000001f92fc87e3bf19f8afc47e1bf09f82fc0000000000000000000000000000000000000fbf7df3ef5f78fbb0000000000fba0003ee4000fb80000000000fb77db3ed5f68fb3000000000000000000000000000000001f64fb10003ec1f5efae0000000000fad0003eb0000fab0000001f54fa90003ea1f4efa6000000000000000000000000000000001f4afa47d1be89f42fa00000000000f9f0003e78000f9d0000001f38f9b7cd3e65f30f97000000000000000000000000000003e58000f950003e51f26f920003e44000f900003e3c000f8e0003e34000f8c0003e2df14f89000000000000000000000000000003e20000f877c33e15f08f830003e08000f810003e00000f7f0003df8000f7d7be3dedef4f79)) else
    (if k < 34 then
    0x1064831c18a0c3060000000000105f000000000105e000000000105d82e416e0b50590000000000000000000000000000000020b105782b41560a90530000000001052000000000105100000020a104f827413609904b000000000000000000000000000004128001049824411e08d04500000000010440000000001043000410800104182040fe07d03d0000000000000000000000000081e40ee07503981c40de06d0350000000001034000000000103381940c606102f81740b605902b00000000000000000000000000000000000102a814c0a204f026000000000102500000020490230000000001022810c08203f01e00000000000000000000000000000000203b01c000406e0350190000002031017000000202d0150000002029013000404a02301000000000000000000000000000000000201f00e806c03201700a0000002013008000000200f006000000200b004801c00a003000000000000000000000000000000003ffc000ffe0003ff5ff8ffb0000000000ffa0000001ff2ff80003fdc000ff60003fd5fe8ff3 else
    (if k < 35 then
    0x870c3821bf0de86ec3721b70da000000000000000043640010d886bc35a1ab0d4869c34a1a30d00000000000000000000000000000000000010cf86743361990cb000000000000086543261910c700000000010c6862c3121870c20000000000000000000000000000000021830c000042fe17d0bd000000000000000042f21770ba00000021730b800042de16d0b50000000000000000000000000000000021690b385942c61610af000000000000085742b61590ab00000021550a9854429e14d0a50000000000000000000000000000042900010a3000428a1430a00000000000000000427e13d09d000427000109b000426a13309800000000000000000000000000000425c00109684ac2521270920000000000000848c24211f08e000423400108c845c22a11308800000000000000000000000000000421e10d08500042121070820000000000000000420610107f00041fa0fb07c00041ee0f50790000000000000000000000000083c41de0ed07583a41ce0e5071000000000000083841be0dd06d83641ae0d5069834419e0cd065 else
    0x8aa454e2a51518a8453e29d14d0000000000000000000000114c8a5c52a2931488a3c51a28b14400000000000000000000000000000450c001142000450628113f0000000000000000000227d13d00044f000113b00044ea2731380000000000000000000000000000044dc00113689ac4d22671320000000000000000000226313000044bc00112e896c4b225712a0000000000000000000000000000044a6251127000449a24b12400000000000000000002247122000448624111f000447a23b11c0000000000000000000000000088dc46a23311888bc45a22b11400000000000000000002227112888c44221f10e886c43221710a000000000000000000000000000000002213108000441e20d10500000000000000004410001103000000220510100044021ff0fe0000000000000000000000000000000021fb0fc87dc3ea1f30f8000000000000000043dc0010f600000021eb0f4879c3ca1e30f00000000000000000000000000000043be1dd0ed00043b21d70ea000000000000000043a40010e8000439e1cd0e500043921c70e2)))) else
    (if k < 42 then
    (if k < 39 then
    (if k < 37 then
    0x473c0011ce00047340011cc00000023971ca00000023931c88e3c71a38b1c48e1c70a3831c00000000000000000000000000000000000011bf00046f80011bd00000000011bc8ddc6ea3731b800000000011b78db46d63691b30000000000000000000000000000000000011b200046c40011b0000000235f1ae00046b63591ab00000023551a900046a234f1a60000000000000000000000000000000000011a500046900011a300000023451a18d0467e33d19d000000233919b8cd466633119700000000000000000000000000000465800119500046500011930004648001191000464231f18e000463400118c000462e315189000000000000000000000000000004620001187000461800118500046100011838c1460630117f00045f800117d8be45ee2f51790000000000000000000000000000045e000117700045d800117500045d22e717200045c62e116f00045ba2db16c00045ae2d51690000000000000000000000000000045a000116700045980011658b2458e2c51618b0457e2bd15d8ae456e2b51598ac455e2ad155 else
    (if k < 38 then
    0x48dc00123600048d4001234000000000000000048ce46523100048c245f22e00048b645922b0000000000000000000000000000048a800122900048a000122700000000000009134896449223911488644121f90f487643921b00000000000000000000000000000000000121a00048640012180000000001217000000242d2150000000001214909c84a42321000000000000000000000000000000000000120f000483800120d000000241920b00000024152090000002411207000481a40b204000000000000000000000000000000000001203000480800120100000024011ff00000023fd1fd00000023f91fb8fd47e63f11f70000000000000000000000000000047d80011f500047d00011f300000000011f200000023e31f000047bc0011ee00047b63d91eb0000000000000000000000000000047a80011e900047a00011e700000000011e600000023cb1e4000478c0011e28f0c7823bf1de0000000000000000000000000000047740011dc000476c0011da00000023b31d800000023af1d600047563a91d3000474a3a31d0 else
    0x4a6c00129a0004a640012980000000000000000000252f2960004a54001294949ca4a523290000000000000000000000000000004a3c00128e0004a3400128c0000000000000000000251728a0004a265112870004a1a50b284000000000000000000000000000004a0c0012820004a04001280000000000000000000024ff27e93ec9f24f727a93cc9e24ef27600000000000000000000000000000000000127500049d0001273000000000000093949c64e126f000000000126e936c9b24d726a00000000000000000000000000000000000126900049a00012670000000000000000499a4cb26400000024c726200049864c125f00000000000000000000000000000000000125e000497400125c000000000000092dc96a4b325800000024af25692ac9524a7252000000000000000000000000000004944001250000493c00124e0000000000000000493649924b0004928001249000492248f246000000000000000000000000000004914001244000490c0012420000000000000920c90247f23e00048f400123c91dc8ea473238)) else
    (if k < 40 then
    0x1311000000262130f000000000130e986cc3261730a00000000013099844c1e60d305000000000000000000000000000000002609303000000260530100000026012ff0004bfa5fb2fc00000025f72fa0004be65f12f70000000000000000000000000000000025ed2f500000025e92f300000025e52f19784bbe5dd2ed00000025d92eb9754ba65d12e70000000000000000000000000000000000012e600000025cb2e40004b8c0012e20004b865c12df0004b780012dd0004b725b72da0000000000000000000000000000000000012d900000025b12d70004b580012d596a4b4e5a52d10004b400012cf9674b365992cb0000000000000000000000000000000025952c900000025912c70004b1a58b2c40004b0e5852c10004b0257f2be0004af65792bb0000000000000000000000000000000025752b900000025712b795b4ad65692b39594ac65612af9574ab65592ab9554aa65512a7000000000000000000000000000004a980012a50004a900012a3000000000000000000025452a10004a8000129f0004a7a53b29c else
    (if k < 41 then
    0x26f937b00000026f537900000000000009bc4dde6ed3759ba4dce6e53719b84dbe6dd36d00000000000000000000000000000000000136c00000026d736a00000000013690004da000136700000000013669b2cd926c73620000000000000000000000000000000026c336000000026bf35e000000000135d0004d7000135b00000026b53590004d626af3560000000000000000000000000000000026ab35400000026a735200000000013510004d4000134f000000269d34d9a64d2e695349000000000000000000000000000000000001348000000268f3460004d140013440004d0c0013420004d040013400004cfe67d33d00000000000000000000000000000000000133c000000267733a0004ce40013380004cdc0013360004cd4001334999ccca66333000000000000000000000000000000000265f32e000000265b32c0004cac00132a0004ca40013280004c9e64d3250004c92647322000000000000000000000000000000002643320000000263f31e0004c7400131c0004c6c00131a98ccc6262f31698acc52627312 else
    0x27c33e000000027bf3de00000000000000004f740013dc0004f6e7b53d90004f627af3d60000000000000000000000000000000027ab3d400000027a73d200000000000000004f440013d09e7cf3a79b3cc9e5cf2a7933c80000000000000000000000000000000000013c7000000278d3c500000000000009e24f0e7853c100000000013c09dfcefa77b3bc0000000000000000000000000000000027773ba00000027733b800000000000000004ede76d3b500000027693b30004eca7633b000000000000000000000000000000000275f3ae000000275b3ac00000000000009d5ceaa7533a8000000274f3a69d2ce927473a20000000000000000000000000000000000013a1000000274139f00000000000000004e7a73b39c0004e6c00139a0004e66731397000000000000000000000000000000000001396000000272b39400000000000009c9ce4a7233900004e3c00138e9c6ce3271738a000000000000000000000000000000002713388000000270f38600000000000000004e167093830004e0a7033800004dfe6fd37d))) else
    (if k < 45 then
    (if k < 43 then
    0x144c000000000144b0000000000000a2551268914470005118001445a22510e885441000000000000000000000000000000000001440000000000143f0000000000000a1f50f687943ba1d50e6871437a1b50d686943300000000000000000000000000000000000143200000000014310000000001430a17d0ba85b42c000000000142ba1550a685142700000000000000000000000000000000000142600000000014250000002849423a11508684141f000000283d41da0e506e83541900000000000000000000000000000000000141800000000014170005058001415a0a504e825411000504000140fa07503681940b00000000000000000000000000000000000140a0000000001409a04501e80d405a02500e805401a004ffe7fd3fd9fe4fee7f53f90000000000000000000000000000000027f13f700000027ed3f500000000000000004fd00013f300000027e53f10004fc27df3ee0000000000000000000000000000000027db3ec00000027d73ea00000000000000004fa40013e800000027cf3e69f2cf927c73e2 else
    (if k < 44 then
    0x530297f4be000000297b4bc00052ee9754b900000029714b700052da96b4b4000000000000000000000000000000000000000a59d2ca9634b0000000295f4aea56d2b29574aa00000029534a8a53d29a94b4a4000000000000000000000000000000000000000000528e9454a1000528000149f000527a93b49c000526c00149a0005266931497000000000000000000000000000000000000000a4b52569294930005248001491a48523e91d48d000523000148ba455226911487000000000000000000000000000000000000000000521a90b484000520e90548100052028ff47e00051f68f947b00051ea8f3478000000000000000000000000000000000000000a3bd1da8eb474a39d1ca8e3470a37d1ba8db46ca35d1aa8d3468a33d19a8cb46400000000000000000000000000000000000146300000000014620000000000000a30d1828bf45e000000000145da2e516e8b545900000000000000000000000000000000000145800000000014570000000000000a2b51568a945300000028a5451a28513e89d44d else
    0xa94d4a2a4f526000000000152500054900015230000000001522a90d482a3f51e0000000000000000000000000000000000000000005476a3951b000000000151a00054640015180000002a2f5160005456a29513000000000000000000000000000000000000000a895446a2150f000000000150e000543400150c0000002a1750aa84d422a0f5060000000000000000000000000000000000000000005416a09503000540800150100054000014ff00053f80014fd00053f29f74fa000000000000000000000000000000000000000a7cd3e29ef4f600053d40014f400053cc0014f200053c40014f0a77d3ba9db4ec00000000000000000000000000000000000000000053ae9d54e900053a00014e700053980014e500053929c74e200053869c14df000000000000000000000000000000000000000a6f53769b94db00053680014d900053600014d7a6b53569a94d3a6953469a14cf000000000000000000000000000000000000000a6753369994cb00000000014caa64d32298f4c600000000014c5a62530e9854c1)) else
    (if k < 47 then
    (if k < 46 then
    0xac95646b2158f000000000158e000000000158dac6562eb15589ac4561eb0d585000000000000000000000000000000000000000ac2560eb0558100000000015800000002aff57e000000000157dabe55eeaf557900000000000000000000000000000000000000000055e2aef5760000002aeb5740000002ae75720000002ae357000055beadd56d000000000000000000000000000000000000000ab655aead55690000002ad15670000002acd5650000002ac9563ab15586ac155f000000000000000000000000000000000000000000557aabb55c000000000155b0000002ab55590005560001557000555aaab554000000000000000000000000000000000000000aa9d54aaa3550000000000154f0000002a9d54d000553000154baa55526a91547000000000000000000000000000000000000000000551aa8b5440000002a875420000002a8354000054fea7d53d00054f2a7753a000000000000000000000000000000000000000a9cd4e2a6f5360000002a6b5340000002a67532a98d4c2a5f52ea96d4b2a5752a else
    0x57f40015fc0000002bf75fa0000002bf35f8afbd7dabeb5f4af9d7cabe35f000000000000000000000000000000000000000000057bc0015ee0000002bdb5ec00057aebd55e90000002bd15e7000579abcb5e4000000000000000000000000000000000000000000578c0015e20000002bc35e0aefd77abbb5dc0000002bb75daaecd762baf5d600000000000000000000000000000000000000000057540015d4000574eba55d10005742b9f5ce0005736b995cb000572ab935c8000000000000000000000000000000000000000000571c0015c6ae2d712b875c2ae0d702b7f5beaded6f2b775baadcd6e2b6f5b6000000000000000000000000000000000000000adad6d2b675b200000000015b100000000015b000000000015afad756b6b595ab000000000000000000000000000000000000000ad556a6b515a700000000015a600000000015a50000002b495a3ad15686b4159f000000000000000000000000000000000000000acf5676b3959b000000000159a00000000015990005660001597acb5656b29593) else
    (if k < 48 then
    0x2cd166700059980016650005990001663b315986cc165fb2f5976cb965b0000000000000000000000000000000000000000000002cb56590005960001657000595acab654000594c0016520005946ca164f0000000000000000000000000000000000000000000002c9d64d000593000164bb255926c916470005918001645b22590ec856410000000000000000000000000000000000000000000002c8163f00058fac7b63c00058eec7563900058e2c6f63600058d6c696330000000000000000000000000000000000000000000002c65631b1858bec5d62db1658aec55629b14589ec4d625b12588ec45621000000000000000000000000000000000000000000588000161f0000002c3d61d0000002c3961b0000002c356190005862c2f61600000000000000000000000000000000000000000058540016140000002c276120000002c236100000002c1f60eb06d832c1760a00000000000000000000000000000000000000000058240016080000002c0f6060000002c0b604000580ec056010005802bff5fe else
    0x169cb4dda6ad33698b4bda5ad2b694b49da4ad23690b47da3ad1b68c0000000000000000000000000000000000000000000002d1768a0005a240016880005a1c0016860005a140016840005a0ed056810000000000000000000000000000000000000000000002d0167f00059f800167d00059f000167b00059e8001679b3c59deced6750000000000000000000000000000000000000000000002ce967300059c800167100059c000166f00059bacdb66c00059aecd5669))))))
  (p >>> ((x % 256) * 13)) % 8192

private def packed (x : ℕ) : ℕ :=
  let k := x / 96
  let p : ℕ := (if k < 30 then
    (if k < 15 then
    (if k < 7 then
    (if k < 3 then
    (if k < 1 then
    0x7fb2385650ab2d18135c7ddef7e2997ff798e9fe42fd76d78b12e152fc7b8492dc4e133b0c9819ec106028b3998053cdf9ffcc3e280526c3e00000007e9d57ee0204a707d4f7685f5b22257f70d3de05230377e6038f613327f47f46c98dfbbb7637d5ab5b6057a85f847d34b603a5c537f5f4badfbbae097f3258560c5e58f7fcfdc3603f03eb7ee13bb5fb3e5997f3198ba03a5c537f15c20dffd795f7fd3515dfe8772580219a35f9f53277f7276b5fd541837d615a9dff599e37ed882a5f82381d808792ce01ab49182644b8dfdb22ef802bbfb60149b918037b3e60182fad7ff2defe00b71c38019ff76000000080f263ee00ed6578060fb9a00e22f88087391a00ed6568240ef01ff3eb467f6f3365fee382b8046be4600e22f88292ab0a00ed65781b2fd9a009661f806f34ddf5e4b197fb38215ff2163c7fc877fdfcdfc657f4b66fdfe084358044f2ee0151a797f48d4f5fc772467fcd955dff466c47f2aa9060000000 else
    (if k < 2 then
    0x808df4a202dd4c880b095e1fda9b2f80312bb60003cdf7ff7ce05f221e90835b9aae13bbf9983d71fde0397aed80ae699e01290277fff25b1f71be5b80e9cbb60248b5b80cea755f862c5580e9fac601ebd13819d7506012591a80f2afc601f1fc4816fe2e5ff488e37eb1cfd1fdc2fbb7f889d55f260c277f876429cbe4ae68016ffedfe227547e3f2c2de61e7af7a7d416df45c951802a32fde975e53818cf6ddfc86a0b80f4dcc9ff45f0980009a8200e992b7fd6e625fe008158048dab1fe59edf7f8aff42026b6237f802055fe796e17ec2126dfe0081580c681b60086ef88069fbbdfda95538021bbe60166cb17f9ed2160177e537eb5d47a00eeed57dbde215e48e5697dc07b0df885a337e7854adf2d435f7dc117bdfe6f57d7d297f45fd246837eb5bf36019343380862c1e197a6a38042724dfd2e29d7cc2ce1e00388717facfc5e06601047f6cee65fe927447e216e1a0038871809560a604a3fcf7f6b76f6045e52b else
    0x7b906bb5ff1a7297ffa3cd5fd346f18210d6c1fc565b97f8dcb7600c7c2d61817255fe8cb57820e73462ed839d8385544607900258115b97e02d7e7d75da4e0dfd9a6257dbe5955fcd760e7c402f95fcc6cbb7f707a9a00000007fc3e295fa8d74d7e912d9df82a3b77fc3e29560438597ed8efce267d5a180c0557de5bb405801d14ddfd59c34805bc17e00345597fe9fe2a03523ab7d7e6f7200000006cc931de032cd79823f92d603a389b88f2ddf603043a38127080dfd48d3e80c10e8de11bf317fbafdd2000f67f7f04e995f706ae17ebc7c3a01979267ee404720000000797112de048a0a57eab673dfb6c01379c7773607fecf7803b521609344177fdb43a1fe27b8b7f66c165fd11b4b81f3d4adf98a75d7ca22876019067e84f2081e0340a9f80d00729fe5421580a5542e02252538162fa85fea550f807aa1de03935fb8067ae7e0367a197fe8b759fdfff0f7fc96c95fda6d6f7fe4753e00865f27fddba3604d48af)) else
    (if k < 5 then
    (if k < 4 then
    0x80e00e6dffdf36d82bd46b5ff2790a7edaaace02c8ee07f67aa0600cef0a7f4e22f5ffdf36d82634116027d44d81650ade306a0c383b676161f37c7f7e48993602b8a4184ff0e99ee36f9b7f5fe39e0e9e2fb7f973ca614b80f17f85dc7df9e1e157e8e41e603673117e8e41e61ee85f98189170e0a7f0db82d6b63dfe3075f7d5dd846020d4ef80143145fd45e83875a2be20195254827052020c7586980dc6375f69c2c37fb2110dfdfff0f7fb2110e04519067f9e376e051384f7f7ffc3e060f5157ea7c99df9d8ee78093873600865f37fddba36021edb38069d7a204b6d2782595e4a07ab5717d386fe200865f37de106f5f46ce1d7fc4994dfcdd1bf7d35bbcdeb9116b7f75a10df7d16bf801b38e5ff15c2780223b1dfda87ed7f897b4df9ea96785839f7dfe7e3a17b8941edfb58b9b7e8284e5fcb25447f54d19df9b13ae854100fe02ef621801f9376004f9ad801f937602b43697fb77206008ff337ec17116007e4dd else
    0x7c77ef8dfd1758d7eb42375a2fb2237d61a245faf483c7fc602f5ffd8f3d7ffa3cd5fe24f9c7fc69ca5fd0e1d7801fff46020388580fc647dffe8f357f2e09adf62cecf72bbd67dfc3ffd183616f3613cb10d84328905f608aa77f13a0a5f75b65783b2b9e9f89b40787d7c6da195a0ec8267aafdf4b2c0b7d891906127e2167c7f925df09f7d17d7e26c5f952f837e3cf745fc168d77f7b300606d93017f02aa25f9dc47d7d0be0f5ee7e95b7e855b05fa748cb7e0d68c601c446f86f3ac8e031b869806d7a26034a0ef7e976b8e007e4dd7f6ee405e4165328047f995ec6ce0980829445f5c65857fb079f5ffdf150817f4f9a006d5317ba62701ffe8f3582427fe60309f6581f26af611c445680d43ad60309f657f7fbf160198af980c27d9600ca4c17fbc6cda0537e9b80561f7def5533980f395c9fc86ff680329302003b6457f58124e01c09d5806ca685fec91027fa2dfc6000e31f7dfe47e5fb21f3180e20f2e010475b) else
    (if k < 6 then
    0x7c7c4efdf91f8727f666f8600861e780df6836107db6184666d8e2a61773847c91de0be742982074d5209c209f7f50d589f5f99387c610239fb407e57f78abb5fe28e3b7cde4959fa5348d80f972e6022cf1381d9bf35ea82da4808b3c4df746e9880f972e6022cf1381d9bf31e9ebe7b7fea150e011f1bb7f530669f90c5658047c6ee027910d7fea150e03ec9b87f347c01fe934738b1623ce249bfb1861a6cd62452b57861bad361ec05838268bf76093c3a9852a41c5f5e9a557e675355f246cb37eb689b1f7834547d9ffa9df6eab1a7e35bb69f80ba63807db8460339d9b80cedbfe01f6b63807db8420339d9a80cedbfa03d3b9a807db8420339d9a80cedbf9fa3ae357fe54c5e00858337fe1c62605bc0767fe54c5dff858257fe1c625fdb31677fe54c5df9b72a4804696e9fed598183c2c6e20fed56670f69daa090217082705d6209c1759848cda05f637d6b7daa1be5fc95a2788a33701f97b3fb9358dc220000000 else
    0x80f5c2bde969be77e3251d9fff25c37e9c5f75ff67bf58aeb5741f90513e7effa9b5fde3079809d64f6ab8cac98232b4f607c2ea88268bf72027593d81f0baa609a2fdd7f6f74a5ffb83177f78ada9f5be6607f209209fec84427d5f4f21fb34749805c869e0a35bb880c79e2e01721a781a7ea7e0316c8780aded5e01721a7814dc4b6044039980319ee5ff0b1ad7fb84055fdfd7e17f2131b200623958a107bfe00c67b97f556331fed293d8262e206080902d8097fb2dfa4f60c79eca11a059c66d8097fb2a00d95aa80c20dd5fbcb58d7fdf4cfdfdfa4f5844b1185fcc9cdd7fd43316005ddf07fc6f12e01518a18481104e146b359855f8ea60373c258474c58e2d3251880dcf0960a005597f6aab79febc0107da3a341fed7f247f213045ffd2b267e7112adfc84c118138c23e0c941037faad045fb2241683ae5bca03ef74180846ff6034d4cf805eb64a02d2afd7f45afb5fd1f7007f675ae60021ce17fed7386013ae4e))) else
    (if k < 11 then
    (if k < 9 then
    (if k < 8 then
    0x864f32adf81838f7971d1ddfc7b1897fbf825e01d0ea3756b265dfecebf17adac905f7ae909803a40f2063c59e81631651f9e6c1b7812030a00e903d7e4c15be020fef48165473dfe762968019b9760092a95809afbbe0066e5d82e43e35d8596e282e43e35f40bd4c82c901160b90f8d82e43e35e110bfb80be2446000332784fbca59fbe0e738128c3060b59812816e04ddf98711585d4e8ae0a4bc9b81f0baa21341a078268bf722fc784683ca89360728f057fb2110e0338a0583489939e78bdeb7fe40751fea01647df13d35fc808337ce889c201b83b380652f1e076f2b17fe3021603be36182ddf26603cee5f7bd20c320185c4b70b6d85606af0307c40132e03e96be7f282a060060daf7f472325fd4eb787b9e1775ffbac8383a14009fb522337fd8c2520494f1886c470a9fee045f7d83e60dffeba8c80a22c85fdaa33881d631d5ff48c17806358e603ef7d1810927c611f1a5e80f5c2be03f046880da859e08a09c9 else
    0x7fbd639a006236b7fc69ca202cd7ff7e3ab035fa31a81943ea65e08d7613816e3fd600a32ce898d7aa5fe67b46815f505dfe4b7517864955e016f6a081d77bedfd7bb4180c3c48dfcc2fc380658d56012e7407f7f64b600bd72383caf02e00668d980e276a5fbdf83183cbaa4df4bf78580b5e2d5fab04a89bd1b6ee037c8a58777a37611d94c981172685fe201dd82a3c9cdfe201dd852d5ba604bf6ef81172685f7c646f8107671e0383692820768d5ff6d9c881f0d786016003680902885fc6221d7f6027460154fe680056f7a05f97538007b02602592c97f4efa45fc6dd1180b779d5fdf458d7ff3fd95fd9599b7ef3395a027b62d8583c28200252db8c26bb72022f34f80162a8208a856f81c19965f4c68387fe35ff600bfe6f803c39ca13f8da4802c69f9ec74261807059ca0c9fd5e80d998f600a2bb1801f8225ed12af88013c79dfccdfac7f7a217a10b0cc782ca986602fe9b18175b86e1ed606b8096176601f8ed2) else
    (if k < 10 then
    0x7d9ae35dfe935ee7ea8dde9fd54b057e52cd560382ea67fd305fe0426b4379b6f0ee0283ea67c4e0d5df956513818fbf65fca7b898076f6fdfeecdd27fd66e0dff1e3da804b33b5fe78dda80f007adfe1bbb18023d3be01a75e9825dbf5e024cbe97dad51b5fe8d17680922339ffebd5a7fa345de0337be57ee43751fd7a1907ef4cb9a0dbd1c97ef34779fcfabec7efd4c3a002fb277f81c2c9ffcff088022de6e03cff297c18bafdf5811517f210cf9fd7b8ac7fe42e3dfe888aa7f210cfe03cff28779e0da1ff1806d665ef0b1eb680037f3a4789fe2275580b7ad2e03758dd80716145fa0c4467cce8a3a00a8cbf8227681205a16dd8009ce2dfe5d64d9e9a6f25f4f81597f3b110e2ec43ef805bd665feb2ec375e0c035f207f7580a3b8de00cf2e57de9e601ffc26707ec1bb9e00e0ab3805565c5faf7de37fb739c1fdada107fe64f35ee1673f7f7f89620119ea07e92f225de59af6a919012600cd0c374f1dd2602dc60f else
    0x855009160757fdf80e6d985f9119c780b3017e03f96ab81300385fd9cb0d8017957a021d86779a416b2051945d7fa0c055f12209964754509f6a709d7c3c8869f55c8d77f3cfc4e04b60a37da6a68de54cac07ea2c1be01d93ee7c52d74df1c52977db868b5f5b08647e6c3dc9fd8a3cc80b3e4e60e3797c7df3d74dffc77f9801249e5ff0702f7f643666000c9ba7d3ee5d1ff303f97dfb50aa006d53081e538e1fcb0dc87f65a4e6028b9e37f14e45dfe9be53820a526602354fb7f358c6e04180a07f2a8271fc4b60c79be6ea1f773b647c156eb202043ea8000000200000008366a52602973677fc12255f9c5781816135061d54cda80f37ce20254aa27db3f2cdfed9a5c7eb80969fe634c081beed2a000000080000002000cf17808a224a00d920580b1f62a0465475808a224a04c8c817fdc5746030b35580acbe621106db180d49245fb110c180bf6a7a0a119ac8000000200000007df73715feb968d7ea644d9ff3728a)) else
    (if k < 13 then
    (if k < 12 then
    0x82baec85ffef11b7f51bf3a05c199898656b39eed37cb86be1bd5e20dee47f5f4785dd5462b7a271941e2524c6850ecfa5e5a29ff85b0654dd97651574e542b5d71eeaf77c02e11ebbdd7a7b037391ec771378699d691e4f933171cbac560127297809cf922008ff327fc69ca602e14487fbe3d7da5f93cb80e6c7020a5a8ed8000000200000008278d3be06becbd80eebc9dfc6115b80fe775dfa5d63581e4676dfe13d448038a1e5f772b0c8038a1e1fecf9c78000000214e7e017f0d9f62015b6d97f2c1faa00dd461808b33ca05de0b97fbd639a0775b887fbd639dfbe04867fbd639e02507ba8063e13e0000000815c249e05ccdf9803bfad60b5542b83616f9df3d456f7ef2c7820a608db8359d6a5fe22e19800230b9f7e77e98779d429fc005f17ee8040e08b7aa38117cd4e0494cf982a5a1f5e5f152d7fe763ae176292d7bbd61460761f837e77cc020b3232b7ecc70ca0bb87c87b2a8f8e0134c33821207ee07da672 else
    0x80080b1611fe583813e9845fde602981401be5fefae8882a02a95fec1213809bc089fca2b0a7fbcf692007a4f0a8d5f7b1fb992ab7c0cd0ae0ce222581b9fcba48225ec74cab34e39ff24a83548545fae2ddf82bf293df30b8927fbca519ffb499b7f8c68d5fef80b68005eea1f3989eb7e0c6f461b0d41184d17ee606caf5785285a45fa3dbc1886078b5ffd2c258205f11606a757c80b750c2027e6e67fda6451d6a4b787f3bbcf5e9e216f8993cfc9eb2a467808c26add75c7bf808c26adfd140d37d80ff0e2aa29ba80eaea3e00a78d17e48910632e408a7e1309a9fca78af7f7a38a5fffc0d27c6a80de01fa6fb895de37609c175882705d620b4a7a582705d65fcb84398011a2bdf8e44fb93baa9d9dee301e8000000200000007fc67216061aa2c8023fcce00860847fa20629ff1a7297ffefc2e0f0b62b7ee0378606b97de7fcc0fe606f478985128e8e0adcb1981e7531dfef5dc383224b25e94770781e7531a16f61f5) else
    (if k < 14 then
    0x84313775ff427a87ff5f53e0dd282b7fd34715f9a344183104735fdfdf347fa1fbcdd3c7b827fb4566e01fa39f8298b83e0e527cc80f5c2be078860f80f5c2bdff619417f7f8966058df687f7f89667a313c07c7e2761fd472f57f7f8965f8698dd83e1754601eb58381f0baa200366dd81f0baa5fd9dcb984003872002f5f87e1359c1fb103a87e9eca05f4fa2f57d83b2a6559c17886c5703e045b9857feaa4823229f68818f8205fe664ff7fa124cdfcb58f17f7a863df3a37647d6e0129a49dbf17f9993fde0aaf5585552285bdfd026834026aa0865c7d8c7736fa03394757f89a25a015c53c8273fdd1ff7d33f7fdf4cfdf3d5dd880e0baf9fc86943804948b1fa148f78169ec3e0357bb9820145ee0357bb98001c56e180a03e80db938602254aa818a0b0600d643f8099a12dfc494f780ac081e071a6d18590b70e02bddfc80e6a66dff622ca7c7d763a0f1c4ce7fe64f3201040707fe64f35fd7c3747fd6697e015b6d9 else
    0x7ca121fe022574a7f150a8dfdf458d8189e25603e731681abbc3a02c474780c5d15e032d2c781218ec5ea002f3801b6fde004ab077fc0400600a12e77f6ae6960055cc47ee3b53200a12e7808d40c1fc05f9b81237b8e01b1737811bc13a00857eb80129e65e4cfc397f55702e045567189b542b2165bc308499191a0635e2180568f09f9f2eec82d75c19f6abbca7fb8e53dfe274bb80ce478df977c0d7ad3d07200b653d81957bb600b653d807c777e00b653d7f68ed79f7886b17d805cedfd9b4397e5dc05e0173cb57d06d1c60579ba178dea4fe07198078145169a08ffc8f7f4381320049a0774e52cedffa0d497f1adff5ff4224b7ebd47360049a078916469a210ba8b83f807260b7931f8d702f2203981cf7f2c8c76002f5f9814ff959fcb33bd800bd7e5f5f8df57a0f8a55fc330018726cf01fef371d802b372dfde8cbd7ea3a409fca9d107ee85af9eaecab87f796a59fe748c27f16074dfc2f7797fd324ce07fe256)))) else
    (if k < 22 then
    (if k < 18 then
    (if k < 16 then
    0x7f772465f8f70c47f7abdede16e19a805a1f7604401ba8067f19e030f9a3802a32f9fe883238191d225fe18b3f7fea2665fe883237f9d4cb6001bf1580072455ffa7bc18068ecf1f327b7281e0de46036a23481340556114a5ea7f45a1060068f008068ecf5fa4ac017de1b5e5ff70cd57e5d964df7458877f67a475f9835477faedff1fc975cf7ea24bde04c9faf7ff7b28a0169a077f7147f20001c518271b8fa01431f980d24f35fe744457f4e40760cbae717ef45c85faa99137e59c8d9ffd4ff982513441fc2c0c37f199ae5a6deca37b7481a1eebb5027fc84485fd252a37ffd887604dca3d80ba6dd5f35d09380577525f93512b7e2b850e053fe9b7e2e618df4436077d5ba845f9c49d1816e1405e7197217df5d25e0327f097e5dc386065c36a818dd4ae08df1a17ee2ecfdf74bcc77f94d1f9fef338d7fcc18e1fc698eb7f35029a01f183b7f946eb60154fe67bf120ee0015bde7bd22ee9fb9560f7d3d43e1fd4b7bd else
    (if k < 17 then
    0x811f937dfc3e9b5810343d2013dd737e9d9b9dfd3408d7e81298200812b68037760e070446981556d9601627a5813ccdb2005111f7c4b13fe0584d417fd6697e1865d667f31b44df899ef780013b89f246fd77f49dace0cadc8d83e588ce00745378082a89e00865586b13514e046bc7780572a19e45b3457fb42a95f85b764824b6fb1efe47c67d4e36bdeaa04558790a29e03c3baf7f609c6a040b9c56b4b8201f261ced81983f29f99d9d17ff19f75f77cc9c809b5d95ff46ac87ca48e05fac824d7bcbdd5e0ab41578179bbb5fd99ca17ee69f71f897fdd7f6eae9dff3ecc1805f1b65fb0aafb7f8af00dfe911d97ea05165fd3efaf80179579ea6cc24802fec7e0fa6aaf82328255fc4dc917d1cf46df65d96e7af2a125f8aa58180441145fdeb5a27f45b0bdfb89d45800879fdf6b49d77f7ad68deaf5d997f764f39fdd17437f7ad68e014b8e780f2cecdfd33fbf8069f225fe991657fb889cdf434fe37f113aa5d88768a else
    0x7ec87cc601e01997ec87cc5fe8072d80045fa1fec58a7795552f1fe8072c80f54e5a0542bcd829eee760184acf80381bce01595b579d449960e1045b8676be49f8f9a10849032c1d44bc187bae8a0a01abdc77d39e6f5fc740137cc92a461cfc46f855cff360b9ebd17b15fabe0a8553f7ead0001ed8903683b7d9bdde57d286702d27a0cb96ab7861f75dfb911b37b322731e56f21380fb287e0ffa1497fcfb30605afab6826ed012096d7a07cc2143dfe78ddb8047373602d577b8017957e01a75e97eb0b055efbee687fa345d9e213ff98316dcfa04cc14f8017957a01a75e87ec2dfbdfcc54177ec2dfbe00c54387ec2dfbdfcc54177ec2dfbe00c54397f606b35ff9a7337f606b36006cc7a81f157c5fd3051a8094d146058161e7f654bcdf9d80a37e4ce88dfb9fd1585d4805e3c7be156844f895fdc95a07ff55d8dffda24780941eedff1a7297edcf7fdff0eeb87e41709dfdcba377fa456d602ed2458aada49200b0471)) else
    (if k < 20 then
    (if k < 19 then
    0x7fc72c45fe7150f7fc23c9600000007e94c47e0d7de15847ebc7e03fecef82d29e961615d157c8716adfcb84397f2e10e602555557e2eb2fe00000007cefbc65ff0702f84413631f871dfd7f62d01e052d2937db12ebe12c112481333675ab7d84b7d698b7a0377473804fe2de023479b801b54c5f48b79d82695fe5fbe4f9f7c8c7d320d818458273faee0892f057c1913b20b0d3b178985f51d7401278d7de71616efeb97f3b1f8dffa9fe97ee919aa004f5e576c9d77dfcac78582c2d14e02198638512f7e60b987078546617df16ccf47fced165ffd191d7c9bf7b602305527fc1c0ba01eb9697fc1c0b9ee5561881cc6db5e704eb36fcb0df1ff7e37b7c4f3731eb7aeb5821003ca013f8b780f317ea006d5317f87d4a214d2da0820397320783e5081dc4815fe1a8058009b805fbedc49801d8411fea4f0a838200edfb9b38884b0dc561ce77b081a4075600761047ecafc05fc2d80d7ec87cc5f000a7479cec2e9f98852b else
    0x814634fdef6d9197eb2812200f408880947c69fea7dc57ea4706dfc869438301bdadfca1de983ad07561865cf280218b06055f5e480218b0234afe857d7be2c2007f1dd7d2655f1fcbdb91815863b9fde711f813580edfe2ffad82287d1e05e11de826b47960662495825b349e045d5448293c8a5fa472da808866760137c337fd6697e168ce857fc1c0b9fb21f31808c636df7473037f1a8fb6138a9d6811034ae199e349869ed33e0bfee5e7fd8035e00384a5811d53c5fcbfa9b8129c38e0000000800e12960335b1186bc9365fecce878e944976012f2297bdf163606d7e1a7bc122f5f2684a77fd787b60c6fcdb8047572e008f5537e8241ce076023383f0452e0eb23848169dc760d05fbc7ed20b6e26a5a8d7fb03765faa2abf7c700b4201f95e4821885c60d9614080c3684e00000007d3aa8a6012306181140fc602137bd8031241e02137bd7ee606f5f51cfc77fc23c95fc1217b80340f49fddd3d17effee99f893175) else
    (if k < 21 then
    0x800d05160277ac97ed02f1e00e322e7dd8bd3e017476d80d8b2f6049cb7180bc264608a47fd7f4af53207f532383ef7f7200366dd950dee7dfdaf4017f7318520ba4224800bd7e1fc448107ee64ea5fb3523d7ed4086e041b8f181aa2e76074fd9f809b5b9a041b8f181a46b41ff9e2a17fb60e0df7a2f2580a09641fef55277e8ab895fecd3957f493b3dff9e2a17f416fcdf119fbc83a887fdfff5aa381e5667a3520c937fcbb309fefe0877d6fd9ddfefe0877f88e05e00000007fbf821e023052a829d5f5e03d70af81e2183e0ab55847cdff861e291be582fc4e05fdfe259807f33cdff46ae180000001e803f7b8105381600366dd813658fa08d9de780e6c9760226b817f35044e00419f081a3771dfec844380e6073df8599af7fbfe38e02fd9ab806609f5ffc72159513e8ae02fd9ab7f95ae96105170b802220aa073c1247adb160df0e104b68ca590dfe56ba57efb7e8602241ab81b896060295f8b80cf71366bd71e5 else
    0x7f88fe8dfd205317c286fcdfd1819b82c0c1be0d0eb86801fff45c3308307baf4d060023eeb7f78e00e0e3716183aa61d604f81937f2cf81dfefa67d7dbe4049f7aff20802c3a19ff83c918643f8d20069eb57da98bea35c45c77fc69ca5fb2a1167fbac68602ba1187f368d7e00a8cbe7b7aa88df379e917c7789adf3200618368101df2530dd887eb4ba05c4fda821ab919f25b0a783b2b9e9f1bcfcb83a6e3ce15b297f83ff4009f96dc5b7be3dda201688c58083183e08dea1590fc12b200d989560269081f05c4ba8888d842018ae9b7f05a99a0c014c779955cea003124d7d261e92009c8ff83680e2e040117580092a2df74dc7c80f21066023c997801b0335a67ff0d80ec4d3600ce7c07f2f74760cc30fc68129eadf9e2c167e27e81dfb7841f807ab3bdfe19f7c807e0e3e234aba0832903aa01f838e65fe6155ecdf4358011dd6e032a2288011dd6e012b6237db773ee004775b82d2e25e006373d80da875e10b8d91))) else
    (if k < 26 then
    (if k < 24 then
    (if k < 23 then
    0x7e600871fb728b689b9da1e032d77f80a564d620ddbf980941eea019fc677ff7259e0491d468211203dfdb36ca7d8ebd460bcd681809d6c8a10277b1824e548e004ba8682a05609ed4412a82e6b051ed97561765631d5e32372b874ad6fdfcb61e5803b7b8e0114eb77f81cdbdffae6ec7f935b061f9ce858086618dfd441b57fa7c79e01e157580520361fda662980b174a1f2f2b357eeeb2b9daa60217f6ee405ff9d79f7e356e46007ffd082e5e099af276f68452b37e01fec077f6015ce0da17b581fa429617abf5584f5c93a0273c5b7dda1161ff5d3aa7fd431c60074ec27f2a608e08e55817ff3903dfecec9b7fbaef4dfcf6c837c77fa29ff9db8d7fb14aba051cddc7a80a9ce0efeaa6864e958208a86887d5bc35a0bc6deb7cbeca0df56f0d77d48b2f20ddd3ea7dbdf705e6725797e38ca55fbb02d78440c81208a7ae57f3c277a31a8b587d69c8c605984c37f1fd245fb95ba27fabd1c5fcf09df800d537a041d6ad else
    0x7ed59f860a4c04b7f8381760645f777d46f6a1b1695c17b1173de0654f697f0690d1fd2e0c67ea204220217e1f7ec95d3dfe10c9f80000001fbd4ade7cf44f7601be4c37f9da7edfc87065801f112e008225f7fb2ce6e04a3a93840c44aa00fb53f7f6f87b5ffce9a57c82706600000007d5ff91df97e4cd800b42ce047d89f82fc2bc2090217084810b85fc56f1884f55401e0b225c8000000200fb4358000000200000008010b60607ff6007f588165f6a8c10806fe53e007ffd07ffb2fc9ff50a748008b926037747381f21c8e007ffd187d296d61ccf1e786b4a206226eb0388948e922138d126d4a5a021befd747151193da6d37376f1074163f4c5b37e375f4df8ba42f80ef2a05fd2984380aaee2642bab067e7ef222002bb667efc7f6a01050847e2d4c56002bb677b0e77e60124cda7cae1e85fe61f4b7cbea959feddc807d79050e177841e80010a6e007ffd0803f01361cbe315829ee106068ca357f011719fc86943) else
    (if k < 25 then
    0x8027d3e600a3c9d80295805f6f5f888027d3e200a3c9c80295805f42d43f7fa9a19e00a3c9c805aa8e1fc1e92b8155566e0512ceb7f9377b5fe084438038916e03a261f8367a949b82397877c167f9fc7845b864b02a9fb5614f7f0bbec5fc7845a809615c1ebc478285efb5661ac57f385e3dd85e0c70f0845b34ede0371be851121b9e3e2dbf77d9d6dde086b6b84439f760469a57802be2560acb74e7f562da600152157f29c3a9fe3c2d18e7525f1fc7211f7fcd298dfe3c2d17f75c1120015214834f4dfa036a16780da859dffc77f87ee82ef20c5f7237f89bd5600000007ff1dfe60000000800000027c041616b47ca2e593413d6af902866e5008a70150ce9ab4f2f267f10f55a8e1b156d90b4bdab4f2f26927041a3b4a7ac8b2766ee0ce55f781aefc2deb0f84c807ce8a6101a8f57e092b6df857e1380000001feddc807c5016bdfb7bd518543252e02e11807f606a2a01f381c7fc1c0be29c0c137efca972008ff33 else
    0x837037ddfe7d1b78732f4b9fe042ed83583a6e12116ca81749fd204ce53d7930959200878268022a73e1178fc57e827306008a9cf7f75f0edf7f88db80d4504604d5db77dc99acdfd9e91d80f609c9ff1dc808462010e0d25efe803c972600c0f138229d9be0d95ed080cdeb9600388717d391e6dfbe5c817e8ec946071ef678024323e0272959818fc055f79173580e2c58e0d09fe180e391de00e17e37ff7a0de052f75a8008dc51f933df37f8f01a5fed8f498099b2a5ff4859f7eff2145fed85c37ef66b65fcde76d7bdbde15f201af37ec192aa0b4f76f807a056616e63847f4a074201e81597fabb7d604ec198807a0565f90ca757fc8a6fe01e815980661f05ff349d37e1b1f85654c2b66f5ca925e8cd1957f8d0375e4e11a87ddffbede6688377e235e15f2915d17e0d82a5ed6eecb7cbaad39f87d2ef7f495b7605ceee78058b4aa17ffde280a3b342024ac2e8093164e0062899842e7936024ac2f7ffd35fdff219d1)) else
    (if k < 28 then
    (if k < 27 then
    0x80bf373df12c4ff7df15a3dff0f8a58630338e00cde93840101e5ff4388f83986ae60908cae7c91bf5df3c03c3800d15661996253801145ee025c979832d06d6004517b85df97a61e2e0ee7fe10b2e131d8897f3211fa03f233d7c33e275fcf647f7950f356130795d8c9f5135f0927a36b42d97dfa0615982632751fee696f8fa9e5ddfee696f7ffa4c45fd85b557ffa4c460190cec7c2af011ee178817f3494a5c2b08617de2ef4dfec84437faa728e0080f9b6ba9dc9e0bb20d47c56757612f0e1f80561001fcb2dd780b6690de0c54dd80719be5fcc84537e134715fbf1fdd7b34a8e5df635a77e26a3c600a78d07f9c962e2fd40077f9c962e10c206182aa6055fe7258b7ee4dd05fe48a917bdb1addfc4b9597d06ca56036e3cd7e7cb996003b5d5810d2b51fb41fd1807b9ea1fe22755802ed869af8913d7b080879f7c9b91802a32fdff21a997eb7e1c604fe8b7814b8dce05c211b81ae074e07ddcd9835258ce13fd6d3 else
    0x7fe5be4e15533398067f19dff86c81806b8c9dfc8a0617f18cc26044d49487fbbf4e086110a856e178dd9c978279ca4ba5f0598c37bc1274dfff197f805b51ce07113497ffc65fdfd1b1b177367335fcf7cd7668a2b160528f7981d36c8a0358f6367d2b28600bc65b76404099e62b86d7c19fd15ffa83b282c0c5060ec711782678d4dfdfff0f7f9e376e0563ae381f8be6e14045b784ed1119f31b54d8186365de4cad127fddba3604730117eab4425e437b978357598602dbedc80561356032ab537f0b096df83e08f7efe6e91fe5539d86572761fe5539d8662b6ae16f0b3d870b2cd219510c7838dc615ff816b3816ddf1de97d2117d62e18e008ff3363b8bdd1feddc81803b9245fd7fe09801f9375baa0ce37fde321dffe8f357ffa3cd615c02147fc69ca1ff5383b7ffa3cd6113cc758a4c338601d74567fdb0769db3eba67fade76df45cb097f740c25f3db20a781b51d602d4bdd7d8f03de03101a3800f14be1d7b128) else
    (if k < 29 then
    0x7f9c39c5fc9884e80831e01fd8ee1b805bec358306e5984810b8606f84d186812f9deb6c3b170ebe95dec792d97c970b0de85e59f7f2e10e62d224fb8304b005e3521277f346ccdff0702f83040a1dfff89ce8053fcb5ffda8b37fc69ca5fc5cf47835598adedfaff7837d12b5fe45e5d6be3d17dfa2282c7d6cf77a00e727a82d6fa3daf90f1780c41db5fa5f2d57926150e1c495eb7e97cb5617e16a380c41db6044c3c98062d165fc5440b79c69845fc1a32f6b171039f552d2d8013866dfeda9757fd9051df9f55d182fa6a6dfb7999379224a3601b9ffd7947f34dd2a2d627a737dcdd7022d58023fcce0080ee580dac4c61e23e2380558e9df30d9c57d35143e006d53087948e9e1480175837ac8de02f20bf7f79c47e03e7db381f508cdf8c3f9f82659752010f703817abf66010f70386f583fe17595c57ec5171e00bf9218320e2c6199553f7ce8bd4dfb21f31801b3915ff09bc48c34f7be014636584f6f14dffd0ceb else
    0x7f5f0c0dffd9a4e81f8b45e0a1336b82eed6261774f8b83b8edb60a8d30b7d527a8a0253e477ded3199fe92e947f281a8603fa53780012e31fca06a18097fb2a06600c482d15d0a02832b8823efdc605e11df84bf39aa013d73b7fe5a5fdfe27a9181db57fe0056c327ee1c055fac3213808714ae130f89080a8ccc6010d7a581c7a13dfda9c27837817d60b62923800183a20b8a453813c35b1edd862a8001e43e006055780eaa1d5ff5ff447caa3705fc067298035f8b9f527e647f454049f78f6027ccd50e1fd9f7b5755dae49d0321297f269ae5f934fa17df06496002354e7f844cc60b1846b7f5dec65ffa0b7e7df06496009c8ce8268bf7606a199982f11eaa30ef1f782bf9ad21d609f5802ac6f9fe6cd527e6e76260678dc57f29616df99053182e5813e00f1bed7d510c7dfefa34880140f42003ec36814c0ee1fefa34980140f45e0211d28085fa35fc9884e7f26f969fc8a6c07f86a005fc9884e7f26f969f7ac5f1))))) else
    (if k < 45 then
    (if k < 37 then
    (if k < 33 then
    (if k < 31 then
    0x80e0015a1e47b097fd60dd6235a375823d186a05f9faf7f2020cdfabd5eb7ffa0a9dfc10a077fcdb286045df7d803be91e068f6977fcdb28601f43237faa78b612b09cb7f2c8b4602f529478b91b35fe456137f2c8b45fc688617a42984e0116bf57bea8afdfca28597e2334be030096f800a01bdd85979d80f6451e05d75e785634565ff89b3b806dca5df21ed7d80f5c2be036e6e880da859e04199fd81b8404e07027297f9f44fe1aa58e77e85b2d5ff67bf580290425fdfe259804206f5ff67bf5822329c59f879fc826408261e1faed87017c5618c8bd37f05df15fec84427e004c11fc808337fb2110df8149737d1b5d9dfed8ddb80fe7d86011b3537fb6376e02c70e780fab2adfdcb0838b5843ddfcddbdd7fdab3a5f804e497f723f25fcddbdd7f3025a5f2a92818047ae9e0348f8680d40f021ff9e607fe45be20e820aa8097fb2e13cc176779de165fde172d7fdf4cfdfd6445d85ccc04e0669c237e90a21dfe4cd04 else
    (if k < 32 then
    0x7fbdf1c5fd7a75f7e1eb005f536a087df84b89fd6e6c183d8e6e1fc25bea8120f325fcf57f58b60bbddfef58e780188dadff1a7297f844109fdeb1cd80a04475c38800a7ea89cc5f2c9c3f77a6439150067de7e91c88e014656577e3506a0235e8d80162e361bbeb2e7f5059edfd79ae67e8ca6d9fc5de0e85b2293207963cf8026031601f83ff7ff86a4e041aa838362e426021aa7d80202e2602d0d3780fc6aee017339784d69436011296d80a5834e001aec3807ad705eb642cb801f21c5fcf80817f5bd3420383dbb8065f93601519a57eb155de06ff87b7cd7f7adfc2402d7f9bb865fdbfc3d7a918f75fd4b2c36792b7e5fe3e11980507e75fd4bab17f279202391eba77ee40ff5faac6a3756e8a0df6374cf814996020162fc1810a94d5fa7b7d98058bf05fca8d2b702ba0e5fe2dd877fa6b33dfb9cacf7b54fefdcf64e9380b94f86158018a8109325e0bf166f80c71d89f8c1e7780d4a4460080e63822f5c162030493 else
    0x7f42d30df636e7f80b32cedf8cd4dc813ea351fddacce67b06cb2005e55f7b45e735ff76e8d7bd4f6ba0426e2f7ff1eb7602ac2ad7ebe5c95fd4d97c71c29d79f77918b78daddc6037524b821b2919fd6fa0281bfeb0e0c1c6bc803f9c6604d19847dacd7f5fffea727a6b0a0dffd0c6b7e03af6618c461c7a1713f20315da98501061a010b4ad7d0e4ce5fe437077e021e4dff253ab7facb355ff86d217d208f0df9fd6cd802536be01595e98006c81dfe8e9b3804e413a0757d7d81922325fbb33c7803eaca20e84f0786893255ff3ecc180fbd53e0db565b885b493a005e55e7fff2616005e55e7e662595ff290b57dd5d17df49e4a97ff352ee135f43d8890113df3686678295438223cb48b7f8101c1f6fa1618056713dfe1e1cf7f739a5dfdd16bb7f679e8e0167feb7fe03f5df1fd3ff7ed116d5ff48c177fb48e6600087357f92489604fd35c7fe011e600684b582904721f29c3318028b9ddfacb21f814a1651ff2d929)) else
    (if k < 35 then
    (if k < 34 then
    0x82eb862e007a475832ba15e032307b78b038a9ebc002b8160f79a00fb10d80f9d31a016a43481135e5e05843a58056db65ff993cd81d3afbe003c2d78097dd2600f1bab7e3f72760344f658297d10a131ff088104fe920f912c386521e560572d6480c3684dfcc57b480b750c6073ea99801e143e025244381455f1e025244380bd18b5ff399677f50556e182adf97ffbf03dfbc02a88787c549ffbfbe37f324d1e009503e7f0db901f80be4d8007bc95c1721187e2a9811fa409aa7fc69ca5ff1a72880ea75bdff1a72980e6eede0990cd382f75ffdff1a7296f6dbb4dfdb320d7dd3ffae005485581a0827df22cf2a8223410a08b083f80152156009ba5785ad9131f74ace6814d98ae03575958139819a0453a5179c9799a007eee77e49182e02109d77904959e007eee783786669f6b125b7bad7a020d3e6c47e80fec1fd30118804dadd5fef58e6804dadd5ef4f1a883d1bf3e00a16ac816438a5fb23c7180aacac5fc751cc else
    0x8009827a13ed0578082ced1fe863398041250e0a6ddab80a26765f4928347d1ca69dff82d597f45ec6e00000007f6a3e35f7e47ab804a36e63ad3a4c82695b960dfd0a07ccc97be1cec264800bd7e60583b377f919ef6005ebf18308844df48e9c6816b0df603ca6e480607925ffc7f798078558dfd5e71c800db011ffc7f797f6da34a00000007fcae325f80b4f17fd340e60b63501809d2b22074b61e801255d5fd533087e2ca989fc67cd97ffbab15f7b093c80dbf015fe632bd81e21839e90d95c80bb472203d70af801be529fdfe2597fd1ab85fdfe258826ab39a078243e81f7a6b5fdfe258805b49462a48ad8800d9b760c0ced1805985b23772b8789c5b1f9fa3027d7d3ea02e060d6b07cec15cdf7b77d58077bf6e299d8c38035230609587677f586626030600f7e77e105fbe080b7c048805feeb3c37e354f39fd619887a951025fe23c837cd2bca6006a9ce7e7315a603caed17e67a9fe10aab268008a6fe02bf8f1) else
    (if k < 36 then
    0x830c2b7dd29fe53746799fdecabe947bc5b4ca019675f7fcfb305fefc8477abd172a0059a2c825c0d75fedafd3802fec7e00bcabd857a2badd7de9cd7d95bc39f98c54d601d665df694ee38072928204c89a9828a2dc5fc1fe577bf868ee00c84037ef2d80dfeb4d777fcf6185fd0b9837ef2d80df7b87147f41f42601faf4780dc2745fce9de0853ae2d207adef081ebe2f203020b081abc58e0927cc67ed3ad7dfca825e80885775fbd80e07d663e1a020c5417e3b828602d73417e86056606af7c57f04222e048781181abdf16048281f79dcdbce06db32b7ec34a7e159f47f81abdf160444cea7f3ff7c5bebd4897ed58e8e03a4bf77f86e8bdf48e4457f0634ae028cac9808d7a35e4019f7777dde35ee6fc857cc1f6dde5529557a70a3cdfd9454887223645f8e47887fcf985e3e1fb5d8025ab7df2b52d27f6a2d01f5719c2801fd691f7789c081571b25fc8e32680074afdfd522188009827dfd2077d8048c9061463dbf else
    0x7db95de60e848cd78b0060614255f9649c3f55d3137876aa3cd7e22f0473800b0b85f9b1e197d3f672e140355979d2b632181b48880353c2600e2ba182bacc4609fda3780353c25f8b0b907ed37141ea64b6580b263ca0a565838ca8532593d7fcc7f4b852a1db05e27231a12e0166ff980e087f60abc9458059bfe5f80d9bf72a4076e129edd782c6ef81d0ca62a8160e925f8161796a5c00fdadf7ff17675f816029c90984cb79561b1f99d8116939dfe78ddb837d910610c396f7a1724b5ac369468017957e0f0164f6eb3b9ee005e55f871a72fdebedab78461b3f60ced68f81c8902201ffbbb792fc9fdf581b0687f1719e215effc82e59caa04d4ed488804e8e3ed535782caeb8e318b577800ce25e17b19b37d90cd0df6773738925bb3603b0cfa68dd121a16347ba804fe5fdf56417380636c65f5641738494efd5bebee4d7e0175b1f56f1ba80762cf5fd0a1da7a7364ca14f873e805b4b85fec2b0b7fdcb535fec2b0b))) else
    (if k < 41 then
    (if k < 39 then
    (if k < 38 then
    0x780d5ed608beb109267f0fe0173bfa76c0e6160d17fc2833d30d5f86f5738463f26df4e4c85812c82b5faf1b037e18d2ee04eea8180a69dfdc68f51f817d6f42173982d7f78adae03981cf87ee01cda90e0cf84b947a5fb2f4cd7ef15b5601c95a38090e541fe418e38053b435fce81027f17a0aa02345e57ed45c11fdb68d36ab6e7de04f14e968305485fd993927f2555d6039a95a81f99d560864ae78307d7e1fa8234382c0b99208a688b8048f2b20883a437c8ab915fe2c80a7f6873f6171b2af92a8382604249117ed4ed4205affc87e491aadf03edc57fe59da6045646f7ed4ed45fb4f6ef7e8759f6051a43d7d14b1c602a431f82823b221aafb7a83bac8460eed6b6840e88fe0ad6135835f509e00346a882feddfe04d291d7f32ea6602b0307810c8d1602b030780c3342dff0e0597f97f14dfd9f4217f9cfa69ff0e0587ff153ee12831217e785fadff0e05883e3d1ce305c3e78005bdce0ffa0d779e7f9c61f8b3cb else
    0x8544268200346507f60aa8e03f5ff97d1a82ea0d570fd891292d54d9f8cd8343c26619fcc857fd7c02a0f6f265820b5a7204caf658292aca9f389ef57e5b218a440d2eb81ab8069f49399d8504a09dfed558d802a1925f4b9c3d804b2305fa4afdd82c69c81fbdc46b7908dcddf382e3a7fa41f2e06ad8ab82d2edfdda748cc7ffd390e0030f91800f99ddbd7a2bb9800338604510797d09fe85f87d8177f51c16dffaec998095fb65e395d0385ad9e5601c63237e3d3cea029844f918b013604822447c846e1200257837eae04e6063a87b7e99bdb600257838017dcbe0d992937f12cba1f054f3283fff6b206655cc8926a995f860efe7e18b049f370c9785e00525f69aebf7997307e0e7a90b78487d0e12cbcc3774bf4721cca5897724190216f1733757a588e2874143703c21a5d5d141d756605c227a398b800d9b72047b2e18792b40a369f8fb868d077a1b5465d7f80a9c60b79d9d81db4fd609a6c95827c35460b9b429) else
    (if k < 40 then
    0x7f1069bdfa23d618041663603b5c93877ec9f5f803e667ffc00d60180ad57e5d939a020b7d680fc72ede778f938036799202fbda57ff1a60a010ccca804a7ff600e22f98070ccf601b6c077fbffa3605deb5f81ce8621ff5442f8094c601ff385af808d2661ff655e980578c0a016faff7fef1ed9ff737767eb798c9f97475b7f1510fa0375def7e604aa9fed59737db1b31e0bfc8ba71074d7a00000007ff5e95dfb0d3657c3deab600000007f23fa3df2efc097da959ca000cd54801b4aa9affd3d57ab4fec2036a6b77f4e2096113106f7e430e0e00117a17f5fc34dfd790f37d40cf422826541807a8da5fd44e357fc4efae0561d497f122216010a4727eef3cc5c48cf877f73597df3e30277f6b2fce03bb75981fe787600829b57fdbfee5f56f2a97ffa187600829b57f9f8045fa810857fbf238e00829b57fdafb09fbd8368800375addab14e57ca323f5f612c656c31464220d0649858d70d5ea34aad823f4e9e065e835 else
    0x7ec1c415fe1875b7f6e5d4dfe229067cd640b202b4297801090aa0aa0bb97f7db30e01ef9917f3ee921fefa5237f785cb600ffb84757a58bdedde9dd830b7b9a0192d1280e183be3240b7382f21ede034017b7ef42349e216e597f617ca600327687fb1a8b604b4cf27f9e5b85fec6a2c8034f1bdff754778156605208e69867fdd51da0178ae57eaf5d45e54945d8080417e005919f8021bbe5ff993cc7fa5da3dff7d33e7f89ea41ff993cd7d0f3342006236a7f410c21fd69141805d4ae217dee517d5f2e3e2707df680ae45a6222aaea7a290456150b3da7e110b4dff798508021f459fe9bbb87f7d7e2611a2ac080002649fdf82597fce59da003eeb18034586e0854a257fd6a985ebee92d8057a61a005d6de7e9d57edff0bbed7f227c5df7950bf7ef5b896027a92a7ecf966213350c47f75ccbdfb3e5997e92561603a5c537c2f8f7a079ad0f7f6d6259fb3e5997ef63f6603a5c527efc897633768a28273b9a5fada3b7)) else
    (if k < 43 then
    (if k < 42 then
    0x649bb98dfeddc808f06d8aa03ee438801f93760aa7f9d7fc69ca60661cf97ffa3cd5b67261d7fc69ca61cad4b17ffa3cd6003edbf8454617a36902c181f1c22a02d7e7d82fe5e3203669bd7ec86f061a195c781b7935e0058fab7ff59065fe7c3678228dc2e20c9d75878e4355fd470e9813d0f71f94cbe07fd9d87e00cd8677efdaa46001b207817220d2158b4157eb8096a1d02ab17d0380ce056b5128137e85e04f652d8081e36602996b980868b69f7caf918065e499feebf7580a4b995fcc934580f9e54dfdd34457fa04a2a0456a237f4c2abe03024a480b18d4a01de10d7f08492201beaaf7f31f25e0340a9f7f409e7600fec8b7f409e7610c3e4f80d02a7e045c9a17f21ff01fe01da980231659fb027e47e98b07e00d28b37f61c25df9f7f117d9d0f45ff36a6f7e0caf8dff4583180eeb695f9197667fddba3201a75e98024f5b61bda9c87721f5f1fddb15678300da1f29bc927ebc005a0754f2679e2a776004bcf6 else
    0x82c06d45fe11d6f80e8adc60309f65845b0ab60bbfec58495751e08b0c147c4725ea00ca4c07c66a3de1a688087fbc6cddf5bdcfd80329305fef1b3783a67675fe801617f21a50dd11da518056db65dfe259d7f21c605ffdf36d825f3cb5fbe5a95822ffd76001781183081c29d59a0cf822de615f95a10381a074de0b803557f00f99a00cd55680983e0df9b0a79803f12f5fbd4a41876cbfadff7a4f38000a82604e21757f8151ae069b6a180680f960bfde0381a6da86069b6a17eac7245f6ad41981011be5fb5dd2b81ed85edfbed27d845ac53e07b617b8278c235fb5dd2b7f9e376dfec84437f7ffc3e0298ec78783f47e043eea7863ce6cdfaa3c6f7fddba35f847f177d5e2711d889c157ea3d991e4fee3b7fddba3200865f3817d14ee005fbb3806e03bdffa6cf58195fef5fb58c2d79b12559fda87ed815d9dd60bd07af787930d5ff499cf81fb5c82087e2d780a042360886c3883baa425fa8978b7b45c335fddce41) else
    (if k < 44 then
    0x7eabb64e0445e8481db30d1fa3d33d7c46e2de04a748b7d69590e01f6e1180ce766e033b6ff820ea2cdff22b4580b4c59ded810a27f84aa161b62dbb801eb8f600c48c37feaa2d5ff953177f7e5afdff871897df051361360ddb801d7aee0259c858137cdb61aa533785841a6e08b54fc8785189e2d43eab8186c645fdd4e5d807a77de0e124417f2e10e62719bab7e2d43adc658e4381e90f7a0a2ee6180f8ed3e0ec0bef7f477741ffe8f3580e4dea60275b7b7f2a273e0600699801b54c2110cb9f7efc26f60768cb37f03dee2125650983a486660eb77817d822a9df509c677ce120be09f05c97d345bae3169437839fe056124ab957da49ae60434ac0800ddd8de68688a7fb62145fb2536f7f47c82def1b92482e543e60553c598290e3a59f5c45979b3ddae0034405835b53121836dab7fe95dd6016757f80691629e3c717f7f762c25fd01e01874cb659fea7316821b25de0a7d04b7ffa3cd60490017801fff45f1aa2fd else
    0x8472a14a003c79d8692c462010b5738240fbda09dacd97fff606df995b4f7fb84055f8a2d3181521f9616ef218a0dcf985fffd81b80b56a45fed293d7cd025de035554e8099c096600f4ed7c34e27df7adc947ffddece166f60780f4fe15fdc0b6d8179a29a02a56977fdf4cfdffd9a4e80f797ce09069f5942bb1e60373c2482f5bfba0b2ba0c8367edf5fc84c117faf0045f90f8b17d5f3df6022fc357b35e62e00a712480991166025feca82478dc600a71247a91669603e8ebf8052ac2a09bfaa37f0de6ce34492517f877bc5fd6cd697e9c3e1e0932cf17f06fc8e0a9177782058a461ca2e6582074d56072ee06815de8a607cf1f67faef87e1377ce97f27e3d5fe28e3b7f61e635e014d41808b3c49f03a91180f972e2022cf1285db49ade63ba917fea150e015b4918079fc85fe934737fcb4859f9d88f17fea150e0078c19807b5a4dfe934728139d02e07882cd81f326263e4b2af8268bf721ddbd607fd9dc86036d41b)))) else
    (if k < 53 then
    (if k < 49 then
    (if k < 47 then
    (if k < 46 then
    0x7fdb2c36020fef57eaa5b8df8f56a77ebe29de0092a9581eb1585ffb7b2182e43e35f64a72d82c901160d801f7837dfec5d9f8b1b81cd821dfa4120d816e04ddf6c7b4f8128c30605b8137816e04ddfa4120d8131cefe148088582fcd6861d498bda1fa1ba6092031b7fb2110df9fcb357bee4e22878b88b8221de71f8cbd317fb21109fb9c47d80cbd0ae0f6978d805a64c601db5f7816096860627fbb7c8f473a0185c4b7df4238dfed13597c1d386e078523f815d245dfd02b9680878f55fef152d8003717606d1c2980a393edfbd140f8531715e033a7cd7e83890e020850680a22c85f85ad397fd19ac5ff48c1780a570ee0288b217d22fd7dfb3619b85dfaf9e052675986cc09be0f21a99826b0f89fc082957f7f8965ff67bf47ef8655e042651883f44eedfbec80581fdd13e1f7903577c3d3f604db72f81f0baa23dec22c8008ec6df8078477fd60dd60825fbe7ef68a45fec8442839e6fddfc3651383af024201721a7 else
    0x8d8dc455fef58e77e8703c9fef58e780188daa09069db801d14da175f41a7caa4072012ffe0802eba720019c3c8674d1aa018ce82802fa23602ac6517f767ece019698180759679fbed80f7943d415ffb94a8804d0751fef77fb7e94f796024940f7ef173f2042f6a77f1ff8be070ab2880803122045c9a17f880772038aa897f4a44060d2352d812fdbbe079673b7fa96839e96834459f9cde6027a8cf7f5e35cdf7d61ba7f3dd4a1fee598485132a8a0235e8d7ffe006a00c573c80d63bb5fc0a19580d4cf5a0086eba80104fddfafebaf80926d1602c1cf78246bdfe04145078021bad6048152b8028aec6056e5758023929e004f1e77f8f99edfecf7a97f4b2efe049f5d78028aec5e799c7b805185a602f77c77fb16de2051d9f5803409be06011127fcdab8e27a4a7f809afa05f63f32684697bee0191b2173e0ad9dea7594d80d669c5ff1048a6fc2601e0057ab5805d879df7f1bda83b07946027ee998771d7260307911) else
    (if k < 48 then
    0x7fbd639e0f171697fbf47d20136b757fcb762a074adcb7fa01cb61a4625f7fbd6399f8422be7f7cfacdf7f589d7f670fd5f8e2e0d81b0a145fabd4d17f4db5e5ed9f3a47a69723e0aa85087f72cd69f400d80813ba295fa5a2b1816e9f8e0579e2b7dbe06fdfeaedca7e77cc060579e2a81356cd5a0e71ed7e4943420698fe47fcfb301fec8442810341f600b03637ef2818df3aee91802fec7df7387b18017957e01d02fd7b9edd22005e55e8209aba9ff76e8d7d556cadef8417b7b9b19660e2b17d81900bd9df908d87bc941261060ca8682cd121fe90e818285d481e1b9fbb7bd27a21f0e29397bc94126096d20c8350d79e0413da87f6279d60f93ecf7e5f71b1ffa7f8a82d0b10e00a8cbe7fda6a5ddebdc117fdeaeba280499f7da49c4e08812d08091c47e02302a97d487d51ff718d88b9cb1660770c7d7fb9b53e1ad15f77e850e5e0870bee895aca55f90edad7fe64f35fdfe2587e92057a0199c048bd1906e025f68c else
    0x7f56fed6172c98f8132ba61fd2bd358023fcc9ff7c41c8345b185ff993cc8056db65ff993cd818de90602c7f3e897d7d3dff993cd804768ee0351be17fbeba2608e34ce7fbcf69204973e980c582ddfef3da57cf5f655fef3da582fa5265eec0a6780f204ddfc8538380f204de05eb1857f46b4fe01f1dbb7ec4bee5fc594c47f946c55fe31a357f0c0f15ff4aae67eaca535fb7dbcf7e42a65a08a0ec58217bcea1362a7e81caaf1e030da13815b54323b8b6f982ebe565fe8e5fd80b750c601b8e227ee7571a02309ab7c8af5c602309ab8024dfe5ea0fa8680a8f9a1fed5cd98029e346135c3a67f47eb15fed5cd87e9a6e86056a12c7f47eb15fed5cd9803256c605370147ff1dfe2060795a7fc69ca2096f0097fc69ca5ff1a72889d62db5fdf160a822bd83dff1a728809f04e20b2cb5d80eebc9df8369607ed92eedf94b013806b34e5f80b7d98010a53e00ddd82828cb24600e2878808df211f25d60b8005d3da0136b74)) else
    (if k < 51 then
    (if k < 50 then
    0x8bffabbdfbe5fba734fcb2e04dea74802e89be051a821817b428e2206bef800b6e26024002c7f7dce29fee2bc88028f27209ae42a7f9b906e048bf917ff9602e5989e0080129e66039ec9180daeb8e0693d45844b761618da4237f665681fd1544d7fe506f1fff9a518067d5e603b0cfb7f680935ee626397bcb10e1f60173a82b80365fd99fa180fc889a02004e37fe9c2b205713537f34a9e5ff1e0867700298dffa0d487786a205fd7c9fa807a6bc5ff1e0867847627dfd00e0c8127f4d219ef65c80e6073dfc2c89f8a9f832e0a7a74e7fb2110e002f5f9817e0265fcc293773a56499fe89495802b372dfa4e3ef7fd324ce18fd4b28ac7ad21f4542528078a2f5fe748c37fa0463dfbacab77e76c8d612f690088ec293603712c08097fb2df228ba87ea4ac1e04696597fdf4cf9ff7d33f7e3c95de01ef26b8616b325ff7d33f81b5dc0e0e2df14843ddcd2000715b8387f35e00f3deb88dad99dff1f1818001c56e3081d03 else
    0x7e3133d601104517e6a134dfb8fca17f35a595ffa23b76abc2735a6cd0b77fbc9d95eeba4197eb08485fdeb5a38090875a023b783806ea48a01c49117f889d561495755802d9ab2019fc6782380475ff7110181103a3600b66ad7d447eae021d8c6802a32fdff49663809ee749ff496628384973dc6f841e7f34c021f239c3d87a227b2029ee358250b39dffcfcdf79aad4c6082bda98068ecf5ff7c5067dd85ab9fbabc697e977e8a00745367f3091fe0c7a4007df23ef61c7a44a7db7df26040f7927fff1a3208303d97d7fc4ce0a175137f0c53ca0097f687feb8d16821a2de711deac1aa6122c8025cd96022a0ca7ed5444db9fbb0f68a10de5a50a45480e15ce22796dc87dc5e676064b40d7eb00eea0404b898064291e0730c2b818dd4ae088fb9d7e13129e063752b7e789b8e0c21345812768a609283207f148bde15d4fc37e34256603a4bf77fe27d05ee2a2488099bc4da207a847b228a5613358337aa944060235e8d) else
    (if k < 52 then
    0x8015341e06b44df7e7fa5ea02137bd7fb02b8e3784647800f2fd602485bd7fc23c9606a8e678000e9ba01db6757fc23c95fd028d7784ef0be02485bd7f41c5f6110ee777f9fbbca008ff3381efb11dffe82a780aca3de02507bb7fc69ca5ff1a72982d93dd602507bb81fec4d5ff1a72982e172b20c5d28a86ede7a20052351880e4ca1fb0dfff80204ade01a316081c3c1f200ddd837f6e024600812b77ff89f7a003c52f77a9b0c1fb33cee6a587631f3891bd7f53826601595e98007d125ff50c717f67717e0362fe1801d14de02db7bc811af1de003da9b7fe7cb79fe843d97d07375dfcf98db7e8f565dfe843d97bd397ae09e0fda7f594fb202deac27cf2613dff03cfa7d7dba2a062f7bf7d63b8460365ec37e6b981e03fb1db861784c5ef154317e1a8d9201f89ba811c6af5ff7dbed7fcfb3060410c27802fec7dff76e8d7c34747df77bcd56820fbce0254d397ab8d03a00bfb1f81bf7ff1ff76e8d7e564c75f9a86fd else
    0x7d3098ea017e2af80b7b2bdf8df0f783fde3c20c0af3b82ae5f0a03981cf81019a9df939c1f814cb7f5fca40ab948b818602fd9ab7f95ae960157847805fb4ddfc7daf9802d5eadfc982cd807af1fdfc54dfd7f379bf6015784780c09d8dd62cde3806a2b81feddc817f21a50df980db77fc1b9e5fda0b55832c12adf75098b80941715fec5f5580218b0207a755580f02a320a3d18e8055b48e037fb4b82d004a6007f1dd7ce9cca5f2a7f697fd7d8edfd9559d7b5b5ad60b2adb57f794bc60869cfe7f95d745f9851ed7fbf7ba5f1913178d792c95fd25b177f9507cdf7635a979d7c5bdff369618115b7e613e8fd28034684204a70e37fb0484e00dc5ad84319b6e0725f0384297d05ffcd46e7f5ee81de7a5877820c5a0a012f2297ff0f6b2008f55380a9cb51fe1f7298181b44dff67fb1811e9206076736d81cb8a8200214d17ed20b6a09a2fdd859e1522197439682bb0efe09be4437fc2032a030da13839e678dfeab0cd))) else
    (if k < 57 then
    (if k < 55 then
    (if k < 54 then
    0x7fa5b8fe00fb53f7f2b8fb5e9493ed86b4a66200fb53f7fac0655ff399677700641e00fb53f7f2b8fb1ff399668007d9d600c03db7f81491e24049357ffdbb46013667d80a29ab61bee5f780ee624e04020e37f87722202f590c7fd428edf85c4347de12e1201b4ea77fcd139dfeeb1a1911692de0179db57f301209ff551177f5f37422780d25801b54c2aaa71f080183f51f35e4ab7d4144820c0fcaf7de07e4e107a8cd830b200e16015857cff8c25baaef1b7c6c7fee3096621834c4de6118fe287dbe68fe065076f7f23465628097027fd138de01ee02d801eaa062980a8583395a16041e9eb8ba02ade7be73237dea70360322435845ada0e3d1c3e17fc2e10e01158fd7f7d87560756be0825261ca09e50da81b55f75fa8b4ef81b76dce0953dd17d2f5bf1fd524d97f57a329fee9b1383c4307603d70af80d66872031d75e7fcd56961d3779380157945fcfc2df7fd9b4fdf14e7eb7ffc2991fe2034383d1cbe603d5ea6 else
    0x8162abeda96be4d80c0f65dfd433a68183a42dff7b2e17ece0bc60eba4f37f7126a601afef77f32f1c605d58387fa25e35ff6722a7e899356022eaad8044e882091223183b48bde002442984cff09602db8777f85e34206519f97fcd274df43e4d37fe4d2cdf871dec7f54f84e497a95e7f3a29959b594d97fd8ae25eb54a54805195920561e55807a1b8dff780ef800adef5f20e4347b1b209e08f9b3d80f4877608167b98027d3e600a3c9d80295806056d69780884d06009497180a6648dffb87d18027d3e6012324180295805f47a7917bb919be00a3c9d808ac92dfd7de9b804a670e035554e8331ab2dfeddc81782c2b9dcde8b5d7f785cb5fd37bf37e204301fd045177f785cb20b9d907813a27aa0222bb37fc1c0b9fdc26bd807ee26a04773f97f481f6a04163cf82d207e9fb4442f802ac9d20594ad58161dc0dfd677617ee6222dfe22c887ff1c32df72862f80527e3603e49a37ecd9079fe705ca80527e361b6aaa7) else
    (if k < 56 then
    0x7e37c071ff842cb847f757dff842ca825a5935ec1918b7b95e155fecee79829f1d16089393c7f07c64df8588837fb9a5bdffe93117f48b0fdffe93108423de4dfee696f82bd271dffe9310802ab3fdfecf4dd80dd209610a7efa84858a35ff3ee0578dab2f9ffd08b98a9917560b2dbed7fddba36013366d7f49c1cdfbd7d537f077abdfb4e7978029e345f77e90d7ccb5c55fe7258b80238315ff29ad37eb91aa5fcd239b7e1ce2d5fd6d95b7f9c962e025c59380aa6185fde172d7f947531f9e43797c8e250609d93fd82ce0fda01078ae88364546071dc3979faf4be0d0c0317657e50600a8cbf800c9da6047524ea1a91be1fe042ed7fdaa96e0a7b71f82a82b85fedc33381731225ffa113683744b55f9482f783a53299f8d68137fdf4cfdfaea3c681e5955dfa33b0a8dc071920bd3c99802a32fa00fcdab87aa79c9f94d57f98ff630608ae989802a32fde93b03f79793595fcb90a27f2ca18e0426f4d800ff74dfe6fb86 else
    0x80118725df58d8d81e1cd3608f05557038879dfabfff482f8bfb579281fd76cbe1b5d22488781ed8aca1890de58009fc11fe8d8d983036b3e054fadf75a369ddfe43081802f196dafd9f938107cc5dfedbe0477508c960b3933e802f196e061238183300fce03b80457fddba3200865f37ec4e569f94846963992a66152a4f18635d6a5fc9c7b582c1f866063e72980b85b0dfc2c25b5a56816dfadd08686c7e49625e09c772ce70ce058f96c858ad142316ed4f7fa253861a8a3a581e6e5fdff4af7d712ca95dfbc417077fed47a2b0dffc80f38fb6007e4dd7f7ae695ff49d217ffa3cd1ffe8f348882e8adff49d217d5a3a95ffe8f348001c56e152461ca290207209d3219897cbc7e104cbb77c49146dfe5947d800d830610be79f7979499a00a94aa800aaf9e0c19f377fc3e29607ec52b69ff081dfbe7e51802536bdfe2b81283a6a476179639f8143cea60034558809725e609ef0a57c2e7e5602ee98182486605ff842cb)) else
    (if k < 59 then
    (if k < 58 then
    0x811e38fe13f4c7b81239385f60344781b0e97dff58f0b5f3c7aae007c8718074c9d5fef11308185d6f1f823d908620d6a211df4bb7c395675fd749077f5d2419ff03d1d7cae6dcdfcb84397f5d2419feddc817fc1c0be030edca7eddbd4a176907d8052fbd5ff1a729800c1a3e013650d84326a35f9013438013f645fa2282d75f5550205dcb678257792dd8f9d8f80c41db5fa5f2d580c41db20191861737cf83e074306880c41db5fe9d0977f15102dd5361ed7dbd300626d85618177b24e1b1398d7fb6a5d602ce31d6888ddee07679a17f9edaf5ff641477f66b9bdfed76d07f8381761e574fa80443dc1f683df38dd4e7de04134698045155e0271daf6e44230dff1a729801ee7261d99f9781bbdb0e0a9e61f806397a5e5368af7f27ebfdea71de38043dc0dff4df5f7fa28f8e01f873f800ddad5fa2a4817e2efb45fcfe9bd802f09ea2285c31839671ddf9a1f8980508cb595e4a218009ab1e02561a37d0f9105f71b73b else
    0x8159d221fcc1303801fbb99f24371377ba75f5e5df4f77b578c6a00f04f77f304c0a007eee77f39b4b1fc04dba804dadd5fef58e6809b5ba5f52cdb4804dadd5ff3d04080c1b3ddf608ddd804dadd2048aab47f045ce605fe4c978786985feedd197f5a2121cedbd1e8017957a04d8891807ba552005e55f83142aae026f79d7ebe5c95fc30e5e83d1891e165474570da42ce059dfd18517847e0edc73d70fa107dfaa3bd98071d94dfdb94097f1e961602bbf1680b83795fd9a7db8028b9ddff80de56ea4bb05f645c2d7fb645660e449cf7f4c0796040068385fda281fe492277e8aabd9f995f0080dc2f1e52b862b7fc69ca600e8a6d82532fbe241ea497fbd639e006236a7ff2d6bdfd2685282505606039ad6e7ff8623df422cb46a13c4e9e60e1518916400e022ee8b7d9d4fadffaf7b97fefe9edfe62b138028f0b1fc97cac80aa7f35c3337a48177dc5600ed30380092a2e007c8718006bb0e0080b898174381e014099b) else
    (if k < 60 then
    0x7b5cec51fe9a5617ed41445e92c33b7fc1c7c610336a380260f65ffdc7537fb0ac2a0736cdd7f44d581ff3ecc180887acdfbcce838596580600428777f4dab25ebb40e980a6bbd59fc1636802fec7e035cf0f7f9d3c8df6b6d6b80729285ecc30af7e691f35f8e311d7b49544600adfa17dc85d45fed185f7fcf61860e0eb877e2693ce024365f81190b862a22d106eecebf20332bdd7edebe25c611f05818a1725fadb101814b1575f5ea7b58009a8f62273b9a74c15b5a0823fb67eb29266033f6537ec08b6e07d8f4781161d46097fdb96531344e06af7c57dacf68606d4605827a269a0a869ec7e8295ce0094f5d7f7216e5f8c85a579b33bb60d73fb378157055f5026437fd0ea95fa472223e3b57f602f067a7f086f65fc97cac7af0cf460f628d98025ab7e00289d68009827e0073ff9801fd6960a967817fd187860773873800c6ba600289d77f73af7e0425345801fd696065e7f78009827a0e774db7da79151fff3a39 else
    0x20299db67da282be001d81980a743fe003e6778994b88e04be84780e229adf9b2a3176c6843df2aa11580f34326003e67792023c15fff4e42800132c5f730e4c82339bb9d39ab947d5905ce01651017d40d145ff7dc8582e624b5fdfd69a7d5905ca16b859d79c1b7d1fda2ce6))))))
  (p >>> ((x % 96) * 30)) % 1073741824

private def entry (g : ℕ) : ℕ :=
  packed (secondIndex (firstIndex (g % 1024) * 32 + g / 1024))

private def potential (g : ℕ) : ℤ := ((entry g / 2 : ℕ) : ℤ) - 268435456
private def fluxA (g : ℕ) : ℤ := if entry g % 2 = 0 then potential g else 0
private def fluxB (g : ℕ) : ℤ := if entry g % 2 = 0 then 0 else potential g

private def shifted (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 : Bool) : ℤ :=
  score e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 + 9007199254740992 *
    (fluxA (bits6 e01 e02 e12 e03 e13 e23 e05 e15 e25 e35 e04 e14 e24 e34 e45) + fluxB (bits6 e12 e13 e23 e14 e24 e34 e15 e25 e35 e45 e01 e02 e03 e04 e05) -
     potential (bits6 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45))

private def ok (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 : Bool) : Bool :=
  if bad e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 then true else decide (shifted e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 < 0)

/- One slice of the check on all 2^15 labeled graphs. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem check0 : ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 false false false = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem check1 : ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 false false true = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem check2 : ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 false true false = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem check3 : ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 false true true = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem check4 : ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 true false false = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem check5 : ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 true false true = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem check6 : ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 true true false = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem check7 : ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 true true true = true := by
  decide +kernel

private theorem allSigns (e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 : Bool) :
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 = true := by
  cases e25 <;> cases e35 <;> cases e45
  · exact check0 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15
  · exact check1 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15
  · exact check2 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15
  · exact check3 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15
  · exact check4 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15
  · exact check5 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15
  · exact check6 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15
  · exact check7 e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15

open Finset
variable {V : Type} [Fintype V]

/-- Summing the two independent copies produces a square. -/
private lemma gram (f : V → ℤ) (w : ℤ) (hw : 0 ≤ w) :
    0 ≤ ∑ x, ∑ y, w * f x * f y := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [mul_assoc, ← sq]
  exact mul_nonneg hw (sq_nonneg _)

private lemma ok_psd2_1 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 2 = r) :
    0 ≤ ∑ u, ∑ v, bpsd2_1 (x u) (x v) := by
  by_cases h : r = 1
  · simp only [bpsd2_1, hr, h, if_true, Finset.sum_add_distrib]
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f7 (x u)) 383179 (by decide)) (gram (fun u => f11 (x u)) 831669 (by decide))) (gram (fun u => f20 (x u)) 270897 (by decide))) (gram (fun u => f23 (x u)) 1442922 (by decide))) (gram (fun u => f24 (x u)) 819261 (by decide))) (gram (fun u => f31 (x u)) 566007 (by decide)))
  · simp [bpsd2_1, hr, h]

private lemma ok_psd2_0 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 2 = r) :
    0 ≤ ∑ u, ∑ v, bpsd2_0 (x u) (x v) := by
  by_cases h : r = 0
  · simp only [bpsd2_0, hr, h, if_true, Finset.sum_add_distrib]
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f8 (x u)) 254715 (by decide)) (gram (fun u => f13 (x u)) 133654 (by decide))) (gram (fun u => f16 (x u)) 499064 (by decide))) (gram (fun u => f17 (x u)) 50644 (by decide))) (gram (fun u => f18 (x u)) 687463 (by decide))) (gram (fun u => f19 (x u)) 1123284 (by decide))) (gram (fun u => f22 (x u)) 522894 (by decide))) (gram (fun u => f30 (x u)) 1219606 (by decide)))
  · simp [bpsd2_0, hr, h]

private lemma ok_u3_2 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bu3_2 (x u) (x v) := by
  by_cases h : r = 2
  · simp only [bu3_2, hr, h, if_true, Finset.sum_add_distrib]
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (gram (fun u => f9 (x u)) 3894376 (by decide)) (gram (fun u => f27 (x u)) 1517435 (by decide))) (gram (fun u => f28 (x u)) 853399 (by decide))) (gram (fun u => f36 (x u)) 1870494 (by decide))) (gram (fun u => f37 (x u)) 1570232 (by decide)))
  · simp [bu3_2, hr, h]

private lemma ok_t3_0 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bt3_0 (x u) (x v) := by
  by_cases h : r = 0
  · simp only [bt3_0, hr, h, if_true, Finset.sum_add_distrib]
    exact (add_nonneg (add_nonneg (gram (fun u => f10 (x u)) 146035 (by decide)) (gram (fun u => f15 (x u)) 666053 (by decide))) (gram (fun u => f29 (x u)) 270839 (by decide)))
  · simp [bt3_0, hr, h]

private lemma ok_u3_0 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bu3_0 (x u) (x v) := by
  by_cases h : r = 0
  · simp only [bu3_0, hr, h, if_true]
    exact (gram (fun u => f12 (x u)) 399335 (by decide))
  · simp [bu3_0, hr, h]

private lemma ok_d3_3 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bd3_3 (x u) (x v) := by
  by_cases h : r = 3
  · simp only [bd3_3, hr, h, if_true]
    exact (gram (fun u => f14 (x u)) 1596294 (by decide))
  · simp [bd3_3, hr, h]

private lemma ok_psd4_12 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 64 = r) :
    0 ≤ ∑ u, ∑ v, bpsd4_12 (x u) (x v) := by
  by_cases h : r = 12
  · simp only [bpsd4_12, hr, h, if_true]
    exact (gram (fun u => f21 (x u)) 1579131 (by decide))
  · simp [bpsd4_12, hr, h]

private lemma ok_psd4_1 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 64 = r) :
    0 ≤ ∑ u, ∑ v, bpsd4_1 (x u) (x v) := by
  by_cases h : r = 1
  · simp only [bpsd4_1, hr, h, if_true, Finset.sum_add_distrib]
    exact (add_nonneg (gram (fun u => f25 (x u)) 1215164 (by decide)) (gram (fun u => f32 (x u)) 261734 (by decide)))
  · simp [bpsd4_1, hr, h]

private lemma ok_d3_0 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bd3_0 (x u) (x v) := by
  by_cases h : r = 0
  · simp only [bd3_0, hr, h, if_true]
    exact (gram (fun u => f26 (x u)) 836521 (by decide))
  · simp [bd3_0, hr, h]

private lemma ok_psd4_3 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 64 = r) :
    0 ≤ ∑ u, ∑ v, bpsd4_3 (x u) (x v) := by
  by_cases h : r = 3
  · simp only [bpsd4_3, hr, h, if_true]
    exact (gram (fun u => f33 (x u)) 107672 (by decide))
  · simp [bpsd4_3, hr, h]

private lemma ok_d3_5 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bd3_5 (x u) (x v) := by
  by_cases h : r = 5
  · simp only [bd3_5, hr, h, if_true]
    exact (gram (fun u => f34 (x u)) 203180 (by decide))
  · simp [bd3_5, hr, h]

private lemma ok_s3_3 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bs3_3 (x u) (x v) := by
  by_cases h : r = 3
  · simp only [bs3_3, hr, h, if_true]
    exact (gram (fun u => f35 (x u)) 1482841 (by decide))
  · simp [bs3_3, hr, h]

private lemma ok_psd2 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 2 = r) :
    0 ≤ ∑ u, ∑ v, bpsd2 (x u) (x v) := by
  simp only [bpsd2, Finset.sum_add_distrib]
  exact (add_nonneg (ok_psd2_1 x r hr) (ok_psd2_0 x r hr))

private lemma ok_psd4 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 64 = r) :
    0 ≤ ∑ u, ∑ v, bpsd4 (x u) (x v) := by
  simp only [bpsd4, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (ok_psd4_12 x r hr) (ok_psd4_1 x r hr)) (ok_psd4_3 x r hr))

private lemma ok_d3 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bd3 (x u) (x v) := by
  simp only [bd3, Finset.sum_add_distrib]
  exact (add_nonneg (add_nonneg (ok_d3_3 x r hr) (ok_d3_0 x r hr)) (ok_d3_5 x r hr))

private lemma ok_u3 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bu3 (x u) (x v) := by
  simp only [bu3, Finset.sum_add_distrib]
  exact (add_nonneg (ok_u3_2 x r hr) (ok_u3_0 x r hr))

private lemma ok_t3 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bt3 (x u) (x v) := by
  simp only [bt3]
  exact (ok_t3_0 x r hr)

private lemma ok_s3 (x : V → ℕ) (r : ℕ) (hr : ∀ v, x v % 8 = r) :
    0 ≤ ∑ u, ∑ v, bs3 (x u) (x v) := by
  simp only [bs3]
  exact (ok_s3_3 x r hr)

private lemma prefix2 (a b c d e f : Bool) :
    bits4 a b c d e f % 2 = a.toNat := by
  revert a b c d e f
  decide +kernel

private lemma prefix3 (a b c d e f : Bool) :
    bits4 a b c d e f % 8 = bits3 a b c := by
  revert a b c d e f
  decide +kernel

private lemma prefix4 (a b c d e f g h i j : Bool) :
    bits5 a b c d e f g h i j % 64 = bits4 a b c d e f := by
  revert a b c d e f g h i j
  decide +kernel

private lemma weightL (x : ℕ) : 0 ≤ wtL x := by
  unfold wtL
  split_ifs <;> decide

private lemma weightR (a b c d e f : Bool) :
    wtR (bits4 a b c d e f) = 0 ∨
      (0 ≤ wtR (bits4 a b c d e f) ∧ a = false ∧ b = false ∧ c = false) := by
  revert a b c d e f
  decide +kernel

private lemma weightT (a b c d e f g h i j : Bool) :
    wtT (bits5 a b c d e f g h i j) = 0 ∨
      (0 ≤ wtT (bits5 a b c d e f g h i j) ∧ a = false ∧ b = false ∧ c = false) := by
  revert a b c d e f g h i j
  decide +kernel

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def bit (x y : V) : Bool := decide (G.Adj x y)

private def enc4 (a b c d : V) : ℕ :=
  bits4 (bit G a b) (bit G a c) (bit G b c) (bit G a d) (bit G b d) (bit G c d)

private def enc5 (a b c d e : V) : ℕ :=
  bits5 (bit G a b) (bit G a c) (bit G b c) (bit G a d) (bit G b d) (bit G c d)
    (bit G a e) (bit G b e) (bit G c e) (bit G d e)

private def enc6 (a b c d e f : V) : ℕ :=
  bits6 (bit G a b) (bit G a c) (bit G b c) (bit G a d) (bit G b d) (bit G c d)
    (bit G a e) (bit G b e) (bit G c e) (bit G d e)
    (bit G a f) (bit G b f) (bit G c f) (bit G d f) (bit G e f)

private def eval6 (a b c d e f : V) : ℤ :=
  score (bit G a b) (bit G a c) (bit G b c) (bit G a d) (bit G b d) (bit G c d)
    (bit G a e) (bit G b e) (bit G c e) (bit G d e)
    (bit G a f) (bit G b f) (bit G c f) (bit G d f) (bit G e f)

omit [Fintype V] in
private lemma bit_row (S : Finset V) (x : V) :
    (∑ y ∈ S, ((bit G x y).toNat : ℤ)) = (#(S.filter (G.Adj x)) : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [bit, h]

private lemma bit_degree (x : V) :
    (∑ y, ((bit G x y).toNat : ℤ)) = ((G.neighborSet x).ncard : ℤ) := by
  rw [bit_row, show G.neighborSet x = ↑(univ.filter (G.Adj x)) by ext; simp]
  rw [Set.ncard_coe_finset]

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

private lemma bit_pair (x y : V) :
    (∑ z, ((bit G x z || bit G y z).toNat : ℤ)) =
      ((G.neighborSet x ∪ G.neighborSet y).ncard : ℤ) := by
  rw [show G.neighborSet x ∪ G.neighborSet y =
    ↑(univ.filter (fun z => G.Adj x z ∨ G.Adj y z)) by ext; simp]
  rw [Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [bit,hx,hy]

private lemma bit_triple (x y z : V) :
    (∑ v, ((bit G x v || bit G y v || bit G z v).toNat : ℤ)) =
      ((G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard : ℤ) := by
  rw [show G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z =
    ↑(univ.filter (fun v => (G.Adj x v ∨ G.Adj y v) ∨ G.Adj z v)) by ext; simp]
  rw [Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hx : G.Adj x v <;> by_cases hy : G.Adj y v <;> by_cases hz : G.Adj z v <;>
    simp [bit,hx,hy,hz]

/-- A sparse-half counterexample has edge density at least 4/25 on every
set of at least half the vertices, using ordered pairs. Delete one vertex
at a time and double count the edges lost. -/
private lemma density [DecidableEq V] (hn : 21 ≤ Fintype.card V)
    (h : ∀ U : Set V, Fintype.card V ≤ 2*U.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce U).edgeSet.ncard)
    (S : Finset V) (hs : Fintype.card V ≤ 2* #S + 1) :
    2 * #S ^ 2 ≤ 25 * (G.induce (S : Set V)).edgeSet.ncard := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hb : 2* #S ≤ Fintype.card V
    · have he := h S (by rw [Set.ncard_coe_finset]; exact hs)
      have hq := Nat.pow_le_pow_left hb 2
      linarith only [he,hq]
    let e := (G.induce (S : Set V)).edgeSet.ncard
    let t := #S - 1
    have ht : #S = t+1 := by unfold t; omega
    have hsum : (∑ y ∈ S, (2*t^2 + 25* #(S.filter (G.Adj y)))) ≤ ∑ _ ∈ S, 25*e := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hc : #(S.erase y) = t := Finset.card_erase_of_mem hy
      have hi := ih (S.erase y) (Finset.erase_ssubset hy) (by omega)
      rw [hc] at hi
      have hr := SparseNonedge.erase_cost G S hy
      change _ + _ = e at hr
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ 25, ← SparseNonedge.count G S] at hsum
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    change #S * (2*t^2) + 25*(2*e) ≤ #S * (25*e) at hsum
    change 2 * #S ^ 2 ≤ 25*e
    rw [ht] at hsum ⊢
    by_contra! hlt
    zify at hsum hlt
    have ht' : (1:ℤ) < t := by omega
    linarith only [hsum, ht', mul_lt_mul_of_pos_left hlt (sub_pos.mpr ht')]

omit [Fintype V] in
private lemma pair_formula (S : Finset V) (p : ℤ) :
    (∑ x ∈ S, ∑ y ∈ S, (100000*((bit G x y).toNat : ℤ) - p)) =
      100000*(∑ x ∈ S, ∑ y ∈ S, ((bit G x y).toNat : ℤ)) - (#S : ℤ)^2*p := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum _ _ (100000 : ℤ)]
  ring

private lemma lower_term (he : 11196*Fintype.card V ^ 2 < 100000*G.edgeSet.ncard)
    (a b c d : V) :
    0 ≤ ∑ e, ∑ f, wtL (enc4 G a b c d) * (100000*((bit G e f).toNat : ℤ) - 22392) := by
  simp_rw [← Finset.mul_sum _ _ (wtL _)]
  apply mul_nonneg (weightL _)
  rw [pair_formula, bit_edges, Finset.card_univ]
  zify at he
  linarith only [he]

private lemma triple_sum
    (ht : ∀ a b c, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (a b c : V) (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c) :
    0 ≤ ∑ f, (50000 - 100000*((bit G a f || bit G b f || bit G c f).toNat : ℤ)) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (100000 : ℤ), bit_triple,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h := ht a b c hab hac hbc
  omega

private lemma triple_term
    (ht : ∀ a b c, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (a b c d e : V) :
    0 ≤ ∑ f, wtT (enc5 G a b c d e) *
      (50000 - 100000*((bit G a f || bit G b f || bit G c f).toNat : ℤ)) := by
  rw [← Finset.mul_sum]
  unfold enc5
  rcases weightT (bit G a b) (bit G a c) (bit G b c) (bit G a d) (bit G b d) (bit G c d)
    (bit G a e) (bit G b e) (bit G c e) (bit G d e) with h | ⟨hw,hab,hac,hbc⟩
  · rw [h,zero_mul]
  · simp only [bit, decide_eq_false_iff_not] at hab hac hbc
    exact mul_nonneg hw (triple_sum G ht a b c hab hac hbc)

private lemma residual_sum [DecidableEq V] (hn : 21 ≤ Fintype.card V)
    (h : ∀ U : Set V, Fintype.card V ≤ 2*U.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce U).edgeSet.ncard)
    (ht : ∀ a b c, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (a b c : V) (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c) :
    0 ≤ ∑ e, ∑ f, if bit G a e || bit G b e || bit G c e || bit G a f || bit G b f || bit G c f
      then 0 else 100000*((bit G e f).toNat : ℤ) - 16000 := by
  let P := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
  let S := univ.filter fun v => (bit G a v || bit G b v || bit G c v) = false
  have hS : (S : Set V) = Pᶜ := by
    ext v
    simp [S,P,bit]
  have hs : #S + P.ncard = Fintype.card V := by
    rw [← Set.ncard_coe_finset,hS]
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard P
  have hp : 2*P.ncard < Fintype.card V := ht a b c hab hac hbc
  have hd := density G hn h S (by omega)
  have hcount : (∑ e ∈ S, ∑ f ∈ S, ((bit G e f).toNat : ℤ)) =
      2*((G.induce (S : Set V)).edgeSet.ncard : ℤ) := by
    simp only [bit_row]
    rw [← Nat.cast_sum, ← SparseNonedge.count]
    push_cast
    rfl
  have aux : 0 ≤ ∑ e ∈ S, ∑ f ∈ S, (100000*((bit G e f).toNat : ℤ) - 16000) := by
    rw [pair_formula, hcount]
    zify at hd
    linear_combination 8000 * hd
  apply le_trans aux
  apply le_of_eq
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : (bit G a e || bit G b e || bit G c e) = false
  · rw [if_pos he, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [he, Bool.false_or]
    cases (bit G a f || bit G b f || bit G c f) <;> simp
  · have he' : (bit G a e || bit G b e || bit G c e) = true := Bool.eq_true_of_not_eq_false he
    simp [he']

private lemma residual_term [DecidableEq V] (hn : 21 ≤ Fintype.card V)
    (h : ∀ U : Set V, Fintype.card V ≤ 2*U.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce U).edgeSet.ncard)
    (ht : ∀ a b c, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (a b c d : V) :
    0 ≤ ∑ e, ∑ f, wtR (enc4 G a b c d) *
      (if bit G a e || bit G b e || bit G c e || bit G a f || bit G b f || bit G c f
      then 0 else 100000*((bit G e f).toNat : ℤ) - 16000) := by
  simp_rw [← Finset.mul_sum _ _ (wtR _)]
  unfold enc4
  rcases weightR (bit G a b) (bit G a c) (bit G b c) (bit G a d) (bit G b d) (bit G c d)
      with hw | ⟨hw,hab,hac,hbc⟩
  · rw [hw,zero_mul]
  · simp only [bit, decide_eq_false_iff_not] at hab hac hbc
    exact mul_nonneg hw (residual_sum G hn h ht a b c hab hac hbc)

private lemma psd2_term (a b : V) :
    0 ≤ ∑ c, ∑ d, ∑ e, ∑ f, bpsd2 (enc4 G a b c d) (enc4 G a b e f) * 100000 := by
  have hv := ok_psd2 (fun p : V × V => enc4 G a b p.1 p.2) (bit G a b).toNat
    (fun _ => prefix2 _ _ _ _ _ _)
  simp only [Fintype.sum_prod_type] at hv
  simp_rw [← Finset.sum_mul _ _ (100000 : ℤ)]
  exact mul_nonneg hv (by decide)

private lemma psd4_term (a b c d : V) :
    0 ≤ ∑ e, ∑ f, bpsd4 (enc5 G a b c d e) (enc5 G a b c d f) * 100000 := by
  have hv := ok_psd4 (enc5 G a b c d) (enc4 G a b c d)
    (fun _ => prefix4 _ _ _ _ _ _ _ _ _ _)
  simp_rw [← Finset.sum_mul _ _ (100000 : ℤ)]
  exact mul_nonneg hv (by decide)

private lemma product3 (x : V → V → ℤ) (y : V → ℤ)
    (hx : 0 ≤ ∑ u, ∑ v, x u v) (hy : 0 ≤ ∑ z, y z) :
    0 ≤ ∑ u, ∑ v, ∑ z, x u v * y z := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_nonneg hx hy

private lemma d3_term (hd : ∀ x, 1000*(G.neighborSet x).ncard < 257*Fintype.card V)
    (a b c : V) :
    0 ≤ ∑ d, ∑ e, ∑ f, bd3 (enc4 G a b c d) (enc4 G a b c e) *
        (25700 - 100000*((bit G a f).toNat : ℤ)) := by
  apply product3 (fun d e => bd3 (enc4 G a b c d) (enc4 G a b c e))
    (fun f => 25700 - 100000*((bit G a f).toNat : ℤ))
  · exact ok_d3 (enc4 G a b c) (bits3 (bit G a b) (bit G a c) (bit G b c))
      (fun _ => prefix3 _ _ _ _ _ _)
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (100000 : ℤ), bit_degree,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have ha := hd a
    omega

private lemma s3_term
    (hs : ∀ x y, G.Adj x y →
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V)
    (a b c : V) :
    0 ≤ ∑ d, ∑ e, ∑ f, bs3 (enc4 G a b c d) (enc4 G a b c e) *
        (50000 - 100000*(((bit G a f).toNat : ℤ) + (bit G b f).toNat)) := by
  by_cases hab : G.Adj a b
  · apply product3 (fun d e => bs3 (enc4 G a b c d) (enc4 G a b c e))
      (fun f => 50000 - 100000*(((bit G a f).toNat : ℤ) + (bit G b f).toNat))
    · exact ok_s3 (enc4 G a b c) (bits3 (bit G a b) (bit G a c) (bit G b c))
        (fun _ => prefix3 _ _ _ _ _ _)
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (100000 : ℤ), Finset.sum_add_distrib,
        bit_degree, bit_degree, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have ha := hs a b hab
      omega
  · have gate : ∀ p q : Bool, bits3 false p q ≠ 3 := by decide
    have he : bit G a b = false := by simp [bit,hab]
    have hn (d : V) : enc4 G a b c d % 8 ≠ 3 := by
      rw [enc4,prefix3,he]
      exact gate _ _
    simp [bs3,bs3_3,hn]

private lemma u3_term
    (hu : ∀ x y, ¬ G.Adj x y →
      5 * (G.neighborSet x ∪ G.neighborSet y).ncard < 2*Fintype.card V)
    (a b c : V) :
    0 ≤ ∑ d, ∑ e, ∑ f, bu3 (enc4 G a b c d) (enc4 G a b c e) *
        (40000 - 100000*((bit G a f || bit G b f).toNat : ℤ)) := by
  by_cases hab : G.Adj a b
  · have gate : ∀ p q : Bool, bits3 true p q ≠ 2 ∧ bits3 true p q ≠ 0 := by decide
    have he : bit G a b = true := by simp [bit,hab]
    have hn (d : V) : enc4 G a b c d % 8 ≠ 2 ∧ enc4 G a b c d % 8 ≠ 0 := by
      rw [enc4,prefix3,he]
      exact gate _ _
    simp [bu3,bu3_2,bu3_0,fun d => (hn d).1,fun d => (hn d).2]
  · apply product3 (fun d e => bu3 (enc4 G a b c d) (enc4 G a b c e))
      (fun f => 40000 - 100000*((bit G a f || bit G b f).toNat : ℤ))
    · exact ok_u3 (enc4 G a b c) (bits3 (bit G a b) (bit G a c) (bit G b c))
        (fun _ => prefix3 _ _ _ _ _ _)
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (100000 : ℤ),
        bit_pair, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have ha := hu a b hab
      omega

private lemma t3_term
    (ht : ∀ a b c, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V)
    (a b c : V) :
    0 ≤ ∑ d, ∑ e, ∑ f, bt3 (enc4 G a b c d) (enc4 G a b c e) *
        (50000 - 100000*((bit G a f || bit G b f || bit G c f).toNat : ℤ)) := by
  by_cases hab : ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c
  · apply product3 (fun d e => bt3 (enc4 G a b c d) (enc4 G a b c e))
      (fun f => 50000 - 100000*((bit G a f || bit G b f || bit G c f).toNat : ℤ))
    · exact ok_t3 (enc4 G a b c) (bits3 (bit G a b) (bit G a c) (bit G b c))
        (fun _ => prefix3 _ _ _ _ _ _)
    · exact triple_sum G ht a b c hab.1 hab.2.1 hab.2.2
  · have gate : ∀ p q r : Bool, bits3 p q r = 0 → p = false ∧ q = false ∧ r = false := by decide
    have hn (d : V) : enc4 G a b c d % 8 ≠ 0 := by
      rw [enc4,prefix3]
      intro he
      apply hab
      simpa only [bit,decide_eq_false_iff_not] using gate _ _ _ he
    simp [bt3,bt3_0,hn]

/-- Separate the 38 terms into nine groups with the same last positions.
The conditional estimates follow from ordinary finite sums. -/
private lemma total_nonnegative [DecidableEq V] (hn : 21 ≤ Fintype.card V)
    (h : ∀ U : Set V, Fintype.card V ≤ 2*U.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce U).edgeSet.ncard)
    (he : 11196*Fintype.card V ^ 2 < 100000*G.edgeSet.ncard)
    (hd : ∀ x, 1000*(G.neighborSet x).ncard < 257*Fintype.card V)
    (hs : ∀ x y, G.Adj x y →
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V)
    (hu : ∀ x y, ¬ G.Adj x y →
      5 * (G.neighborSet x ∪ G.neighborSet y).ncard < 2*Fintype.card V)
    (ht : ∀ a b c, ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard < Fintype.card V) :
    0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, eval6 G a b c d e f := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  simp only [eval6,score,Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => lower_term G he a b c d
  · exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
      Finset.sum_nonneg fun e _ => triple_term G ht a b c d e
  · exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => residual_term G hn h ht a b c d
  · exact psd2_term G a b
  · exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => psd4_term G a b c d
  · exact Finset.sum_nonneg fun c _ => d3_term G hd a b c
  · exact Finset.sum_nonneg fun c _ => u3_term G hu a b c
  · exact Finset.sum_nonneg fun c _ => t3_term G ht a b c
  · exact Finset.sum_nonneg fun c _ => s3_term G hs a b c

private lemma sum_swap (p : V → V → V → V → V → V → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, p a b c d f e) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, p a b c d e f := by
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_comm

private lemma sum_rotate (p : V → V → V → V → V → V → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, p b c d e f a) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, p a b c d e f := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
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

private lemma splitPotential (g : ℕ) : potential g = fluxA g + fluxB g := by
  unfold fluxA fluxB
  split <;> simp

private def SignTest : Prop :=
  ∀ e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 : Bool,
    ok e01 e02 e12 e03 e13 e23 e04 e14 e24 e34 e05 e15 e25 e35 e45 = true

omit [Fintype V] in
private lemma pointwise (hcalc : SignTest) (hTF : G.CliqueFree 3) (a b c d e f : V) :
    eval6 G a b c d e f + 9007199254740992 *
      (fluxA (enc6 G a b c d f e) + fluxB (enc6 G b c d e f a) - potential (enc6 G a b c d e f)) < 0 := by
  have hbad (x y z : V) : (bit G x y && bit G x z && bit G y z) = false := by
    classical
    by_cases hx : G.Adj x y
    · by_cases hz : G.Adj x z
      · have hy : ¬ G.Adj y z := fun hy =>
          hTF {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx,hz,hy⟩)
        simp [bit,hy]
      · simp [bit,hz]
    · simp [bit,hx]
  have hv := hcalc (bit G a b) (bit G a c) (bit G b c) (bit G a d) (bit G b d) (bit G c d)
    (bit G a e) (bit G b e) (bit G c e) (bit G d e)
    (bit G a f) (bit G b f) (bit G c f) (bit G d f) (bit G e f)
  simp only [ok,bad,hbad,Bool.false_or,Bool.false_eq_true,if_false,decide_eq_true_eq] at hv
  have sym (x y : V) : bit G x y = bit G y x := by simp only [bit,G.adj_comm x y]
  unfold eval6 enc6
  rw [sym f e,sym b a,sym c a,sym d a,sym e a,sym f a]
  exact hv

/-- Sum the checked inequalities. The swap and cyclic shift permute all
ordered six-tuples, so the potential terms cancel exactly. -/
private lemma total_negative (hcalc : SignTest) [Nonempty V] (hTF : G.CliqueFree 3) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, eval6 G a b c d e f) < 0 := by
  let p := fun a b c d e f => fluxA (enc6 G a b c d e f)
  let q := fun a b c d e f => fluxB (enc6 G a b c d e f)
  have hn : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, (eval6 G a b c d e f + 9007199254740992 *
      (p a b c d f e + q b c d e f a - (p a b c d e f + q a b c d e f)))) < 0 := by
    refine negative fun a => negative fun b => negative fun c =>
      negative fun d => negative fun e => negative fun f => ?_
    have hx := pointwise G hcalc hTF a b c d e f
    rw [splitPotential] at hx
    exact hx
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum _ _ (9007199254740992 : ℤ)] at hn
  rw [sum_swap p,sum_rotate q,sub_self,mul_zero,add_zero] at hn
  exact hn

end SixTest

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ c n e d C a E hTF hn _ _ ehi _ _ hα _ htri _ _ hdeg _ hend _ _
    hsort hmid hp ht
  have he := (SparseFour.graph_window V G c hn ehi hα hsort hmid hp ht).2.2
  by_contra! h
  have hu : ∀ x y, ¬ G.Adj x y → 5 * (G.neighborSet x ∪ G.neighborSet y).ncard < 2*n := by
    intro x y hxy
    by_contra! hcover
    obtain ⟨U,hU,hE⟩ := SparseNonedge.sparse_half G hTF htri hxy hcover
    exact (not_lt_of_ge hE) (h U hU)
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 21) hn)
  exact (not_lt_of_ge (SixTest.total_nonnegative G hn h he hdeg hend hu htri))
    (SixTest.total_negative G SixTest.allSigns hTF)
