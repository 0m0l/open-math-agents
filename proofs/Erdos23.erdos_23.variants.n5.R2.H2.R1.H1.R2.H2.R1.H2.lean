import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1

-- Step Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H2
-- Credit: @Digital-ZEL
/-!
# The degree-eleven and degree-twelve step in the 22-vertex cut bound

Delete a pivot and its independent neighborhood. With degree twelve the
nine-vertex graph left over is either sparse or bipartite with at most
two missing cross edges. For degree eleven we similarly dispose of
at most 17 edges and at least 22 edges. In the remaining interval
the proof uses a finite certificate, verified entirely in the kernel.

* Scan.advance adds back a minimum-degree vertex. Each possible independent
  neighborhood with admissible degree has an explicit relabelling witness.
  Starting from the empty graph, this proves that the ten-vertex list
  covers every case. No external completeness hypothesis is used.
* Core10.cert checks integer weights on cuts and domination of every one
  of the 1024 masks by a tested mask unless it contains an edge.
  Averaging gives one cut for all eleven independent attachments together.
* Core10.liftCertificate transfers that cut to an arbitrary labelling of
  the original remainder. The objective counts each edge twice.

The candidate graphs were generated using nauty geng and the candidate
weights by linear programming. Both are untrusted discovery tools.
The actual argument uses explicit integer data and ordinary Lean proofs.
-/

/- A density threshold for the nine-vertex remainder of a triangle-free graph. -/
namespace Nine
open Finset SimpleGraph
open scoped Classical

abbrev V := Fin 25

/-- If no edge has endpoint degrees adding to at least nine, equality
in the second-moment bound forces degree four throughout. -/
theorem cover_or_regular (K : SimpleGraph V) (T : Finset V) (size : T.card = 9)
    (dense : 36 ≤ ∑ x ∈ T, (T.filter (K.Adj x)).card) :
    (∃ x ∈ T, ∃ y ∈ T, K.Adj x y ∧
       9 ≤ (T.filter (K.Adj x)).card + (T.filter (K.Adj y)).card) ∨
    (∀ x ∈ T, 4 ≤ (T.filter (K.Adj x)).card) := by
  let d (x : V) := (T.filter (K.Adj x)).card
  let a (i j : V) : ℕ := if K.Adj i j then 1 else 0
  have row (i : V) : (∑ j ∈ T, a i j) = d i := by simp only [d, a, card_filter]
  by_cases big : ∃ x ∈ T, ∃ y ∈ T, K.Adj x y ∧ 9 ≤ d x + d y
  · exact Or.inl big
  right
  have moment : (∑ i ∈ T, d i * d i) + (∑ i ∈ T, d i * d i) ≤
      8 * ∑ i ∈ T, d i := by
    have L : (∑ i ∈ T, ∑ j ∈ T, d i * a i j) = ∑ i ∈ T, d i * d i := by
      simp_rw [← mul_sum, row]
    have R : (∑ i ∈ T, ∑ j ∈ T, d j * a i j) = ∑ i ∈ T, d i * d i := by
      rw [sum_comm, ← L]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [a, adj_comm]
    rw [← congrArg₂ (· + ·) L R, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib, ← row i, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [row i]
    by_cases h : K.Adj i j
    · have small : ¬ 9 ≤ d i + d j := fun h' => big ⟨i,hi,j,hj,h,h'⟩
      simp only [a, if_pos h, mul_one]
      omega
    · simp [a,h]
  change 36 ≤ ∑ i ∈ T, d i at dense
  intro x hx
  change 4 ≤ d x
  by_contra! bad
  have strict : (∑ i ∈ T, 8 * d i) < ∑ i ∈ T, (d i * d i + 16) := by
    apply sum_lt_sum
    · intro i _
      nlinarith [sq_nonneg ((d i : ℤ) - 4)]
    · exact ⟨x,hx,by interval_cases h : d x <;> decide⟩
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, size] at strict
  omega


/-- A triangle-free graph on nine vertices with at least eighteen edges
has a bipartition. -/
lemma bipartition (K : SimpleGraph V) (tri : K.CliqueFree 3)
    (T : Finset V) (size : T.card = 9)
    (dense : 36 ≤ ∑ x ∈ T, (T.filter (K.Adj x)).card) :
    ∃ A B : Finset V, A ∪ B = T ∧ Disjoint A B ∧
      (∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j) ∧ (∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) := by
  rcases cover_or_regular K T size dense with ⟨x,_,y,_,xy,big⟩ | reg
  · let A := T.filter (K.Adj x)
    let B := T.filter (K.Adj y)
    have dis : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun i hi hj => ?_
      exact tri _ (is3Clique_triple_iff.mpr
        ⟨xy, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩)
    have cover : A ∪ B = T := by
      apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      rw [card_union_of_disjoint dis, size]
      exact big
    have ind (z : V) (i : V) (hi : i ∈ T.filter (K.Adj z)) (j : V)
        (hj : j ∈ T.filter (K.Adj z)) (ij : K.Adj i j) : False :=
      tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2, ij⟩)
    exact ⟨A,B,cover,dis,ind x,ind y⟩
  · let H := K.induce (T : Set V)
    have free : H.CliqueFree 3 :=
      tri.comap (Embedding.induce (T : Set V)).isContained
    have cardH : Fintype.card ↥(T : Set V) = 9 := by simpa using size
    have : Nonempty ↥(T : Set V) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, hx⟩ := H.exists_minimal_degree_vertex
    have deg : (T.filter (K.Adj x.val)).card = H.degree x := by
      rw [card_filter, Finset.sum_subtype T (fun _ => Iff.rfl)]
      change (∑ j, if H.Adj x j then (1 : ℕ) else 0) = H.degree x
      rw [← Finset.sum_filter, ← neighborFinset_eq_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
      simp
    obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := H) (r := 2) free
      (by rw [cardH, hx, ← deg]; exact reg x.val x.property)
    let f (i : V) := if h : i ∈ T then paint ⟨i,h⟩ else 0
    have ne (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ T) (ij : K.Adj i j) : f i ≠ f j := by
      simp only [f, dif_pos hi, dif_pos hj]
      exact paint.valid (show H.Adj ⟨i,hi⟩ ⟨j,hj⟩ from ij)
    refine ⟨T.filter (fun i => f i = 0), T.filter (fun i => f i ≠ 0), ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [mem_union, mem_filter]
      tauto
    · exact Finset.disjoint_left.mpr fun i h g => (mem_filter.mp g).2 (mem_filter.mp h).2
    · intro i hi j hj ij
      simp only [mem_filter] at hi hj
      exact ne i hi.1 j hj.1 ij (hi.2.trans hj.2.symm)
    · intro i hi j hj ij
      simp only [mem_filter] at hi hj
      exact ne i hi.1 j hj.1 ij (by omega)

theorem bipartite_count (K : SimpleGraph V) (T A B : Finset V)
    (cover : A ∪ B = T) (dis : Disjoint A B)
    (ia : ∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j)
    (ib : ∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) :
    (∑ x ∈ T, (T.filter (K.Adj x)).card) = 2 * ∑ x ∈ A, (B.filter (K.Adj x)).card := by
  have left (i : V) (hi : i ∈ A) : T.filter (K.Adj i) = B.filter (K.Adj i) := by
    ext j
    simp only [mem_filter, ← cover, mem_union]
    exact ⟨fun ⟨m,e⟩ => ⟨m.resolve_left (fun h => ia i hi j h e), e⟩,
      fun ⟨m,e⟩ => ⟨Or.inr m,e⟩⟩
  have right (i : V) (hi : i ∈ B) : T.filter (K.Adj i) = A.filter (K.Adj i) := by
    ext j
    simp only [mem_filter, ← cover, mem_union]
    exact ⟨fun ⟨m,e⟩ => ⟨m.resolve_right (fun h => ib i hi j h e), e⟩,
      fun ⟨m,e⟩ => ⟨Or.inl m,e⟩⟩
  have split (f : V → ℕ) : (∑ i ∈ T, f i) = (∑ i ∈ A, f i) + ∑ i ∈ B, f i :=
    by rw [← cover, sum_union dis]
  rw [split, two_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [left i hi]
  · calc
      _ = ∑ i ∈ B, (A.filter (K.Adj i)).card := sum_congr rfl fun i hi => by rw [right i hi]
      _ = _ := by
        simp_rw [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [adj_comm]
end Nine

/- Missing cross edges control the independent attachments to a bipartite core. -/
namespace Nine
open Finset SimpleGraph
open scoped Classical

noncomputable def gaps (K : SimpleGraph V) (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter (fun e => ¬ K.Adj e.1 e.2)

lemma crossCount (K : SimpleGraph V) (A B : Finset V) :
    (gaps K A B).card + (∑ i ∈ A, (B.filter (K.Adj i)).card) = A.card * B.card := by
  have h := card_filter_add_card_filter_not (s := A ×ˢ B) (fun e => K.Adj e.1 e.2)
  rw [card_product] at h
  rw [add_comm]
  unfold gaps
  convert h using 2
  simp only [card_filter, sum_product]

lemma rect_sub (K : SimpleGraph V) (tri : K.CliqueFree 3) (A B : Finset V) (i : V) :
    (A.filter (K.Adj i)) ×ˢ (B.filter (K.Adj i)) ⊆ gaps K A B := by
  rintro ⟨x,y⟩ h
  simp only [mem_product, mem_filter] at h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1, h.2.1⟩, fun xy =>
    tri _ (is3Clique_triple_iff.mpr ⟨h.1.2,h.2.2,xy⟩)⟩

/-- With only two missing edges, all independent attachments with
at least two neighbors on one side can be oriented the same way. -/
lemma sameOrientation (K : SimpleGraph V) (tri : K.CliqueFree 3)
    (A B : Finset V) (small : (gaps K A B).card ≤ 2) :
    (∀ i, (A.filter (K.Adj i)).card ≤ 1 ∨ (B.filter (K.Adj i)).card = 0) ∨
    (∀ i, (B.filter (K.Adj i)).card ≤ 1 ∨ (A.filter (K.Adj i)).card = 0) := by
  by_contra! fail
  obtain ⟨⟨i,ai,bi⟩,⟨j,bj,aj⟩⟩ := fail
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.filter (K.Adj i)).card by omega)
  have sub : (A.filter (K.Adj i)) ×ˢ ({y} : Finset V) ⊆ gaps K A B :=
    (product_subset_product (Subset.refl _) (singleton_subset_iff.mpr hy)).trans
      (rect_sub K tri A B i)
  have eq := eq_of_subset_of_card_le sub (by rw [card_product, card_singleton, mul_one]; omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.filter (K.Adj j)).card by omega)
  have one : B.filter (K.Adj j) ⊆ {y} := by
    intro z hz
    have h : (x,z) ∈ gaps K A B := rect_sub K tri A B j (mem_product.mpr ⟨hx,hz⟩)
    rw [← eq] at h
    exact (mem_product.mp h).2
  have := card_le_card one
  rw [card_singleton] at this
  omega

/-- Either orientation can be used when the sum of their fees is small. -/
lemma pairFees (a b : ℕ) (missing : a * b ≤ 3) :
    min a (b+1) + min b (a+1) ≤ 3 := by
  have small : a ≤ 1 ∨ b ≤ 1 := by
    by_contra! h
    have := Nat.mul_le_mul h.1 h.2
    omega
  omega

lemma fee12 (K : SimpleGraph V) (tri : K.CliqueFree 3) (N A B : Finset V)
    (n : N.card = 12) (missing : (gaps K A B).card ≤ 2) :
    (∑ i ∈ N, min (A.filter (K.Adj i)).card ((B.filter (K.Adj i)).card+1)) ≤ 12 ∨
    (∑ i ∈ N, min (B.filter (K.Adj i)).card ((A.filter (K.Adj i)).card+1)) ≤ 12 := by
  have fee (U Z : Finset V)
      (h : ∀ i, (U.filter (K.Adj i)).card ≤ 1 ∨ (Z.filter (K.Adj i)).card = 0) :
      (∑ i ∈ N, min (U.filter (K.Adj i)).card ((Z.filter (K.Adj i)).card+1)) ≤ 12 := by
    calc
      _ ≤ ∑ _i ∈ N, (1:ℕ) := sum_le_sum fun i _ => by have := h i; omega
      _ = _ := by simp [n]
  exact (sameOrientation K tri A B missing).imp (fee A B) (fee B A)

lemma fee11 (K : SimpleGraph V) (tri : K.CliqueFree 3) (N A B : Finset V)
    (n : N.card = 11) (missing : (gaps K A B).card ≤ 3) :
    (∑ i ∈ N, min (A.filter (K.Adj i)).card ((B.filter (K.Adj i)).card+1)) ≤ 16 ∨
    (∑ i ∈ N, min (B.filter (K.Adj i)).card ((A.filter (K.Adj i)).card+1)) ≤ 16 := by
  have total : (∑ i ∈ N, min (A.filter (K.Adj i)).card ((B.filter (K.Adj i)).card+1)) +
      (∑ i ∈ N, min (B.filter (K.Adj i)).card ((A.filter (K.Adj i)).card+1)) ≤ 33 := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ N, (3:ℕ) := by
        apply sum_le_sum
        intro i _
        apply pairFees
        rw [← card_product]
        exact (card_le_card (rect_sub K tri A B i)).trans missing
      _ = _ := by simp [n]
  omega
end Nine

/- Recover the literal objective in the new degree 11/12 reduction. -/
namespace Nine
open Finset SimpleGraph
open scoped Classical

noncomputable def score (K : SimpleGraph V) (N R S : Finset V) : ℕ :=
  (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0) +
  2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
    (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card

/-- The pivot has no neighbors in the remaining graph. -/
lemma partitionScore (K : SimpleGraph V) (N R A B : Finset V) (v : V)
    (_vr : v ∈ R) (iso : ∀ i ∈ R, ¬ K.Adj v i)
    (cover : A ∪ B = R.erase v) (_dis : Disjoint A B)
    (ia : ∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j)
    (ib : ∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) :
    score K N R A ≤ 2 * ∑ i ∈ N, min (A.filter (K.Adj i)).card ((B.filter (K.Adj i)).card+1) := by
  have part {i : V} (hi : i ∈ R) (ne : i ≠ v) : i ∈ A ∨ i ∈ B :=
    mem_union.mp (cover.symm ▸ mem_erase.mpr ⟨ne,hi⟩ : i ∈ A ∪ B)
  have zero : (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ A ↔ j ∈ A) then (1 : ℕ) else 0) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg ?_
    rintro ⟨ij,h⟩
    have iv : i ≠ v := fun eq => iso j hj (eq ▸ ij)
    have jv : j ≠ v := fun eq => iso i hi (eq ▸ ij.symm)
    by_cases a : i ∈ A
    · exact ia i a j (h.mp a) ij
    · exact ib i ((part hi iv).resolve_left a) j ((part hj jv).resolve_left (mt h.mpr a)) ij
  rw [score, zero, zero_add]
  refine Nat.mul_le_mul_left _ (sum_le_sum fun i _ => min_le_min ?_ ?_)
  · refine card_le_card fun j hj => ?_
    obtain ⟨_,ij,jA⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨jA,ij⟩
  · apply le_trans _ (card_insert_le v (B.filter (K.Adj i)))
    refine card_le_card fun j hj => ?_
    obtain ⟨jr,ij,nA⟩ := mem_filter.mp hj
    by_cases jv : j = v
    · exact mem_insert.mpr (Or.inl jv)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨(part jr jv).resolve_left nA,ij⟩))

lemma emptyScore (K : SimpleGraph V) (N R : Finset V) (v : V)
    (vr : v ∈ R) (iso : ∀ i ∈ R, ¬ K.Adj v i) :
    score K N R ∅ = ∑ i ∈ R.erase v, ((R.erase v).filter (K.Adj i)).card := by
  simp only [score, notMem_empty, and_false, filter_false, card_empty, Nat.zero_min,
    sum_const_zero, mul_zero, add_zero, iff_self, and_true]
  simp only [card_filter]
  rw [← add_sum_erase R _ vr]
  rw [show (∑ j ∈ R, if K.Adj v j then (1 : ℕ) else 0) = 0 from
    sum_eq_zero fun j hj => if_neg (iso j hj), zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase R _ vr, if_neg (fun e => iso i (mem_of_mem_erase hi) e.symm), zero_add]

lemma degreeTwelve (K : SimpleGraph V) (tri : K.CliqueFree 3) (N R : Finset V)
    (v : V) (vr : v ∈ R) (iso : ∀ i ∈ R, ¬ K.Adj v i)
    (n : N.card = 12) (size : (R.erase v).card = 9) :
    ∃ S ⊆ R, score K N R S ≤ 34 := by
  let T := R.erase v
  by_cases sparse : score K N R ∅ ≤ 34
  · exact ⟨∅,empty_subset _,sparse⟩
  rw [emptyScore K N R v vr iso] at sparse
  have even : ∃ k, (∑ i ∈ T, (T.filter (K.Adj i)).card) = 2 * k := by
    let H := K.induce (T : Set V)
    have row (i : ↥(T : Set V)) : (T.filter (K.Adj i.val)).card = H.degree i := by
      rw [card_filter, Finset.sum_subtype T (fun _ => Iff.rfl)]
      change (∑ j, if H.Adj i j then (1 : ℕ) else 0) = H.degree i
      rw [← sum_filter, ← neighborFinset_eq_filter, sum_const, nsmul_eq_mul, mul_one,
        card_neighborFinset_eq_degree]
      simp
    refine ⟨H.edgeFinset.card, ?_⟩
    rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
    simp_rw [row]
    exact H.sum_degrees_eq_twice_card_edges
  obtain ⟨k,hk⟩ := even
  change ¬ (∑ i ∈ T, (T.filter (K.Adj i)).card) ≤ 34 at sparse
  have dense : 36 ≤ ∑ i ∈ T, (T.filter (K.Adj i)).card := by omega
  obtain ⟨A,B,cover,dis,ia,ib⟩ := bipartition K tri T size dense
  have mass := card_union_of_disjoint dis
  rw [cover] at mass
  have mass' : A.card + B.card = 9 := mass.symm.trans size
  have bound : A.card * B.card ≤ 20 := by
    nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
  rw [bipartite_count K T A B cover dis ia ib] at dense
  have cross := crossCount K A B
  have gap : (gaps K A B).card ≤ 2 := by omega
  have sub : A ∪ B ⊆ R := cover.symm ▸ (erase_subset v R)
  rcases fee12 K tri N A B n gap with h | h
  · exact ⟨A,subset_union_left.trans sub,(partitionScore K N R A B v vr iso cover dis ia ib).trans
      ((Nat.mul_le_mul_left _ h).trans (by decide))⟩
  · exact ⟨B,subset_union_right.trans sub,(partitionScore K N R B A v vr iso
      ((union_comm _ _).trans cover) dis.symm ib ia).trans ((Nat.mul_le_mul_left _ h).trans (by decide))⟩
end Nine

/- Ten-vertex triangle-free cores with at least 22 edges are bipartite. -/
namespace Nine
open Finset SimpleGraph
open scoped Classical

lemma eraseCount (K : SimpleGraph V) (T : Finset V) (x : V) (hx : x ∈ T) :
    (∑ i ∈ T, (T.filter (K.Adj i)).card) =
    (∑ i ∈ T.erase x, ((T.erase x).filter (K.Adj i)).card) + 2 * (T.filter (K.Adj x)).card := by
  have split (i : V) : (T.filter (K.Adj i)).card =
      ((T.erase x).filter (K.Adj i)).card + if K.Adj x i then 1 else 0 := by
    simp only [card_filter]
    rw [← add_sum_erase T _ hx, add_comm, K.adj_comm i x]
  have pivot : (∑ i ∈ T.erase x, if K.Adj x i then 1 else 0) = (T.filter (K.Adj x)).card := by
    rw [card_filter, ← add_sum_erase T _ hx]
    simp
  rw [← add_sum_erase T _ hx]
  conv_lhs =>
    rhs
    arg 2
    ext i
    rw [split i]
  rw [sum_add_distrib, pivot]
  omega

lemma addVertex (K : SimpleGraph V) (tri : K.CliqueFree 3)
    (T A B : Finset V) (x : V) (hx : x ∈ T) (size : T.card = 10)
    (dense : 44 ≤ ∑ z ∈ T, (T.filter (K.Adj z)).card)
    (cover : A ∪ B = T.erase x) (dis : Disjoint A B)
    (ia : ∀ i ∈ A, ∀ j ∈ A, ¬ K.Adj i j)
    (ib : ∀ i ∈ B, ∀ j ∈ B, ¬ K.Adj i j) :
    ∃ U Z : Finset V, U ∪ Z = T ∧ Disjoint U Z ∧
      (∀ i ∈ U, ∀ j ∈ U, ¬ K.Adj i j) ∧ (∀ i ∈ Z, ∀ j ∈ Z, ¬ K.Adj i j) := by
  have mass := card_union_of_disjoint dis
  rw [cover,card_erase_of_mem hx,size] at mass
  have bound : A.card * B.card ≤ 20 := by
    nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
  have total : (T.filter (K.Adj x)).card =
      (A.filter (K.Adj x)).card + (B.filter (K.Adj x)).card := by
    have erase : (T.erase x).filter (K.Adj x) = T.filter (K.Adj x) := by
      ext i
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
    rw [← erase,← cover,filter_union,card_union_of_disjoint
      (dis.mono (filter_subset _ _) (filter_subset _ _))]
  have empty : (A.filter (K.Adj x)).card = 0 ∨ (B.filter (K.Adj x)).card = 0 := by
    by_contra! h
    rw [eraseCount K T x hx,bipartite_count K _ A B cover dis ia ib,total] at dense
    have rect := card_le_card (rect_sub K tri A B x)
    rw [card_product] at rect
    have charge : (A.filter (K.Adj x)).card + (B.filter (K.Adj x)).card ≤
        (A.filter (K.Adj x)).card * (B.filter (K.Adj x)).card + 1 := by
      have a : 1 ≤ (A.filter (K.Adj x)).card := by omega
      have b : 1 ≤ (B.filter (K.Adj x)).card := by omega
      nlinarith
    have := crossCount K A B
    omega
  have insertInd (U : Finset V) (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ K.Adj i j)
      (none : (U.filter (K.Adj x)).card = 0) :
      ∀ i ∈ insert x U, ∀ j ∈ insert x U, ¬ K.Adj i j := by
    have no (i) (hi : i ∈ U) (e : K.Adj x i) : False :=
      (notMem_empty i) (card_eq_zero.mp none ▸ (mem_filter.mpr ⟨hi,e⟩ : i ∈ U.filter (K.Adj x)))
    intro i hi j hj ij
    rcases mem_insert.mp hi with rfl | hiU <;> rcases mem_insert.mp hj with rfl | hjU
    · exact ij.ne rfl
    · exact no _ hjU ij
    · exact no _ hiU ij.symm
    · exact ind _ hiU _ hjU ij
  have neg : x ∉ A ∪ B := by rw [cover]; simp
  simp only [mem_union,not_or] at neg
  rcases empty with ha|hb
  · exact ⟨insert x A,B,by rw [insert_union,cover,insert_erase hx],
      disjoint_insert_left.mpr ⟨neg.2,dis⟩,insertInd A ia ha,ib⟩
  · exact ⟨insert x B,A,by rw [insert_union,union_comm B A,cover,insert_erase hx],
      disjoint_insert_left.mpr ⟨neg.1,dis.symm⟩,insertInd B ib hb,ia⟩

lemma tenSplit (K : SimpleGraph V) (tri : K.CliqueFree 3)
    (T : Finset V) (size : T.card = 10)
    (dense : 44 ≤ ∑ z ∈ T, (T.filter (K.Adj z)).card) :
    ∃ U Z : Finset V, U ∪ Z = T ∧ Disjoint U Z ∧
      (∀ i ∈ U, ∀ j ∈ U, ¬ K.Adj i j) ∧ (∀ i ∈ Z, ∀ j ∈ Z, ¬ K.Adj i j) := by
  by_cases low : ∃ x ∈ T, (T.filter (K.Adj x)).card ≤ 4
  · obtain ⟨x,hx,degree⟩ := low
    have dense' := dense
    rw [eraseCount K T x hx] at dense'
    obtain ⟨A,B,cover,dis,ia,ib⟩ := bipartition K tri (T.erase x)
      (by rw [card_erase_of_mem hx,size]) (by omega)
    exact addVertex K tri T A B x hx size dense cover dis ia ib
  push Not at low
  let H := K.induce (T : Set V)
  have free : H.CliqueFree 3 :=
    tri.comap (Embedding.induce (T : Set V)).isContained
  have cardH : Fintype.card ↥(T : Set V) = 10 := by simpa using size
  have : Nonempty ↥(T : Set V) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx⟩ := H.exists_minimal_degree_vertex
  have deg : (T.filter (K.Adj x.val)).card = H.degree x := by
    rw [card_filter, Finset.sum_subtype T (fun _ => Iff.rfl)]
    change (∑ j, if H.Adj x j then (1 : ℕ) else 0) = H.degree x
    rw [← Finset.sum_filter, ← neighborFinset_eq_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
    simp
  obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := H) (r := 2) free
    (by rw [cardH, hx, ← deg]; exact low x.val x.property)
  let f (i : V) := if h : i ∈ T then paint ⟨i,h⟩ else 0
  have ne (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ T) (ij : K.Adj i j) : f i ≠ f j := by
    simp only [f, dif_pos hi, dif_pos hj]
    exact paint.valid (show H.Adj ⟨i,hi⟩ ⟨j,hj⟩ from ij)
  refine ⟨T.filter (fun i => f i = 0), T.filter (fun i => f i ≠ 0), ?_, ?_, ?_, ?_⟩
  · ext i
    simp only [mem_union, mem_filter]
    tauto
  · exact Finset.disjoint_left.mpr fun i h g => (mem_filter.mp g).2 (mem_filter.mp h).2
  · intro i hi j hj ij
    simp only [mem_filter] at hi hj
    exact ne i hi.1 j hj.1 ij (hi.2.trans hj.2.symm)
  · intro i hi j hj ij
    simp only [mem_filter] at hi hj
    exact ne i hi.1 j hj.1 ij (by omega)

lemma degreeElevenDense (K : SimpleGraph V) (tri : K.CliqueFree 3) (N R : Finset V)
    (v : V) (vr : v ∈ R) (iso : ∀ i ∈ R, ¬ K.Adj v i)
    (n : N.card = 11) (size : (R.erase v).card = 10)
    (dense : 44 ≤ ∑ z ∈ R.erase v, ((R.erase v).filter (K.Adj z)).card) :
    ∃ S ⊆ R, score K N R S ≤ 32 := by
  let T := R.erase v
  obtain ⟨A,B,cover,dis,ia,ib⟩ := tenSplit K tri T size dense
  have mass := card_union_of_disjoint dis
  rw [cover] at mass
  have mass' : A.card + B.card = 10 := mass.symm.trans size
  have bound : A.card * B.card ≤ 25 := by
    nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
  rw [bipartite_count K T A B cover dis ia ib] at dense
  have cross := crossCount K A B
  have gap : (gaps K A B).card ≤ 3 := by omega
  have sub : A ∪ B ⊆ R := cover.symm ▸ (erase_subset v R)
  rcases fee11 K tri N A B n gap with h | h
  · exact ⟨A,subset_union_left.trans sub,(partitionScore K N R A B v vr iso cover dis ia ib).trans
      (Nat.mul_le_mul_left _ h)⟩
  · exact ⟨B,subset_union_right.trans sub,(partitionScore K N R B A v vr iso
      ((union_comm _ _).trans cover) dis.symm ib ia).trans (Nat.mul_le_mul_left _ h)⟩
end Nine

/- A graph is encoded by ten consecutive ten-bit rows. The low bit of each
row represents vertex zero. All edge costs count ordered pairs. -/
namespace Core10
abbrev I := Fin 10
structure Row where
  g : ℕ
  cuts : List (ℕ × ℕ)
  maxes : List ℕ

def bit (m : ℕ) (x : I) : Bool := m.testBit x.val
def edge (g : ℕ) (x y : I) : Bool := g.testBit (10 * x.val + y.val)
def base (g s : ℕ) : ℕ :=
  ((List.finRange 10).map fun x =>
    ((List.finRange 10).map fun y =>
      if edge g x y && bit s x == bit s y then 1 else 0).sum).sum

def cnt (m : ℕ) : ℕ :=
  ((List.finRange 10).map fun i => if bit m i then 1 else 0).sum
def fee (m s : ℕ) := min (cnt (m &&& s)) (1 + cnt (m &&& (1023 ^^^ s)))
def wt (r : Row) := (r.cuts.map Prod.snd).sum

def containsEdge (g j : ℕ) : Bool := (List.finRange 10).any fun i =>
  bit j i && ((g >>> (10 * i.val)) &&& j != 0)

def covers (r : Row) := (List.range 1024).all fun j =>
  containsEdge r.g j || r.maxes.any (fun m => (j &&& m) == j)

def cert (r : Row) : Bool :=
  decide (0 < wt r) && covers r &&
  r.maxes.all fun m => decide ((r.cuts.map fun c =>
    c.2 * (base r.g c.1 + 22 * fee m c.1)).sum < 32 * wt r)

end Core10

/- Soundness of the finite weighted cut test. -/
namespace Core10
open Finset

lemma code {n : ℕ} (f : Fin n → Bool) :
    ∃ m : ℕ, m < 2^n ∧ ∀ i, m.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm,h⟩ := ih (fun i => f i.succ)
    refine ⟨Nat.bit (f 0) m, ?_, ?_⟩
    · rw [Nat.bit_val,pow_succ]
      cases f 0 <;> simp <;> omega
    · refine Fin.cases ?_ (fun i => ?_)
      · exact Nat.testBit_bit_zero _ _
      · exact (Nat.testBit_bit_succ i.val _ _).trans (h i)

lemma noEdge (g j : ℕ) (hj : j < 1024)
    (ind : ∀ x y, bit j x → bit j y → edge g x y = false) :
    containsEdge g j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  obtain ⟨b,nz⟩ := Bool.and_eq_true_iff.mp hi
  have z : (g >>> (10 * i.val)) &&& j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : k < 10
    · cases hy : j.testBit k
      · simp
      · have e := ind i ⟨k,hk⟩ b hy
        change g.testBit (10 * i.val + k) = false at e
        simp [e]
    · have lt : j < 2 ^ k := lt_of_lt_of_le (show j < 2^10 from hj)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow lt]
  simp [z] at nz

lemma cntMonotone {j m : ℕ} (h : j &&& m = j) (s : ℕ) :
    cnt (j &&& s) ≤ cnt (m &&& s) := by
  apply List.sum_le_sum
  intro i _
  have hi := congrArg (fun t : ℕ => t.testBit i.val) h
  simp only [bit,Nat.testBit_and] at hi ⊢
  cases a : j.testBit i.val <;> cases b : m.testBit i.val <;>
    simp [a,b] at hi ⊢

lemma forOne (r : Row) (ok : cert r = true) (j : ℕ) (hj : j < 1024)
    (ind : ∀ x y, bit j x → bit j y → edge r.g x y = false) :
    (r.cuts.map fun c => c.2 * (base r.g c.1 + 22 * fee j c.1)).sum < 32 * wt r := by
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp ok
  have cov : covers r = true := (Bool.and_eq_true_iff.mp hc).2
  have sub := List.all_eq_true.mp cov j (List.mem_range.mpr hj)
  rw [noEdge _ _ hj ind, Bool.false_or] at sub
  obtain ⟨m,hm,h⟩ := List.any_eq_true.mp sub
  have hit := of_decide_eq_true (List.all_eq_true.mp he m hm)
  refine lt_of_le_of_lt (List.sum_le_sum ?_) hit
  intro c _
  have eq := eq_of_beq h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (min_le_min (cntMonotone eq _)
      (Nat.add_le_add_left (cntMonotone eq _) _))) _)

lemma swapSums {α : Type} (N : Finset α) (L : List (ℕ × ℕ))
    (f : α → ℕ × ℕ → ℕ) :
    (∑ i ∈ N, (L.map (f i)).sum) = (L.map fun c => ∑ i ∈ N, f i c).sum := by
  induction L with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

lemma average {α : Type} (N : Finset α) (n : N.card = 11) (r : Row) (ok : cert r = true)
    (m : α → ℕ) (bound : ∀ i ∈ N, m i < 1024)
    (ind : ∀ i ∈ N, ∀ x y, bit (m i) x → bit (m i) y → edge r.g x y = false) :
    ∃ s : ℕ, base r.g s + 2 * ∑ i ∈ N, fee (m i) s < 32 := by
  have strict := sum_lt_sum_of_nonempty (show N.Nonempty from card_pos.mp (by omega))
    (fun i hi => forOne r ok (m i) (bound i hi) (ind i hi))
  rw [sum_const, smul_eq_mul, n] at strict
  let f (i : α) (c : ℕ × ℕ) := c.2 * (base r.g c.1 + 22 * fee (m i) c.1)
  change (∑ i ∈ N, (r.cuts.map (f i)).sum) < _ at strict
  rw [swapSums N r.cuts f] at strict
  by_contra! bad
  have lower : (r.cuts.map fun c => 11 * 32 * c.2).sum ≤
      (r.cuts.map fun c => ∑ i ∈ N, f i c).sum := by
    apply List.sum_le_sum
    intro c _
    unfold f
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, n, ← mul_sum]
    calc
      _ ≤ 11 * (base r.g c.1 + 2 * ∑ i ∈ N, fee (m i) c.1) * c.2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bad c.1))
      _ = _ := by ring
  rw [List.sum_map_mul_left, mul_assoc] at lower
  exact (not_lt_of_ge lower) strict
end Core10

/- Transfer a certificate along an arbitrary labelling of the ten vertices.
The distinguished pivot is outside the bit masks and has the false color. -/
namespace Core10
open Finset SimpleGraph Nine
open scoped Classical

lemma transfer (T : Finset V) (e : I ≃ ↥(T : Set V)) (f : V → ℕ) :
    (∑ i ∈ T, f i) = ((List.finRange 10).map fun i => f (e i).val).sum := by
  rw [Finset.sum_subtype T (fun _ => Iff.rfl),← List.sum_toFinset _ (List.nodup_finRange 10),
    List.toFinset_finRange]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

lemma liftCut (K : SimpleGraph V) (N R T : Finset V) (v : V)
    (vr : v ∈ R) (iso : ∀ i ∈ R, ¬ K.Adj v i)
    (remain : T = R.erase v) (g : ℕ) (e : I ≃ ↥(T : Set V))
    (relabel : ∀ x y, K.Adj (e x).val (e y).val ↔ edge g x y = true)
    (m : V → ℕ) (inc : ∀ i x, bit (m i) x = decide (K.Adj i (e x).val)) (s : ℕ) :
    ∃ S ⊆ R, score K N R S ≤ base g s + 2 * ∑ i ∈ N, fee (m i) s := by
  let S := (univ.filter (fun x => bit s x = true)).image (fun x => (e x).val)
  have mem (x : I) : (e x).val ∈ S ↔ bit s x = true := by
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := mem_image.mp hx
      have yx := e.injective (Subtype.ext eq)
      exact yx ▸ (mem_filter.mp hy).2
    · intro h
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact (e x).property
  have isR : S ⊆ R := sub.trans (by rw [remain]; exact erase_subset _ _)
  have vout : v ∉ S := by
    intro h
    have := sub h
    rw [remain] at this
    exact notMem_erase _ _ this
  refine ⟨S,isR,?_⟩
  let f (i j : V) : ℕ := if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then 1 else 0
  have internal : (∑ i ∈ R, ∑ j ∈ R, f i j) = base g s := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ T, f i j := by
        rw [remain, ← add_sum_erase R _ vr]
        have vanish : (∑ j ∈ R, f v j) = 0 := sum_eq_zero fun j hj => by simp [f,iso j hj]
        rw [vanish,zero_add]
        refine sum_congr rfl fun i hi => ?_
        rw [← add_sum_erase R (f i) vr, show f i v = 0 by
          simp [f, K.adj_comm i v, iso i (mem_of_mem_erase hi)], zero_add]
      _ = _ := by
        rw [transfer T e]
        unfold base
        congr 1
        apply List.map_congr_left
        intro i _
        rw [transfer T e]
        apply congrArg List.sum
        apply List.map_congr_left
        intro j _
        simp only [f, mem, relabel, Bool.and_eq_true, beq_iff_eq]
        cases bit s i <;> cases bit s j <;> simp
  unfold score
  change (∑ i ∈ R, ∑ j ∈ R, f i j) + _ ≤ _
  rw [internal]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => ?_)) _
  have left : (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card = cnt (m i &&& s) := by
    rw [card_filter, ← add_sum_erase R _ vr, if_neg (fun h => vout h.2),zero_add,
      ← remain, transfer T e]
    unfold cnt
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    have h := inc i x
    unfold bit at h ⊢
    simp only [Nat.testBit_and,h,Bool.and_eq_true,decide_eq_true_eq,mem,bit]
  have right : (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card ≤ 1 + cnt (m i &&& (1023 ^^^ s)) := by
    rw [card_filter, ← add_sum_erase R _ vr, ← remain, transfer T e]
    apply Nat.add_le_add (by split <;> decide)
    apply le_of_eq
    unfold cnt
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    have h := inc i x
    have mask : Nat.testBit 1023 x.val = true := by
      rw [show (1023:ℕ) = 2^10-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true x.isLt]
    unfold bit at h ⊢
    simp only [Nat.testBit_and,Nat.testBit_xor,h,mask,Bool.and_eq_true,decide_eq_true_eq,mem,bit]
    cases s.testBit x.val <;> simp
  exact min_le_min left.le right

theorem liftCertificate (K : SimpleGraph V) (tri : K.CliqueFree 3)
    (N R : Finset V) (n : N.card = 11) (v : V) (vr : v ∈ R)
    (iso : ∀ i ∈ R, ¬ K.Adj v i) (r : Row) (ok : cert r = true)
    (e : I ≃ ↥((R.erase v) : Set V))
    (relabel : ∀ x y, K.Adj (e x).val (e y).val ↔ edge r.g x y = true) :
    ∃ S ⊆ R, score K N R S < 32 := by
  choose m bound inc using fun i : V => code (fun x => decide (K.Adj i (e x).val))
  have ind : ∀ i ∈ N, ∀ x y, bit (m i) x → bit (m i) y → edge r.g x y = false := by
    intro i _ x y a b
    apply Bool.eq_false_iff.mpr
    intro xy
    unfold bit at a b
    rw [inc] at a b
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨of_decide_eq_true a,of_decide_eq_true b,(relabel x y).mpr xy⟩)
  obtain ⟨s,hs⟩ := average N n r ok m (fun i _ => bound i) ind
  obtain ⟨S,hS,le⟩ := liftCut K N R (R.erase v) v vr iso rfl r.g e relabel m inc s
  exact ⟨S,hS,le.trans_lt hs⟩
end Core10

/- A certificate checks every allowable insertion of a minimum-degree
vertex. The map p sends canonical indices to the freshly extended graph,
whose vertex zero is new and whose old vertices have indices 1 through n. -/
namespace Scan
abbrev Witness := ℕ × ℕ × ℕ

def entry (g i j : ℕ) : Bool := g.testBit (10*i+j)

def extEntry (g m i j : ℕ) : Bool :=
  if i = 0 then if j = 0 then false else m.testBit (j-1)
  else if j = 0 then m.testBit (i-1) else entry g (i-1) (j-1)

def perm (p i : ℕ) := (p >>> (4*i)) % 16

def volume (n g : ℕ) := ((List.range n).map fun i =>
  ((List.range n).map fun j => if entry g i j then 1 else 0).sum).sum

def degree (n m : ℕ) := ((List.range n).map fun i => if m.testBit i then 1 else 0).sum

def clash (n g m : ℕ) := (List.range n).any fun i =>
  m.testBit i && ((g >>> (10*i)) &&& m != 0)

def valid (n g m h p : ℕ) : Bool :=
  (List.range (n+1)).all fun i => decide (perm p i < n+1) &&
    (List.range (n+1)).all fun j =>
      (decide (perm p i = perm p j → i = j)) &&
      (entry h i j == extEntry g m (perm p i) (perm p j))

def scan (n lo g : ℕ) (dest : List ℕ) (rows : List Witness) : Bool :=
  let v := volume n g
  (List.range (2^n)).all fun m =>
    let d := degree n m
    let total := v + 2*d
    if 2*lo ≤ total ∧ total ≤ 42 ∧ (n+1)*d ≤ total then
      clash n g m || rows.any fun w =>
        (w.1 == m) && dest.contains w.2.1 && valid n g m w.2.1 w.2.2
    else true
end Scan

/- A valid relabelling incorporates one more vertex. -/
namespace Scan
open Nine SimpleGraph Finset
open scoped Classical

def Matches (K : SimpleGraph V) (T : Finset V) (n g : ℕ) : Prop :=
  ∃ e : Fin n ≃ ↥(T : Set V), ∀ i j, K.Adj (e i).val (e j).val ↔ entry g i.val j.val = true

theorem transport (K : SimpleGraph V) (T : Finset V) (n g m h p : ℕ)
    (test : valid n g m h p = true)
    (f : Fin (n+1) ≃ ↥(T : Set V))
    (label : ∀ i j, K.Adj (f i).val (f j).val ↔ extEntry g m i.val j.val = true) :
    Matches K T (n+1) h := by
  have atI (i : Fin (n+1)) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp test i.val (List.mem_range.mpr i.isLt))
  let a (i : Fin (n+1)) : Fin (n+1) := ⟨perm p i.val, of_decide_eq_true (atI i).1⟩
  have atIJ (i j : Fin (n+1)) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (atI i).2 j.val (List.mem_range.mpr j.isLt))
  have inj : Function.Injective a := by
    intro i j hij
    exact Fin.ext ((of_decide_eq_true (atIJ i j).1) (congrArg Fin.val hij))
  let b := Equiv.ofBijective a inj.bijective_of_finite
  refine ⟨b.trans f, fun i j => ?_⟩
  change K.Adj (f (a i)).val (f (a j)).val ↔ _
  rw [label,eq_of_beq (atIJ i j).2]

theorem insertLabel (K : SimpleGraph V) (T : Finset V) (x : V) (hx : x ∈ T)
    (n g m : ℕ) (size : T.card = n+1)
    (e : Fin n ≃ ↥((T.erase x) : Set V))
    (old : ∀ i j, K.Adj (e i).val (e j).val ↔ entry g i.val j.val = true)
    (mask : ∀ i : Fin n, m.testBit i.val = decide (K.Adj x (e i).val)) :
    ∃ f : Fin (n+1) ≃ ↥(T : Set V),
      ∀ i j, K.Adj (f i).val (f j).val ↔ extEntry g m i.val j.val = true := by
  let y (i : Fin n) : ↥(T : Set V) := ⟨(e i).val,mem_of_mem_erase (e i).property⟩
  let a : Fin (n+1) → ↥(T : Set V) := Fin.cons (α := fun _ => ↥(T : Set V)) ⟨x,hx⟩ y
  have distinct (i : Fin n) : (e i).val ≠ x := (mem_erase.mp (e i).property).1
  have inj : Function.Injective a := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro h
    · rfl
    · rename_i j
      have eq : x = (e j).val := congrArg Subtype.val h
      exact False.elim (distinct j eq.symm)
    · rename_i i
      have eq : (e i).val = x := congrArg Subtype.val h
      exact False.elim (distinct i eq)
    · rename_i i j
      have eq : (e i).val = (e j).val := congrArg (fun z : ↥(T : Set V) => z.val) h
      exact congrArg Fin.succ (e.injective (Subtype.ext eq))
  have bij := (Fintype.bijective_iff_injective_and_card a).mpr ⟨inj, by simp [size]⟩
  refine ⟨Equiv.ofBijective a bij, fun i j => ?_⟩
  change K.Adj (a i).val (a j).val ↔ _
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [a,extEntry]
  · rename_i j
    simp [a, y, extEntry,mask]
  · rename_i i
    simp [a,y,extEntry,mask,K.adj_comm _ x]
  · rename_i i j
    simpa [a,y,extEntry] using old i j

lemma clashFalse (K : SimpleGraph V) (tri : K.CliqueFree 3)
    (T : Finset V) (x : V) (n g m : ℕ) (small : m < 2^n)
    (e : Fin n ≃ ↥(T : Set V))
    (old : ∀ i j, K.Adj (e i).val (e j).val ↔ entry g i.val j.val = true)
    (mask : ∀ i : Fin n, m.testBit i.val = decide (K.Adj x (e i).val)) :
    clash n g m = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,mem,hit⟩ := List.any_eq_true.mp h
  obtain ⟨hi,nz⟩ := Bool.and_eq_true_iff.mp hit
  let u : Fin n := ⟨i,List.mem_range.mp mem⟩
  have xu : K.Adj x (e u).val := of_decide_eq_true ((mask u).symm.trans hi)
  have z : (g >>> (10 * i)) &&& m = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_shiftRight]
    by_cases hk : k < n
    · cases hy : m.testBit k
      · simp
      · let v : Fin n := ⟨k,hk⟩
        have xv : K.Adj x (e v).val := of_decide_eq_true ((mask v).symm.trans hy)
        have no : ¬ K.Adj (e u).val (e v).val :=
          fun uv => tri _ (is3Clique_triple_iff.mpr ⟨xu,xv,uv⟩)
        have ne : g.testBit (10*i+k) = false := Bool.eq_false_iff.mpr (mt (old u v).mpr no)
        simp [ne]
    · have lt : m < 2 ^ k := lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow lt]
  simp [z] at nz

lemma sumNat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range, ← List.sum_toFinset f List.nodup_range,List.toFinset_range]

lemma vol (K : SimpleGraph V) (T : Finset V) (n g : ℕ)
    (e : Fin n ≃ ↥(T : Set V))
    (old : ∀ i j, K.Adj (e i).val (e j).val ↔ entry g i.val j.val = true) :
    volume n g = ∑ i ∈ T, (T.filter (K.Adj i)).card := by
  unfold volume
  rw [sumNat, Finset.sum_subtype T (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv e
  intro i
  rw [sumNat,card_filter,Finset.sum_subtype T (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv e
  intro j
  simp [old i j]

lemma deg (K : SimpleGraph V) (T : Finset V) (x : V) (hx : x ∈ T) (n m : ℕ)
    (e : Fin n ≃ ↥((T.erase x) : Set V))
    (mask : ∀ i : Fin n, m.testBit i.val = decide (K.Adj x (e i).val)) :
    degree n m = (T.filter (K.Adj x)).card := by
  unfold degree
  rw [sumNat,card_filter, ← add_sum_erase T _ hx,if_neg (show ¬ K.Adj x x by simp), zero_add,
    Finset.sum_subtype (T.erase x) (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv e
  intro i
  simp [mask i]

lemma evenVol (K : SimpleGraph V) (T : Finset V) :
    ∃ k, (∑ i ∈ T, (T.filter (K.Adj i)).card) = 2 * k := by
  let H := K.induce (T : Set V)
  have row (i : ↥(T : Set V)) : (T.filter (K.Adj i.val)).card = H.degree i := by
    rw [card_filter, Finset.sum_subtype T (fun _ => Iff.rfl)]
    change (∑ j, if H.Adj i j then (1 : ℕ) else 0) = H.degree i
    rw [← sum_filter, ← neighborFinset_eq_filter, sum_const, nsmul_eq_mul, mul_one,
      card_neighborFinset_eq_degree]
    simp
  refine ⟨H.edgeFinset.card, ?_⟩
  rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
  simp_rw [row]
  exact H.sum_degrees_eq_twice_card_edges

def Complete (n lo : ℕ) (keys : List ℕ) : Prop :=
  ∀ (K : SimpleGraph V), K.CliqueFree 3 → ∀ T : Finset V, T.card = n →
    2 * lo ≤ (∑ i ∈ T, (T.filter (K.Adj i)).card) →
    (∑ i ∈ T, (T.filter (K.Adj i)).card) ≤ 42 → ∃ g ∈ keys, Matches K T n g

set_option maxHeartbeats 1500000 in
lemma advance {n lo next : ℕ} {keys dest : List ℕ} (data : List (ℕ × List Witness))
    (prior : Complete n lo keys)
    (enum : data.map Prod.fst = keys)
    (ok : data.all (fun z => scan n next z.1 dest z.2) = true)
    (lower : ∀ k d : ℕ, next ≤ k+d → k+d ≤ 21 → (n+1)*d ≤ 2*(k+d) → lo ≤ k) :
    Complete (n+1) next dest := by
  intro K tri T size dense upper
  obtain ⟨x,hx,best⟩ := exists_min_image T (fun i => (T.filter (K.Adj i)).card)
    (card_pos.mp (by omega))
  let d := (T.filter (K.Adj x)).card
  have mind : (n+1)*d ≤ (∑ i ∈ T, (T.filter (K.Adj i)).card) := by
    calc
      _ = (∑ _i ∈ T, d) := by rw [sum_const,smul_eq_mul,size]
      _ ≤ _ := sum_le_sum best
  obtain ⟨k,hk⟩ := evenVol K (T.erase x)
  have eq : (∑ i ∈ T, (T.filter (K.Adj i)).card) = 2*(k+d) := by
    rw [eraseCount K T x hx,hk,mul_add]
  have kl := lower k d (by omega) (by omega) (by omega)
  obtain ⟨g,hg,e,old⟩ := prior K tri (T.erase x) (by rw [card_erase_of_mem hx,size]; omega)
    (by omega) (by omega)
  rw [← enum] at hg
  obtain ⟨⟨g',rows⟩,mem,rfl⟩ := List.mem_map.mp hg
  obtain ⟨m,small,mask⟩ := Core10.code (fun i => decide (K.Adj x (e i).val))
  have checked : scan n next g' dest rows = true := List.all_eq_true.mp ok _ mem
  unfold scan at checked
  dsimp only at checked
  have check := List.all_eq_true.mp checked m (List.mem_range.mpr small)
  have nd : degree n m = d := deg K T x hx n m e mask
  have nv : volume n g' = 2*k := (vol K _ _ _ e old).trans hk
  rw [if_pos (by rw [nd,nv]; omega),clashFalse K tri _ x n g' m small e old mask,
    Bool.false_or] at check
  obtain ⟨⟨m',h,p⟩,_,hw⟩ := List.any_eq_true.mp check
  simp only [Bool.and_eq_true, beq_iff_eq,List.contains_iff_mem] at hw
  obtain ⟨f,lab⟩ := insertLabel K T x hx n g' m size e old mask
  exact ⟨h,hw.1.2,transport K T n g' m h p hw.2 f lab⟩
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def level0 : List ℕ := [0]
def level1 : List ℕ := [0]
def level2 : List ℕ := [1026]
def level3 : List ℕ := [3149828]
def level4 : List ℕ := [7524589576, 3222282252, 3224383500]
def level5 : List ℕ := [7699819421720, 7704122777624, 6600308842508]
def level6 : List ℕ := [16896229594153008, 16905042867044400, 15770330761052184, 7884601137619000, 7886800177635384, 7888999200907320, 7889003504263224]
def level7 : List ℕ := [35757525613339050080, 35775575196220620896, 17310712270396948592, 34604605208243830832, 17301707235805741168, 17308462669606502512, 17310714469420220528, 17325386352581230672, 8078339528294776944, 17301711633869029488, 17306215267822583920, 17310718867483508848, 17310727680756400240, 8086216465012867160, 8078338429856890984, 16148789030824296488, 8086220863076155480, 8077211432585896024]
def level8 : List ℕ := [74450122544081849745600, 36634084397894875709664, 36615642087052082905312, 36629477215476042137824, 36634088901494536634592, 17726185022069628174560, 27170918128408968003808, 36615651094285697384672, 31902508053752797429984, 36624874536622576861408, 36634097908728151113952, 36634115958311032684768, 35435050467434183229552, 35452344360372030111792, 17726183897269232959696, 35435058348767890866256, 35435059474667797708912, 17726171514534887670000, 70852938702743960404080, 17716952646028974342384, 17721564332116054098160, 17726176018134548594928, 17726181647668442513616, 17716959401462775103728, 17723876930559135596784, 17725029852063742509232, 17716976325145749831888, 17726199697251324084432, 17716952650427037630704, 17721564336514117386480, 17726176022532611883248, 16543283062439940374640, 17723874683157351678192, 17726180526166565437680, 17726185029766226362608, 17726185038579499254000, 33072714306694850658360]
def level9 : List ℕ := [76236712411045556646248896, 76198942558439516982936000, 76227276901451785491120576, 76236721634417662220501440, 37513334489355449694355904, 56856147891138417664655808, 76198961005253959436665280, 66546444058242580329464256, 76217850615159888605020608, 76236740081232104674230720, 76236777046777846131261888, 37513316043666907147469280, 74990016739950787715072224, 75026615224308215541334112, 37513333337559844994351520, 74990034033843725561954464, 37513334490481349601198560, 74990035186765230168801504, 37513306822546601386934752, 37513313740075697747427808, 37494426579846490891977184, 37503871312952830231806432, 37513316045918706961187296, 37513331033968635594310048, 37494442720817924131946976, 37510971003648705378419168, 37512151595269422789853536, 37513332186890140201157088, 37513334492733149414916576, 37513349552699934597611936, 37494478533442160982131104, 37511006816272942228603296, 37513367999514377051341216, 37547605300630370054865184, 37494417360977984978649568, 37508584460567331268428256, 37513306827050201047859680, 37494421972664072058405344, 37503866705770411398234592, 37510950255494853304877536, 37513311438736288127615456, 18151613470234548780892640, 27823020027432782277345760, 37494426584350090552902112, 37503871317456429892731360, 37513316050422306622112224, 37494438113635505298375136, 37512146988087003956281696, 37513327579707721367585248, 37494440419478514512134624, 37508607519067860801913312, 36302042882694666583900384, 37510968702309295758606816, 37513329885550730581344736, 37513334497236749075841504, 18151613479241782395372000, 37494426593357324167381472, 37503871326463663507210720, 37513316059429540236591584, 37508602916389007336636896, 37513325282871877116068320, 37513334506243982690320864, 37513334524293565571891680, 36338627527421170301632624, 18169313121315041376174448, 145106819617268134932873328, 18169317733001128455930224, 18169322344687146950426992, 18151621540756480565150128, 18151604254744876425904592, 36285491549245789023207632, 36303200423697287681114192, 18151612325195477393310096, 36285499619696389990613136, 18151613478116982000157136, 36285500772617894597460176, 18169322353694380564906352, 18204740232922456727601520, 18151612315064542895227312, 18151628456035976135197104, 18166956549761892656464240, 18151604252495275635458512, 18151613475867381209711056, 18151628463917309842833808, 119701692747681440876347792, 18150423662000458130997616, 18150430579529554491490672, 18151612324071776509706672, 18142159537578981787648464, 18149243087303423694291408, 18151604270544858517029328, 18151613493916964091281872, 18150430577282152707572080]
def level10 : List ℕ := [157371937163517915633002873728, 157294584505380746402538062720, 157352613239869872307300074368, 157371956052983987849072083840, 78066459179896576595526026112, 117680541026748094998700229504, 157294622284456724547775628160, 137526267576977420136227931008, 157333308205544067484567339904, 157371993832059965994309649280, 157372069537497644498309481344, 78066421401973519954895307712, 156056644467248287632245785024, 156132807089031914449605099712, 78066458000457877382721569600, 156056681065732645060072046912, 78066459181049498100132873152, 156056682246324265777483350464, 78066402514813290748039857088, 78066419043096121529286329280, 78027735777763464454366757824, 78047078591165247422337057728, 78066421404279362964109067200, 78066455641580478957112591168, 78027771195656201164781585344, 78064038970532870416174220224, 78065247896352485045349188288, 78066456822172099674523894720, 78066459183355341109346632640, 78066493567942179315874857792, 78027845720502258951370113856, 78064113495378928202762748736, 78066531347018157461112423232, 78140276117162555020122063424, 78066393074692010889804972992, 78066397797058493896754922432, 78027716892909078256792044480, 78056731112868059458258797504, 78061566816146518249567093696, 78066402519424976766534353856, 78066414325341324678001394624, 78027731060008667603081823168, 78047073873410450571052123072, 78061580983246107595856872384, 78063998834885336854474458048, 78066416686524566112824132544, 38413654524666520923785855936, 58220695153808503124521845696, 78027735782375150472861254592, 68143558281493890691882746816, 78047078595776933440831554496, 78066421408891048982603563968, 78066450923825682105827656512, 78027766477901404313496650688, 78061616401138844306271699904, 78065243178597688194064253632, 78066452104417302823238960064, 38413687581376016199243989952, 58220728210517998399979979712, 78027768839084645748319388608, 38447537504613456192019039168, 73109858605180564640961070016, 75585738683751325191295665088, 78061618762322085741094437824, 38449955356252685450636624832, 76826096574675934724812898752, 78064036613961314999712023488, 78066454465600544258061697984, 78066459187967027127841129408, 78027841002747462100085179200, 78066526629263360609827488576, 78008374089018334820594287552, 38413635644423820813290898368, 58220676273565803014026888128, 78027716902132450362366297024, 38442649864382802014757651392, 68153210807808388814884242368, 73104970964949910463699682240, 78056731122091431563833050048, 78066402528648348872108606400, 78008383533751441159934116800, 78022890643587098184738866112, 38413645089156927152630727616, 78027726346865556701706126272, 78037397753710422361400869824, 38432987902558710120601027520, 58240028531700692321337017280, 68143548845984296920727618496, 73095309003125818569543058368, 78047069160267339669676426176, 38447495012394367145405776832, 73109816112961475594347807680, 75585696191532236144682402752, 78061576270102996694481175488, 78066411973381455211448435648, 38413654533889893029360108480, 58220695163031875230096098240, 78027735791598522578435507136, 78047078605000305546405807040, 78066421418114421088177816512, 78008416590460936435392250816, 78018087997018134668888703936, 78025341551935822718814585792, 38413678145866422428088861632, 58220718775008404628824851392, 68124239089292009228215452608, 78027759403575051977164260288, 78062818252632106599382188736, 38449945920743091679481496512, 75588147099880960678758122432, 76826087139166340953657770432, 78064027178451721228556895168, 78066445030090950486906569664, 38413682868232905297868293056, 58220723497374887498604282816, 78027764125941534846943691712, 38442697088191886499335046080, 68153258031617473299461637056, 73105018188758994948277076928, 78056778345900516048410444736, 38447532791470345290643342272, 75585733970608214289919968192, 78061614049178974839718740928, 78066449752457433356686001088, 38413654552336707471813837760, 58220695181478689672549827520, 78027735810045337020889236416, 58240037994880472640520127424, 78047078623447119988859536320, 38442687661905594602448946112, 73105008762472703051390976960, 78056768919614224151524344768, 76789795738479210079374475744, 153542078764468597481825305056, 76827272439175493959942078688, 76902226135139506148126425312, 76827309037659851387768340576, 38413654523514725319085851552, 76789795741937974593262125472, 76789776853624823881799762400, 76827253554321107762367365344, 76789791020724413228089541088, 76827267721420697108657144032, 38413653344076026106281395040, 38451130044772309986848997984, 76827271263195559261025271904, 76789795743090896097868972512, 76827272443787179978436575456, 38413672233685932035449750368, 38451148934382215916017353312, 76827290152805465190193627232, 38413686400785521381739529056, 38451163101481805262307132000, 76827304319905054536483405920, 76827309042271537406262837344, 38413759745039958450916623200, 76789900963463207725092897120, 38413635643272025208590893984, 38451112343968309089158496928, 76827253562391558363334770848, 38413645088005131547930723232, 38451121788701415428498326176, 76827263007124664702674600096, 38413653352146476707248800544, 76789794570569725981425074464, 38413654532738097424660104096, 76789795751161346698836378016, 38394292831310831171425731552, 76770434049734080445602005472, 614655986172437427012271276512, 76780105456291278679098458592, 38431769532007115051993334496, 76807910750430364326169608416, 38441440938564313285489787616, 76817582156987562559666061536, 38451112345121230593765343968, 76827253563544479867941617888, 38408809385879594535570310112, 76784950604302843809746584032, 76789786307581302326713844192, 38446286086575878416137913056, 76822427304999127690314186976, 76827263008277586207281447136, 76789795752314268203443225056, 76827272453010552084010828000, 38404000836352386832748446560, 76780142054775636106924720480, 38413672242909304141024002912, 76789813461332553415200276832, 38413681687642410480363832160, 76789822906065659754540106080, 76827309051494909511837089888, 38394292848604724109272613792, 76770434067027973383448887712, 38403964255161922342769066912, 76780105473585171616945340832, 38413635661718839651044623264, 38431769549301007989840216736, 38441440955858206223336669856, 38451112362415123531612226208, 76827253580838372805788500128, 38394310557479175607930520352, 76770451775902424882106794272, 38412444444773676520527823392, 38413653370593291149702529824, 76789794589016540423878803744, 38413654551184911867113833376, 76789795769608161141290107296, 76789795770761082645896954336, 76827272471457366526464557280, 38413635630592140388942709728, 153542059875004777065569812960, 153654490271665073134321762528, 153542076403287607846816285152, 153654506799947903915568234720, 38526084916718508673763869408, 38413653341772434896881353568, 38413688759665171607296181088, 38413759742736367241516581728, 307047219769180458608876814816, 38413630912837343537657775072, 38394292822089710865665197024, 38403964228646909099161650144, 38413635635203826407437206496, 38394306989189300211954975712, 38411231950664186495377310688, 38413649802303415753726985184, 38394309350372541646911669216, 38411234311847427930334004192, 38412443237667042559508972256, 38394345948856899074737931104, 38408853058692556099542680416, 38411270910331785358160266080, 38413688761971014616509940576, 38448747611028069238727869024, 38413635640968433999190852512, 38413645085701540338530681760, 38413654530434506215260062624, 38413688767735622208263586592, 38413634461529734786386396000, 38394292829007239962025690080, 614655986170133835802871235040, 38412426716301740874622993120, 38413643906262841125726225248, 38394302273740346301365519328, 38408809383576003326170268640, 38412436161034847213962822368, 38448703935911516465355457248, 38394309357290070743272162272, 38403980763847268976768615392, 38411234318764957026694497248, 38412443244584571655869465312, 38448711019461240907262100192, 38412444425176192373280899680, 38413653350995807002455606112, 38394345955774428171098424160, 38412479843068929083695727200, 38413688768888543712870433632, 38448747617945598335088362080, 38394292831313082971239449568, 614655986172439678812084994528, 38403964237870281204735902688, 38413635644427198513011459040, 38408809385881846335384028128, 38413645089160304852351288288, 38413626214682282564915200928, 38413633298232007006821843872, 38394292846301132899872572320, 38403964252858331133369025440, 38411217807776019183294907296, 38413635659415248441644581792, 38413651007106458505479750432, 38411234336058849964541379488, 38412443261878464593716347552, 38413652187698079222891053984, 38413654548881320657713791904, 38394345973068321108945306400, 38411270934543207392367641376, 38413688786182436650717315872, 38448747635239491272935244320, 559003139207946951041063879200, 38394292847454054404479419360, 38403964254011252637975872480, 38394309375736885185725891552, 38411234337211771469148226528, 35936563184460625548524421856, 38412443263031386098323194592, 18587269927761858554797917024, 38394310556328505903137325920, 38413653369442621444909335392, 38413626233201013863918502816, 38394292864819864198875874208, 38413635677933979740647883680, 38413640400300603210208281504, 38413642761483844645164975008, 38394302309552970538215703456, 38403973716110168771712156576, 38408809419388627563020452768, 38411227271027856821638038432, 38413645122667086079987712928, 38413654567400051956717093792, 38394345991587052407948608288, 38404017398144250641445061408, 38411270953061938691370943264, 38413688804701167949720617760, 38476553242469033571011822368, 18587252254700031292990194592, 38394292883266678641329603488, 38403964289823876874826056608, 38413635696380794183101612960, 38394309411549509422576075680, 35935354294453635156199637920, 38411234373024395705998410656, 38412443298844010335173378720, 38413652224663624964348085152, 38413654585846866399170823072, 38394346010033866850402337568, 38411270971508753133824672544, 38413688823147982392174347040, 38413626190475364130368750560, 307047219769184962208537739744, 38413635635208330007098131424, 37173291911383309820139110880, 38411231950668690095038235616, 38413649802307919353387910112, 38413654524674402223167341536, 38412424352817160030180442848, 38394292826705900552405877728, 38413640362186639563738285024, 38394302271439006891745706976, 38411227232913893175168041952, 38413645084553122433517716448, 18605402613716584897910244064, 28508922928000189497300845280, 38412443242283232246249652960, 38394292831317586570900374496, 38403964237874784804396827616, 38413635644431702112672383968, 38413645089164808452012213216, 38412417285408407021513769696, 38412422007774890028463719136, 38394291662255251268234543968, 38403963068812449501730997088, 38408798772090908293039293280, 38413634475369366810006553440, 38403964249404070219142300640, 38408799952682529010450596832, 18605386101574725549903741664, 28508906415858330149294342880, 33460666572999851798109782752, 38412426730141372898243150560, 18605403810449177048561648224, 37174504399730444122001932384, 38412444439015824396901057120, 38413653364835439026075763552, 38394292845152714994859607008, 38403964251709913228356060128, 38413635658266830536631616480, 38394307012252304341149385696, 38408814122087961365954135008, 38411231973727190624571720672, 38413649825366419882921395168, 38394309373435545776106079200, 18605402632163399340363973344, 33460683103588525588570014432, 38412443260730046688703382240, 38394292831326593804514853856, 38403964237883792038011306976, 38403973682616898377351136224, 38394307007649625487684109280, 37173291929839131496207319520, 38411231969124511771106444256, 614655986170132711002476020176, 614655986172438554011689779664, 18587305329512499031577559888, 37174539806088267017615147088, 18641671564568686279485260400, 614655986168980915397776015792, 614655986171286758406989775280, 37210772161920403953892950064, 74348973341058272953169575984, 18587305328360703426877555504, 37156405917641970500317839664, 74294607096779839499594465584, 18605439216808125844081705584, 37174539806089392917521989744, 37210754462269394792114520240, 614655986162066764001169605008, 614655986166678450088249360784, 614655986171290136106743857552, 18605386120092332048511828688, 106499129499650704325252907216, 18605403828966783547169735248, 37174504418248050620610019408, 106499147208525155823910813776, 18587336202376995261842883408, 18605401433124965280010568304, 37174502022406232353450852464, 614655983807797676161976549808, 614655986168980917596799287728, 18641653861458844571604271792, 74348955633336745158141788400, 18714189698868350204657746608, 614655983805494084952543019440, 614655986166677326387365757360, 18587284093854615207962100528, 122574206663855869759136351120, 18587275829721151382351659920, 122574239720565365034594485136, 18587351535158829886351491984, 484799267358276330314564977224]
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part0_00 : List (ℕ × List Witness) := [
(0, [(0, 0, 0)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part0_00_ok : Part0_00.all (fun z => scan 0 0 z.1 level1 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part1_00 : List (ℕ × List Witness) := [
(0, [(1, 1026, 1)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part1_00_ok : Part1_00.all (fun z => scan 1 1 z.1 level2 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part2_00 : List (ℕ × List Witness) := [
(1026, [(1, 3149828, 258), (2, 3149828, 513)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part2_00_ok : Part2_00.all (fun z => scan 2 2 z.1 level3 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part3_00 : List (ℕ × List Witness) := [
(3149828, [(1, 3222282252, 12321), (2, 3222282252, 12306), (3, 3224383500, 801), (4, 7524589576, 12321)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part3_00_ok : Part3_00.all (fun z => scan 3 3 z.1 level4 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part4_00 : List (ℕ × List Witness) := [
(7524589576, [(3, 7699819421720, 262945), (5, 7699819421720, 262705), (6, 7699819421720, 262450)]),
(3222282252, [(3, 7699819421720, 74500), (6, 6600308842508, 17185), (12, 7699819421720, 274945)]),
(3224383500, [(1, 7699819421720, 73795), (2, 7699819421720, 135235), (3, 7704122777624, 135235), (4, 7699819421720, 213025), (8, 7699819421720, 274465), (12, 7704122777624, 274465)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part4_00_ok : Part4_00.all (fun z => scan 4 5 z.1 level5 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part5_00 : List (ℕ × List Witness) := [
(7699819421720, [(3, 7884601137619000, 5260065), (5, 7886800177635384, 5260065), (6, 7886800177635384, 5260050), (12, 15770330761052184, 5517840), (24, 16896229594153008, 5517345)]),
(7704122777624, [(1, 7884601137619000, 1253460), (2, 7884601137619000, 2297940), (3, 7888999200907320, 5505825), (4, 7884601137619000, 3280980), (5, 7888999200907320, 5505585), (6, 7888999200907320, 5505330), (7, 7889003504263224, 344865), (8, 16896229594153008, 4522785), (16, 16896229594153008, 5505825), (24, 16905042867044400, 5505825)]),
(6600308842508, [(3, 15770330761052184, 2183235), (6, 15770330761052184, 2310225), (12, 15770330761052184, 4399125), (17, 15770330761052184, 5316660), (24, 15770330761052184, 5517345)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part5_00_ok : Part5_00.all (fun z => scan 5 7 z.1 level6 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part6_00 : List (ℕ × List Witness) := [
(16896229594153008, [(3, 17301707235805741168, 105923361), (5, 17301707235805741168, 105923121), (6, 17301707235805741168, 105922866), (9, 17308462669606502512, 105919041), (10, 17308462669606502512, 105918786), (12, 17308462669606502512, 105914691), (24, 34604605208243830832, 106181136), (48, 35757525613339050080, 106169121)]),
(16905042867044400, [(1, 17310712270396948592, 105923361), (2, 17310712270396948592, 105923346), (3, 17310714469420220528, 105923361), (4, 17310712270396948592, 105923091), (5, 17310714469420220528, 105923121), (6, 17310714469420220528, 105922866), (7, 17310718867483508848, 105923361), (8, 17310712270396948592, 105918996), (9, 17310714469420220528, 105919041), (10, 17310714469420220528, 105918786), (11, 17310718867483508848, 105919521), (12, 17310714469420220528, 105914691), (13, 17310718867483508848, 105915441), (14, 17310718867483508848, 105911346), (16, 35757525613339050080, 90194721), (32, 35757525613339050080, 105923361), (48, 35775575196220620896, 105923361)]),
(15770330761052184, [(3, 8086216465012867160, 90194721), (5, 8086216465012867160, 90194481), (6, 16148789030824296488, 105923361), (10, 8086216465012867160, 105911076), (12, 8086216465012867160, 105910836), (24, 17325386352581230672, 90452481), (33, 17325386352581230672, 105984516), (48, 34604605208243830832, 106169121)]),
(7884601137619000, [(3, 17310712270396948592, 34800966), (5, 17308462669606502512, 19092486), (6, 17308462669606502512, 34821126), (12, 16148789030824296488, 105198096), (20, 16148789030824296488, 106181136), (24, 8078338429856890984, 34616646), (40, 17301707235805741168, 105197601), (48, 17301707235805741168, 106180641)]),
(7886800177635384, [(3, 17308462669606502512, 19072086), (5, 17308462669606502512, 20055366), (6, 8077211432585896024, 101008161), (12, 8086216465012867160, 105185811), (18, 8086216465012867160, 106169106), (24, 8077211432585896024, 19932516), (40, 17308462669606502512, 105185841), (48, 17308462669606502512, 106169121)]),
(7888999200907320, [(1, 17301707235805741168, 19072101), (2, 17301707235805741168, 34800741), (3, 17310714469420220528, 34800741), (4, 8078338429856890984, 106168851), (5, 17306215267822583920, 20055141), (6, 17306215267822583920, 36766821), (7, 17310718867483508848, 34816101), (8, 8078338429856890984, 34801236), (12, 8086220863076155480, 105185811), (16, 17301707235805741168, 90440481), (24, 17306215267822583920, 90452001), (32, 17301707235805741168, 106169121), (40, 17306215267822583920, 106180641), (48, 17310714469420220528, 106169121), (56, 17310718867483508848, 106180641)]),
(7889003504263224, [(0, 8078339528294776944, 106169121), (1, 17301711633869029488, 20055636), (2, 17301711633869029488, 36767316), (3, 17310718867483508848, 34801236), (4, 17301711633869029488, 52495956), (5, 17310718867483508848, 51512916), (6, 17310718867483508848, 52495956), (7, 17310727680756400240, 52495956), (8, 17301711633869029488, 73728801), (16, 17301711633869029488, 90440481), (24, 17310718867483508848, 88474401), (32, 17301711633869029488, 106169121), (40, 17310718867483508848, 105186081), (48, 17310718867483508848, 106169121), (56, 17310727680756400240, 106169121)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part6_00_ok : Part6_00.all (fun z => scan 6 9 z.1 level7 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part7_00 : List (ℕ × List Witness) := [
(35757525613339050080, [(7, 36615642087052082905312, 1980056353), (11, 36615642087052082905312, 1980052513), (13, 36615642087052082905312, 1980048433), (14, 36615642087052082905312, 1980044338), (19, 36629477215476042137824, 1979987233), (21, 36629477215476042137824, 1979983153), (22, 36629477215476042137824, 1979979058), (25, 36629477215476042137824, 1979917633), (26, 36629477215476042137824, 1979913538), (28, 36629477215476042137824, 1979848003)]),
(35775575196220620896, [(3, 36634084397894875709664, 1980056353), (5, 36634084397894875709664, 1980056113), (6, 36634084397894875709664, 1980055858), (7, 36634088901494536634592, 1980056353), (9, 36634084397894875709664, 1980052033), (10, 36634084397894875709664, 1980051778), (11, 36634088901494536634592, 1980052513), (12, 36634084397894875709664, 1980047683), (13, 36634088901494536634592, 1980048433), (14, 36634088901494536634592, 1980044338), (17, 36634084397894875709664, 1979986513), (18, 36634084397894875709664, 1979986258), (19, 36634088901494536634592, 1979987233), (20, 36634084397894875709664, 1979982163), (21, 36634088901494536634592, 1979983153), (22, 36634088901494536634592, 1979979058), (24, 36634084397894875709664, 1979916628), (25, 36634088901494536634592, 1979917633), (26, 36634088901494536634592, 1979913538), (28, 36634088901494536634592, 1979848003), (96, 74450122544081849745600, 1980056353)]),
(17310712270396948592, [(7, 17716952646028974342384, 321146998), (11, 17716952646028974342384, 337858678), (13, 17716952646028974342384, 338841718), (14, 17726183897269232959696, 1980056353), (22, 35452344360372030111792, 1979794213), (26, 35452344360372030111792, 1979790373), (28, 35452344360372030111792, 1979786293), (112, 36634084397894875709664, 1985229313)]),
(34604605208243830832, [(7, 35435050467434183229552, 1980056353), (11, 35435050467434183229552, 1980052513), (13, 35435050467434183229552, 1980048433), (14, 35435058348767890866256, 1980056353), (22, 35435050467434183229552, 1728135973), (26, 35435050467434183229552, 1728132133), (28, 35435050467434183229552, 1728128053)]),
(17301707235805741168, [(7, 17716952646028974342384, 1885684513), (11, 17721564332116054098160, 1885684513), (13, 17716959401462775103728, 1980056353), (14, 17716959401462775103728, 1980056338), (28, 17716976325145749831888, 1980056353), (56, 35435050467434183229552, 1985229328), (112, 36615642087052082905312, 1985228833)]),
(17308462669606502512, [(7, 17716959401462775103728, 1885684513), (11, 17716959401462775103728, 1885680673), (13, 17723876930559135596784, 1885684513), (14, 17725029852063742509232, 1885684513), (28, 17716976325145749831888, 1984962883), (112, 36629477215476042137824, 1985229313)]),
(17310714469420220528, [(3, 17726171514534887670000, 1980056353), (5, 17721564332116054098160, 321127798), (6, 17721564332116054098160, 588514678), (7, 17726176018134548594928, 1980056353), (9, 17721564332116054098160, 337839478), (10, 17721564332116054098160, 605226358), (11, 17726176018134548594928, 1980052513), (12, 17726181647668442513616, 1980056353), (13, 17721564336514117386480, 306401398), (14, 17721564336514117386480, 558059638), (20, 35452344360372030111792, 1985167888), (24, 35452344360372030111792, 1985229328), (28, 17726199697251324084432, 1980056353), (48, 36629477215476042137824, 1733570593), (80, 36629477215476042137824, 1985228833), (96, 36634084397894875709664, 1984971553), (112, 36634088901494536634592, 1985228833)]),
(17325386352581230672, [(7, 17716976325145749831888, 1885684513), (11, 17716976325145749831888, 1885680673), (13, 17716976325145749831888, 1884692803), (14, 17716976325145749831888, 1884688963), (28, 70852938702743960404080, 1967333638), (35, 70852938702743960404080, 1728398113)]),
(8078339528294776944, [(7, 17726185022069628174560, 840173413), (11, 17726183897269232959696, 557086288), (13, 17726183897269232959696, 824473168), (14, 17726183897269232959696, 840201808), (56, 17726183897269232959696, 1702113808), (88, 17726183897269232959696, 1969500688), (104, 17726183897269232959696, 1985229328), (112, 17726185022069628174560, 1985217313)]),
(17301711633869029488, [(3, 17716952646028974342384, 1984971553), (5, 17716952646028974342384, 1984971313), (6, 17716952646028974342384, 1984971058), (7, 17716952650427037630704, 1885684513), (9, 17723876930559135596784, 1984967233), (10, 17723876930559135596784, 1984966978), (11, 17721564336514117386480, 1885684513), (12, 17723876930559135596784, 1984962883), (13, 17721564336514117386480, 1885684273), (14, 17721564336514117386480, 1885684018), (24, 35435058348767890866256, 1969500688), (40, 35435058348767890866256, 1985229328), (48, 27170918128408968003808, 1985217313), (56, 35435059474667797708912, 1985229328), (80, 36615642087052082905312, 1969488673), (96, 36615642087052082905312, 1985217313), (112, 36615651094285697384672, 1985217313)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part7_00_ok : Part7_00.all (fun z => scan 7 12 z.1 level8 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part7_10 : List (ℕ × List Witness) := [
(17306215267822583920, [(3, 17721564332116054098160, 1984971553), (5, 17716959401462775103728, 1969242673), (6, 17716959401462775103728, 1969242418), (7, 17721564336514117386480, 1980056353), (9, 17716959401462775103728, 1984967233), (10, 17716959401462775103728, 1984966978), (11, 17721564336514117386480, 1963340833), (12, 17725029852063742509232, 1984962883), (13, 17723874683157351678192, 1885684513), (14, 17723874683157351678192, 1885684498), (24, 35435050467434183229552, 1465922068), (36, 35435050467434183229552, 1733313043), (48, 31902508053752797429984, 1733559073), (80, 36629477215476042137824, 1969239073), (96, 36629477215476042137824, 1984971553), (112, 36624874536622576861408, 1985228833)]),
(17310718867483508848, [(1, 17716952646028974342384, 321127798), (2, 17716952646028974342384, 588514678), (3, 17726176018134548594928, 1984971553), (4, 17716952646028974342384, 840172918), (5, 17726176018134548594928, 1984971313), (6, 17726176018134548594928, 1984971058), (7, 17726176022532611883248, 1980056353), (8, 17726183897269232959696, 1984967188), (9, 17721564336514117386480, 338822518), (10, 17721564336514117386480, 607192438), (11, 17726180526166565437680, 1980056353), (12, 17721564336514117386480, 874579318), (13, 17726180526166565437680, 1980056113), (14, 17726180526166565437680, 1980055858), (16, 27170918128408968003808, 1465926433), (24, 35435059474667797708912, 1465922068), (32, 36615642087052082905312, 1733313313), (48, 36624874536622576861408, 1733559073), (64, 36615642087052082905312, 1984971553), (80, 36624874536622576861408, 1985217313), (96, 36634088901494536634592, 1984971553), (112, 36634097908728151113952, 1985217313)]),
(17310727680756400240, [(0, 17726185022069628174560, 1984971553), (1, 17716952650427037630704, 338823013), (2, 17716952650427037630704, 607192933), (3, 17726176022532611883248, 558040933), (4, 17716952650427037630704, 874579813), (5, 17726176022532611883248, 826410853), (6, 17726176022532611883248, 843122533), (7, 17726185029766226362608, 1984971553), (8, 17716952650427037630704, 1126238053), (9, 17726176022532611883248, 1093797733), (10, 17726176022532611883248, 1110509413), (11, 17726185029766226362608, 1984967713), (12, 17726176022532611883248, 1126238053), (13, 17726185029766226362608, 1984963633), (14, 17726185029766226362608, 1984959538), (15, 17726185038579499254000, 124076833), (16, 36615651094285697384672, 1465926433), (32, 36615651094285697384672, 1733313313), (48, 36634097908728151113952, 1701856033), (64, 36615651094285697384672, 1984971553), (80, 36634097908728151113952, 1969242913), (96, 36634097908728151113952, 1984971553), (112, 36634115958311032684768, 1984971553)]),
(8086216465012867160, [(7, 35435050467434183229552, 305418358), (14, 17716976325145749831888, 588535558), (28, 33072714306694850658360, 108348193), (88, 17716976325145749831888, 1969500673), (112, 35435050467434183229552, 1733570593)]),
(8078338429856890984, [(7, 27170918128408968003808, 321146998), (14, 35452344360372030111792, 839931748), (56, 17725029852063742509232, 1702113793), (88, 17725029852063742509232, 1969500673), (104, 17726181647668442513616, 1985229313), (112, 17726183897269232959696, 1985217313)]),
(16148789030824296488, [(7, 35452344360372030111792, 840388708), (14, 35452344360372030111792, 843468913), (56, 17716976325145749831888, 1699156018), (81, 17716976325145749831888, 1964392498), (112, 35435058348767890866256, 1985217313)]),
(8086220863076155480, [(3, 35435050467434183229552, 305399638), (5, 35435050467434183229552, 321128278), (6, 35452344360372030111792, 840304468), (7, 35435059474667797708912, 321128278), (10, 17716976325145749831888, 591464053), (12, 17716976325145749831888, 843122293), (14, 17726199697251324084432, 843122293), (24, 17716976325145749831888, 1464205618), (33, 70852938702743960404080, 1630667893), (48, 35435050467434183229552, 1702101793), (72, 17716976325145749831888, 1967522098), (80, 35452344360372030111792, 1969292068), (88, 17726199697251324084432, 1969500673), (96, 35435050467434183229552, 1733559073), (112, 35435059474667797708912, 1733559073)]),
(8077211432585896024, [(7, 31902508053752797429984, 840324103), (56, 16543283062439940374640, 1702113313), (88, 17725029852063742509232, 1967522098), (104, 17725029852063742509232, 1984234033), (112, 17725029852063742509232, 1985217313)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part7_10_ok : Part7_10.all (fun z => scan 7 12 z.1 level8 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part8_00 : List (ℕ × List Witness) := [
(74450122544081849745600, [(7, 76236712411045556646248896, 36245422881), (11, 76236712411045556646248896, 36245419041), (13, 76236712411045556646248896, 36245414961), (14, 76236712411045556646248896, 36245410866), (19, 76236712411045556646248896, 36245353761), (21, 76236712411045556646248896, 36245349681), (22, 76236712411045556646248896, 36245345586), (25, 76236712411045556646248896, 36245284161), (26, 76236712411045556646248896, 36245280066), (28, 76236712411045556646248896, 36245214531), (35, 76236712411045556646248896, 36244305441), (37, 76236712411045556646248896, 36244301361), (38, 76236712411045556646248896, 36244297266), (41, 76236712411045556646248896, 36244235841), (42, 76236712411045556646248896, 36244231746), (44, 76236712411045556646248896, 36244166211), (49, 76236712411045556646248896, 36243187281), (50, 76236712411045556646248896, 36243183186), (52, 76236712411045556646248896, 36243117651), (56, 76236712411045556646248896, 36242069076)]),
(36634084397894875709664, [(7, 37513306822546601386934752, 36245422881), (11, 37513306822546601386934752, 36245419041), (13, 37513313740075697747427808, 36245422881), (14, 37513313740075697747427808, 36245422866), (19, 37513306822546601386934752, 36245353761), (21, 37513313740075697747427808, 36245361441), (22, 37513313740075697747427808, 36245361426), (25, 37513313740075697747427808, 36245296161), (26, 37513313740075697747427808, 36245296146), (28, 37513331033968635594310048, 36245422881), (44, 37513349552699934597611936, 36245422881), (52, 37513349552699934597611936, 36245361441), (56, 37513349552699934597611936, 36245296161), (224, 76236712411045556646248896, 36344967201)]),
(36615642087052082905312, [(7, 37494417360977984978649568, 36245422881), (11, 37494421972664072058405344, 36245422881), (13, 37494421972664072058405344, 36245422641), (14, 37494421972664072058405344, 36245422386), (19, 37503866705770411398234592, 36245361441), (21, 37503866705770411398234592, 36245361201), (22, 37503866705770411398234592, 36245360946), (25, 37494438113635505298375136, 36245422881), (26, 37494438113635505298375136, 36245422866), (28, 37494438113635505298375136, 36245422611), (56, 37511006816272942228603296, 36339654996), (112, 74990016739950787715072224, 36344967696), (224, 76198942558439516982936000, 36344955681)]),
(36629477215476042137824, [(7, 37508584460567331268428256, 36245422881), (11, 37503866705770411398234592, 36339790881), (13, 37510950255494853304877536, 36245422641), (14, 37510950255494853304877536, 36245422386), (19, 37503866705770411398234592, 36339725601), (21, 37510950255494853304877536, 36245361201), (22, 37510950255494853304877536, 36245360946), (25, 37494438113635505298375136, 36339656001), (26, 37494438113635505298375136, 36339651906), (28, 37512146988087003956281696, 36245422611), (56, 37494478533442160982131104, 36339654996), (224, 76227276901451785491120576, 36344967201)]),
(36634088901494536634592, [(3, 37513306822546601386934752, 36339794721), (5, 37513306822546601386934752, 36339794481), (6, 37513306822546601386934752, 36339794226), (7, 37513306827050201047859680, 36245422881), (9, 37513313740075697747427808, 36339790401), (10, 37513313740075697747427808, 36339790146), (11, 37513311438736288127615456, 36245422881), (12, 37513313740075697747427808, 36339786051), (13, 37513311438736288127615456, 36245422641), (14, 37513311438736288127615456, 36245422386), (17, 37513313740075697747427808, 36339724881), (18, 37513313740075697747427808, 36339724626), (19, 37513311438736288127615456, 36245361441), (20, 37513313740075697747427808, 36339720531), (21, 37513311438736288127615456, 36245361201), (22, 37513311438736288127615456, 36245360946), (24, 37513331033968635594310048, 36339654996), (25, 37513327579707721367585248, 36245422881), (26, 37513327579707721367585248, 36245422866), (28, 37513327579707721367585248, 36245422611), (40, 75026615224308215541334112, 36343984656), (48, 75026615224308215541334112, 36344967696), (56, 37513367999514377051341216, 36339654996), (96, 76227276901451785491120576, 32318423841), (160, 76227276901451785491120576, 36344955681), (192, 76236712411045556646248896, 36339794721), (224, 76236721634417662220501440, 36344955681)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part8_00_ok : Part8_00.all (fun z => scan 8 15 z.1 level9 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part8_05 : List (ℕ × List Witness) := [
(17726185022069628174560, [(7, 18151613470234548780892640, 36339794721), (11, 18151613470234548780892640, 36339790881), (13, 18151613470234548780892640, 36339786801), (14, 18151613470234548780892640, 36339782706), (19, 18151612325195477393310096, 8928986976), (21, 18151612325195477393310096, 13222905696), (22, 18151612325195477393310096, 13490292576), (25, 18151612325195477393310096, 17501095776), (26, 18151612325195477393310096, 17768482656), (28, 18151612325195477393310096, 18020140896), (112, 37513333337559844994351520, 31815119376), (176, 37513333337559844994351520, 36093309456), (208, 37513333337559844994351520, 36344967696), (224, 37513334489355449694355904, 36344709921)]),
(27170918128408968003808, [(7, 27823020027432782277345760, 36339794721), (11, 18151604254744876425904592, 8913225576), (13, 18151604254744876425904592, 13191415656), (14, 18151604254744876425904592, 13443073896), (19, 18151604252495275635458512, 8914208886), (21, 18151604252495275635458512, 13192398966), (22, 18151604252495275635458512, 13444057206), (25, 18150430579529554491490672, 5421495816), (26, 18150430579529554491490672, 9715414536), (28, 18150430579529554491490672, 13993604616), (112, 75026615224308215541334112, 31809876501), (224, 56856147891138417664655808, 36344955681)]),
(36615651094285697384672, [(3, 37494426579846490891977184, 36339794721), (5, 37494426579846490891977184, 36339794481), (6, 37494426579846490891977184, 36339794226), (7, 37494426584350090552902112, 36339794721), (9, 37494426579846490891977184, 36339790401), (10, 37494426579846490891977184, 36339790146), (11, 37494426584350090552902112, 36339790881), (12, 37494426579846490891977184, 36339786051), (13, 37494426584350090552902112, 36339786801), (14, 37494426584350090552902112, 36339782706), (17, 37510971003648705378419168, 36339724881), (18, 37510971003648705378419168, 36339724626), (19, 37508607519067860801913312, 36339725601), (20, 37510971003648705378419168, 36339720531), (21, 37508607519067860801913312, 36339721521), (22, 37508607519067860801913312, 36339717426), (24, 37510971003648705378419168, 36339654996), (25, 37508607519067860801913312, 36339656001), (26, 37508607519067860801913312, 36339651906), (28, 37508607519067860801913312, 36339586371), (48, 74990034033843725561954464, 36093309456), (80, 74990034033843725561954464, 36344967696), (96, 56856147891138417664655808, 36344709921), (112, 74990035186765230168801504, 36344967696), (160, 76198942558439516982936000, 36093051681), (192, 76198942558439516982936000, 36344709921), (224, 76198961005253959436665280, 36344709921)]),
(31902508053752797429984, [(7, 18151612315064542895227312, 8914208616), (11, 18151612315064542895227312, 8930920551), (13, 18150423662000458130997616, 5405738631), (14, 18150423662000458130997616, 9683928711), (19, 18151612315064542895227312, 8946649206), (21, 18150423662000458130997616, 5674108806), (22, 18150423662000458130997616, 9952298886), (25, 18150423662000458130997616, 5675092086), (26, 18150423662000458130997616, 9953282166), (28, 36302042882694666583900384, 36339586371), (224, 66546444058242580329464256, 36344967201)]),
(36624874536622576861408, [(3, 37503871312952830231806432, 36339794721), (5, 37503871312952830231806432, 36339794481), (6, 37503871312952830231806432, 36339794226), (7, 37503871317456429892731360, 36339794721), (9, 37494442720817924131946976, 36088132161), (10, 37494442720817924131946976, 36088131906), (11, 37494440419478514512134624, 36088132641), (12, 37494442720817924131946976, 36088127811), (13, 37494440419478514512134624, 36088128561), (14, 37494440419478514512134624, 36088124466), (17, 37494442720817924131946976, 36339724881), (18, 37494442720817924131946976, 36339724626), (19, 37494440419478514512134624, 36339725601), (20, 37494442720817924131946976, 36339720531), (21, 37494440419478514512134624, 36339721521), (22, 37494440419478514512134624, 36339717426), (24, 37512151595269422789853536, 36339654996), (25, 37510968702309295758606816, 36339656001), (26, 37510968702309295758606816, 36339651906), (28, 37510968702309295758606816, 36339586371), (48, 74990016739950787715072224, 28035002901), (72, 74990016739950787715072224, 32313258516), (96, 66546444058242580329464256, 32318178081), (160, 76227276901451785491120576, 36088075041), (192, 76227276901451785491120576, 36339794721), (224, 76217850615159888605020608, 36344955681)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part8_05_ok : Part8_05.all (fun z => scan 8 15 z.1 level9 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part8_10 : List (ℕ × List Witness) := [
(36634097908728151113952, [(1, 37513316043666907147469280, 36339794721), (2, 37513316043666907147469280, 36339794706), (3, 37513316045918706961187296, 36339794721), (4, 37513316043666907147469280, 36339794451), (5, 37513316045918706961187296, 36339794481), (6, 37513316045918706961187296, 36339794226), (7, 37513316050422306622112224, 36339794721), (8, 37513316043666907147469280, 36339790356), (9, 37513316045918706961187296, 36339790401), (10, 37513316045918706961187296, 36339790146), (11, 37513316050422306622112224, 36339790881), (12, 37513316045918706961187296, 36339786051), (13, 37513316050422306622112224, 36339786801), (14, 37513316050422306622112224, 36339782706), (15, 37513316059429540236591584, 36245422881), (16, 37513333337559844994351520, 36339724821), (17, 37513332186890140201157088, 36339724881), (18, 37513332186890140201157088, 36339724626), (19, 37513329885550730581344736, 36339725601), (20, 37513332186890140201157088, 36339720531), (21, 37513329885550730581344736, 36339721521), (22, 37513329885550730581344736, 36339717426), (23, 37513325282871877116068320, 36245422881), (24, 37513332186890140201157088, 36339654996), (25, 37513329885550730581344736, 36339656001), (26, 37513329885550730581344736, 36339651906), (27, 37513325282871877116068320, 36245419041), (28, 37513329885550730581344736, 36339586371), (29, 37513325282871877116068320, 36245414961), (30, 37513325282871877116068320, 36245410866), (32, 56856147891138417664655808, 28035072801), (48, 74990035186765230168801504, 28035002901), (64, 76198942558439516982936000, 32313262881), (96, 76217850615159888605020608, 32318178081), (128, 76198942558439516982936000, 36339794721), (160, 76217850615159888605020608, 36344709921), (192, 76236721634417662220501440, 36339794721), (224, 76236740081232104674230720, 36344709921)]),
(36634115958311032684768, [(0, 37513334489355449694355904, 36339794721), (1, 37513334490481349601198560, 36339794721), (2, 37513334490481349601198560, 36339794706), (3, 37513334492733149414916576, 36339794721), (4, 37513334490481349601198560, 36339794451), (5, 37513334492733149414916576, 36339794481), (6, 37513334492733149414916576, 36339794226), (7, 37513334497236749075841504, 36339794721), (8, 37513334490481349601198560, 36339790356), (9, 37513334492733149414916576, 36339790401), (10, 37513334492733149414916576, 36339790146), (11, 37513334497236749075841504, 36339790881), (12, 37513334492733149414916576, 36339786051), (13, 37513334497236749075841504, 36339786801), (14, 37513334497236749075841504, 36339782706), (15, 37513334506243982690320864, 36339794721), (16, 37513334490481349601198560, 36339724821), (17, 37513334492733149414916576, 36339724881), (18, 37513334492733149414916576, 36339724626), (19, 37513334497236749075841504, 36339725601), (20, 37513334492733149414916576, 36339720531), (21, 37513334497236749075841504, 36339721521), (22, 37513334497236749075841504, 36339717426), (23, 37513334506243982690320864, 36339733281), (24, 37513334492733149414916576, 36339654996), (25, 37513334497236749075841504, 36339656001), (26, 37513334497236749075841504, 36339651906), (27, 37513334506243982690320864, 36339668001), (28, 37513334497236749075841504, 36339586371), (29, 37513334506243982690320864, 36339602481), (30, 37513334506243982690320864, 36339536946), (32, 76198961005253959436665280, 28035072801), (64, 76198961005253959436665280, 32313262881), (96, 76236740081232104674230720, 31809946401), (128, 76198961005253959436665280, 36339794721), (160, 76236740081232104674230720, 36088136481), (192, 76236740081232104674230720, 36339794721), (224, 76236777046777846131261888, 36339794721)]),
(35435050467434183229552, [(7, 18169313121315041376174448, 32218891041), (11, 18169317733001128455930224, 32218891041), (13, 18169317733001128455930224, 32218890801), (14, 36285491549245789023207632, 36339794721), (22, 18151628456035976135197104, 13509920871), (26, 18149243087303423694291408, 9719318631), (28, 18149243087303423694291408, 13997508711), (56, 36338627527421170301632624, 32318435856), (112, 37494478533442160982131104, 31815119361), (224, 74990016739950787715072224, 36344955681)]),
(35452344360372030111792, [(7, 18151628463917309842833808, 13509953286), (11, 18166956549761892656464240, 8928953991), (13, 18166956549761892656464240, 13222872711), (14, 36303200423697287681114192, 36339794721), (22, 18151621540756480565150128, 36339532581), (26, 36285491549245789023207632, 22066301046), (28, 36285491549245789023207632, 22317959286), (56, 145106819617268134932873328, 23227011876), (193, 37513349552699934597611936, 36340773381), (224, 75026615224308215541334112, 36344955681)]),
(17726183897269232959696, [(7, 18151604254744876425904592, 36245422881), (11, 18151604254744876425904592, 36245419041), (13, 18151604254744876425904592, 36245414961), (14, 18151612325195477393310096, 36245422881), (22, 36303200423697287681114192, 36245160741), (26, 36303200423697287681114192, 36245156901), (28, 36303200423697287681114192, 36245152821), (112, 37512151595269422789853536, 31815119361), (176, 37512151595269422789853536, 36093309441), (208, 37513331033968635594310048, 36344967681), (224, 37513333337559844994351520, 36344709921)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part8_10_ok : Part8_10.all (fun z => scan 8 15 z.1 level9 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part8_15 : List (ℕ × List Witness) := [
(35435058348767890866256, [(7, 36285491549245789023207632, 36245422881), (11, 36285491549245789023207632, 36245419041), (13, 36285491549245789023207632, 36245414961), (14, 36285499619696389990613136, 36245422881), (22, 36285491549245789023207632, 32218628901), (26, 36285491549245789023207632, 32218625061), (28, 36285491549245789023207632, 32218620981), (112, 37511006816272942228603296, 31815119376), (161, 37511006816272942228603296, 36089115216), (224, 74990034033843725561954464, 36344709921)]),
(35435059474667797708912, [(3, 18169313121315041376174448, 8928954216), (5, 18169313121315041376174448, 13222872936), (6, 18151621540756480565150128, 13443073896), (7, 18169322344687146950426992, 32313262881), (9, 18169313121315041376174448, 17501063016), (10, 18151621540756480565150128, 17736992616), (11, 18169322344687146950426992, 32313259041), (12, 18151621540756480565150128, 18004379496), (13, 18169322344687146950426992, 32313254961), (14, 36285500772617894597460176, 36339794721), (18, 18142159537578981787648464, 9719318646), (20, 18142159537578981787648464, 13997508726), (22, 18151604270544858517029328, 13494192246), (24, 18142159537578981787648464, 18024040566), (26, 18151604270544858517029328, 17772382326), (28, 18151604270544858517029328, 18024040566), (48, 37511006816272942228603296, 27788587521), (80, 37511006816272942228603296, 31815119361), (96, 75026615224308215541334112, 31810667301), (112, 37513367999514377051341216, 31815119361), (129, 37547605300630370054865184, 36340773381), (160, 74990016739950787715072224, 36093051681), (192, 74990016739950787715072224, 36344709921), (224, 74990035186765230168801504, 36344709921)]),
(17726171514534887670000, [(7, 37513306822546601386934752, 8913309831), (11, 37513306822546601386934752, 8929038471), (13, 37508584460567331268428256, 4902506631), (14, 37508584460567331268428256, 8929038471), (28, 18151628463917309842833808, 36328972611), (44, 18151628463917309842833808, 36344701251), (52, 18151628463917309842833808, 8912930661), (56, 18151628463917309842833808, 8928659301), (112, 37508584460567331268428256, 32318435361), (176, 37508584460567331268428256, 36344967201), (208, 37513306822546601386934752, 36329238561), (224, 37513306822546601386934752, 36344967201)]),
(70852938702743960404080, [(7, 145106819617268134932873328, 32247072336), (11, 145106819617268134932873328, 32247133776), (13, 119701692747681440876347792, 32231155011), (14, 119701692747681440876347792, 10854941541), (28, 119701692747681440876347792, 23488512801), (44, 119701692747681440876347792, 27783414561), (52, 145106819617268134932873328, 36344906256), (56, 145106819617268134932873328, 36344967696), (112, 37547605300630370054865184, 31767667011), (131, 37547605300630370054865184, 34920752451)]),
(17716952646028974342384, [(7, 37513316043666907147469280, 8913225576), (11, 37513313740075697747427808, 8913253896), (13, 37494442720817924131946976, 5138380296), (14, 37494442720817924131946976, 9416570376), (28, 18142159537578981787648464, 36339794721), (56, 36285491549245789023207632, 36061852176), (88, 36285491549245789023207632, 36329239056), (104, 18151621540756480565150128, 8861800296), (112, 18151604254744876425904592, 8908986216), (176, 37494421972664072058405344, 36093308961), (208, 37494421972664072058405344, 36344967201), (224, 37494426579846490891977184, 36344955681)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part8_15_ok : Part8_15.all (fun z => scan 8 15 z.1 level9 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part8_20 : List (ℕ × List Witness) := [
(17721564332116054098160, [(7, 37513313740075697747427808, 8913225336), (11, 37513313740075697747427808, 8928954216), (13, 37510950255494853304877536, 4902450696), (14, 37510950255494853304877536, 8928982536), (28, 18166956549761892656464240, 34483815201), (56, 18151628456035976135197104, 8928655446), (84, 18151628456035976135197104, 8912922711), (112, 18151612315064542895227312, 8862783336), (176, 37503866705770411398234592, 36093247521), (208, 37503866705770411398234592, 36344967201), (224, 37503871312952830231806432, 36344967201)]),
(17726176018134548594928, [(3, 37513306822546601386934752, 8912918151), (5, 37503871312952830231806432, 5138044551), (6, 37503871312952830231806432, 9416234631), (7, 37513316045918706961187296, 8913225351), (9, 37503866705770411398234592, 4902422151), (10, 37503866705770411398234592, 8928953991), (11, 37513311438736288127615456, 8928953991), (12, 18151604252495275635458512, 36339794721), (13, 37494440419478514512134624, 5138374791), (14, 37494440419478514512134624, 9416564871), (20, 18151621540756480565150128, 36328981011), (24, 36303200423697287681114192, 36329239056), (28, 18151604270544858517029328, 36339794721), (40, 18151621540756480565150128, 8928647286), (48, 18151604252495275635458512, 8908985991), (56, 18151604270544858517029328, 8908985991), (80, 37503866705770411398234592, 32302695201), (96, 37503871312952830231806432, 32318423841), (112, 37494440419478514512134624, 31815118881), (144, 37503866705770411398234592, 36329227041), (160, 37503871312952830231806432, 36344955681), (176, 37494440419478514512134624, 36093308961), (192, 37513306822546601386934752, 36344709921), (208, 37513311438736288127615456, 36344967201), (224, 37513316045918706961187296, 36344955681)]),
(17726181647668442513616, [(7, 18151604252495275635458512, 36245422881), (11, 18151604252495275635458512, 36245419041), (13, 18151604252495275635458512, 36244431171), (14, 18151604252495275635458512, 36244427331), (28, 18151628463917309842833808, 36245422881), (35, 18151628463917309842833808, 36244431171), (112, 37512146988087003956281696, 32318435856), (176, 37512146988087003956281696, 36344967696), (208, 37513331033968635594310048, 36328972611), (224, 37513331033968635594310048, 36344709921)]),
(17716959401462775103728, [(7, 37494442720817924131946976, 5138351976), (11, 37510950255494853304877536, 4902422376), (13, 37494438113635505298375136, 5138378856), (14, 18150423662000458130997616, 34483815201), (28, 18149243087303423694291408, 36088136481), (88, 18149243087303423694291408, 5138049111), (112, 18150423662000458130997616, 4347680616), (176, 37510950255494853304877536, 36093308961), (208, 37494438113635505298375136, 36344967201), (224, 37494442720817924131946976, 36344955681)]),
(17723876930559135596784, [(7, 37494438113635505298375136, 5138351976), (11, 37494438113635505298375136, 5405738856), (13, 37510971003648705378419168, 5421168216), (14, 18150430579529554491490672, 34483815201), (28, 18142159537578981787648464, 36344701251), (98, 18142159537578981787648464, 5421160566), (112, 18150430579529554491490672, 4365383256), (176, 37494438113635505298375136, 36061709361), (208, 37494438113635505298375136, 36329096241), (224, 37510971003648705378419168, 36344709921)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part8_20_ok : Part8_20.all (fun z => scan 8 15 z.1 level9 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part8_25 : List (ℕ × List Witness) := [
(17725029852063742509232, [(7, 18150423662000458130997616, 36245422881), (11, 18150423662000458130997616, 36245419041), (13, 18150430579529554491490672, 36245422881), (14, 18150430579529554491490672, 35978035986), (28, 18166956549761892656464240, 35825656131), (112, 36302042882694666583900384, 31815118881), (176, 37512146988087003956281696, 36093308946), (208, 37512146988087003956281696, 36344967201), (224, 37512151595269422789853536, 36344709921)]),
(17716976325145749831888, [(7, 18142159537578981787648464, 34483815201), (11, 18166956549761892656464240, 35978036001), (13, 18149243087303423694291408, 34483815201), (14, 18149243087303423694291408, 34483815186), (28, 119701692747681440876347792, 35756901921), (35, 145106819617268134932873328, 36005167191), (88, 36338627527421170301632624, 32300540166), (208, 37511006816272942228603296, 36328972611), (224, 37494478533442160982131104, 36344955681)]),
(17726199697251324084432, [(3, 18151628463917309842833808, 36323074371), (5, 18151628456035976135197104, 36339794721), (6, 18151628456035976135197104, 36339794706), (7, 18151604270544858517029328, 36245422881), (9, 18151628456035976135197104, 36339790881), (10, 18151628456035976135197104, 36339790866), (11, 18151604270544858517029328, 36245419041), (12, 18151628463917309842833808, 36339794721), (13, 18151604270544858517029328, 36244431171), (14, 18151604270544858517029328, 36244427331), (20, 145106819617268134932873328, 14369030676), (24, 145106819617268134932873328, 18663997971), (28, 18204740232922456727601520, 35819757891), (33, 145106819617268134932873328, 6047466546), (34, 145106819617268134932873328, 10342433841), (35, 18204740232922456727601520, 36088136481), (80, 37494478533442160982131104, 32302440771), (96, 37494478533442160982131104, 32318178081), (144, 37494478533442160982131104, 36328972611), (160, 37494478533442160982131104, 36344709921), (192, 37513349552699934597611936, 36344709921), (208, 37513367999514377051341216, 36328972611), (224, 37513367999514377051341216, 36344709921)]),
(17716952650427037630704, [(3, 37513316043666907147469280, 8912926296), (5, 37513316043666907147469280, 13191116376), (6, 37513316043666907147469280, 13442774616), (7, 37513334490481349601198560, 13442774616), (9, 37510971003648705378419168, 5138507016), (10, 37510971003648705378419168, 9416697096), (11, 37513332186890140201157088, 8913380616), (12, 37510971003648705378419168, 13443228936), (13, 37513332186890140201157088, 13191570696), (14, 37513332186890140201157088, 13443228936), (24, 36285499619696389990613136, 35825922576), (40, 36285499619696389990613136, 36093309456), (48, 27823020027432782277345760, 36061840161), (56, 36285500772617894597460176, 36061852176), (72, 36285499619696389990613136, 36344967696), (80, 27823020027432782277345760, 36329227041), (88, 36285500772617894597460176, 36329239056), (96, 27823020027432782277345760, 36344955681), (104, 36285500772617894597460176, 36344967696), (112, 18151613478116982000157136, 13438842456), (144, 37494417360977984978649568, 35825910561), (160, 37494417360977984978649568, 36093297441), (176, 37494426584350090552902112, 36061840161), (192, 37494417360977984978649568, 36344955681), (208, 37494426584350090552902112, 36329227041), (224, 37494426584350090552902112, 36344955681)]),
(17721564336514117386480, [(3, 37513313740075697747427808, 8912921976), (5, 37494442720817924131946976, 4886390136), (6, 37494442720817924131946976, 8912921976), (7, 37513332186890140201157088, 8912921976), (9, 37494438113635505298375136, 4902123096), (10, 37494438113635505298375136, 8928654936), (11, 37513327579707721367585248, 8928654936), (12, 18150430579529554491490672, 36344701251), (13, 37510968702309295758606816, 5138436216), (14, 37510968702309295758606816, 9416626296), (24, 36285491549245789023207632, 23746064916), (40, 36285491549245789023207632, 28039983636), (48, 18151604252495275635458512, 8912926821), (56, 18151604270544858517029328, 8912926821), (68, 18169313121315041376174448, 36344709651), (80, 18151612315064542895227312, 8912922711), (96, 18151612315064542895227312, 8912918631), (112, 18151612324071776509706672, 8861803896), (144, 37503866705770411398234592, 35825664801), (160, 37503866705770411398234592, 36093051681), (176, 37508607519067860801913312, 36061590561), (192, 37508584460567331268428256, 36344709921), (208, 37494440419478514512134624, 35825910561), (224, 37494440419478514512134624, 36093297441)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part8_25_ok : Part8_25.all (fun z => scan 8 15 z.1 level9 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part8_30 : List (ℕ × List Witness) := [
(17726176022532611883248, [(1, 37494426579846490891977184, 5138048391), (2, 37494426579846490891977184, 9416238471), (3, 37513316045918706961187296, 8912921991), (4, 37494426579846490891977184, 13442770311), (5, 37513316045918706961187296, 13191112071), (6, 37513316045918706961187296, 13442770311), (7, 37513334492733149414916576, 13442770311), (8, 18151612325195477393310096, 36344705556), (9, 37508607519067860801913312, 5138436231), (10, 37508607519067860801913312, 9416626311), (11, 37513329885550730581344736, 8913309831), (12, 37508607519067860801913312, 13443158151), (13, 37513329885550730581344736, 13191499911), (14, 37513329885550730581344736, 13443158151), (15, 37513334497236749075841504, 13443158151), (16, 27823020027432782277345760, 23746069281), (24, 36285500772617894597460176, 23746064916), (32, 27823020027432782277345760, 28039988001), (40, 36285500772617894597460176, 28039983636), (48, 18151613475867381209711056, 13442778981), (56, 18151613493916964091281872, 13442778981), (64, 37494417360977984978649568, 32318178081), (80, 37503871317456429892731360, 32302695201), (96, 37503871317456429892731360, 32318423841), (112, 37503871326463663507210720, 32318423841), (128, 37494417360977984978649568, 36344709921), (144, 37503871317456429892731360, 36329227041), (160, 37503871317456429892731360, 36344955681), (176, 37503871326463663507210720, 36344955681), (192, 37513306827050201047859680, 36344709921), (208, 37513316050422306622112224, 36329227041), (224, 37513316050422306622112224, 36344955681), (240, 37513316059429540236591584, 36344955681)]),
(16543283062439940374640, [(7, 36302042882694666583900384, 13442766966), (11, 36302042882694666583900384, 17736689781), (13, 36302042882694666583900384, 18004080741), (14, 36302042882694666583900384, 18019813221), (112, 36302042882694666583900384, 31767663666), (176, 36302042882694666583900384, 36061586481), (208, 36302042882694666583900384, 36328977441), (224, 36302042882694666583900384, 36344709921)]),
(17723874683157351678192, [(3, 37510950255494853304877536, 4902118776), (5, 37510950255494853304877536, 5169509736), (6, 18150423662000458130997616, 36328980786), (7, 37510968702309295758606816, 5138044776), (9, 37510950255494853304877536, 5421168216), (10, 18150423662000458130997616, 36344705346), (11, 37510968702309295758606816, 5405435736), (12, 18150423662000458130997616, 36093043011), (13, 37510968702309295758606816, 5421168216), (14, 18150430577282152707572080, 34483815201), (24, 18169317733001128455930224, 35825660436), (36, 18169317733001128455930224, 36093051411), (48, 18150423662000458130997616, 5405440101), (66, 18169317733001128455930224, 36344709906), (80, 18150423662000458130997616, 5421164661), (96, 18150423662000458130997616, 5169502326), (112, 18150430577282152707572080, 5372016261), (144, 37510950255494853304877536, 35825660481), (160, 37510950255494853304877536, 36093051441), (176, 37510968702309295758606816, 36061586481), (192, 37510950255494853304877536, 36344709921), (208, 37510968702309295758606816, 36328977441), (224, 37510968702309295758606816, 36344709921)]),
(17726180526166565437680, [(1, 37494421972664072058405344, 4902118791), (2, 37494421972664072058405344, 8928650631), (3, 37513311438736288127615456, 8928650631), (4, 18151604254744876425904592, 36328981011), (5, 37494440419478514512134624, 4886386311), (6, 37494440419478514512134624, 8912918151), (7, 37513329885550730581344736, 8912918151), (8, 18151604254744876425904592, 36344705556), (9, 37494440419478514512134624, 4902118791), (10, 37494440419478514512134624, 8928650631), (11, 37513329885550730581344736, 8928650631), (12, 18151612324071776509706672, 36344701251), (13, 37508602916389007336636896, 5421163911), (14, 37508602916389007336636896, 9715082631), (15, 37513325282871877116068320, 8929038471), (16, 18151604254744876425904592, 8912922741), (24, 18169322344687146950426992, 35825660436), (32, 18151604254744876425904592, 8928647286), (36, 18169322344687146950426992, 36093051411), (48, 18151612324071776509706672, 8928659301), (64, 37494421972664072058405344, 32318178081), (80, 37494440419478514512134624, 32302445601), (96, 37494440419478514512134624, 32318178081), (112, 37508602916389007336636896, 31815107361), (128, 37494421972664072058405344, 36344709921), (144, 37494440419478514512134624, 36328977441), (160, 37494440419478514512134624, 36344709921), (176, 37508602916389007336636896, 36093297441), (192, 37513311438736288127615456, 36344709921), (208, 37513329885550730581344736, 36328977441), (224, 37513329885550730581344736, 36344709921), (240, 37513325282871877116068320, 36344967201)]),
(17726185029766226362608, [(0, 18151613470234548780892640, 36344709921), (1, 37494426584350090552902112, 5138045046), (2, 37494426584350090552902112, 9416235126), (3, 37513316050422306622112224, 8912918646), (4, 37494426584350090552902112, 13442766966), (5, 37513316050422306622112224, 13191108726), (6, 37513316050422306622112224, 13442766966), (7, 37513334497236749075841504, 13442766966), (8, 18151613478116982000157136, 36344705556), (9, 37503871326463663507210720, 5421160566), (10, 37503871326463663507210720, 9715079286), (11, 37513325282871877116068320, 8928647286), (12, 37503871326463663507210720, 13993269366), (13, 37513325282871877116068320, 13222566006), (14, 37513325282871877116068320, 13489952886), (15, 37513334506243982690320864, 13443074166), (16, 18151613478116982000157136, 13442778981), (24, 18169322353694380564906352, 35825660436), (32, 37494426584350090552902112, 28039988001), (48, 37503871326463663507210720, 27253556001), (64, 37494426584350090552902112, 32318178081), (80, 37503871326463663507210720, 31547474721), (96, 37513316050422306622112224, 31814861601), (112, 37513325282871877116068320, 31815107361), (128, 37494426584350090552902112, 36344709921), (144, 37503871326463663507210720, 35825664801), (160, 37513316050422306622112224, 36093051681), (176, 37513325282871877116068320, 36093297441), (192, 37513316050422306622112224, 36344709921), (208, 37513325282871877116068320, 36344955681), (224, 37513334497236749075841504, 36344709921), (240, 37513334506243982690320864, 36344955681)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part8_30_ok : Part8_30.all (fun z => scan 8 15 z.1 level9 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part8_35 : List (ℕ × List Witness) := [
(17726185038579499254000, [(0, 18151613479241782395372000, 36344709921), (1, 37494426593357324167381472, 5421172581), (2, 37494426593357324167381472, 9715091301), (3, 37513316059429540236591584, 8928659301), (4, 37494426593357324167381472, 13993281381), (5, 37513316059429540236591584, 13222578021), (6, 37513316059429540236591584, 13489964901), (7, 37513334506243982690320864, 13442778981), (8, 37494426593357324167381472, 18019813221), (9, 37513316059429540236591584, 17500768101), (10, 37513316059429540236591584, 17768154981), (11, 37513334506243982690320864, 17736697701), (12, 37513316059429540236591584, 18019813221), (13, 37513334506243982690320864, 18004084581), (14, 37513334506243982690320864, 18019813221), (15, 37513334524293565571891680, 18019813221), (16, 37494426593357324167381472, 23746069281), (32, 37494426593357324167381472, 28039988001), (48, 37513316059429540236591584, 27253556001), (64, 37494426593357324167381472, 32318178081), (80, 37513316059429540236591584, 31547474721), (96, 37513316059429540236591584, 31814861601), (112, 37513334506243982690320864, 31767675681), (128, 37494426593357324167381472, 36344709921), (144, 37513316059429540236591584, 35825664801), (160, 37513316059429540236591584, 36093051681), (176, 37513334506243982690320864, 36061594401), (192, 37513316059429540236591584, 36344709921), (208, 37513334506243982690320864, 36328981281), (224, 37513334506243982690320864, 36344709921), (240, 37513334524293565571891680, 36344709921)]),
(33072714306694850658360, [(7, 36338627527421170301632624, 9420867156), (14, 36338627527421170301632624, 13494519681), (28, 36338627527421170301632624, 18075813906), (56, 36338627527421170301632624, 23155835271), (112, 36338627527421170301632624, 27737129496), (131, 36338627527421170301632624, 4973790531), (193, 36338627527421170301632624, 36257858646), (224, 36338627527421170301632624, 32318423841)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part8_35_ok : Part8_35.all (fun z => scan 8 15 z.1 level9 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_00 : List (ℕ × List Witness) := [
(76236712411045556646248896, [(7, 78066393074692010889804972992, 652959105825), (11, 78066397797058493896754922432, 652959105825), (13, 78066397797058493896754922432, 652959105585), (14, 78066397797058493896754922432, 652959105330), (19, 78066397797058493896754922432, 652959044385), (21, 78066397797058493896754922432, 652959044145), (22, 78066397797058493896754922432, 652959043890), (25, 78066414325341324678001394624, 652959105825), (26, 78066414325341324678001394624, 652959105810), (28, 78066414325341324678001394624, 652959105555), (35, 78066397797058493896754922432, 652957999905), (37, 78066397797058493896754922432, 652957999665), (38, 78066397797058493896754922432, 652957999410), (41, 78066414325341324678001394624, 652958122785), (42, 78066414325341324678001394624, 652958122770), (44, 78066414325341324678001394624, 652958122515), (49, 78066414325341324678001394624, 652957078305), (50, 78066414325341324678001394624, 652957078290), (52, 78066414325341324678001394624, 652957078035), (56, 78066450923825682105827656512, 652959105825), (88, 78066493567942179315874857792, 654720573780), (104, 78066493567942179315874857792, 654719525220), (112, 78066493567942179315874857792, 654718476645), (448, 157371937163517915633002873728, 654820246305)]),
(76198942558439516982936000, [(7, 78027716892909078256792044480, 654720713505), (11, 78027716892909078256792044480, 654720709665), (13, 78027716892909078256792044480, 654720705585), (14, 78027716892909078256792044480, 654720701490), (19, 78027731060008667603081823168, 654720644385), (21, 78027731060008667603081823168, 654720640305), (22, 78027731060008667603081823168, 654720636210), (25, 78027731060008667603081823168, 654720574785), (26, 78027731060008667603081823168, 654720570690), (28, 78027731060008667603081823168, 654720505155), (35, 78061580983246107595856872384, 654719596065), (37, 78061580983246107595856872384, 654719591985), (38, 78061580983246107595856872384, 654719587890), (41, 78061580983246107595856872384, 654719526465), (42, 78061580983246107595856872384, 654719522370), (44, 78061580983246107595856872384, 654719456835), (49, 78061616401138844306271699904, 654718477905), (50, 78061616401138844306271699904, 654718473810), (52, 78061616401138844306271699904, 654718408275), (56, 78061616401138844306271699904, 654717359700), (112, 78064113495378928202762748736, 654718476645), (224, 156056644467248287632245785024, 654820258320), (448, 157294584505380746402538062720, 654820000545)]),
(76227276901451785491120576, [(7, 78056731112868059458258797504, 654720713505), (11, 78061566816146518249567093696, 654720709665), (13, 78061566816146518249567093696, 654720705585), (14, 78061566816146518249567093696, 654720701490), (19, 78047073873410450571052123072, 654720644385), (21, 78047073873410450571052123072, 654720640305), (22, 78047073873410450571052123072, 654720636210), (25, 78063998834885336854474458048, 654720574785), (26, 78063998834885336854474458048, 654720570690), (28, 78063998834885336854474458048, 654720505155), (35, 78047073873410450571052123072, 654719596065), (37, 78047073873410450571052123072, 654719591985), (38, 78047073873410450571052123072, 654719587890), (41, 78063998834885336854474458048, 654719526465), (42, 78063998834885336854474458048, 654719522370), (44, 78063998834885336854474458048, 654719456835), (49, 78027766477901404313496650688, 654718477905), (50, 78027766477901404313496650688, 654718473810), (52, 78027766477901404313496650688, 654718408275), (56, 78065243178597688194064253632, 654717359700), (112, 78027845720502258951370113856, 654718476645), (448, 157352613239869872307300074368, 654820246305)]),
(76236721634417662220501440, [(3, 78066402514813290748039857088, 654720713505), (5, 78066402514813290748039857088, 654720713265), (6, 78066402514813290748039857088, 654720713010), (7, 78066402519424976766534353856, 654720713505), (9, 78066402514813290748039857088, 654720709185), (10, 78066402514813290748039857088, 654720708930), (11, 78066402519424976766534353856, 654720709665), (12, 78066402514813290748039857088, 654720704835), (13, 78066402519424976766534353856, 654720705585), (14, 78066402519424976766534353856, 654720701490), (15, 78066402528648348872108606400, 652959105825), (17, 78066419043096121529286329280, 654720643665), (18, 78066419043096121529286329280, 654720643410), (19, 78066416686524566112824132544, 654720644385), (20, 78066419043096121529286329280, 654720639315), (21, 78066416686524566112824132544, 654720640305), (22, 78066416686524566112824132544, 654720636210), (23, 78066411973381455211448435648, 652959105825), (24, 78066419043096121529286329280, 654720573780), (25, 78066416686524566112824132544, 654720574785), (26, 78066416686524566112824132544, 654720570690), (27, 78066411973381455211448435648, 652959101985), (28, 78066416686524566112824132544, 654720505155), (29, 78066411973381455211448435648, 652959097905), (30, 78066411973381455211448435648, 652959093810), (33, 78066419043096121529286329280, 654719595105), (34, 78066419043096121529286329280, 654719594850), (35, 78066416686524566112824132544, 654719596065), (36, 78066419043096121529286329280, 654719590755), (37, 78066416686524566112824132544, 654719591985), (38, 78066416686524566112824132544, 654719587890), (39, 78066411973381455211448435648, 652958122785), (40, 78066419043096121529286329280, 654719525220), (41, 78066416686524566112824132544, 654719526465), (42, 78066416686524566112824132544, 654719522370), (43, 78066411973381455211448435648, 652958118945), (44, 78066416686524566112824132544, 654719456835), (45, 78066411973381455211448435648, 652958114865), (46, 78066411973381455211448435648, 652958110770), (48, 78066455641580478957112591168, 654718476645), (49, 78066452104417302823238960064, 654718477905), (50, 78066452104417302823238960064, 654718473810), (51, 78066445030090950486906569664, 652959105825), (52, 78066452104417302823238960064, 654718408275), (53, 78066445030090950486906569664, 652959105585), (54, 78066445030090950486906569664, 652959105330), (56, 78066452104417302823238960064, 654717359700), (57, 78066445030090950486906569664, 652959101505), (58, 78066445030090950486906569664, 652959101250), (60, 78066445030090950486906569664, 652959097155), (80, 156132807089031914449605099712, 654804529680), (96, 156132807089031914449605099712, 654820258320), (112, 78066531347018157461112423232, 654718476645), (192, 157352613239869872307300074368, 590395491105), (320, 157352613239869872307300074368, 654820000545), (384, 157371937163517915633002873728, 654720713505), (448, 157371956052983987849072083840, 654820000545)]),
(37513334489355449694355904, [(7, 38413654524666520923785855936, 654720713505), (11, 38413654524666520923785855936, 654720709665), (13, 38413654524666520923785855936, 654720705585), (14, 38413654524666520923785855936, 654720701490), (19, 38413654524666520923785855936, 654720644385), (21, 38413654524666520923785855936, 654720640305), (22, 38413654524666520923785855936, 654720636210), (25, 38413654524666520923785855936, 654720574785), (26, 38413654524666520923785855936, 654720570690), (28, 38413654524666520923785855936, 654720505155), (35, 73109858605180564640961070016, 654719596065), (37, 73109858605180564640961070016, 654719591985), (38, 73109858605180564640961070016, 654719587890), (41, 73109858605180564640961070016, 654719526465), (42, 73109858605180564640961070016, 654719522370), (44, 73109858605180564640961070016, 654719456835), (49, 73109858605180564640961070016, 654718477905), (50, 73109858605180564640961070016, 654718473810), (52, 73109858605180564640961070016, 654718408275), (56, 73109858605180564640961070016, 654717359700), (224, 78066458000457877382721569600, 582342685200), (352, 78066458000457877382721569600, 650793726480), (416, 78066458000457877382721569600, 654820258320), (448, 78066459179896576595526026112, 654815085345)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_00_ok : Part9_00.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_05 : List (ℕ × List Witness) := [
(56856147891138417664655808, [(7, 58220695153808503124521845696, 654720713505), (11, 58220695153808503124521845696, 654720709665), (13, 58220695153808503124521845696, 654720705585), (14, 58220695153808503124521845696, 654720701490), (19, 38413687581376016199243989952, 582243071265), (21, 38413687581376016199243989952, 582243067185), (22, 38413687581376016199243989952, 582243063090), (25, 38413687581376016199243989952, 582243001665), (26, 38413687581376016199243989952, 582242997570), (28, 38413687581376016199243989952, 582242932035), (35, 38447537504613456192019039168, 654719596065), (37, 38447537504613456192019039168, 654719591985), (38, 38447537504613456192019039168, 654719587890), (41, 38447537504613456192019039168, 654719526465), (42, 38447537504613456192019039168, 654719522370), (44, 38447537504613456192019039168, 654719456835), (49, 75585738683751325191295665088, 654718477905), (50, 75585738683751325191295665088, 654718473810), (52, 75585738683751325191295665088, 654718408275), (56, 75585738683751325191295665088, 654717359700), (224, 156132807089031914449605099712, 582242021910), (448, 117680541026748094998700229504, 654820000545)]),
(76198961005253959436665280, [(3, 78027735777763464454366757824, 654720713505), (5, 78027735777763464454366757824, 654720713265), (6, 78027735777763464454366757824, 654720713010), (7, 78027735782375150472861254592, 654720713505), (9, 78027735777763464454366757824, 654720709185), (10, 78027735777763464454366757824, 654720708930), (11, 78027735782375150472861254592, 654720709665), (12, 78027735777763464454366757824, 654720704835), (13, 78027735782375150472861254592, 654720705585), (14, 78027735782375150472861254592, 654720701490), (15, 78027735791598522578435507136, 654720713505), (17, 78027735777763464454366757824, 654720643665), (18, 78027735777763464454366757824, 654720643410), (19, 78027735782375150472861254592, 654720644385), (20, 78027735777763464454366757824, 654720639315), (21, 78027735782375150472861254592, 654720640305), (22, 78027735782375150472861254592, 654720636210), (23, 78027735791598522578435507136, 654720652065), (24, 78027735777763464454366757824, 654720573780), (25, 78027735782375150472861254592, 654720574785), (26, 78027735782375150472861254592, 654720570690), (27, 78027735791598522578435507136, 654720586785), (28, 78027735782375150472861254592, 654720505155), (29, 78027735791598522578435507136, 654720521265), (30, 78027735791598522578435507136, 654720455730), (33, 78064038970532870416174220224, 654719595105), (34, 78064038970532870416174220224, 654719594850), (35, 78061618762322085741094437824, 654719596065), (36, 78064038970532870416174220224, 654719590755), (37, 78061618762322085741094437824, 654719591985), (38, 78061618762322085741094437824, 654719587890), (39, 78056778345900516048410444736, 654719607585), (40, 78064038970532870416174220224, 654719525220), (41, 78061618762322085741094437824, 654719526465), (42, 78061618762322085741094437824, 654719522370), (43, 78056778345900516048410444736, 654719542305), (44, 78061618762322085741094437824, 654719456835), (45, 78056778345900516048410444736, 654719476785), (46, 78056778345900516048410444736, 654719411250), (48, 78064038970532870416174220224, 654718476645), (49, 78061618762322085741094437824, 654718477905), (50, 78061618762322085741094437824, 654718473810), (51, 78056778345900516048410444736, 654718493985), (52, 78061618762322085741094437824, 654718408275), (53, 78056778345900516048410444736, 654718428465), (54, 78056778345900516048410444736, 654718362930), (56, 78061618762322085741094437824, 654717359700), (57, 78056778345900516048410444736, 654717379905), (58, 78056778345900516048410444736, 654717314370), (60, 78056778345900516048410444736, 654716265795), (96, 156056681065732645060072046912, 650793726480), (160, 156056681065732645060072046912, 654820258320), (192, 117680541026748094998700229504, 654815085345), (224, 156056682246324265777483350464, 654820258320), (320, 157294584505380746402538062720, 650788553505), (384, 157294584505380746402538062720, 654815085345), (448, 157294622284456724547775628160, 654815085345)]),
(66546444058242580329464256, [(7, 68143558281493890691882746816, 654720713505), (11, 58220728210517998399979979712, 582243136545), (13, 58220728210517998399979979712, 582243132465), (14, 58220728210517998399979979712, 582243128370), (19, 58220728210517998399979979712, 650694112545), (21, 58220728210517998399979979712, 650694108465), (22, 58220728210517998399979979712, 650694104370), (25, 38449955356252685450636624832, 521845024065), (26, 38449955356252685450636624832, 521845019970), (28, 38449955356252685450636624832, 521844954435), (35, 58220728210517998399979979712, 654719596065), (37, 58220728210517998399979979712, 654719591985), (38, 58220728210517998399979979712, 654719587890), (41, 38449955356252685450636624832, 590295017025), (42, 38449955356252685450636624832, 590295012930), (44, 38449955356252685450636624832, 590294947395), (49, 38449955356252685450636624832, 654718477905), (50, 38449955356252685450636624832, 654718473810), (52, 38449955356252685450636624832, 654718408275), (56, 76826096574675934724812898752, 654717359700), (448, 137526267576977420136227931008, 654820246305)]),
(76217850615159888605020608, [(3, 78047078591165247422337057728, 654720713505), (5, 78047078591165247422337057728, 654720713265), (6, 78047078591165247422337057728, 654720713010), (7, 78047078595776933440831554496, 654720713505), (9, 78047078591165247422337057728, 654720709185), (10, 78047078591165247422337057728, 654720708930), (11, 78047078595776933440831554496, 654720709665), (12, 78047078591165247422337057728, 654720704835), (13, 78047078595776933440831554496, 654720705585), (14, 78047078595776933440831554496, 654720701490), (15, 78047078605000305546405807040, 654720713505), (17, 78027771195656201164781585344, 650694111825), (18, 78027771195656201164781585344, 650694111570), (19, 78027768839084645748319388608, 650694112545), (20, 78027771195656201164781585344, 650694107475), (21, 78027768839084645748319388608, 650694108465), (22, 78027768839084645748319388608, 650694104370), (23, 78027764125941534846943691712, 650694120225), (24, 78027771195656201164781585344, 650694041940), (25, 78027768839084645748319388608, 650694042945), (26, 78027768839084645748319388608, 650694038850), (27, 78027764125941534846943691712, 650694054945), (28, 78027768839084645748319388608, 650693973315), (29, 78027764125941534846943691712, 650693989425), (30, 78027764125941534846943691712, 650693923890), (33, 78027771195656201164781585344, 654719595105), (34, 78027771195656201164781585344, 654719594850), (35, 78027768839084645748319388608, 654719596065), (36, 78027771195656201164781585344, 654719590755), (37, 78027768839084645748319388608, 654719591985), (38, 78027768839084645748319388608, 654719587890), (39, 78027764125941534846943691712, 654719607585), (40, 78027771195656201164781585344, 654719525220), (41, 78027768839084645748319388608, 654719526465), (42, 78027768839084645748319388608, 654719522370), (43, 78027764125941534846943691712, 654719542305), (44, 78027768839084645748319388608, 654719456835), (45, 78027764125941534846943691712, 654719476785), (46, 78027764125941534846943691712, 654719411250), (48, 78065247896352485045349188288, 654718476645), (49, 78064036613961314999712023488, 654718477905), (50, 78064036613961314999712023488, 654718473810), (51, 78061614049178974839718740928, 654718493985), (52, 78064036613961314999712023488, 654718408275), (53, 78061614049178974839718740928, 654718428465), (54, 78061614049178974839718740928, 654718362930), (56, 78064036613961314999712023488, 654717359700), (57, 78061614049178974839718740928, 654717379905), (58, 78061614049178974839718740928, 654717314370), (60, 78061614049178974839718740928, 654716265795), (96, 156056644467248287632245785024, 521844044310), (144, 156056644467248287632245785024, 590296134165), (192, 137526267576977420136227931008, 590390575905), (320, 157352613239869872307300074368, 650693198625), (384, 157352613239869872307300074368, 654720713505), (448, 157333308205544067484567339904, 654820000545)]),
(76236740081232104674230720, [(1, 78066421401973519954895307712, 654720713505), (2, 78066421401973519954895307712, 654720713490), (3, 78066421404279362964109067200, 654720713505), (4, 78066421401973519954895307712, 654720713235), (5, 78066421404279362964109067200, 654720713265), (6, 78066421404279362964109067200, 654720713010), (7, 78066421408891048982603563968, 654720713505), (8, 78066421401973519954895307712, 654720709140), (9, 78066421404279362964109067200, 654720709185), (10, 78066421404279362964109067200, 654720708930), (11, 78066421408891048982603563968, 654720709665), (12, 78066421404279362964109067200, 654720704835), (13, 78066421408891048982603563968, 654720705585), (14, 78066421408891048982603563968, 654720701490), (15, 78066421418114421088177816512, 654720713505), (16, 78066421401973519954895307712, 654720643605), (17, 78066421404279362964109067200, 654720643665), (18, 78066421404279362964109067200, 654720643410), (19, 78066421408891048982603563968, 654720644385), (20, 78066421404279362964109067200, 654720639315), (21, 78066421408891048982603563968, 654720640305), (22, 78066421408891048982603563968, 654720636210), (23, 78066421418114421088177816512, 654720652065), (24, 78066421404279362964109067200, 654720573780), (25, 78066421408891048982603563968, 654720574785), (26, 78066421408891048982603563968, 654720570690), (27, 78066421418114421088177816512, 654720586785), (28, 78066421408891048982603563968, 654720505155), (29, 78066421418114421088177816512, 654720521265), (30, 78066421418114421088177816512, 654720455730), (32, 78066458000457877382721569600, 654719595030), (33, 78066456822172099674523894720, 654719595105), (34, 78066456822172099674523894720, 654719594850), (35, 78066454465600544258061697984, 654719596065), (36, 78066456822172099674523894720, 654719590755), (37, 78066454465600544258061697984, 654719591985), (38, 78066454465600544258061697984, 654719587890), (39, 78066449752457433356686001088, 654719607585), (40, 78066456822172099674523894720, 654719525220), (41, 78066454465600544258061697984, 654719526465), (42, 78066454465600544258061697984, 654719522370), (43, 78066449752457433356686001088, 654719542305), (44, 78066454465600544258061697984, 654719456835), (45, 78066449752457433356686001088, 654719476785), (46, 78066449752457433356686001088, 654719411250), (48, 78066456822172099674523894720, 654718476645), (49, 78066454465600544258061697984, 654718477905), (50, 78066454465600544258061697984, 654718473810), (51, 78066449752457433356686001088, 654718493985), (52, 78066454465600544258061697984, 654718408275), (53, 78066449752457433356686001088, 654718428465), (54, 78066449752457433356686001088, 654718362930), (56, 78066454465600544258061697984, 654717359700), (57, 78066449752457433356686001088, 654717379905), (58, 78066449752457433356686001088, 654717314370), (60, 78066449752457433356686001088, 654716265795), (64, 117680541026748094998700229504, 521845162785), (96, 156056682246324265777483350464, 521844044310), (128, 157294584505380746402538062720, 590296204065), (192, 157333308205544067484567339904, 590390575905), (256, 157294584505380746402538062720, 654720713505), (320, 157333308205544067484567339904, 654815085345), (384, 157371956052983987849072083840, 654720713505), (448, 157371993832059965994309649280, 654815085345)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_05_ok : Part9_05.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_10 : List (ℕ × List Witness) := [
(76236777046777846131261888, [(0, 78066459179896576595526026112, 654720713505), (1, 78066459181049498100132873152, 654720713505), (2, 78066459181049498100132873152, 654720713490), (3, 78066459183355341109346632640, 654720713505), (4, 78066459181049498100132873152, 654720713235), (5, 78066459183355341109346632640, 654720713265), (6, 78066459183355341109346632640, 654720713010), (7, 78066459187967027127841129408, 654720713505), (8, 78066459181049498100132873152, 654720709140), (9, 78066459183355341109346632640, 654720709185), (10, 78066459183355341109346632640, 654720708930), (11, 78066459187967027127841129408, 654720709665), (12, 78066459183355341109346632640, 654720704835), (13, 78066459187967027127841129408, 654720705585), (14, 78066459187967027127841129408, 654720701490), (16, 78066459181049498100132873152, 654720643605), (17, 78066459183355341109346632640, 654720643665), (18, 78066459183355341109346632640, 654720643410), (19, 78066459187967027127841129408, 654720644385), (20, 78066459183355341109346632640, 654720639315), (21, 78066459187967027127841129408, 654720640305), (22, 78066459187967027127841129408, 654720636210), (24, 78066459183355341109346632640, 654720573780), (25, 78066459187967027127841129408, 654720574785), (26, 78066459187967027127841129408, 654720570690), (28, 78066459187967027127841129408, 654720505155), (32, 78066459181049498100132873152, 654719595030), (33, 78066459183355341109346632640, 654719595105), (34, 78066459183355341109346632640, 654719594850), (35, 78066459187967027127841129408, 654719596065), (36, 78066459183355341109346632640, 654719590755), (37, 78066459187967027127841129408, 654719591985), (38, 78066459187967027127841129408, 654719587890), (40, 78066459183355341109346632640, 654719525220), (41, 78066459187967027127841129408, 654719526465), (42, 78066459187967027127841129408, 654719522370), (44, 78066459187967027127841129408, 654719456835), (48, 78066459183355341109346632640, 654718476645), (49, 78066459187967027127841129408, 654718477905), (50, 78066459187967027127841129408, 654718473810), (52, 78066459187967027127841129408, 654718408275), (56, 78066459187967027127841129408, 654717359700), (64, 157294622284456724547775628160, 521845162785), (128, 157294622284456724547775628160, 590296204065), (192, 157371993832059965994309649280, 582243140385), (256, 157294622284456724547775628160, 654720713505), (320, 157371993832059965994309649280, 650694181665), (384, 157371993832059965994309649280, 654720713505), (448, 157372069537497644498309481344, 654720713505)]),
(37513316043666907147469280, [(7, 38394292822089710865665197024, 82213996440), (11, 38394292822089710865665197024, 86492186520), (13, 38394292822089710865665197024, 86743844760), (14, 38413635643272025208590893984, 654720713505), (19, 614655986170133835802871235040, 109639517010), (21, 614655986170133835802871235040, 109639516755), (22, 38413645088005131547930723232, 654720652065), (25, 614655986170133835802871235040, 109639512660), (26, 38413645088005131547930723232, 654720586785), (28, 38413645088005131547930723232, 654720521265), (38, 76827290152805465190193627232, 654715470630), (42, 76827290152805465190193627232, 654715466790), (44, 76827290152805465190193627232, 654715462710), (50, 76827304319905054536483405920, 654715401510), (52, 76827304319905054536483405920, 654715397430), (56, 76827304319905054536483405920, 654715331910), (112, 76827272439175493959942078688, 654820258320), (224, 78027771195656201164781585344, 582342685185), (352, 78027771195656201164781585344, 650793726465), (416, 78066419043096121529286329280, 654820258305), (448, 78066421401973519954895307712, 654820000545)]),
(74990016739950787715072224, [(7, 76789776853624823881799762400, 654720713505), (11, 76789776853624823881799762400, 654720709665), (13, 76789776853624823881799762400, 654720705585), (14, 38451112343968309089158496928, 590296204065), (19, 76789791020724413228089541088, 654720644385), (21, 76789791020724413228089541088, 654720640305), (22, 38451121788701415428498326176, 590296142625), (25, 76789791020724413228089541088, 654720574785), (26, 38451121788701415428498326176, 590296077345), (28, 38451121788701415428498326176, 590296011825), (38, 38451148934382215916017353312, 654715470630), (42, 38451148934382215916017353312, 654715466790), (44, 38451148934382215916017353312, 654715462710), (50, 38451163101481805262307132000, 654715401510), (52, 38451163101481805262307132000, 654715397430), (56, 38451163101481805262307132000, 654715331910), (112, 76902226135139506148126425312, 590395748880), (224, 78027845720502258951370113856, 582342685185), (448, 156056644467248287632245785024, 654820000545)]),
(75026615224308215541334112, [(7, 76827253554321107762367365344, 654720713505), (11, 76827253554321107762367365344, 654720709665), (13, 76827253554321107762367365344, 654720705585), (14, 76827253562391558363334770848, 654720713505), (19, 76827267721420697108657144032, 654720644385), (21, 76827267721420697108657144032, 654720640305), (22, 76827263007124664702674600096, 654720652065), (25, 76827267721420697108657144032, 654720574785), (26, 76827263007124664702674600096, 654720586785), (28, 76827263007124664702674600096, 654720521265), (38, 38413672233685932035449750368, 654715470630), (42, 38413672233685932035449750368, 654715466790), (44, 38413672233685932035449750368, 654715462710), (50, 38413686400785521381739529056, 654715401510), (52, 38413686400785521381739529056, 654715397430), (56, 38413686400785521381739529056, 654715331910), (112, 153542078764468597481825305056, 521839850070), (385, 78066493567942179315874857792, 654736372230), (448, 156132807089031914449605099712, 654820000545)]),
(37513333337559844994351520, [(7, 38413653344076026106281395040, 654720713505), (11, 38413653344076026106281395040, 654720709665), (13, 38413653344076026106281395040, 654720705585), (14, 38413653352146476707248800544, 654720713505), (19, 38413653344076026106281395040, 654720644385), (21, 38413653344076026106281395040, 654720640305), (22, 38413653352146476707248800544, 654720652065), (25, 38413653344076026106281395040, 654720574785), (26, 38413653352146476707248800544, 654720586785), (28, 38413653352146476707248800544, 654720521265), (38, 76827271263195559261025271904, 654715470630), (42, 76827271263195559261025271904, 654715466790), (44, 76827271263195559261025271904, 654715462710), (50, 76827271263195559261025271904, 654715401510), (52, 76827271263195559261025271904, 654715397430), (56, 76827271263195559261025271904, 654715331910), (224, 78065247896352485045349188288, 582342685185), (352, 78065247896352485045349188288, 650793726465), (416, 78066455641580478957112591168, 654820258305), (448, 78066458000457877382721569600, 654815085345)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_10_ok : Part9_10.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_15 : List (ℕ × List Witness) := [
(74990034033843725561954464, [(7, 38451130044772309986848997984, 590296204065), (11, 38451130044772309986848997984, 590296200225), (13, 38451130044772309986848997984, 590296196145), (14, 76789794570569725981425074464, 654720713505), (19, 38451130044772309986848997984, 590296134945), (21, 38451130044772309986848997984, 590296130865), (22, 76789794570569725981425074464, 654720652065), (25, 38451130044772309986848997984, 590296065345), (26, 76789794570569725981425074464, 654720586785), (28, 76789794570569725981425074464, 654720521265), (38, 38451130044772309986848997984, 654715470630), (42, 38451130044772309986848997984, 654715466790), (44, 38451130044772309986848997984, 654715462710), (50, 38451130044772309986848997984, 654715401510), (52, 38451130044772309986848997984, 654715397430), (56, 38451130044772309986848997984, 654715331910), (224, 78064113495378928202762748736, 582342685200), (321, 78064113495378928202762748736, 650709840480), (448, 156056681065732645060072046912, 654815085345)]),
(37513334490481349601198560, [(3, 614655986172437427012271276512, 109639521330), (5, 614655986172437427012271276512, 109639521315), (6, 38413654523514725319085851552, 654720713505), (7, 614655986172439678812084994528, 109639521330), (9, 614655986172437427012271276512, 109639521060), (10, 38413654523514725319085851552, 654720709665), (11, 614655986172439678812084994528, 109639521090), (12, 38413654523514725319085851552, 654720705585), (13, 614655986172439678812084994528, 109639520835), (14, 38413654532738097424660104096, 654720713505), (15, 38394292831317586570900374496, 86743845255), (17, 614655986172437427012271276512, 109639516965), (18, 38413654523514725319085851552, 654720644385), (19, 614655986172439678812084994528, 109639517010), (20, 38413654523514725319085851552, 654720640305), (21, 614655986172439678812084994528, 109639516755), (22, 38413654532738097424660104096, 654720652065), (23, 38394292831317586570900374496, 91037763975), (24, 38413654523514725319085851552, 654720574785), (25, 614655986172439678812084994528, 109639512660), (26, 38413654532738097424660104096, 654720586785), (27, 38394292831317586570900374496, 91305150855), (28, 38413654532738097424660104096, 654720521265), (29, 38394292831317586570900374496, 91320879495), (30, 38413654551184911867113833376, 654720713505), (34, 76827309037659851387768340576, 654817182480), (36, 76827309037659851387768340576, 654818230800), (38, 76827309042271537406262837344, 654715470630), (40, 76827309037659851387768340576, 654819275280), (42, 76827309042271537406262837344, 654715466790), (44, 76827309042271537406262837344, 654715462710), (46, 76827309051494909511837089888, 654715470630), (48, 76827309037659851387768340576, 654820258320), (50, 76827309042271537406262837344, 654715401510), (52, 76827309042271537406262837344, 654715397430), (54, 76827309051494909511837089888, 654715409190), (56, 76827309042271537406262837344, 654715331910), (58, 76827309051494909511837089888, 654715343910), (60, 76827309051494909511837089888, 654715278390), (96, 78064038970532870416174220224, 521944707585), (160, 78064038970532870416174220224, 590395748865), (192, 78066421401973519954895307712, 582337512225), (224, 78066456822172099674523894720, 582342685185), (288, 78064038970532870416174220224, 654820258305), (320, 78066421401973519954895307712, 650788553505), (352, 78066456822172099674523894720, 650793726465), (384, 78066421401973519954895307712, 654815085345), (416, 78066456822172099674523894720, 654820258305), (448, 78066459181049498100132873152, 654815085345), (480, 78066459183355341109346632640, 654820258305)]),
(74990035186765230168801504, [(3, 76789795738479210079374475744, 654720713505), (5, 76789795738479210079374475744, 654720713265), (6, 76789795741937974593262125472, 654720713505), (7, 76789795743090896097868972512, 654720713505), (9, 76789795738479210079374475744, 654720709185), (10, 76789795741937974593262125472, 654720709665), (11, 76789795743090896097868972512, 654720709665), (12, 76789795741937974593262125472, 654720705585), (13, 76789795743090896097868972512, 654720705585), (14, 76789795751161346698836378016, 654720713505), (15, 76789795752314268203443225056, 654720713505), (17, 76789795738479210079374475744, 654720643665), (18, 76789795741937974593262125472, 654720644385), (19, 76789795743090896097868972512, 654720644385), (20, 76789795741937974593262125472, 654720640305), (21, 76789795743090896097868972512, 654720640305), (22, 76789795751161346698836378016, 654720652065), (23, 76789795752314268203443225056, 654720652065), (24, 76789795741937974593262125472, 654720574785), (25, 76789795743090896097868972512, 654720574785), (26, 76789795751161346698836378016, 654720586785), (27, 76789795752314268203443225056, 654720586785), (28, 76789795751161346698836378016, 654720521265), (29, 76789795752314268203443225056, 654720521265), (30, 76789795769608161141290107296, 654720713505), (34, 76827272439175493959942078688, 582237897510), (36, 76827272439175493959942078688, 582237897270), (38, 76827272443787179978436575456, 582237897510), (40, 76827272439175493959942078688, 582237893190), (42, 76827272443787179978436575456, 582237893670), (44, 76827272443787179978436575456, 582237889590), (46, 76827272453010552084010828000, 582237897510), (48, 76827272439175493959942078688, 582237827670), (50, 76827272443787179978436575456, 582237828390), (52, 76827272443787179978436575456, 582237824310), (54, 76827272453010552084010828000, 582237836070), (56, 76827272443787179978436575456, 582237758790), (58, 76827272453010552084010828000, 582237770790), (60, 76827272453010552084010828000, 582237705270), (96, 78064113495378928202762748736, 517918175745), (160, 78064113495378928202762748736, 582342685185), (192, 156132807089031914449605099712, 582253626150), (224, 78066531347018157461112423232, 582342685185), (257, 78140276117162555020122063424, 654736372230), (320, 156056644467248287632245785024, 650788553505), (384, 156056644467248287632245785024, 654815085345), (448, 156056682246324265777483350464, 654815085345)]),
(37513306822546601386934752, [(7, 38413635630592140388942709728, 142627702680), (11, 38413630912837343537657775072, 652959105825), (13, 38394306989189300211954975712, 82214023320), (14, 38394306989189300211954975712, 150665064600), (19, 38413630912837343537657775072, 652959044385), (21, 38394306989189300211954975712, 82229751960), (22, 38394306989189300211954975712, 150680793240), (25, 614655986168980915397776015792, 109529420850), (26, 614655986168980915397776015792, 178248897585), (28, 38413626214682282564915200928, 654720713505), (44, 38413626233201013863918502816, 654720713505), (52, 38413626233201013863918502816, 654720652065), (56, 38413640400300603210208281504, 654720586785), (88, 38413688767735622208263586592, 654814945620), (104, 76827253554321107762367365344, 654819275280), (112, 76827253554321107762367365344, 654820258320), (224, 78061566816146518249567093696, 590395748385), (352, 78061566816146518249567093696, 654820257825), (416, 78066397797058493896754922432, 654820257825), (448, 78066402514813290748039857088, 654820246305)]),
(37513313740075697747427808, [(7, 38394306989189300211954975712, 82213996440), (11, 38394306989189300211954975712, 86492186520), (13, 614655986162066764001169605008, 109529420850), (14, 38413634461529734786386396000, 652959105825), (19, 614655986168980915397776015792, 109639517010), (21, 614655986166678450088249360784, 109529420850), (22, 38413643906262841125726225248, 652959105825), (25, 614655986166678450088249360784, 109529420610), (26, 38413643906262841125726225248, 652959101985), (28, 38413633298232007006821843872, 654720713505), (44, 38413626233201013863918502816, 654815076675), (52, 38413642761483844645164975008, 654720652065), (56, 38413642761483844645164975008, 654720586785), (82, 38413688759665171607296181088, 654815015250), (112, 76827267721420697108657144032, 654820258320), (224, 78063998834885336854474458048, 590395748865), (352, 78063998834885336854474458048, 654820258305), (416, 78066414325341324678001394624, 654820257825), (448, 78066419043096121529286329280, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_15_ok : Part9_15.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_20 : List (ℕ × List Witness) := [
(37494426579846490891977184, [(7, 38394292822089710865665197024, 654720713505), (11, 38394292822089710865665197024, 654720709665), (13, 38394292829007239962025690080, 654720713505), (14, 38394292829007239962025690080, 654720713490), (19, 614655986162066764001169605008, 627404269680), (21, 38394309357290070743272162272, 82214029065), (22, 38394309357290070743272162272, 150665070345), (25, 38394309357290070743272162272, 86492219145), (26, 38394309357290070743272162272, 154943260425), (28, 38394292846301132899872572320, 654720713505), (44, 38394292864819864198875874208, 654720713505), (52, 38403973716110168771712156576, 654720652065), (56, 38403973716110168771712156576, 654720586785), (112, 38451130044772309986848997984, 521944707600), (176, 38451130044772309986848997984, 590395748880), (208, 76789795741937974593262125472, 654820258320), (224, 38413687581376016199243989952, 582342684705), (352, 78027731060008667603081823168, 650793725985), (416, 78027731060008667603081823168, 654820257825), (448, 78027735777763464454366757824, 654820000545)]),
(37503871312952830231806432, [(7, 38403964228646909099161650144, 654720713505), (11, 38394306989189300211954975712, 650694177825), (13, 38394302273740346301365519328, 650694181665), (14, 38394302273740346301365519328, 650694181650), (19, 38394306989189300211954975712, 654720644385), (21, 38394302273740346301365519328, 654720652065), (22, 38394302273740346301365519328, 654720652050), (25, 38408809383576003326170268640, 654720586785), (26, 38408809383576003326170268640, 654720586770), (28, 38403964252858331133369025440, 654720713505), (44, 38394302309552970538215703456, 650694181665), (52, 38394302309552970538215703456, 654720652065), (56, 38408809419388627563020452768, 654720586785), (112, 38451148934382215916017353312, 521944707600), (168, 38451148934382215916017353312, 590394765840), (224, 58220728210517998399979979712, 582342684705), (352, 78047073873410450571052123072, 650792742945), (416, 78047073873410450571052123072, 654820257825), (448, 78047078591165247422337057728, 654820246305)]),
(37513316045918706961187296, [(3, 38413635630592140388942709728, 654720713505), (5, 38403964228646909099161650144, 82213627800), (6, 38403964228646909099161650144, 150664669080), (7, 38413635635203826407437206496, 654720713505), (9, 38403964228646909099161650144, 86491817880), (10, 38403964228646909099161650144, 154942859160), (11, 38413635635203826407437206496, 654720709665), (12, 38413635640968433999190852512, 654720713505), (13, 38403964237870281204735902688, 78439122840), (14, 38403964237870281204735902688, 142863632280), (15, 38413635644427198513011459040, 652959105825), (17, 614655986170132711002476020176, 109639517010), (18, 614655986170132711002476020176, 178358993745), (19, 38413649802303415753726985184, 654720644385), (20, 38413645085701540338530681760, 654720652065), (21, 38394302271439006891745706976, 82229725080), (22, 38394302271439006891745706976, 150680766360), (23, 38413645089160304852351288288, 652959105825), (24, 38413645085701540338530681760, 654720586785), (25, 38394302271439006891745706976, 86523643800), (26, 38394302271439006891745706976, 154974685080), (27, 38413645089160304852351288288, 652959101985), (28, 38413635659415248441644581792, 654720713505), (29, 38394292845152714994859607008, 86743871640), (30, 38394292845152714994859607008, 155446571160), (36, 76827290152805465190193627232, 654818230800), (40, 76827290152805465190193627232, 654819275280), (44, 38413635677933979740647883680, 654720713505), (48, 76827271263195559261025271904, 654820258320), (52, 38413645122667086079987712928, 654720652065), (56, 38413645122667086079987712928, 654720586785), (60, 38413635696380794183101612960, 654720713505), (80, 76789795741937974593262125472, 521939464725), (96, 38447537504613456192019039168, 521944707105), (112, 76827272443787179978436575456, 654820258320), (160, 78061580983246107595856872384, 590395748385), (192, 78047078591165247422337057728, 590395491105), (224, 78027768839084645748319388608, 582342684705), (288, 78061580983246107595856872384, 654820257825), (320, 78047078591165247422337057728, 654820000545), (352, 78027768839084645748319388608, 650793725985), (384, 78066402514813290748039857088, 654815085345), (416, 78066416686524566112824132544, 654820257825), (448, 78066421404279362964109067200, 654820000545), (480, 78066421408891048982603563968, 654820257825)]),
(37513331033968635594310048, [(7, 38413626214682282564915200928, 652959105825), (11, 38413626214682282564915200928, 652959101985), (13, 38413633298232007006821843872, 652959105825), (14, 38413633298232007006821843872, 652959105810), (19, 38413626214682282564915200928, 652959036705), (21, 38413633298232007006821843872, 652959044385), (22, 38413633298232007006821843872, 652959044370), (25, 38413633298232007006821843872, 652958979105), (26, 38413633298232007006821843872, 652958979090), (28, 38413651007106458505479750432, 652959105825), (44, 38413640400300603210208281504, 654815076675), (52, 38413640400300603210208281504, 654815011155), (56, 38413640400300603210208281504, 654814945620), (67, 153654506799947903915568234720, 654749025120), (224, 78065243178597688194064253632, 590395748880), (352, 78065243178597688194064253632, 654820258320), (416, 78066450923825682105827656512, 654820257825), (448, 78066455641580478957112591168, 654815085345)]),
(37494442720817924131946976, [(7, 38394309350372541646911669216, 654720713505), (11, 38394309350372541646911669216, 654720709665), (13, 38394309357290070743272162272, 654720713505), (14, 38412426716301740874622993120, 650694181650), (19, 38411231950664186495377310688, 650694112545), (21, 38403980763847268976768615392, 654720652065), (22, 38412436161034847213962822368, 650694120210), (25, 38403980763847268976768615392, 654720586785), (26, 38412436161034847213962822368, 650694054930), (28, 38411217807776019183294907296, 650694181665), (44, 38394302309552970538215703456, 654815076675), (52, 38411227271027856821638038432, 650694120225), (56, 38411227271027856821638038432, 650694054945), (176, 38451163101481805262307132000, 590395748880), (224, 38449955356252685450636624832, 582342684705), (352, 78063998834885336854474458048, 650793725985), (416, 78027766477901404313496650688, 654820257825), (448, 78027771195656201164781585344, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_20_ok : Part9_20.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_25 : List (ℕ × List Witness) := [
(37510971003648705378419168, [(7, 38411234311847427930334004192, 654720713505), (11, 38411234311847427930334004192, 654720709665), (13, 38411234318764957026694497248, 654720713505), (14, 38412444425176192373280899680, 654720713490), (19, 38411234311847427930334004192, 654720644385), (21, 38411234318764957026694497248, 654720652065), (22, 38412444425176192373280899680, 654720652050), (25, 38411234318764957026694497248, 654720586785), (26, 38412444425176192373280899680, 654720586770), (28, 38411234336058849964541379488, 654720713505), (44, 38403973716110168771712156576, 654815076675), (52, 38403973716110168771712156576, 654815011155), (56, 38403973716110168771712156576, 654814945620), (194, 76827272439175493959942078688, 582337512210), (224, 75585738683751325191295665088, 654820258305), (352, 78061616401138844306271699904, 650793726465), (416, 78061616401138844306271699904, 654820258305), (448, 78064038970532870416174220224, 654815085345)]),
(37512151595269422789853536, [(7, 38412443237667042559508972256, 654720713505), (11, 38412443237667042559508972256, 654720709665), (13, 38412443244584571655869465312, 654720713505), (14, 38412443244584571655869465312, 650694181650), (19, 38412443237667042559508972256, 654720644385), (21, 38412443244584571655869465312, 654720652065), (22, 38412443244584571655869465312, 650694120210), (25, 38412443244584571655869465312, 654720586785), (26, 38412443244584571655869465312, 650694054930), (28, 38412443261878464593716347552, 654720713505), (44, 38408809419388627563020452768, 654815076675), (52, 38408809419388627563020452768, 654815011155), (56, 38408809419388627563020452768, 654814945620), (224, 76826096574675934724812898752, 582342684705), (352, 78065243178597688194064253632, 650793725970), (416, 78065243178597688194064253632, 654820257825), (448, 78065247896352485045349188288, 654815085345)]),
(37513332186890140201157088, [(3, 559003139207946951041063879200, 109641548550), (5, 614655986170132711002476020176, 109645419555), (6, 38413653341772434896881353568, 654720713490), (7, 614655986171286758406989775280, 109639521330), (9, 614655986170132711002476020176, 109645419300), (10, 38413653341772434896881353568, 654720709650), (11, 614655986171286758406989775280, 109639521090), (12, 38413645085701540338530681760, 654815076675), (13, 614655986171290136106743857552, 109639521330), (14, 38413653350995807002455606112, 654720713490), (15, 38394292845152714994859607008, 86743844760), (17, 614655986170132711002476020176, 109645415205), (18, 38413653341772434896881353568, 654720644370), (19, 614655986171286758406989775280, 109639517010), (20, 38413645085701540338530681760, 654815011155), (21, 614655986171290136106743857552, 109639517490), (22, 38413653350995807002455606112, 654720652050), (23, 38394292845152714994859607008, 91037763480), (24, 38413645085701540338530681760, 654814945620), (25, 614655986171290136106743857552, 109639513410), (26, 38413653350995807002455606112, 654720586770), (27, 38394292845152714994859607008, 91305150360), (28, 38413652187698079222891053984, 654720713505), (29, 38408814122087961365954135008, 91320514200), (30, 38413653369442621444909335392, 652959105825), (36, 76827304319905054536483405920, 654818230800), (40, 76827304319905054536483405920, 654819275280), (44, 38413645122667086079987712928, 654815076675), (48, 76827304319905054536483405920, 654820258320), (52, 38413645122667086079987712928, 654815011155), (56, 38413645122667086079987712928, 654814945620), (60, 38413652224663624964348085152, 654720713505), (66, 76789795738479210079374475744, 521939534610), (96, 75585738683751325191295665088, 521944707105), (160, 78061616401138844306271699904, 590395748385), (192, 78027771195656201164781585344, 590390575905), (224, 78064036613961314999712023488, 582342684705), (288, 78061616401138844306271699904, 654820257825), (320, 78027771195656201164781585344, 654815085345), (352, 78064036613961314999712023488, 650793725985), (384, 78066419043096121529286329280, 654815085345), (416, 78066452104417302823238960064, 654820257825), (448, 78066456822172099674523894720, 654815085345), (480, 78066454465600544258061697984, 654820258305)]),
(37513334492733149414916576, [(1, 614655986172437427012271276512, 109645419570), (2, 614655986172437427012271276512, 178364896305), (3, 38413626190475364130368750560, 143146379655), (4, 38413654523514725319085851552, 654815085075), (5, 614655986172438554011689779664, 109639521330), (6, 614655986172438554011689779664, 178358998065), (7, 38413635635208330007098131424, 142627703175), (8, 38413654523514725319085851552, 654815080980), (9, 614655986172438554011689779664, 109639521090), (10, 614655986172438554011689779664, 178358997825), (11, 38413635635208330007098131424, 142895090055), (12, 38413654530434506215260062624, 654720713505), (13, 38403964237874784804396827616, 78439123335), (14, 38403964237874784804396827616, 142863632775), (15, 38413635644431702112672383968, 142863632775), (16, 38413654523514725319085851552, 654815015445), (17, 614655986172438554011689779664, 109639517010), (18, 614655986172438554011689779664, 178358993745), (19, 38413635635208330007098131424, 143146748295), (20, 38413654530434506215260062624, 654720652065), (21, 38403964237874784804396827616, 78706510215), (22, 38403964237874784804396827616, 143131019655), (23, 38413635644431702112672383968, 143131019655), (24, 38413654530434506215260062624, 654720586785), (25, 38403964237874784804396827616, 78722238855), (26, 38403964237874784804396827616, 143146748295), (27, 38413635644431702112672383968, 143146748295), (28, 38413654548881320657713791904, 654720713505), (29, 38403964237883792038011306976, 78722238855), (30, 38403964237883792038011306976, 143146748295), (32, 73109858605180564640961070016, 654820257825), (36, 76827309042271537406262837344, 654818230800), (40, 76827309042271537406262837344, 654819275280), (44, 38413654567400051956717093792, 654720713505), (48, 76827309042271537406262837344, 654820258320), (52, 38413654567400051956717093792, 654720652065), (56, 38413654567400051956717093792, 654720586785), (60, 38413654585846866399170823072, 654720713505), (64, 78027735777763464454366757824, 521939534625), (96, 78061618762322085741094437824, 521944707105), (128, 78027735777763464454366757824, 590390575905), (160, 78061618762322085741094437824, 590395748385), (192, 78066421404279362964109067200, 582337512225), (224, 78066454465600544258061697984, 582342684705), (256, 78027735777763464454366757824, 654815085345), (288, 78061618762322085741094437824, 654820257825), (320, 78066421404279362964109067200, 650788553505), (352, 78066454465600544258061697984, 650793725985), (384, 78066421404279362964109067200, 654815085345), (416, 78066454465600544258061697984, 654820257825), (448, 78066459183355341109346632640, 654815085345), (480, 78066459187967027127841129408, 654820257825)]),
(37513349552699934597611936, [(7, 38413626233201013863918502816, 652959105825), (11, 38413626233201013863918502816, 652959101985), (13, 38413626233201013863918502816, 652943368515), (14, 38413626233201013863918502816, 652943364675), (19, 38413640400300603210208281504, 652959105825), (21, 38413642761483844645164975008, 652959105825), (22, 38413642761483844645164975008, 652959105810), (25, 38413642761483844645164975008, 652959101985), (26, 38413642761483844645164975008, 652959101970), (28, 38413640400300603210208281504, 652943368515), (44, 153654490271665073134321762528, 654516232455), (52, 38413759742736367241516581728, 654453118275), (56, 38413759742736367241516581728, 654453118260), (67, 153654490271665073134321762528, 654749025030), (81, 38413759742736367241516581728, 654720644385), (82, 38413759742736367241516581728, 654720644370), (416, 78066493567942179315874857792, 654568333635), (448, 78066493567942179315874857792, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_25_ok : Part9_25.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_30 : List (ℕ × List Witness) := [
(37494478533442160982131104, [(7, 38394345948856899074737931104, 654720713505), (11, 38394345948856899074737931104, 654720709665), (13, 38394345955774428171098424160, 654720713505), (14, 38394345955774428171098424160, 654720713490), (19, 38408853058692556099542680416, 654720644385), (21, 38448703935911516465355457248, 650694120225), (22, 38448703935911516465355457248, 650694120210), (25, 38448703935911516465355457248, 650694054945), (26, 38448703935911516465355457248, 650694054930), (28, 38394345973068321108945306400, 654720713505), (44, 38394345991587052407948608288, 654720713505), (52, 38404017398144250641445061408, 654720652065), (56, 38404017398144250641445061408, 654720586785), (67, 153542059875004777065569812960, 521845162785), (176, 76789900963463207725092897120, 654820258320), (416, 78027841002747462100085179200, 654820257825), (448, 78027845720502258951370113856, 654820000545)]),
(37511006816272942228603296, [(7, 38411270910331785358160266080, 654720713505), (11, 38411270910331785358160266080, 654720709665), (13, 38448711019461240907262100192, 650694181665), (14, 38412479843068929083695727200, 654720713490), (19, 38411270910331785358160266080, 654720644385), (21, 38448711019461240907262100192, 650694120225), (22, 38412479843068929083695727200, 654720652050), (25, 38448711019461240907262100192, 650694054945), (26, 38412479843068929083695727200, 654720586770), (28, 38411270934543207392367641376, 654720713505), (44, 38411270953061938691370943264, 654720713505), (52, 38411270953061938691370943264, 654720652065), (56, 38411270953061938691370943264, 654720586785), (67, 153542076403287607846816285152, 521845162785), (194, 76902226135139506148126425312, 582337512210), (416, 78027841002747462100085179200, 654565184835), (448, 78064113495378928202762748736, 654815085345)]),
(37513367999514377051341216, [(3, 153654506799947903915568234720, 654749025030), (5, 38413688759665171607296181088, 654720713505), (6, 38413688759665171607296181088, 654720713490), (7, 38413688761971014616509940576, 654720713505), (9, 38413688759665171607296181088, 654720709665), (10, 38413688759665171607296181088, 654720709650), (11, 38413688761971014616509940576, 654720709665), (12, 38413688767735622208263586592, 654720713505), (13, 38413688768888543712870433632, 654720713505), (14, 38413688768888543712870433632, 654720713490), (15, 38413635696380794183101612960, 652959105825), (17, 38413688759665171607296181088, 654720644385), (18, 38413688759665171607296181088, 654720644370), (19, 38413688761971014616509940576, 654720644385), (20, 38413688767735622208263586592, 654720652065), (21, 38413688768888543712870433632, 654720652065), (22, 38413688768888543712870433632, 654720652050), (23, 38413635696380794183101612960, 652959044385), (24, 38413688767735622208263586592, 654720586785), (25, 38413688768888543712870433632, 654720586785), (26, 38413688768888543712870433632, 654720586770), (27, 38413635696380794183101612960, 652958979105), (28, 38413688786182436650717315872, 654720713505), (29, 38413652224663624964348085152, 652959105825), (30, 38413652224663624964348085152, 652959105810), (36, 38413759745039958450916623200, 654563218755), (40, 38413759745039958450916623200, 654563218740), (44, 38413688804701167949720617760, 654720713505), (48, 38413759745039958450916623200, 654563218485), (52, 38413688804701167949720617760, 654720652065), (56, 38413688804701167949720617760, 654720586785), (60, 38413688823147982392174347040, 652959105825), (65, 153542078764468597481825305056, 521939534625), (66, 153542078764468597481825305056, 521939534610), (67, 38526084916718508673763869408, 650694181665), (160, 78027841002747462100085179200, 590138709315), (192, 78027845720502258951370113856, 590390575905), (288, 78027841002747462100085179200, 654563218755), (320, 78027845720502258951370113856, 654815085345), (384, 78066493567942179315874857792, 654815085345), (416, 78066526629263360609827488576, 654820257825), (448, 78066531347018157461112423232, 654815085345)]),
(37547605300630370054865184, [(7, 38448747611028069238727869024, 654720713505), (11, 38448747611028069238727869024, 654720709665), (13, 38448747617945598335088362080, 654720713505), (14, 38448747617945598335088362080, 654720713490), (19, 38448747611028069238727869024, 654720644385), (21, 38448747617945598335088362080, 654720652065), (22, 38448747617945598335088362080, 654720652050), (25, 38448747617945598335088362080, 654720586785), (26, 38448747617945598335088362080, 654720586770), (28, 38448747635239491272935244320, 654720713505), (44, 307047219769180458608876814816, 645374546055), (52, 307047219769180458608876814816, 645641932935), (56, 307047219769180458608876814816, 645657661575), (67, 153542076403287607846816285152, 650722493190), (131, 153542076403287607846816285152, 654749025030), (193, 153542078764468597481825305056, 654733296390), (194, 153542078764468597481825305056, 654749025030), (448, 78140276117162555020122063424, 654815085345)]),
(37494417360977984978649568, [(7, 614655986172437427012271276512, 631918364520), (11, 614655986170133835802871235040, 627388544520), (13, 614655986170133835802871235040, 631666734600), (14, 614655986170133835802871235040, 631918392840), (19, 614655986170132711002476020176, 627389527560), (21, 614655986170132711002476020176, 631667717640), (22, 614655986170132711002476020176, 631919375880), (25, 38411234311847427930334004192, 82214086665), (26, 38411234311847427930334004192, 150665127945), (28, 38411234311847427930334004192, 215089637385), (56, 38411270934543207392367641376, 654563287380), (88, 38411270934543207392367641376, 654814945620), (104, 76807910750430364326169608416, 654819275280), (112, 76770434067027973383448887712, 650290410000), (176, 38451112343968309089158496928, 590144090640), (208, 38451112343968309089158496928, 590395748880), (224, 38442649864382802014757651392, 590395736865), (352, 78008383533751441159934116800, 650793714465), (416, 78027716892909078256792044480, 654568588065), (448, 78027716892909078256792044480, 654820246305)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_30_ok : Part9_30.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_35 : List (ℕ × List Witness) := [
(37508584460567331268428256, [(7, 559003139207946951041063879200, 627392411220), (11, 614655986168980915397776015792, 627388544520), (13, 38411231950664186495377310688, 82214084745), (14, 38411231950664186495377310688, 150665126025), (19, 614655986168980915397776015792, 627389527560), (21, 38411231950664186495377310688, 82229813385), (22, 38411231950664186495377310688, 150680854665), (25, 614655983807797676161976549808, 623362995720), (26, 614655983807797676161976549808, 178248897585), (28, 38412417285408407021513769696, 654720713235), (56, 38394345973068321108945306400, 654563287380), (88, 38394345973068321108945306400, 654814945620), (104, 76817582156987562559666061536, 654819275280), (112, 76817582156987562559666061536, 654820258320), (224, 73104970964949910463699682240, 590395736865), (352, 78008416590460936435392250816, 650793714465), (416, 78061566816146518249567093696, 654568588065), (448, 78061566816146518249567093696, 654820246305)]),
(37513306827050201047859680, [(3, 38413635630592140388942709728, 142627337880), (5, 38413635630592140388942709728, 211078379160), (6, 38413635630592140388942709728, 215104911000), (7, 38413626190475364130368750560, 652959105825), (9, 614655986162066764001169605008, 109645419300), (10, 614655986162066764001169605008, 178364896020), (11, 38413649802303415753726985184, 142612062360), (12, 614655986162066764001169605008, 247084372500), (13, 38413649802303415753726985184, 211063103640), (14, 38413649802303415753726985184, 215089635480), (15, 38413635635208330007098131424, 652959105825), (17, 614655986162066764001169605008, 109645415205), (18, 614655986162066764001169605008, 178364891925), (19, 38413649802303415753726985184, 142627791000), (20, 614655986162066764001169605008, 247084368405), (21, 38413649802303415753726985184, 211078832280), (22, 38413649802303415753726985184, 215105364120), (23, 38413635635208330007098131424, 652959044385), (24, 38413651007106458505479750432, 654814945620), (25, 614655986168980917596799287728, 109529420850), (26, 614655986168980917596799287728, 178248897585), (27, 38413649802307919353387910112, 652959105825), (28, 614655986168980917596799287728, 246968374305), (29, 38413649802307919353387910112, 652959105585), (30, 38413649802307919353387910112, 652959105330), (40, 76827253562391558363334770848, 654567617040), (48, 76827253562391558363334770848, 654568600080), (56, 38413688786182436650717315872, 654563287380), (72, 76827253562391558363334770848, 654819275280), (80, 76827253562391558363334770848, 654820258320), (88, 38413688786182436650717315872, 654814945620), (96, 68153210807808388814884242368, 654820246305), (104, 76827253563544479867941617888, 654819275280), (112, 76827253563544479867941617888, 654820258320), (120, 38413688823147982392174347040, 654814945620), (160, 78056731112868059458258797504, 590144078625), (192, 78056731112868059458258797504, 590395736865), (224, 78056731122091431563833050048, 590395736865), (288, 78056731112868059458258797504, 654568588065), (320, 78056731112868059458258797504, 654820246305), (352, 78056731122091431563833050048, 654820246305), (384, 78066393074692010889804972992, 654815085345), (416, 78066402519424976766534353856, 654568588065), (448, 78066402519424976766534353856, 654820246305), (480, 78066402528648348872108606400, 654820246305)]),
(37494421972664072058405344, [(7, 614655986170133835802871235040, 627388515960), (11, 614655986170133835802871235040, 627404244840), (13, 38408809385879594535570310112, 86743479945), (14, 38408809385879594535570310112, 155446179465), (19, 614655986166678450088249360784, 627404273280), (21, 38403980763847268976768615392, 82214025225), (22, 38403980763847268976768615392, 150665066505), (25, 38403980763847268976768615392, 86492276745), (26, 38403980763847268976768615392, 154943318025), (28, 38394291662255251268234543968, 654720713235), (56, 38448711019461240907262100192, 646510223700), (84, 38448711019461240907262100192, 650788479315), (112, 76780105473585171616945340832, 650290410000), (176, 38451121788701415428498326176, 590144029200), (208, 38451121788701415428498326176, 590395748880), (224, 38447495012394367145405776832, 590395748385), (352, 78022890643587098184738866112, 650793714465), (416, 78027731060008667603081823168, 654568338465), (448, 78027731060008667603081823168, 654820000545)]),
(37503866705770411398234592, [(7, 614655986170132711002476020176, 627388515960), (11, 614655986168980915397776015792, 627404244840), (13, 38408809383576003326170268640, 82213996425), (14, 38408809383576003326170268640, 150665037705), (19, 614655986166678450088249360784, 627420956295), (21, 38403980763847268976768615392, 78203193465), (22, 38403980763847268976768615392, 142627702905), (25, 614655983805494084952543019440, 623377741320), (26, 614655983805494084952543019440, 178247914305), (28, 38403963068812449501730997088, 654720713235), (56, 38412479843068929083695727200, 654563287380), (84, 38394345955774428171098424160, 654815011155), (112, 76780142054775636106924720480, 650793726480), (168, 38451148934382215916017353312, 654563422740), (224, 73095309003125818569543058368, 654820257825), (352, 78018087997018134668888703936, 646262575905), (416, 78061580983246107595856872384, 654568338465), (448, 78047073873410450571052123072, 654820246305)]),
(37510950255494853304877536, [(7, 38411231950664186495377310688, 78187095945), (11, 38411231950664186495377310688, 78438758025), (13, 38408809383576003326170268640, 86743479945), (14, 38412424352817160030180442848, 652959105810), (19, 484799267358276330314564977224, 623441831235), (21, 614655983805494084952543019440, 623614648440), (22, 38412422007774890028463719136, 654453322770), (25, 614655983805494084952543019440, 623883022440), (26, 38412422007774890028463719136, 654720713490), (28, 38408798772090908293039293280, 654720713235), (56, 38448703935911516465355457248, 646510223700), (84, 38448703935911516465355457248, 650788479315), (112, 76822427304999127690314186976, 654820258320), (224, 75585696191532236144682402752, 590395748385), (352, 78025341551935822718814585792, 650793714225), (416, 78063998834885336854474458048, 654568338465), (448, 78063998834885336854474458048, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_35_ok : Part9_35.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_40 : List (ℕ × List Witness) := [
(37513311438736288127615456, [(3, 38413630912837343537657775072, 654815085345), (5, 38394306989189300211954975712, 78187095960), (6, 38394306989189300211954975712, 142611605400), (7, 38413649802303415753726985184, 142611605400), (9, 38394306989189300211954975712, 78438758040), (10, 38394306989189300211954975712, 142863267480), (11, 38413649802303415753726985184, 142863267480), (12, 38413634461529734786386396000, 654815076675), (13, 38408809385881846335384028128, 86743479960), (14, 38408809385881846335384028128, 155446179480), (15, 38413645089160304852351288288, 142863720600), (17, 614655986166678450088249360784, 109645415205), (18, 614655986166678450088249360784, 178364891925), (19, 38413640362186639563738285024, 652959105825), (20, 38413633298232007006821843872, 654563352915), (21, 614655986166677326387365757360, 109529420850), (22, 614655986166677326387365757360, 178248897585), (23, 38413645084553122433517716448, 652959105825), (24, 38413633298232007006821843872, 654814945620), (25, 614655986166677326387365757360, 109528437570), (26, 614655986166677326387365757360, 178247914305), (27, 38413645084553122433517716448, 652943373345), (28, 38413634475369366810006553440, 654720713235), (29, 38403964251709913228356060128, 86743933080), (30, 38403964251709913228356060128, 155446632600), (40, 38413672233685932035449750368, 654563422740), (48, 76827263007124664702674600096, 654568538640), (56, 38413688768888543712870433632, 654563287380), (68, 38413672233685932035449750368, 654815085075), (80, 76827263007124664702674600096, 654820258320), (84, 38413688768888543712870433632, 654815011155), (96, 73109816112961475594347807680, 654820257825), (112, 76827263008277586207281447136, 654820258320), (160, 78047073873410450571052123072, 590143829025), (192, 78047073873410450571052123072, 590395491105), (224, 78061576270102996694481175488, 590395748385), (288, 78047073873410450571052123072, 654568338465), (320, 78047073873410450571052123072, 654820000545), (352, 78061576270102996694481175488, 654820257825), (384, 78066397797058493896754922432, 654815085345), (416, 78066416686524566112824132544, 654568338465), (448, 78066416686524566112824132544, 654820000545), (480, 78066411973381455211448435648, 654820257825)]),
(18151613470234548780892640, [(7, 38413654524666520923785855936, 215089179015), (11, 38413645089156927152630727616, 142863264135), (13, 38413645089156927152630727616, 211565963655), (14, 38413645089156927152630727616, 215844153735), (19, 38413653352146476707248800544, 142612011120), (21, 38413653352146476707248800544, 211063052400), (22, 38413653352146476707248800544, 215089584240), (25, 38394310557479175607930520352, 86743881840), (26, 38394310557479175607930520352, 155446581360), (28, 38394310557479175607930520352, 223897622640), (56, 35935354294453635156199637920, 654814945620), (112, 38394310557479175607930520352, 509361795600), (176, 38394310557479175607930520352, 578064495120), (208, 38413653352146476707248800544, 582342685200), (224, 38413645089156927152630727616, 582342673185), (304, 38394310557479175607930520352, 646515536400), (336, 38413653352146476707248800544, 650793726480), (352, 38413645089156927152630727616, 650793714465), (400, 38413653352146476707248800544, 654820258320), (416, 38413645089156927152630727616, 654820246305), (448, 38413654524666520923785855936, 654820000545)]),
(27823020027432782277345760, [(7, 38413654523514725319085851552, 215089178745), (11, 38413645088005131547930723232, 142611974265), (13, 38413645088005131547930723232, 211063015545), (14, 38413645088005131547930723232, 215089547385), (19, 38413645085701540338530681760, 142627703175), (21, 38413645085701540338530681760, 211078744455), (22, 38413645085701540338530681760, 215105276295), (25, 38412444425176192373280899680, 82214029200), (26, 38412444425176192373280899680, 150665070480), (28, 38412444425176192373280899680, 215089579920), (56, 37174504418248050620610019408, 215021611125), (112, 38431769549301007989840216736, 521441391120), (176, 38431769549301007989840216736, 590144090640), (208, 76827253562391558363334770848, 582337442325), (224, 58240028531700692321337017280, 582341690145), (296, 76807910750430364326169608416, 646510359060), (352, 38432987902558710120601027520, 521944695585), (416, 38432987902558710120601027520, 590395736865), (448, 58220695153808503124521845696, 654820246305)]),
(37494426584350090552902112, [(3, 38394292822089710865665197024, 654815085345), (5, 38394292822089710865665197024, 654815085105), (6, 38394292822089710865665197024, 654815084850), (7, 614655986172439678812084994528, 631918364295), (9, 38394292829007239962025690080, 654815081025), (10, 38394292829007239962025690080, 654815080770), (11, 38394292826705900552405877728, 654720713505), (12, 38394292829007239962025690080, 654815076675), (13, 38394292826705900552405877728, 654720713265), (14, 38394292826705900552405877728, 654720713010), (15, 38394292831317586570900374496, 620746851105), (17, 38411234318764957026694497248, 654815015505), (18, 38411234318764957026694497248, 654815015250), (19, 614655986171290136106743857552, 627388541040), (20, 38411234318764957026694497248, 654815011155), (21, 614655986171290136106743857552, 631666731120), (22, 614655986171290136106743857552, 631918389360), (23, 38403964237874784804396827616, 620746851105), (24, 38411234336058849964541379488, 654814945620), (25, 38394309375736885185725891552, 86743877385), (26, 38394309375736885185725891552, 155446576905), (27, 38394292845152714994859607008, 654720713505), (28, 38394309375736885185725891552, 223897618185), (29, 38394292845152714994859607008, 654720713265), (30, 38394292845152714994859607008, 654720713010), (40, 38431769532007115051993334496, 646510359060), (48, 76770451775902424882106794272, 646515536400), (56, 38411234373024395705998410656, 654814945620), (80, 76789794570569725981425074464, 650793726480), (96, 38432987902558710120601027520, 521441133345), (112, 38451112362415123531612226208, 521441391120), (144, 76789794570569725981425074464, 654820258320), (160, 38432987902558710120601027520, 590143832865), (176, 38451112362415123531612226208, 590144090640), (192, 58220695153808503124521845696, 654820000545), (208, 76789795751161346698836378016, 654820258320), (224, 38413682868232905297868293056, 582342673185), (240, 76789795752314268203443225056, 654820258320), (288, 78008383533751441159934116800, 654568342305), (320, 78027716892909078256792044480, 650793468705), (352, 78027726346865556701706126272, 650793714465), (384, 78027716892909078256792044480, 654820000545), (416, 78027726346865556701706126272, 654820246305), (448, 78027735782375150472861254592, 654820000545), (480, 78027735791598522578435507136, 654820246305)]),
(37503871317456429892731360, [(3, 38403964228646909099161650144, 654815085345), (5, 38403964228646909099161650144, 654815085105), (6, 38403964228646909099161650144, 654815084850), (7, 614655986172438554011689779664, 631919347335), (9, 38394309357290070743272162272, 650788549185), (10, 38394309357290070743272162272, 650788548930), (11, 38394302271439006891745706976, 650694181665), (12, 38394309357290070743272162272, 650788544835), (13, 38394302271439006891745706976, 650694181425), (14, 38394302271439006891745706976, 650694181170), (15, 38403964237874784804396827616, 652959105825), (17, 38394309357290070743272162272, 654815015505), (18, 38394309357290070743272162272, 654815015250), (19, 38394302271439006891745706976, 654720652065), (20, 38394309357290070743272162272, 654815011155), (21, 38394302271439006891745706976, 654720651825), (22, 38394302271439006891745706976, 654720651570), (23, 38403964237874784804396827616, 648680854305), (24, 38412443261878464593716347552, 654814945620), (25, 38403964249404070219142300640, 654720713505), (26, 38403964249404070219142300640, 654720713490), (27, 38403964251709913228356060128, 654720713505), (28, 38403964249404070219142300640, 654720713235), (29, 38403964251709913228356060128, 654720713265), (30, 38403964251709913228356060128, 654720713010), (40, 38431769549301007989840216736, 646258700820), (48, 38431769549301007989840216736, 646510293525), (56, 38412443298844010335173378720, 654814945620), (80, 38451112343968309089158496928, 650788483605), (96, 68143548845984296920727618496, 650792731425), (112, 76789813461332553415200276832, 650793726480), (136, 38451112343968309089158496928, 654815080980), (160, 68143548845984296920727618496, 654820246305), (168, 76789813461332553415200276832, 654819275280), (192, 68143558281493890691882746816, 590395491105), (224, 58220723497374887498604282816, 582342673185), (288, 78037397753710422361400869824, 654820246305), (320, 78056731112868059458258797504, 650788492065), (352, 78047069160267339669676426176, 650792731425), (384, 78056731112868059458258797504, 654815085345), (416, 78047069160267339669676426176, 654820246305), (448, 78047078595776933440831554496, 654820246305), (480, 78047078605000305546405807040, 654820246305)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_40_ok : Part9_40.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_45 : List (ℕ × List Witness) := [
(37513316050422306622112224, [(1, 38394292822089710865665197024, 82213627800), (2, 38394292822089710865665197024, 150664669080), (3, 38413635635203826407437206496, 654815085345), (4, 38394292822089710865665197024, 215089178520), (5, 38413635635203826407437206496, 654815085105), (6, 38413635635203826407437206496, 654815084850), (7, 38413635635208330007098131424, 654720713505), (8, 38413635643272025208590893984, 654815080980), (9, 38403964237870281204735902688, 86743476120), (10, 38403964237870281204735902688, 155446175640), (11, 38413645089160304852351288288, 142863263640), (12, 38403964237870281204735902688, 223897216920), (13, 38413645089160304852351288288, 211565963160), (14, 38413645089160304852351288288, 215844153240), (15, 38413635644431702112672383968, 652959105825), (16, 38413653352146476707248800544, 654815015445), (17, 614655986171290136106743857552, 109645415205), (18, 614655986171290136106743857552, 178364891925), (19, 38413645084553122433517716448, 654720652065), (20, 614655986171290136106743857552, 247084368405), (21, 38413645084553122433517716448, 654720651825), (22, 38413645084553122433517716448, 654720651570), (23, 38413645089164808452012213216, 652959105825), (24, 38413652187698079222891053984, 654814945620), (25, 38394307012252304341149385696, 86743871640), (26, 38394307012252304341149385696, 155446571160), (27, 38413635658266830536631616480, 654720713505), (28, 38394307012252304341149385696, 223897612440), (29, 38413635658266830536631616480, 654720713265), (30, 38413635658266830536631616480, 654720713010), (32, 58240028531700692321337017280, 654568342305), (40, 38413672242909304141024002912, 654563422740), (48, 76827253580838372805788500128, 654568600080), (56, 38413652224663624964348085152, 654814945620), (64, 58220695153808503124521845696, 521939534625), (80, 76789795751161346698836378016, 521939464725), (96, 38442697088191886499335046080, 521944695585), (112, 76827272453010552084010828000, 654820258320), (128, 78027716892909078256792044480, 590390575905), (160, 78047069160267339669676426176, 590143832865), (192, 78047078595776933440831554496, 590395491105), (224, 78027764125941534846943691712, 582342673185), (256, 78027716892909078256792044480, 654815085345), (288, 78047069160267339669676426176, 654568342305), (320, 78047078595776933440831554496, 654820000545), (352, 78027764125941534846943691712, 650793714465), (384, 78066402519424976766534353856, 654815085345), (416, 78066411973381455211448435648, 654820246305), (448, 78066421408891048982603563968, 654820000545), (480, 78066421418114421088177816512, 654820246305)]),
(37494438113635505298375136, [(7, 38411234311847427930334004192, 82213628025), (11, 38403980763847268976768615392, 86491818105), (13, 38403980763847268976768615392, 86743476345), (14, 38394291662255251268234543968, 652959105825), (19, 614655983805494084952543019440, 623394424440), (21, 614655983805494084952543019440, 623661811320), (22, 38403963068812449501730997088, 652959044385), (25, 614655983807797676161976549808, 623931164520), (26, 38408798772090908293039293280, 652943238465), (28, 38408798772090908293039293280, 652943177025), (56, 38411270910331785358160266080, 654563287380), (70, 38394345948856899074737931104, 654815084850), (176, 38451163101481805262307132000, 654563288085), (224, 38449945920743091679481496512, 590395748865), (352, 78025341551935822718814585792, 654820258305), (416, 78061616401138844306271699904, 654563288385), (448, 78027766477901404313496650688, 654820000545)]),
(37512146988087003956281696, [(7, 38412417285408407021513769696, 652959105825), (11, 38412422007774890028463719136, 652959105825), (13, 38412422007774890028463719136, 652959105585), (14, 38403963068812449501730997088, 654563414820), (19, 38412422007774890028463719136, 652959044385), (21, 38412422007774890028463719136, 652959044145), (22, 38403963068812449501730997088, 654563349285), (25, 38412417285408407021513769696, 652943238465), (26, 38403963068812449501730997088, 654814942530), (28, 38403963068812449501730997088, 654814876995), (56, 38408853058692556099542680416, 654563287380), (70, 38408853058692556099542680416, 654815084850), (224, 76826087139166340953657770432, 590395748865), (352, 78062818252632106599382188736, 654820258305), (416, 78065243178597688194064253632, 654563288385), (448, 78065243178597688194064253632, 654815085345)]),
(37513327579707721367585248, [(3, 614655986168980915397776015792, 109645419570), (5, 614655986168980915397776015792, 109645419555), (6, 38413626214682282564915200928, 654563426610), (7, 614655986168980917596799287728, 109639521330), (9, 614655986168980915397776015792, 109629682260), (10, 38413643906262841125726225248, 654815080770), (11, 614655986166677326387365757360, 109645419330), (12, 38413643906262841125726225248, 654815076675), (13, 614655986166677326387365757360, 109645419075), (14, 38413634475369366810006553440, 652959105825), (15, 38394307012252304341149385696, 86743844760), (17, 614655986168980915397776015792, 109629682245), (18, 38413643906262841125726225248, 654815015250), (19, 614655986166677326387365757360, 109645415250), (20, 38413643906262841125726225248, 654815011155), (21, 614655986166677326387365757360, 109645414995), (22, 38413634475369366810006553440, 652959044385), (23, 38394307012252304341149385696, 91037763480), (24, 38413626214682282564915200928, 654814945620), (25, 614655986168980917596799287728, 109622800980), (26, 38413634475369366810006553440, 652943238465), (27, 38394307012252304341149385696, 78722303640), (28, 38413634475369366810006553440, 652943177025), (29, 38394307012252304341149385696, 83016222360), (30, 38413653364835439026075763552, 652959105825), (40, 38413686400785521381739529056, 654563288340), (48, 38413686400785521381739529056, 654563288085), (56, 38413688761971014616509940576, 654563287380), (66, 38413686400785521381739529056, 654815085330), (68, 38413686400785521381739529056, 654815085075), (70, 38413688761971014616509940576, 654815084850), (96, 75588147099880960678758122432, 654820258305), (160, 78027766477901404313496650688, 590138778945), (192, 78027766477901404313496650688, 590390575905), (224, 78064027178451721228556895168, 590395748865), (288, 78027766477901404313496650688, 654563288385), (320, 78027766477901404313496650688, 654815085345), (352, 78064027178451721228556895168, 654820258305), (384, 78066414325341324678001394624, 654815085345), (416, 78066452104417302823238960064, 654563288385), (448, 78066452104417302823238960064, 654815085345), (480, 78066445030090950486906569664, 654820258305)]),
(37494440419478514512134624, [(3, 38394306989189300211954975712, 654815085345), (5, 38394309350372541646911669216, 654815085105), (6, 38394309350372541646911669216, 654815084850), (7, 614655986171286758406989775280, 627388515975), (9, 38394302273740346301365519328, 654815081025), (10, 38394302273740346301365519328, 654815080770), (11, 38394302271439006891745706976, 654815081505), (12, 38412426716301740874622993120, 650788544835), (13, 38403964254011252637975872480, 86491818105), (14, 38403964254011252637975872480, 154942859385), (15, 38394292845152714994859607008, 620746851105), (17, 38403980763847268976768615392, 650788483665), (18, 38403980763847268976768615392, 650788483410), (19, 614655986166677326387365757360, 627420956280), (20, 38412443244584571655869465312, 650788479315), (21, 38411227232913893175168041952, 650694119985), (22, 38411227232913893175168041952, 650694119730), (23, 38403964251709913228356060128, 620746851105), (24, 38411217807776019183294907296, 654814945620), (25, 38408799952682529010450596832, 650694181665), (26, 38408799952682529010450596832, 650694181650), (27, 38394307012252304341149385696, 652959105825), (28, 38412426730141372898243150560, 650694181395), (29, 38394309373435545776106079200, 652959105825), (30, 38394309373435545776106079200, 652959105810), (40, 38404000836352386832748446560, 650285232660), (48, 38441440955858206223336669856, 646258573845), (56, 38394309411549509422576075680, 650788413780), (68, 76789776853624823881799762400, 521939534355), (96, 73095309003125818569543058368, 521441133345), (144, 38451121788701415428498326176, 654815015445), (160, 68124239089292009228215452608, 654820246305), (176, 76789822906065659754540106080, 654820258320), (192, 58220728210517998399979979712, 590390575905), (224, 38447532791470345290643342272, 582342673185), (288, 78018087997018134668888703936, 654820246305), (320, 78061566816146518249567093696, 650788553505), (352, 78061576270102996694481175488, 650793714465), (384, 78047073873410450571052123072, 654815085345), (416, 78027759403575051977164260288, 654820246305), (448, 78027768839084645748319388608, 654820000545), (480, 78027764125941534846943691712, 654820257825)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_45_ok : Part9_45.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_50 : List (ℕ × List Witness) := [
(37508607519067860801913312, [(3, 614655986162066764001169605008, 627421939830), (5, 38411234311847427930334004192, 654815085105), (6, 38411234311847427930334004192, 654815084850), (7, 614655986168980917596799287728, 627389499015), (9, 38394309357290070743272162272, 78470219625), (10, 38394309357290070743272162272, 142894729065), (11, 614655986171290136106743857552, 627406211190), (12, 38412444425176192373280899680, 654815076675), (13, 38403964249404070219142300640, 86491818105), (14, 38403964249404070219142300640, 154942859385), (15, 38394307012252304341149385696, 620746851105), (17, 38394309357290070743272162272, 78721877865), (18, 38394309357290070743272162272, 143146387305), (19, 614655986171290136106743857552, 627421939830), (20, 38412444425176192373280899680, 654815011155), (21, 38403964249404070219142300640, 90785736825), (22, 38403964249404070219142300640, 159236778105), (23, 38394307012252304341149385696, 620746789665), (24, 38394292846301132899872572320, 654814945620), (25, 38394309375736885185725891552, 78721877865), (26, 38394309375736885185725891552, 143146387305), (27, 38408814122087961365954135008, 620746851105), (28, 38412444439015824396901057120, 654720713235), (29, 38411231973727190624571720672, 620746851105), (30, 38411231973727190624571720672, 620746851090), (40, 38441440938564313285489787616, 646510236180), (48, 38441440938564313285489787616, 646510232085), (56, 38394292883266678641329603488, 654814945620), (68, 38451130044772309986848997984, 650788553235), (96, 58220718775008404628824851392, 521436091425), (132, 38451130044772309986848997984, 654815085075), (160, 58220718775008404628824851392, 590138790945), (192, 38447537504613456192019039168, 654815085345), (196, 76827272443787179978436575456, 582337511955), (224, 73105018188758994948277076928, 654820257825), (288, 78008416590460936435392250816, 654563300385), (320, 78061580983246107595856872384, 650788553505), (352, 78027759403575051977164260288, 650288059425), (384, 78061580983246107595856872384, 654815085345), (416, 78027759403575051977164260288, 654566249505), (448, 78061618762322085741094437824, 654815085345), (480, 78056778345900516048410444736, 654820257825)]),
(36302042882694666583900384, [(7, 37173291911383309820139110880, 654720713505), (11, 28508922928000189497300845280, 521939530785), (13, 28508922928000189497300845280, 590390567985), (14, 28508922928000189497300845280, 654815073330), (19, 28508922928000189497300845280, 521939465505), (21, 28508922928000189497300845280, 590390502705), (22, 28508922928000189497300845280, 654815008050), (25, 28508906415858330149294342880, 590390437185), (26, 28508906415858330149294342880, 654814942530), (28, 28508906415858330149294342880, 650788345155), (56, 18714189698868350204657746608, 370493426055), (224, 76826087139166340953657770432, 582342672690), (352, 76826087139166340953657770432, 650793714225), (416, 76826087139166340953657770432, 654820246305), (448, 76826096574675934724812898752, 654815085345)]),
(37510968702309295758606816, [(3, 38411231950664186495377310688, 654815085345), (5, 38411231950664186495377310688, 650788553265), (6, 38412443237667042559508972256, 654815084850), (7, 38411231950668690095038235616, 654720713505), (9, 38408809383576003326170268640, 654815081025), (10, 38412436161034847213962822368, 654815080770), (11, 38411227232913893175168041952, 654815081505), (12, 38412436161034847213962822368, 650788544835), (13, 38411227232913893175168041952, 650788545585), (14, 38412443242283232246249652960, 654720713010), (15, 38394309373435545776106079200, 620746851105), (17, 38408809383576003326170268640, 654815015505), (18, 38412436161034847213962822368, 654815015250), (19, 38411227232913893175168041952, 654815016225), (20, 38412436161034847213962822368, 650788479315), (21, 38411227232913893175168041952, 650788480305), (22, 38412443242283232246249652960, 654720651570), (23, 38394309373435545776106079200, 620746789665), (24, 38403964252858331133369025440, 654814945620), (25, 38403964249404070219142300640, 654814946625), (26, 38412426730141372898243150560, 654814942530), (27, 38411231973727190624571720672, 652959105825), (28, 38412426730141372898243150560, 650788345155), (29, 38411231973727190624571720672, 648680915505), (30, 38412443260730046688703382240, 620746851105), (40, 38446286086575878416137913056, 646510224660), (48, 38446286086575878416137913056, 646510224405), (56, 38403964289823876874826056608, 654814945620), (68, 76789791020724413228089541088, 521939534355), (96, 38449945920743091679481496512, 650285044785), (130, 76789791020724413228089541088, 590390575890), (160, 38449945920743091679481496512, 654563300385), (192, 38449955356252685450636624832, 654815085345), (224, 75585733970608214289919968192, 582342673185), (288, 78025341551935822718814585792, 654563300385), (320, 78063998834885336854474458048, 650788553265), (352, 78064027178451721228556895168, 650793714225), (384, 78063998834885336854474458048, 654815085345), (416, 78064027178451721228556895168, 654820246305), (448, 78064036613961314999712023488, 654815085345), (480, 78061614049178974839718740928, 654820258305)]),
(37513329885550730581344736, [(1, 614655986170133835802871235040, 109645419570), (2, 614655986170133835802871235040, 178364896305), (3, 38413649802303415753726985184, 654815085345), (4, 38413653344076026106281395040, 654815085075), (5, 614655986171286758406989775280, 109645419555), (6, 614655986171286758406989775280, 178364896275), (7, 38413649802307919353387910112, 654720713505), (8, 38413645088005131547930723232, 654815080980), (9, 38394302271439006891745706976, 78438754200), (10, 38394302271439006891745706976, 142863263640), (11, 38413645084553122433517716448, 654815081505), (12, 38413653350995807002455606112, 654815076675), (13, 38403964251709913228356060128, 86491817880), (14, 38403964251709913228356060128, 154942859160), (15, 38413635658266830536631616480, 652959105825), (16, 38413645088005131547930723232, 654815015445), (17, 38394302271439006891745706976, 78706141080), (18, 38394302271439006891745706976, 143130650520), (19, 38413645084553122433517716448, 654815016225), (20, 38413653350995807002455606112, 654815011155), (21, 38403964251709913228356060128, 90785736600), (22, 38403964251709913228356060128, 159236777880), (23, 38413635658266830536631616480, 652959044385), (24, 38413635659415248441644581792, 654814945620), (25, 38394307012252304341149385696, 78721873560), (26, 38394307012252304341149385696, 143146383000), (27, 38413649825366419882921395168, 652959105825), (28, 38413653364835439026075763552, 654720713235), (29, 38394307007649625487684109280, 91037763480), (30, 38394307007649625487684109280, 159740463000), (32, 38413678145866422428088861632, 654563300385), (40, 38413681687642410480363832160, 654563299860), (48, 38413681687642410480363832160, 654563295765), (56, 38413635696380794183101612960, 654814945620), (64, 38413687581376016199243989952, 654815085345), (68, 76789795743090896097868972512, 521939534355), (96, 73105018188758994948277076928, 521944695585), (128, 78027731060008667603081823168, 590390575905), (160, 78027759403575051977164260288, 590138790945), (192, 78027768839084645748319388608, 590390575905), (224, 78061614049178974839718740928, 582342673185), (256, 78027731060008667603081823168, 654815085345), (288, 78027759403575051977164260288, 654563300385), (320, 78027768839084645748319388608, 654815085345), (352, 78061614049178974839718740928, 650793714465), (384, 78066416686524566112824132544, 654815085345), (416, 78066445030090950486906569664, 654820246305), (448, 78066454465600544258061697984, 654815085345), (480, 78066449752457433356686001088, 654820257825)]),
(37513334497236749075841504, [(0, 38413654524666520923785855936, 654815085345), (1, 614655986172439678812084994528, 109645419570), (2, 614655986172439678812084994528, 178364896305), (3, 38413635635208330007098131424, 142627334535), (4, 614655986172439678812084994528, 247084373025), (5, 38413635635208330007098131424, 211078375815), (6, 38413635635208330007098131424, 215104907655), (7, 38413654524674402223167341536, 654720713505), (8, 38413654532738097424660104096, 654815080980), (9, 38403964237874784804396827616, 86743476615), (10, 38403964237874784804396827616, 155446176135), (11, 38413645089164808452012213216, 142863264135), (12, 38403964237874784804396827616, 223897217415), (13, 38413645089164808452012213216, 211565963655), (14, 38413645089164808452012213216, 215844153735), (16, 38413654532738097424660104096, 654815015445), (17, 38403964237874784804396827616, 91037395335), (18, 38403964237874784804396827616, 159740094855), (19, 38413645089164808452012213216, 143130651015), (20, 38403964237874784804396827616, 228191136135), (21, 38413645089164808452012213216, 211833350535), (22, 38413645089164808452012213216, 216111540615), (24, 38413654548881320657713791904, 654814945620), (25, 38403973682616898377351136224, 91320510855), (26, 38403973682616898377351136224, 160038939015), (28, 38403973682616898377351136224, 228741638535), (32, 68153258031617473299461637056, 654820246305), (40, 76827309051494909511837089888, 654819275280), (48, 76827309051494909511837089888, 654820258320), (56, 38413654585846866399170823072, 654814945620), (64, 78027735782375150472861254592, 521939534625), (96, 78056778345900516048410444736, 521944695585), (128, 78027735782375150472861254592, 590390575905), (160, 78056778345900516048410444736, 590395736865), (192, 78066421408891048982603563968, 582337512225), (224, 78066449752457433356686001088, 582342673185), (256, 78027735782375150472861254592, 654815085345), (288, 78056778345900516048410444736, 654820246305), (320, 78066421408891048982603563968, 650788553505), (352, 78066449752457433356686001088, 650793714465), (384, 78066421408891048982603563968, 654815085345), (416, 78066449752457433356686001088, 654820246305), (448, 78066459187967027127841129408, 654815085345)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_50_ok : Part9_50.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_55 : List (ℕ × List Witness) := [
(18151613479241782395372000, [(3, 38413635644423820813290898368, 142863276150), (5, 38413635644423820813290898368, 211565975670), (6, 38413635644423820813290898368, 215844165750), (7, 38413654533889893029360108480, 215089191030), (9, 38413635644423820813290898368, 280017016950), (10, 38413635644423820813290898368, 284295207030), (11, 38413654533889893029360108480, 283791890550), (12, 38413635644423820813290898368, 288321738870), (13, 38413654533889893029360108480, 288070080630), (14, 38413654533889893029360108480, 288321738870), (15, 38413654552336707471813837760, 288321738870), (17, 38412444444773676520527823392, 86744074080), (18, 38412444444773676520527823392, 155446773600), (19, 38413653370593291149702529824, 142863861600), (20, 38412444444773676520527823392, 223897814880), (21, 38413653370593291149702529824, 211566561120), (22, 38413653370593291149702529824, 215844751200), (23, 38413654551184911867113833376, 215089776480), (24, 38412444444773676520527823392, 288322324320), (25, 38413653370593291149702529824, 280017602400), (26, 38413653370593291149702529824, 284295792480), (27, 38413654551184911867113833376, 283792476000), (28, 38413653370593291149702529824, 288322324320), (29, 38413654551184911867113833376, 288070666080), (30, 38413654551184911867113833376, 288322324320), (48, 38412444444773676520527823392, 453242008080), (80, 38412444444773676520527823392, 521944707600), (96, 38413635644423820813290898368, 509361537825), (112, 38413653370593291149702529824, 509361795600), (144, 38412444444773676520527823392, 590395748880), (160, 38413635644423820813290898368, 578064237345), (176, 38413653370593291149702529824, 578064495120), (192, 38413635644423820813290898368, 582342427425), (208, 38413653370593291149702529824, 582342685200), (224, 38413654533889893029360108480, 581587452705), (240, 38413654551184911867113833376, 581587710480), (272, 38412444444773676520527823392, 654820258320), (288, 38413635644423820813290898368, 646515278625), (304, 38413653370593291149702529824, 646515536400), (320, 38413635644423820813290898368, 650793468705), (336, 38413653370593291149702529824, 650793726480), (352, 38413654533889893029360108480, 650290152225), (368, 38413654551184911867113833376, 650290410000), (384, 38413635644423820813290898368, 654820000545), (400, 38413653370593291149702529824, 654820258320), (416, 38413654533889893029360108480, 654568342305), (432, 38413654551184911867113833376, 654568600080), (448, 38413654533889893029360108480, 654820000545), (464, 38413654551184911867113833376, 654820258320), (480, 38413654552336707471813837760, 654820000545)]),
(37494426593357324167381472, [(1, 38394292831310831171425731552, 654815085345), (2, 38394292831310831171425731552, 654815085330), (3, 38394292831313082971239449568, 654815085345), (4, 38394292831310831171425731552, 654815085075), (5, 38394292831313082971239449568, 654815085105), (6, 38394292831313082971239449568, 654815084850), (7, 38394292831317586570900374496, 654815085345), (8, 38394292831310831171425731552, 654815080980), (9, 38394292831313082971239449568, 654815081025), (10, 38394292831313082971239449568, 654815080770), (11, 38394292831317586570900374496, 654815081505), (12, 38394292831313082971239449568, 654815076675), (13, 38394292831317586570900374496, 654815077425), (14, 38394292831317586570900374496, 654815073330), (15, 38394292831326593804514853856, 620746851105), (16, 38412444444773676520527823392, 654815015445), (17, 38411234337211771469148226528, 654815015505), (18, 38411234337211771469148226528, 654815015250), (19, 38408814122087961365954135008, 654815016225), (20, 38411234337211771469148226528, 654815011155), (21, 38408814122087961365954135008, 654815012145), (22, 38408814122087961365954135008, 654815008050), (23, 38403964237883792038011306976, 620746851105), (24, 38411234337211771469148226528, 654814945620), (25, 38408814122087961365954135008, 654814946625), (26, 38408814122087961365954135008, 654814942530), (27, 38403964237883792038011306976, 620746847265), (28, 38408814122087961365954135008, 654814876995), (29, 38403964237883792038011306976, 620746843185), (30, 38403964237883792038011306976, 620746839090), (32, 58220676273565803014026888128, 646515278625), (48, 76789794589016540423878803744, 646515536400), (64, 58220676273565803014026888128, 650793468705), (80, 76789794589016540423878803744, 650793726480), (96, 58220695163031875230096098240, 650290152225), (112, 76789795769608161141290107296, 650290410000), (128, 58220676273565803014026888128, 654820000545), (144, 76789794589016540423878803744, 654820258320), (160, 58220695163031875230096098240, 654568342305), (176, 76789795769608161141290107296, 654568600080), (192, 58220695163031875230096098240, 654820000545), (208, 76789795769608161141290107296, 654820258320), (224, 58220695181478689672549827520, 654820000545), (240, 76789795770761082645896954336, 654820258320), (256, 78008374089018334820594287552, 654815085345), (288, 78027716902132450362366297024, 646515278625), (320, 78027716902132450362366297024, 650793468705), (352, 78027735791598522578435507136, 650290152225), (384, 78027716902132450362366297024, 654820000545), (416, 78027735791598522578435507136, 654568342305), (448, 78027735791598522578435507136, 654820000545), (480, 78027735810045337020889236416, 654820000545)]),
(37503871326463663507210720, [(1, 38394292829007239962025690080, 82213631625), (2, 38394292829007239962025690080, 150664672905), (3, 38403964237870281204735902688, 654815085345), (4, 38394292829007239962025690080, 215089182345), (5, 38403964237870281204735902688, 654815085105), (6, 38403964237870281204735902688, 654815084850), (7, 38403964237874784804396827616, 654815085345), (8, 38394292848604724109272613792, 650285232660), (9, 38394292847454054404479419360, 650285232705), (10, 38394292847454054404479419360, 650285232450), (11, 38394292845152714994859607008, 650285233185), (12, 38394292847454054404479419360, 650285228355), (13, 38394292845152714994859607008, 650285229105), (14, 38394292845152714994859607008, 650285225010), (15, 38403964237883792038011306976, 652959105825), (16, 38394310557479175607930520352, 654815015445), (17, 38394309375736885185725891552, 654815015505), (18, 38394309375736885185725891552, 654815015250), (19, 38394307012252304341149385696, 654815016225), (20, 38394309375736885185725891552, 654815011155), (21, 38394307012252304341149385696, 654815012145), (22, 38394307012252304341149385696, 654815008050), (23, 38403973682616898377351136224, 620746851105), (24, 38412443263031386098323194592, 654814945620), (25, 38411231973727190624571720672, 654814946625), (26, 38411231973727190624571720672, 654814942530), (27, 38394307007649625487684109280, 648680915745), (28, 38411231973727190624571720672, 654814876995), (29, 38394307007649625487684109280, 648680915505), (30, 38394307007649625487684109280, 648680915250), (32, 38432987902558710120601027520, 646510363425), (48, 38451112362415123531612226208, 646510293525), (64, 38432987902558710120601027520, 650788553505), (80, 38451112362415123531612226208, 650788483605), (96, 38442697088191886499335046080, 650285175585), (112, 76827272453010552084010828000, 509356552725), (128, 38442649864382802014757651392, 654815085345), (136, 38451112345121230593765343968, 654815080980), (160, 58220723497374887498604282816, 646515278625), (192, 58220723497374887498604282816, 650793468705), (224, 38442687661905594602448946112, 517917917985), (256, 78008383533751441159934116800, 650788553505), (288, 78047069160267339669676426176, 646510363425), (320, 78047069160267339669676426176, 650788553505), (352, 78056778345900516048410444736, 650285175585), (384, 78056731122091431563833050048, 654815085345), (416, 78027764125941534846943691712, 646515278625), (448, 78027764125941534846943691712, 650793468705), (480, 78047078623447119988859536320, 654820246305)]),
(37513316059429540236591584, [(0, 38413635644423820813290898368, 654815085345), (1, 38394292831313082971239449568, 86743479960), (2, 38394292831313082971239449568, 155446179480), (3, 38413635644427198513011459040, 654815085345), (4, 38394292831313082971239449568, 223897220760), (5, 38413635644427198513011459040, 654815085105), (6, 38413635644427198513011459040, 654815084850), (7, 38413635644431702112672383968, 654815085345), (8, 38394292831313082971239449568, 288321730200), (9, 38413635644427198513011459040, 654815081025), (10, 38413635644427198513011459040, 654815080770), (11, 38413635644431702112672383968, 654815081505), (12, 38413635644427198513011459040, 654815076675), (13, 38413635644431702112672383968, 654815077425), (14, 38413635644431702112672383968, 654815073330), (16, 38413653370593291149702529824, 654815015445), (17, 38408814122087961365954135008, 86743933080), (18, 38408814122087961365954135008, 155446632600), (19, 38413649825366419882921395168, 654815016225), (20, 38408814122087961365954135008, 223897673880), (21, 38413649825366419882921395168, 654815012145), (22, 38413649825366419882921395168, 654815008050), (24, 38408814122087961365954135008, 288322183320), (25, 38413649825366419882921395168, 654814946625), (26, 38413649825366419882921395168, 654814942530), (28, 38413649825366419882921395168, 654814876995), (32, 58220695163031875230096098240, 453236835105), (48, 76789795769608161141290107296, 453236765205), (64, 58220695163031875230096098240, 521939534625), (80, 76789795769608161141290107296, 521939464725), (96, 58240037994880472640520127424, 654820000545), (112, 76827272471457366526464557280, 654820258320), (128, 78027716902132450362366297024, 590390575905), (160, 78047078605000305546405807040, 590143832865), (192, 78047078605000305546405807040, 590395491105), (224, 78047078623447119988859536320, 590395491105), (256, 78027716902132450362366297024, 654815085345), (288, 78047078605000305546405807040, 654568342305), (320, 78047078605000305546405807040, 654820000545), (352, 78047078623447119988859536320, 654820000545), (384, 78066402528648348872108606400, 654815085345), (416, 78066421418114421088177816512, 654568342305), (448, 78066421418114421088177816512, 654820000545)]),
(37508602916389007336636896, [(1, 38408809385879594535570310112, 654815085345), (2, 38408809385879594535570310112, 654815085330), (3, 38408809385881846335384028128, 654815085345), (4, 38403964255161922342769066912, 650285236755), (5, 38403964254011252637975872480, 650285236785), (6, 38403964254011252637975872480, 650285236530), (7, 38403964251709913228356060128, 650285237025), (8, 38403964255161922342769066912, 654563422740), (9, 38403964254011252637975872480, 654563422785), (10, 38403964254011252637975872480, 654563422530), (11, 38403964251709913228356060128, 654563423265), (12, 38394310556328505903137325920, 646510354755), (13, 38394309373435545776106079200, 646510355505), (14, 38394309373435545776106079200, 646510351410), (15, 38394307007649625487684109280, 620746851105), (16, 38403964255161922342769066912, 654815015445), (17, 38403964254011252637975872480, 654815015505), (18, 38403964254011252637975872480, 654815015250), (19, 38403964251709913228356060128, 654815016225), (20, 38394310556328505903137325920, 650788479315), (21, 38394309373435545776106079200, 650788480305), (22, 38394309373435545776106079200, 650788476210), (23, 38394307007649625487684109280, 620731061025), (24, 38394310556328505903137325920, 654814945620), (25, 38394309373435545776106079200, 654814946625), (26, 38394309373435545776106079200, 654814942530), (27, 38394307007649625487684109280, 620463608865), (28, 38412443260730046688703382240, 654814876995), (29, 38411231969124511771106444256, 620746851105), (30, 38411231969124511771106444256, 620746851090), (32, 38447495012394367145405776832, 646510294305), (48, 76789786307581302326713844192, 453236765205), (64, 38447495012394367145405776832, 650788549665), (72, 76789786307581302326713844192, 521939530260), (96, 38447532791470345290643342272, 650285110305), (128, 38447495012394367145405776832, 654815085345), (132, 76789786307581302326713844192, 590390575635), (160, 38447532791470345290643342272, 654563365665), (192, 38447532791470345290643342272, 654815085345), (224, 73105008762472703051390976960, 582342427425), (256, 78022890643587098184738866112, 654815085345), (288, 78061576270102996694481175488, 646510294305), (320, 78061576270102996694481175488, 650788549665), (352, 78061614049178974839718740928, 650285110305), (384, 78061576270102996694481175488, 654815085345), (416, 78061614049178974839718740928, 654563365665), (448, 78061614049178974839718740928, 654815085345), (480, 78056768919614224151524344768, 654820257825)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_55_ok : Part9_55.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_60 : List (ℕ × List Witness) := [
(37513325282871877116068320, [(0, 38413645089156927152630727616, 654815085345), (1, 38394292826705900552405877728, 82229360280), (2, 38394292826705900552405877728, 150680401560), (3, 38413645089160304852351288288, 654815085345), (4, 38394292826705900552405877728, 215104911000), (5, 38413645089160304852351288288, 654815085105), (6, 38413645089160304852351288288, 654815084850), (7, 38413645089164808452012213216, 654815085345), (8, 38413635661718839651044623264, 654563422740), (9, 38394292845152714994859607008, 82213627800), (10, 38394292845152714994859607008, 150664669080), (11, 38413635658266830536631616480, 654563423265), (12, 38394292845152714994859607008, 215089178520), (13, 38413635658266830536631616480, 654563419185), (14, 38413635658266830536631616480, 654563415090), (16, 38413635661718839651044623264, 654815015445), (17, 38394292845152714994859607008, 82229360280), (18, 38394292845152714994859607008, 150680401560), (19, 38413635658266830536631616480, 654815016225), (20, 38394292845152714994859607008, 215104911000), (21, 38413635658266830536631616480, 654815012145), (22, 38413635658266830536631616480, 654815008050), (24, 38413653369442621444909335392, 654814945620), (25, 38394307007649625487684109280, 83015792280), (26, 38394307007649625487684109280, 151734220440), (28, 38394307007649625487684109280, 216158729880), (32, 38413682868232905297868293056, 654563365665), (48, 76789795752314268203443225056, 453236765205), (64, 38413682868232905297868293056, 654815085345), (72, 76789795752314268203443225056, 521939530260), (96, 38442687661905594602448946112, 650285237025), (128, 78027726346865556701706126272, 590390575905), (160, 78027764125941534846943691712, 590138856225), (192, 78027764125941534846943691712, 590390575905), (224, 78056768919614224151524344768, 582342427425), (256, 78027726346865556701706126272, 654815085345), (288, 78027764125941534846943691712, 654563365665), (320, 78027764125941534846943691712, 654815085345), (352, 78056768919614224151524344768, 650793468705), (384, 78066411973381455211448435648, 654815085345), (416, 78066449752457433356686001088, 654563365665), (448, 78066449752457433356686001088, 654815085345)]),
(37513334506243982690320864, [(0, 38413654533889893029360108480, 654815085345), (1, 38394292831317586570900374496, 86743476615), (2, 38394292831317586570900374496, 155446176135), (3, 38413635644431702112672383968, 142863264135), (4, 38394292831317586570900374496, 223897217415), (5, 38413635644431702112672383968, 211565963655), (6, 38413635644431702112672383968, 215844153735), (8, 38394292831317586570900374496, 288321726855), (9, 38413635644431702112672383968, 280017004935), (10, 38413635644431702112672383968, 284295195015), (12, 38413635644431702112672383968, 288321726855), (16, 38413654551184911867113833376, 654815015445), (17, 38403964237883792038011306976, 91320510855), (18, 38403964237883792038011306976, 160038939015), (20, 38403964237883792038011306976, 228741638535), (24, 38403964237883792038011306976, 297192679815), (32, 58220695181478689672549827520, 453236835105), (48, 76789795770761082645896954336, 453236765205), (64, 78027735791598522578435507136, 521939534625), (96, 78047078623447119988859536320, 509356622625), (128, 78027735791598522578435507136, 590390575905), (160, 78047078623447119988859536320, 578059322145), (192, 78066421418114421088177816512, 582337512225), (256, 78027735791598522578435507136, 654815085345), (288, 78047078623447119988859536320, 646510363425), (320, 78066421418114421088177816512, 650788553505), (384, 78066421418114421088177816512, 654815085345)]),
(37513334524293565571891680, [(0, 38413654552336707471813837760, 654815085345), (1, 38394292831326593804514853856, 91320522870), (2, 38394292831326593804514853856, 160038951030), (4, 38394292831326593804514853856, 228741650550), (8, 38394292831326593804514853856, 297192691830), (16, 38394292831326593804514853856, 361617201270), (32, 78027735810045337020889236416, 453236835105), (64, 78027735810045337020889236416, 521939534625), (128, 78027735810045337020889236416, 590390575905), (256, 78027735810045337020889236416, 654815085345)]),
(36338627527421170301632624, [(7, 18641671564568686279485260400, 517818630945), (11, 18641671564568686279485260400, 517818627105), (13, 106499129499650704325252907216, 521855456310), (14, 37156405917641970500317839664, 650694181665), (22, 37210754462269394792114520240, 654720713505), (26, 37210754462269394792114520240, 654720709665), (28, 37156405917641970500317839664, 654715274070), (44, 106499129499650704325252907216, 590390567985), (52, 18641671564568686279485260400, 233339685015), (56, 18641671564568686279485260400, 302042384535), (112, 38476553242469033571011822368, 509361668865), (131, 38476553242469033571011822368, 588720178755), (352, 76789900963463207725092897120, 650793725985), (385, 76789900963463207725092897120, 654733226070), (448, 76902226135139506148126425312, 654820000545)]),
(18169313121315041376174448, [(7, 76789795738479210079374475744, 82213631640), (11, 76789791020724413228089541088, 78187552920), (13, 76789791020724413228089541088, 82214084760), (14, 38413686400785521381739529056, 215089635480), (22, 38413688759665171607296181088, 215089637640), (26, 38411270910331785358160266080, 150665128200), (28, 38411270910331785358160266080, 215089637640), (56, 37156405917641970500317839664, 646515536400), (88, 37156405917641970500317839664, 650793726480), (104, 18605386120092332048511828688, 211057743720), (112, 74348973341058272953169575984, 215025808980), (224, 76780105456291278679098458592, 590395736865), (304, 38394345955774428171098424160, 646515536385), (336, 38394345955774428171098424160, 650793726465), (352, 38441440938564313285489787616, 654820246305), (416, 76789776853624823881799762400, 590144078625), (448, 76789776853624823881799762400, 590395736865)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_60_ok : Part9_60.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_65 : List (ℕ × List Witness) := [
(145106819617268134932873328, [(7, 18587305328360703426877555504, 508959142425), (11, 106499129499650704325252907216, 144287225700), (13, 106499129499650704325252907216, 213005653860), (14, 74294607096779839499594465584, 517016203845), (22, 18587336202376995261842883408, 509037777705), (26, 122574206663855869759136351120, 627958679670), (28, 122574206663855869759136351120, 631985211510), (56, 38404017398144250641445061408, 443799374130), (88, 38404017398144250641445061408, 508223883570), (104, 38413759742736367241516581728, 509026181145), (112, 38413759745039958450916623200, 509041909785), (224, 153542078764468597481825305056, 581519290905), (259, 38411270953061938691370943264, 623365879365), (261, 38411270953061938691370943264, 623617537605), (262, 38448747617945598335088362080, 631922259525), (385, 153542059875004777065569812960, 588731647350)]),
(18169317733001128455930224, [(7, 76789791020724413228089541088, 78187095960), (11, 76789791020724413228089541088, 78438758040), (13, 76784950604302843809746584032, 86743479960), (14, 38446286086575878416137913056, 142863720600), (22, 38448703935911516465355457248, 142612003080), (26, 38448703935911516465355457248, 142863722760), (28, 18605401433124965280010568304, 652959105825), (56, 37210754462269394792114520240, 654568600080), (84, 37210754462269394792114520240, 654820196880), (112, 18605401433124965280010568304, 141804533400), (224, 76784950604302843809746584032, 582342673185), (304, 38448703935911516465355457248, 654568538625), (336, 38448703935911516465355457248, 654820258305), (352, 38446286086575878416137913056, 654820257825), (416, 76789791020724413228089541088, 590143829025), (448, 76789791020724413228089541088, 590395491105)]),
(18169322344687146950426992, [(3, 76789776853624823881799762400, 78187096440), (5, 76789776853624823881799762400, 82213628280), (6, 38413672233685932035449750368, 215089179000), (7, 76789795743090896097868972512, 82213628280), (9, 76780105456291278679098458592, 86743476600), (10, 38404000836352386832748446560, 154942859640), (11, 76789786307581302326713844192, 78438754680), (12, 38404000836352386832748446560, 223645559160), (13, 76789786307581302326713844192, 82716944760), (14, 38413681687642410480363832160, 215089547640), (15, 76789795752314268203443225056, 82213996920), (18, 38448711019461240907262100192, 142612010760), (20, 38448711019461240907262100192, 211063052040), (22, 38413688768888543712870433632, 215089583880), (24, 37210772161920403953892950064, 654820258320), (26, 38394309411549509422576075680, 155446581000), (28, 38394309411549509422576075680, 223897622280), (30, 38413635696380794183101612960, 215844558600), (40, 37174539806088267017615147088, 650793726480), (48, 37210772161920403953892950064, 211063052160), (56, 37174539806089392917521989744, 650793726480), (80, 38448711019461240907262100192, 517918175745), (96, 38404000836352386832748446560, 509109879585), (112, 38394309411549509422576075680, 509361795585), (129, 307047219769180458608876814816, 554893858455), (160, 76780105456291278679098458592, 578064237345), (192, 76789776853624823881799762400, 582342427425), (224, 76789786307581302326713844192, 582342673185), (272, 38448711019461240907262100192, 654820258305), (288, 38404000836352386832748446560, 646515278625), (304, 38394309411549509422576075680, 646263878145), (320, 38413672233685932035449750368, 650793468705), (336, 38413688768888543712870433632, 650793726465), (352, 38413681687642410480363832160, 650793714465), (368, 38413635696380794183101612960, 650290409985), (384, 76789776853624823881799762400, 590395491105), (416, 76789786307581302326713844192, 590395736865), (448, 76789795743090896097868972512, 590395491105), (480, 76789795752314268203443225056, 590395736865)]),
(18151621540756480565150128, [(7, 76789795741937974593262125472, 82213628295), (11, 38451121788701415428498326176, 142611974535), (13, 38451121788701415428498326176, 211063015815), (14, 76827263007124664702674600096, 215091644805), (22, 38413688767735622208263586592, 215089584135), (26, 38412479843068929083695727200, 150665074800), (28, 38412479843068929083695727200, 215089584240), (56, 18605403828966783547169735248, 453210542880), (73, 38448747617945598335088362080, 82216130640), (104, 18605386120092332048511828688, 210994817415), (176, 38394302309552970538215703456, 578033025330), (224, 38404000836352386832748446560, 590395736865), (304, 38394302309552970538215703456, 646484066610), (352, 38404000836352386832748446560, 654820246305), (400, 38413626233201013863918502816, 654537130290), (416, 76827290152805465190193627232, 654564393765), (448, 38413672233685932035449750368, 654820246305)]),
(18151604254744876425904592, [(7, 38413687581376016199243989952, 215089182360), (11, 38447495012394367145405776832, 142863267480), (13, 38447495012394367145405776832, 211565967000), (14, 38413678145866422428088861632, 215089612440), (22, 76827263007124664702674600096, 215084394885), (26, 38441440955858206223336669856, 142863722880), (28, 38441440955858206223336669856, 211566422400), (88, 37210772161920403953892950064, 650788287045), (112, 18605386101574725549903741664, 210994821510), (176, 38412443244584571655869465312, 578064495105), (208, 38411217807776019183294907296, 590395748865), (224, 38403964255161922342769066912, 590395736865), (304, 38412443244584571655869465312, 646515536385), (336, 38411217807776019183294907296, 654820258305), (352, 38403964255161922342769066912, 654820246305), (400, 38413633298232007006821843872, 654820258305), (416, 38413653344076026106281395040, 654568342305), (448, 38413645088005131547930723232, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_65_ok : Part9_65.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_70 : List (ℕ × List Witness) := [
(36285491549245789023207632, [(7, 38413686400785521381739529056, 215089182345), (11, 38446286086575878416137913056, 142863267465), (13, 38446286086575878416137913056, 211565966985), (14, 76827304319905054536483405920, 215848347525), (22, 38413642761483844645164975008, 215907436920), (26, 38411227271027856821638038432, 155509459320), (28, 38411227271027856821638038432, 223960500600), (88, 37156405917641970500317839664, 590390309445), (112, 37174502022406232353450852464, 215823771765), (176, 38412479843068929083695727200, 578064495105), (208, 38394345973068321108945306400, 582342685185), (224, 38441440955858206223336669856, 590395736865), (289, 38411270953061938691370943264, 646511342160), (352, 76780105473585171616945340832, 654820246305), (416, 38451130044772309986848997984, 590143832865), (448, 38451121788701415428498326176, 590395491105)]),
(36303200423697287681114192, [(7, 38413640400300603210208281504, 215844521880), (11, 38408809419388627563020452768, 155446544280), (13, 38408809419388627563020452768, 223897585560), (14, 76827271263195559261025271904, 215913359745), (22, 76827263007124664702674600096, 216165017985), (26, 38441440955858206223336669856, 159787280775), (28, 38441440955858206223336669856, 228238322055), (88, 18587305328360703426877555504, 654814818885), (112, 18587305328360703426877555504, 216157755495), (161, 38408809419388627563020452768, 577965917490), (224, 38441440955858206223336669856, 582338233125), (289, 38408809419388627563020452768, 646416958770), (352, 38441440955858206223336669856, 650789274405), (385, 38413640400300603210208281504, 654470022450), (416, 76827271263195559261025271904, 654568342305), (448, 76827263007124664702674600096, 654820000545)]),
(18151612325195477393310096, [(7, 38413678145866422428088861632, 215089182360), (11, 38413678145866422428088861632, 283791881880), (13, 38413678145866422428088861632, 288070071960), (14, 73109858605180564640961070016, 288316941720), (22, 76827271263195559261025271904, 215839369605), (26, 76827271263195559261025271904, 284290410885), (28, 76827271263195559261025271904, 288316942725), (97, 18587252254700031292990194592, 288316823670), (112, 37174504399730444122001932384, 288301214085), (176, 38412443261878464593716347552, 578064495105), (208, 38412443261878464593716347552, 582342685185), (224, 38394310557479175607930520352, 590395491105), (304, 38412443261878464593716347552, 646515536385), (336, 38412443261878464593716347552, 650793726465), (352, 38394310557479175607930520352, 654820000545), (400, 38413651007106458505479750432, 654820258305), (416, 38413653352146476707248800544, 654568342305), (448, 38413653352146476707248800544, 654820000545)]),
(36285499619696389990613136, [(7, 76827304319905054536483405920, 215848804485), (11, 76827304319905054536483405920, 284299845765), (13, 76827304319905054536483405920, 288326377605), (14, 76827309037659851387768340576, 288391984785), (22, 76827304319905054536483405920, 215914864785), (26, 76827304319905054536483405920, 284365906065), (28, 76827304319905054536483405920, 288392437905), (97, 37174504418248050620610019408, 288317081445), (112, 37174504418248050620610019408, 288384128865), (176, 38411270934543207392367641376, 578064495120), (208, 38411270934543207392367641376, 582342685200), (224, 76770451775902424882106794272, 590391296805), (289, 38411270934543207392367641376, 646511342160), (321, 38411270934543207392367641376, 650789532240), (352, 76770451775902424882106794272, 654820000545), (416, 76789794570569725981425074464, 654568342305), (448, 76789794570569725981425074464, 654820000545)]),
(18151613478116982000157136, [(3, 38442649864382802014757651392, 142863264135), (5, 38442649864382802014757651392, 211565963655), (6, 58240028531700692321337017280, 215084263815), (7, 38413682868232905297868293056, 215089179015), (9, 38442649864382802014757651392, 280017004935), (10, 58240028531700692321337017280, 283786963335), (11, 38413682868232905297868293056, 283791878535), (12, 58240028531700692321337017280, 288065153415), (13, 38413682868232905297868293056, 288070068615), (14, 68153258031617473299461637056, 288316873095), (15, 58220695181478689672549827520, 86743845255), (18, 76770451775902424882106794272, 142858426485), (20, 76770451775902424882106794272, 211561126005), (22, 76827253580838372805788500128, 215084341365), (24, 76770451775902424882106794272, 280012167285), (26, 76827253580838372805788500128, 283787040885), (28, 76827253580838372805788500128, 288065230965), (30, 76827309051494909511837089888, 288316889205), (33, 76770434049734080445602005472, 86738573430), (48, 35936563184460625548524421856, 646515536385), (80, 38411234336058849964541379488, 521944707585), (96, 38394292848604724109272613792, 521944449825), (112, 38412443263031386098323194592, 509361795585), (144, 38411234336058849964541379488, 590395748865), (160, 38394292848604724109272613792, 590395491105), (176, 38412443263031386098323194592, 578064495105), (192, 38413635643272025208590893984, 582342427425), (208, 38413652187698079222891053984, 582342685185), (224, 38413635661718839651044623264, 582342427425), (240, 38413653369442621444909335392, 581587710465), (272, 38411234336058849964541379488, 654820258305), (288, 38394292848604724109272613792, 654820000545), (304, 38412443263031386098323194592, 646515536385), (320, 38413635643272025208590893984, 650793468705), (336, 38413652187698079222891053984, 650793726465), (352, 38413635661718839651044623264, 650793468705), (368, 38413653369442621444909335392, 650290409985), (384, 38413635643272025208590893984, 654820000545), (400, 38413652187698079222891053984, 654820258305), (416, 38413635661718839651044623264, 654820000545), (432, 38413653369442621444909335392, 654568600065), (448, 38413654532738097424660104096, 654820000545), (464, 38413654548881320657713791904, 654820258305), (480, 38413654551184911867113833376, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_70_ok : Part9_70.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_75 : List (ℕ × List Witness) := [
(36285500772617894597460176, [(3, 38441440938564313285489787616, 142863263865), (5, 38441440938564313285489787616, 211565963385), (6, 76827290152805465190193627232, 215848347765), (7, 38413681687642410480363832160, 215089178745), (9, 38441440938564313285489787616, 280017004665), (10, 76827290152805465190193627232, 284299389045), (11, 38413681687642410480363832160, 283791878265), (12, 76827290152805465190193627232, 288325920885), (13, 38413681687642410480363832160, 288070068345), (14, 76827309042271537406262837344, 288325920885), (15, 76827309051494909511837089888, 288326289525), (18, 38403973716110168771712156576, 155509459335), (20, 38403973716110168771712156576, 223960500615), (22, 38413645122667086079987712928, 215907436935), (24, 38403973716110168771712156576, 288385010055), (26, 38413645122667086079987712928, 284358478215), (28, 38413645122667086079987712928, 288385010055), (30, 38413654567400051956717093792, 288385010055), (33, 18587305329512499031577559888, 288065161065), (48, 37174504418248050620610019408, 288385046640), (80, 38411270934543207392367641376, 517918175745), (96, 38431769549301007989840216736, 521944449825), (112, 38412443298844010335173378720, 509110137345), (144, 38411270934543207392367641376, 582342685185), (160, 38431769549301007989840216736, 590395491105), (176, 38412443298844010335173378720, 577561178625), (192, 76827253562391558363334770848, 582338233125), (208, 38413688786182436650717315872, 582342685185), (224, 76827253580838372805788500128, 582338233125), (240, 38413652224663624964348085152, 581587710480), (257, 38448747635239491272935244320, 654816064005), (288, 76770434067027973383448887712, 654820000545), (289, 38411270971508753133824672544, 646511342160), (320, 38451112343968309089158496928, 521944449825), (352, 38451112362415123531612226208, 521944449825), (384, 38451112343968309089158496928, 590395491105), (416, 38451112362415123531612226208, 590395491105), (448, 76789795751161346698836378016, 654820000545), (480, 76789795769608161141290107296, 654820000545)]),
(18169322353694380564906352, [(1, 76770434049734080445602005472, 86743488360), (2, 38431769532007115051993334496, 142863275880), (3, 38451112345121230593765343968, 142863275880), (4, 38431769532007115051993334496, 211565975400), (5, 38451112345121230593765343968, 211565975400), (6, 38413672242909304141024002912, 215089190760), (7, 76789795752314268203443225056, 82213640040), (8, 38431769532007115051993334496, 280017016680), (9, 38451112345121230593765343968, 280017016680), (10, 38413672242909304141024002912, 283791890280), (11, 76789795752314268203443225056, 86491830120), (12, 38413672242909304141024002912, 288070080360), (13, 76789795752314268203443225056, 86743488360), (14, 76827309051494909511837089888, 288324884325), (15, 76789795770761082645896954336, 86743488360), (16, 35935354294453635156199637920, 650290409985), (18, 38411234373024395705998410656, 155446769160), (20, 38411234373024395705998410656, 223897810440), (22, 38413652224663624964348085152, 215844746760), (24, 38411234373024395705998410656, 288322319880), (26, 38413652224663624964348085152, 284295788040), (28, 38413652224663624964348085152, 288322319880), (30, 38413654585846866399170823072, 288322319880), (32, 38431769532007115051993334496, 449215218465), (48, 38411234373024395705998410656, 452990349825), (64, 38431769532007115051993334496, 517917917985), (80, 38411234373024395705998410656, 521441391105), (96, 38413672242909304141024002912, 509109879585), (112, 38413652224663624964348085152, 509361795585), (128, 76770434049734080445602005472, 590395491105), (129, 307047219769184962208537739744, 555176974710), (160, 38451112345121230593765343968, 449215218465), (192, 38451112345121230593765343968, 517917917985), (224, 76789795752314268203443225056, 581587452705), (256, 38431769532007115051993334496, 654820000545), (272, 38411234373024395705998410656, 650290409985), (288, 38413672242909304141024002912, 646515278625), (304, 38413652224663624964348085152, 646263878145), (320, 38413672242909304141024002912, 650793468705), (336, 38413652224663624964348085152, 650290409985), (352, 76827309051494909511837089888, 650285957925), (368, 38413654585846866399170823072, 650290409985), (384, 38451112345121230593765343968, 654820000545), (416, 76789795752314268203443225056, 590143832865), (448, 76789795752314268203443225056, 590395491105), (480, 76789795770761082645896954336, 590395491105)]),
(18204740232922456727601520, [(3, 153654490271665073134321762528, 144039765315), (5, 38394345991587052407948608288, 78190253925), (6, 38394345991587052407948608288, 142614763365), (7, 38413688804701167949720617760, 142614763365), (9, 38394345991587052407948608288, 78441912165), (10, 38394345991587052407948608288, 142866421605), (11, 38413688804701167949720617760, 142866421605), (12, 18641653861458844571604271792, 654720713505), (13, 38394346010033866850402337568, 78441912165), (14, 38394346010033866850402337568, 142866421605), (15, 38413688823147982392174347040, 142866421605), (20, 18587336202376995261842883408, 650022765075), (24, 18587336202376995261842883408, 650022760980), (28, 18587351535158829886351491984, 650016867105), (36, 18587336202376995261842883408, 650290151955), (40, 18587336202376995261842883408, 650290147860), (44, 18587351535158829886351491984, 650285237025), (48, 18641653861458844571604271792, 172071544215), (52, 18587351535158829886351491984, 143935969125), (56, 18587351535158829886351491984, 143951697765), (60, 74348955633336745158141788400, 36899734305), (80, 38394345991587052407948608288, 521142280515), (96, 38394345991587052407948608288, 521393938755), (112, 38394346010033866850402337568, 521393938755), (129, 153542059875004777065569812960, 554657932695), (130, 153542059875004777065569812960, 558684464535), (131, 38526084916718508673763869408, 172137407895), (192, 153542059875004777065569812960, 582342427425), (272, 38394345991587052407948608288, 649991299395), (288, 38394345991587052407948608288, 650242957635), (304, 38394346010033866850402337568, 650242957635), (320, 153654490271665073134321762528, 650722165605), (336, 38413688804701167949720617760, 649991299395), (352, 38413688804701167949720617760, 650242957635), (368, 38413688823147982392174347040, 650242957635), (384, 153542059875004777065569812960, 590395491105), (448, 38526084916718508673763869408, 654820000545)]),
(18151612315064542895227312, [(7, 58220728210517998399979979712, 215090530200), (11, 73095309003125818569543058368, 78187464600), (13, 73095309003125818569543058368, 82214979480), (14, 58220718775008404628824851392, 215090530200), (28, 76780142054775636106924720480, 211561118085), (42, 76780142054775636106924720480, 142858353030), (56, 37174502022406232353450852464, 654820258320), (112, 28508906415858330149294342880, 210994878855), (176, 38408798772090908293039293280, 590144090130), (208, 38412436161034847213962822368, 582326944305), (224, 38412436161034847213962822368, 582342673185), (304, 38408798772090908293039293280, 654568599570), (336, 38412436161034847213962822368, 650777985585), (352, 38412436161034847213962822368, 650793714465), (400, 38413643906262841125726225248, 654804517425), (416, 38413643906262841125726225248, 654820246305), (448, 38413653341772434896881353568, 654820000545)]),
(18151628456035976135197104, [(7, 38451148934382215916017353312, 211063015815), (11, 76780142054775636106924720480, 82213996935), (13, 38451148934382215916017353312, 82719410565), (14, 76780142054775636106924720480, 211568429445), (28, 38394345991587052407948608288, 223645964295), (42, 18587284093854615207962100528, 652959105825), (56, 106499129499650704325252907216, 82764528000), (67, 38394345991587052407948608288, 78189598725), (98, 106499129499650704325252907216, 211112319360), (176, 38448703935911516465355457248, 573754704195), (224, 38448703935911516465355457248, 582342673185), (304, 38448703935911516465355457248, 642205745475), (352, 38448703935911516465355457248, 650793714465), (400, 38413688759665171607296181088, 654285218115), (416, 38413642761483844645164975008, 654568342305), (448, 38413688759665171607296181088, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_75_ok : Part9_75.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_80 : List (ℕ × List Witness) := [
(18166956549761892656464240, [(7, 76827267721420697108657144032, 142611605400), (11, 76827267721420697108657144032, 142863267480), (13, 76822427304999127690314186976, 78439211160), (14, 76822427304999127690314186976, 142863720600), (28, 122574239720565365034594485136, 641884096545), (56, 106499129499650704325252907216, 645661917720), (84, 106499129499650704325252907216, 649939124760), (112, 37174502022406232353450852464, 141804533400), (131, 38413759742736367241516581728, 143951681385), (224, 18714189698868350204657746608, 172134455190), (304, 38412479843068929083695727200, 645713109300), (336, 38412479843068929083695727200, 649991299395), (352, 38408809419388627563020452768, 650290152225), (416, 38408853058692556099542680416, 646515274785), (448, 38408853058692556099542680416, 650793468705)]),
(18151604252495275635458512, [(7, 38447537504613456192019039168, 215089182360), (11, 73109816112961475594347807680, 142863267480), (13, 68124239089292009228215452608, 211567007640), (14, 68124239089292009228215452608, 215845197720), (28, 76817582156987562559666061536, 223892371845), (35, 76827253554321107762367365344, 142606694790), (88, 74348973341058272953169575984, 654802362630), (112, 18605403810449177048561648224, 521944707600), (176, 38403963068812449501730997088, 589860962835), (208, 38411217807776019183294907296, 582326690115), (224, 38403964252858331133369025440, 590395736865), (304, 38403963068812449501730997088, 654285472275), (336, 38411217807776019183294907296, 650777731395), (352, 38403964252858331133369025440, 654820246305), (400, 38413633298232007006821843872, 654804263235), (416, 38413626214682282564915200928, 654820000545), (448, 38413645085701540338530681760, 654820000545)]),
(18151613475867381209711056, [(3, 68153210807808388814884242368, 142858348935), (5, 68143548845984296920727618496, 211561109895), (6, 68143548845984296920727618496, 215839299975), (7, 38442697088191886499335046080, 215089179015), (9, 68143548845984296920727618496, 280012151175), (10, 68143548845984296920727618496, 284290341255), (11, 38442697088191886499335046080, 283791878535), (12, 68153210807808388814884242368, 288316873095), (13, 38442697088191886499335046080, 86744521095), (14, 38442697088191886499335046080, 155447220615), (15, 58240037994880472640520127424, 288323078535), (20, 76770434067027973383448887712, 215084341365), (24, 76770434067027973383448887712, 283787040885), (28, 76827253563544479867941617888, 288316889205), (33, 76770434067027973383448887712, 86738573430), (34, 76770434067027973383448887712, 155441272950), (35, 76827253563544479867941617888, 142858360950), (48, 37174504399730444122001932384, 654820258320), (80, 38394292846301132899872572320, 521928712515), (96, 38394292846301132899872572320, 521944449825), (112, 38412444439015824396901057120, 521944707600), (144, 38394292846301132899872572320, 590379753795), (160, 38394292846301132899872572320, 590395491105), (176, 38412444439015824396901057120, 590395748880), (192, 38413635640968433999190852512, 582342427425), (208, 38413635659415248441644581792, 582326690115), (224, 38413635659415248441644581792, 582342427425), (240, 38413653364835439026075763552, 582342685200), (272, 38394292846301132899872572320, 654804263235), (288, 38394292846301132899872572320, 654820000545), (304, 38412444439015824396901057120, 654820258320), (320, 38413635640968433999190852512, 650793468705), (336, 38413635659415248441644581792, 650777731395), (352, 38413635659415248441644581792, 650793468705), (368, 38413653364835439026075763552, 650793726480), (384, 38413635640968433999190852512, 654820000545), (400, 38413635659415248441644581792, 654804263235), (416, 38413635659415248441644581792, 654820000545), (432, 38413653364835439026075763552, 654820258320), (448, 38413654530434506215260062624, 654820000545), (464, 38413654548881320657713791904, 654804263235), (480, 38413654548881320657713791904, 654820000545)]),
(18151628463917309842833808, [(7, 76817582156987562559666061536, 223899683205), (11, 76817582156987562559666061536, 288324192645), (13, 76827253554321107762367365344, 288072534405), (14, 76827253554321107762367365344, 288324192645), (28, 153654490271665073134321762528, 289264764705), (35, 18587275829721151382351659920, 652959105825), (67, 18641653861458844571604271792, 650788553505), (97, 74294607096779839499594465584, 650789405445), (98, 74294607096779839499594465584, 650790388485), (176, 38408853058692556099542680416, 589860835395), (224, 38394345973068321108945306400, 590395491105), (304, 38408853058692556099542680416, 654285344835), (352, 38394345973068321108945306400, 654820000545), (400, 153654506799947903915568234720, 654247469415), (416, 38413640400300603210208281504, 654536876355), (448, 38413688767735622208263586592, 654820000545)]),
(119701692747681440876347792, [(7, 122574206663855869759136351120, 652959105825), (11, 122574206663855869759136351120, 652959101985), (13, 122574206663855869759136351120, 515552715075), (14, 122574206663855869759136351120, 515552711235), (28, 122574239720565365034594485136, 515552715075), (35, 122574239720565365034594485136, 652959105825), (67, 38448747611028069238727869024, 490003781955), (97, 38404017398144250641445061408, 507116542275), (98, 38404017398144250641445061408, 507368200515), (176, 38476553242469033571011822368, 572968157985), (224, 153542076403287607846816285152, 581465817945), (268, 38448747611028069238727869024, 636552767265), (276, 38404017398144250641445061408, 640830957345), (280, 38404017398144250641445061408, 641082615585), (400, 153542076403287607846816285152, 589822959975)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_80_ok : Part9_80.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_85 : List (ℕ × List Witness) := [
(18150423662000458130997616, [(7, 38449955356252685450636624832, 215089182825), (11, 75585696191532236144682402752, 142863267945), (13, 38449945920743091679481496512, 211063080585), (14, 38449945920743091679481496512, 215089612905), (28, 76822427304999127690314186976, 223892498325), (88, 18605401433124965280010568304, 650022756660), (112, 33460666572999851798109782752, 646263877650), (176, 28508922928000189497300845280, 654537130785), (208, 33460666572999851798109782752, 654820257825), (224, 18605402613716584897910244064, 215021353350), (304, 38412422007774890028463719136, 646263877650), (336, 38408798772090908293039293280, 650777732145), (352, 38412436161034847213962822368, 646263620370), (400, 38412422007774890028463719136, 654820257825), (416, 38412443237667042559508972256, 654568342305), (448, 38412436161034847213962822368, 654820000545)]),
(18150430579529554491490672, [(7, 38449945920743091679481496512, 211062650505), (11, 38449945920743091679481496512, 279765350025), (13, 75585738683751325191295665088, 86738691465), (14, 75588147099880960678758122432, 288317011545), (28, 76827267721420697108657144032, 288065284245), (98, 106499147208525155823910813776, 650192684085), (112, 18605403810449177048561648224, 650242954290), (176, 28508906415858330149294342880, 449183753265), (208, 28508906415858330149294342880, 517902181425), (224, 18605386101574725549903741664, 280012101480), (304, 38403963068812449501730997088, 646483813425), (336, 38403963068812449501730997088, 650777732145), (352, 38412444425176192373280899680, 650290152210), (400, 38412417285408407021513769696, 654804263985), (416, 38412443244584571655869465312, 654568342305), (448, 38412443244584571655869465312, 654820000545)]),
(18151612324071776509706672, [(3, 73104970964949910463699682240, 142858352280), (5, 73095309003125818569543058368, 82208712600), (6, 73095309003125818569543058368, 150659757720), (7, 38447532791470345290643342272, 215089182360), (9, 73095309003125818569543058368, 86486902680), (10, 73095309003125818569543058368, 154937947800), (11, 38447532791470345290643342272, 283791881880), (12, 73109816112961475594347807680, 288316941720), (13, 73105018188758994948277076928, 86738622360), (14, 73105018188758994948277076928, 155441387160), (15, 38442687661905594602448946112, 283792335000), (20, 76780105473585171616945340832, 215084394885), (24, 76780105473585171616945340832, 283787094405), (28, 76827263008277586207281447136, 288316942725), (34, 76780105456291278679098458592, 142858353030), (48, 18605386101574725549903741664, 646483809330), (65, 76780105456291278679098458592, 78433839495), (80, 18605386101574725549903741664, 650777732145), (96, 18587269927761858554797917024, 654820000545), (112, 33460683103588525588570014432, 650290409505), (144, 38394291662255251268234543968, 590379754545), (160, 38412426716301740874622993120, 578064237330), (176, 38412426730141372898243150560, 578032768050), (192, 38412426716301740874622993120, 582342427425), (208, 38412426730141372898243150560, 582326690865), (224, 38394310556328505903137325920, 590395491105), (240, 38412443260730046688703382240, 581587709985), (272, 38394291662255251268234543968, 654804263985), (288, 38412426716301740874622993120, 646515278610), (304, 38412426730141372898243150560, 646483809330), (320, 38412426716301740874622993120, 650793468705), (336, 38412426730141372898243150560, 650777732145), (352, 38394310556328505903137325920, 654820000545), (368, 38412443260730046688703382240, 650290409505), (384, 38413634461529734786386396000, 654820000545), (400, 38413634475369366810006553440, 654804263985), (416, 38413653350995807002455606112, 654568342290), (432, 38413653364835439026075763552, 654568599570), (448, 38413653350995807002455606112, 654820000545), (464, 38413653364835439026075763552, 654820257825), (480, 38413653369442621444909335392, 654820000545)]),
(18142159537578981787648464, [(7, 76827272439175493959942078688, 142611613590), (11, 76827267721420697108657144032, 142612131990), (13, 38451163101481805262307132000, 211063173270), (14, 38451163101481805262307132000, 215089705110), (28, 38448747611028069238727869024, 215089707270), (35, 38413759745039958450916623200, 143399082105), (88, 37156405917641970500317839664, 521173737780), (152, 37156405917641970500317839664, 589876437300), (200, 18605403828966783547169735248, 654819996180), (208, 37210772161920403953892950064, 150599206740), (224, 106499147208525155823910813776, 215118076020), (336, 38448711019461240907262100192, 641969692995), (352, 38394345948856899074737931104, 650290397985), (400, 38448711019461240907262100192, 642221351235), (416, 38394345948856899074737931104, 654568588065), (448, 38403973716110168771712156576, 654820000545)]),
(18149243087303423694291408, [(7, 38451163101481805262307132000, 211062651030), (11, 76822427304999127690314186976, 78438758550), (13, 38451163101481805262307132000, 82718001045), (14, 76822427304999127690314186976, 223898273685), (28, 38404017398144250641445061408, 223646087430), (35, 38404017398144250641445061408, 78188611845), (88, 18641671564568686279485260400, 641969692980), (162, 18641671564568686279485260400, 646515278610), (208, 18605401433124965280010568304, 82680646005), (224, 18605401433124965280010568304, 210994821510), (336, 38411270910331785358160266080, 650022756675), (352, 38448703935911516465355457248, 646263620385), (400, 38448703935911516465355457248, 642221351235), (416, 38411270910331785358160266080, 654568342305), (448, 38411227271027856821638038432, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_85_ok : Part9_85.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
def Part9_90 : List (ℕ × List Witness) := [
(18151604270544858517029328, [(3, 76827253554321107762367365344, 142611609990), (5, 38451148934382215916017353312, 211062651270), (6, 38451148934382215916017353312, 215089183110), (7, 76827272443787179978436575456, 142611609990), (9, 76780142054775636106924720480, 86491822470), (10, 76780142054775636106924720480, 154942863750), (11, 76827263008277586207281447136, 142863268230), (12, 76817582156987562559666061536, 223898270085), (13, 76789822906065659754540106080, 211567016325), (14, 76789822906065659754540106080, 215845206405), (15, 76827272453010552084010828000, 142612040070), (20, 38448747617945598335088362080, 215089649670), (24, 18587305328360703426877555504, 654300946740), (28, 38394346010033866850402337568, 223897688070), (33, 38411270953061938691370943264, 78188615685), (34, 38411270953061938691370943264, 142613125125), (35, 38413688804701167949720617760, 142613125125), (72, 18605386120092332048511828688, 650793464340), (80, 74348973341058272953169575984, 142612076640), (88, 18605439216808125844081705584, 650022756660), (96, 106499147208525155823910813776, 215122139520), (144, 38394345955774428171098424160, 589876437315), (160, 38394345948856899074737931104, 590143832865), (192, 38394302309552970538215703456, 590395491105), (208, 38394309411549509422576075680, 590379753795), (224, 38403964289823876874826056608, 582342427425), (272, 38394345955774428171098424160, 654300946755), (288, 38394345948856899074737931104, 654568342305), (320, 38394302309552970538215703456, 654820000545), (336, 38394309411549509422576075680, 654804263235), (352, 38403964289823876874826056608, 650793468705), (384, 38413626233201013863918502816, 654820000545), (400, 38413688768888543712870433632, 654300946755), (416, 38413688761971014616509940576, 654568342305), (448, 38413645122667086079987712928, 654820000545), (464, 38413652224663624964348085152, 654804263235), (480, 38413635696380794183101612960, 654820246305)]),
(18151613493916964091281872, [(1, 76807910750430364326169608416, 78438766710), (2, 76807910750430364326169608416, 142863276150), (3, 76827253563544479867941617888, 142863276150), (4, 76807910750430364326169608416, 223898278005), (5, 76789813461332553415200276832, 211567024245), (6, 76789813461332553415200276832, 215845214325), (7, 76827272453010552084010828000, 142611617910), (8, 76807910750430364326169608416, 288322787445), (9, 76789813461332553415200276832, 280018065525), (10, 76789813461332553415200276832, 284296255605), (11, 76827272453010552084010828000, 142863276150), (12, 76827253563544479867941617888, 288322787445), (13, 76827272453010552084010828000, 288071129205), (14, 76827272453010552084010828000, 288322787445), (15, 76827272471457366526464557280, 288322787445), (16, 18587252254700031292990194592, 654804263235), (20, 38411270971508753133824672544, 223897814790), (24, 38411270971508753133824672544, 288322324230), (28, 38413688823147982392174347040, 288322324230), (32, 18587252254700031292990194592, 654820000545), (33, 38411270971508753133824672544, 78440400645), (34, 38411270971508753133824672544, 142864910085), (35, 38413688823147982392174347040, 142864910085), (64, 38394292864819864198875874208, 521944449825), (80, 38394292883266678641329603488, 521928712515), (96, 38394292883266678641329603488, 521944449825), (128, 38394292864819864198875874208, 590395491105), (144, 38394292883266678641329603488, 590379753795), (160, 38394292883266678641329603488, 590395491105), (192, 38413635677933979740647883680, 582342427425), (208, 38413635696380794183101612960, 582326690115), (224, 38413635696380794183101612960, 582342427425), (256, 38394292864819864198875874208, 654820000545), (272, 38394292883266678641329603488, 654804263235), (288, 38394292883266678641329603488, 654820000545), (320, 38413635677933979740647883680, 650793468705), (336, 38413635696380794183101612960, 650777731395), (352, 38413635696380794183101612960, 650793468705), (384, 38413635677933979740647883680, 654820000545), (400, 38413635696380794183101612960, 654804263235), (416, 38413635696380794183101612960, 654820000545), (448, 38413654567400051956717093792, 654820000545), (464, 38413654585846866399170823072, 654804263235), (480, 38413654585846866399170823072, 654820000545)]),
(18150430577282152707572080, [(3, 75585696191532236144682402752, 142858410105), (5, 75585696191532236144682402752, 211561175145), (6, 75585696191532236144682402752, 215839430505), (7, 75585733970608214289919968192, 215084271465), (9, 75585696191532236144682402752, 280012220505), (10, 75585696191532236144682402752, 284290475865), (11, 75585733970608214289919968192, 283787036505), (12, 75585696191532236144682402752, 288317011545), (13, 75585733970608214289919968192, 288065291865), (14, 75585733970608214289919968192, 288317011545), (15, 73105008762472703051390976960, 288325330185), (24, 76784950604302843809746584032, 288317011605), (36, 76784950604302843809746584032, 223892501910), (48, 18605402613716584897910244064, 645728837955), (66, 76784950604302843809746584032, 155441456535), (80, 18605402613716584897910244064, 650022760770), (96, 18605402613716584897910244064, 650290151730), (112, 18605402632163399340363973344, 650242954290), (129, 76784950604302843809746584032, 86738691480), (144, 18605402613716584897910244064, 654300951105), (160, 18605402613716584897910244064, 654568342065), (176, 18605402632163399340363973344, 654536877105), (192, 18605402613716584897910244064, 654820000545), (208, 18605402632163399340363973344, 654804268065), (224, 18605402632163399340363973344, 654820000545), (240, 37173291929839131496207319520, 581587698465), (272, 38412424352817160030180442848, 642221355540), (288, 38412424352817160030180442848, 646515278355), (304, 38412443242283232246249652960, 645728837955), (320, 38412424352817160030180442848, 650793468690), (336, 38412443242283232246249652960, 650022760770), (352, 38412443242283232246249652960, 650290151730), (368, 38412443260730046688703382240, 650242954290), (384, 38412424352817160030180442848, 654820000545), (400, 38412443242283232246249652960, 654300951105), (416, 38412443242283232246249652960, 654568342065), (432, 38412443260730046688703382240, 654536877105), (448, 38412443242283232246249652960, 654820000545), (464, 38412443260730046688703382240, 654804268065), (480, 38412443260730046688703382240, 654820000545)])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem Part9_90_ok : Part9_90.all (fun z => scan 9 18 z.1 level10 z.2) = true := by decide +kernel
end Scan

/- Finite witnesses for minimum-degree extension. -/
namespace Scan
lemma combineAllParts {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  rw [List.all_append,ha,hb]
  rfl
def data0 := Part0_00
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok0 : data0.all (fun z => scan 0 0 z.1 level1 z.2) = true := by
  exact Part0_00_ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys0 : data0.map Prod.fst = level0 := by decide +kernel
def data1 := Part1_00
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok1 : data1.all (fun z => scan 1 1 z.1 level2 z.2) = true := by
  exact Part1_00_ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys1 : data1.map Prod.fst = level1 := by decide +kernel
def data2 := Part2_00
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok2 : data2.all (fun z => scan 2 2 z.1 level3 z.2) = true := by
  exact Part2_00_ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys2 : data2.map Prod.fst = level2 := by decide +kernel
def data3 := Part3_00
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok3 : data3.all (fun z => scan 3 3 z.1 level4 z.2) = true := by
  exact Part3_00_ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys3 : data3.map Prod.fst = level3 := by decide +kernel
def data4 := Part4_00
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok4 : data4.all (fun z => scan 4 5 z.1 level5 z.2) = true := by
  exact Part4_00_ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys4 : data4.map Prod.fst = level4 := by decide +kernel
def data5 := Part5_00
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok5 : data5.all (fun z => scan 5 7 z.1 level6 z.2) = true := by
  exact Part5_00_ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys5 : data5.map Prod.fst = level5 := by decide +kernel
def data6 := Part6_00
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok6 : data6.all (fun z => scan 6 9 z.1 level7 z.2) = true := by
  exact Part6_00_ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys6 : data6.map Prod.fst = level6 := by decide +kernel
def data7 := Part7_00 ++ Part7_10
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok7 : data7.all (fun z => scan 7 12 z.1 level8 z.2) = true := by
  exact (combineAllParts Part7_00_ok Part7_10_ok)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys7 : data7.map Prod.fst = level7 := by decide +kernel
def data8 := Part8_00 ++ Part8_05 ++ Part8_10 ++ Part8_15 ++ Part8_20 ++ Part8_25 ++ Part8_30 ++ Part8_35
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok8 : data8.all (fun z => scan 8 15 z.1 level9 z.2) = true := by
  exact (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts Part8_00_ok Part8_05_ok) Part8_10_ok) Part8_15_ok) Part8_20_ok) Part8_25_ok) Part8_30_ok) Part8_35_ok)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys8 : data8.map Prod.fst = level8 := by decide +kernel
def data9 := Part9_00 ++ Part9_05 ++ Part9_10 ++ Part9_15 ++ Part9_20 ++ Part9_25 ++ Part9_30 ++ Part9_35 ++ Part9_40 ++ Part9_45 ++ Part9_50 ++ Part9_55 ++ Part9_60 ++ Part9_65 ++ Part9_70 ++ Part9_75 ++ Part9_80 ++ Part9_85 ++ Part9_90
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem ok9 : data9.all (fun z => scan 9 18 z.1 level10 z.2) = true := by
  exact (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts (combineAllParts Part9_00_ok Part9_05_ok) Part9_10_ok) Part9_15_ok) Part9_20_ok) Part9_25_ok) Part9_30_ok) Part9_35_ok) Part9_40_ok) Part9_45_ok) Part9_50_ok) Part9_55_ok) Part9_60_ok) Part9_65_ok) Part9_70_ok) Part9_75_ok) Part9_80_ok) Part9_85_ok) Part9_90_ok)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem keys9 : data9.map Prod.fst = level9 := by decide +kernel
end Scan

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows00 : List Row := [
  ⟨157371937163517915633002873728, [(15, 1), (896, 4)], [896, 127, 240]⟩,
  ⟨157294584505380746402538062720, [(63, 2), (127, 1), (768, 2), (896, 1)], [896, 448, 127, 224]⟩,
  ⟨157352613239869872307300074368, [(15, 1), (896, 4)], [896, 127, 272, 224]⟩,
  ⟨157371956052983987849072083840, [(31, 1), (896, 3)], [896, 127, 224]⟩,
  ⟨78066459179896576595526026112, [(127, 1)], [127, 960]⟩,
  ⟨117680541026748094998700229504, [(127, 1)], [896, 544, 127, 448]⟩,
  ⟨157294622284456724547775628160, [(127, 1)], [896, 127, 448]⟩,
  ⟨137526267576977420136227931008, [(15, 1), (896, 4)], [896, 288, 127, 528, 192]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows00_ok : Rows00.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows01 : List Row := [
  ⟨157333308205544067484567339904, [(31, 1), (896, 3)], [896, 127, 288, 192]⟩,
  ⟨157371993832059965994309649280, [(63, 1), (896, 2)], [896, 127, 192]⟩,
  ⟨157372069537497644498309481344, [(127, 1), (896, 1)], [127, 896]⟩,
  ⟨78066421401973519954895307712, [(63, 1), (896, 1)], [63, 960, 126, 224]⟩,
  ⟨156056644467248287632245785024, [(63, 3), (126, 1), (769, 2), (896, 2)], [896, 448, 513, 63, 126, 224]⟩,
  ⟨156132807089031914449605099712, [(897, 1)], [769, 63, 126, 224, 896]⟩,
  ⟨78066458000457877382721569600, [(960, 1)], [63, 129, 960, 126]⟩,
  ⟨156056681065732645060072046912, [(63, 1), (126, 1), (127, 1), (768, 2)], [63, 641, 896, 448, 126]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows01_ok : Rows01.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows02 : List Row := [
  ⟨78066459181049498100132873152, [(960, 1)], [63, 960, 126]⟩,
  ⟨156056682246324265777483350464, [(126, 1), (513, 1), (960, 2)], [63, 513, 896, 448, 126]⟩,
  ⟨78066402514813290748039857088, [(15, 1), (896, 1), (960, 1)], [960, 63, 124, 240]⟩,
  ⟨78066419043096121529286329280, [(63, 1), (768, 1), (960, 1)], [960, 63, 162, 124, 224]⟩,
  ⟨78027735777763464454366757824, [(63, 2), (513, 2), (896, 1)], [960, 480, 63, 124]⟩,
  ⟨78047078591165247422337057728, [(3, 1), (63, 2), (896, 2)], [960, 336, 63, 124, 224]⟩,
  ⟨78066421404279362964109067200, [(3, 1), (63, 2), (896, 2)], [960, 63, 124, 224]⟩,
  ⟨78066455641580478957112591168, [(960, 1)], [63, 131, 960, 124]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows02_ok : Rows02.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows03 : List Row := [
  ⟨78027771195656201164781585344, [(63, 1), (896, 1)], [960, 352, 63, 124, 130]⟩,
  ⟨78064038970532870416174220224, [(125, 1), (960, 1)], [63, 386, 960, 124]⟩,
  ⟨78065247896352485045349188288, [(960, 1)], [257, 63, 130, 960, 124]⟩,
  ⟨78066456822172099674523894720, [(960, 1)], [63, 130, 960, 124]⟩,
  ⟨78066459183355341109346632640, [(960, 1)], [63, 960, 124]⟩,
  ⟨78066493567942179315874857792, [(960, 1)], [832, 896, 63, 163, 124]⟩,
  ⟨78027845720502258951370113856, [(61, 2), (131, 2), (159, 1), (864, 1), (896, 4), (960, 2)], [832, 896, 352, 63, 124, 131]⟩,
  ⟨78064113495378928202762748736, [(125, 1), (960, 1)], [63, 131, 386, 832, 124, 896]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows03_ok : Rows03.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows04 : List Row := [
  ⟨78066531347018157461112423232, [(124, 1), (131, 1), (960, 4)], [63, 131, 832, 896, 124]⟩,
  ⟨78140276117162555020122063424, [(63, 7), (124, 10), (387, 5), (576, 23), (896, 14)], [387, 63, 896, 576, 124]⟩,
  ⟨78066393074692010889804972992, [(7, 4), (768, 3), (960, 6)], [960, 63, 248]⟩,
  ⟨78066397797058493896754922432, [(15, 2), (63, 2), (768, 3), (960, 2)], [960, 63, 180, 120, 240]⟩,
  ⟨78027716892909078256792044480, [(7, 1), (31, 3), (768, 3), (960, 3)], [960, 480, 63, 120, 240]⟩,
  ⟨78056731112868059458258797504, [(7, 1), (63, 3), (768, 3)], [960, 328, 63, 120, 240]⟩,
  ⟨78061566816146518249567093696, [(11, 1), (15, 3), (768, 3), (960, 6)], [960, 260, 63, 120, 240]⟩,
  ⟨78066402519424976766534353856, [(15, 2), (31, 2), (768, 3), (960, 4)], [960, 63, 120, 240]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows04_ok : Rows04.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows05 : List Row := [
  ⟨78066414325341324678001394624, [(31, 1), (768, 1), (960, 2)], [960, 63, 166, 120, 224]⟩,
  ⟨78027731060008667603081823168, [(31, 1), (896, 1)], [960, 480, 63, 164, 120]⟩,
  ⟨78047073873410450571052123072, [(11, 4), (63, 4), (848, 1), (896, 6), (960, 3)], [960, 336, 63, 120, 164, 224]⟩,
  ⟨78061580983246107595856872384, [(59, 2), (63, 2), (515, 2), (768, 2), (900, 1), (960, 3)], [960, 388, 63, 164, 120, 224]⟩,
  ⟨78063998834885336854474458048, [(7, 1), (31, 4), (513, 2), (896, 3), (960, 5)], [258, 960, 63, 164, 120, 224]⟩,
  ⟨78066416686524566112824132544, [(7, 1), (31, 2), (768, 1), (896, 1), (960, 3)], [960, 63, 164, 120, 224]⟩,
  ⟨38413654524666520923785855936, [(7, 2), (31, 3), (960, 6)], [992, 63, 120]⟩,
  ⟨58220695153808503124521845696, [(31, 1), (896, 1)], [960, 592, 480, 63, 120]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows05_ok : Rows05.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows06 : List Row := [
  ⟨78027735782375150472861254592, [(31, 1), (896, 1)], [960, 480, 63, 120]⟩,
  ⟨68143558281493890691882746816, [(7, 1), (63, 3), (896, 3)], [960, 336, 584, 63, 120, 224]⟩,
  ⟨78047078595776933440831554496, [(7, 1), (63, 3), (896, 3)], [960, 336, 63, 120, 224]⟩,
  ⟨78066421408891048982603563968, [(7, 1), (63, 3), (896, 3)], [960, 63, 120, 224]⟩,
  ⟨78066450923825682105827656512, [(960, 1)], [63, 135, 960, 120]⟩,
  ⟨78027766477901404313496650688, [(31, 1), (513, 2), (960, 2)], [960, 352, 63, 120, 134]⟩,
  ⟨78061616401138844306271699904, [(123, 1), (960, 1)], [960, 388, 63, 134, 120]⟩,
  ⟨78065243178597688194064253632, [(960, 1)], [257, 63, 960, 120, 134]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows06_ok : Rows06.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows07 : List Row := [
  ⟨78066452104417302823238960064, [(960, 1)], [960, 63, 134, 120]⟩,
  ⟨38413687581376016199243989952, [(31, 1), (896, 1)], [864, 63, 120, 960, 132]⟩,
  ⟨58220728210517998399979979712, [(3, 1), (63, 2), (896, 2)], [960, 352, 592, 63, 120, 132]⟩,
  ⟨78027768839084645748319388608, [(3, 1), (63, 2), (896, 2)], [960, 352, 63, 120, 132]⟩,
  ⟨38447537504613456192019039168, [(63, 1), (900, 1)], [960, 608, 63, 388, 120]⟩,
  ⟨73109858605180564640961070016, [(63, 1), (900, 1)], [63, 900, 960, 120]⟩,
  ⟨75585738683751325191295665088, [(63, 1), (900, 1)], [960, 514, 63, 388, 120]⟩,
  ⟨78061618762322085741094437824, [(123, 1), (960, 1)], [960, 63, 388, 120]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows07_ok : Rows07.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows08 : List Row := [
  ⟨38449955356252685450636624832, [(63, 3), (133, 1), (259, 1), (896, 2), (960, 1)], [258, 960, 608, 63, 120, 132]⟩,
  ⟨76826096574675934724812898752, [(960, 1)], [63, 513, 258, 960, 120, 132]⟩,
  ⟨78064036613961314999712023488, [(960, 1)], [63, 258, 960, 120, 132]⟩,
  ⟨78066454465600544258061697984, [(960, 1)], [960, 63, 132, 120]⟩,
  ⟨78066459187967027127841129408, [(7, 1), (960, 3)], [960, 63, 120]⟩,
  ⟨78027841002747462100085179200, [(120, 1), (135, 1), (159, 6), (896, 6), (960, 5)], [832, 896, 352, 63, 120, 135]⟩,
  ⟨78066526629263360609827488576, [(120, 1), (135, 1), (960, 5)], [63, 135, 832, 896, 120]⟩,
  ⟨78008374089018334820594287552, [(31, 1), (63, 1), (512, 3)], [960, 63, 496]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows08_ok : Rows08.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows09 : List Row := [
  ⟨38413635644423820813290898368, [(31, 2), (768, 1), (960, 1)], [992, 63, 240]⟩,
  ⟨58220676273565803014026888128, [(31, 1), (47, 1), (63, 2), (768, 3)], [960, 480, 720, 63, 240]⟩,
  ⟨78027716902132450362366297024, [(31, 4), (768, 3), (960, 2)], [960, 480, 63, 240]⟩,
  ⟨38442649864382802014757651392, [(7, 1), (31, 3), (768, 3), (960, 3)], [960, 264, 736, 63, 240]⟩,
  ⟨68153210807808388814884242368, [(63, 1), (776, 1)], [63, 776, 960, 240]⟩,
  ⟨73104970964949910463699682240, [(3, 1), (15, 2), (768, 2), (960, 4)], [960, 264, 516, 63, 240]⟩,
  ⟨78056731122091431563833050048, [(7, 1), (15, 3), (768, 3), (960, 6)], [960, 264, 63, 240]⟩,
  ⟨78066402528648348872108606400, [(15, 4), (768, 3), (960, 6)], [960, 63, 240]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows09_ok : Rows09.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows10 : List Row := [
  ⟨78008383533751441159934116800, [(15, 1), (31, 1), (512, 1), (640, 1), (960, 2)], [960, 63, 368, 480, 168]⟩,
  ⟨78022890643587098184738866112, [(31, 1), (960, 1)], [960, 63, 292, 480, 112, 168]⟩,
  ⟨38413645089156927152630727616, [(31, 1), (960, 1)], [992, 63, 168, 112]⟩,
  ⟨78027726346865556701706126272, [(31, 1), (960, 1)], [960, 480, 63, 168, 112]⟩,
  ⟨78037397753710422361400869824, [(7, 2), (63, 3), (512, 6), (960, 3)], [960, 63, 280, 392, 168, 336, 112, 224]⟩,
  ⟨38432987902558710120601027520, [(31, 1), (896, 1)], [960, 336, 736, 63, 168, 112]⟩,
  ⟨58240028531700692321337017280, [(47, 1), (832, 1)], [848, 63, 112, 168, 960, 224]⟩,
  ⟨68143548845984296920727618496, [(7, 1), (63, 3), (768, 3)], [960, 336, 648, 63, 168, 112, 224]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows10_ok : Rows10.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows11 : List Row := [
  ⟨73095309003125818569543058368, [(31, 1), (47, 1), (848, 1), (896, 1), (960, 1)], [960, 516, 336, 63, 112, 168, 224]⟩,
  ⟨78047069160267339669676426176, [(31, 1), (47, 1), (848, 1), (896, 1), (960, 1)], [960, 336, 63, 112, 168, 224]⟩,
  ⟨38447495012394367145405776832, [(31, 1), (960, 1)], [960, 260, 736, 63, 168, 112]⟩,
  ⟨73109816112961475594347807680, [(59, 1), (772, 1), (960, 1)], [63, 772, 112, 960, 224, 168]⟩,
  ⟨75585696191532236144682402752, [(31, 1), (960, 1)], [960, 260, 514, 63, 168, 112, 224]⟩,
  ⟨78061576270102996694481175488, [(31, 1), (960, 1)], [960, 260, 63, 168, 112, 224]⟩,
  ⟨78066411973381455211448435648, [(31, 2), (768, 1), (960, 2)], [960, 63, 168, 112, 224]⟩,
  ⟨38413654533889893029360108480, [(31, 1), (960, 1)], [992, 63, 112]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows11_ok : Rows11.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows12 : List Row := [
  ⟨58220695163031875230096098240, [(31, 1), (63, 1), (896, 1)], [960, 592, 480, 63, 112]⟩,
  ⟨78027735791598522578435507136, [(31, 1), (960, 1)], [960, 480, 63, 112]⟩,
  ⟨78047078605000305546405807040, [(31, 1), (47, 1), (63, 2), (896, 3)], [960, 336, 63, 112, 224]⟩,
  ⟨78066421418114421088177816512, [(31, 2), (63, 1), (896, 2), (960, 1)], [960, 63, 112, 224]⟩,
  ⟨78008416590460936435392250816, [(15, 1), (143, 5), (640, 2), (960, 9)], [960, 63, 368, 140]⟩,
  ⟨78018087997018134668888703936, [(63, 1), (513, 2), (960, 1)], [960, 296, 392, 63, 140, 352, 112]⟩,
  ⟨78025341551935822718814585792, [(159, 1), (960, 1)], [960, 63, 290, 352, 112, 140]⟩,
  ⟨38413678145866422428088861632, [(159, 1), (960, 1)], [864, 63, 112, 140, 960]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows12_ok : Rows12.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows13 : List Row := [
  ⟨58220718775008404628824851392, [(3, 2), (63, 1), (896, 2), (960, 1)], [960, 352, 592, 63, 112, 140]⟩,
  ⟨68124239089292009228215452608, [(31, 2), (55, 2), (63, 1), (768, 4), (960, 1)], [960, 352, 648, 63, 140, 112]⟩,
  ⟨78027759403575051977164260288, [(159, 1), (960, 1)], [960, 352, 63, 112, 140]⟩,
  ⟨78062818252632106599382188736, [(960, 1)], [259, 63, 960, 112, 140]⟩,
  ⟨38449945920743091679481496512, [(159, 1), (960, 1)], [258, 960, 608, 63, 112, 140]⟩,
  ⟨75588147099880960678758122432, [(962, 1)], [63, 770, 112, 960, 140]⟩,
  ⟨76826087139166340953657770432, [(960, 1)], [63, 513, 258, 960, 112, 140]⟩,
  ⟨78064027178451721228556895168, [(960, 1)], [63, 258, 960, 112, 140]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows13_ok : Rows13.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows14 : List Row := [
  ⟨78066445030090950486906569664, [(960, 1)], [960, 63, 140, 112]⟩,
  ⟨38413682868232905297868293056, [(31, 1), (960, 1)], [864, 63, 112, 960, 136]⟩,
  ⟨58220723497374887498604282816, [(7, 1), (63, 3), (896, 3)], [960, 352, 592, 63, 112, 136]⟩,
  ⟨78027764125941534846943691712, [(31, 2), (55, 1), (63, 1), (896, 3), (960, 1)], [960, 352, 63, 112, 136]⟩,
  ⟨38442697088191886499335046080, [(63, 1), (904, 1)], [960, 608, 63, 392, 112]⟩,
  ⟨68153258031617473299461637056, [(968, 1)], [63, 904, 112, 960]⟩,
  ⟨73105018188758994948277076928, [(63, 1), (904, 1)], [960, 516, 63, 392, 112]⟩,
  ⟨78056778345900516048410444736, [(55, 1), (904, 1), (960, 1)], [960, 63, 392, 112]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows14_ok : Rows14.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows15 : List Row := [
  ⟨38447532791470345290643342272, [(31, 1), (960, 1)], [960, 260, 608, 63, 112, 136]⟩,
  ⟨75585733970608214289919968192, [(960, 1)], [960, 260, 63, 514, 112, 136]⟩,
  ⟨78061614049178974839718740928, [(960, 1)], [960, 63, 260, 112, 136]⟩,
  ⟨78066449752457433356686001088, [(7, 1), (960, 3)], [960, 63, 136, 112]⟩,
  ⟨38413654552336707471813837760, [(31, 1), (960, 1)], [63, 992]⟩,
  ⟨58220695181478689672549827520, [(63, 1)], [960, 528, 63, 480]⟩,
  ⟨78027735810045337020889236416, [(63, 1)], [960, 63, 480]⟩,
  ⟨58240037994880472640520127424, [(63, 1)], [63, 784, 960, 224]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows15_ok : Rows15.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows16 : List Row := [
  ⟨78047078623447119988859536320, [(63, 1)], [960, 272, 63, 224]⟩,
  ⟨38442687661905594602448946112, [(63, 1)], [960, 264, 63, 608, 144]⟩,
  ⟨73105008762472703051390976960, [(63, 3), (99, 1), (147, 1), (267, 1), (519, 1), (960, 11)], [960, 264, 63, 516, 96, 144]⟩,
  ⟨78056768919614224151524344768, [(7, 1), (960, 3)], [960, 63, 264, 96, 144]⟩,
  ⟨76789795738479210079374475744, [(62, 1), (515, 5), (960, 4), (992, 3)], [31, 513, 960, 62, 480, 124]⟩,
  ⟨153542078764468597481825305056, [(124, 1), (515, 4), (896, 2), (992, 5)], [515, 31, 896, 62, 480, 124]⟩,
  ⟨76827272439175493959942078688, [(63, 1), (897, 1)], [769, 31, 62, 960, 124, 224]⟩,
  ⟨76902226135139506148126425312, [(62, 7), (704, 2), (736, 1), (769, 2), (771, 1), (896, 6)], [259, 31, 769, 62, 124, 224, 704, 896]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows16_ok : Rows16.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows17 : List Row := [
  ⟨76827309037659851387768340576, [(126, 1), (960, 1)], [897, 31, 62, 124, 960]⟩,
  ⟨38413654523514725319085851552, [(7, 1), (960, 1), (992, 1)], [31, 89, 62, 120, 992]⟩,
  ⟨76789795741937974593262125472, [(31, 1), (896, 1)], [577, 31, 89, 960, 480, 62, 120]⟩,
  ⟨76789776853624823881799762400, [(6, 1), (31, 2), (769, 2), (960, 2)], [960, 480, 513, 31, 62, 120, 240]⟩,
  ⟨76827253554321107762367365344, [(31, 1), (897, 1)], [769, 960, 31, 62, 120, 240]⟩,
  ⟨76789791020724413228089541088, [(31, 3), (62, 1), (515, 2), (896, 3), (960, 1)], [31, 513, 960, 480, 62, 164, 120]⟩,
  ⟨76827267721420697108657144032, [(31, 1), (897, 1), (961, 1)], [769, 31, 62, 164, 120, 224, 960]⟩,
  ⟨38413653344076026106281395040, [(7, 1), (31, 1), (960, 2)], [31, 129, 62, 120, 992]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows17_ok : Rows17.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows18 : List Row := [
  ⟨38451130044772309986848997984, [(31, 1), (897, 1)], [385, 31, 960, 736, 62, 120]⟩,
  ⟨76827271263195559261025271904, [(63, 1), (897, 1)], [897, 31, 62, 120, 224, 960]⟩,
  ⟨76789795743090896097868972512, [(31, 1), (519, 1), (960, 2)], [31, 513, 960, 480, 62, 120]⟩,
  ⟨76827272443787179978436575456, [(63, 1), (897, 1)], [769, 31, 62, 120, 224, 960]⟩,
  ⟨38413672233685932035449750368, [(7, 1), (31, 1), (864, 1), (896, 1), (960, 1)], [864, 960, 31, 62, 120, 145, 208]⟩,
  ⟨38451148934382215916017353312, [(62, 1), (896, 1)], [385, 960, 608, 31, 62, 120, 145, 208]⟩,
  ⟨76827290152805465190193627232, [(62, 1), (896, 1)], [897, 31, 145, 62, 120, 960, 208]⟩,
  ⟨38413686400785521381739529056, [(135, 1), (960, 1), (992, 1)], [31, 133, 864, 62, 120, 960]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows18_ok : Rows18.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows19 : List Row := [
  ⟨38451163101481805262307132000, [(62, 1), (896, 1)], [385, 31, 133, 960, 608, 62, 120]⟩,
  ⟨76827304319905054536483405920, [(126, 1), (960, 1)], [897, 31, 133, 62, 120, 960]⟩,
  ⟨76827309042271537406262837344, [(961, 1)], [897, 31, 62, 120, 960]⟩,
  ⟨38413759745039958450916623200, [(135, 1), (159, 1), (960, 2)], [31, 135, 864, 62, 120, 896]⟩,
  ⟨76789900963463207725092897120, [(63, 12), (376, 5), (647, 5), (832, 6), (864, 2), (896, 6), (897, 2)], [31, 135, 641, 832, 896, 352, 62, 120]⟩,
  ⟨38413635643272025208590893984, [(31, 1), (768, 1), (992, 1)], [31, 81, 992, 62, 240]⟩,
  ⟨38451112343968309089158496928, [(31, 1), (896, 1)], [321, 960, 736, 31, 81, 62, 240]⟩,
  ⟨76827253562391558363334770848, [(30, 2), (31, 1), (833, 1), (896, 2)], [833, 31, 81, 62, 240, 960]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows19_ok : Rows19.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows20 : List Row := [
  ⟨38413645088005131547930723232, [(7, 1), (960, 1), (992, 1)], [31, 81, 992, 62, 168, 112]⟩,
  ⟨38451121788701415428498326176, [(30, 1), (31, 1), (62, 1), (768, 2), (960, 1)], [321, 31, 81, 960, 736, 62, 168, 112]⟩,
  ⟨76827263007124664702674600096, [(30, 1), (960, 1)], [833, 31, 81, 62, 168, 112, 224, 960]⟩,
  ⟨38413653352146476707248800544, [(30, 1), (960, 1)], [31, 81, 193, 992, 62, 112]⟩,
  ⟨76789794570569725981425074464, [(30, 1), (31, 1), (62, 1), (768, 2), (960, 1)], [705, 31, 81, 960, 480, 62, 112]⟩,
  ⟨38413654532738097424660104096, [(15, 2), (31, 1), (960, 4), (992, 3)], [31, 81, 992, 62, 112]⟩,
  ⟨76789795751161346698836378016, [(31, 2), (62, 1), (896, 2), (992, 1)], [577, 31, 81, 960, 480, 62, 112]⟩,
  ⟨38394292831310831171425731552, [(31, 1), (513, 2), (992, 1)], [992, 31, 496, 62]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows20_ok : Rows20.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows21 : List Row := [
  ⟨76770434049734080445602005472, [(31, 6), (62, 2), (496, 3), (513, 14), (992, 7)], [513, 960, 31, 496, 62]⟩,
  ⟨614655986172437427012271276512, [(480, 2), (496, 2), (513, 3)], [527, 31, 496, 62]⟩,
  ⟨76780105456291278679098458592, [(30, 1), (31, 5), (519, 1), (769, 4), (960, 4)], [960, 296, 480, 513, 31, 62, 240]⟩,
  ⟨38431769532007115051993334496, [(15, 5), (63, 1), (769, 1), (960, 7)], [960, 736, 273, 31, 464, 62, 240]⟩,
  ⟨76807910750430364326169608416, [(15, 3), (62, 2), (736, 1), (769, 2), (960, 3)], [769, 960, 273, 31, 464, 62, 240]⟩,
  ⟨38441440938564313285489787616, [(265, 1), (271, 1), (960, 2)], [265, 960, 736, 31, 62, 240]⟩,
  ⟨76817582156987562559666061536, [(6, 1), (31, 9), (62, 3), (240, 5), (777, 11), (960, 12)], [769, 960, 265, 31, 62, 240]⟩,
  ⟨38451112345121230593765343968, [(31, 16), (62, 3), (752, 1), (769, 14), (960, 7)], [257, 960, 736, 31, 62, 240]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows21_ok : Rows21.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows22 : List Row := [
  ⟨76827253563544479867941617888, [(31, 4), (63, 3), (224, 1), (769, 5)], [769, 960, 31, 62, 240]⟩,
  ⟨38408809385879594535570310112, [(31, 1), (960, 1)], [31, 992, 292, 62, 112, 168]⟩,
  ⟨76784950604302843809746584032, [(31, 1), (960, 1)], [31, 513, 960, 292, 62, 480, 112, 168]⟩,
  ⟨76789786307581302326713844192, [(31, 1), (960, 1)], [31, 513, 960, 480, 62, 168, 112]⟩,
  ⟨38446286086575878416137913056, [(287, 1), (960, 1)], [261, 31, 960, 736, 62, 168, 112]⟩,
  ⟨76822427304999127690314186976, [(30, 3), (31, 3), (62, 1), (704, 4), (773, 2), (960, 3)], [769, 261, 31, 62, 168, 112, 224, 960]⟩,
  ⟨76827263008277586207281447136, [(31, 1), (961, 1)], [769, 31, 62, 168, 112, 224, 960]⟩,
  ⟨76789795752314268203443225056, [(31, 1), (960, 1)], [31, 513, 960, 480, 62, 112]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows22_ok : Rows22.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows23 : List Row := [
  ⟨76827272453010552084010828000, [(31, 4), (224, 1), (897, 2), (961, 3)], [769, 31, 62, 112, 224, 960]⟩,
  ⟨38404000836352386832748446560, [(31, 1), (832, 1)], [864, 296, 960, 31, 145, 62, 112, 208]⟩,
  ⟨76780142054775636106924720480, [(6, 2), (31, 4), (62, 2), (513, 1), (641, 1), (832, 5), (960, 1)], [296, 960, 352, 641, 31, 145, 62, 112, 208]⟩,
  ⟨38413672242909304141024002912, [(31, 2), (768, 1), (864, 1), (960, 1)], [864, 960, 31, 145, 62, 112, 208]⟩,
  ⟨76789813461332553415200276832, [(30, 1), (31, 1), (62, 1), (768, 2), (960, 1)], [960, 352, 641, 31, 145, 62, 112, 208]⟩,
  ⟨38413681687642410480363832160, [(159, 1), (960, 1)], [31, 137, 864, 62, 112, 960]⟩,
  ⟨76789822906065659754540106080, [(30, 1), (31, 1), (62, 1), (768, 2), (960, 1)], [641, 31, 137, 960, 352, 62, 112]⟩,
  ⟨76827309051494909511837089888, [(961, 1)], [897, 31, 62, 112, 960]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows23_ok : Rows23.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows24 : List Row := [
  ⟨38394292848604724109272613792, [(31, 2), (577, 1), (960, 1)], [31, 65, 992, 432, 62]⟩,
  ⟨76770434067027973383448887712, [(31, 2), (577, 1), (961, 1)], [577, 960, 31, 432, 62, 480]⟩,
  ⟨38403964255161922342769066912, [(31, 1), (960, 1)], [31, 65, 992, 296, 62, 176]⟩,
  ⟨76780105473585171616945340832, [(31, 1), (961, 1)], [31, 577, 960, 296, 62, 480, 176]⟩,
  ⟨38413635661718839651044623264, [(31, 1), (960, 1)], [31, 65, 992, 62, 176]⟩,
  ⟨38431769549301007989840216736, [(31, 1), (704, 1)], [960, 736, 273, 31, 62, 176, 400, 321]⟩,
  ⟨38441440955858206223336669856, [(30, 1), (960, 1)], [265, 31, 321, 960, 736, 62, 176]⟩,
  ⟨38451112362415123531612226208, [(31, 1), (961, 1)], [321, 31, 960, 736, 62, 176]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows24_ok : Rows24.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows25 : List Row := [
  ⟨76827253580838372805788500128, [(31, 1), (961, 1)], [833, 31, 62, 176, 224, 960]⟩,
  ⟨38394310557479175607930520352, [(31, 1), (961, 1)], [31, 193, 992, 304, 62]⟩,
  ⟨76770451775902424882106794272, [(31, 1), (961, 1)], [31, 705, 960, 304, 480, 62]⟩,
  ⟨38412444444773676520527823392, [(62, 1), (992, 1)], [449, 31, 62, 992]⟩,
  ⟨38413653370593291149702529824, [(62, 1), (992, 1)], [31, 193, 62, 992]⟩,
  ⟨76789794589016540423878803744, [(31, 1), (62, 1), (960, 1)], [31, 705, 960, 480, 62]⟩,
  ⟨38413654551184911867113833376, [(992, 1)], [31, 65, 62, 992]⟩,
  ⟨76789795769608161141290107296, [(63, 1)], [31, 577, 960, 480, 62]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows25_ok : Rows25.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows26 : List Row := [
  ⟨76789795770761082645896954336, [(31, 1), (960, 1)], [31, 513, 960, 480, 62]⟩,
  ⟨76827272471457366526464557280, [(63, 1)], [769, 31, 62, 224, 960]⟩,
  ⟨38413635630592140388942709728, [(3, 2), (768, 1), (992, 2)], [992, 31, 124, 240]⟩,
  ⟨153542059875004777065569812960, [(124, 1), (515, 4), (527, 3), (896, 5), (992, 5)], [896, 480, 515, 31, 124, 240]⟩,
  ⟨153654490271665073134321762528, [(240, 1), (896, 1), (899, 1)], [771, 896, 31, 124, 240]⟩,
  ⟨153542076403287607846816285152, [(31, 11), (125, 13), (480, 28), (515, 19), (643, 2), (898, 23)], [896, 480, 515, 31, 642, 124]⟩,
  ⟨153654506799947903915568234720, [(29, 1), (224, 6), (898, 5), (899, 4)], [771, 31, 898, 124, 224]⟩,
  ⟨38526084916718508673763869408, [(124, 1), (259, 4), (896, 2), (992, 5)], [259, 896, 736, 31, 124]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows26_ok : Rows26.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows27 : List Row := [
  ⟨38413653341772434896881353568, [(7, 1), (31, 1), (928, 1), (960, 1)], [31, 129, 90, 60, 120, 992]⟩,
  ⟨38413688759665171607296181088, [(29, 1), (31, 1), (135, 1), (800, 1), (896, 1), (960, 1)], [31, 131, 60, 90, 194, 864, 120, 960]⟩,
  ⟨38413759742736367241516581728, [(31, 3), (120, 1), (135, 4), (864, 3), (896, 5), (992, 2)], [864, 896, 31, 135, 90, 60, 120]⟩,
  ⟨307047219769180458608876814816, [(31, 6), (248, 8), (480, 12), (519, 9), (527, 7), (768, 35)], [768, 480, 519, 31, 60, 248]⟩,
  ⟨38413630912837343537657775072, [(15, 1), (960, 1)], [992, 31, 60, 180, 120, 240]⟩,
  ⟨38394292822089710865665197024, [(15, 2), (515, 1), (896, 1), (992, 2)], [992, 496, 31, 60, 120]⟩,
  ⟨38403964228646909099161650144, [(7, 1), (31, 2), (896, 1), (960, 1)], [992, 360, 31, 60, 120, 240]⟩,
  ⟨38413635635203826407437206496, [(15, 1), (960, 1)], [992, 31, 60, 120, 240]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows27_ok : Rows27.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows28 : List Row := [
  ⟨38394306989189300211954975712, [(15, 1), (960, 1)], [992, 368, 31, 60, 120, 164]⟩,
  ⟨38411231950664186495377310688, [(15, 1), (960, 1)], [31, 258, 60, 164, 120, 992]⟩,
  ⟨38413649802303415753726985184, [(15, 1), (960, 1)], [31, 60, 164, 120, 992]⟩,
  ⟨38394309350372541646911669216, [(15, 1), (960, 1)], [992, 368, 31, 60, 120, 130]⟩,
  ⟨38411234311847427930334004192, [(5, 1), (31, 2), (898, 1), (960, 1)], [31, 386, 60, 120, 992]⟩,
  ⟨38412443237667042559508972256, [(15, 1), (960, 1)], [257, 31, 130, 60, 120, 992]⟩,
  ⟨38394345948856899074737931104, [(143, 1), (960, 1)], [864, 960, 368, 31, 60, 120, 131]⟩,
  ⟨38408853058692556099542680416, [(60, 1), (131, 6), (960, 5), (992, 4)], [864, 960, 292, 31, 60, 120, 131]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows28_ok : Rows28.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows29 : List Row := [
  ⟨38411270910331785358160266080, [(5, 1), (31, 2), (387, 1), (516, 2), (864, 1), (960, 2)], [31, 131, 386, 60, 864, 120, 960]⟩,
  ⟨38413688761971014616509940576, [(135, 1), (960, 1), (992, 1)], [864, 960, 31, 60, 120, 131]⟩,
  ⟨38448747611028069238727869024, [(31, 1), (36, 4), (387, 3), (608, 1), (960, 3)], [387, 31, 960, 608, 60, 120]⟩,
  ⟨38413635640968433999190852512, [(15, 1), (768, 1), (992, 2)], [992, 31, 83, 60, 240]⟩,
  ⟨38413645085701540338530681760, [(31, 1), (768, 1), (992, 1)], [31, 83, 60, 168, 992, 112]⟩,
  ⟨38413654530434506215260062624, [(31, 3), (928, 2), (960, 2), (992, 1)], [31, 83, 60, 992, 112]⟩,
  ⟨38413688767735622208263586592, [(31, 11), (60, 8), (800, 2), (864, 3), (896, 10)], [31, 60, 83, 112, 864, 195, 960]⟩,
  ⟨38413634461529734786386396000, [(3, 1), (15, 1), (768, 1), (992, 2)], [992, 31, 145, 60, 240, 82]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows29_ok : Rows29.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows30 : List Row := [
  ⟨38394292829007239962025690080, [(15, 1), (513, 2), (992, 2)], [992, 31, 82, 60, 496]⟩,
  ⟨614655986170133835802871235040, [(480, 2), (515, 1), (527, 1)], [527, 31, 82, 60, 496]⟩,
  ⟨38412426716301740874622993120, [(15, 1), (960, 1)], [257, 992, 31, 82, 60, 240]⟩,
  ⟨38413643906262841125726225248, [(7, 2), (31, 1), (768, 2), (992, 3)], [31, 137, 82, 60, 168, 992, 112]⟩,
  ⟨38394302273740346301365519328, [(15, 1), (960, 1)], [992, 368, 31, 82, 60, 168]⟩,
  ⟨38408809383576003326170268640, [(31, 1), (513, 2), (992, 1)], [31, 82, 292, 60, 168, 992, 112]⟩,
  ⟨38412436161034847213962822368, [(7, 3), (15, 2), (31, 4), (86, 1), (769, 5), (960, 3), (992, 8)], [257, 31, 82, 60, 168, 992, 112]⟩,
  ⟨38448703935911516465355457248, [(29, 1), (960, 1)], [259, 31, 322, 82, 736, 60, 168, 112, 960]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows30_ok : Rows30.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows31 : List Row := [
  ⟨38394309357290070743272162272, [(31, 1), (513, 2), (992, 1)], [992, 368, 31, 82, 60, 194]⟩,
  ⟨38403980763847268976768615392, [(31, 1), (513, 2), (992, 1)], [31, 82, 194, 60, 296, 992, 112]⟩,
  ⟨38411234318764957026694497248, [(29, 1), (960, 1)], [450, 31, 82, 60, 992, 112]⟩,
  ⟨38412443244584571655869465312, [(31, 1), (769, 1), (992, 1)], [257, 31, 82, 194, 60, 992, 112]⟩,
  ⟨38448711019461240907262100192, [(29, 1), (960, 1)], [259, 31, 450, 82, 736, 60, 112, 960]⟩,
  ⟨38412444425176192373280899680, [(15, 2), (31, 9), (60, 4), (897, 6), (961, 2), (992, 7)], [385, 31, 82, 60, 992, 112]⟩,
  ⟨38413653350995807002455606112, [(15, 1), (960, 1), (992, 1)], [31, 129, 82, 60, 992, 112]⟩,
  ⟨38394345955774428171098424160, [(13, 1), (29, 1), (31, 2), (131, 1), (512, 4), (864, 1), (960, 2)], [864, 960, 368, 31, 82, 60, 131, 194]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows31_ok : Rows31.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows32 : List Row := [
  ⟨38412479843068929083695727200, [(12, 4), (30, 1), (31, 11), (60, 5), (387, 2), (864, 9), (896, 3), (897, 6), (960, 6)], [385, 31, 131, 864, 960, 60, 112, 82, 194]⟩,
  ⟨38413688768888543712870433632, [(29, 15), (31, 3), (61, 2), (131, 4), (864, 7), (896, 9), (960, 9)], [864, 960, 31, 131, 82, 194, 60, 112]⟩,
  ⟨38448747617945598335088362080, [(29, 60), (44, 11), (60, 3), (387, 18), (512, 22), (608, 23), (624, 19), (960, 64)], [387, 31, 450, 82, 608, 60, 112, 960]⟩,
  ⟨38394292831313082971239449568, [(15, 1), (515, 1), (992, 2)], [992, 31, 60, 496]⟩,
  ⟨614655986172439678812084994528, [(480, 2), (515, 1), (527, 1)], [527, 31, 60, 496]⟩,
  ⟨38403964237870281204735902688, [(15, 1), (960, 1)], [992, 296, 31, 60, 240]⟩,
  ⟨38413635644427198513011459040, [(15, 1), (960, 1)], [992, 31, 60, 240]⟩,
  ⟨38408809385881846335384028128, [(3, 1), (31, 2), (960, 2)], [31, 292, 60, 168, 992, 112]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows32_ok : Rows32.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows33 : List Row := [
  ⟨38413645089160304852351288288, [(3, 1), (31, 2), (960, 2)], [31, 60, 168, 992, 112]⟩,
  ⟨38413626214682282564915200928, [(7, 1), (71, 1), (768, 1), (992, 3)], [31, 67, 60, 184, 992]⟩,
  ⟨38413633298232007006821843872, [(29, 1), (960, 1)], [31, 67, 146, 194, 60, 992, 176]⟩,
  ⟨38394292846301132899872572320, [(67, 1), (79, 1), (992, 2)], [992, 432, 31, 60, 67]⟩,
  ⟨38403964252858331133369025440, [(31, 1), (71, 2), (516, 1), (960, 1), (992, 3)], [31, 67, 60, 296, 992, 176]⟩,
  ⟨38411217807776019183294907296, [(29, 1), (960, 1)], [31, 67, 322, 60, 992, 176]⟩,
  ⟨38413635659415248441644581792, [(31, 1), (79, 2), (960, 2), (992, 3)], [31, 67, 60, 992, 176]⟩,
  ⟨38413651007106458505479750432, [(29, 1), (60, 1), (768, 1), (992, 2)], [31, 195, 60, 992]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows33_ok : Rows33.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows34 : List Row := [
  ⟨38411234336058849964541379488, [(61, 1), (992, 1)], [31, 67, 450, 60, 992]⟩,
  ⟨38412443261878464593716347552, [(31, 3), (61, 4), (62, 4), (928, 2), (960, 2), (992, 3)], [321, 31, 67, 194, 60, 992]⟩,
  ⟨38413652187698079222891053984, [(61, 1), (992, 1)], [31, 67, 194, 60, 992]⟩,
  ⟨38413654548881320657713791904, [(992, 1)], [31, 67, 60, 992]⟩,
  ⟨38394345973068321108945306400, [(31, 11), (60, 5), (195, 2), (512, 14), (864, 3), (896, 3)], [31, 195, 864, 304, 960, 60]⟩,
  ⟨38411270934543207392367641376, [(61, 1), (864, 1)], [31, 195, 450, 864, 60, 960]⟩,
  ⟨38413688786182436650717315872, [(60, 1), (864, 1), (992, 1)], [31, 195, 864, 960, 60]⟩,
  ⟨38448747635239491272935244320, [(61, 1), (608, 1)], [451, 31, 960, 608, 60]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows34_ok : Rows34.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows35 : List Row := [
  ⟨559003139207946951041063879200, [(384, 1), (451, 2), (544, 2)], [451, 31, 572, 96]⟩,
  ⟨38394292847454054404479419360, [(15, 1), (960, 1)], [992, 432, 31, 60, 66]⟩,
  ⟨38403964254011252637975872480, [(31, 1), (960, 1)], [31, 66, 60, 296, 992, 176]⟩,
  ⟨38394309375736885185725891552, [(31, 1), (962, 1)], [31, 194, 992, 304, 60]⟩,
  ⟨38411234337211771469148226528, [(61, 1), (992, 1)], [31, 450, 60, 992]⟩,
  ⟨35936563184460625548524421856, [(31, 1), (962, 1)], [257, 992, 31, 706, 60]⟩,
  ⟨38412443263031386098323194592, [(31, 1), (962, 1)], [257, 31, 194, 60, 992]⟩,
  ⟨18587269927761858554797917024, [(15, 1), (960, 1)], [816, 31, 60, 66, 992, 129]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows35_ok : Rows35.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows36 : List Row := [
  ⟨38394310556328505903137325920, [(31, 1), (960, 1)], [31, 129, 66, 992, 304, 60]⟩,
  ⟨38413653369442621444909335392, [(992, 1)], [31, 129, 66, 60, 992]⟩,
  ⟨38413626233201013863918502816, [(4, 1), (7, 1), (15, 2), (87, 1), (768, 1), (928, 2), (960, 3)], [928, 960, 31, 60, 184, 83, 208]⟩,
  ⟨38394292864819864198875874208, [(15, 3), (512, 2), (928, 2), (960, 2)], [928, 960, 31, 83, 432, 464, 60]⟩,
  ⟨38413635677933979740647883680, [(15, 1), (928, 1), (960, 1)], [928, 960, 31, 83, 60, 176, 208]⟩,
  ⟨38413640400300603210208281504, [(83, 1), (960, 1), (992, 1)], [928, 960, 31, 60, 172, 83]⟩,
  ⟨38413642761483844645164975008, [(5, 2), (31, 2), (768, 1), (928, 2), (960, 2)], [928, 960, 31, 83, 138, 194, 60, 168]⟩,
  ⟨38394302309552970538215703456, [(7, 6), (15, 2), (31, 5), (87, 2), (172, 2), (896, 5), (928, 7), (960, 7)], [928, 960, 31, 83, 304, 336, 60, 168]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows36_ok : Rows36.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows37 : List Row := [
  ⟨38403973716110168771712156576, [(87, 1), (960, 1)], [928, 960, 424, 31, 60, 83]⟩,
  ⟨38408809419388627563020452768, [(95, 1), (960, 1)], [928, 960, 292, 31, 60, 83, 168]⟩,
  ⟨38411227271027856821638038432, [(31, 1), (896, 1)], [31, 83, 322, 928, 60, 168, 960]⟩,
  ⟨38413645122667086079987712928, [(31, 1), (87, 1), (928, 1), (960, 2)], [928, 960, 31, 60, 168, 83]⟩,
  ⟨38413654567400051956717093792, [(992, 1)], [928, 960, 31, 83, 60]⟩,
  ⟨38394345991587052407948608288, [(31, 1), (44, 1), (707, 1), (800, 1), (960, 1)], [800, 960, 31, 83, 304, 336, 60, 195]⟩,
  ⟨38404017398144250641445061408, [(31, 6), (60, 5), (195, 3), (808, 10), (960, 11)], [31, 83, 195, 800, 960, 296, 60]⟩,
  ⟨38411270953061938691370943264, [(61, 1), (928, 1)], [31, 83, 195, 450, 800, 60, 960]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows37_ok : Rows37.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows38 : List Row := [
  ⟨38413688804701167949720617760, [(31, 3), (60, 4), (195, 1), (800, 5), (960, 3), (992, 2)], [31, 83, 195, 800, 960, 60]⟩,
  ⟨38476553242469033571011822368, [(31, 12), (195, 29), (300, 19), (800, 15), (928, 5), (960, 25)], [31, 83, 195, 800, 300, 896, 60, 704]⟩,
  ⟨18587252254700031292990194592, [(67, 1), (79, 1), (992, 2)], [31, 60, 944, 67, 960]⟩,
  ⟨38394292883266678641329603488, [(79, 1), (960, 1)], [928, 960, 432, 31, 60, 67]⟩,
  ⟨38403964289823876874826056608, [(60, 1), (71, 2), (95, 6), (960, 7)], [928, 960, 296, 31, 60, 67, 176]⟩,
  ⟨38413635696380794183101612960, [(60, 1), (67, 1), (79, 5), (960, 5), (992, 4)], [928, 960, 31, 60, 176, 67]⟩,
  ⟨38394309411549509422576075680, [(29, 4), (31, 3), (195, 2), (896, 3), (928, 1), (960, 3)], [928, 304, 960, 31, 67, 194, 60]⟩,
  ⟨35935354294453635156199637920, [(61, 1), (992, 1)], [31, 67, 962, 928, 60]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows38_ok : Rows38.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows39 : List Row := [
  ⟨38411234373024395705998410656, [(61, 1), (992, 1)], [31, 67, 450, 928, 60, 960]⟩,
  ⟨38412443298844010335173378720, [(60, 2), (63, 7), (67, 1), (928, 6)], [321, 31, 67, 928, 960, 60, 194]⟩,
  ⟨38413652224663624964348085152, [(61, 1), (992, 1)], [928, 960, 31, 67, 194, 60]⟩,
  ⟨38413654585846866399170823072, [(992, 1)], [31, 67, 928, 60, 960]⟩,
  ⟨38394346010033866850402337568, [(31, 6), (60, 5), (195, 3), (816, 10), (960, 11)], [31, 195, 800, 960, 304, 60]⟩,
  ⟨38411270971508753133824672544, [(61, 7), (195, 1), (800, 5), (992, 4)], [31, 195, 450, 800, 60, 960]⟩,
  ⟨38413688823147982392174347040, [(60, 7), (195, 1), (800, 5), (992, 11)], [31, 195, 800, 960, 60]⟩,
  ⟨38413626190475364130368750560, [(15, 2), (31, 2), (768, 3)], [992, 31, 248]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows39_ok : Rows39.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows40 : List Row := [
  ⟨307047219769184962208537739744, [(31, 3), (248, 7), (480, 6), (527, 14), (768, 25)], [768, 480, 519, 31, 248]⟩,
  ⟨38413635635208330007098131424, [(15, 1), (928, 1)], [992, 31, 120, 240]⟩,
  ⟨37173291911383309820139110880, [(15, 1), (928, 1)], [258, 992, 513, 31, 120, 132]⟩,
  ⟨38411231950668690095038235616, [(15, 1), (928, 1)], [258, 992, 31, 120, 132]⟩,
  ⟨38413649802307919353387910112, [(15, 1), (928, 1)], [992, 31, 120, 132]⟩,
  ⟨38413654524674402223167341536, [(15, 1), (928, 1)], [992, 31, 120]⟩,
  ⟨38412424352817160030180442848, [(15, 1), (992, 1)], [257, 992, 31, 146, 56, 240, 84]⟩,
  ⟨38394292826705900552405877728, [(15, 1), (992, 1)], [992, 496, 31, 84, 56]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows40_ok : Rows40.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows41 : List Row := [
  ⟨38413640362186639563738285024, [(3, 1), (31, 1), (768, 1), (992, 1)], [992, 31, 140, 84, 196, 56, 168, 112]⟩,
  ⟨38394302271439006891745706976, [(15, 2), (31, 1), (768, 2), (992, 1)], [992, 368, 31, 84, 56, 168]⟩,
  ⟨38411227232913893175168041952, [(31, 2), (259, 1), (513, 1), (770, 1), (992, 2)], [258, 992, 31, 56, 168, 84, 112]⟩,
  ⟨38413645084553122433517716448, [(3, 1), (31, 1), (768, 1), (992, 1)], [992, 31, 56, 168, 84, 112]⟩,
  ⟨18605402613716584897910244064, [(15, 1), (992, 1)], [257, 992, 624, 31, 84, 56, 130]⟩,
  ⟨28508922928000189497300845280, [(31, 1), (387, 1), (992, 1)], [257, 992, 552, 31, 56, 84, 112, 130]⟩,
  ⟨38412443242283232246249652960, [(15, 2), (31, 1), (642, 1), (769, 1), (992, 3)], [257, 992, 31, 84, 56, 112, 130]⟩,
  ⟨38394292831317586570900374496, [(15, 1), (992, 1)], [992, 496, 31, 56]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows41_ok : Rows41.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows42 : List Row := [
  ⟨38403964237874784804396827616, [(15, 1), (31, 1), (960, 1)], [992, 296, 31, 56, 240]⟩,
  ⟨38413635644431702112672383968, [(15, 2), (768, 1), (992, 2)], [992, 31, 56, 240]⟩,
  ⟨38413645089164808452012213216, [(15, 1), (23, 1), (31, 2), (960, 3)], [992, 31, 56, 168, 112]⟩,
  ⟨38412417285408407021513769696, [(7, 1), (769, 1), (992, 2)], [257, 992, 31, 184, 70]⟩,
  ⟨38412422007774890028463719136, [(15, 4), (27, 4), (31, 6), (58, 1), (78, 1), (769, 12), (992, 14)], [257, 992, 31, 70, 148, 196, 56, 176]⟩,
  ⟨38394291662255251268234543968, [(79, 1), (992, 1)], [992, 31, 145, 432, 56, 70]⟩,
  ⟨38403963068812449501730997088, [(31, 1), (71, 4), (960, 2), (992, 5)], [992, 296, 31, 56, 70, 145, 176]⟩,
  ⟨38408798772090908293039293280, [(15, 1), (928, 1)], [992, 324, 31, 70, 56, 176, 145]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows42_ok : Rows42.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows43 : List Row := [
  ⟨38413634475369366810006553440, [(79, 1), (992, 1)], [992, 31, 145, 56, 176, 70]⟩,
  ⟨38403964249404070219142300640, [(31, 1), (513, 2), (992, 1)], [992, 296, 31, 56, 70, 176]⟩,
  ⟨38408799952682529010450596832, [(31, 1), (513, 2), (992, 1)], [992, 324, 31, 70, 56, 176]⟩,
  ⟨18605386101574725549903741664, [(79, 1), (992, 1)], [257, 992, 688, 31, 56, 70]⟩,
  ⟨28508906415858330149294342880, [(31, 1), (70, 1), (257, 2), (992, 2)], [257, 992, 552, 31, 56, 70, 176]⟩,
  ⟨33460666572999851798109782752, [(31, 4), (184, 1), (257, 5), (582, 1), (992, 4)], [257, 992, 31, 70, 580, 56, 176]⟩,
  ⟨38412426730141372898243150560, [(79, 1), (992, 1)], [257, 992, 31, 56, 176, 70]⟩,
  ⟨18605403810449177048561648224, [(31, 2), (70, 1), (385, 1), (568, 1), (992, 2)], [385, 31, 992, 560, 56, 70]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows43_ok : Rows43.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows44 : List Row := [
  ⟨37174504399730444122001932384, [(993, 1)], [897, 31, 56, 992, 70]⟩,
  ⟨38412444439015824396901057120, [(30, 1), (70, 1), (929, 1), (992, 2)], [385, 31, 992, 56, 70]⟩,
  ⟨38413653364835439026075763552, [(992, 1)], [31, 129, 70, 56, 992]⟩,
  ⟨38394292845152714994859607008, [(15, 1), (992, 1)], [992, 432, 31, 56, 68]⟩,
  ⟨38403964251709913228356060128, [(3, 1), (31, 2), (960, 2)], [992, 296, 31, 56, 68, 176]⟩,
  ⟨38413635658266830536631616480, [(15, 3), (31, 1), (928, 1), (960, 2), (992, 1)], [992, 31, 56, 176, 68]⟩,
  ⟨38394307012252304341149385696, [(31, 1), (964, 1)], [992, 304, 31, 196, 56]⟩,
  ⟨38408814122087961365954135008, [(31, 1), (964, 1)], [992, 31, 452, 56]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows44_ok : Rows44.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows45 : List Row := [
  ⟨38411231973727190624571720672, [(31, 1), (964, 1)], [258, 992, 31, 196, 56]⟩,
  ⟨38413649825366419882921395168, [(59, 1), (992, 1)], [992, 31, 196, 56]⟩,
  ⟨38394309373435545776106079200, [(15, 4), (31, 2), (824, 1), (960, 3), (992, 3)], [992, 304, 31, 56, 68, 130]⟩,
  ⟨18605402632163399340363973344, [(15, 3), (31, 2), (568, 1), (960, 3), (992, 2)], [257, 992, 560, 31, 56, 68, 130]⟩,
  ⟨33460683103588525588570014432, [(31, 1), (964, 1)], [257, 992, 31, 580, 56, 130]⟩,
  ⟨38412443260730046688703382240, [(992, 1)], [257, 31, 130, 68, 56, 992]⟩,
  ⟨38394292831326593804514853856, [(31, 1)], [992, 31, 496]⟩,
  ⟨38403964237883792038011306976, [(31, 1)], [264, 992, 31, 240]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows45_ok : Rows45.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows46 : List Row := [
  ⟨38403973682616898377351136224, [(31, 1)], [992, 31, 392, 112]⟩,
  ⟨38394307007649625487684109280, [(31, 1)], [992, 31, 304, 72, 132]⟩,
  ⟨37173291929839131496207319520, [(31, 1)], [31, 513, 48, 992, 72, 132, 258]⟩,
  ⟨38411231969124511771106444256, [(992, 1)], [31, 258, 48, 992, 72, 132]⟩,
  ⟨614655986170132711002476020176, [(384, 1), (464, 2), (513, 2), (527, 2)], [527, 45, 30, 82, 60, 496]⟩,
  ⟨614655986172438554011689779664, [(464, 1), (480, 1), (515, 1), (527, 1)], [527, 45, 30, 60, 496]⟩,
  ⟨18587305329512499031577559888, [(15, 1), (131, 1), (880, 1), (960, 1)], [15, 131, 45, 30, 60, 880, 960]⟩,
  ⟨37174539806088267017615147088, [(30, 1), (960, 1)], [15, 131, 801, 45, 897, 30, 60, 112, 864, 960]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows46_ok : Rows46.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows47 : List Row := [
  ⟨18641671564568686279485260400, [(15, 16), (30, 7), (124, 4), (387, 13), (632, 4), (736, 7), (960, 16)], [259, 385, 960, 624, 736, 15, 30, 60, 120]⟩,
  ⟨614655986168980915397776015792, [(384, 1), (496, 2), (513, 2)], [527, 67, 30, 82, 60, 496]⟩,
  ⟨614655986171286758406989775280, [(480, 1), (519, 1)], [527, 65, 30, 60, 496]⟩,
  ⟨37210772161920403953892950064, [(30, 1), (960, 1)], [259, 961, 15, 30, 60, 112, 736]⟩,
  ⟨74348973341058272953169575984, [(30, 4), (31, 3), (60, 6), (240, 8), (897, 4), (961, 9)], [771, 15, 961, 30, 60, 112, 224]⟩,
  ⟨18587305328360703426877555504, [(15, 1), (62, 1), (131, 1), (880, 1), (896, 1)], [15, 131, 193, 30, 60, 880, 960]⟩,
  ⟨37156405917641970500317839664, [(15, 11), (62, 19), (643, 5), (705, 12), (707, 2), (880, 17), (960, 3)], [15, 131, 705, 864, 960, 368, 30, 60]⟩,
  ⟨74294607096779839499594465584, [(15, 7), (60, 3), (62, 5), (368, 10), (643, 7), (960, 3), (961, 5)], [643, 15, 705, 960, 368, 30, 60]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows47_ok : Rows47.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows48 : List Row := [
  ⟨18605439216808125844081705584, [(15, 1), (62, 1), (387, 1), (880, 1), (960, 1)], [385, 15, 131, 864, 960, 30, 624, 60]⟩,
  ⟨37174539806089392917521989744, [(30, 1), (960, 1)], [897, 15, 131, 30, 60, 112, 864, 960]⟩,
  ⟨37210754462269394792114520240, [(30, 1), (960, 1)], [259, 15, 833, 73, 30, 60, 176, 736, 104, 960]⟩,
  ⟨614655986162066764001169605008, [(384, 1), (496, 1), (512, 1), (519, 1)], [496, 527, 105, 30, 120]⟩,
  ⟨614655986166678450088249360784, [(496, 1), (512, 1), (527, 1), (896, 1)], [527, 69, 41, 97, 30, 84, 496, 56]⟩,
  ⟨614655986171290136106743857552, [(480, 1), (526, 1)], [527, 41, 97, 30, 496, 56]⟩,
  ⟨18605386120092332048511828688, [(15, 29), (86, 6), (94, 8), (257, 4), (297, 18), (928, 8), (944, 1), (960, 24)], [289, 15, 41, 928, 960, 30, 56, 688, 86, 720]⟩,
  ⟨106499129499650704325252907216, [(15, 38), (30, 11), (70, 9), (86, 26), (320, 4), (448, 38), (464, 6), (809, 33), (928, 38)], [801, 15, 553, 30, 86, 56, 176, 208, 448, 928]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows48_ok : Rows48.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows49 : List Row := [
  ⟨18605403828966783547169735248, [(15, 2), (30, 1), (86, 2), (417, 1), (928, 2), (960, 1)], [417, 15, 41, 928, 560, 960, 592, 30, 86, 56]⟩,
  ⟨37174504418248050620610019408, [(86, 1), (992, 1), (993, 1)], [15, 929, 41, 30, 86, 56, 960]⟩,
  ⟨106499147208525155823910813776, [(86, 1), (992, 1)], [929, 15, 553, 30, 86, 56, 448]⟩,
  ⟨18587336202376995261842883408, [(15, 6), (70, 9), (94, 2), (169, 9), (832, 4), (848, 2), (880, 3), (928, 10)], [15, 169, 30, 56, 816, 848, 86, 928]⟩,
  ⟨18605401433124965280010568304, [(14, 3), (15, 3), (30, 1), (387, 2), (864, 4), (992, 3)], [385, 15, 131, 992, 624, 30, 84, 56]⟩,
  ⟨37174502022406232353450852464, [(15, 39), (30, 23), (124, 34), (880, 1), (897, 3), (899, 14), (992, 63)], [897, 15, 131, 30, 84, 56, 112, 992]⟩,
  ⟨614655983807797676161976549808, [(384, 1), (496, 1), (513, 1), (527, 1), (768, 1)], [496, 527, 67, 194, 60]⟩,
  ⟨614655986168980917596799287728, [(384, 1), (496, 3), (515, 1), (579, 1)], [496, 527, 60, 67]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows49_ok : Rows49.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows50 : List Row := [
  ⟨18641653861458844571604271792, [(15, 14), (60, 10), (323, 11), (752, 9), (896, 8)], [15, 60, 323, 960, 752]⟩,
  ⟨74348955633336745158141788400, [(15, 1), (60, 1), (240, 1), (771, 1), (960, 1)], [771, 15, 60, 240, 960]⟩,
  ⟨18714189698868350204657746608, [(112, 1), (263, 4), (896, 1), (1008, 3)], [263, 896, 752, 15, 73, 28, 120, 42]⟩,
  ⟨614655983805494084952543019440, [(496, 1), (527, 1), (768, 2)], [496, 527, 42, 162, 28, 84, 56, 69]⟩,
  ⟨614655986166677326387365757360, [(496, 5), (519, 2), (523, 2), (527, 1), (896, 4)], [496, 527, 69, 28, 84, 42, 56]⟩,
  ⟨18587284093854615207962100528, [(15, 7), (28, 1), (42, 1), (67, 1), (133, 1), (816, 3), (864, 3), (912, 3), (960, 3)], [15, 67, 133, 193, 42, 98, 28, 148, 816, 56, 912, 864, 960]⟩,
  ⟨122574206663855869759136351120, [(15, 4), (99, 4), (480, 2), (540, 2), (912, 3)], [912, 432, 480, 15, 540, 664, 99]⟩,
  ⟨18587275829721151382351659920, [(15, 13), (99, 11), (156, 11), (816, 5), (864, 5), (912, 5), (960, 5)], [15, 99, 816, 912, 156, 864, 960]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows50_ok : Rows50.all cert = true := by decide +kernel
end Core10

/- Exact cut witnesses for ten-vertex remainders. -/
namespace Core10
def Rows51 : List Row := [
  ⟨122574239720565365034594485136, [(15, 19), (99, 28), (352, 20), (668, 28), (816, 25), (912, 5)], [912, 304, 352, 448, 15, 668, 99]⟩,
  ⟨18587351535158829886351491984, [(15, 4), (99, 5), (156, 6), (864, 4), (912, 1), (944, 5)], [15, 99, 816, 912, 156, 864]⟩,
  ⟨484799267358276330314564977224, [(391, 2), (448, 1), (632, 2), (704, 1), (768, 1)], [391, 35, 21, 49, 632, 14, 42, 28, 192]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem Rows51_ok : Rows51.all cert = true := by decide +kernel
end Core10

/- The table covers exactly the keys of the last induction level. -/
namespace Core10
lemma combineBook {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  rw [List.all_append,ha,hb]
  rfl
def book := Rows00 ++ Rows01 ++ Rows02 ++ Rows03 ++ Rows04 ++ Rows05 ++ Rows06 ++ Rows07 ++ Rows08 ++ Rows09 ++ Rows10 ++ Rows11 ++ Rows12 ++ Rows13 ++ Rows14 ++ Rows15 ++ Rows16 ++ Rows17 ++ Rows18 ++ Rows19 ++ Rows20 ++ Rows21 ++ Rows22 ++ Rows23 ++ Rows24 ++ Rows25 ++ Rows26 ++ Rows27 ++ Rows28 ++ Rows29 ++ Rows30 ++ Rows31 ++ Rows32 ++ Rows33 ++ Rows34 ++ Rows35 ++ Rows36 ++ Rows37 ++ Rows38 ++ Rows39 ++ Rows40 ++ Rows41 ++ Rows42 ++ Rows43 ++ Rows44 ++ Rows45 ++ Rows46 ++ Rows47 ++ Rows48 ++ Rows49 ++ Rows50 ++ Rows51
set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem book_ok : book.all cert = true := by
  exact (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook (combineBook Rows00_ok Rows01_ok) Rows02_ok) Rows03_ok) Rows04_ok) Rows05_ok) Rows06_ok) Rows07_ok) Rows08_ok) Rows09_ok) Rows10_ok) Rows11_ok) Rows12_ok) Rows13_ok) Rows14_ok) Rows15_ok) Rows16_ok) Rows17_ok) Rows18_ok) Rows19_ok) Rows20_ok) Rows21_ok) Rows22_ok) Rows23_ok) Rows24_ok) Rows25_ok) Rows26_ok) Rows27_ok) Rows28_ok) Rows29_ok) Rows30_ok) Rows31_ok) Rows32_ok) Rows33_ok) Rows34_ok) Rows35_ok) Rows36_ok) Rows37_ok) Rows38_ok) Rows39_ok) Rows40_ok) Rows41_ok) Rows42_ok) Rows43_ok) Rows44_ok) Rows45_ok) Rows46_ok) Rows47_ok) Rows48_ok) Rows49_ok) Rows50_ok) Rows51_ok)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem keys : book.map Row.g = Scan.level10 := by decide +kernel
end Core10

/- From the empty graph to all triangle-free ten-vertex remainders in
the required density interval. Each extension deletes a minimum-degree
vertex. The inequalities relating the thresholds use the handshaking bound. -/
namespace Scan
open Nine SimpleGraph Finset
open scoped Classical

theorem baseCase : Complete 0 0 level0 := by
  intro K _ T size _ _
  refine ⟨0,by simp [level0],?_⟩
  let e : Fin 0 ≃ ↥(T : Set V) :=
    Fintype.equivOfCardEq (by simp [size])
  exact ⟨e,fun i => Fin.elim0 i⟩

theorem stage1 : Complete 1 0 level1 :=
  advance (n := 0) (lo := 0) (next := 0) data0 baseCase keys0 ok0
    (by intro k d hn hu hd; omega)

theorem stage2 : Complete 2 1 level2 :=
  advance (n := 1) (lo := 0) (next := 1) data1 stage1 keys1 ok1
    (by intro k d hn hu hd; omega)

theorem stage3 : Complete 3 2 level3 :=
  advance (n := 2) (lo := 1) (next := 2) data2 stage2 keys2 ok2
    (by intro k d hn hu hd; omega)

theorem stage4 : Complete 4 3 level4 :=
  advance (n := 3) (lo := 2) (next := 3) data3 stage3 keys3 ok3
    (by intro k d hn hu hd; omega)

theorem stage5 : Complete 5 5 level5 :=
  advance (n := 4) (lo := 3) (next := 5) data4 stage4 keys4 ok4
    (by intro k d hn hu hd; omega)

theorem stage6 : Complete 6 7 level6 :=
  advance (n := 5) (lo := 5) (next := 7) data5 stage5 keys5 ok5
    (by intro k d hn hu hd; omega)

theorem stage7 : Complete 7 9 level7 :=
  advance (n := 6) (lo := 7) (next := 9) data6 stage6 keys6 ok6
    (by intro k d hn hu hd; omega)

theorem stage8 : Complete 8 12 level8 :=
  advance (n := 7) (lo := 9) (next := 12) data7 stage7 keys7 ok7
    (by intro k d hn hu hd; omega)

theorem stage9 : Complete 9 15 level9 :=
  advance (n := 8) (lo := 12) (next := 15) data8 stage8 keys8 ok8
    (by intro k d hn hu hd; omega)

theorem stage10 : Complete 10 18 level10 :=
  advance (n := 9) (lo := 15) (next := 18) data9 stage9 keys9 ok9
    (by intro k d hn hu hd; omega)


theorem mid (K : SimpleGraph V) (tri : K.CliqueFree 3)
    (N R : Finset V) (n : N.card = 11) (v : V) (vr : v ∈ R)
    (iso : ∀ i ∈ R, ¬ K.Adj v i) (size : (R.erase v).card = 10)
    (lo : 36 ≤ ∑ i ∈ R.erase v, ((R.erase v).filter (K.Adj i)).card)
    (hi : (∑ i ∈ R.erase v, ((R.erase v).filter (K.Adj i)).card) ≤ 42) :
    ∃ S ⊆ R, score K N R S < 32 := by
  obtain ⟨g,hg,e,he⟩ := stage10 K tri _ size lo hi
  rw [← Core10.keys] at hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  exact Core10.liftCertificate K tri N R n v vr iso r (List.all_eq_true.mp Core10.book_ok r hr) e he

/-- This version needs no maximality, quotient exclusion or minimum degree. -/
theorem highCut (K : SimpleGraph V) (tri : K.CliqueFree 3) (W : Finset V) (size : W.card = 22)
    (v : V) (hv : v ∈ W) (low : 11 ≤ (W.filter (K.Adj v)).card)
    (high : (W.filter (K.Adj v)).card ≤ 12) :
    let N := W.filter (K.Adj v)
    let R := W \ N
    ∃ S ⊆ R, score K N R S ≤ 34 := by
  intro N R
  have vr : v ∈ R := mem_sdiff.mpr ⟨hv,by simp [N]⟩
  have iso : ∀ i ∈ R, ¬ K.Adj v i := fun i hi e =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
  have mass : (R.erase v).card = 22 - N.card - 1 := by
    rw [card_erase_of_mem vr]
    unfold R
    rw [card_sdiff_of_subset (show N ⊆ W from filter_subset _ _),size]
  change 11 ≤ N.card at low
  change N.card ≤ 12 at high
  by_cases h : N.card = 12
  · exact degreeTwelve K tri N R v vr iso h (by omega)
  have n : N.card = 11 := by omega
  have t : (R.erase v).card = 10 := by omega
  obtain ⟨k,hk⟩ := evenVol K (R.erase v)
  by_cases sparse : k ≤ 17
  · refine ⟨∅,empty_subset _,?_⟩
    rw [emptyScore K N R v vr iso,hk]
    omega
  by_cases dense : 22 ≤ k
  · obtain ⟨S,sub,cheap⟩ := degreeElevenDense K tri N R v vr iso n t (by omega)
    exact ⟨S,sub,by omega⟩
  obtain ⟨S,sub,cheap⟩ := mid K tri N R n v vr iso t (by omega) (by omega)
  exact ⟨S,sub,by omega⟩
end Scan

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro W size K tri _ _ _ _ v hv _ lo hi
  exact fun _ => Scan.highCut K tri W size v hv lo hi
