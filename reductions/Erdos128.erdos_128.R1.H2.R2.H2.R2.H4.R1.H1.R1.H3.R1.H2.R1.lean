import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1

/-!
The endpoints of the maximum-degree-sum edge give two independent neighborhoods.
The bipartition of the remaining vertices gives two more independent classes.
Separating the endpoints gives six classes for the small orders. At larger
orders we also split the four original classes by each vertex neighborhood.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1

private def remainder {V : Type} (G : SimpleGraph V) (u v : V) : Set V :=
  Set.univ \ (G.neighborSet u ∪ G.neighborSet v)

/-- The first two labels refer to the neighborhoods. The rest are residual colors. -/
private def block {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {k : ℕ}
    (c : (G.induce (remainder G u v)).Coloring (Fin k)) (x : V) :
    Sum (Fin 2) (Fin k) :=
  if hu : G.Adj u x then .inl 0
    else if hv : G.Adj v x then .inl 1
    else .inr (c ⟨x, by simp [remainder, SimpleGraph.mem_neighborSet, hu, hv]⟩)

private lemma block_valid {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {k : ℕ}
    (hTF : G.CliqueFree 3) (c : (G.induce (remainder G u v)).Coloring (Fin k))
    {x y : V} (hxy : G.Adj x y) : block c x ≠ block c y := by
  intro heq
  by_cases hux : G.Adj u x
  · by_cases huy : G.Adj u y
    · exact not_adj_of_cliqueFree_three hTF hux hxy huy
    · by_cases hvy : G.Adj v y <;> simp [block, hux, huy, hvy] at heq
  · by_cases huy : G.Adj u y
    · by_cases hvx : G.Adj v x <;> simp [block, hux, huy, hvx] at heq
    · by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
      · exact not_adj_of_cliqueFree_three hTF hvx hxy hvy
      · simp [block, hux, huy, hvx, hvy] at heq
      · simp [block, hux, huy, hvx, hvy] at heq
      · have hx : x ∈ remainder G u v := by
          simp [remainder, SimpleGraph.mem_neighborSet, hux, hvx]
        have hy : y ∈ remainder G u v := by
          simp [remainder, SimpleGraph.mem_neighborSet, huy, hvy]
        exact c.valid (show (G.induce (remainder G u v)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          (by simpa [block, hux, huy, hvx, hvy] using heq)

private def fiber {V K : Type} [Fintype V] [DecidableEq K] (p : V → K) (i : K) : Finset V :=
  Finset.univ.filter (fun x => p x = i)

/-- The entry counts ordered adjacent pairs from block `i` to block `j`. -/
private def blockEdges {V K : Type} [Fintype V] [DecidableEq K] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → K) (i j : K) : ℕ :=
  ∑ x ∈ fiber p i, ((fiber p j).filter (G.Adj x)).card

/-- Every vector of block weights with enough mass has too many edges. -/
private def CutFloor {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) : Prop :=
  (∀ x y, G.Adj x y → p x ≠ p y) ∧
  ∀ w : K → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ i, (fiber p i).card * w i →
    (Fintype.card V : ℚ) ^ 2 < 25 * ∑ i, ∑ j, blockEdges G p i j * w i * w j

private lemma sum_blocks {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (p : V → K) (f : V → M) :
    ∑ x : V, f x = ∑ i : K, ∑ x ∈ fiber p i, f x :=
  (Finset.sum_fiberwise_of_maps_to (g := p) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f).symm

private lemma blockEdges_weighted {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (w : K → ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w (p x) * w (p y) else 0) =
      ∑ i : K, ∑ j : K, blockEdges G p i j * w i * w j := by
  rw [sum_blocks p (fun x => ∑ y, if G.Adj x y then w (p x) * w (p y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [sum_blocks p (fun y => if G.Adj _ y then w (p _) * w (p y) else 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockEdges, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxi : p x = i := (Finset.mem_filter.mp hx).2
  have hyj (y : V) (hy : y ∈ fiber p j) : p y = j := (Finset.mem_filter.mp hy).2
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _y ∈ (fiber p j).filter (G.Adj x), w i * w j := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hxi, hyj y (Finset.mem_filter.mp hy).1]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma cutFloor_of_no_half {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K)
    (hp : ∀ x y, G.Adj x y → p x ≠ p y)
    (hno : ¬ ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2) : CutFloor G p := by
  refine ⟨hp, ?_⟩
  intro w hw hmass
  have hmass' : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x : V, w (p x) := by
    rw [sum_blocks p (fun x => w (p x))]
    refine hmass.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2.symm
  by_contra! hcost
  rw [← blockEdges_weighted G p w] at hcost
  exact hno (fractional_sparse_half G (w ∘ p) (fun x => hw (p x)) hmass' hcost)

private def SparseHalf {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

private abbrev Blocks := Sum (Fin 2) (Fin 2)

/-- The two endpoints have separate labels after the four original classes. -/
private def anchorBlock {V : Type} [DecidableEq V] (p : V → Blocks) (u v x : V) : Fin 6 :=
  if x = v then 4 else if x = u then 5
  else match p x with
    | .inl i => if i = 0 then 0 else 1
    | .inr i => if i = 0 then 2 else 3

/-- The six-block arithmetic at orders below 21. -/
def H1 : Prop :=
  ∀ (n a b : ℕ) (s : Fin 6 → ℕ) (m : Fin 6 → Fin 6 → ℕ),
    12 ≤ n → n < 21 → 41 * n < 250 * a → a ≤ b →
    1000 * a < 312 * n → 1000 * b < 312 * n →
    s 0 + 1 = a → s 1 + 1 = b → s 4 = 1 → s 5 = 1 →
    (∑ i, s i) = n → n ≤ 2 * (s 2 + s 3) → 9 * (s 2 + s 3) < 5 * n →
    8 * s 2 < 3 * n → 8 * s 3 < 3 * n →
    (∀ i, m i i = 0) → (∀ i j, m i j = m j i) →
    (∀ j, m 4 j = if j = 1 ∨ j = 5 then s j else 0) →
    (∀ j, m 5 j = if j = 0 ∨ j = 4 then s j else 0) →
    (∃ e : ℕ, 2 * e = (∑ i, ∑ j, m i j) ∧
      n ^ 2 < 9 * e ∧ 8 * e ≤ n ^ 2 ∧ 4 * e ≤ n * (a + b)) →
    ∃ w : Fin 6 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      ((n / 2 : ℕ) : ℚ) ≤ (∑ i, s i * w i) ∧
      25 * (∑ i, ∑ j, m i j * w i * w j) ≤ (n : ℚ) ^ 2

/-- Large orders with cuts taken on the four classes and their two refinements. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Fin 2 ⊕ Fin 2),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let D := ∑ x, d x ^ 2
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    21 ≤ n → G.CliqueFree 3 → ¬ G.Colorable 3 →
    n^2 < 9*e → 8*e ≤ n^2 → 2*D ≤ n*e →
    11240*D + 931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2*S.ncard ∧ n^2 < 50*E S) →
    (∀ x y, G.Adj x y → 2*(d x + d y) ≤ n) →
    10*n*e < 6*D + n^3 →
    3*n*D + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 1000*d x < 312*n) → (∃ x, 4*d x ≤ n) →
    G.Adj u v → d u ≤ d v → 41*n < 250*d u → 4*e ≤ n*(d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2*R.ncard → 9*R.ncard < 5*n →
    n^2 < 50*E R → 1000*E R < 47*n^2 →
    (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
    (∀ x y, G.Adj x y → p x ≠ p y) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ w : V → ℚ,
      ((∀ x y, p x = p y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → w x = w y) ∨
       (∃ z, ∀ x y, p x = p y → (G.Adj z x ↔ G.Adj z y) → w x = w y)) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
    ∃ S : Set V, n ≤ 2*S.ncard + 1 ∧ 50*E S ≤ n^2

section Helpers

private lemma row_sum {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (i : K) :
    ∑ j, blockEdges G p i j = ∑ x ∈ fiber p i, (G.neighborSet x).ncard := by
  classical
  unfold blockEdges
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ncard_neighborSet_eq_card_filter]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact (sum_blocks p (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm

private lemma fiber_isIndep {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) (p : V → K) (hp : ∀ x y, G.Adj x y → p x ≠ p y) (i : K) :
    G.IsIndepSet (fiber p i : Set V) := by
  intro x hx y hy _
  exact fun hxy => hp x y hxy
    ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm)

private lemma blockEdges_symm {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (i j : K) :
    blockEdges G p i j = blockEdges G p j i := by
  simp only [blockEdges, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have hs : ¬ G.Adj y x := fun hyx => h hyx.symm
    simp [h, hs]

private lemma sum_residual_fibers {V M : Type} [Fintype V] [AddCommMonoid M]
    (p : V → Blocks) (S : Finset V) (f : V → M)
    (hS : ∀ x, x ∈ S ↔ ∃ i : Fin 2, p x = .inr i) :
    ∑ x ∈ S, f x = ∑ i : Fin 2, ∑ x ∈ fiber p (.inr i), f x := by
  classical
  have hfilter : Finset.univ.filter (fun x => x ∈ S) = S := by ext x; simp
  calc
    _ = ∑ x : V, if x ∈ S then f x else 0 := by rw [← Finset.sum_filter, hfilter]
    _ = _ := by
      rw [sum_blocks p, Fintype.sum_sum_type]
      have hleft : (∑ i : Fin 2, ∑ x ∈ fiber p (.inl i), if x ∈ S then f x else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x hx => ?_
        have hx' : p x = .inl i := (Finset.mem_filter.mp hx).2
        have hn : x ∉ S := by simp [hS x, hx']
        rw [if_neg hn]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
      exact if_pos ((hS x).2 ⟨i, (Finset.mem_filter.mp hx).2⟩)

private lemma residual_size {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (c : (G.induce (remainder G u v)).Coloring (Fin 2)) :
    (∑ i : Fin 2, (fiber (block c) (.inr i)).card) = (remainder G u v).ncard := by
  classical
  let p := block c
  let S := (remainder G u v).toFinset
  have hcoe : (S : Set V) = remainder G u v := Set.coe_toFinset _
  have hS (x : V) : x ∈ S ↔ ∃ i : Fin 2, p x = .inr i := by
    rw [← Finset.mem_coe, hcoe]
    by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;>
      simp [p, block, remainder, SimpleGraph.mem_neighborSet, hu, hv]
  rw [← hcoe, Set.ncard_coe_finset]
  simpa using (sum_residual_fibers p S (fun _ => (1 : ℕ)) hS).symm

private lemma block_zero {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (c : (G.induce (remainder G u v)).Coloring (Fin 2)) (x : V) :
    block c x = .inl 0 ↔ G.Adj u x := by
  by_cases hu : G.Adj u x
  · simp [block, hu]
  · by_cases hv : G.Adj v x <;> simp [block, hu, hv]

private lemma block_one {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hTF : G.CliqueFree 3) (huv : G.Adj u v)
    (c : (G.induce (remainder G u v)).Coloring (Fin 2)) (x : V) :
    block c x = .inl 1 ↔ G.Adj v x := by
  by_cases hv : G.Adj v x
  · have hu : ¬ G.Adj u x := fun hu => not_adj_of_cliqueFree_three hTF huv hv hu
    simp [block, hu, hv]
  · by_cases hu : G.Adj u x <;> simp [block, hu, hv]

private lemma anchor_zero {V : Type} [DecidableEq V] (p : V → Blocks) (u v x : V) :
    anchorBlock p u v x = 0 ↔ x ≠ v ∧ x ≠ u ∧ p x = .inl 0 := by
  unfold anchorBlock
  split_ifs with h₁ h₂
  all_goals try simp [*]
  cases h : p x with
  | inl i => fin_cases i <;> simp [*]
  | inr i => fin_cases i <;> simp [*]

private lemma anchor_one {V : Type} [DecidableEq V] (p : V → Blocks) (u v x : V) :
    anchorBlock p u v x = 1 ↔ x ≠ v ∧ x ≠ u ∧ p x = .inl 1 := by
  unfold anchorBlock
  split_ifs with h₁ h₂
  all_goals try simp [*]
  cases h : p x with
  | inl i => fin_cases i <;> simp [*]
  | inr i => fin_cases i <;> simp [*]

private lemma anchor_residual {V : Type} [DecidableEq V] (p : V → Blocks) (u v x : V)
    (i : Fin 2) :
    anchorBlock p u v x = (if i = 0 then 2 else 3) ↔
      x ≠ v ∧ x ≠ u ∧ p x = .inr i := by
  by_cases hv : x = v
  · fin_cases i <;> simp [anchorBlock, hv]
  by_cases hu : x = u
  · simp only [anchorBlock, if_neg hv, if_pos hu]
    fin_cases i <;> simp [hu]
  cases h : p x with
  | inl j => fin_cases i <;> fin_cases j <;> simp [anchorBlock, hv, hu, h]
  | inr j => fin_cases i <;> fin_cases j <;> simp [anchorBlock, hv, hu, h]

private lemma anchor_four {V : Type} [DecidableEq V] (p : V → Blocks) (u v x : V) :
    anchorBlock p u v x = 4 ↔ x = v := by
  by_cases hv : x = v
  · simp [anchorBlock, hv]
  by_cases hu : x = u
  · simp [anchorBlock, hu]
  cases h : p x <;> simp [anchorBlock, hv, hu, h] <;> split <;> decide

private lemma anchor_five {V : Type} [DecidableEq V] (p : V → Blocks) (u v x : V) :
    anchorBlock p u v x = 5 ↔ x ≠ v ∧ x = u := by
  by_cases hv : x = v
  · simp [anchorBlock, hv]
  by_cases hu : x = u
  · have hne : u ≠ v := fun h => hv (hu.trans h)
    simp [anchorBlock, hu, hne]
  cases h : p x <;> simp [anchorBlock, hv, hu, h] <;> split <;> decide

private lemma anchor_valid {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (p : V → Blocks) (u v : V) (hp : ∀ x y, G.Adj x y → p x ≠ p y) :
    ∀ x y, G.Adj x y → anchorBlock p u v x ≠ anchorBlock p u v y := by
  intro x y hxy heq
  generalize hi : anchorBlock p u v x = i
  have hj := heq.symm.trans hi
  fin_cases i
  · exact hp x y hxy ((anchor_zero p u v x |>.mp hi).2.2.trans
      (anchor_zero p u v y |>.mp hj).2.2.symm)
  · exact hp x y hxy ((anchor_one p u v x |>.mp hi).2.2.trans
      (anchor_one p u v y |>.mp hj).2.2.symm)
  · have hr (z : V) (hz : anchorBlock p u v z = 2) : p z = .inr 0 :=
      ((anchor_residual p u v z 0).mp (by simpa using hz)).2.2
    exact hp x y hxy ((hr x hi).trans (hr y hj).symm)
  · have hr (z : V) (hz : anchorBlock p u v z = 3) : p z = .inr 1 :=
      ((anchor_residual p u v z 1).mp (by simpa using hz)).2.2
    exact hp x y hxy ((hr x hi).trans (hr y hj).symm)
  · exact hxy.ne (((anchor_four p u v x).mp hi).trans ((anchor_four p u v y).mp hj).symm)
  · exact hxy.ne (((anchor_five p u v x).mp hi).2.trans ((anchor_five p u v y).mp hj).2.symm)

private lemma blockEdges_diag {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K)
    (hp : ∀ x y, G.Adj x y → p x ≠ p y) (i : K) :
    blockEdges G p i i = 0 := by
  unfold blockEdges
  refine Finset.sum_eq_zero fun x hx => ?_
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hp x y (Finset.mem_filter.mp hy).2
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.symm)

private lemma singleton_row {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) {i j : K} {z : V}
    (hi : fiber p i = {z}) (P : K → Prop) [DecidablePred P]
    (h : ∀ x, G.Adj z x ↔ P (p x)) :
    blockEdges G p i j = if P j then (fiber p j).card else 0 := by
  rw [blockEdges, hi, Finset.sum_singleton]
  by_cases hj : P j
  · rw [if_pos hj, Finset.filter_true_of_mem]
    intro x hx
    exact (h x).mpr (by simpa only [(Finset.mem_filter.mp hx).2] using hj)
  · rw [if_neg hj, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hx
    exact hj (by simpa only [(Finset.mem_filter.mp hmem).2] using (h x).mp hadj)

private lemma small_half (small : H1)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (c : (G.induce (remainder G u v)).Coloring (Fin 2))
    (hTF : G.CliqueFree 3) (huv : G.Adj u v)
    (halpha : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (hn : 12 ≤ Fintype.card V) (hsmall : Fintype.card V < 21)
    (ha : 41 * Fintype.card V < 250 * (G.neighborSet u).ncard)
    (hab : (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard)
    (hdeg : ∀ x, 1000 * (G.neighborSet x).ncard < 312 * Fintype.card V)
    (hrlo : Fintype.card V ≤ 2 * (remainder G u v).ncard)
    (hrhi : 9 * (remainder G u v).ncard < 5 * Fintype.card V)
    (he9 : Fintype.card V ^ 2 < 9 * G.edgeSet.ncard)
    (he8 : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (he4 : 4 * G.edgeSet.ncard ≤ Fintype.card V *
      ((G.neighborSet u).ncard + (G.neighborSet v).ncard)) :
    SparseHalf G := by
  let p := block c
  let q := anchorBlock p u v
  let s := fun i => (fiber q i).card
  let m := blockEdges G q
  have hp (x y : V) (hxy : G.Adj x y) : p x ≠ p y := block_valid hTF c hxy
  have hq := anchor_valid p u v hp
  have hpu (x : V) : p x = .inl 0 ↔ G.Adj u x := block_zero c x
  have hpv (x : V) : p x = .inl 1 ↔ G.Adj v x := block_one hTF huv c x
  have h0 (x : V) : q x = 0 ↔ x ≠ v ∧ G.Adj u x := by
    rw [anchor_zero, hpu]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.ne.symm, h.2⟩⟩
  have h1 (x : V) : q x = 1 ↔ x ≠ u ∧ G.Adj v x := by
    rw [anchor_one, hpv]
    exact ⟨fun h => h.2, fun h => ⟨h.2.ne.symm, h⟩⟩
  have h4 (x : V) : q x = 4 ↔ x = v := anchor_four p u v x
  have h5 (x : V) : q x = 5 ↔ x = u :=
    (anchor_five p u v x).trans
      ⟨And.right, fun h => ⟨fun hx => huv.ne (h.symm.trans hx), h⟩⟩
  have hr (i : Fin 2) (x : V) :
      q x = (if i = 0 then 2 else 3) ↔ p x = .inr i := by
    rw [anchor_residual]
    refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
    · intro hx
      have he : p v = .inr i := hx ▸ h
      rw [(hpu v).mpr huv] at he
      cases he
    · intro hx
      have he : p u = .inr i := hx ▸ h
      rw [(hpv u).mpr huv.symm] at he
      cases he
  have hf0 : insert v (fiber q 0) = (Finset.univ : Finset V).filter (G.Adj u) := by
    ext x
    simp only [Finset.mem_insert, fiber, Finset.mem_filter, Finset.mem_univ, true_and, h0]
    by_cases hx : x = v <;> simp [hx, huv]
  have hf1 : insert u (fiber q 1) = (Finset.univ : Finset V).filter (G.Adj v) := by
    ext x
    simp only [Finset.mem_insert, fiber, Finset.mem_filter, Finset.mem_univ, true_and, h1]
    by_cases hx : x = u <;> simp [hx, huv.symm]
  have hs0 : s 0 + 1 = (G.neighborSet u).ncard := by
    have hmem : v ∉ fiber q 0 := by simp [fiber, h0]
    rw [ncard_neighborSet_eq_card_filter, ← hf0, Finset.card_insert_of_notMem hmem]
  have hs1 : s 1 + 1 = (G.neighborSet v).ncard := by
    have hmem : u ∉ fiber q 1 := by simp [fiber, h1]
    rw [ncard_neighborSet_eq_card_filter, ← hf1, Finset.card_insert_of_notMem hmem]
  have hf4 : fiber q 4 = {v} := by ext x; simp [fiber, h4]
  have hf5 : fiber q 5 = {u} := by ext x; simp [fiber, h5]
  have hfR (i : Fin 2) : fiber q (if i = 0 then 2 else 3) = fiber p (.inr i) := by
    ext x
    simp [fiber, hr]
  have hf2 : fiber q 2 = fiber p (.inr 0) := by simpa using hfR 0
  have hf3 : fiber q 3 = fiber p (.inr 1) := by simpa using hfR 1
  have hsR : s 2 + s 3 = (remainder G u v).ncard := by
    dsimp [s]
    rw [hf2, hf3]
    simpa only [Fin.sum_univ_two] using residual_size G c
  have hsize (i : Fin 2) : 8 * (fiber p (.inr i)).card < 3 * Fintype.card V := by
    simpa only [Set.ncard_coe_finset] using halpha _ (fiber_isIndep G p hp (.inr i))
  have hs2 : 8 * s 2 < 3 * Fintype.card V := by simpa only [s, hf2] using hsize 0
  have hs3 : 8 * s 3 < 3 * Fintype.card V := by simpa only [s, hf3] using hsize 1
  have hm4 (j : Fin 6) : m 4 j = if j = 1 ∨ j = 5 then s j else 0 := by
    apply singleton_row G q hf4 (fun i => i = 1 ∨ i = 5)
    intro x
    rw [h1, h5]
    by_cases hx : x = u <;> simp [hx, huv.symm]
  have hm5 (j : Fin 6) : m 5 j = if j = 0 ∨ j = 4 then s j else 0 := by
    apply singleton_row G q hf5 (fun i => i = 0 ∨ i = 4)
    intro x
    rw [h0, h4]
    by_cases hx : x = v <;> simp [hx, huv]
  have htotal : 2 * G.edgeSet.ncard = ∑ i, ∑ j, m i j := by
    dsimp [m]
    simp_rw [row_sum]
    rw [two_mul_edgeSet_ncard]
    exact sum_blocks q (fun x => (G.neighborSet x).ncard)
  have hmass : (∑ i, s i) = Fintype.card V := by
    simpa [s] using (sum_blocks q (fun _ => (1 : ℕ))).symm
  obtain ⟨w, hw, hmw, hcw⟩ :=
    small _ _ _ s m hn hsmall ha hab (hdeg u) (hdeg v) hs0 hs1
      (by simp [s, hf4]) (by simp [s, hf5]) hmass (by rwa [hsR]) (by rwa [hsR])
      hs2 hs3 (blockEdges_diag G q hq) (blockEdges_symm G q) hm4 hm5
      ⟨G.edgeSet.ncard, htotal, he9, he8, he4⟩
  by_contra hno
  exact (not_le_of_gt ((cutFloor_of_no_half G q hq hno).2 w hw hmw)) hcw

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1.H2 := by
  intro small large V _ G n e N d E hTF hn _ hnot3 he9 he8 hD hmom halpha
    hC5 hpair htriple hquad hcub hcomp hdeg hmin hsum hedge hC4
  classical
  obtain ⟨u, v, huv, hab, ha, he4, hmax, hrcard, hrlo, hrel, hrhi, hreu, c⟩ := hedge
  obtain ⟨c⟩ := c
  by_cases hlarge : 21 ≤ n
  · by_contra hno
    refine hno (large V G u v (block c) hlarge hTF hnot3 he9 he8 hD hmom halpha
      hC5 hpair htriple hsum hquad hcub hcomp
      hdeg hmin huv hab ha he4 hmax hrcard hrlo hrhi hrel hreu
      (fun x => ⟨block_zero c x, block_one hTF huv c x⟩)
      (fun _ _ h => block_valid hTF c h) (hC4 hlarge) ?_)
    intro w _ hbox hmass
    by_contra! hcost
    exact hno (fractional_sparse_half G w hbox hmass hcost)
  · exact small_half small G c hTF huv halpha hn (Nat.lt_of_not_ge hlarge) ha hab hdeg
      hrlo hrhi he9 he8 he4

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1
