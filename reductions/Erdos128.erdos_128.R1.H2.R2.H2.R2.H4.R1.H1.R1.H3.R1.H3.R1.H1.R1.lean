import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1

/-!
The block support either admits a merge, or is complete. In the complete case,
cuts may split each block by a vertex neighborhood. The block edge counts also
satisfy the degree caps from the maximum-degree-sum edge.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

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

private def CoreBounds {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : Prop :=
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := remainder G u v
    G.CliqueFree 3 ∧ 12 ≤ n ∧ G.Colorable 4 ∧ ¬ G.Colorable 3 ∧
    n ^ 2 < 9 * e ∧ 8 * e ≤ n ^ 2 ∧
    2 * (∑ x, d x ^ 2) ≤ n * e ∧
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e ∧
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) ∧
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) ∧
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 ∧
    (∀ x, 1000 * d x < 312 * n) ∧ (∃ x, 4 * d x ≤ n) ∧
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) ∧
    (21 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∧
    G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
    d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ n ^ 2 < 50 * E R ∧
    9 * R.ncard < 5 * n ∧ 1000 * E R < 47 * n ^ 2 ∧ ¬ (G.induce R).Colorable 2 ∧ (G.induce R).Colorable 3

private def SparseHalf {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

private abbrev Blocks := Sum (Fin 2) (Fin 3)

private def splitBlock {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → Blocks) (z : V) (x : V) : Blocks × Bool :=
  (p x, decide (G.Adj z x))

private def BlockBounds {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Blocks) : Prop :=
  let n := Fintype.card V
  let d := fun x => (G.neighborSet x).ncard
  let s := fun i => (fiber p i).card
  let b := blockEdges G p
  s (.inl 0) = d u ∧ s (.inl 1) = d v ∧
  (∑ i, s i) = n ∧ 2 * G.edgeSet.ncard = (∑ i, ∑ j, b i j) ∧
  (∑ i : Fin 3, s (.inr i)) = (remainder G u v).ncard ∧
  2 * (G.induce (remainder G u v)).edgeSet.ncard =
    (∑ i : Fin 3, ∑ j : Fin 3, b (.inr i) (.inr j)) ∧
  (∀ i, 8 * s i < 3 * n ∧ 1000 * (∑ j, b i j) ≤ 312 * n * s i) ∧
  (∑ j, b (.inl 0) j) ≤ d u * d v ∧
  (∑ j, b (.inl 1) j) ≤ d u * d v ∧
  (∀ i, b i i = 0) ∧ (∀ i j, b i j = b j i) ∧
  (∀ i j, b i j ≤ s i * s j)

private lemma merge_blocks {V : Type} {G : SimpleGraph V} {p : V → Blocks}
    (hp : ∀ x y, G.Adj x y → p x ≠ p y) {i j : Blocks} (hij : i ≠ j)
    (hmissing : ∀ x y, p x = i → p y = j → ¬ G.Adj x y) :
    ∃ m : Blocks → Fin 4, ∀ x y, G.Adj x y → m (p x) ≠ m (p y) := by
  classical
  let m : Blocks → {k : Blocks // k ≠ j} := fun k =>
    if hk : k = j then ⟨i, hij⟩ else ⟨k, hk⟩
  have hcard : Fintype.card {k : Blocks // k ≠ j} = 4 := by
    rw [Fintype.card_subtype_compl (fun k : Blocks => k = j), Fintype.card_subtype_eq]
    simp [Blocks]
  let f := Fintype.equivFinOfCardEq hcard
  refine ⟨f ∘ m, ?_⟩
  intro x y hxy heq
  have hval := congrArg Subtype.val (f.injective heq)
  by_cases hx : p x = j <;> by_cases hy : p y = j
  · exact hp x y hxy (hx.trans hy.symm)
  · have hi : i = p y := by simpa [m, hx, hy] using hval
    exact hmissing y x hi.symm hx hxy.symm
  · have hi : p x = i := by simpa [m, hx, hy] using hval
    exact hmissing x y hi hy hxy
  · exact hp x y hxy (by simpa [m, hx, hy] using hval)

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
    (hS : ∀ x, x ∈ S ↔ ∃ i : Fin 3, p x = .inr i) :
    ∑ x ∈ S, f x = ∑ i : Fin 3, ∑ x ∈ fiber p (.inr i), f x := by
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

private lemma residual_counts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (c : (G.induce (remainder G u v)).Coloring (Fin 3)) :
    (∑ i : Fin 3, (fiber (block c) (.inr i)).card) = (remainder G u v).ncard ∧
    2 * (G.induce (remainder G u v)).edgeSet.ncard =
      (∑ i : Fin 3, ∑ j : Fin 3, blockEdges G (block c) (.inr i) (.inr j)) := by
  classical
  let p := block c
  let S := (remainder G u v).toFinset
  have hcoe : (S : Set V) = remainder G u v := Set.coe_toFinset _
  have hS (x : V) : x ∈ S ↔ ∃ i : Fin 3, p x = .inr i := by
    rw [← Finset.mem_coe, hcoe]
    by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;>
      simp [p, block, remainder, SimpleGraph.mem_neighborSet, hu, hv]
  constructor
  · rw [← hcoe, Set.ncard_coe_finset]
    simpa using (sum_residual_fibers p S (fun _ => (1 : ℕ)) hS).symm
  · rw [← hcoe, two_mul_induce_edgeSet_ncard, sum_residual_fibers p S _ hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold blockEdges
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact sum_residual_fibers p S (fun y => if G.Adj x y then (1 : ℕ) else 0) hS

private lemma block_bounds {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (c : (G.induce (remainder G u v)).Coloring (Fin 3))
    (hTF : G.CliqueFree 3) (huv : G.Adj u v)
    (hmax : ∀ x y, G.Adj x y →
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (hdeg : ∀ x, 1000 * (G.neighborSet x).ncard < 312 * Fintype.card V)
    (hα : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V) :
    BlockBounds G u v (block c) := by
  classical
  let p := block c
  let d := fun x => (G.neighborSet x).ncard
  have hp (x y : V) (h : G.Adj x y) : p x ≠ p y := block_valid hTF c h
  have hFu (x : V) : x ∈ fiber p (.inl 0) ↔ G.Adj u x := by
    by_cases hu : G.Adj u x
    · simp [fiber, p, block, hu]
    · by_cases hv : G.Adj v x <;> simp [fiber, p, block, hu, hv]
  have hFv (x : V) : x ∈ fiber p (.inl 1) ↔ G.Adj v x := by
    by_cases hv : G.Adj v x
    · have hu : ¬ G.Adj u x := fun hu => not_adj_of_cliqueFree_three hTF huv hv hu
      simp [fiber, p, block, hu, hv]
    · by_cases hu : G.Adj u x <;> simp [fiber, p, block, hu, hv]
  have hsu : (fiber p (.inl 0)).card = d u := by
    change (fiber p (.inl 0)).card = (G.neighborSet u).ncard
    rw [ncard_neighborSet_eq_card_filter]
    congr 1
    ext x
    simp [hFu]
  have hsv : (fiber p (.inl 1)).card = d v := by
    change (fiber p (.inl 1)).card = (G.neighborSet v).ncard
    rw [ncard_neighborSet_eq_card_filter]
    congr 1
    ext x
    simp [hFv]
  obtain ⟨hsizeR, hedgeR⟩ := residual_counts G c
  refine ⟨hsu, hsv, ?_, ?_, hsizeR, hedgeR, ?_, ?_, ?_, ?_, blockEdges_symm G p, ?_⟩
  · simpa using (sum_blocks p (fun _ => (1 : ℕ))).symm
  · simp_rw [row_sum]
    rw [two_mul_edgeSet_ncard]
    exact sum_blocks p d
  · intro i
    have ha := hα (fiber p i : Set V) (fiber_isIndep G p hp i)
    rw [Set.ncard_coe_finset] at ha
    refine ⟨ha, ?_⟩
    rw [row_sum, Finset.mul_sum]
    calc
      ∑ x ∈ fiber p i, 1000 * d x ≤ ∑ _x ∈ fiber p i, 312 * Fintype.card V :=
        Finset.sum_le_sum fun x _ => (hdeg x).le
      _ = _ := by simp [p, mul_comm]
  · change (∑ j, blockEdges G p (.inl 0) j) ≤ d u * d v
    rw [row_sum G p, ← hsu]
    calc
      ∑ x ∈ fiber p (.inl 0), d x ≤ ∑ _x ∈ fiber p (.inl 0), d v :=
        Finset.sum_le_sum fun x hx => Nat.le_of_add_le_add_left (hmax u x ((hFu x).mp hx))
      _ = _ := by simp
  · change (∑ j, blockEdges G p (.inl 1) j) ≤ d u * d v
    rw [row_sum G p, ← hsv]
    calc
      ∑ x ∈ fiber p (.inl 1), d x ≤ ∑ _x ∈ fiber p (.inl 1), d u :=
        Finset.sum_le_sum fun x hx => Nat.le_of_add_le_add_right (hmax x v ((hFv x).mp hx).symm)
      _ = _ := by simp [mul_comm]
  · intro i
    unfold blockEdges
    refine Finset.sum_eq_zero fun x hx => ?_
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact fiber_isIndep G p hp i (Finset.mem_coe.mpr hx)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1)
      (Finset.mem_filter.mp hy).2.ne (Finset.mem_filter.mp hy).2
  · intro i j
    unfold blockEdges
    calc
      ∑ x ∈ fiber p i, ((fiber p j).filter (G.Adj x)).card ≤
          ∑ _x ∈ fiber p i, (fiber p j).card :=
        Finset.sum_le_sum fun x _ => Finset.card_filter_le _ _
      _ = _ := by simp [p]

/-- When two blocks have no edges between them, their union is an independent class. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (c : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Coloring (Fin 3))
    (m : Sum (Fin 2) (Fin 3) → Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let p : V → Sum (Fin 2) (Fin 3) := fun x =>
      if hu : G.Adj u x then .inl 0 else if hv : G.Adj v x then .inl 1
      else .inr (c ⟨x, by simp [R, SimpleGraph.mem_neighborSet, hu, hv]⟩)
    let q : V → Fin 4 := m ∘ p
    let F : Fin 4 → Finset V := fun i => Finset.univ.filter (fun x => q x = i)
    let bE : Fin 4 → Fin 4 → ℕ := fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    9 * R.ncard < 5 * n → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ x y, G.Adj x y → q x ≠ q y) →
    (∀ w : Fin 4 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (F i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bE i j * w i * w j) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- When an edge joins every pair of blocks, cuts can also split each block by a vertex neighborhood. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (c : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Coloring (Fin 3)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let K := Sum (Fin 2) (Fin 3)
    let p : V → K := fun x =>
      if hu : G.Adj u x then .inl 0 else if hv : G.Adj v x then .inl 1
      else .inr (c ⟨x, by simp [R, SimpleGraph.mem_neighborSet, hu, hv]⟩)
    let F : K → Finset V := fun i => Finset.univ.filter (fun x => p x = i)
    let bE : K → K → ℕ := fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
    let q : V → V → K × Bool := fun z x => (p x, decide (G.Adj z x))
    let Fq := fun z i => Finset.univ.filter (fun x => q z x = i)
    let bEq := fun z i j => ∑ x ∈ Fq z i, ((Fq z j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 → 2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    9 * R.ncard < 5 * n → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ i, 8 * (F i).card < 3 * n ∧ 1000 * (∑ j, bE i j) ≤ 312 * n * (F i).card) →
    (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
    (∀ (z : V) (w : K × Bool → ℚ), (∀ k, 0 ≤ w k ∧ w k ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ k, (Fq z k).card * w k →
      (n : ℚ) ^ 2 < 25 * ∑ k1, ∑ k2, bEq z k1 k2 * w k1 * w k2) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro hmerge hcomplete V _ _ G _ u v c n e N d E R p F bE
    hTF hn h4 hnot3 he9 he8 hD hmom hα hpair hquad hdeg hmin hsum hC4
    huv hduv h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb _hfloor
  classical
  have hp (x y : V) (hxy : G.Adj x y) : block c x ≠ block c y := block_valid hTF c hxy
  have hbb := block_bounds G c hTF huv hmax hdeg hα
  by_contra hno
  by_cases hfull : ∀ i j, i ≠ j → ∃ x y, block c x = i ∧ block c y = j ∧ G.Adj x y
  · have hrefine (z : V) :=
      (cutFloor_of_no_half G (splitBlock G (block c) z) (fun x y hxy h => hp x y hxy (congrArg Prod.fst h)) hno).2
    exact hno (hcomplete V G u v c hTF hn h4 hnot3 he9 he8 hD hmom hα hdeg hmin hsum
      huv hduv h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb hbb.2.2.2.2.2.2.1 hfull hrefine)
  · push Not at hfull
    obtain ⟨i, j, hij, hmissing⟩ := hfull
    obtain ⟨m, hm⟩ := merge_blocks hp hij hmissing
    have hcm := cutFloor_of_no_half G _ hm hno
    exact hno (hmerge V G u v c m hTF hn h4 hnot3 he9 he8 hD hmom hα hpair hquad hdeg hmin hsum
      huv hduv h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb hcm.1 hcm.2)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
