import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1

/-!
The maximum edge gives two independent neighborhoods. A coloring of their complement
supplies three or four more independent classes. Every fractional cut constant on
these classes must exceed the sparse-half threshold in a counterexample.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1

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

/-- Graph-wide bounds from the parent. -/
private def GraphBounds {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun v => (N v).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  G.CliqueFree 3 ∧ 12 ≤ n ∧ G.Colorable 4 ∧ ¬ G.Colorable 3 ∧
  n ^ 2 < 9 * e ∧ 8 * e ≤ n ^ 2 ∧
  2 * (∑ v, d v ^ 2) ≤ n * e ∧
  11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e ∧
  (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) ∧
  (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) ∧
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) ∧
  (∃ a b c, let S := N a ∪ N b ∪ N c
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
    n ≤ 2 * S.ncard ∧ n ^ 2 < 50 * E S) ∧
  10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 ∧
  3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) ∧
  (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) ∧
  (∀ v, 1000 * d v < 312 * n) ∧ (∃ v, 4 * d v ≤ n) ∧
  (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) ∧
  (21 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

/-- Bounds at the chosen maximum-degree-sum edge. -/
private def EdgeBounds {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : Prop :=
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let d := fun x => (G.neighborSet x).ncard
  let R := remainder G u v
  let E := (G.induce R).edgeSet.ncard
  G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
  d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧
  n ^ 2 < 50 * E ∧ 9 * R.ncard < 5 * n ∧ 1000 * E < 47 * n ^ 2 ∧
  ¬ (G.induce R).Colorable 2

/-- The residual graph has chromatic number three. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Coloring (Fin 3)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let p : V → Sum (Fin 2) (Fin 3) := fun x =>
      if hu : G.Adj u x then .inl 0 else if hv : G.Adj v x then .inl 1
      else .inr (c ⟨x, by simp [R, SimpleGraph.mem_neighborSet, hu, hv]⟩)
    let F : Sum (Fin 2) (Fin 3) → Finset V := fun i => Finset.univ.filter (fun x => p x = i)
    let bE : Sum (Fin 2) (Fin 3) → Sum (Fin 2) (Fin 3) → ℕ :=
      fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (21 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    9 * R.ncard < 5 * n → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    (∀ w : Sum (Fin 2) (Fin 3) → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (F i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bE i j * w i * w j) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- The residual graph has chromatic number four. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Coloring (Fin 4)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let p : V → Sum (Fin 2) (Fin 4) := fun x =>
      if hu : G.Adj u x then .inl 0 else if hv : G.Adj v x then .inl 1
      else .inr (c ⟨x, by simp [R, SimpleGraph.mem_neighborSet, hu, hv]⟩)
    let F : Sum (Fin 2) (Fin 4) → Finset V := fun i => Finset.univ.filter (fun x => p x = i)
    let bE : Sum (Fin 2) (Fin 4) → Sum (Fin 2) (Fin 4) → ℕ :=
      fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ x, d x ^ 2) ≤ n * e →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (21 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n ^ 2 < 50 * E R →
    9 * R.ncard < 5 * n → 1000 * E R < 47 * n ^ 2 → ¬ (G.induce R).Colorable 2 →
    ¬ (G.induce R).Colorable 3 →
    (∀ w : Sum (Fin 2) (Fin 4) → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (F i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, bE i j * w i * w j) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 V _ G n e N d E hTF hn h4 hnot3 he9 he8 hD hmom hα _hC5 hpair _htriple
    hquad _hcub _hcomp hdeg hmin hsum hedge hC4
  classical
  obtain ⟨u, v, huv, hduv, h41, h4e, hmax, hsumR, hR2, hER50, hR59, hER47, hRnb⟩ := hedge
  by_contra hno
  by_cases h3 : (G.induce (remainder G u v)).Colorable 3
  · obtain ⟨c⟩ := h3
    exact hno (h1 V G u v c hTF hn h4 hnot3 he9 he8 hD hmom hα hpair hquad hdeg hmin hsum hC4
      huv hduv h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb
      (cutFloor_of_no_half G (block c) (fun _ _ h => block_valid hTF c h) hno).2)
  · let inclusion : G.induce (remainder G u v) →g G := ⟨Subtype.val, fun h => h⟩
    obtain ⟨c⟩ := SimpleGraph.Colorable.of_hom inclusion h4
    exact hno (h2 V G u v c hTF hn h4 hnot3 he9 he8 hD hmom hα hpair hquad hdeg hmin hsum hC4
      huv hduv h41 h4e hmax hsumR hR2 hER50 hR59 hER47 hRnb h3
      (cutFloor_of_no_half G (block c) (fun _ _ h => block_valid hTF c h) hno).2)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1
