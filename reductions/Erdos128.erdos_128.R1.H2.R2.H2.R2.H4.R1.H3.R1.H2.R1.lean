import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1

/-!
Split by the two colors of a maximum-degree-sum edge. The coloring and the
two disjoint neighborhoods give seven possible nonempty blocks. Every
rational cut constant on these blocks must exceed the sparse-half threshold
if the graph has no sparse half.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1

private def fiber {V K : Type} [Fintype V] [DecidableEq K] (p : V → K) (i : K) : Finset V :=
  Finset.univ.filter (fun x => p x = i)

/-- The entry counts ordered adjacent pairs from block `i` to block `j`. -/
private def blockEdges {V K : Type} [Fintype V] [DecidableEq K] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → K) (i j : K) : ℕ :=
  ∑ x ∈ fiber p i, ((fiber p j).filter (G.Adj x)).card

/-- Every vector of block weights with enough mass has too many edges. -/
private def CutFloor {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) : Prop :=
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
    (hno : ¬ ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2) : CutFloor G p := by
  intro w hw hmass
  have hmass' : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x : V, w (p x) := by
    rw [sum_blocks p (fun x => w (p x))]
    refine hmass.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2.symm
  by_contra! hcost
  rw [← blockEdges_weighted G p w] at hcost
  exact hno (fractional_sparse_half G (w ∘ p) (fun x => hw (p x)) hmass' hcost)

private lemma ordered_color_pair {V : Type} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    {u v : V} (huv : G.Adj u v) :
    (c u = 0 ∧ c v = 1) ∨ (c u = 0 ∧ c v = 2) ∨ (c u = 1 ∧ c v = 2) ∨
    (c v = 0 ∧ c u = 1) ∨ (c v = 0 ∧ c u = 2) ∨ (c v = 1 ∧ c u = 2) := by
  have hne := c.valid huv
  generalize c u = a at hne ⊢
  generalize c v = b at hne ⊢
  fin_cases a <;> fin_cases b <;> simp_all

/-- The maximum-degree-sum edge joins colors 0 and 1. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let p : V → Fin 3 × Fin 3 := fun x =>
      (c x, if G.Adj u x then 0 else if G.Adj v x then 1 else 2)
    let F := fun i => Finset.univ.filter (fun x => p x = i)
    let B := fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5 * C 2 → 3 * n < 10 * C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    G.Adj u v → c u = 0 → c v = 1 →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ w : Fin 3 × Fin 3 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (F i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, B i j * w i * w j) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * E S ≤ n ^ 2

/-- The maximum-degree-sum edge joins colors 0 and 2. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let p : V → Fin 3 × Fin 3 := fun x =>
      (c x, if G.Adj u x then 0 else if G.Adj v x then 1 else 2)
    let F := fun i => Finset.univ.filter (fun x => p x = i)
    let B := fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5 * C 2 → 3 * n < 10 * C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    G.Adj u v → c u = 0 → c v = 2 →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ w : Fin 3 × Fin 3 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (F i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, B i j * w i * w j) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * E S ≤ n ^ 2

/-- The maximum-degree-sum edge joins colors 1 and 2. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let p : V → Fin 3 × Fin 3 := fun x =>
      (c x, if G.Adj u x then 0 else if G.Adj v x then 1 else 2)
    let F := fun i => Finset.univ.filter (fun x => p x = i)
    let B := fun i j => ∑ x ∈ F i, ((F j).filter (G.Adj x)).card
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5 * C 2 → 3 * n < 10 * C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    G.Adj u v → c u = 1 → c v = 2 →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ a b c, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ w : Fin 3 × Fin 3 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (F i).card * w i →
      (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, B i j * w i * w j) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 V _ G n e hTF hn heLo heHi hD hmom hα hcol hC5 hpair hquad hcub
    hcomp hdeg hmin hsum hedge htriple hC4
  classical
  obtain ⟨c, h21, h10, h2small, h1mid⟩ := hcol
  obtain ⟨u, v, huv, hmax, hR⟩ := hedge
  by_contra hno
  have cut (x y : V) := cutFloor_of_no_half G
    (fun z => (c z, if G.Adj x z then (0 : Fin 3) else if G.Adj y z then 1 else 2)) hno
  have hmax' (x y : V) (hxy : G.Adj x y) :
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet v).ncard + (G.neighborSet u).ncard := by
    simpa only [Nat.add_comm ((G.neighborSet v).ncard) ((G.neighborSet u).ncard)] using hmax x y hxy
  have hR' : 1000 * (G.induce (Set.univ \ (G.neighborSet v ∪ G.neighborSet u))).edgeSet.ncard <
      43 * n ^ 2 := by
    rw [Set.union_comm (G.neighborSet v) (G.neighborSet u)]
    exact hR
  rcases ordered_color_pair c huv with h | h | h | h | h | h
  · exact hno (h1 V G c u v hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      hsum hD hquad hcub hmom hcomp huv h.1 h.2 hmax hR htriple hC4 (cut u v))
  · exact hno (h2 V G c u v hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      hsum hD hquad hcub hmom hcomp huv h.1 h.2 hmax hR htriple hC4 (cut u v))
  · exact hno (h3 V G c u v hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      hsum hD hquad hcub hmom hcomp huv h.1 h.2 hmax hR htriple hC4 (cut u v))
  · exact hno (h1 V G c v u hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      hsum hD hquad hcub hmom hcomp huv.symm h.1 h.2 hmax' hR' htriple hC4 (cut v u))
  · exact hno (h2 V G c v u hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      hsum hD hquad hcub hmom hcomp huv.symm h.1 h.2 hmax' hR' htriple hC4 (cut v u))
  · exact hno (h3 V G c v u hTF hn heLo heHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
      hsum hD hquad hcub hmom hcomp huv.symm h.1 h.2 hmax' hR' htriple hC4 (cut v u))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1
