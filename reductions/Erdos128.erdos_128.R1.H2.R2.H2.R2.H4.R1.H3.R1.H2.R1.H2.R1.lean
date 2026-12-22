import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1

/-!
Count common nonneighbors across two sets with no edges between them.
A pair of distinct vertices contributes at least `n / 2 + 1` common
nonneighbors. Pairs on the diagonal contribute their exact count.
The remaining sparse-half problem includes this aggregate inequality
and the fractional cut floor for all vertex weights.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    let N := G.neighborSet
    let k := n / 2 + 1
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    ∀ A B : Finset V, (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) →
    A.card * B.card * k + (∑ x ∈ A ∩ B, (n - (N x).ncard)) ≤
      (∑ z, (A.filter fun x => ¬ G.Adj x z).card *
        (B.filter fun y => ¬ G.Adj y z).card) + (A ∩ B).card * k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let k := n / 2 + 1
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8 * e → 25 * e < 4 * n^2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5 * C 2 → 3 * n < 10 * C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y)) →
    n * e ≤ 2 * (∑ x, d x^2) →
    10 * n * e < 6 * (∑ x, d x^2) + n^3 →
    3 * n * (∑ x, d x^2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x^3) →
    11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    G.Adj u v → c u = 0 → c v = 2 → 500 * (d u + d v) < 361 * n →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n^2 →
    (∃ a b z, ¬ G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G.Adj b z ∧
      n ≤ 2 * (N a ∪ N b ∪ N z).ncard) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ A B : Finset V, (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) →
    A.card * B.card * k + (∑ x ∈ A ∩ B, (n - (N x).ncard)) ≤
      (∑ z, (A.filter fun x => ¬ G.Adj x z).card *
        (B.filter fun y => ¬ G.Adj y z).card) + (A ∩ B).card * k) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x * w y else 0) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv hmax hR htriple hC4 _
  by_contra hno
  refine h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
    (fun x y hxy => (hsum x y hxy).1) hD hquad hcub hmom hcomp huv hu hv
    (hsum u v huv).2 hmax hR htriple hC4 (h1 V G hpair) ?_
  intro w hw hmass
  exact lt_of_not_ge fun hcost => hno (fractional_sparse_half G w hw hmass hcost)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1
