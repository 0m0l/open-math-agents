import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H2.R1`

Modular 3-way split of the Universal Sharp Independence Floor (`R1.H3.R1.H2.R1.H2`,
for all odd `n = 2*k + 1 >= 11`, every colour class in any `C_n`-free 3-edge-colouring
of `K_{4n-3}` satisfies `alpha(c i) <= (3*n - 1) / 2`):

* `H1`: 2-colour circumference Ramsey bound on `K_{3k+1}` (`k >= 5`): every 2-colouring
  of `K_{3k+1}` contains a monochromatic cycle of length at least `2*k + 1`.
* `H2`: Bipartite Path Hopping / Spanning `X`-Path Criterion (`hop_spanning_ok`, Woodall
  hopping lemma + bipartite path hopping): a bipartite graph on `(X, W)` satisfying the
  hop-spanning degree condition is `X`-Hamilton-connected.
* `H3`: Given the circumference Ramsey bound and the bipartite hop-spanning criterion,
  proves the full Universal Sharp Independence Floor (`alpha(c i) <= (3*n - 1) / 2` for
  all odd `n >= 11`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- 2-colour circumference Ramsey bound on `K_{3k+1}` for all `k >= 5`:
every graph on `3*k + 1` vertices or its complement contains a cycle of length `>= 2*k + 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ)

/-- Bipartite Path Hopping / Spanning `X`-Path Criterion (`hop_spanning_ok`):
if `F` is a bipartite graph on disjoint vertex sets `(X, W)` inside `Fin m` with
`d_F(x, W) >= d` for every `x ∈ X`, and `(X.card, W.card, d)` is hop-spanning, then
every distinct `x1, x2 ∈ X` are joined by a simple path of length `2 * (X.card - 1)` in `F`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (X W : Finset (Fin m)),
    Disjoint X W →
    (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
    ∀ d : ℕ,
      (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
      ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
       (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
        W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
      ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
        ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1)

/-- Universal Sharp Independence Floor (`alpha(c i) <= (3*n - 1) / 2` for all odd `n >= 11`)
given the 2-colour `K_{3k+1}` circumference bound and the bipartite hop-spanning criterion. -/
def H3 : Prop :=
  (∀ k : ℕ, 5 ≤ k →
    ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ)) →
  (∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (X W : Finset (Fin m)),
    Disjoint X W →
    (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
    ∀ d : ℕ,
      (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
      ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
       (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
        W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
      ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
        ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1)) →
  ∀ n : ℕ, 11 ≤ n → Odd n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c →
      (∀ i, ¬ (cycleGraph n ⊑ c i)) →
      ∀ i, ∀ S : Finset (Fin (4 * n - 3)),
        (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) → S.card ≤ (3 * n - 1) / 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1.H2 :=
  fun h1 h2 h3 => h3 h1 h2

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1
