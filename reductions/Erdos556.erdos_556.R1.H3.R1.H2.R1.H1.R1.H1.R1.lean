import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H1.R1.H1.R1`

Modular 3-way split of `H1.R1.H1` (`Alpha13`: in any `C_9`-free 3-edge-colouring of `K_33`,
every colour class has independence number at most `13`):

* `H1`: 2-colour circumference Ramsey bound on `K_13` (`∀ G : SimpleGraph (Fin 13), ∃ L ≥ 9, C_L ⊑ G ∨ C_L ⊑ Gᶜ`),
  given the bipartite hop-spanning criterion (`H2`).
* `H2`: Bipartite Path Hopping / Spanning `X`-Path Criterion (`hop_spanning_ok`, Woodall hopping lemma).
* `H3`: `Alpha13` (`α(c i) ≤ 13` on `Fin 33`) from the `K_13` circumference Ramsey bound and `hop_spanning_ok`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset

/-- 2-colour circumference Ramsey bound on `K_13` given the bipartite hop-spanning criterion. -/
def H1 : Prop :=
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
  ∀ G : SimpleGraph (Fin 13),
    ∃ L : ℕ, 9 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ)

/-- Bipartite Path Hopping / Spanning `X`-Path Criterion (`hop_spanning_ok`). -/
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

/-- `Alpha13` (`α(c i) ≤ 13` on `Fin 33`) from `K_13` circumference Ramsey and `hop_spanning_ok`. -/
def H3 : Prop :=
  (∀ G : SimpleGraph (Fin 13),
    ∃ L : ℕ, 9 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ)) →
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
  ∀ c : Fin 3 → SimpleGraph (Fin 33),
    (⊤ : SimpleGraph (Fin 33)).IsEdgeColouring c →
    (∀ i, ¬ (cycleGraph 9 ⊑ c i)) →
    ∀ i, ∀ S : Finset (Fin 33),
      (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) → S.card ≤ 13

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1.H1 :=
  fun h1 h2 h3 => h3 (h1 h2) h2

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H1_R1
