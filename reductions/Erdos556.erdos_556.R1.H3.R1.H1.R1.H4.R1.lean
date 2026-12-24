import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1`

Modular 4-way decomposition of the final Even `n = 2m >= 10` branch `H4` (`1 <= d <= 7`):
* `H1`: Bipartite GHLM Theorem 3.1 (Gao-Huo-Liu-Ma 2022 / Liu-Ma 2018) — every 2-connected
  bipartite rooted graph `(G, x, y)` (`|V| >= 3`, `x != y`, `~ G.Adj x y`, `G + xy` 2-connected)
  with `d_G(v) >= k + 1` for all `v notin {x, y}` (`k >= 1`) contains `k` simple `(x, y)`-paths
  of `k` consecutive lengths `ell, ell + 2, ..., ell + 2*(k - 1)` with `ell >= 2`.
* `H2`: Jackson (1985) Theorem 9 (`g_EG`) and Bipartite Voss-Zuluaga / Jackson Theorem 1
  (2-connected bipartite `G` on `(a, b)` with `a, b >= m >= 5` and `delta(G) >= (m + 3) / 2`
  contains `C_{2k}` for some `k >= m`).
* `H3`: Pure algebraic closed-form tail for ALL `m >= 555`, given `BipGHLM` and `JacksonVZ`.
* `H4`: Finite regime `5 <= m <= 554`, given `BipGHLM` and `JacksonVZ`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1

open SimpleGraph
open scoped Classical

private def BipGHLM : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

private def JacksonVZ : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G)

/-- H1: Bipartite GHLM Theorem 3.1 (consecutive-length `(x, y)`-paths under degree `>= k + 1`). -/
def H1 : Prop := BipGHLM

/-- H2: Jackson (1985) `g_EG` and Bipartite Voss-Zuluaga / Jackson Theorem 1 for all `m >= 5`. -/
def H2 : Prop := JacksonVZ

/-- H3: Pure algebraic closed-form tail of Even `H4` (`1 <= d <= 7`) for all `m >= 555`. -/
def H3 : Prop :=
  BipGHLM → JacksonVZ →
    ∀ m : ℕ, 555 ≤ m →
      ∀ B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)),
        (∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        ¬ (cycleGraph (2 * m) ⊑ B) →
        (∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ cycleGraph (2 * (m + d)) ⊑ B) →
        3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card < (4 * m - 1) * (4 * m - 2)

/-- H4: Finite regime `5 <= m <= 554` of Even `H4` (`1 <= d <= 7`). -/
def H4 : Prop :=
  BipGHLM → JacksonVZ →
    ∀ m : ℕ, 5 ≤ m → m ≤ 554 →
      ∀ B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)),
        (∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (¬ ∃ (S : Finset (Fin (4 * m - 1))) (T : Finset (Fin (4 * m - 2))),
          S.card = 2 * m ∧ T.card = 2 * m ∧
            ∀ x ∈ S, ∀ y ∈ T, ¬ B.Adj (Sum.inl x) (Sum.inr y)) →
        ¬ (cycleGraph (2 * m) ⊑ B) →
        (∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ cycleGraph (2 * (m + d)) ⊑ B) →
        3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card < (4 * m - 1) * (4 * m - 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 m hm B hbip hnoEmpty hno2m hshort
  by_cases h555 : 555 ≤ m
  · exact h3 h1 h2 m h555 B hbip hno2m hshort
  · exact h4 h1 h2 m hm (by omega) B hbip hnoEmpty hno2m hshort

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1
