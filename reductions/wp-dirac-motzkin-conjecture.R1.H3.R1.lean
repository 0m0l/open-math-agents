import OMAReductions.R_wp_dirac_motzkin_conjecture_R1

/-!
# Structural Decomposition of Dirac-Motzkin for At Least 26 Points

Decomposes `OMA.R_wp_dirac_motzkin_conjecture_R1.H3` (the Dirac-Motzkin conjecture
`S.card / 2 ≤ ordinaryLines S` for non-collinear planar sets `S` of cardinality `26 ≤ S.card`)
into two complementary structural regimes:

* `H1`: three classical elementary structural regimes where `S.card / 2 ≤ ordinaryLines S` holds
  by direct combinatorial and affine-geometric counting (proved unconditionally in the companion
  leaf proof):
  1. High-collinearity regime: some line contains at least half of `S` (`S.card ≤ 2 * L.card`),
     subsuming all near-pencils, all 2-line configurations, and all projective conic-plus-line
     Boroczky configurations.
  2. Unique-rich-line regime: all collinear triples of `S` lie on a single common line,
     subsuming all general-position sets and single-rich-line configurations of any size.
  3. Sparse-collinearity regime: the number of collinear triples `T₃(S)` satisfies
     `3 * T₃(S) + S.card / 2 ≤ S.card.choose 2`.
* `H2`: the residual medium-collinearity dense-triple regime, where every line contains strictly
  fewer than half the points of `S`, no single line contains all collinear triples, and
  `S.card.choose 2 < 3 * T₃(S) + S.card / 2`.
-/

namespace OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1

open OMA.S_wp_dirac_motzkin_conjecture

/-- Elementary structural regimes for Dirac-Motzkin (`26 ≤ S.card`): high collinearity
(`S.card ≤ 2 * L.card`), at most one rich line, or sparse collinear triples
(`3 * T₃(S) + S.card / 2 ≤ S.card.choose 2`). -/
def H1 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) → 26 ≤ S.card →
    ((∃ L : Finset (EuclideanSpace ℝ (Fin 2)),
        L ⊆ S ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) ∧ S.card ≤ 2 * L.card) ∨
      (∃ L : Finset (EuclideanSpace ℝ (Fin 2)),
        L ⊆ S ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
          Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) →
          a ∈ L ∧ b ∈ L ∧ c ∈ L) ∨
      (3 * (@Finset.filter _ (fun U : Finset (EuclideanSpace ℝ (Fin 2)) =>
          Collinear ℝ (U : Set (EuclideanSpace ℝ (Fin 2))))
          (fun _ => Classical.propDecidable _) (S.powersetCard 3)).card + S.card / 2 ≤
        S.card.choose 2)) →
    S.card / 2 ≤ ordinaryLines S

/-- Residual medium-collinearity dense-triple regime for Dirac-Motzkin (`26 ≤ S.card`):
every line has strictly fewer than half the points of `S`, no single line contains all
collinear triples, and `S.card.choose 2 < 3 * T₃(S) + S.card / 2`. -/
def H2 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) → 26 ≤ S.card →
    (∀ L : Finset (EuclideanSpace ℝ (Fin 2)),
      L ⊆ S → Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) → 2 * L.card < S.card) →
    (∀ L : Finset (EuclideanSpace ℝ (Fin 2)),
      L ⊆ S → Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ (a ∈ L ∧ b ∈ L ∧ c ∈ L)) →
    S.card.choose 2 <
      3 * (@Finset.filter _ (fun U : Finset (EuclideanSpace ℝ (Fin 2)) =>
        Collinear ℝ (U : Set (EuclideanSpace ℝ (Fin 2))))
        (fun _ => Classical.propDecidable _) (S.powersetCard 3)).card + S.card / 2 →
    S.card / 2 ≤ ordinaryLines S

theorem main : H1 → H2 → OMA.R_wp_dirac_motzkin_conjecture_R1.H3 := by
  intro h1 h2 S hS hcard
  by_cases hhigh : ∃ L : Finset (EuclideanSpace ℝ (Fin 2)),
      L ⊆ S ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) ∧ S.card ≤ 2 * L.card
  · exact h1 S hS hcard (Or.inl hhigh)
  · by_cases huniq : ∃ L : Finset (EuclideanSpace ℝ (Fin 2)),
        L ⊆ S ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
          Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) →
          a ∈ L ∧ b ∈ L ∧ c ∈ L
    · exact h1 S hS hcard (Or.inr (Or.inl huniq))
    · by_cases hsparse :
          3 * (@Finset.filter _ (fun U : Finset (EuclideanSpace ℝ (Fin 2)) =>
              Collinear ℝ (U : Set (EuclideanSpace ℝ (Fin 2))))
              (fun _ => Classical.propDecidable _) (S.powersetCard 3)).card + S.card / 2 ≤
            S.card.choose 2
      · exact h1 S hS hcard (Or.inr (Or.inr hsparse))
      · refine h2 S hS hcard ?_ ?_ (Nat.lt_of_not_ge hsparse)
        · intro L hLS hLcol
          by_contra hle
          exact hhigh ⟨L, hLS, hLcol, Nat.le_of_not_lt hle⟩
        · intro L hLS hLcol
          by_contra hno
          apply huniq
          refine ⟨L, hLS, hLcol, ?_⟩
          intro a ha b hb c hc hab hbc hac hcol
          by_contra hnot
          exact hno ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hcol, hnot⟩

end OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1
