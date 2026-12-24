import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H2.R1`

Splits `JacksonVZ` (`OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1.H2`) cleanly into two
independent sub-512 KiB leaves:
* `H1`: Jackson (1985) Theorem 9 (`g_EG`) for all `m >= 5`, all `(a, b)`.
* `H2`: Bipartite Voss-Zuluaga / Jackson Theorem 1 (`delta >= (m + 3) / 2` on 2-connected
  `a, b >= m >= 5` forces `C_{2k}` for some `k >= m`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H2_R1

open SimpleGraph
open scoped Classical

/-- H1: Jackson (1985) Theorem 9 (`g_EG`) for all `m >= 5`. -/
def H1 : Prop :=
  ∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))

/-- H2: Bipartite Voss-Zuluaga / Jackson Theorem 1 for all `m >= 5`. -/
def H2 : Prop :=
  ∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H2_R1
