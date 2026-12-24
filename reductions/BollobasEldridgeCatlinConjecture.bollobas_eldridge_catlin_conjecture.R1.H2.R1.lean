import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1

/-!
Reduction `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.R1.H2.R1` of
the Bollobás-Eldridge-Catlin packing conjecture (`R1.H2`).

Unconditionally proves:
1. Vertex count lower bound `15 ≤ Fintype.card V` (from `3 ≤ R.maxDegree`, `3 ≤ B.maxDegree`,
   and `(R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1`).
2. `x ≠ y` and positive degrees `1 ≤ R.degree x`, `1 ≤ B.degree x` (from `R.Adj x y`, `B.Adj x y`).
3. Strict-slack lower bound `16 ≤ Fintype.card V` whenever
   `(R.maxDegree + 1) * (B.maxDegree + 1) < Fintype.card V + 1`.

Splits the remaining frontier by slack:
- `H1`: Extremal equality `(R.maxDegree + 1) * (B.maxDegree + 1) = Fintype.card V + 1`
  (`15 ≤ Fintype.card V`).
- `H2`: Strict slack `(R.maxDegree + 1) * (B.maxDegree + 1) < Fintype.card V + 1`
  (`16 ≤ Fintype.card V`).
-/

-- Reduction BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.R1.H2.R1 of step BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R1

open BollobasEldridgeCatlinConjecture

private lemma pos_degree_of_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (h : G.Adj x y) :
    1 ≤ G.degree x := by
  have hmem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr h
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨y, hmem⟩

/-- Extremal BEC equality `(Δ(R) + 1) * (Δ(B) + 1) = |V| + 1` with `15 ≤ |V|`, `x ≠ y`,
`1 ≤ R.degree x`, `1 ≤ B.degree x`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    15 ≤ Fintype.card V → x ≠ y → 1 ≤ R.degree x → 1 ≤ B.degree x →
    3 ≤ R.maxDegree → 3 ≤ B.maxDegree → ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) = Fintype.card V + 1 →
    R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 ≤ clean.card) →
    Packs R B

/-- Strict BEC slack `(Δ(R) + 1) * (Δ(B) + 1) < |V| + 1` with `16 ≤ |V|`, `x ≠ y`,
`1 ≤ R.degree x`, `1 ≤ B.degree x`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    16 ≤ Fintype.card V → x ≠ y → 1 ≤ R.degree x → 1 ≤ B.degree x →
    3 ≤ R.maxDegree → 3 ≤ B.maxDegree → ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) < Fintype.card V + 1 →
    R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    Packs R B

theorem main : H1 → H2 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1.H2 := by
  intro h1 h2 V _ _ R B _ _ x y hR3 hB3 hRcyc hBcyc hprod hRxy hBxy hmin huniq hclean
  have hne : x ≠ y := R.ne_of_adj hRxy
  have hRx : 1 ≤ R.degree x := pos_degree_of_adj R hRxy
  have hBx : 1 ≤ B.degree x := pos_degree_of_adj B hBxy
  have h16 : 16 ≤ (R.maxDegree + 1) * (B.maxDegree + 1) := by nlinarith
  have h15 : 15 ≤ Fintype.card V := by omega
  rcases eq_or_lt_of_le hprod with heq | hlt
  · refine h1 R B x y h15 hne hRx hBx hR3 hB3 hRcyc hBcyc heq hRxy hBxy hmin huniq ?_
    intro p q hpq
    obtain ⟨hdeg, hcl⟩ := hclean p q hpq
    refine ⟨hdeg, ?_⟩
    have hsub0 : Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1) = 0 := by omega
    dsimp only at hcl ⊢
    omega
  · exact h2 R B x y (by omega) hne hRx hBx hR3 hB3 hRcyc hBcyc hlt hRxy hBxy hmin huniq hclean

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R1
