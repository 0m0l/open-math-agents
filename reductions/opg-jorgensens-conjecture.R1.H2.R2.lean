import OMAReductions.R_opg_jorgensens_conjecture_R1

/-!
# Reduction of `opg-jorgensens-conjecture.R1.H2` via Minimum Degree `≥ 6` and 6-Regularity Dichotomy

Proves unconditionally that every `6`-connected graph on `9 ≤ |V|` vertices has minimum degree
at least `6` (deleting `G.neighborFinset v` of size `< 6` would isolate `v` from the remaining
nonempty set of vertices, contradicting `IsKConnected G 6`), and splits `R1.H2` into:
- `H1`: `6`-regular `6`-connected `K_6`-minor-free graphs (`∀ v, (G.neighborFinset v).card = 6`),
- `H2`: `6`-connected `K_6`-minor-free graphs with minimum degree `≥ 6` and some vertex of
  degree `≥ 7`.
-/

open OMA.S_opg_jorgensens_conjecture

namespace OMA.R_opg_jorgensens_conjecture_R1_H2_R2

private lemma min_degree_ge_six {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h9 : 9 ≤ Fintype.card V) (h6 : IsKConnected G 6) (v : V) :
    6 ≤ (G.neighborFinset v).card := by
  classical
  by_contra hlt
  have hlt6 : (G.neighborFinset v).card < 6 := by omega
  have hconn := h6.2 (G.neighborFinset v) hlt6
  have hv_not : v ∉ G.neighborFinset v := by simp
  have hex : ∃ w : V, w ≠ v ∧ w ∉ G.neighborFinset v := by
    have hcard : (insert v (G.neighborFinset v)).card ≤ 6 := by
      have := Finset.card_insert_le v (G.neighborFinset v)
      omega
    have hlt_univ : (insert v (G.neighborFinset v)).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    simp only [Finset.mem_insert, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hne, hw_not⟩ := hex
  have hreach := hconn.preconnected ⟨v, hv_not⟩ ⟨w, hw_not⟩
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact hne rfl
  | @cons _ u _ hadj _ =>
    have hu_mem : u.val ∈ G.neighborFinset v := (G.mem_neighborFinset v u.val).mpr hadj
    exact u.property hu_mem

/-- Jørgensen's conjecture for `6`-regular `6`-connected `K_6`-minor-free graphs (`9 ≤ |V|`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    9 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G →
    (∀ v : V, (G.neighborFinset v).card = 6) → IsApex G

/-- Jørgensen's conjecture for `6`-connected `K_6`-minor-free graphs (`9 ≤ |V|`, `δ(G) ≥ 6`)
containing at least one vertex of degree `≥ 7`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    9 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G →
    (∀ v : V, 6 ≤ (G.neighborFinset v).card) →
    (∃ v : V, 7 ≤ (G.neighborFinset v).card) → IsApex G

theorem main : H1 → H2 → OMA.R_opg_jorgensens_conjecture_R1.H2 := by
  classical
  intro h1 h2 V _ G h9 h6 hnoK6
  have hmin : ∀ v : V, 6 ≤ (G.neighborFinset v).card := min_degree_ge_six G h9 h6
  by_cases hreg : ∀ v : V, (G.neighborFinset v).card = 6
  · exact h1 V G h9 h6 hnoK6 hreg
  · push Not at hreg
    obtain ⟨v, hv⟩ := hreg
    have hv7 : 7 ≤ (G.neighborFinset v).card := by have := hmin v; omega
    exact h2 V G h9 h6 hnoK6 hmin ⟨v, hv7⟩

end OMA.R_opg_jorgensens_conjecture_R1_H2_R2
