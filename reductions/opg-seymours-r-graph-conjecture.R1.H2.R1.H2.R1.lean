import OMAReductions.R_opg_seymours_r_graph_conjecture_R1_H2_R1

namespace OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1_H2_R1

/-- Even-order (`4 ≤ |V|`, `|V|` even) multigraph regime with `k + 1 ≤ |E|`, parallel edges,
and an edge of endpoint degree sum `≥ k + 2`. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ, 5 ≤ k →
      4 ≤ Fintype.card V → Fintype.card V % 2 = 0 → k + 1 ≤ Fintype.card E →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
      (∀ S : Finset V, 2 ≤ S.card →
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) →
      (∃ u w : V, u ≠ w ∧ (∃ e : E, ends e = s(u, w)) ∧
        k + 2 ≤ (Finset.univ.filter fun e => u ∈ ends e).card +
          (Finset.univ.filter fun e => w ∈ ends e).card) →
      (∃ e f : E, e ≠ f ∧ ends e = ends f) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

/-- Odd-order (`5 ≤ |V|`, `|V|` odd) multigraph regime with `k + 1 ≤ |E|`, parallel edges,
and an edge of endpoint degree sum `≥ k + 2`. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ, 5 ≤ k →
      5 ≤ Fintype.card V → Fintype.card V % 2 = 1 → k + 1 ≤ Fintype.card E →
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
      (∀ S : Finset V, 2 ≤ S.card →
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) →
      (∃ u w : V, u ≠ w ∧ (∃ e : E, ends e = s(u, w)) ∧
        k + 2 ≤ (Finset.univ.filter fun e => u ∈ ends e).card +
          (Finset.univ.filter fun e => w ∈ ends e).card) →
      (∃ e f : E, e ≠ f ∧ ends e = ends f) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

section

/-- Any multigraph with `|E| ≤ k` admits a proper `k`-edge-coloring by assigning distinct
colors to all edges. -/
private lemma edge_colorable_of_card_le {V E : Type} [Fintype E]
    (ends : E → Sym2 V) {k : ℕ} (hle : Fintype.card E ≤ k) :
    ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f := by
  let eqE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let c : E → Fin k := fun e => Fin.castLE hle (eqE e)
  refine ⟨c, fun e f hef _ hceq => hef ?_⟩
  have hval : (c e).1 = (c f).1 := congrArg Fin.val hceq
  exact eqE.injective (Fin.ext hval)

/-- Under the Goldberg density condition `|E(S)| ≤ k * ⌊|S|/2⌋` for all `|S| ≥ 2`,
every multigraph with `|V| ≤ 3` satisfies `|E| ≤ k` (provided `2 ≤ |V|`). -/
private lemma card_edges_le_of_card_le_three {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) {k : ℕ}
    (hge2 : 2 ≤ Fintype.card V) (hle3 : Fintype.card V ≤ 3)
    (hgold : ∀ S : Finset V, 2 ≤ S.card →
      (Finset.univ.filter fun e : E => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) :
    Fintype.card E ≤ k := by
  have huniv_card : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  have hbound := hgold Finset.univ (by omega)
  have hall : (Finset.univ.filter fun e : E => ∀ v : V, v ∈ ends e → v ∈ (Finset.univ : Finset V)) =
      Finset.univ := by
    ext e
    simp
  rw [hall, Finset.card_univ, huniv_card] at hbound
  have hdiv : Fintype.card V / 2 = 1 := by omega
  rw [hdiv, mul_one] at hbound
  exact hbound

end

theorem main : H1 → H2 → OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V E _ _ _ ends hloop k hk hdeg hgold hheavy hpar
  by_cases hle : Fintype.card E ≤ k
  · exact edge_colorable_of_card_le ends hle
  · have hEge : k + 1 ≤ Fintype.card E := by omega
    rcases hheavy with ⟨u, w, huw, he, hsum⟩
    have hVge2 : 2 ≤ Fintype.card V := by
      have hcard := Finset.card_le_univ ({u, w} : Finset V)
      rw [Finset.card_pair huw] at hcard
      exact hcard
    have hVge4 : 4 ≤ Fintype.card V := by
      by_contra hlt4
      have hle3 : Fintype.card V ≤ 3 := by omega
      have := card_edges_le_of_card_le_three ends hVge2 hle3 hgold
      omega
    have hheavy' : ∃ u w : V, u ≠ w ∧ (∃ e : E, ends e = s(u, w)) ∧
        k + 2 ≤ (Finset.univ.filter fun e => u ∈ ends e).card +
          (Finset.univ.filter fun e => w ∈ ends e).card :=
      ⟨u, w, huw, he, hsum⟩
    by_cases hev : Fintype.card V % 2 = 0
    · exact h1 V E ends hloop k hk hVge4 hev hEge hdeg hgold hheavy' hpar
    · have hodd : Fintype.card V % 2 = 1 := by omega
      have hVge5 : 5 ≤ Fintype.card V := by omega
      exact h2 V E ends hloop k hk hVge5 hodd hEge hdeg hgold hheavy' hpar

end OMA.R_opg_seymours_r_graph_conjecture_R1_H2_R1_H2_R1
