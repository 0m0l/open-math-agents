import OMAStatements.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

/-!
# Reduction R4 of Gallai's Three-Longest-Paths Problem Discharging Hamiltonian Graphs and Splitting by Path-Length Ratio

Proves unconditionally:
1. All three longest paths have equal length `p₁.length = p₂.length = p₃.length`.
2. Every Hamiltonian-path case (`p₁.length + 1 = Fintype.card V`) is discharged directly:
   since `p.IsPath` forces `p.support.Nodup` and `p.support.length = p.length + 1 = Fintype.card V`,
   every vertex of `V` lies on all three paths, so `a₁` is a common vertex.
3. Splits the remaining non-Hamiltonian connected graphs (`p₁.length + 1 < Fintype.card V`) into:
   - `H1`: `2 * (p₁.length + 1) ≤ Fintype.card V` (short longest paths relative to `|V|`),
   - `H2`: `Fintype.card V < 2 * (p₁.length + 1)` and `p₁.length + 1 < Fintype.card V`
     (long non-Hamiltonian paths).
-/

open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4

private lemma support_length_le_card {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : p.length + 1 ≤ Fintype.card V := by
  classical
  have hnodup : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hcard : p.support.toFinset.card = p.support.length := List.toFinset_card_of_nodup hnodup
  have hle : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private lemma mem_support_of_hamiltonian {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hham : p.length + 1 = Fintype.card V) (v : V) :
    v ∈ p.support := by
  classical
  have hnodup : p.support.Nodup := hp.support_nodup
  have hcard : p.support.toFinset.card = Fintype.card V := by
    rw [List.toFinset_card_of_nodup hnodup, p.length_support, hham]
  have huniv : p.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hv : v ∈ p.support.toFinset := by rw [huniv]; exact Finset.mem_univ v
  exact List.mem_toFinset.mp hv

/-- Three longest paths share a vertex when `2 * (p₁.length + 1) ≤ Fintype.card V`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃),
      IsLongestPath p₁ → IsLongestPath p₂ → IsLongestPath p₃ →
      2 * (p₁.length + 1) ≤ Fintype.card V →
      ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support

/-- Three longest paths share a vertex for long non-Hamiltonian paths
(`p₁.length + 1 < Fintype.card V < 2 * (p₁.length + 1)`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃),
      IsLongestPath p₁ → IsLongestPath p₂ → IsLongestPath p₃ →
      p₁.length + 1 < Fintype.card V →
      Fintype.card V < 2 * (p₁.length + 1) →
      ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common.main := by
  intro h1 h2 V _ G hconn a₁ b₁ a₂ b₂ a₃ b₃ p₁ p₂ p₃ hp₁ hp₂ hp₃
  have hle : p₁.length + 1 ≤ Fintype.card V := support_length_le_card p₁ hp₁.1
  rcases eq_or_lt_of_le hle with hham | hlt
  · have hlen12 : p₂.length = p₁.length := le_antisymm (hp₁.2 a₂ b₂ p₂ hp₂.1) (hp₂.2 a₁ b₁ p₁ hp₁.1)
    have hlen13 : p₃.length = p₁.length := le_antisymm (hp₁.2 a₃ b₃ p₃ hp₃.1) (hp₃.2 a₁ b₁ p₁ hp₁.1)
    exact ⟨a₁, p₁.start_mem_support,
      mem_support_of_hamiltonian p₂ hp₂.1 (by omega) a₁,
      mem_support_of_hamiltonian p₃ hp₃.1 (by omega) a₁⟩
  · by_cases hshort : 2 * (p₁.length + 1) ≤ Fintype.card V
    · exact h1 V G hconn a₁ b₁ a₂ b₂ a₃ b₃ p₁ p₂ p₃ hp₁ hp₂ hp₃ hshort
    · exact h2 V G hconn a₁ b₁ a₂ b₂ a₃ b₃ p₁ p₂ p₃ hp₁ hp₂ hp₃ hlt (by omega)

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4
