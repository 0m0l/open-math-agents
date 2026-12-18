import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

-- Reduction opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R1
-- of step opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2
-- Credit: @galkatz373

/-!
# Regularity, degree-2 Hamiltonian cycle resolution, and odd/even composite split for Lovász's conjecture

We unconditionally reduce `opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2`
(Lovász's conjecture for finite connected vertex-transitive graphs of composite order `≥ 4`):
1. **Regularity (`isRegular_of_vertexTransitive`):** every vertex-transitive graph `G` is
   `d`-regular for some `d : ℕ` (every automorphism `f : G ≃g G` induces a bijection between
   `G.neighborFinset u` and `G.neighborFinset (f u)`).
2. **Order and degree bounds (`four_le_card`, `two_le_degree`):** composite `|V| ≥ 3` forces
   `4 ≤ Fintype.card V`; connectedness then rules out `d = 0` and `d = 1`, giving `2 ≤ d`.
3. **Unconditional resolution of `d = 2` (`hamiltonian_of_reg_two`):** every connected `2`-regular
   graph satisfies `G.IsCycles`, hence admits a spanning cycle `c : G.Walk u u` via
   `SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`, whose tail
   `c.tail` is a Hamiltonian path! Hence `3 ≤ d`.
4. **Parity-handshaking for odd composite order:** `Odd |V|` forces `9 ≤ Fintype.card V` and
   `Even d`, hence `4 ≤ d`.
5. **Two-way structural split:**
   - `H1`: odd composite order (`9 ≤ |V|`, `Odd |V|`, `¬ |V|.Prime`, `Even d`, `4 ≤ d`);
   - `H2`: even composite order (`4 ≤ |V|`, `Even |V|`, `3 ≤ d`).
-/

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

private theorem isRegular_of_vertexTransitive {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hvt : IsVertexTransitive G) :
    ∃ d : ℕ, G.IsRegularOfDegree d := by
  obtain ⟨v₀⟩ := hc.nonempty
  refine ⟨G.degree v₀, fun v => ?_⟩
  obtain ⟨f, hf⟩ := hvt v₀ v
  rw [← hf, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact f.map_rel_iff.mpr hx
  · intro x₁ _ x₂ _ h
    exact f.injective h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨f.symm y, (SimpleGraph.mem_neighborFinset G v₀ (f.symm y)).mpr ?_, f.apply_symm_apply y⟩
    have h1 : G.Adj (f v₀) (f (f.symm y)) := by simpa using hy
    exact f.map_rel_iff.mp h1

private theorem two_le_degree_of_connected_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hc : G.Connected) (h4 : 4 ≤ Fintype.card V) : 2 ≤ d := by
  obtain ⟨u⟩ := hc.nonempty
  by_contra hlt
  have hd_le1 : d ≤ 1 := by omega
  by_cases hd0 : d = 0
  · have hother : ∃ w : V, w ≠ u := by
      by_contra hall; push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
      omega
    obtain ⟨w, hw⟩ := hother
    obtain ⟨p⟩ := hc u w
    cases p with
    | nil => exact hw rfl
    | cons hadj _ =>
      have hpos : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨_, hadj⟩
      have := hreg u
      omega
  · have hd1 : d = 1 := by omega
    have hcard_u : (G.neighborFinset u).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u, hd1]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard_u
    have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp (by rw [hv]; simp)
    have hcard_v : (G.neighborFinset v).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v, hd1]
    have hv_eq : G.neighborFinset v = {u} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_v
      have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm
      rw [hz, Finset.mem_singleton] at hu_mem
      rw [hz, hu_mem]
    have hthird : ∃ w : V, w ≠ u ∧ w ≠ v := by
      have hsub : (Finset.univ \ ({u, v} : Finset V)).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : Finset.univ.card - ({u, v} : Finset V).card ≤ (Finset.univ \ ({u, v} : Finset V)).card :=
          Finset.le_card_sdiff _ _
        have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ] at h1
        omega
      obtain ⟨w, hw⟩ := hsub
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
      push Not at hw
      exact ⟨w, hw.2.1, hw.2.2⟩
    obtain ⟨w, hwu, hwv⟩ := hthird
    have hclosed : ∀ {a b : V} (p : G.Walk a b), a ∈ ({u, v} : Finset V) → b ∈ ({u, v} : Finset V) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy q ih =>
        intro hx
        apply ih
        rw [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hxu | hxv
        · rw [hxu] at hxy
          have hy : y ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u y).mpr hxy
          rw [hv, Finset.mem_singleton] at hy
          exact Or.inr hy
        · rw [hxv] at hxy
          have hy : y ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v y).mpr hxy
          rw [hv_eq, Finset.mem_singleton] at hy
          exact Or.inl hy
    obtain ⟨p⟩ := hc u w
    have hw_mem := hclosed p (by simp)
    rw [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with h | h
    · exact hwu h
    · exact hwv h

private theorem hamiltonian_of_reg_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  classical
  obtain ⟨r⟩ := hc.nonempty
  have hcycles : G.IsCycles := by
    intro v _
    have : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1
    rw [this, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  let C := G.connectedComponentMk r
  have hspan : ∀ x : V, x ∈ C.supp := fun x =>
    SimpleGraph.ConnectedComponent.eq.mpr (hc x r)
  have hdeg_pos : 0 < G.degree r := by rw [hreg r]; decide
  obtain ⟨w₀, hw₀⟩ := (G.degree_pos_iff_exists_adj r).mp hdeg_pos
  obtain ⟨c, hc_cyc, hverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (hspan r) ⟨w₀, hw₀⟩
  cases hc_eq : c with
  | nil => exact absurd hc_eq hc_cyc.ne_nil
  | @cons _ b _ hrb q =>
    refine ⟨b, r, q, ?_⟩
    have hq_path : q.IsPath := by
      have hp := hc_cyc.support_nodup
      rw [hc_eq, SimpleGraph.Walk.support_cons, List.tail_cons] at hp
      exact SimpleGraph.Walk.IsPath.mk' hp
    apply hq_path.isHamiltonian_of_mem
    intro x
    have hx_sup : x ∈ c.support := c.mem_verts_toSubgraph.mp (hverts ▸ hspan x)
    rw [hc_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hx_sup
    rcases hx_sup with rfl | hxq
    · exact q.end_mem_support
    · exact hxq

private theorem odd_composite_bounds {n d : ℕ} (h3 : 3 ≤ n) (hnp : ¬ n.Prime) (hodd : Odd n)
    (hhs : d * n = 2 * (d * n / 2)) (hd3 : 3 ≤ d) :
    9 ≤ n ∧ Even d ∧ 4 ≤ d := by
  have h9 : 9 ≤ n := by
    by_contra hlt
    obtain ⟨t, ht⟩ := hodd
    have hcases : n = 3 ∨ n = 5 ∨ n = 7 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact hnp (by decide)
  have hev_d : Even d := by
    rcases Nat.even_or_odd d with hd | hdo
    · exact hd
    · exfalso
      have hmul_odd : Odd (d * n) := hdo.mul hodd
      obtain ⟨k, hk⟩ := hmul_odd
      omega
  have h4 : 4 ≤ d := by obtain ⟨t, ht⟩ := hev_d; omega
  exact ⟨h9, hev_d, h4⟩

/-- Lovász's conjecture for odd composite order (`9 ≤ |V|`, `Odd |V|`, `¬ |V|.Prime`, `d`-regular
with `Even d` and `4 ≤ d`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    9 ≤ Fintype.card V → Odd (Fintype.card V) → ¬ (Fintype.card V).Prime →
    4 ≤ d → Even d → G.IsRegularOfDegree d →
    G.Connected → IsVertexTransitive G →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- Lovász's conjecture for even composite order (`4 ≤ |V|`, `Even |V|`, `d`-regular with `3 ≤ d`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    4 ≤ Fintype.card V → Even (Fintype.card V) →
    3 ≤ d → G.IsRegularOfDegree d →
    G.Connected → IsVertexTransitive G →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H2 := by
  classical
  intro hodd_case heven_case V _ _ G h3 hnp hc hvt
  have h4 : 4 ≤ Fintype.card V := by
    by_contra hlt
    have hcard3 : Fintype.card V = 3 := by omega
    rw [hcard3] at hnp
    exact hnp (by decide)
  obtain ⟨d, hreg⟩ := isRegular_of_vertexTransitive G hc hvt
  have hd2 : 2 ≤ d := two_le_degree_of_connected_card G hreg hc h4
  by_cases hdeq2 : d = 2
  · subst hdeq2
    exact hamiltonian_of_reg_two G hc hreg
  · have hd3 : 3 ≤ d := by omega
    rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
    · exact heven_case V G d h4 hev hd3 hreg hc hvt
    · have hhs_eq : d * Fintype.card V = 2 * G.edgeFinset.card := by
        have h1 := G.sum_degrees_eq_twice_card_edges
        have h2 : ∑ v : V, G.degree v = d * Fintype.card V := by
          rw [Finset.sum_congr rfl fun v _ => hreg v, Finset.sum_const, Finset.card_univ,
              smul_eq_mul, mul_comm]
        omega
      have hhs_div : d * Fintype.card V = 2 * (d * Fintype.card V / 2) := by omega
      obtain ⟨h9, hev_d, h4d⟩ := odd_composite_bounds h3 hnp hodd hhs_div hd3
      exact hodd_case V G d h9 hodd hnp h4d hev_d hreg hc hvt

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1
