import OMAReductions.R_gillibert_fair_traversal_R1_H2_R2
import Mathlib

/-!
# Fair Traversal Conjecture: Regularity, Non-Completeness, Order Lower Bound and Bipartiteness Split

Refines `gillibert-fair-traversal.R1.H2.R2.H2` by proving unconditionally that every remaining
connected vertex-transitive graph `G` (excluding edge-transitive graphs with a Hamiltonian path)
satisfies:
1. `G` is `d`-regular for a unique degree `d` (`∀ v, (G.neighborFinset v).card = d`).
2. `G` is not complete: any complete graph on `≥ 2` vertices is both edge-transitive (via
   transpositions) and admits a Hamiltonian path, contradicting `hprev`; hence `d + 2 ≤ |V|`.
3. `2 ≤ d`: a connected `1`-regular graph has at most `2` vertices, contradicting `d + 2 ≤ |V|`.
4. Consequently `4 ≤ |V|`.

We then split `R1.H2.R2.H2` along bipartiteness into `H1` (bipartite graphs) and `H2`
(non-bipartite graphs), carrying the proved invariants `4 ≤ |V|` and `2 ≤ d ≤ |V| - 2`.
-/

namespace OMA.R_gillibert_fair_traversal_R1_H2_R2_H2_R2

open SimpleGraph OMA.S_gillibert_fair_traversal

private def topPathAux {V : Type} {G : SimpleGraph V} (hTop : ∀ u v : V, u ≠ v → G.Adj u v)
    {n : ℕ} (e : Fin n ≃ V) :
    ∀ (k : ℕ) (hk : k < n), G.Walk (e ⟨0, Nat.zero_lt_of_lt hk⟩) (e ⟨k, hk⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, hk =>
    (topPathAux hTop e k (Nat.lt_of_succ_lt hk)).concat
      (hTop _ _ fun h => by
        have hval := congrArg Fin.val (e.injective h)
        dsimp only at hval
        omega)

private lemma topPathAux_count {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hTop : ∀ u v : V, u ≠ v → G.Adj u v) {n : ℕ} (e : Fin n ≃ V) :
    ∀ (k : ℕ) (hk : k < n) (v : V),
      (topPathAux hTop e k hk).support.count v = if (e.symm v).val ≤ k then 1 else 0
  | 0, hk, v => by
    simp only [topPathAux, SimpleGraph.Walk.support_nil, List.count_singleton]
    by_cases hv : v = e ⟨0, Nat.zero_lt_of_lt hk⟩
    · subst hv
      simp
    · have hne : (e.symm v).val ≠ 0 := by
        intro h0
        apply hv
        have hfin : e.symm v = ⟨0, Nat.zero_lt_of_lt hk⟩ := Fin.ext h0
        simpa using congrArg e hfin
      have hbeq : (e ⟨0, Nat.zero_lt_of_lt hk⟩ == v) = false := beq_false_of_ne (Ne.symm hv)
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | k + 1, hk, v => by
    simp only [topPathAux, SimpleGraph.Walk.support_concat, List.count_append, List.count_singleton]
    rw [topPathAux_count hTop e k (Nat.lt_of_succ_lt hk) v]
    by_cases hv : v = e ⟨k + 1, hk⟩
    · subst hv
      simp
    · have hne : (e.symm v).val ≠ k + 1 := by
        intro hEq
        apply hv
        have hfin : e.symm v = ⟨k + 1, hk⟩ := Fin.ext hEq
        simpa using congrArg e hfin
      have hbeq : (e ⟨k + 1, hk⟩ == v) = false := beq_false_of_ne (Ne.symm hv)
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      split_ifs <;> omega

private lemma top_has_hamiltonian_path {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hTop : ∀ u v : V, u ≠ v → G.Adj u v) (hcard : 2 ≤ Fintype.card V) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  let n := Fintype.card V
  have hn : 0 < n := by omega
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  have hk : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  refine ⟨e ⟨0, Nat.zero_lt_of_lt hk⟩, e ⟨n - 1, hk⟩, topPathAux hTop e (n - 1) hk, ?_⟩
  intro v
  rw [topPathAux_count hTop e (n - 1) hk v]
  have hle : (e.symm v).val ≤ n - 1 := by
    have hlt := (e.symm v).isLt
    omega
  simp [hle]

private lemma top_edge_transitive {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hTop : ∀ u v : V, u ≠ v → G.Adj u v) :
    ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = e' := by
  intro e he e' he'
  induction e using Sym2.ind with
  | _ a b =>
    induction e' using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := G.ne_of_adj he
      have hcd : c ≠ d := G.ne_of_adj he'
      let σ₁ : Equiv.Perm V := Equiv.swap a c
      let b₁ : V := σ₁ b
      have hb₁c : b₁ ≠ c := by
        intro h
        have h1 : σ₁ b = σ₁ a := by simpa [b₁, σ₁] using h
        exact hab (σ₁.injective h1).symm
      let τ : Equiv.Perm V := σ₁.trans (Equiv.swap b₁ d)
      have hτa : τ a = c := by
        simp only [τ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hb₁c.symm hcd
      have hτb : τ b = d := by
        simp only [τ, Equiv.trans_apply, b₁, Equiv.swap_apply_left]
      let φ : G ≃g G :=
        { toEquiv := τ
          map_rel_iff' := by
            intro x y
            constructor
            · intro hadj
              exact hTop x y (fun hxy => G.ne_of_adj hadj (congrArg τ hxy))
            · intro hadj
              exact hTop (τ x) (τ y) (fun hxy => G.ne_of_adj hadj (τ.injective hxy)) }
      refine ⟨φ, ?_⟩
      change s(τ a, τ b) = s(c, d)
      rw [hτa, hτb]

private lemma regular_of_vertex_transitive {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hvt : IsVertexTransitive G) (hcard : 2 ≤ Fintype.card V) :
    ∃ d : ℕ, ∀ v : V, (G.neighborFinset v).card = d := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  refine ⟨(G.neighborFinset v₀).card, fun v => ?_⟩
  obtain ⟨φ, hφ⟩ := hvt v₀ v
  have hbij : Finset.image φ (G.neighborFinset v₀) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← hφ]
      exact φ.map_rel_iff.mpr hu
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      rw [← φ.map_rel_iff, hφ, φ.apply_symm_apply]
      exact hw
  rw [← hbij, Finset.card_image_of_injective _ φ.injective]

private lemma degree_bounds_of_remaining {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hvt : IsVertexTransitive G) (hcard : 2 ≤ Fintype.card V)
    (hprev : ¬ ((∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = e') ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian)) :
    ∃ d : ℕ, (∀ v : V, (G.neighborFinset v).card = d) ∧ 2 ≤ d ∧ d + 2 ≤ Fintype.card V := by
  obtain ⟨d, hreg⟩ := regular_of_vertex_transitive hvt hcard
  have hd_le_sub1 : d + 1 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v₀ w).mp hw)).symm, Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [hreg v₀, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hle
    omega
  have hd_le_sub2 : d + 2 ≤ Fintype.card V := by
    by_contra h
    have hdeq : d = Fintype.card V - 1 := by omega
    have hTop : ∀ u v : V, u ≠ v → G.Adj u v := by
      intro u v huv
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        rw [Finset.mem_erase]
        exact ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u w).mp hw)).symm, Finset.mem_univ w⟩
      have heq : G.neighborFinset u = Finset.univ.erase u := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [hreg u, hdeq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have hv_mem : v ∈ G.neighborFinset u := by
        rw [heq, Finset.mem_erase]
        exact ⟨huv.symm, Finset.mem_univ v⟩
      exact (SimpleGraph.mem_neighborFinset G u v).mp hv_mem
    exact hprev ⟨top_edge_transitive hTop, top_has_hamiltonian_path hTop hcard⟩
  have hd_pos : 1 ≤ d := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hex : ∃ v₁ : V, v₁ ≠ v₀ := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset V) ⊆ {v₀} := fun w _ => Finset.mem_singleton.mpr (h w)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Finset.card_singleton] at hle
      omega
    obtain ⟨v₁, hv₁⟩ := hex
    obtain ⟨p⟩ := hc v₀ v₁
    cases p with
    | nil => exact (hv₁ rfl).elim
    | @cons _ w _ hadj _ =>
      have hmem : w ∈ G.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset G v₀ w).mpr hadj
      have hpos : 0 < (G.neighborFinset v₀).card := Finset.card_pos.mpr ⟨w, hmem⟩
      rw [hreg v₀] at hpos
      omega
  have hd_ge2 : 2 ≤ d := by
    by_contra h
    have hd1 : d = 1 := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hcard0 : (G.neighborFinset v₀).card = 1 := by rw [hreg v₀, hd1]
    obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hcard0
    have hadj01 : G.Adj v₀ v₁ := by
      have hmem : v₁ ∈ G.neighborFinset v₀ := by rw [hv₁_eq]; exact Finset.mem_singleton_self v₁
      exact (SimpleGraph.mem_neighborFinset G v₀ v₁).mp hmem
    have hcard1 : (G.neighborFinset v₁).card = 1 := by rw [hreg v₁, hd1]
    have hv₀_mem1 : v₀ ∈ G.neighborFinset v₁ :=
      (SimpleGraph.mem_neighborFinset G v₁ v₀).mpr hadj01.symm
    have hv₁_nb : G.neighborFinset v₁ = {v₀} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      rw [hw] at hv₀_mem1
      have hweq : v₀ = w := Finset.mem_singleton.mp hv₀_mem1
      rw [hw, hweq]
    have hall : ∀ w : V, w = v₀ ∨ w = v₁ := by
      intro w
      obtain ⟨p⟩ := hc v₀ w
      have hwalk : ∀ {a b : V} (q : G.Walk a b), (a = v₀ ∨ a = v₁) → b = v₀ ∨ b = v₁ := by
        intro a b q
        induction q with
        | nil => intro ha; exact ha
        | @cons a x b hax _ ih =>
          intro ha
          apply ih
          rcases ha with ha0 | ha1
          · right
            rw [ha0] at hax
            have hx : x ∈ G.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset G v₀ x).mpr hax
            rw [hv₁_eq] at hx
            exact Finset.mem_singleton.mp hx
          · left
            rw [ha1] at hax
            have hx : x ∈ G.neighborFinset v₁ := (SimpleGraph.mem_neighborFinset G v₁ x).mpr hax
            rw [hv₁_nb] at hx
            exact Finset.mem_singleton.mp hx
      exact hwalk p (Or.inl rfl)
    have hsub : (Finset.univ : Finset V) ⊆ {v₀, v₁} := by
      intro w _
      rcases hall w with rfl | rfl <;> simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    have hpair : ({v₀, v₁} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  exact ⟨d, hreg, hd_ge2, hd_le_sub2⟩

/-- Bipartite remaining connected vertex-transitive graphs of order at least `4` and
regular degree `2 ≤ d ≤ |V| - 2`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → 4 ≤ Fintype.card V →
    (∃ d : ℕ, (∀ v : V, Set.ncard (G.neighborSet v) = d) ∧ 2 ≤ d ∧ d + 2 ≤ Fintype.card V) →
    (∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v) →
    ¬ ((∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = e') ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) →
    ¬ (∃ (_ : Group V) (S : Set V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹)) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- Non-bipartite remaining connected vertex-transitive graphs of order at least `4` and
regular degree `2 ≤ d ≤ |V| - 2`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → 4 ≤ Fintype.card V →
    (∃ d : ℕ, (∀ v : V, Set.ncard (G.neighborSet v) = d) ∧ 2 ≤ d ∧ d + 2 ≤ Fintype.card V) →
    (¬ ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v) →
    ¬ ((∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = e') ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) →
    ¬ (∃ (_ : Group V) (S : Set V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹)) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

theorem main : H1 → H2 → OMA.R_gillibert_fair_traversal_R1_H2_R2.H2 := by
  classical
  intro h1 h2 V _ _ G hc hvt hcard hprev hcay
  obtain ⟨d, hreg, hd2, hdub⟩ := degree_bounds_of_remaining G hc hvt hcard hprev
  have hcard4 : 4 ≤ Fintype.card V := by omega
  have hreg_ncard :
      ∃ d : ℕ, (∀ v : V, Set.ncard (G.neighborSet v) = d) ∧ 2 ≤ d ∧ d + 2 ≤ Fintype.card V := by
    refine ⟨d, fun v => ?_, hd2, hdub⟩
    have hnc : Set.ncard (G.neighborSet v) = (G.neighborFinset v).card := by
      simpa [SimpleGraph.coe_neighborFinset] using (Set.ncard_coe_finset (G.neighborFinset v))
    rw [hnc, hreg v]
  by_cases hb : ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v
  · exact h1 G hc hvt hcard4 hreg_ncard hb hprev hcay
  · exact h2 G hc hvt hcard4 hreg_ncard hb hprev hcay

end OMA.R_gillibert_fair_traversal_R1_H2_R2_H2_R2
