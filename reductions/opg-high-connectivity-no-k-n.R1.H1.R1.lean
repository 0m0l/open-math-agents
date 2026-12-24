import OMAReductions.R_opg_high_connectivity_no_k_n_R1
import Mathlib

/-!
# Highly connected graphs with no `K_n` minor, `3 ≤ n ≤ 5`: `n = 3` proved, `n = 4` from Dirac

The parent step asks, for `3 ≤ n ≤ 5`, that large `n`-connected graphs with no `K_n` minor be
planar. This file proves the case `n = 3` outright and reduces `n = 4` to Dirac's theorem.

* `n = 3` (proved here, with `N = 0`): a `3`-connected graph always has a `K_3` minor, so the
  hypothesis "no `K_3` minor" never holds. Take any vertex `a`. Deleting fewer than three
  vertices keeps the graph connected, so every vertex outside a deleted set `X` with
  `|X| ≤ 2` has a neighbour outside `X` (`exists_adj_outside`). This gives a neighbour `b` of
  `a`, a neighbour `c ≠ b` of `a` and a neighbour `d ≠ a` of `b`. The branch sets
  `{a}`, `{b}` and `V \ {a, b}` are pairwise disjoint and connected (the last one because
  deleting two vertices leaves the graph connected), and they are pairwise joined by the
  edges `ab`, `ac` and `bd`.
* `n = 4` (from `H1`): `H1` is Dirac's theorem (1952): a nonempty finite graph of minimum
  degree at least `3` has a `K_4` minor. A `4`-connected graph has minimum degree at least
  `4`: otherwise deleting the at most three neighbours of a vertex `v` would isolate `v` from
  the remaining vertices (`three_le_degree`). So `H1` again shows that the hypothesis
  "no `K_4` minor" never holds.
* `n = 5` (`H2`): large `5`-connected graphs with no `K_5` minor are planar. This follows from
  Wagner's structure theorem for `K_5`-minor-free graphs (1937).
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H1_R1

open OMA.S_opg_high_connectivity_no_k_n

/-- Dirac's theorem: minimum degree at least `3` forces a `K_4` minor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V →
    (∀ v : V, 3 ≤ (G.neighborSet v).ncard) → IsMinor (⊤ : SimpleGraph (Fin 4)) G

/-- The case `n = 5`: large `5`-connected graphs with no `K_5` minor are planar. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
    IsKVertexConnected G 5 → ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G →
      ∃ X : Finset V, X.card = 0 ∧ IsPlanar (G.induce ((X : Set V)ᶜ))

/-- In a `k`-connected graph, a vertex outside a set `X` of fewer than `k` vertices has a
neighbour outside `X`. -/
lemma exists_adj_outside {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : IsKVertexConnected G k) (X : Finset V) (hX : X.card < k) (v : V) (hv : v ∉ X) :
    ∃ u : V, u ∉ X ∧ G.Adj v u := by
  classical
  have hlt : (insert v X).card < Fintype.card V := by
    have := Finset.card_insert_le v X
    have := hk.1
    omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ insert v X := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset V) ⊆ insert v X := fun x _ => hcon x
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    omega
  rw [Finset.mem_insert, not_or] at hw
  have hconn := hk.2 X hX
  have hvX : v ∈ ((X : Set V)ᶜ) := by simpa using hv
  have hwX : w ∈ ((X : Set V)ᶜ) := by simpa using hw.2
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hvX⟩ ⟨w, hwX⟩
  have hne : (⟨v, hvX⟩ : ((X : Set V)ᶜ : Set V)) ≠ ⟨w, hwX⟩ := by
    intro h
    exact hw.1 (congrArg Subtype.val h).symm
  obtain ⟨z, hz⟩ := OMA.R_opg_high_connectivity_no_k_n_R1.exists_adj_of_walk p hne
  refine ⟨z.1, ?_, ?_⟩
  · exact fun h => z.2 (Finset.mem_coe.mpr h)
  · simpa using hz

/-- A `3`-connected graph has a `K_3` minor. -/
lemma minor_three {V : Type} [Fintype V] (G : SimpleGraph V) (hk : IsKVertexConnected G 3) :
    IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  have hpos : 0 < Fintype.card V := by have := hk.1; omega
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨b, -, hab⟩ := exists_adj_outside G hk ∅ (by simp) a (by simp)
  obtain ⟨c, hcb, hac⟩ := exists_adj_outside G hk {b} (by simp) a
    (by simpa using hab.ne)
  obtain ⟨d, hda, hbd⟩ := exists_adj_outside G hk {a} (by simp) b
    (by simpa using hab.ne.symm)
  rw [Finset.mem_singleton] at hcb hda
  let R : Set V := (({a, b} : Finset V) : Set V)ᶜ
  have hcR : c ∈ R := by
    simp only [R, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hac.ne.symm, hcb⟩
  have hdR : d ∈ R := by
    simp only [R, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hda, hbd.ne.symm⟩
  have haR : a ∉ R := by simp [R]
  have hbR : b ∉ R := by simp [R]
  have hRconn : (G.induce R).Connected := hk.2 {a, b} (by
    have := Finset.card_le_two (a := a) (b := b)
    omega)
  refine ⟨![{a}, {b}, R], ?_, ?_, ?_, ?_⟩
  · intro w
    fin_cases w
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · exact ⟨c, hcR⟩
  · intro w w' hww'
    fin_cases w <;> fin_cases w' <;> simp_all [Set.disjoint_singleton_left,
      Set.disjoint_singleton_right, hab.ne, hab.ne.symm]
  · intro w
    fin_cases w
    · exact OMA.R_opg_high_connectivity_no_k_n_R1.induce_singleton_connected G a
    · exact OMA.R_opg_high_connectivity_no_k_n_R1.induce_singleton_connected G b
    · exact hRconn
  · intro w w' hww'
    have hne : w ≠ w' := (SimpleGraph.top_adj w w').mp hww'
    fin_cases w <;> fin_cases w'
    · exact absurd rfl hne
    · exact ⟨a, rfl, b, rfl, hab⟩
    · exact ⟨a, rfl, c, hcR, hac⟩
    · exact ⟨b, rfl, a, rfl, hab.symm⟩
    · exact absurd rfl hne
    · exact ⟨b, rfl, d, hdR, hbd⟩
    · exact ⟨c, hcR, a, rfl, hac.symm⟩
    · exact ⟨d, hdR, b, rfl, hbd.symm⟩
    · exact absurd rfl hne

/-- A `4`-connected graph has minimum degree at least `3` (in fact at least `4`). -/
lemma three_le_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    (hk : IsKVertexConnected G 4) (v : V) : 3 ≤ (G.neighborSet v).ncard := by
  classical
  by_contra hlt
  push Not at hlt
  have hfin : (G.neighborSet v).Finite := Set.toFinite _
  set X : Finset V := hfin.toFinset with hXdef
  have hXcard : X.card < 4 := by
    rw [hXdef, ← Set.ncard_eq_toFinset_card _ hfin]
    omega
  have hvX : v ∉ X := by simp [hXdef]
  obtain ⟨u, huX, hvu⟩ := exists_adj_outside G hk X hXcard v hvX
  exact huX (by simpa [hXdef] using hvu)

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R1.H1 := by
  intro dirac five n h3 h5
  interval_cases n
  · refine ⟨0, fun V _ G _ hk hminor => ?_⟩
    exact absurd (minor_three G hk) hminor
  · refine ⟨0, fun V _ G _ hk hminor => ?_⟩
    have hpos : 0 < Fintype.card V := by have := hk.1; omega
    exact absurd (dirac V G (Fintype.card_pos_iff.mp hpos) (three_le_degree G hk)) hminor
  · exact five

end OMA.R_opg_high_connectivity_no_k_n_R1_H1_R1
