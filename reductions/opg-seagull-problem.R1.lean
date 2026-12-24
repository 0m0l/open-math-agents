import OMAStatements.S_opg_seagull_problem
import Mathlib

namespace OMA.R_opg_seagull_problem_R1

open OMA.S_opg_seagull_problem SimpleGraph

private lemma hasCompleteMinor_of_clique_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (m : ℕ) (hm : m ≤ S.card)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    HasCompleteMinor G m := by
  have hm' : m ≤ Fintype.card S := by simpa [Fintype.card_coe] using hm
  let e := (Fintype.equivFin S).symm
  let B : Fin m → Set V := fun i => {(e ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩).val}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨_, Set.mem_singleton _⟩
  · intro i
    refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨_, Set.mem_singleton _⟩⟩ }
    have hxy : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
    subst hxy
    exact Reachable.refl _
  · intro i j hij
    rw [Set.disjoint_singleton]
    intro heq
    apply hij
    have heq' : e ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩ = e ⟨j.val, lt_of_lt_of_le j.isLt hm'⟩ :=
      Subtype.ext heq
    have hfin := e.injective heq'
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro i j hij
    let ui := e ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩
    let vj := e ⟨j.val, lt_of_lt_of_le j.isLt hm'⟩
    refine ⟨ui.val, Set.mem_singleton _, vj.val, Set.mem_singleton _, hclique ui.val ui.property vj.val vj.property ?_⟩
    intro heq
    apply hij
    have hfin := e.injective (Subtype.ext heq)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)

private lemma indepSetFree_three_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hind : G.IndepSetFree 3) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z) :
    G.Adj x y := by
  by_contra hnxy
  apply hind {x, y, z}
  rw [SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact huv rfl
    · exact hnxy hadj
    · exact hnxz hadj
    · exact hnxy hadj.symm
    · exact huv rfl
    · exact hnyz hadj
    · exact hnxz hadj.symm
    · exact hnyz hadj.symm
    · exact huv rfl
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]

/-- Disconnected graphs with no independent set of size 3 consist of at most two cliques,
so one clique has size `≥ ⌈n/2⌉` and yields `K_⌈n/2⌉` as a minor. -/
lemma disconnected_seagull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hind : G.IndepSetFree 3) (hdisc : ¬ G.Connected) :
    HasCompleteMinor G ((Fintype.card V + 1) / 2) := by
  classical
  by_cases hne : Nonempty V
  · have hnp : ¬ G.Preconnected := fun hp => hdisc ⟨hp⟩
    simp only [SimpleGraph.Preconnected, not_forall] at hnp
    obtain ⟨a, b, hab⟩ := hnp
    let C₁ : Finset V := Finset.univ.filter (fun x => G.Reachable a x)
    let C₂ : Finset V := Finset.univ.filter (fun x => ¬ G.Reachable a x)
    have ha1 : a ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Reachable.refl a⟩
    have hb2 : b ∈ C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
    have hsum : C₁.card + C₂.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      have huniv : C₁ ∪ C₂ = Finset.univ := by
        ext x
        simp [C₁, C₂, em]
      rw [huniv, Finset.card_univ]
    have hno_cross : ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ G.Adj x y := by
      intro x hx y hy hadj
      have hax : G.Reachable a x := (Finset.mem_filter.mp hx).2
      have hay : ¬ G.Reachable a y := (Finset.mem_filter.mp hy).2
      exact hay (hax.trans (Adj.reachable hadj))
    have hC₁_clique : ∀ u ∈ C₁, ∀ v ∈ C₁, u ≠ v → G.Adj u v := by
      intro u hu v hv huv
      have hub : u ≠ b := fun h => by subst h; exact (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hu).2
      have hvb : v ≠ b := fun h => by subst h; exact (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hv).2
      exact indepSetFree_three_adj G hind huv hub hvb (hno_cross u hu b hb2) (hno_cross v hv b hb2)
    have hC₂_clique : ∀ u ∈ C₂, ∀ v ∈ C₂, u ≠ v → G.Adj u v := by
      intro u hu v hv huv
      have hua : u ≠ a := fun h => (Finset.mem_filter.mp hu).2 (by rw [h])
      have hva : v ≠ a := fun h => (Finset.mem_filter.mp hv).2 (by rw [h])
      have hna : ∀ x ∈ C₂, ¬ G.Adj x a := fun x hx hadj => hno_cross a ha1 x hx hadj.symm
      exact indepSetFree_three_adj G hind huv hua hva (hna u hu) (hna v hv)
    by_cases h1 : (Fintype.card V + 1) / 2 ≤ C₁.card
    · exact hasCompleteMinor_of_clique_subset G C₁ ((Fintype.card V + 1) / 2) h1 hC₁_clique
    · have h2 : (Fintype.card V + 1) / 2 ≤ C₂.card := by omega
      exact hasCompleteMinor_of_clique_subset G C₂ ((Fintype.card V + 1) / 2) h2 hC₂_clique
  · have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    rw [hcard0]
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Graphs on `≤ 4` vertices with no independent set of size 3 satisfy the Seagull bound. -/
lemma small_card_seagull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hind : G.IndepSetFree 3) (hcard : Fintype.card V ≤ 4) :
    HasCompleteMinor G ((Fintype.card V + 1) / 2) := by
  by_cases h0 : Fintype.card V = 0
  · rw [h0]
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero h0
    have : Nonempty V := Fintype.card_pos_iff.mp hpos
    by_cases h2 : Fintype.card V ≤ 2
    · have hm : (Fintype.card V + 1) / 2 = 1 := by omega
      rw [hm]
      let v₀ : V := Classical.arbitrary V
      refine ⟨fun _ => {v₀}, fun _ => ⟨v₀, Set.mem_singleton v₀⟩, fun _ => ?_, ?_, ?_⟩
      · refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨v₀, Set.mem_singleton v₀⟩⟩ }
        have hxy : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
        subst hxy
        exact Reachable.refl _
      · intro i j hij
        exact absurd (Subsingleton.elim i j) hij
      · intro i j hij
        exact absurd (Subsingleton.elim i j) hij
    · have h3 : 3 ≤ Fintype.card V := by omega
      have hm : (Fintype.card V + 1) / 2 = 2 := by omega
      rw [hm]
      let e := (Fintype.equivFin V).symm
      let x := e ⟨0, by omega⟩
      let y := e ⟨1, by omega⟩
      let z := e ⟨2, by omega⟩
      have hxy : x ≠ y := fun h => by have := e.injective h; simp at this
      have hxz : x ≠ z := fun h => by have := e.injective h; simp at this
      have hyz : y ≠ z := fun h => by have := e.injective h; simp at this
      have hex_edge : ∃ u v : V, G.Adj u v := by
        by_cases hxz_adj : G.Adj x z
        · exact ⟨x, z, hxz_adj⟩
        · by_cases hyz_adj : G.Adj y z
          · exact ⟨y, z, hyz_adj⟩
          · exact ⟨x, y, indepSetFree_three_adj G hind hxy hxz hyz hxz_adj hyz_adj⟩
      obtain ⟨u, v, huv⟩ := hex_edge
      have huv_ne : u ≠ v := G.ne_of_adj huv
      let S : Finset V := {u, v}
      have hS_card : 2 ≤ S.card := by rw [Finset.card_pair huv_ne]
      apply hasCompleteMinor_of_clique_subset G S 2 hS_card
      intro a ha b hb hab
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact huv.symm
      · exact absurd rfl hab

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IndepSetFree 3 → G.Connected → 5 ≤ Fintype.card V → G.CliqueFree 3 →
    HasCompleteMinor G ((Fintype.card V + 1) / 2)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IndepSetFree 3 → G.Connected → 5 ≤ Fintype.card V → ¬ G.CliqueFree 3 →
    HasCompleteMinor G ((Fintype.card V + 1) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_opg_seagull_problem.main := by
  classical
  intro h1 h2 V _ G hind
  by_cases hconn : G.Connected
  · by_cases hcard : Fintype.card V ≤ 4
    · exact small_card_seagull G hind hcard
    · push Not at hcard
      by_cases hcf : G.CliqueFree 3
      · exact h1 V G hind hconn hcard hcf
      · exact h2 V G hind hconn hcard hcf
  · exact disconnected_seagull G hind hconn

end OMA.R_opg_seagull_problem_R1
