import OMAStatements.S_bondy_small_cycle_double_cover
import Mathlib

/-!
Reduction of Bondy's small cycle double cover conjecture (`bondy-small-cycle-double-cover`) by
unconditionally discharging edgeless graphs, proving that no vertex of a bridgeless simple graph
has degree `1`, and discharging the `n = 3` case (where any nonempty bridgeless simple graph is
`K_3`, covered twice by `2 = 3 - 1` copies of its `3`-cycle), then splitting `4 ≤ |V|` into
connected (`H1`) and disconnected (`H2`) nonempty bridgeless simple graphs.
-/

namespace OMA.R_bondy_small_cycle_double_cover_R2

open OMA.S_bondy_small_cycle_double_cover SimpleGraph
open scoped Classical

private lemma degree_ne_one_of_bridgeless {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hbr : ∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) (v : V) :
    G.degree v ≠ 1 := by
  intro hdeg1
  have hcard : (G.neighborFinset v).card = 1 := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg1
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (by rw [hw_eq]; simp)
  have hmem : s(v, w) ∈ G.edgeSet := hvw
  apply hbr s(v, w) hmem
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact G.ne_of_adj hvw rfl
  | @cons _ u _ hvu _ =>
    rw [SimpleGraph.deleteEdges_adj] at hvu
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu.1
    rw [hw_eq, Finset.mem_singleton] at hu_mem
    subst hu_mem
    exact hvu.2 (Set.mem_singleton _)

private lemma discharge_card_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard3 : Fintype.card V = 3)
    (hbr : ∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e)
    (hne : G.edgeSet.Nonempty) :
    ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m := by
  let eqv : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard3).symm
  let a : V := eqv 0
  let b : V := eqv 1
  let c : V := eqv 2
  have hab_ne : a ≠ b := fun h => absurd (eqv.injective h) (by decide)
  have hac_ne : a ≠ c := fun h => absurd (eqv.injective h) (by decide)
  have hbc_ne : b ≠ c := fun h => absurd (eqv.injective h) (by decide)
  have hall : ∀ x : V, x = a ∨ x = b ∨ x = c := by
    intro x
    have hx : eqv (eqv.symm x) = x := eqv.apply_symm_apply x
    match h012 : eqv.symm x with
    | ⟨0, _⟩ => left; rw [← hx, h012]; rfl
    | ⟨1, _⟩ => right; left; rw [← hx, h012]; rfl
    | ⟨2, _⟩ => right; right; rw [← hx, h012]; rfl
  have hdeg_pos_imp_two : ∀ x y : V, G.Adj x y →
      ∀ z : V, z ≠ x → z ≠ y → G.Adj x z := by
    intro x y hxy z hzx hzy
    have hdeg_ne1 := degree_ne_one_of_bridgeless G hbr x
    have hpos : 0 < (G.neighborFinset x).card :=
      Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
    have hge2 : 2 ≤ (G.neighborFinset x).card := by
      have hcard_eq := G.card_neighborFinset_eq_degree x
      omega
    obtain ⟨w, hwx, hwy⟩ : ∃ w ∈ G.neighborFinset x, w ≠ y := by
      by_contra hall_y
      push Not at hall_y
      have hsub : G.neighborFinset x ⊆ {y} := fun w hw => Finset.mem_singleton.mpr (hall_y w hw)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hwx
    have hwx_ne : w ≠ x := (G.ne_of_adj hxw).symm
    have hwz : w = z := by
      rcases hall x with rfl | rfl | rfl <;>
        rcases hall y with rfl | rfl | rfl <;>
        rcases hall z with rfl | rfl | rfl <;>
        rcases hall w with rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl hzx | exact absurd rfl hzy | exact absurd rfl hwy |
                exact absurd rfl hwx_ne | exact absurd hxy (G.loopless.irrefl _)
    exact hwz ▸ hxw
  obtain ⟨e₀, he₀⟩ := hne
  have hall_adj : G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
    induction e₀ using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using he₀
      rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
      · exact absurd hxy (G.loopless.irrefl a)
      · exact ⟨hxy, hdeg_pos_imp_two b a hxy.symm c hbc_ne.symm hac_ne.symm,
          (hdeg_pos_imp_two a b hxy c hac_ne.symm hbc_ne.symm).symm⟩
      · have hab := hdeg_pos_imp_two a c hxy b hab_ne.symm hbc_ne
        exact ⟨hab, (hdeg_pos_imp_two c a hxy.symm b hbc_ne hab_ne.symm).symm, hxy.symm⟩
      · exact ⟨hxy.symm, hdeg_pos_imp_two b a hxy c hbc_ne.symm hac_ne.symm,
          (hdeg_pos_imp_two a b hxy.symm c hac_ne.symm hbc_ne.symm).symm⟩
      · exact absurd hxy (G.loopless.irrefl b)
      · exact ⟨(hdeg_pos_imp_two b c hxy a hab_ne hac_ne).symm, hxy,
          hdeg_pos_imp_two c b hxy.symm a hac_ne hab_ne⟩
      · have hab := hdeg_pos_imp_two a c hxy.symm b hab_ne.symm hbc_ne
        exact ⟨hab, (hdeg_pos_imp_two c a hxy b hbc_ne hab_ne.symm).symm, hxy⟩
      · exact ⟨(hdeg_pos_imp_two b c hxy.symm a hab_ne hac_ne).symm, hxy.symm,
          hdeg_pos_imp_two c b hxy a hac_ne hab_ne⟩
      · exact absurd hxy (G.loopless.irrefl c)
  let cyc : G.Walk a a :=
    Walk.cons hall_adj.1 (Walk.cons hall_adj.2.1 (Walk.cons hall_adj.2.2 Walk.nil))
  have hcyc : cyc.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [cyc], ?_⟩
    · simp [cyc, hab_ne, hac_ne, hbc_ne, hab_ne.symm, hac_ne.symm]
    · change ([b, c, a] : List V).Nodup
      simp [hbc_ne, hab_ne.symm, hac_ne.symm]
  refine ⟨2, by omega, fun _ => a, fun _ => cyc, fun _ => hcyc, ?_⟩
  intro e he
  have hcnt : cyc.edges.count e = 1 := by
    have hnd : cyc.edges.Nodup := hcyc.edges_nodup
    rw [List.Nodup.count hnd, if_pos]
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using he
      simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
      · exact absurd hxy (G.loopless.irrefl a)
      · left; rfl
      · right; right; exact Sym2.eq_swap
      · left; exact Sym2.eq_swap
      · exact absurd hxy (G.loopless.irrefl b)
      · right; left; rfl
      · right; right; rfl
      · right; left; exact Sym2.eq_swap
      · exact absurd hxy (G.loopless.irrefl c)
  simp [hcnt]

/-- Connected nonempty bridgeless simple graphs on `4 ≤ |V|` vertices with no degree-`1` vertices
admit a cycle double cover by at most `|V| - 1` cycles. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V → G.Connected → G.edgeSet.Nonempty →
    (∀ v : V, G.degree v ≠ 1) →
    (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
      ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

/-- Disconnected nonempty bridgeless simple graphs on `4 ≤ |V|` vertices with no degree-`1`
vertices admit a cycle double cover by at most `|V| - 1` cycles. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V → ¬ G.Connected → G.edgeSet.Nonempty →
    (∀ v : V, G.degree v ≠ 1) →
    (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
      ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

theorem main : H1 → H2 → type_of% @OMA.S_bondy_small_cycle_double_cover.main := by
  intro h1 h2 V _ _ G hcard3 hbr
  by_cases hemp : G.edgeSet.Nonempty
  · by_cases h3 : Fintype.card V = 3
    · exact discharge_card_three G h3 hbr hemp
    · have hne1 := degree_ne_one_of_bridgeless G hbr
      by_cases hconn : G.Connected
      · exact h1 V G (by omega) hconn hemp hne1 hbr
      · exact h2 V G (by omega) hconn hemp hne1 hbr
  · refine ⟨0, Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro e he
    exact absurd ⟨e, he⟩ hemp

end OMA.R_bondy_small_cycle_double_cover_R2
