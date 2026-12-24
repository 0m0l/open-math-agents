import OMAStatements.S_mo_191526

-- Credit: @ECqwq. Based on the graph construction in @brennanmceachran's
-- problem-board note of 2026-12-10 and A. A. Makhnev's Theorem 1 (2002),
-- https://www.mathnet.ru/eng/fpm635 . The existence of an ovoid remains open.
namespace OMA.R_mo_191526_R2

open Finset SimpleGraph OMA.S_mo_191526

/-- Extend an equality family by its points, which form a coclique. -/
def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    ∃ (G : SimpleGraph (Fin 49 ⊕ F)) (_ : DecidableRel G.Adj),
      G.IsSRGWith 245 52 3 13 ∧ ∃ O : Finset (Fin 49 ⊕ F), G.IsNIndepSet 49 O

/-- Makhnev's geometricity theorem, with the required 49-coclique hypothesis. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsSRGWith 245 52 3 13 → (∃ O : Finset V, G.IsNIndepSet 49 O) →
    ∃ L : Finset (Finset V), L.card = 637 ∧
      (∀ l∈L, l.card = 5 ∧ G.IsClique (l : Set V)) ∧
      (∀ x : V, (L.filter (x∈·)).card = 13) ∧
      (∀ x y : V, G.Adj x y → ∃! l, l∈L ∧ x∈l ∧ y∈l) ∧
      (∀ l∈L, ∀ x ∉ l, (l.filter (G.Adj x)).card = 1)

/-- Nonexistence of an ovoid in a generalized quadrangle of order (4,12). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset (Finset V)), Fintype.card V = 245 → L.card = 637 →
    (∀ l∈L, l.card = 5 ∧ G.IsClique (l : Set V)) →
    (∀ x : V, (L.filter (x∈·)).card = 13) →
    (∀ x y : V, G.Adj x y → ∃! l, l∈L ∧ x∈l ∧ y∈l) →
    (∀ l∈L, ∀ x ∉ l, (l.filter (G.Adj x)).card = 1) →
    ¬ ∃ O : Finset V, ∀ l∈L, (O ∩ l).card = 1

/-- The separate finite bound on 21 points. -/
def H4 : Prop :=
  ∀ F : Finset (Finset (Fin 21)), TwoIntersecting 21 13 7 9 F → F.card < 105

lemma meetsEachLine {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : Finset (Finset V)) (lines : L.card = 637)
    (clique : ∀ l∈L, G.IsClique (l : Set V))
    (through : ∀ x : V, (L.filter (x∈·)).card = 13)
    (O : Finset V) (coclique : G.IsNIndepSet 49 O) : ∀ l∈L, (O ∩ l).card = 1 := by
  classical
  have le (l) (hl : l∈L) : (O ∩ l).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    exact coclique.isIndepSet (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
      (clique l hl (mem_inter.mp hx).2 (mem_inter.mp hy).2 ne)
  have sum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=O) (t:=L) (fun x l => x∈l)
  have below (l : Finset V) : O.bipartiteBelow (fun x l => x∈l) l = O ∩ l := by
    ext x; simp [bipartiteBelow]
  simp only [bipartiteAbove, through, below, sum_const, nsmul_eq_mul, coclique.card_eq] at sum
  have deficits := sum_congr (s₁:=L) rfl (fun l hl => Nat.sub_add_cancel (le l hl))
  rw [sum_add_distrib] at deficits
  simp only [sum_const, nsmul_eq_mul, mul_one, lines] at deficits
  intro l hl
  have := single_le_sum (s:=L) (f:=fun k => 1-(O ∩ k).card) (fun _ _ => Nat.zero_le _) hl
  have := le l hl
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_191526.main := by
  intro h1 h2 h3 h4
  refine ⟨fun F hf => ?_, h4⟩
  by_contra! large
  obtain ⟨B, sub, size⟩ := Finset.exists_subset_card_eq large
  have hb : TwoIntersecting 49 13 1 4 B :=
    ⟨fun a ha => hf.1 a (sub ha), fun a ha b hb => hf.2 a (sub ha) b (sub hb)⟩
  obtain ⟨G, dec, srg, O, independent⟩ := h1 B hb size
  letI := dec
  obtain ⟨L, lines, each, through, join, project⟩ := h2 _ G srg ⟨O, independent⟩
  apply h3 _ G L srg.card lines each through join project
  exact ⟨O, meetsEachLine L lines (fun l hl => (each l hl).2) through O independent⟩

end OMA.R_mo_191526_R2
