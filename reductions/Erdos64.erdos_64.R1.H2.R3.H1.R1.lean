import OMAReductions.R_Erdos64_erdos_64_R1_H2_R3
import Mathlib

-- Reduction Erdos64.erdos_64.R1.H2.R3.H1.R1 of step Erdos64.erdos_64.R1.H2.R3.H1
-- Credit: @edjez

/-! Minimal-counterexample form of the cubic square-free case.

The step asks for a cycle of length a power of two in every cubic graph without 4-cycles.
Earlier splits of the cubic case state their hypotheses for all graphs of a class and drop the
induction hypothesis that the parent argument has at hand. Here both hypotheses keep it: the
graph may be assumed connected, and every cubic graph on fewer vertices, with or without
4-cycles, may be assumed to have a cycle of length a power of two. The split is on whether a
triangle exists. So H1 says that a smallest cubic counterexample has no triangle, and H2 says
that no triangle-free smallest cubic counterexample exists. Each follows from the step, and each
is implied by the corresponding statement without the minimality assumption.

In main, strong induction on the number of vertices gives the assumption on smaller graphs.
A smaller cubic graph with a 4-cycle has its 4-cycle; one without is covered by the induction
hypothesis. If the graph is disconnected, the vertices reachable from one vertex induce a
smaller cubic graph, whose cycle maps into the graph. -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R3_H1_R1

open SimpleGraph

/-- A smallest cubic counterexample has no triangle: connected, cubic, without 4-cycles, with a
triangle, and every smaller cubic graph has a cycle of length a power of two. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj],
      Nonempty W → (∀ w, K.degree w = 3) → Fintype.card W < Fintype.card V →
      ∃ (k : ℕ) (w : W) (c : K.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The triangle-free case under the same minimality assumption. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj],
      Nonempty W → (∀ w, K.degree w = 3) → Fintype.card W < Fintype.card V →
      ∃ (k : ℕ) (w : W) (c : K.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Every nonempty cubic graph has a cycle of length a power of two, by strong induction on
the number of vertices. -/
theorem solve (tri : H1) (free : H2) (n : ℕ) :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V = n → Nonempty V → (∀ v, G.degree v = 3) →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V G finite dec order nonempty cubic
    classical
    have smaller : ∀ (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj],
        Nonempty W → (∀ w, K.degree w = 3) → Fintype.card W < Fintype.card V →
        ∃ (k : ℕ) (w : W) (c : K.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      intro W K _ _ hW hK lt
      exact ih _ (order ▸ lt) W K rfl hW hK
    by_cases noC4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y
    swap
    · push Not at noC4
      obtain ⟨a, x, b, y, hax, hxb, hby, hya, hab, hxy⟩ := noC4
      obtain ⟨v, c, hc, hl⟩ := (cycleGraph_isContained_iff (by decide : 2 < (4 : ℕ))).mp
        (OMA.R_Erdos64_erdos_64_R1_H2_R3.copy_four G a x b y hax hxb hby hya hab hxy)
      exact ⟨2, v, c, le_rfl, hc, hl⟩
    by_cases conn : G.Connected
    · by_cases t : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
      · exact tri V G conn cubic noC4 smaller t
      · refine free V G conn cubic noC4 smaller ?_
        intro a b c hab hbc hca
        exact t ⟨a, b, c, hab, hbc, hca⟩
    · obtain ⟨v⟩ := nonempty
      let S : Set V := {w | G.Reachable v w}
      have outside : ∃ u, u ∉ S := by
        by_contra all
        push Not at all
        exact conn ((connected_iff_exists_forall_reachable G).2 ⟨v, all⟩)
      obtain ⟨u, hu⟩ := outside
      have hW : Nonempty S := ⟨⟨v, Reachable.refl v⟩⟩
      have hK : ∀ w : S, (G.induce S).degree w = 3 := by
        intro w
        rw [degree_induce_of_neighborSet_subset]
        · exact cubic w.1
        · intro x hx
          exact w.2.trans (Adj.reachable hx)
      have lt : Fintype.card S < Fintype.card V := Fintype.card_subtype_lt hu
      obtain ⟨k, w, c, hk, hc, hl⟩ := smaller S (G.induce S) hW hK lt
      exact ⟨k, w.1, c.map (Embedding.induce S).toHom, hk,
        hc.map Subtype.val_injective, (c.length_map _).trans hl⟩

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R3.H1 := by
  intro tri free V G finite dec nonempty cubic _
  exact solve tri free _ V G rfl nonempty cubic

end OMA.R_Erdos64_erdos_64_R1_H2_R3_H1_R1
