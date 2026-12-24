import OMAStatements.S_arxiv_2512_17451
import Mathlib

namespace OMA.R_arxiv_2512_17451_R2
open Finset OMA.S_arxiv_2512_17451
open scoped ENNReal NNReal Classical

/-- Component counts for an intersection on the smaller interval
and a union on the larger one. -/
def H1 : Prop :=
  ∀ (V W : Finset ℤ), V ⊆ W →
    ∀ s t : Finset (ℤ × ℤ), s ⊆ edgeUniverse V →
    Nat.card (finiteGraph V s).ConnectedComponent +
      Nat.card (finiteGraph W t).ConnectedComponent ≤
    Nat.card (finiteGraph V (s ∩ t)).ConnectedComponent +
      Nat.card (finiteGraph W (s ∪ t)).ConnectedComponent

/-- Finite Holley comparison across the two free boxes. -/
def H2 : Prop :=
  ∀ (β : ℝ≥0) (v : ℤ) (R n : ℕ),
    (∀ s t : Finset (ℤ × ℤ), s ⊆ edgeUniverse (box false n) →
      Nat.card (finiteGraph (box false n) s).ConnectedComponent +
        Nat.card (finiteGraph (box true n) t).ConnectedComponent ≤
      Nat.card (finiteGraph (box false n) (s ∩ t)).ConnectedComponent +
        Nat.card (finiteGraph (box true n) (s ∪ t)).ConnectedComponent) →
    escapeProbability false β v R n ≤ escapeProbability true β v R n

/-- A fixed finite set of starting sites and arbitrarily distant
two-point connections suffice for the half-line. -/
def H3 : Prop :=
  ∀ β : ℝ≥0, (∃ (A : Finset ℤ) (c : ℝ≥0∞), 0 < c ∧
      ∀ R : ℕ, ∃ n : ℕ, ∃ x ∈ A, ∃ y : ℤ, R < (y-x).natAbs ∧
        let V := box false n
        let E := (edgeUniverse V).powerset
        c ≤ ENNReal.ofReal
          ((∑ s ∈ E.filter (fun s => ∃ a b : {u : ℤ // u ∈ V},
            a.val = x ∧ b.val = y ∧ (finiteGraph V s).Reachable a b), weight β V s) /
            ∑ s ∈ E, weight β V s)) → ¬ NoPercolation false β

/-- Finite free endpoint-block consequence of strict surplus. -/
def H4 : Prop :=
  ∀ α β : ℝ≥0, α < β → ¬ NoPercolation true α →
    ∃ (A : Finset ℤ) (c : ℝ≥0∞), 0 < c ∧
      ∀ R : ℕ, ∃ n : ℕ, ∃ x ∈ A, ∃ y : ℤ, R < (y-x).natAbs ∧
        let V := box false n
        let E := (edgeUniverse V).powerset
        c ≤ ENNReal.ofReal
          ((∑ s ∈ E.filter (fun s => ∃ a b : {u : ℤ // u ∈ V},
            a.val = x ∧ b.val = y ∧ (finiteGraph V s).Reachable a b), weight β V s) /
            ∑ s ∈ E, weight β V s)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2512_17451.main := by
  intro count compare tail cert
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨β,rfl,half⟩
    by_contra! h
    obtain ⟨t,lo,hi⟩ := exists_between h
    have ne : t ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hi le_top)
    have small : t.toNNReal < β := by
      exact ENNReal.coe_lt_coe.mp (by rw [ENNReal.coe_toNNReal ne]; exact hi)
    have full : ¬ NoPercolation true t.toNNReal := by
      intro hyp
      exact (not_le_of_gt lo) (le_sSup ⟨t.toNNReal,(ENNReal.coe_toNNReal ne).symm,hyp⟩)
    exact tail β (cert _ _ small full) half
  · apply sSup_le
    rintro _ ⟨β,rfl,full⟩
    apply le_sSup
    refine ⟨β,rfl,?_⟩
    intro v
    exact bot_unique (le_trans (iInf_mono fun R => iSup_mono fun n =>
      compare β v R n (count _ _ (by intro x h; simp [OMA.S_arxiv_2512_17451.box] at h ⊢; omega))) (full v).le)

end OMA.R_arxiv_2512_17451_R2
