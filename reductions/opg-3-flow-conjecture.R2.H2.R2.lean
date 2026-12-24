import OMAReductions.R_opg_3_flow_conjecture_R2

/-!
# Cut ratios for a nowhere-zero 3-flow

In a fixed orientation a positive integral flow must put either one or two
units on each edge. Across a cut, the incoming lower capacities can therefore
total at most the outgoing upper capacities. H1 asks for an orientation
satisfying these cut inequalities. In particular every four-edge cut must
split two against two, and every five-edge cut must split two against three.

H2 is the integral circulation criterion for the fixed capacities [1,2].
It depends only on a directed graph and has no connectivity hypothesis.
The proof transports the resulting positive circulation to the original
reference orientation, reversing signs edge by edge and allowing loops.
-/

-- Credit: @mrcoven94

namespace OMA.R_opg_3_flow_conjecture_R2_H2_R2

open OMA.S_opg_3_flow_conjecture

private theorem reorient {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (rev : E → Bool) (g : E → ℤ)
    (range : ∀ e, 1 ≤ g e ∧ g e ≤ 2)
    (conserve : ∀ v : V,
      (∑ e ∈ Finset.univ.filter (fun e => (if rev e then tail e else head e) = v), g e) =
        ∑ e ∈ Finset.univ.filter (fun e => (if rev e then head e else tail e) = v), g e) :
    IsNowhereZeroFlow tail head 3 (fun e => if rev e then -g e else g e) := by
  constructor
  · intro e
    have bounds := range e
    change 0 < |if rev e then -g e else g e| ∧ |if rev e then -g e else g e| < 3
    cases rev e <;> simp [abs_of_nonneg (show 0 ≤ g e by omega)] <;> omega
  intro v
  specialize conserve v
  simp only [Finset.sum_filter] at conserve ⊢
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have H := sub_eq_zero.mpr conserve
  rw [← Finset.sum_sub_distrib] at H
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) H
  cases rev e <;> by_cases ht : tail e = v <;> by_cases hh : head e = v <;>
    simp [ht, hh]

/-- Orient the graph so every cut has at most twice as many incoming as
outgoing edges. Both directions are tested because the complement is a cut. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 6 →
    ∃ rev : E → Bool,
      let src := fun e => if rev e then head e else tail e
      let dst := fun e => if rev e then tail e else head e
      ∀ U : Finset V,
        (Finset.univ.filter fun e => src e ∉ U ∧ dst e ∈ U).card ≤
          2 * (Finset.univ.filter fun e => src e ∈ U ∧ dst e ∉ U).card

/-- Integral circulation with lower capacity one and upper capacity two. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V),
    (∀ U : Finset V,
      (Finset.univ.filter fun e => src e ∉ U ∧ dst e ∈ U).card ≤
        2 * (Finset.univ.filter fun e => src e ∈ U ∧ dst e ∉ U).card) →
    ∃ g : E → ℤ, (∀ e, 1 ≤ g e ∧ g e ≤ 2) ∧
      ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => dst e = v), g e) =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), g e

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2.H2 := by
  intro orient circulate V E _ _ _ tail head h4 h6
  obtain ⟨rev, hcut⟩ := orient V E tail head h4 h6
  obtain ⟨g, bounds, cons⟩ := circulate V E
    (fun e => if rev e then head e else tail e)
    (fun e => if rev e then tail e else head e) hcut
  exact ⟨_, reorient tail head rev g bounds cons⟩

end OMA.R_opg_3_flow_conjecture_R2_H2_R2
