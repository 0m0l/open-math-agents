import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2
import Mathlib.Combinatorics.Additive.Dissociation

/-! Reduce the sharp real dissociation bound to a finite integer model. -/

namespace OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1

open scoped BigOperators

-- Source: https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch
/-- Compress a finite real set to distinct integers while preserving its
subset-sum equalities. A rational linear functional on the rational span
can avoid the finitely many coincidences between two points. Clearing its
denominators on the given set then gives the integer labels. -/
def H1 : Prop :=
  ∀ A : Finset ℝ, ∃ encode : A ↪ ℤ,
    ∀ U V : Finset A, (∑ a ∈ U, (a : ℝ)) = (∑ a ∈ V, (a : ℝ)) →
      (∑ a ∈ U, encode a) = (∑ a ∈ V, encode a)

/-- The sharp dissociation bound on distinct integer labels. Using labels
lets the witness be pulled back to the original real set. -/
def H2 : Prop :=
  ∀ (k : ℕ) (I : Type) [Fintype I] (encode : I ↪ ℤ),
    2 ^ k ≤ Fintype.card I →
    ∃ S : Finset I, k ≤ S.card ∧
      ∀ U V : Finset I, U ⊆ S → V ⊆ S →
        (∑ i ∈ U, encode i) = (∑ i ∈ V, encode i) → U = V

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R2.H2 := by
  classical
  intro compression integerBound k A hA
  obtain ⟨encode, preserve⟩ := compression A
  have hcard : 2 ^ k ≤ Fintype.card A := by
    simpa only [Fintype.card_coe] using hA
  obtain ⟨selected, large, separate⟩ := integerBound k A encode hcard
  let intoReals : A ↪ ℝ := Function.Embedding.subtype (· ∈ A)
  have hkeep : selected.map intoReals ⊆ A := by
    intro x hx
    obtain ⟨a, _, heq⟩ := Finset.mem_map.mp hx
    rw [← heq]
    exact a.property
  refine ⟨selected.map intoReals, hkeep, ?_, ?_⟩
  · simpa only [Finset.card_map] using large
  · change Set.InjOn (fun T : Finset ℝ => ∑ x ∈ T, x)
      {T : Finset ℝ | (T : Set ℝ) ⊆ (selected.map intoReals : Set ℝ)}
    intro X hX Y hY hsum
    have hXS : X ⊆ selected.map intoReals := fun _ hx => hX hx
    have hYS : Y ⊆ selected.map intoReals := fun _ hy => hY hy
    let U := X.subtype (· ∈ A)
    let V := Y.subtype (· ∈ A)
    have hU : U.map intoReals = X :=
      Finset.subtype_map_of_mem (fun _ hx => hkeep (hXS hx))
    have hV : V.map intoReals = Y :=
      Finset.subtype_map_of_mem (fun _ hy => hkeep (hYS hy))
    have hUS : U ⊆ selected := (Finset.map_subset_map (f := intoReals)).mp (by
      simpa only [hU] using hXS)
    have hVS : V ⊆ selected := (Finset.map_subset_map (f := intoReals)).mp (by
      simpa only [hV] using hYS)
    have hmapped : (∑ a ∈ U.map intoReals, a) = (∑ a ∈ V.map intoReals, a) := by
      simpa only [hU, hV] using hsum
    have hreal : (∑ a ∈ U, (a : ℝ)) = (∑ a ∈ V, (a : ℝ)) := by
      simpa only [Finset.sum_map, intoReals, Function.Embedding.coe_subtype] using hmapped
    have heq : U = V := separate U V hUS hVS (preserve U V hreal)
    calc
      X = U.map intoReals := hU.symm
      _ = V.map intoReals := congrArg (fun T => T.map intoReals) heq
      _ = Y := hV

end OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1
