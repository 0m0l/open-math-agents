import OMAReductions.R_Erdos949_erdos_949_R3
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring

open Set Cardinal Submodule
open scoped Cardinal

namespace Erdos949Cosets

def Blue (S A : Set ℝ) : Prop := A ⊆ Sᶜ ∧ ∀ x ∈ A, ∀ y ∈ A, x+y ∉ S

private lemma maximalBlue (S : Set ℝ) : ∃ A : Set ℝ, Blue S A ∧
    ∀ B, Blue S B → A ⊆ B → B ⊆ A := by
  obtain ⟨A,hA,hmax⟩ := zorn_subset {A : Set ℝ | Blue S A} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, ?_⟩
    · rintro x ⟨B,hB,hx⟩
      exact (hc hB).1 hx
    · rintro x ⟨B,hB,hx⟩ y ⟨D,hD,hy⟩
      obtain ⟨E,hE,hB',hD'⟩ := hchain.directedOn _ hB _ hD
      exact (hc hE).2 _ (hB' hx) _ (hD' hy)
    · exact fun B hB x hx => ⟨B,hB,hx⟩)
  exact ⟨A,hA,hmax⟩

private lemma smallSpan (T : Set ℝ) (h : #T < 𝔠) : #(span ℚ T) < 𝔠 := by
  by_contra! contra
  have hdim : Module.rank ℚ (span ℚ T) = #(span ℚ T) :=
    Module.Free.rank_eq_mk_of_infinite_lt ℚ _ (by simpa using aleph0_lt_continuum.trans_le contra)
  exact (not_lt_of_ge contra) (hdim ▸ (rank_span_le (R := ℚ) T).trans_lt h)

/-- An unconditional necessary condition for a counterexample to the original problem. -/
theorem small_transversal_subspace {S : Set ℝ} (ne : S.Nonempty)
    (free : ∀ s ∈ S, ∀ t ∈ S, s+t ∉ S)
    (failure : ∀ A, Blue S A → #A < 𝔠) :
    ∃ H : Submodule ℚ ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H, x+h ∈ S := by
  obtain ⟨s,hs⟩ := ne
  obtain ⟨A,hA,hmax⟩ := maximalBlue S
  let H := span ℚ (insert s A)
  have hsmall := smallSpan (insert s A)
    (mk_insert_le.trans_lt (add_lt_of_lt aleph0_le_continuum (failure A hA) (by simpa using nat_lt_continuum 1)))
  have hsH : s ∈ H := subset_span (mem_insert ..)
  have haH : A ⊆ H := fun _ hx => subset_span (mem_insert_of_mem s hx)
  refine ⟨H,hsmall,?_⟩
  intro x
  by_contra! hempty
  have double (h : ℝ) (hh : h ∈ H) : (x+h)+(x+h) ∈ S := by
    by_contra hblue
    let y := x+h
    have hy : y ∉ S := hempty h hh
    have hp (a) (ha : a ∈ A) : y+a ∉ S := by
      simpa [y,add_assoc] using hempty (h+a) (H.add_mem hh (haH ha))
    have hyA : y ∈ A := by
      apply hmax (insert y A) ?_ (subset_insert ..) (mem_insert ..)
      constructor
      · exact insert_subset hy hA.1
      · rintro z (rfl|hz) w (rfl|hw)
        · exact hblue
        · exact hp w hw
        · simpa [add_comm] using hp z hz
        · exact hA.2 z hz w hw
    have hxH : x ∈ H := by simpa [y] using H.sub_mem (haH hyA) hh
    exact hempty (s-x) (H.sub_mem hsH hxH) (by simpa using hs)
  have d0 := double 0 H.zero_mem
  have half : s/2 ∈ H := by
    simpa [Rat.smul_def,div_eq_inv_mul] using H.smul_mem (1/2 : ℚ) hsH
  have d1 := double (s/2) half
  have bad := free _ (show x+x ∈ S by simpa using d0) _ hs
  apply bad
  convert d1 using 1; ring

end Erdos949Cosets

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R3.H1 := by
  intro S hne hsum hsmall
  exact Erdos949Cosets.small_transversal_subspace hne hsum
    (fun A hA => hsmall A hA.1 hA.2)
