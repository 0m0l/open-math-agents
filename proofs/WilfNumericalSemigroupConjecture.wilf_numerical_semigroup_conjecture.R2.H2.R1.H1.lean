import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2_H2_R1
import Mathlib

/-!
# Disjoint remainders for one generator
Credit: @circinus-tm
For r < g, the position r is recovered modulo g. Along one column
subtracting a different number of copies gives a different remainder.
-/
open Finset
namespace WilfColumn

/-- All occurrences of a single generator g counted at offsets r<g
have distinct remainders below the cut, even across different rows. -/
theorem one_column (S : AddSubmonoid ℕ) (g c : ℕ) (hg : 0 < g) (gs : g ∈ S)
    (x : ℕ → ℕ) (fit : ∀ r < g, x r * g ≤ c+r ∧ c+r-x r*g ∈ S) :
    (∑ r ∈ range g, x r) ≤ (open scoped Classical in ((range c).filter fun z => z ∈ S).card) := by
  classical
  let A := (range g).sigma fun r => range (x r)
  let f (z : Σ _ : ℕ, ℕ) := c + z.1 - (z.2+1)*g
  have data (z : Σ _ : ℕ, ℕ) (hz : z ∈ A) :
      z.1 < g ∧ f z + (z.2+1)*g = c + z.1 ∧ f z < c ∧ f z ∈ S := by
    rcases z with ⟨r,j⟩
    obtain ⟨hr,hj⟩ := mem_sigma.mp hz
    change r ∈ range g at hr
    change j ∈ range (x r) at hj
    have rlt := mem_range.mp hr
    have jlt := mem_range.mp hj
    obtain ⟨lim,hs⟩ := fit r rlt
    have le := Nat.mul_le_mul_right g (show j+1 ≤ x r from jlt)
    have inc : g ≤ (j+1)*g := Nat.le_mul_of_pos_left g (by omega)
    change r<g ∧ c+r-(j+1)*g+(j+1)*g=c+r ∧ c+r-(j+1)*g<c ∧ c+r-(j+1)*g∈S
    refine ⟨rlt,by omega,by omega,?_⟩
    have m : (x r-(j+1))*g ∈ S := S.nsmul_mem gs _
    rw [Nat.sub_mul] at m
    rw [show c+r-(j+1)*g = c+r-x r*g + (x r*g-(j+1)*g) by omega]
    exact S.add_mem hs m
  have maps : Set.MapsTo f (↑A) ↑((range c).filter (fun z => z ∈ S)) := by
    intro z hz
    obtain ⟨_,_,lt,mem⟩ := data z hz
    exact mem_filter.mpr ⟨mem_range.mpr lt,mem⟩
  have inj : Set.InjOn f (↑A) := by
    rintro ⟨r,j⟩ hz ⟨s,k⟩ hw eq
    obtain ⟨hr,er,_⟩ := data _ hz
    obtain ⟨hs,es,_⟩ := data _ hw
    change r<g at hr
    change s<g at hs
    change f ⟨r,j⟩+(j+1)*g=c+r at er
    change f ⟨s,k⟩+(k+1)*g=c+s at es
    rw [eq] at er
    have h : c+r ≡ c+s [MOD g] := by
      unfold Nat.ModEq
      rw [← er,← es,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
    have rs := (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h).eq_of_lt_of_lt hr hs
    subst s
    have jk : j+1=k+1 := Nat.eq_of_mul_eq_mul_right hg (by omega)
    rw [show j=k by omega]
  have h := Finset.card_le_card_of_injOn f maps inj
  simpa only [A,card_sigma,card_range] using h

end WilfColumn

theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2_H2_R1.H1 := by
  intro S g c hg gs x fit
  exact WilfColumn.one_column S g c hg gs x fit
