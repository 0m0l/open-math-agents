import OMAReductions.R_oeis_a353075_R1_H2_R1_H1_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A353075. The b-file of Michael De Vlieger motivates the proportions.
Start with neighboring inversions alone. The two relative losses
use different denominators. All counts are on values, not times.
-/
namespace OMA.R_oeis_a353075_R1_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a353075 Finset
open scoped Classical

def H1 : Prop :=
  let D := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l
  ∀ B : ℕ, ∃ N ≥ B, 4*N < 25*((range N).filter D).card

def H2 : Prop :=
  let D := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l
  let O := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧
      (l.getD 0 0 % 2 ≠ 0 ∨ l.getD 1 0 % 2 ≠ 0)
  ∃ B : ℕ, ∀ N ≥ B, 5*((range N).filter O).card ≤ 2*((range N).filter D).card

def H3 : Prop :=
  let E := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧
      l.getD 0 0 % 2 = 0 ∧ l.getD 1 0 % 2 = 0
  let T := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧
      l.getD 0 0 % 2 = 0 ∧ l.getD 1 0 % 2 = 0 ∧ x+4 ∈ l
  ∃ B : ℕ, ∀ N ≥ B, 12*((range N).filter T).card ≤ 7*((range N).filter E).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a353075_R1_H2_R1_H1_R1.H1 := by
  intro inv odd triple B
  let D := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l
  let O := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧
      (l.getD 0 0 % 2 ≠ 0 ∨ l.getD 1 0 % 2 ≠ 0)
  let E := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧
      l.getD 0 0 % 2 = 0 ∧ l.getD 1 0 % 2 = 0
  let T := fun x : ℕ => ∃ k : ℕ, let l := terms k
    OMA.S_oeis_a353075.next l = x ∧ x % 2 = 0 ∧ x+2 ∈ l ∧
      l.getD 0 0 % 2 = 0 ∧ l.getD 1 0 % 2 = 0 ∧ x+4 ∈ l
  obtain ⟨a,ha⟩ := odd
  obtain ⟨b,hb⟩ := triple
  obtain ⟨N,hn,hi⟩ := inv (max B (max a b))
  let R := range N
  have cover : R.filter D ⊆ R.filter O ∪ R.filter E := by
    intro x hx
    obtain ⟨u,k,hk,e,w⟩ := mem_filter.mp hx
    by_cases h : (terms k).getD 0 0 % 2 ≠ 0 ∨ (terms k).getD 1 0 % 2 ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨u,k,hk,e,w,h⟩)
    push Not at h
    exact mem_union_right _ (mem_filter.mpr ⟨u,k,hk,e,w,h⟩)
  have sub : R.filter T ⊆ R.filter E := by
    intro x hx
    obtain ⟨u,k,hk,e,w,g,h,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨u,k,hk,e,w,g,h⟩
  refine ⟨N,by omega,R.filter E \ R.filter T,
    (sdiff_subset.trans (filter_subset _ _)),?_,?_⟩
  · intro x hx
    obtain ⟨he,no⟩ := mem_sdiff.mp hx
    obtain ⟨u,k,hk,e,w,g,h⟩ := mem_filter.mp he
    exact ⟨k,g,h,hk,e,w,fun bad => no (mem_filter.mpr ⟨u,k,hk,e,w,g,h,bad⟩)⟩
  have v := (card_le_card cover).trans (card_union_le _ _)
  have z := card_sdiff_add_card_eq_card sub
  have q : 5*(R.filter O).card ≤ 2*(R.filter D).card := ha N (by omega)
  have t : 12*(R.filter T).card ≤ 7*(R.filter E).card := hb N (by omega)
  change 4*N < 25*(R.filter D).card at hi
  omega

end OMA.R_oeis_a353075_R1_H2_R1_H1_R1_H1_R1
