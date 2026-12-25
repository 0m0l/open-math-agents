import OMAReductions.R_oeis_a121571_R1_H3_R1

/-! The nine high residues shift the nine low ones by adding the fourth power of five. The upper boundary removes two or three represented quotients. Credit: @Oceanswave. -/

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1
open Finset
open scoped Classical
private theorem band (f : ℕ → ℕ) (l n : ℕ) (bound : l+n≤240) :
    (∑ r∈range 240, if l≤r ∧ r<l+n then f r else 0)=∑ i∈range n,f (l+i) := by
  rw [←sum_filter]
  apply sum_bij (fun r _ => r-l)
  · intro r hr
    have h := (mem_filter.mp hr).2
    exact mem_range.mpr (by omega)
  · intro a ha b hb eq
    have u := (mem_filter.mp ha).2
    have v := (mem_filter.mp hb).2
    omega
  · intro i hi
    have h := mem_range.mp hi
    exact ⟨l+i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
  · intro r hr
    exact congrArg f (by have h := (mem_filter.mp hr).2;omega)

private theorem combined (f : ℕ → ℕ)
    (low : (∑ i∈range 9,f (81+i))=6153620839) (single : f 153=749108)
    (transfer : ∀ i : ℕ, i<9 → f (226+i)=f (81+i)+2) :
    (∑ r∈range 240, if (81≤r ∧ r≤89) ∨ r=153 ∨ (226≤r ∧ r≤234) then f r else 0)=12307990804 := by
  have high : (∑ i∈range 9,f (226+i))=(∑ i∈range 9,f (81+i))+18 := by
    calc
      _ = ∑ i∈range 9,(f (81+i)+2) := sum_congr rfl (fun i hi => transfer i (mem_range.mp hi))
      _ = _ := by simp [sum_add_distrib]
  have split : (∑ r∈range 240, if (81≤r ∧ r≤89) ∨ r=153 ∨ (226≤r ∧ r≤234) then f r else 0)=
      (∑ i∈range 9,f (81+i))+(∑ i∈range 9,f (226+i))+(∑ i∈range 1,f (153+i)) := by
    rw [←band f 81 9 (by decide),←band f 226 9 (by decide),←band f 153 1 (by decide),←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro r _
    split_ifs <;> omega
  rw [split,high,low]
  simp [single]

def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 9,f (81+i))=6153620839

def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 153=749108

def H3 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  ∀ i : ℕ, i<9 → f (226+i)=f (81+i)+2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1.H3 := by
  intro low single transfer
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  exact combined f low single transfer
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1
