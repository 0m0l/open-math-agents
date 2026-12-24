import OMAReductions.R_oeis_a121571_R1_H3_R1

/-! The same fixed-cardinality word supplies both residue-class counts in each pair. The small-prime choice shifts the second count by two. Credit: @Oceanswave. -/

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1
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

private theorem pair_sum (f : ℕ → ℕ) :
    (∑ r∈range 240, if (68≤r ∧ r≤80) ∨ (213≤r ∧ r≤225) then f r else 0)=
    ∑ i∈range 13, (f (68+i)+f (213+i)) := by
  rw [sum_add_distrib,←band f 68 13 (by decide),←band f 213 13 (by decide),←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  split_ifs <;> omega

def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912

def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102

def H3 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864

def H4 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872

private theorem glue (f : ℕ → ℕ)
    (a : (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912)
    (b : (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102)
    (c : (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864)
    (d : (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872) :
    (∑ i∈range 13,(f (68+i)+f (213+i)))=12160353750 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd] at *
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1.H2 := by
  intro a b c d
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  change (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912 at a
  change (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102 at b
  change (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864 at c
  change (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872 at d
  change (∑ r∈range 240, if (68≤r ∧ r≤80) ∨ (213≤r ∧ r≤225) then f r else 0)=12160353750
  exact (pair_sum f).trans (glue f a b c d)
end OMA.R_oeis_a121571_R1_H3_R1_H2_R1
