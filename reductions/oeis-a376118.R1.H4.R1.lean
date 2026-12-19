import OMAReductions.R_oeis_a376118_R1

/-! The last displayed cumulative count has two disjoint pieces at length 23.
The two-symbol census and the larger-pattern census can be verified separately.
-/

namespace OMA.R_oeis_a376118_R1_H4_R1
open OMA.S_oeis_a376118

/-- The preceding cumulative count. -/
def H1 : Prop := Set.ncard {p : ℕ | IsTerm p ∧ p < 100^11} = 416

/-- The new singleton count for the one- and two-symbol patterns. -/
def H2 : Prop := Set.ncard {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧
  (Nat.digits 10 p).toFinset.card ≤ 2} = 674

/-- The count for the remaining length-23 patterns. -/
def H3 : Prop := Set.ncard {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧
  3 ≤ (Nat.digits 10 p).toFinset.card} = 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376118_R1.H4 := by
  intro old few many
  change Set.ncard {p : ℕ | IsTerm p ∧ p < 100^12} = 1093
  let a : Set ℕ := {p | IsTerm p ∧ p < 100^11}
  let b : Set ℕ := {p | IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧
    (Nat.digits 10 p).toFinset.card ≤ 2}
  let c : Set ℕ := {p | IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧
    3 ≤ (Nat.digits 10 p).toFinset.card}
  have lenBound (p : ℕ) (h : p < 100^12) : (Nat.digits 10 p).length ≤ 24 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by simpa using h)
  have oldBound (p : ℕ) (h : p < 100^11) : (Nat.digits 10 p).length ≤ 22 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by simpa using h)
  have newBound (p : ℕ) (h : (Nat.digits 10 p).length = 23) : p < 100^12 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp (by omega : (Nat.digits 10 p).length ≤ 24)
  have split : {p : ℕ | IsTerm p ∧ p < 100^12} = a ∪ (b ∪ c) := by
    ext p
    change (IsTerm p ∧ p < 100^12) ↔ (IsTerm p ∧ p < 100^11) ∨
      (IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧ (Nat.digits 10 p).toFinset.card ≤ 2) ∨
      (IsTerm p ∧ (Nat.digits 10 p).length = 23 ∧ 3 ≤ (Nat.digits 10 p).toFinset.card)
    constructor
    · rintro ⟨ht,hb⟩
      by_cases small : p < 100^11
      · exact Or.inl ⟨ht,small⟩
      have upper := lenBound p hb
      have lower : 22 < (Nat.digits 10 p).length := by
        by_contra! h
        exact small ((Nat.digits_length_le_iff (by decide : 1 < 10) p).mp h)
      rcases Nat.even_or_odd (Nat.digits 10 p).length with ev | od
      · have d := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq ht.2.1) ev
        have h11 : p = 11 := by
          rcases ht.1.eq_one_or_self_of_dvd 11 d with h | h <;> omega
        subst p
        norm_num at small
      · obtain ⟨k,hk⟩ := od
        have len : (Nat.digits 10 p).length = 23 := by omega
        by_cases few : (Nat.digits 10 p).toFinset.card ≤ 2
        · exact Or.inr (Or.inl ⟨ht,len,few⟩)
        · exact Or.inr (Or.inr ⟨ht,len,by omega⟩)
    · rintro (⟨ht,ho⟩ | ⟨ht,hl,_⟩ | ⟨ht,hl,_⟩)
      · exact ⟨ht,ho.trans (by decide)⟩
      · exact ⟨ht,newBound p hl⟩
      · exact ⟨ht,newBound p hl⟩
  have disj₁ : Disjoint a (b ∪ c) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have h₁ := oldBound p hp.2
    have h₂ : (Nat.digits 10 p).length = 23 := hq.elim (fun h => h.2.1) (fun h => h.2.1)
    omega
  have disj₂ : Disjoint b c := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have h₁ := hp.2.2
    have h₂ := hq.2.2
    omega
  have fa : a.Finite := (Set.finite_lt_nat _).subset (fun _ hp => hp.2)
  have fb : b.Finite := (Set.finite_lt_nat _).subset (fun p hp => newBound p hp.2.1)
  have fc : c.Finite := (Set.finite_lt_nat _).subset (fun p hp => newBound p hp.2.1)
  have ha : a.ncard = 416 := old
  have hb : b.ncard = 674 := few
  have hc : c.ncard = 3 := many
  rw [split, Set.ncard_union_eq disj₁ fa (fb.union fc), Set.ncard_union_eq disj₂ fb fc, ha, hb, hc]

end OMA.R_oeis_a376118_R1_H4_R1
