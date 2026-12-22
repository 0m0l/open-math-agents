import OMAReductions.R_oeis_a376118_R1

/-!
Separate the extension from the census below 10²⁰. The new odd length is 21,
since the only even-length palindromic prime is 11. Certifying the count with
at most two distinct digits does not require checking the other patterns.
-/

namespace OMA.R_oeis_a376118_R1_H3_R1
open OMA.S_oeis_a376118

/-- The preceding cumulative count. -/
def H1 : Prop := Set.ncard {p : ℕ | IsTerm p ∧ p < 100^10} = 249

/-- The new singleton count for the one- and two-symbol patterns. -/
def H2 : Prop := Set.ncard {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 21 ∧
  (Nat.digits 10 p).toFinset.card ≤ 2} = 167

/-- No 21-digit term lies outside the counted patterns. -/
def H3 : Prop := ∀ p : ℕ, IsTerm p → (Nat.digits 10 p).length = 21 →
  (Nat.digits 10 p).toFinset.card ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376118_R1.H3 := by
  intro old new noMore
  change Set.ncard {p : ℕ | IsTerm p ∧ p < 100^11} = 416
  let a : Set ℕ := {p | IsTerm p ∧ p < 100^10}
  let b : Set ℕ := {p | IsTerm p ∧ (Nat.digits 10 p).length = 21 ∧
    (Nat.digits 10 p).toFinset.card ≤ 2}
  have lenBound (p : ℕ) (h : p < 100^11) : (Nat.digits 10 p).length ≤ 22 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by simpa using h)
  have oldBound (p : ℕ) (h : p < 100^10) : (Nat.digits 10 p).length ≤ 20 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by simpa using h)
  have newBound (p : ℕ) (h : (Nat.digits 10 p).length = 21) : p < 100^11 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp (by omega : (Nat.digits 10 p).length ≤ 22)
  have split : {p : ℕ | IsTerm p ∧ p < 100^11} = a ∪ b := by
    ext p
    change (IsTerm p ∧ p < 100^11) ↔ (IsTerm p ∧ p < 100^10) ∨
      (IsTerm p ∧ (Nat.digits 10 p).length = 21 ∧ (Nat.digits 10 p).toFinset.card ≤ 2)
    constructor
    · rintro ⟨ht,hb⟩
      by_cases small : p < 100^10
      · exact Or.inl ⟨ht,small⟩
      have upper := lenBound p hb
      have lower : 20 < (Nat.digits 10 p).length := by
        by_contra! h
        exact small ((Nat.digits_length_le_iff (by decide : 1 < 10) p).mp h)
      rcases Nat.even_or_odd (Nat.digits 10 p).length with ev | od
      · have d := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq ht.2.1) ev
        have h11 : p = 11 := by
          rcases ht.1.eq_one_or_self_of_dvd 11 d with h | h <;> omega
        subst p
        norm_num at small
      · obtain ⟨k,hk⟩ := od
        have len : (Nat.digits 10 p).length = 21 := by omega
        exact Or.inr ⟨ht,len,noMore p ht len⟩
    · rintro (⟨ht,ho⟩ | ⟨ht,hl,_⟩)
      · exact ⟨ht,ho.trans (by decide)⟩
      · exact ⟨ht,newBound p hl⟩
  have disj : Disjoint a b := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have h₁ := oldBound p hp.2
    have h₂ := hq.2.1
    omega
  have fa : a.Finite := (Set.finite_lt_nat _).subset (fun _ hp => hp.2)
  have fb : b.Finite := (Set.finite_lt_nat _).subset (fun p hp => newBound p hp.2.1)
  have ha : a.ncard = 249 := old
  have hb : b.ncard = 167 := new
  rw [split, Set.ncard_union_eq disj fa fb, ha, hb]

end OMA.R_oeis_a376118_R1_H3_R1
