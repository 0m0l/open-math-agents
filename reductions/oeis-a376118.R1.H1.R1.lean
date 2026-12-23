import OMAReductions.R_oeis_a376118_R1

namespace OMA.R_oeis_a376118_R1_H1_R1
open OMA.S_oeis_a376118

/-- All earlier lengths, including the exceptional even palindrome 11. -/
def H1 : Prop := Set.ncard {p : Nat | IsTerm p ∧ p < 10^16} = 19

/-- The remaining singleton classes using up to three different digits. -/
def H2 : Prop := Set.ncard {p : Nat | IsTerm p ∧ (Nat.digits 10 p).length = 17 ∧
    (Nat.digits 10 p).toFinset.card ≤ 3} = 73

/-- Four different digits at length 17. -/
def H3 : Prop := ∀ p : Nat, IsTerm p → (Nat.digits 10 p).length = 17 →
    (Nat.digits 10 p).toFinset.card ≠ 4

/-- Five or more different digits at length 17. -/
def H4 : Prop := ∀ p : Nat, IsTerm p → (Nat.digits 10 p).length = 17 →
    (Nat.digits 10 p).toFinset.card < 5

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376118_R1.H1 := by
  intro small low four many
  change Set.ncard {p : Nat | IsTerm p ∧ p<100^9}=92
  let a : Set Nat := {p | IsTerm p ∧ p<10^16}
  let b : Set Nat := {p | IsTerm p ∧ (Nat.digits 10 p).length=17 ∧ (Nat.digits 10 p).toFinset.card≤3}
  have eq : {p : Nat | IsTerm p ∧ p<100^9} = a ∪ b := by
    ext p
    change (IsTerm p ∧ p<100^9) ↔ (IsTerm p ∧ p<10^16) ∨
      IsTerm p ∧ (Nat.digits 10 p).length=17 ∧ (Nat.digits 10 p).toFinset.card≤3
    constructor
    · rintro ⟨t,h⟩
      by_cases early : p<10^16
      · exact Or.inl ⟨t,early⟩
      · have hi : (Nat.digits 10 p).length≤18 := (Nat.digits_length_le_iff (by decide : 1<10) p).mpr h
        have lo : ¬(Nat.digits 10 p).length≤16 := fun e => early ((Nat.digits_length_le_iff (by decide : 1<10) p).mp e)
        rcases Nat.even_or_odd (Nat.digits 10 p).length with ev | od
        · have dvd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq t.2.1) ev
          rcases t.1.eq_one_or_self_of_dvd _ dvd with he | he <;> omega
        · obtain ⟨j,hj⟩ := od
          have len : (Nat.digits 10 p).length=17 := by omega
          have h4 := four p t len
          have h5 := many p t len
          exact Or.inr ⟨t,len,by omega⟩
    · rintro (⟨t,h⟩ | ⟨t,len,_⟩)
      · exact ⟨t,lt_trans h (by decide : 10^16<100^9)⟩
      · exact ⟨t,(Nat.digits_length_le_iff (by decide : 1<10) p).mp (show (Nat.digits 10 p).length≤18 by omega)⟩
  have dj : Disjoint a b := by
    apply Set.disjoint_left.mpr
    intro p ha hb
    have short := (Nat.digits_length_le_iff (by decide : 1<10) p).mpr ha.2
    have long := hb.2.1
    omega
  have fa : a.Finite := (Set.finite_lt_nat _).subset (fun _ h => h.2)
  have fb : b.Finite := (Set.finite_lt_nat (10^17)).subset (fun p h =>
    (Nat.digits_length_le_iff (by decide : 1<10) p).mp (le_of_eq h.2.1))
  have c₁ : a.ncard=19 := small
  have c₂ : b.ncard=73 := low
  rw [eq,Set.ncard_union_eq dj fa fb,c₁,c₂]

end OMA.R_oeis_a376118_R1_H1_R1
