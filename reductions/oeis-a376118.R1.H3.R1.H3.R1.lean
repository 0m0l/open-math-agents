import OMAReductions.R_oeis_a376118_R1_H3_R1

/-! Partition the 21-digit exclusion by palette size. The three-symbol part
is divided into balanced classes using equality of the first five digits. -/
namespace OMA.R_oeis_a376118_R1_H3_R1_H3_R1

open OMA.S_oeis_a376118

def H1 : Prop := ∀ p : Nat, IsTerm p → (Nat.digits 10 p).length = 21 →
  (Nat.digits 10 p).toFinset.card = 3 →
  let w := Nat.digits 10 p
  let a := w.getD 0 0
  let b := w.getD 1 0
  let c := w.getD 2 0
  let d := w.getD 3 0
  let e := w.getD 4 0
  (if (a=b ∧ b=c) ∨ (a≠b ∧ a≠c ∧ b≠c) then 0
  else if a=b ∨ (a=c ∧ ((d≠a ∧ d≠b) ∨ (d=a ∧ e≠a ∧ e≠b))) then 1
  else 2) = 0 → False

def H2 : Prop := ∀ p : Nat, IsTerm p → (Nat.digits 10 p).length = 21 →
  (Nat.digits 10 p).toFinset.card = 3 →
  let w := Nat.digits 10 p
  let a := w.getD 0 0
  let b := w.getD 1 0
  let c := w.getD 2 0
  let d := w.getD 3 0
  let e := w.getD 4 0
  (if (a=b ∧ b=c) ∨ (a≠b ∧ a≠c ∧ b≠c) then 0
  else if a=b ∨ (a=c ∧ ((d≠a ∧ d≠b) ∨ (d=a ∧ e≠a ∧ e≠b))) then 1
  else 2) = 1 → False

def H3 : Prop := ∀ p : Nat, IsTerm p → (Nat.digits 10 p).length = 21 →
  (Nat.digits 10 p).toFinset.card = 3 →
  let w := Nat.digits 10 p
  let a := w.getD 0 0
  let b := w.getD 1 0
  let c := w.getD 2 0
  let d := w.getD 3 0
  let e := w.getD 4 0
  (if (a=b ∧ b=c) ∨ (a≠b ∧ a≠c ∧ b≠c) then 0
  else if a=b ∨ (a=c ∧ ((d≠a ∧ d≠b) ∨ (d=a ∧ e≠a ∧ e≠b))) then 1
  else 2) = 2 → False

def H4 : Prop := ∀ p : Nat, IsTerm p → (Nat.digits 10 p).length = 21 →
  4 ≤ (Nat.digits 10 p).toFinset.card → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a376118_R1_H3_R1.H3 := by
  intro first second third wider p hp hn
  by_contra! h
  by_cases hw : 4 ≤ (Nat.digits 10 p).toFinset.card
  · exact wider p hp hn hw
  have h3 : (Nat.digits 10 p).toFinset.card = 3 := by omega
  let w := Nat.digits 10 p
  let B : Nat :=
    let a := w.getD 0 0
    let b := w.getD 1 0
    let c := w.getD 2 0
    let d := w.getD 3 0
    let e := w.getD 4 0
    if (a=b ∧ b=c) ∨ (a≠b ∧ a≠c ∧ b≠c) then 0
    else if a=b ∨ (a=c ∧ ((d≠a ∧ d≠b) ∨ (d=a ∧ e≠a ∧ e≠b))) then 1
    else 2
  by_cases h0 : B = 0
  · exact first p hp hn h3 h0
  by_cases h1 : B = 1
  · exact second p hp hn h3 h1
  have hb : B < 3 := by
    dsimp only [B]
    split
    · decide
    · split <;> decide
  exact third p hp hn h3 (show B = 2 by omega)

end OMA.R_oeis_a376118_R1_H3_R1_H3_R1
