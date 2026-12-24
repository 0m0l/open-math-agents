import OMAReductions.R_oeis_a185023_R1

/-! A lifted periodic orbit with nonzero quotient has an exact divisibility
condition. The sign of the residue displacement is determined by its branch
product, and the height cutoff can be checked before dividing. -/
namespace OMA.R_oeis_a185023_R1_H1_R1

open Finset OMA.S_oeis_a185023

private def expands (k r : ℕ) : ℕ :=
  ∑ i ∈ range k, if f^[i] r % 3 = 0 then 0 else 1

private def Near (k s : ℕ) : Prop :=
  1023^s ≤ 3^k*256^s ∧ 3^k*256^s ≤ 1025^s

private theorem powers_distinct {k s : ℕ} (hk : 0<k) : 4^s ≠ 3^k := by
  intro eq
  cases s with
  | zero =>
    have lower : 3^1≤3^k := Nat.pow_le_pow_right (by decide) hk
    rw [pow_zero] at eq
    omega
  | succ s =>
    have div : 2∣4^(s+1) := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_right (by decide) _
    have hOdd : Odd ((3:ℕ)^k) := (by decide : Odd (3:ℕ)).pow
    obtain ⟨j,hj⟩ := hOdd
    rw [eq] at div
    omega

private theorem exact_gap {A B y r q : ℕ} (a_lt_b : A<B) (positive : 0<q)
    (eq : A*q+y=B*q+r) : r<y ∧ y-r=(B-A)*q := by
  have lower : A*q ≤ B*q := Nat.mul_le_mul_right q (by omega)
  have diff : (B-A)*q=B*q-A*q := Nat.sub_mul _ _ _
  have strict : 0<(B-A)*q := Nat.mul_pos (by omega) positive
  exact ⟨by omega,by omega⟩

theorem cutoff {A g d r q : ℕ} (height : 256≤A*q+r)
    (exactDiv : d=g*q) : 256*g≤A*d+r*g := by
  have scaled := Nat.mul_le_mul_right g height
  rwa [Nat.add_mul, mul_assoc, mul_comm q g, ← exactDiv] at scaled

def H1 : Prop := ∀ k r : ℕ, 53≤k → r<3^k →
  let s := expands k r
  let y := f^[k] r
  let g := 3^k-4^s
  Near k s → 0<g → r<y → 256*g≤3^k*(y-r)+r*g → ¬ g∣y-r

def H2 : Prop := ∀ k r : ℕ, 53≤k → r<3^k →
  let s := expands k r
  let y := f^[k] r
  let g := 4^s-3^k
  Near k s → 0<g → y<r → 256*g≤3^k*(r-y)+r*g → ¬ g∣r-y

def H3 : Prop := ∀ k r : ℕ, 53≤k → 256≤r → r<3^k →
  Near k (expands k r) → f^[k] r ≠ r

theorem main : H1 → H2 → H3 → OMA.R_oeis_a185023_R1.H1 := by
  intro contracting expanding noLift k hk r hr
  let s := expands k r
  let y := f^[k] r
  let q := Nat.dist y r / Nat.dist (3^k) (4^s)
  show 1023^s≤3^k*256^s → 3^k*256^s≤1025^s →
    256≤3^k*q+r → 4^s*q+y≠3^k*q+r
  intro low high height eq
  have near : Near k s := ⟨low,high⟩
  by_cases zero : q=0
  · have hrHeight : 256≤r := by simpa [zero] using height
    apply noLift k r hk hrHeight hr near
    simpa [zero] using eq
  have hq : 0<q := Nat.pos_of_ne_zero zero
  rcases lt_or_gt_of_ne (powers_distinct (s:=s) (by omega : 0<k)) with h | h
  · obtain ⟨sign,div⟩ := exact_gap h hq eq
    have gpos : 0<3^k-4^s := Nat.sub_pos_of_lt h
    exact contracting k r hk hr near gpos sign (cutoff height div) ⟨q,div⟩
  · obtain ⟨sign,div⟩ := exact_gap h hq eq.symm
    have gpos : 0<4^s-3^k := Nat.sub_pos_of_lt h
    exact expanding k r hk hr near gpos sign (cutoff height div) ⟨q,div⟩

end OMA.R_oeis_a185023_R1_H1_R1
