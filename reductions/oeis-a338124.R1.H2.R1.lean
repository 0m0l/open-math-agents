import OMAReductions.R_oeis_a338124_R1

-- Reduction oeis-a338124.R1.H2.R1 of step oeis-a338124.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a338124_R1_H2_R1

open Polynomial

/- The grid has mesh 1/120 in turns. P counts isolated grid points.
D records the number of branches above each open cell. The cell factor
counts integer a satisfying n*i < 120*a < n*(i+1).
For the intended decomposition, put x,y,z equal to the three squared
roots. Away from the grid the families, up to permutation, are
x=1 with yz=1, y=-x with z=xy, an equilateral triple, and a reciprocal
primitive sixth-root pair with third coordinate free. Mann's theorem
bounds ratios for an irreducible six-term sum by order dividing 30.
See the classification argument in team note 2402399. -/
def H1 : Prop :=
  let T := fun n : ℕ =>
    let meet (a b : ℕ) : Prop :=
        let x := (12*a+7*n) % (12*n)
        let y := (12*b+11*n) % (12*n)
        (12*a≠5*n ∧ 12*a≠7*n) ∧ (12*b≠5*n ∧ 12*b≠7*n) ∧
          ((0<x ∧ x<y ∧ y<6*n) ∨ (6*n<y ∧ y<x))
    let tripleCount := Nat.card {p : Fin n × Fin n × Fin n //
        let a := p.1.val
        let b := p.2.1.val
        let c := p.2.2.val
        meet a b ∧ meet b c ∧ meet c a ∧ cyclotomic n ℚ ∣
          (X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a))))}
    tripleCount
  ∃ (P : ℕ → ℕ) (D : ℕ → Fin 120 → ℕ), ∀ n : ℕ, 0 < n →
    T n = P (n%120) + ∑ i : Fin 120, D (n%120) i *
      ((n*(i.val+1)-1)/120 - n*i.val/120)

/-- Two samples per residue, including the primes. -/
def H2 : Prop :=
  let T := fun n : ℕ =>
    let meet (a b : ℕ) : Prop :=
        let x := (12*a+7*n) % (12*n)
        let y := (12*b+11*n) % (12*n)
        (12*a≠5*n ∧ 12*a≠7*n) ∧ (12*b≠5*n ∧ 12*b≠7*n) ∧
          ((0<x ∧ x<y ∧ y<6*n) ∨ (6*n<y ∧ y<x))
    let tripleCount := Nat.card {p : Fin n × Fin n × Fin n //
        let a := p.1.val
        let b := p.2.1.val
        let c := p.2.2.val
        meet a b ∧ meet b c ∧ meet c a ∧ cyclotomic n ℚ ∣
          (X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a))))}
    tripleCount
  let L := fun r : ℕ => (match r%12 with
    | 0 => 14 | 2 | 10 => 6 | 4 | 8 => 12 | 6 => 8 | _ => 1 : ℤ)
  let C := fun r : ℕ => (match r%12 with
    | 0 => if r%120=0 then 28 else if r%120=60 then 52 else if r%24=0 then -164 else -140
    | 1 => -1 | 2 | 10 => -8 | 3 => -3 | 4 | 8 => if r%24=4 ∨ r%24=20 then -32 else -56
    | 5 => 7 | 6 => -32 | 7 => -7 | 9 => -9 | _ => 1 : ℤ)
  ∀ n : ℕ, 0 < n → n ≤ 240 →
    4*(T n : ℤ) = L (n%120)*n + C (n%120)

lemma cell_step (n i : ℕ) (hn : 0 < n) :
    ((n+120)*(i+1)-1)/120 - (n+120)*i/120 =
    (n*(i+1)-1)/120 - n*i/120 + 1 := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add n i, Nat.mul_add 120 i,
    Nat.mul_one, Nat.mul_one]
  omega

lemma interpolate (T : ℕ → ℕ) (L C : ℕ → ℤ)
    (P : ℕ → ℕ) (D : ℕ → Fin 120 → ℕ)
    (cells : ∀ n : ℕ, 0 < n →
      T n = P (n%120) + ∑ i : Fin 120, D (n%120) i *
        ((n*(i.val+1)-1)/120 - n*i.val/120))
    (samples : ∀ n : ℕ, 0 < n → n ≤ 240 →
      4*(T n : ℤ) = L (n%120)*n + C (n%120)) :
    ∀ n : ℕ, 0 < n → 4*(T n : ℤ) = L (n%120)*n + C (n%120) := by
  have step (n : ℕ) (hn : 0 < n) :
      T (n+120) = T n + ∑ i : Fin 120, D (n%120) i := by
    rw [cells (n+120) (by omega), cells n hn, Nat.add_mod_right]
    have aux (i : ℕ) := cell_step n i hn
    simp only [aux]
    simp only [Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib,
      Nat.add_assoc]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 240
    · exact samples n hn small
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 120 + 120 := ⟨n-240, by omega⟩
    have h₀ := ih m (by omega) (by omega)
    have h₁ := ih (m+120) (by omega) (by omega)
    rw [step (m+120) (by omega), Nat.add_mod_right, Nat.add_mod_right]
    rw [step m (by omega), Nat.add_mod_right] at h₁
    rw [step m (by omega), Nat.add_mod_right]
    push_cast at h₁ ⊢
    linear_combination 2 * h₁ - h₀

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a338124_R1.H2 := by
  intro h₁ h₂ n hn _
  let T := fun n : ℕ =>
    let meet (a b : ℕ) : Prop :=
        let x := (12*a+7*n) % (12*n)
        let y := (12*b+11*n) % (12*n)
        (12*a≠5*n ∧ 12*a≠7*n) ∧ (12*b≠5*n ∧ 12*b≠7*n) ∧
          ((0<x ∧ x<y ∧ y<6*n) ∨ (6*n<y ∧ y<x))
    let tripleCount := Nat.card {p : Fin n × Fin n × Fin n //
        let a := p.1.val
        let b := p.2.1.val
        let c := p.2.2.val
        meet a b ∧ meet b c ∧ meet c a ∧ cyclotomic n ℚ ∣
          (X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a))))}
    tripleCount
  let L := fun r : ℕ => (match r%12 with
    | 0 => 14 | 2 | 10 => 6 | 4 | 8 => 12 | 6 => 8 | _ => 1 : ℤ)
  let C := fun r : ℕ => (match r%12 with
    | 0 => if r%120=0 then 28 else if r%120=60 then 52 else if r%24=0 then -164 else -140
    | 1 => -1 | 2 | 10 => -8 | 3 => -3 | 4 | 8 => if r%24=4 ∨ r%24=20 then -32 else -56
    | 5 => 7 | 6 => -32 | 7 => -7 | 9 => -9 | _ => 1 : ℤ)
  obtain ⟨P,D,cells⟩ := h₁
  exact interpolate T L C P D cells h₂ n (by omega)

end OMA.R_oeis_a338124_R1_H2_R1
