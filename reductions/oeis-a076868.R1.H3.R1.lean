import OMAReductions.R_oeis_a076868_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a076868.R1.H3

-- Reduction oeis-a076868.R1.H3.R1 of step oeis-a076868.R1.H3
-- Credit: @TheBeems

/-!
# A076868: reduction of the remaining spherical design cases

The degree-seven case splits into a size bound and construction, the constraints
on the inner products of a design, and a finite obstruction to those constraints.
-/

namespace OMA.R_oeis_a076868_R1_H3_R1

open OMA.S_oeis_a076868
open scoped BigOperators

/-- The remaining listed minima at strengths other than seven. -/
def H1 : Prop :=
  ∀ t : Fin 12, 4 ≤ (t : ℕ) → (t : ℕ) ≠ 7 →
    (∃ X : Finset S2, X.card = data t ∧ IsDesign t X) ∧
      ∀ X : Finset S2, IsDesign t X → data t ≤ X.card

/-- A 24-point spherical seven-design exists, and the strength-seven lower bound
is at least 22 points. -/
def H2 : Prop :=
  (∃ X : Finset S2, X.card = 24 ∧ IsDesign 7 X) ∧
    ∀ X : Finset S2, IsDesign 7 X → 22 ≤ X.card

/-- A design of either intermediate size produces an array of inner products.
The Legendre addition formula gives the pair identities and the nonnegative
marginal sums. The Gram matrix and the complementary projection from the
odd spherical harmonics of degrees one and three give the triple inequalities. -/
def H3 : Prop :=
  ∀ (X : Finset S2) (N : ℕ), IsDesign 7 X → X.card = N → (N = 22 ∨ N = 23) →
    ∃ (d : Fin N → Fin N → ℝ) (P : ℕ → ℝ → ℝ),
      (∀ x y : Fin N, d x y = d y x) ∧
      (∀ x : Fin N, d x x = 1) ∧
      (∀ t : ℝ, P 0 t = 1) ∧
      (∀ t : ℝ, P 1 t = t) ∧
      (∀ (k : ℕ) (t : ℝ), k + 2 ≤ 18 →
        ((k : ℝ) + 2) * P (k + 2) t =
          (2 * (k : ℝ) + 3) * t * P (k + 1) t - ((k : ℝ) + 1) * P k t) ∧
      (∀ (i j : ℕ) (x y : Fin N), i + j ≤ 7 →
        (∑ z : Fin N, P i (d x z) * P j (d y z)) =
          if i = j then (N : ℝ) / (2 * (i : ℝ) + 1) * P i (d x y) else 0) ∧
      (∀ i : ℕ, i ≤ 18 → 0 ≤ ∑ x : Fin N, ∑ y : Fin N, P i (d x y)) ∧
      (∀ x y z : Fin N, x ≠ y → y ≠ z → z ≠ x →
        let a := d x y
        let b := d y z
        let c := d z x
        let r : ℝ := (N : ℝ) - 20
        let R (t : ℝ) : ℝ := 35 * t ^ 3 - 15 * t
        let g (t : ℝ) : ℝ := R t ^ 2 * (1 + t) / 2
        |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧
          0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 ∧
          g a ≤ r ^ 2 ∧ g b ≤ r ^ 2 ∧ g c ≤ r ^ 2 ∧
          0 ≤ r ^ 3 - r * (g a + g b + g c) -
            R a * R b * R c * (1 + a + b + c) / 2)

/-- At size 22 or 23, the pair identities and marginal inequalities force at
least one distinct triple outside the prescribed domain. This is a finite
inequality problem over real arrays. -/
def H4 : Prop :=
  ∀ (N : ℕ) (d : Fin N → Fin N → ℝ) (P : ℕ → ℝ → ℝ),
    (N = 22 ∨ N = 23) →
    (∀ x y : Fin N, d x y = d y x) →
    (∀ x : Fin N, d x x = 1) →
    (∀ t : ℝ, P 0 t = 1) →
    (∀ t : ℝ, P 1 t = t) →
    (∀ (k : ℕ) (t : ℝ), k + 2 ≤ 18 →
      ((k : ℝ) + 2) * P (k + 2) t =
        (2 * (k : ℝ) + 3) * t * P (k + 1) t - ((k : ℝ) + 1) * P k t) →
    (∀ (i j : ℕ) (x y : Fin N), i + j ≤ 7 →
      (∑ z : Fin N, P i (d x z) * P j (d y z)) =
        if i = j then (N : ℝ) / (2 * (i : ℝ) + 1) * P i (d x y) else 0) →
    (∀ i : ℕ, i ≤ 18 → 0 ≤ ∑ x : Fin N, ∑ y : Fin N, P i (d x y)) →
    ∃ x y z : Fin N, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      ¬ (let a := d x y
         let b := d y z
         let c := d z x
         let r : ℝ := (N : ℝ) - 20
         let R (t : ℝ) : ℝ := 35 * t ^ 3 - 15 * t
         let g (t : ℝ) : ℝ := R t ^ 2 * (1 + t) / 2
         |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧
           0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 ∧
           g a ≤ r ^ 2 ∧ g b ≤ r ^ 2 ∧ g c ≤ r ^ 2 ∧
           0 ≤ r ^ 3 - r * (g a + g b + g c) -
             R a * R b * R c * (1 + a + b + c) / 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a076868_R1.H3 := by
  intro hOther hBound hArray hObstruction t ht
  by_cases ht7 : (t : ℕ) = 7
  · have heq : t = (7 : Fin 12) := Fin.ext ht7
    have hdata : data (7 : Fin 12) = 24 := by decide
    rw [heq, hdata]
    refine ⟨hBound.1, ?_⟩
    intro X hX
    by_contra hcard
    have hlower : 22 ≤ X.card := hBound.2 X hX
    have hsize : X.card = 22 ∨ X.card = 23 := by omega
    obtain ⟨d, P, hsym, hdiag, hzero, hone, hrec, hpair, hsum, hdom⟩ :=
      hArray X X.card hX rfl hsize
    obtain ⟨x, y, z, hxy, hyz, hzx, hbad⟩ :=
      hObstruction X.card d P hsize hsym hdiag hzero hone hrec hpair hsum
    exact hbad (hdom x y z hxy hyz hzx)
  · exact hOther t ht ht7

end OMA.R_oeis_a076868_R1_H3_R1
