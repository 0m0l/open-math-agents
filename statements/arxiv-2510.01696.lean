import Mathlib

namespace OMA.S_arxiv_2510_01696

open scoped Matrix.Norms.L2Operator

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Round to the nearest integer with ties to even. -/
noncomputable def near (x : ℝ) : ℤ :=
  let a := ⌊x⌋
  if x - a < 1/2 ∨ (x - a = 1/2 ∧ Even a) then a else a + 1

/-- Binary arithmetic with p fraction bits, unbounded exponents, and round-to-nearest-even. -/
noncomputable def fl (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else
    let s := (2 : ℝ) ^ Int.log 2 |x| / 2 ^ p
    s * near (x / s)

noncomputable def unitRoundoff (p : ℕ) : ℝ := (2 ^ (p + 1) : ℝ)⁻¹

noncomputable def dot {n : ℕ} (p : ℕ) (v x : Vec n) : ℝ :=
  (List.finRange n).foldl (fun t i => fl p (t + fl p (v i * x i))) 0

noncomputable def beta {n : ℕ} (p : ℕ) (v z : Vec n) := fl p (1 + dot p v z)

noncomputable def correction {n : ℕ} (p : ℕ) (v z y : Vec n) : Vec n :=
  let θ := fl p (dot p v y / beta p v z)
  fun i => fl p (y i - fl p (θ * z i))

noncomputable def iterateSM {n : ℕ} (p : ℕ) (A : Mat n) (u v b : Vec n)
    (solve : Vec n → Vec n) : ℕ → Vec n
  | 0 => correction p v (solve u) (solve b)
  | k + 1 =>
    let x := iterateSM p A u v b solve k
    let r := fun i => fl p (fl p (b i - dot p (A i) x) - fl p (dot p v x * u i))
    let d := correction p v (solve u) (solve r)
    fun i => fl p (x i + d i)

noncomputable def updated {n : ℕ} (A : Mat n) (u v : Vec n) : Mat n :=
  A + Matrix.of (fun i j => u i * v j)

noncomputable def spectralCond {n : ℕ} (A : Mat n) := ‖A‖ * ‖A⁻¹‖

/-- Normwise backward stability with perturbation only to the coefficient matrix. -/
def backward {n : ℕ} (η : ℝ) (A : Mat n) (x b : Vec n) : Prop :=
  ∃ D : Mat n, ‖D‖ ≤ η * ‖A‖ ∧ (A + D).mulVec x = b

theorem main : ∀ K : ℝ, 1 ≤ K →
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
    ∀ (p : ℕ) (A : Mat n) (u v b : Vec n) (solve : Vec n → Vec n),
    0 < p → (∀ i j, fl p (A i j) = A i j) →
    (∀ i, fl p (u i) = u i ∧ fl p (v i) = v i ∧ fl p (b i) = b i) →
    IsUnit A.det → IsUnit (updated A u v).det →
    unitRoundoff p * max (spectralCond A) (spectralCond (updated A u v)) ≤ γ →
    (∀ r : Vec n, (∀ i, fl p (r i) = r i) →
      (∀ i, fl p (solve r i) = solve r i) ∧ backward (K * unitRoundoff p) A (solve r) r) →
    beta p v (solve u) ≠ 0 ∧ ∃ k : ℕ, backward (C * (n + 1 : ℝ)^d * unitRoundoff p)
      (updated A u v) (iterateSM p A u v b solve k) b := by sorry

end OMA.S_arxiv_2510_01696
