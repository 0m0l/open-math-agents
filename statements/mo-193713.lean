import Mathlib

/-!
# Eigenvalues of random simple regular bipartite graphs

Source: https://mathoverflow.net/questions/193713
Credit: @seionwon

Interpret "random" as uniform on labelled simple graphs with n vertices in each
part and all degrees d. Removing the constant singular mode from the incidence
matrix gives the largest absolute nontrivial adjacency eigenvalue (with
multiplicity, also for disconnected graphs). The source allows logarithmic
losses. The parameterized finite Gaussian bound below gives, on minimizing in
θ, failure probability at most 2n exp(-t²/(4d(1-d/n))). The parameter form
also covers d=0 and d=n. Counts give the uniform probability exactly.
-/

namespace OMA.S_mo_193713

open scoped Matrix.Norms.L2Operator

abbrev Table (n : ℕ) := Fin n → Finset (Fin n)

def tables (n d : ℕ) : Finset (Table n) :=
  Finset.univ.filter fun A =>
    (∀ i, (A i).card = d) ∧ (∀ j, (Finset.univ.filter (fun i => j ∈ A i)).card = d)

noncomputable def centered {n : ℕ} (d : ℕ) (A : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if j ∈ A i then 1 else 0) - (d : ℝ) / n

noncomputable def tailCount (n d : ℕ) (t : ℝ) : ℝ := by
  classical
  exact Nat.cast ((tables n d).filter (fun A => t ≤ ‖centered d A‖)).card

/-- Before division by the row-pair rate, the mean change of a linear
observable in a checkerboard switch. Equal rows give zero by the empty sum. -/
noncomputable def switchObs {n : ℕ} (S T : Finset (Fin n)) (f : Fin n → ℝ) : ℝ :=
  (∑ a ∈ S \ T, ∑ b ∈ T \ S, (f a - f b)) / (S \ T).card

/-- Unnormalized mean checkerboard increment at a marked matrix entry. -/
noncomputable def scaledDrift {n : ℕ} (A : Table n) (x j : Fin n) : ℝ :=
  ∑ i, ∑ k, ((if i = x then switchObs (A i) (A k) (fun a => if a = j then 1 else 0) else 0) -
    (if k = x then switchObs (A i) (A k) (fun a => if a = j then 1 else 0) else 0))

theorem main : ∀ (n d : ℕ), 0 < n → d ≤ n → ∀ (t θ : ℝ), 0 ≤ t → 0 < θ →
    tailCount n d t ≤ ((tables n d).card : ℝ) * (2 * n) *
      Real.exp (θ ^ 2 * (d * (1 - (d : ℝ) / n)) - θ * t) := by
  sorry

end OMA.S_mo_193713
