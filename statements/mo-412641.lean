import Mathlib

/-!
https://mathoverflow.net/questions/412641 asks when the convex-mixture
Le Cam lower bound is tight up to constant factors in the sample size
for testing identity to a known distribution on a finite alphabet.
It always is. At the error threshold one third, a successful test on n
samples requires the null product law to be at total variation distance
at least one third from every mixture of alternative product laws.
Conversely this condition gives a successful test on nine independent
blocks of n samples, hence on nine times as many samples.

Probability vectors are the real standard simplex. Total variation is
the sum of the positive mass differences, and a randomized test assigns
a rejection probability to each observation. Triple products group the
independent blocks without changing the experiment. There is no posted
answer on MathOverflow.

Credit: @mjkang-estrella
-/
namespace OMA.S_mo_412641

open Set

noncomputable def tv {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ x, max (q x - p x) 0

noncomputable def avg {A : Type*} [Fintype A] (p t : A → ℝ) := ∑ x, p x * t x

noncomputable def iid {A : Type*} (n : ℕ) (q : A → ℝ) (x : Fin n → A) :=
  ∏ i, q (x i)

def triple {A X : Type*} (P : (A → ℝ) → X → ℝ) (q : A → ℝ) (x : X × X × X) :=
  P q x.1 * P q x.2.1 * P q x.2.2

def alternatives {A : Type*} [Fintype A] (D : A → ℝ) (ε : ℝ) :=
  {q ∈ stdSimplex ℝ A | ε ≤ tv D q}

def testable {A X : Type*} [Fintype A] [Fintype X] (D : A → ℝ) (ε : ℝ)
    (P : (A → ℝ) → X → ℝ) : Prop :=
  ∃ t ∈ Icc (0 : X → ℝ) 1, avg (P D) t ≤ 1/3 ∧ ∀ q ∈ alternatives D ε, 2/3 ≤ avg (P q) t

theorem main : ∀ (A : Type) [Fintype A] (D : A → ℝ), D ∈ stdSimplex ℝ A →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ,
    let certificate := ∀ Q ∈ convexHull ℝ (iid n '' alternatives D ε), 1/3 ≤ tv (iid n D) Q
    (testable D ε (iid n) → certificate) ∧
    (certificate → testable D ε (triple (triple (iid n)))) := by
  sorry

end OMA.S_mo_412641
