import Mathlib

/-!
# Spectral-radius estimation with a prior interval

Question by ippiki-ookami, https://mathoverflow.net/questions/309970 (CC BY-SA 4.0).
Formalization: @thomasharvey94.

The source does not fix an information model. Here are explicit guarantees in
exact arithmetic for dense real symmetric matrices, keeping dense matrix entry
access separate from matrix–vector queries. IsRadius uses the maximum absolute
value in the ordinary real spectrum, which contains every eigenvalue for real
symmetric matrices. Positive-definite matrices have full rank. The predicate
dense requires every single entry to be nonzero.

A deterministic adaptive oracle chooses each query from all preceding answers;
history keeps the most recent answer first. A query returns the entire matrix–
vector product. For any positive prior [a,b], fewer than d queries cannot
guarantee an additive error strictly smaller than (b-a)/2. The midpoint costs
zero queries, and querying the d coordinate vectors reveals every entry.

With entry access, j successive matrix squares compute A^(2^j). The even
trace gives an additive error at most e under the explicit bound below.
With randomized matrix–vector access, take independent uniform vectors of
signs, apply q products to each, and return the largest powerSample. At most
a fraction 2^(-m) of all m-tuples give an underestimate larger than e. The
proof uses a coordinate sign-flip pairing and does not assume a spectral gap.
For related random-start power and Lanczos bounds, see Kuczyński and
Woźniakowski, https://doi.org/10.1137/0613066.
-/
open Matrix Finset Set
open scoped BigOperators
noncomputable section
namespace OMA.S_mo_309970
abbrev V (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def IsRadius {d : ℕ} (A : Mat d) (r : ℝ) : Prop :=
  IsGreatest ((fun z : ℝ => |z|) '' spectrum ℝ A) r

def history {d : ℕ} (choose : List (V d) → V d) (A : Mat d) : ℕ → List (V d)
  | 0 => []
  | k+1 =>
    let prev := history choose A k
    (A *ᵥ choose prev) :: prev

def dense {d : ℕ} (A : Mat d) : Prop := ∀ i j, A i j ≠ 0



/-- Start at A and take j successive matrix squares. -/
def squareIter {d : ℕ} (A : Mat d) : ℕ → Mat d
  | 0 => A
  | j+1 => let C := squareIter A j; C*C



/-- Upper endpoint before intersecting with the prior interval. -/
def upperTrace {d : ℕ} (A : Mat d) (p : ℕ) : ℝ := (A^p).trace ^ ((p:ℝ)⁻¹)



abbrev Signs (d : ℕ) := Fin d → Bool
def signVector {d : ℕ} (z : Signs d) : V d := fun i => if z i then 1 else -1
def energy {d : ℕ} (x : V d) : ℝ := x ⬝ᵥ x



def powerSample {d : ℕ} (A : Mat d) (q : ℕ) (z : Signs d) : ℝ :=
  (energy ((A^q) *ᵥ signVector z)/(d:ℝ)) ^ (((2*q:ℕ):ℝ)⁻¹)




theorem main :
    (∀ a b r : ℝ, r ∈ Set.Icc a b → |(a+b)/2-r| ≤ (b-a)/2) ∧
    (∀ (d k : ℕ), k<d → ∀ a b δ : ℝ, 0<a → a<b → δ<(b-a)/2 →
      ∀ (choose : List (V d) → V d) (answer : List (V d) → ℝ),
      ∃ A : Mat d, ∃ r ∈ Set.Icc a b, A.PosDef ∧ dense A ∧ IsRadius A r ∧
        δ < |answer (history choose A k) - r|) ∧
    (∀ (d : ℕ) (A : Mat d) (i j : Fin d), (A *ᵥ Pi.single j 1) i = A i j) ∧
    (∀ (d : ℕ) (A : Mat d) (j : ℕ), squareIter A j = A^(2^j)) ∧
    (∀ (d : ℕ) (A : Mat d), A.IsHermitian → ∀ r b e : ℝ, IsRadius A r →
      r≤b → 0<b → 0≤e → ∀ p : ℕ, 0<p → Even p → (d:ℝ) ≤ (1+e/b)^p →
      r ≤ min b (upperTrace A p) ∧ min b (upperTrace A p) ≤ r+e) ∧
    ∀ d : ℕ, 0<d → ∀ A : Mat d, A.IsHermitian → ∀ r b e : ℝ, IsRadius A r →
      r≤b → 0<b → 0≤e → ∀ q : ℕ, 0<q → (d:ℝ)^2 ≤ (1+e/b)^(2*q) → ∀ m : ℕ,
      (∀ z : Signs d, powerSample A q z ≤ r) ∧
      2^m * (Finset.univ.filter (fun starts : Fin m → Signs d =>
        ∀ i, powerSample A q (starts i) < r-e)).card ≤ (2^d)^m := by
  sorry

end OMA.S_mo_309970
