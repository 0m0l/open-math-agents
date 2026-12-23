import Mathlib

namespace OMA.S_mo_419368

/-- A set `F` of real-valued functions on `X` `γ`-shatters the finite set `S`
if every subset of `S` is realized up to sign by some function in `F`. -/
def ShattersAt {X : Type*} (F : Set (X → ℝ)) (S : Finset X) (γ : ℝ) : Prop :=
  ∀ A : Finset X, A ⊆ S →
    ∃ f ∈ F, ∀ x ∈ S,
      (x ∈ A → γ ≤ f x) ∧ (x ∉ A → f x ≤ -γ)

/-- An injective coding of finite subsets of `Fin d` into `[0,1)`, used to
separate the functions in the constructed class. -/
noncomputable def c (d : ℕ) (A : Finset (Fin d)) : ℝ :=
  ((Fintype.equivFin (Finset (Fin d)) A : ℕ) : ℝ) /
    (Fintype.card (Finset (Fin d)) : ℝ)

/-- The function associated to a subset `A`, taking value at least `1` on `A`
and at most `-1` off `A`. -/
noncomputable def f (d : ℕ) (A : Finset (Fin d)) : Fin d → ℝ :=
  fun x => (if x ∈ A then (1 : ℝ) else (-1 : ℝ)) * (1 + c d A)

/-- The constructed real-valued function class on `Fin d`. -/
noncomputable def F (d : ℕ) : Set (Fin d → ℝ) :=
  Set.range (f d)

/-- For every `d`, there is a real-valued function class on a `d`-point set
which is `1`-shattered by itself, yet is exactly learnable from a single
sample. -/
theorem main :
    ∀ d : ℕ,
      ∃ (Fd : Set (Fin d → ℝ)) (L : (Fin d × ℝ) → (Fin d → ℝ)),
        ShattersAt Fd Finset.univ (1 : ℝ) ∧
          (∀ f ∈ Fd, ∀ x : Fin d, L (x, f x) = f) := by
  sorry

end OMA.S_mo_419368
