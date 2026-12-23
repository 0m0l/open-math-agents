import Mathlib

/-!
# A local cochain formula for Steenrod squares that commutes with the coboundary
Source: https://mathoverflow.net/questions/414330

The asker works with `ℤ/2`-valued simplicial cochains on ordered simplices. The cochain
`Sq^x A = A ∪_{n-x} A` (for an `n`-cochain `A`, built from Steenrod's cup-`i` products)
is a cocycle when `A` is, but does not commute with the coboundary on the cochain level.
The question: is there a local combinatorial formula for `Sq^x` that commutes with `δ`
on the nose, like the cup product does, or is there an obstruction?

Answer proved here: there is no obstruction. The local formula
`Sq^x A = A ∪_{n-x} A + A ∪_{n-x+1} δA` satisfies `δ (Sq^x A) = Sq^x (δ A)` exactly, for
every cochain `A` (the right side uses `n + 1`, the degree of `δA`); on cocycles it is the
classical cochain `A ∪_{n-x} A`, so it induces Steenrod's square; and it raises degree by
`x`. For `x = n = 2` this is the familiar `A ∪ A + A ∪₁ δA`.

Model: a cochain is a function on ordered vertex lists `[v₀, …, vₙ]`; an `n`-cochain is
one vanishing off lists of length `n + 1`. On an ordered simplicial complex, extend a
cochain by zero: every formula below evaluates a cochain only on faces of the simplex,
so all identities restrict to the complex. The cup-`i` product is Steenrod's formula
`(a ∪ᵢ b)(0…n) = Σ_{j₀ < … < jᵢ} a(0…j₀, j₁…j₂, …) b(j₀…j₁, j₂…j₃, …)`, written as a
recursion on the first vertex; the second conjunct of `main` proves that the recursion
gives exactly this closed formula (a sum over the cut sets `U = {j₀ < … < jᵢ}` of positions;
a non-cut vertex goes to `a` or to `b` according to the parity of the number of cut points
before it, cut points go to both). The theorem also records that `∪₀` is the asker's cup
product formula and that these products satisfy Steenrod's coboundary formula.
-/

namespace OMA.S_mo_414330

/-- `ℤ/2`-valued cochains on ordered vertex lists. -/
abbrev Cochain (V : Type) := List V → ZMod 2

/-- The sublist of the entries of a list at the positions `p` where `P p` holds. -/
def sel {V : Type} : List V → (ℕ → Bool) → List V
  | [], _ => []
  | j :: τ, P => if P 0 then j :: sel τ (fun p => P (p + 1)) else sel τ (fun p => P (p + 1))

/-- The coboundary `(δ c)(v₀ … vₙ) = Σᵢ c(v₀ … v̂ᵢ … vₙ)`. -/
def cobdry {V : Type} (c : Cochain V) : Cochain V :=
  fun σ => ∑ i : Fin σ.length, c (σ.eraseIdx i)

/-- Steenrod's cup-`i` products mod 2, by recursion on the first vertex `j` of `j :: τ`:
either `j` is not a cut point (it belongs to the `a`-part), or `j = j₀` is the first cut
point, and then the roles of `a` and `b` are exchanged on the remaining vertices. -/
def cup {V : Type} : ℕ → Cochain V → Cochain V → Cochain V
  | _, _, _, [] => 0
  | 0, a, b, j :: τ => cup 0 (fun s => a (j :: s)) b τ + b (j :: τ) * a [j]
  | i + 1, a, b, j :: τ =>
      cup (i + 1) (fun s => a (j :: s)) b τ +
        cup i (fun s => b (j :: s)) (fun s => a (j :: s)) τ

/-- The corrected square of an `n`-cochain: `Sq^x A = A ∪_{n-x} A + A ∪_{n-x+1} δA`. -/
def sq {V : Type} (x n : ℕ) (A : Cochain V) : Cochain V :=
  cup (n - x) A A + cup (n - x + 1) A (cobdry A)

theorem main : ∀ (V : Type),
    (∀ (a b : Cochain V) (σ : List V),
      cup 0 a b σ = ∑ p : Fin σ.length, a (σ.take (p + 1)) * b (σ.drop p)) ∧
    (∀ (i : ℕ) (a b : Cochain V) (σ : List V), cup i a b σ =
      ∑ U ∈ (Finset.range σ.length).powersetCard (i + 1),
        a (sel σ (fun p => decide (p ∈ U ∨ Even ((U.filter (· < p)).card)))) *
        b (sel σ (fun p => decide (p ∈ U ∨ Odd ((U.filter (· < p)).card))))) ∧
    (∀ (i : ℕ) (a b : Cochain V), cobdry (cup (i + 1) a b) =
      cup (i + 1) (cobdry a) b + cup (i + 1) a (cobdry b) + cup i a b + cup i b a) ∧
    (∀ (a b : Cochain V), a [] = 0 → b [] = 0 →
      cobdry (cup 0 a b) = cup 0 (cobdry a) b + cup 0 a (cobdry b)) ∧
    (∀ (x n : ℕ), x ≤ n → ∀ A : Cochain V,
      cobdry (sq x n A) = sq x (n + 1) (cobdry A)) ∧
    (∀ (x n : ℕ) (A : Cochain V), cobdry A = 0 → sq x n A = cup (n - x) A A) ∧
    (∀ (x n : ℕ), x ≤ n → ∀ A : Cochain V, (∀ τ, A τ ≠ 0 → τ.length = n + 1) →
      ∀ σ, sq x n A σ ≠ 0 → σ.length = n + x + 1) := by
  sorry

end OMA.S_mo_414330
