import Mathlib.Algebra.MvPolynomial.Basic

/-!
# "Non standard" formulas for eigenspaces in V_ρ

Source: https://mathoverflow.net/questions/278808
-/

namespace OMA.S_mo_278808

/-- Index set of positive roots `{(i, j) | 0 ≤ i < j ≤ n}` of the simple Lie algebra
of type `A_n` (`sl_{n+1}`). -/
def pairsA (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- Out-degree sequence of the tournament on `Fin (n + 1)` encoded by a subset `S ⊆ pairsA n`
(orienting `i → j` when `(i, j) ∈ S` and `j → i` when `(i, j) ∈ pairsA n \ S`). -/
def outdegA (n : ℕ) (S : Finset (Fin (n + 1) × Fin (n + 1))) (i : Fin (n + 1)) : ℕ :=
  (S.filter (fun p => p.1 = i)).card + ((pairsA n \ S).filter (fun p => p.2 = i)).card

/-- Type `A_n` Weyl denominator `Δ(x) = ∏_{i < j} (x_i - x_j)` in `ℤ[x₀, …, x_n]`. -/
noncomputable def weylDenomA (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ :=
  ∏ p ∈ pairsA n, (MvPolynomial.X p.1 - MvPolynomial.X p.2)

/-- Type `A_n` Weyl numerator `Δ(x²) = ∏_{i < j} (x_i² - x_j²)` for the representation `V_ρ`. -/
noncomputable def weylNumRhoA (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ :=
  ∏ p ∈ pairsA n, (MvPolynomial.X p.1 ^ 2 - MvPolynomial.X p.2 ^ 2)

/-- Staircase Schur polynomial `s_ρ(x) = ∏_{i < j} (x_i + x_j)` giving the character of `V_ρ`
in type `A_n`. -/
noncomputable def charRhoA (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ :=
  ∏ p ∈ pairsA n, (MvPolynomial.X p.1 + MvPolynomial.X p.2)

/-- Standard basis vector `e_i ∈ ℤ^n`. -/
def stdVec (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  fun k => if k = i then 1 else 0

/-- Positive root system `Φ⁺(C_n) = {e_i - e_j, e_i + e_j (i < j)} ∪ {2 e_i}` of the simple
Lie algebra of type `C_n` (`sp_{2n}`). -/
def posRootsC (n : ℕ) : Finset (Fin n → ℤ) :=
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  (pairs.image (fun p => stdVec n p.1 - stdVec n p.2)) ∪
  (pairs.image (fun p => stdVec n p.1 + stdVec n p.2)) ∪
  ((Finset.univ : Finset (Fin n)).image (fun i => (2 : ℤ) • stdVec n i))

/-- Half-sum of positive roots `ρ = (n, n - 1, …, 1)` of type `C_n`. -/
def rhoC (n : ℕ) : Fin n → ℤ :=
  fun i => ((n - (i : ℕ) : ℕ) : ℤ)

/-- Type `C_n` Weyl denominator `e^ρ ∏_{α ∈ Φ⁺(C_n)} (1 - e^{-α})` in the weight-lattice
group algebra `ℤ[ℤ^n]`. -/
noncomputable def weylDenomC (n : ℕ) : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  AddMonoidAlgebra.single (rhoC n) (1 : ℤ) *
    ∏ α ∈ posRootsC n, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ))

/-- Type `C_n` Weyl numerator `e^{2ρ} ∏_{α ∈ Φ⁺(C_n)} (1 - e^{-2α})` for `V_ρ` in `ℤ[ℤ^n]`. -/
noncomputable def weylNumRhoC (n : ℕ) : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  AddMonoidAlgebra.single (2 • rhoC n) (1 : ℤ) *
    ∏ α ∈ posRootsC n, (1 - AddMonoidAlgebra.single (-(2 • α)) (1 : ℤ))

/-- Character `ch(V_ρ) = e^ρ ∏_{α ∈ Φ⁺(C_n)} (1 + e^{-α})` of `V_ρ` for type `C_n` in `ℤ[ℤ^n]`. -/
noncomputable def charRhoC (n : ℕ) : AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  AddMonoidAlgebra.single (rhoC n) (1 : ℤ) *
    ∏ α ∈ posRootsC n, (1 + AddMonoidAlgebra.single (-α) (1 : ℤ))

/-- Strictly combinatorial weight multiplicity formulas for the irreducible representation `V_ρ`
of highest weight `ρ` in types `A_n` and `C_n`, derived via the Weyl character/denominator
factorization `ch(V_ρ) = e^ρ ∏_{α ∈ Φ⁺} (1 + e^{-α})`:
1. **Type `A_n` (`sl_{n+1}`)**: for every `n : ℕ`,
   - `weylDenomA n * charRhoA n = weylNumRhoA n` (exact Weyl character formula for `V_ρ`),
   - for every shifted weight `d : Fin (n + 1) → ℕ`, the weight multiplicity
     `coeff d (charRhoA n)` equals the number of tournaments `S ⊆ pairsA n` on `n + 1` vertices
     with out-degree (score) sequence `outdegA n S = d`,
   - the total dimension equals `2 ^ (n + 1).choose 2`.
2. **Type `C_n` (`sp_{2n}`)**: for every `n : ℕ`,
   - `2 • rhoC n = ∑ α ∈ posRootsC n, α` and `(posRootsC n).card = n ^ 2`,
   - `weylDenomC n * charRhoC n = weylNumRhoC n` (exact Weyl character formula for `V_ρ`),
   - for every weight `μ : Fin n → ℤ`, the weight multiplicity `(charRhoC n).coeff μ` equals
     the number of subsets `S ⊆ posRootsC n` of positive roots with `rhoC n - ∑ α ∈ S, α = μ`,
   - the total dimension equals `2 ^ (n ^ 2)`. -/
theorem main :
    (∀ n : ℕ,
      weylDenomA n * charRhoA n = weylNumRhoA n ∧
      (∀ d : Fin (n + 1) → ℕ,
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d) (charRhoA n) =
          (((pairsA n).powerset.filter (fun S => outdegA n S = d)).card : ℤ)) ∧
      (AddMonoidAlgebra.coeff (charRhoA n)).sum (fun _ c => c) = (2 : ℤ) ^ (n + 1).choose 2) ∧
    (∀ n : ℕ,
      2 • rhoC n = ∑ α ∈ posRootsC n, α ∧
      (posRootsC n).card = n ^ 2 ∧
      weylDenomC n * charRhoC n = weylNumRhoC n ∧
      (∀ μ : Fin n → ℤ,
        (charRhoC n).coeff μ =
          (((posRootsC n).powerset.filter (fun S => rhoC n - ∑ α ∈ S, α = μ)).card : ℤ)) ∧
      (charRhoC n).coeff.sum (fun _ c => c) = (2 : ℤ) ^ (n ^ 2)) := by
  sorry

end OMA.S_mo_278808
