import Mathlib

/-!
# Intersection Numbers of Tautological Monomials on `X^s` (arXiv:2601.04353, Lemma `matrix`)

Source: https://arxiv.org/abs/2601.04353
Paper: Torelli loci, product cycles, and the homomorphism conjecture for `A_g`
Claim formalized: Lemma `\ref{matrix}` (Section on abelian varieties `X^s`), which states that
for a `g`-dimensional principally polarized abelian variety `(X, θ)`, an integer `s ≥ 0`, a
symmetric `s × s` matrix `M` with formal entries `m_{ij}` (`m_{ij} = m_{ji}` indexed by unordered
pairs `I ∈ Sym2 (Fin s)`), and any multi-index `a : Sym2 (Fin s) →₀ ℕ`,
`∫_{X^s} η^a / a! = [m^a] det(M)^g`.

Conventions mapped to Mathlib:
- The rational cohomology ring `H*(X^s, ℚ)` of a `g`-dimensional principally polarized abelian
  variety product `X^s` is identified with the exterior algebra `ExteriorAlgebra ℚ (Fin (2*g*s) → ℚ)`
  on a `2gs`-dimensional `ℚ`-vector space with symplectic basis `e_{r,i}, f_{r,i}`
  (`r : Fin g`, `i : Fin s`) placed at indices `2 * (r * s + i)` and `2 * (r * s + i) + 1`.
- Under the isomorphism `\eqref{ongen}` of the paper, `θ_i = η_{ii} = ∑_r e_{r,i} ∧ f_{r,i}`
  and for `i ≠ j`, `η_{ij} = ∑_r (e_{r,i} ∧ f_{r,j} + e_{r,j} ∧ f_{r,i})`, matching `\eqref{varphi}`.
- Integration `∫_{X^s}` is the `ℚ`-linear functional `intForm g s` extracting the coefficient of
  the top exterior basis element `∏_r ∏_i (e_{r,i} ∧ f_{r,i}) = ∏_i (θ_i^g / g!)` via
  `ExteriorAlgebra.liftAlternating` and `Matrix.detRowAlternating`.
- The formal symmetric matrix `formalSymMatrix s` has entries `MvPolynomial.X s(i, j)` in
  `MvPolynomial (Sym2 (Fin s)) ℚ`.
- The monomial `η^a / a!` is written as an explicit ordered product over pairs `(i, j)` with
  `i ≤ j` (all `η_I` have exterior degree 2 and hence pairwise commute).

Not stated: We formalize the cohomology-ring intersection formula Lemma `matrix` for all
`g s : ℕ` and all multi-indices `a` (including codimensions `≠ g * s`, where both sides vanish).
We do not formalize the algebraic geometry of `X^s`, Hirzebruch-Riemann-Roch, moduli stacks
`A_g`, `X_g^s`, `M_{g,n}^{ct}`, or the remaining theorems of the paper.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2601_04353

/-- Index of the symplectic basis vector `e_{r,i}` in `Fin (2 * g * s)`. -/
def idxE (g s : ℕ) (r : Fin g) (i : Fin s) : Fin (2 * g * s) :=
  ⟨2 * (r.val * s + i.val), by
    have h1 : r.val * s + i.val < (r.val + 1) * s := by
      have := i.isLt
      nlinarith
    have h2 : (r.val + 1) * s ≤ g * s := Nat.mul_le_mul_right s r.isLt
    nlinarith⟩

/-- Index of the symplectic basis vector `f_{r,i}` in `Fin (2 * g * s)`. -/
def idxF (g s : ℕ) (r : Fin g) (i : Fin s) : Fin (2 * g * s) :=
  ⟨2 * (r.val * s + i.val) + 1, by
    have h1 : r.val * s + i.val < (r.val + 1) * s := by
      have := i.isLt
      nlinarith
    have h2 : (r.val + 1) * s ≤ g * s := Nat.mul_le_mul_right s r.isLt
    nlinarith⟩

/-- Exterior algebra model of `H*(X^s, ℚ)` for a `g`-dimensional abelian variety `X`. -/
abbrev Cohom (g s : ℕ) : Type := ExteriorAlgebra ℚ (Fin (2 * g * s) → ℚ)

/-- Basis generator `e_{r,i} ∈ H^1(X^s, ℚ)`. -/
noncomputable def eGen (g s : ℕ) (r : Fin g) (i : Fin s) : Cohom g s :=
  ExteriorAlgebra.ι ℚ (Pi.single (idxE g s r i) (1 : ℚ))

/-- Basis generator `f_{r,i} ∈ H^1(X^s, ℚ)`. -/
noncomputable def fGen (g s : ℕ) (r : Fin g) (i : Fin s) : Cohom g s :=
  ExteriorAlgebra.ι ℚ (Pi.single (idxF g s r i) (1 : ℚ))

/-- Tautological divisor classes `η_I ∈ H^2(X^s, ℚ)` for `I ∈ Sym2 (Fin s)`, with `η_{ii} = θ_i`. -/
noncomputable def eta (g s : ℕ) (I : Sym2 (Fin s)) : Cohom g s :=
  Sym2.lift ⟨fun i j =>
    if i = j then
      ∑ r : Fin g, eGen g s r i * fGen g s r i
    else
      ∑ r : Fin g, (eGen g s r i * fGen g s r j + eGen g s r j * fGen g s r i),
    fun i j => by
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h', add_comm]⟩ I

/-- Integration functional `∫_{X^s} : H*(X^s, ℚ) → ℚ`, extracting the coefficient of the top
exterior basis form `∏_r ∏_i (e_{r,i} ∧ f_{r,i})`. -/
noncomputable def intForm (g s : ℕ) : Cohom g s →ₗ[ℚ] ℚ :=
  ExteriorAlgebra.liftAlternating fun k =>
    if h : k = 2 * g * s then
      (Matrix.detRowAlternating (R := ℚ) (n := Fin (2 * g * s))).domDomCongr (finCongr h).symm
    else
      0

/-- Ordered list of upper-triangular index pairs `(i, j)` with `i ≤ j`, enumerating `Sym2 (Fin s)`. -/
def sym2Pairs (s : ℕ) : List (Fin s × Fin s) :=
  (List.finRange s).flatMap fun i =>
    ((List.finRange s).filter fun j => i ≤ j).map fun j => (i, j)

/-- Divided tautological monomial `η^a / a! = ∏_{I ∈ Sym2(s)} η_I^{a(I)} / a(I)!`. -/
noncomputable def etaDivFact (g s : ℕ) (a : Sym2 (Fin s) →₀ ℕ) : Cohom g s :=
  ((sym2Pairs s).map fun p =>
    (((a s(p.1, p.2)).factorial : ℚ)⁻¹) • eta g s s(p.1, p.2) ^ a s(p.1, p.2)).prod

/-- Formal symmetric `s × s` matrix with entries `X s(i, j)` in `MvPolynomial (Sym2 (Fin s)) ℚ`. -/
noncomputable def formalSymMatrix (s : ℕ) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Sym2 (Fin s)) ℚ) :=
  fun i j => MvPolynomial.X s(i, j)

theorem main :
    ∀ (g s : ℕ) (a : Sym2 (Fin s) →₀ ℕ),
      intForm g s (etaDivFact g s a) =
        MvPolynomial.coeff a ((formalSymMatrix s).det ^ g) := by
  sorry

end OMA.S_arxiv_2601_04353
