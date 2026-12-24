import Mathlib

/-!
# Sum of Littlewood–Richardson coefficients

Source: https://mathoverflow.net/questions/415664
(and its linked MSE post https://math.stackexchange.com/questions/4370857)

Let $c_{\lambda\mu}^\nu$ be the Littlewood–Richardson coefficients appearing in the expansion
of a product of Schur polynomials in the Schur basis:
$$s_\lambda(x) s_\mu(x) = \sum_\nu c_{\lambda\mu}^\nu s_\nu(x).$$

MathOverflow 415664 asks what is known about the sum
$$\sum_\mu c_{\lambda\mu}^\nu,$$
especially when $\nu$ and $\lambda$ have the same Durfee square (and the linked MSE post asks
for an explicit formula and remarks on the hook case, i.e., Durfee square $1$).

This file formalizes:
- Young diagrams (`YoungDiagram`) as partitions, with Durfee square side length
  `durfeeSquare μ = |{(i, i) ∈ μ}|`.
- Schur polynomials `schurPoly n μ ∈ MvPolynomial (Fin n) ℤ` via the classical bialternant
  formula `schurPoly n μ * vandermonde n = alternant n (μ + δ_n)` for `μ.colLen 0 ≤ n`
  (and `0` for `μ.colLen 0 > n`).
- Littlewood–Richardson coefficients `lrCoeff lam mu nu : ℤ`.
- The count `symNatMatCount N r` of symmetric `N × N` matrices over `ℕ` with prescribed row sums `r`.

`theorem main` establishes four results answering the question:
1. **Schur multiplication & finite support**: `lrCoeff` gives the exact Schur expansion
   `s_λ s_μ = ∑_{|ν|=|λ|+|μ|} c_{λμ}^ν s_ν` in any number `n` of variables, and
   `c_{λμ}^ν ≠ 0` implies `|λ| + |μ| = |ν|`, `ℓ(λ) ≤ ℓ(ν)`, and `ℓ(μ) ≤ ℓ(ν)`.
2. **Exact alternating symmetric-matrix formula**: for all partitions `λ, ν` with
   `ℓ(λ), ℓ(ν) ≤ N`,
   $$\sum_\mu c_{\lambda\mu}^\nu = \sum_{w \in S_N} \operatorname{sgn}(w)\,
     S_N\big(i \mapsto (\nu_i + N - 1 - i) - (\lambda_{w(i)} + N - 1 - w(i))\big),$$
   where `S_N(r) = symNatMatCount N r` counts symmetric `N × N` nonnegative integer matrices
   with row sums `r` (and vanishes if any `r_i < 0`).
3. **Same-Durfee-square universality (Richard Stanley's observation)**: for every pair `(λ, ν)`,
   there exist partitions `(σ, ρ)` with the same Durfee square (`durfeeSquare σ = durfeeSquare ρ`,
   and `σ ≤ ρ` whenever `λ ≤ ν`) such that `c_{σμ}^ρ = c_{λμ}^ν` for every partition `μ`.
   Thus assuming equal Durfee squares imposes no restriction on the values of `c_{λμ}^ν` or
   their sum over `μ`.
4. **Durfee square 1 (hooks)**: if `λ ≤ ν` both have Durfee square `1`, then
   `∑_μ c_{λμ}^ν` equals `2` when both the first row and first column strictly grow
   (`λ.rowLen 0 < ν.rowLen 0 ∧ λ.colLen 0 < ν.colLen 0`), and `1` otherwise.
-/

namespace OMA.S_mo_415664

/-- All Young diagrams (partitions) of a given size `k`. -/
noncomputable def diagramsOfCard (k : ℕ) : Finset YoungDiagram :=
  open Classical in
  ((Finset.range k ×ˢ Finset.range k).powerset.filter (fun s =>
    s.card = k ∧ ∀ c ∈ s, ∀ a ≤ c.1, ∀ b ≤ c.2, (a, b) ∈ s)).attach.image
    (fun s => ⟨s.1, fun _ d hcd hc => (Finset.mem_filter.mp s.2).2.2 _ hc d.1 hcd.1 d.2 hcd.2⟩)

/-- Side length of the Durfee square of a Young diagram `μ`: the number of diagonal cells
`(i, i) ∈ μ`. -/
def durfeeSquare (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter fun c => c.1 = c.2).card

/-- The alternant polynomial `a_α(x_0, ..., x_{n-1}) = ∑_{σ ∈ S_n} sgn(σ) ∏_i x_{σ(i)}^{α_i}`. -/
noncomputable def alternant (n : ℕ) (α : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, MvPolynomial.X (σ i) ^ α i

/-- The Vandermonde determinant `Δ_n(x_0, ..., x_{n-1}) = ∏_{i < j} (x_i - x_j)`. -/
noncomputable def vandermonde (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    (MvPolynomial.X i - MvPolynomial.X j)

/-- The Schur polynomial `s_μ(x_0, ..., x_{n-1}) ∈ ℤ[x_0, ..., x_{n-1}]`, defined by the
Cauchy–Jacobi bialternant formula `s_μ * Δ_n = a_{μ + δ_n}` when `μ.colLen 0 ≤ n`, and `0`
when `μ.colLen 0 > n`. -/
noncomputable def schurPoly (n : ℕ) (μ : YoungDiagram) : MvPolynomial (Fin n) ℤ :=
  open Classical in
  if μ.colLen 0 ≤ n then
    let α : Fin n → ℕ := fun i => μ.rowLen i.1 + (n - 1 - i.1)
    if h : ∃ p : MvPolynomial (Fin n) ℤ, p * vandermonde n = alternant n α then
      Classical.choose h
    else 0
  else 0

/-- The Littlewood–Richardson coefficient `c_{λμ}^ν`, extracted as the coefficient of
`x^{ν + δ_n}` in `s_λ(x) a_{μ + δ_n}(x)` for `n = max (ℓ(λ), ℓ(μ), ℓ(ν))`. -/
noncomputable def lrCoeff (lam mu nu : YoungDiagram) : ℤ :=
  let n := max (lam.colLen 0) (max (mu.colLen 0) (nu.colLen 0))
  let β : Fin n → ℕ := fun i => mu.rowLen i.1 + (n - 1 - i.1)
  let γ : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => nu.rowLen i.1 + (n - 1 - i.1))
  MvPolynomial.coeff γ (schurPoly n lam * alternant n β)

/-- The number of symmetric `n × n` matrices over `ℕ` whose `i`-th row sum equals `r i`
for every `i : Fin n` (and `0` if any `r i < 0`). -/
def symNatMatCount (n : ℕ) (r : Fin n → ℤ) : ℕ :=
  if ∀ i : Fin n, 0 ≤ r i then
    let B := ∑ i : Fin n, (r i).toNat
    (Finset.univ.filter fun M : Fin n → Fin n → Fin (B + 1) =>
      (∀ i j : Fin n, M i j = M j i) ∧
      ∀ i : Fin n, ∑ j : Fin n, (M i j).val = (r i).toNat).card
  else 0

theorem main :
    (∀ (n : ℕ) (lam mu : YoungDiagram),
      schurPoly n lam * schurPoly n mu =
        ∑ nu ∈ diagramsOfCard (lam.card + mu.card), lrCoeff lam mu nu • schurPoly n nu) ∧
    (∀ (lam mu nu : YoungDiagram), lrCoeff lam mu nu ≠ 0 →
      lam.card + mu.card = nu.card ∧ lam.colLen 0 ≤ nu.colLen 0 ∧ mu.colLen 0 ≤ nu.colLen 0) ∧
    (∀ (lam nu : YoungDiagram) (N : ℕ),
      lam.colLen 0 ≤ N → nu.colLen 0 ≤ N →
      ∑ mu ∈ diagramsOfCard (nu.card - lam.card), lrCoeff lam mu nu =
        ∑ w : Equiv.Perm (Fin N),
          (Equiv.Perm.sign w : ℤ) *
            (symNatMatCount N (fun i : Fin N =>
              ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
              ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ)) : ℤ)) ∧
    (∀ (lam nu : YoungDiagram),
      ∃ sigma rho : YoungDiagram,
        durfeeSquare sigma = durfeeSquare rho ∧
        (lam ≤ nu → sigma ≤ rho) ∧
        (∀ mu : YoungDiagram, lrCoeff sigma mu rho = lrCoeff lam mu nu)) ∧
    (∀ (lam nu : YoungDiagram),
      lam ≤ nu → durfeeSquare lam = 1 → durfeeSquare nu = 1 →
      ∑ mu ∈ diagramsOfCard (nu.card - lam.card), lrCoeff lam mu nu =
        if lam.rowLen 0 < nu.rowLen 0 ∧ lam.colLen 0 < nu.colLen 0 then 2 else 1) := by
  sorry

end OMA.S_mo_415664
