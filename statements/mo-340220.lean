import Mathlib

/-!
# Constructing a centrally primitive idempotent in the group algebra of the symmetric group

Source: https://mathoverflow.net/questions/340220/constructing-a-centrally-primitive-idempotent-in-the-group-algebra-of-the-symmet
Credit: @agi2029

In the complex group algebra C[S_k] of the symmetric group S_k, let T be a Young tableau of
shape lambda (a bijection from Fin k to the cells of a Young diagram mu), let a_{lambda, T}
be its row symmetrizer, b_{lambda, T} its column antisymmetrizer, c_{lambda, T} = a_{lambda, T} * b_{lambda, T}
the Young symmetrizer, and omega_lambda = sum_{pi in S_k} pi * c_{lambda, T} * pi^(-1).
Claim: omega_lambda is nonzero and proportional to an idempotent with a real scalar, i.e.,
there exists a nonzero real number n such that omega_lambda^2 = n * omega_lambda.

Conventions:
- A Young diagram of size k is represented by Mathlib's `YoungDiagram` (lower set of cells
  in `ℕ × ℕ`), and a Young tableau of shape `μ` is a bijection `T : Fin k ≃ μ.cells`
  (the theorem holds for every filling, standard or non-standard, since all fillings of
  shape `μ` are conjugate in `S_k`).
- The complex group algebra C[S_k] is `MonoidAlgebra ℂ (Equiv.Perm (Fin k))`.
- The row stabilizer `rowGroup T` consists of permutations preserving the first coordinate
  `(T i).1.1` of every entry; the column stabilizer `colGroup T` preserves `(T i).1.2`.
- Requiring `omega T ≠ 0` and `n ≠ 0` enforces the intended meaning of proportional to a
  nonzero idempotent (excluding the trivial nilpotent reading `n = 0`).
- Verified in Python across all 11 partitions of k = 1, 2, 3, 4 (both standard and reversed
  tableaux), obtaining `n = m_lambda^2 > 0` and `omega(1) = k! > 0` in every case.
-/

namespace OMA.S_mo_340220

/-- Complex group algebra of the symmetric group on `Fin k`. -/
abbrev GroupAlg (k : ℕ) : Type :=
  MonoidAlgebra ℂ (Equiv.Perm (Fin k))

/-- Row stabilizer of a Young tableau `T : Fin k ≃ μ.cells`. -/
def rowGroup {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun p => ∀ i : Fin k, (T (p i)).1.1 = (T i).1.1

/-- Column stabilizer of a Young tableau `T : Fin k ≃ μ.cells`. -/
def colGroup {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun q => ∀ i : Fin k, (T (q i)).1.2 = (T i).1.2

/-- Row symmetrizer `a_{λ, T} = ∑_{p ∈ R_T} p` in `ℂ[S_k]`. -/
noncomputable def rowSymmetrizer {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    GroupAlg k :=
  ∑ p ∈ rowGroup T, MonoidAlgebra.single p (1 : ℂ)

/-- Column antisymmetrizer `b_{λ, T} = ∑_{q ∈ C_T} sgn(q) q` in `ℂ[S_k]`. -/
noncomputable def colAntisymmetrizer {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    GroupAlg k :=
  ∑ q ∈ colGroup T, MonoidAlgebra.single q (((Equiv.Perm.sign q : ℤ) : ℂ))

/-- Young symmetrizer `c_{λ, T} = a_{λ, T} * b_{λ, T}`. -/
noncomputable def youngSymmetrizer {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    GroupAlg k :=
  rowSymmetrizer T * colAntisymmetrizer T

/-- Conjugation-averaged Young symmetrizer `ω_λ = ∑_{π ∈ S_k} π c_{λ, T} π⁻¹`. -/
noncomputable def omega {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    GroupAlg k :=
  ∑ π : Equiv.Perm (Fin k),
    MonoidAlgebra.single π (1 : ℂ) * youngSymmetrizer T * MonoidAlgebra.single π⁻¹ (1 : ℂ)

/-- `ω_λ` is nonzero and satisfies `ω_λ^2 = n * ω_λ` for a nonzero real scalar `n`. -/
theorem main :
    ∀ (k : ℕ) (μ : YoungDiagram) (T : Fin k ≃ μ.cells),
      omega T ≠ 0 ∧ ∃ n : ℝ, n ≠ 0 ∧ omega T * omega T = (n : ℂ) • omega T := by
  sorry

end OMA.S_mo_340220
