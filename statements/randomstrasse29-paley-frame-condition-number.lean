import Mathlib

/-!
# Uniform condition numbers beyond the square-root scale for the Paley frame

Source: https://arxiv.org/html/2603.29571v1#S12 (Entry 12, Conjecture 29, in the uniform
condition-number form of the Left to Solve statement)

Conjecture 29 (A. S. Bandeira, Randomstrasse101: Open Problems of 2025): the Paley equiangular
tight frame construction satisfies the restricted isometry property beyond the square-root
bottleneck. In other words, there exists ε > 0 such that, for m ∼ p^(1/2+ε), any matrix formed by
picking m (distinct) vectors in the Paley ETF has condition number bounded by a constant
independent of p.

For a prime p ≡ 1 (mod 4) the Paley ETF is a set of p + 1 unit vectors in ℂ^((p+1)/2): the columns
of the discrete Fourier matrix restricted to the rows indexed by the squares of 𝔽_p and scaled,
together with a canonical basis column ∞. Its Gram matrix is the real matrix G_p = I + S_p / √p
(Bandeira, Mixon, Moreira, arXiv 1410.6457, Section 2: the first row has entries 1/√p, and
equation (4) gives the entries between finite indices), where S_p is the real symmetric matrix
indexed by 𝔽_p ∪ {∞} with zero diagonal, (S_p)_{a,b} = χ(a - b) for distinct finite indices a, b,
χ the quadratic character of 𝔽_p, and (S_p)_{a,∞} = (S_p)_{∞,a} = 1 for every finite index a.
The condition number of the vectors indexed by a set T is √(λ_max(G_p[T,T]) / λ_min(G_p[T,T])),
and it is finite exactly when G_p[T,T] is positive definite.

The site form asks: do there exist 0 < ε < 1/2 and 1 ≤ K < ∞ such that, for all sufficiently large
primes p ≡ 1 (mod 4) and every set T of ⌊p^(1/2+ε)⌋ indices, the principal submatrix G_p[T,T] is
positive definite and λ_max(G_p[T,T]) / λ_min(G_p[T,T]) ≤ K²?

Conventions:
- The yes/no question is stated in the positive, the answer that Conjecture 29 conjectures.
- 𝔽_p ∪ {∞} is `Option (ZMod p)`: `none` is ∞ and `some a` is a ∈ 𝔽_p. Primality of p is the
  instance argument `Fact p.Prime`, so `ZMod p` is the field 𝔽_p.
- χ is Mathlib's `quadraticChar (ZMod p)` (the Legendre symbol), cast to ℝ.
- For `T : Finset (Option (ZMod p))`, G_p[T,T] is `(paleyGram p).submatrix (↑) (↑)`, the real
  matrix indexed by the elements of T.
- Positive definite is `Matrix.PosDef`; the eigenvalues are `Matrix.IsHermitian.eigenvalues` of
  that matrix, which is Hermitian by positive definiteness. λ_max / λ_min ≤ K² is written as: every
  eigenvalue is at most K² times every eigenvalue, the same condition since all are positive.
- m ∼ p^(1/2+ε) is m = ⌊p^(1/2+ε)⌋ as in the site form (`Nat.floor` of a real power of p).
- All sufficiently large p: there is P such that the claim holds for every such prime p ≥ P.
- ε < 1/2 is part of the site form: it keeps ⌊p^(1/2+ε)⌋ below p + 1, so sets T of that size exist
  and the claim is not vacuous. Any K that works has K² ≥ 1, so the bound 1 ≤ K costs nothing.

Not stated here: the restricted isometry property wording (with an isometry constant δ) in the
first sentence of Conjecture 29; the statement follows its in-other-words condition-number form.

Credit: @cenyejinxi
-/

namespace OMA.S_randomstrasse29_paley_frame_condition_number

/-- The real matrix S_p indexed by 𝔽_p ∪ {∞} = `Option (ZMod p)` (`none` is ∞): zero diagonal,
χ(a - b) at distinct finite indices a, b, and 1 between ∞ and a finite index. It is symmetric
when p ≡ 1 (mod 4), the only case used in `main`, since then χ(-1) = 1. -/
noncomputable def paleyS (p : ℕ) [Fact p.Prime] :
    Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => if a = b then 0 else ((quadraticChar (ZMod p) (a - b) : ℤ) : ℝ)

/-- The real Gram matrix G_p = I + S_p / √p of the Paley equiangular tight frame. -/
noncomputable def paleyGram (p : ℕ) [Fact p.Prime] :
    Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ :=
  1 + (Real.sqrt p)⁻¹ • paleyS p

theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], p % 4 = 1 →
        ∀ T : Finset (Option (ZMod p)), T.card = ⌊(p : ℝ) ^ (1 / 2 + ε)⌋₊ →
          ∃ hA : ((paleyGram p).submatrix ((↑) : T → Option (ZMod p)) (↑)).PosDef,
            ∀ i j, hA.isHermitian.eigenvalues i ≤ K ^ 2 * hA.isHermitian.eigenvalues j := by
  sorry

end OMA.S_randomstrasse29_paley_frame_condition_number
