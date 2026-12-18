import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# MathOverflow 431773: Unbounded Selmer Ranks in Quadratic Twist Families

For the congruent number elliptic curve $E / \mathbb{Q} : y^2 = x^3 - x$ and its
quadratic twists $E^{(d)} : y^2 = x^3 - d^2 x$ ($d \ge 1$ squarefree), the
$2$-isogeny $\phi : E^{(d)} \to E'^{(d)}$ ($E'^{(d)} : Y^2 = X^3 + 4 d^2 X$)
has Selmer group $\mathrm{Sel}^{(\phi)}(E^{(d)} / \mathbb{Q}) \subset \mathbb{Q}^\times / (\mathbb{Q}^\times)^2$
consisting of square classes $b$ whose homogeneous space
$$C_b^{(d)} : b w^2 = b^2 u^4 + 4 d^2 v^4$$
is locally soluble over $\mathbb{R}$ and over $\mathbb{Q}_p$ for every prime $p$.

Since $\mathrm{Sel}^{(\phi)}(E^{(d)} / \mathbb{Q})$ maps into the full $2$-Selmer group
$\mathrm{Sel}_2(E^{(d)} / \mathbb{Q})$ with kernel of order at most $2$, exhibiting
arbitrarily large $\mathbb{F}_2$-subgroups of $\mathrm{Sel}^{(\phi)}(E^{(d)} / \mathbb{Q})$
proves that the $2$-Selmer ranks of the quadratic twist family $\{E^{(d)}\}$ are unbounded.
-/

namespace OMA.S_mo_431773

/-- A nonzero integer `b` represents an element of the `2`-isogeny Selmer group
`Sel^(φ)(E^(d)/ℚ)` for the quadratic twist `E^(d) : y^2 = x^3 - d^2 x` when the
homogeneous space `b w^2 = b^2 u^4 + 4 d^2 v^4` is soluble over `ℝ` (`0 < b`) and
admits a primitive solution modulo `p^k` for every prime `p` and every `k : ℕ`. -/
def IsInTwoIsogenySelmer (d : ℕ) (b : ℤ) : Prop :=
  0 < b ∧
  ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ,
    ∃ u v w : ℤ, ¬((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) ∧
      (p : ℤ) ^ k ∣ (b * w ^ 2 - b ^ 2 * u ^ 4 - 4 * (d : ℤ) ^ 2 * v ^ 4)

/-- Two integers represent distinct classes in `ℚˣ / (ℚˣ)²` when their product is
not a square in `ℤ`. -/
def DistinctModSquares (a b : ℤ) : Prop :=
  ¬ ∃ m : ℤ, a * b = m ^ 2

/-- For the elliptic curve `E : y^2 = x^3 - x` over `ℚ`, the `2`-isogeny Selmer
group `Sel^(φ)(E^(d)/ℚ)` (and hence `Sel_2(E^(d)/ℚ)`) has unbounded `𝔽₂`-rank across
quadratic twists `E^(d)` by squarefree positive integers `d`: for every `N : ℕ`,
there is a squarefree `d > 0` and an `𝔽₂`-subgroup `S` of `Sel^(φ)(E^(d)/ℚ)` of
size at least `2 ^ N`. -/
theorem main :
    ∀ N : ℕ, ∃ d : ℕ, Squarefree d ∧ 0 < d ∧
      ∃ S : Finset ℤ,
        2 ^ N ≤ S.card ∧
        (∀ b ∈ S, IsInTwoIsogenySelmer d b) ∧
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → DistinctModSquares a b) ∧
        (∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, ∃ g : ℤ, g ≠ 0 ∧ a * b = c * g ^ 2) := by
  sorry

end OMA.S_mo_431773
