import Mathlib

/-!
# Explicit Hilbert symbol formula over unramified extensions of $\mathbb{Q}_2$

Source: https://mathoverflow.net/questions/81133

Let $F$ be a finite unramified extension of $\mathbb{Q}_2$, realized intrinsically via a complete
discrete valuation ring $\mathcal{O}_F$ with finite residue field $k = \mathcal{O}_F / 2\mathcal{O}_F$
of characteristic $2$, uniformizer $2$, and fraction field $F$.

Every nonzero element $a \in F^\times$ admits a unit-uniformizer decomposition
$a = 2^m u$ with $m \in \mathbb{Z}$, $u \in \mathcal{O}_F^\times$, and using the bijectivity of
Frobenius on $k$, elements $r, w, x_0, s \in \mathcal{O}_F$ with
$$u = r^2 (1 + 2 w), \qquad x_0^2 + w = 2 s \quad (\text{after } r^2 \equiv u \pmod 2,\; x_0^2 \equiv w \pmod 2).$$
We prove that the Hilbert symbol $(a, b)_F \in \{1, -1\}$ (defined as $1$ iff $a x^2 + b y^2 = z^2$
has a nontrivial solution in $F^3$) is given explicitly in terms of the $\mathbb{F}_2$-trace
$\operatorname{Tr}_{k/\mathbb{F}_2}$ by:
$$(a, b)_F = 1 \iff \operatorname{Tr}_{k/\mathbb{F}_2}\!\left(m \bar{s}_v + n \bar{s}_u + \bar{w}_u \bar{w}_v\right) = 0.$$
-/

namespace OMA.S_mo_81133

/-- The Hilbert symbol $(a, b)_F \in \{1, -1\}$ over a field $F$, equal to $1$ if and only if
$a x^2 + b y^2 = z^2$ has a nontrivial solution $(x, y, z) \in F^3 \setminus \{(0,0,0)\}$. -/
noncomputable def hilbertSymbol (F : Type*) [Field F] (a b : F) : ℤ :=
  by
    classical
    exact if ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 then 1 else -1

/-- Predicate encoding an explicit unramified 2-adic decomposition of a nonzero element `a : F`:
`a = 2 ^ m * u` with `u = r ^ 2 * (1 + 2 * w)` (`r` a unit) and `x₀ ^ 2 + w = 2 * s`. -/
def IsUnramifiedDecomp (O F : Type*) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F]
    (a : F) (m : ℤ) (u : Oˣ) (r w x₀ s : O) : Prop :=
  a = (2 : F) ^ m * algebraMap O F (u : O) ∧
  IsUnit r ∧
  IsLocalRing.residue O (r ^ 2) = IsLocalRing.residue O (u : O) ∧
  (u : O) = r ^ 2 * (1 + 2 * w) ∧
  IsLocalRing.residue O (x₀ ^ 2) = IsLocalRing.residue O w ∧
  x₀ ^ 2 + w = 2 * s

/-- Explicit formula for the Hilbert symbol `(a, b)_F` over any finite unramified extension
`F` of `ℚ₂` (represented by its complete DVR `O` with uniformizer `2` and finite residue field
`k = O / 2O`): every `a ≠ 0` admits an unramified decomposition, and for any such decompositions of
`a` and `b`, `(a, b)_F = 1` iff `Tr_{k/𝔽₂}(m * s_v + n * s_u + w_u * w_v) = 0`. -/
theorem main :
    ∀ (O F : Type)
      [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
      [Finite (IsLocalRing.ResidueField O)]
      (h2 : Irreducible (2 : O))
      [Field F] [Algebra O F] [IsFractionRing O F],
        (∀ a : F, a ≠ 0 → ∃ m : ℤ, ∃ u : Oˣ, ∃ r w x₀ s : O,
          IsUnramifiedDecomp O F a m u r w x₀ s) ∧
        (∀ [Algebra (ZMod 2) (IsLocalRing.ResidueField O)]
          (a b : F) (m n : ℤ) (u v : Oˣ) (r_u w_u x_u s_u r_v w_v x_v s_v : O),
          IsUnramifiedDecomp O F a m u r_u w_u x_u s_u →
          IsUnramifiedDecomp O F b n v r_v w_v x_v s_v →
          hilbertSymbol F a b =
            if Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
              ((m : ZMod 2) • IsLocalRing.residue O s_v +
                (n : ZMod 2) • IsLocalRing.residue O s_u +
                IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0
            then 1 else -1) := by
  sorry

end OMA.S_mo_81133
