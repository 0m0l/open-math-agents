import Mathlib

/-!
# Rational points on the Fermat quintic surface

Source: https://mathoverflow.net/questions/484861
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

The question: let `V : X₀⁵ + X₁⁵ + X₂⁵ + X₃⁵ = 0` be the Fermat quintic surface in `ℙ³`. It is a
smooth surface of general type. Hindry and Silverman (Diophantine Geometry: An Introduction,
GTM 201, Springer 2000, Section F.5.2 on the Bombieri–Lang conjecture) record that `V` is not known
to satisfy the Bombieri–Lang conjecture, i.e. it is not known whether `V` has only finitely many
rational points outside its rational and elliptic curves. Has this been answered? (The asker also
mentions the surfaces `X₀ᵈ + X₁ᵈ = X₂ᵈ + X₃ᵈ`, `d ≥ 6`; that side question is not stated here.)

We state the Bombieri–Lang prediction for `V` over `ℚ`: the rational points of `V` are not
Zariski dense in `V`, i.e. some homogeneous polynomial with rational coefficients that does not
vanish identically on `V` vanishes at every rational point of `V`.

Why this is the question asked. For a surface, a proper Zariski closed subset is a finite union of
curves and points. If `V(ℚ)` lies in such a set, each curve component carrying infinitely many
rational points is geometrically irreducible and, by Faltings' theorem applied to its
normalization, has geometric genus `0` or `1`; so all but finitely many rational points lie on
finitely many rational or elliptic curves, which is the Hindry–Silverman formulation. Conversely,
finitely many curves plus finitely many points form a proper closed subset. (This is the weak form
of the conjecture for surfaces, as on the Wikipedia page Bombieri–Lang conjecture.)

Status: no answer. Comments by J. Silverman (as far as he knows Bombieri–Lang is not known for these
surfaces over `ℚ`; it follows from a suitable abcd-conjecture) and S. Y. Xiao (no single case of
Bombieri–Lang has been proved; the state of knowledge has not improved since the book). A general
hypersurface form of the conjecture is in the open formal-conjectures PR 5314 (not merged).

Known curves and points. `V` contains exactly `75 = 3·5²` lines (Schütt, Shioda, van Luijk, Lines
on Fermat surfaces, J. Number Theory 130 (2010) 1939–1963; also Ciliberto–Zaidenberg,
arXiv:1910.11423, Section 2); exactly three are defined over `ℚ`, namely `X₀ = -X₁, X₂ = -X₃` and
the two others obtained by permuting the indices. We know of no rational point off these three
lines. Points with a zero coordinate are on them by Fermat's Last Theorem for exponent `5`. A
search of all integer points with `|Xᵢ| ≤ 600` (meet in the middle on `a⁵ + b⁵`) found no other
point; the same code finds `59⁴ + 158⁴ = 133⁴ + 134⁴` for exponent `4`. A complete list of the
curves of geometric genus `≤ 1` on `V` is not known to us, which is why the statement does not
name the exceptional curves and only asks for some proper closed subset.

Conventions:
* A rational point of `ℙ³` is represented by a nonzero vector `x : Fin 4 → ℚ`; `RatPoints f` is
  the set of such vectors with `f(x) = 0`. It is closed under nonzero scaling.
* `V(ℚ)` is not Zariski dense in `V` iff there is a homogeneous `g ∈ ℚ[X₀, …, X₃]` vanishing on
  `V(ℚ)` and not vanishing on all of `V(ℚ̄)`. Since `fermat` is
  irreducible over `ℚ̄` (a smooth surface in `ℙ³`), by the Nullstellensatz the second condition
  is exactly `¬ fermat ∣ g`; divisibility over `ℚ` and over `ℚ̄` agree.
* Taking `g` with rational coefficients loses nothing: the Zariski closure of `V(ℚ)` is defined
  over `ℚ`. Homogeneity of `g` also loses nothing (each homogeneous part of `g` vanishes on the
  scaling-closed set `RatPoints fermat`, and `fermat` divides `g` iff it divides every part).
* Sanity: `g = (X₀ + X₁)(X₀ + X₂)(X₀ + X₃)` vanishes on the three rational lines; using this `g`
  would be the much stronger (also open) claim that `V(ℚ)` consists of those lines only.
-/

namespace OMA.S_mo_484861

open MvPolynomial

/-- The Fermat quintic form `X₀⁵ + X₁⁵ + X₂⁵ + X₃⁵` over `ℚ`. -/
noncomputable def fermat : MvPolynomial (Fin 4) ℚ :=
  X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5 + X 3 ^ 5

/-- Nonzero rational vectors on which `f` vanishes: the rational points of the projective
hypersurface `f = 0`, each represented by all of its nonzero scalings. -/
def RatPoints (f : MvPolynomial (Fin 4) ℚ) : Set (Fin 4 → ℚ) :=
  {x | x ≠ 0 ∧ eval x f = 0}

/-- Bombieri–Lang for the Fermat quintic surface over `ℚ`: some homogeneous rational polynomial
not divisible by `fermat` (so not vanishing identically on the surface) vanishes at every rational
point of the surface; i.e. the rational points are not Zariski dense. -/
theorem main :
    ∃ g : MvPolynomial (Fin 4) ℚ, (∃ e : ℕ, g.IsHomogeneous e) ∧ ¬ fermat ∣ g ∧
      ∀ x ∈ RatPoints fermat, eval x g = 0 := by
  sorry

end OMA.S_mo_484861
