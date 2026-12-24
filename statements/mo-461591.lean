import Mathlib

/-!
# Infinitely divisible elements in Picard-type abelian groups

Source: https://mathoverflow.net/questions/461591
Claim location: Comments [1] (by naf), [0] (torsion remark), and [0] (by Jason Starr).

In analyzing Voevodsky's proof of Theorem 3.1 (which assumes X is reduced and nonsingular in
codimension 1), the comments establish:
- For singular curves (nodal, cuspidal), Pic^0 is G_m or G_a, which contain nonzero infinitely
  divisible elements (and even nonzero infinitely divisible torsion elements in C^* or Q/Z),
  so nonsingularity in codimension 1 is genuinely necessary.
- When X is normal, Pic(X) injects into Cl(X), removing a divisor from a smooth compactification
  gives a surjection from the finitely generated group Pic(X') onto Pic(X) (and extensions by
  finitely generated kernels remain finitely generated), and every finitely generated abelian
  group contains no nonzero infinitely divisible elements.

Conventions mapped to Mathlib:
- `IsInfDivisible x` means `∀ n : ℕ, 1 ≤ n → ∃ y, n • y = x` (additive group).
- `IsInfDivisibleMul x` means `∀ n : ℕ, 1 ≤ n → ∃ y, y ^ n = x` (multiplicative group).
- `HasNoNonzeroInfDiv G` means `∀ x : G, IsInfDivisible x → x = 0`.
- `HasNoNonzeroInfDivTorsion G` restricts to torsion elements `∃ m ≥ 1, m • x = 0`.
- `AddGroup.FG G` is Mathlib's finitely generated abelian group class.

What is formalized:
1. Every finitely generated abelian group `G` satisfies `HasNoNonzeroInfDiv G` (via the structure
   theorem `AddCommGroup.equiv_free_prod_directSum_zmod`), hence also `HasNoNonzeroInfDivTorsion G`.
2. Stability matching comment [1]:
   - Injectivity (modeling `Pic(X) ↪ Cl(X)` for normal `X`): if `f : G →+ H` is injective and
     `HasNoNonzeroInfDiv H`, then `HasNoNonzeroInfDiv G`.
   - Surjectivity from a finitely generated group (modeling `Pic(X') ↠ Pic(X)` when removing a
     divisor): if `f : G →+ H` is surjective and `AddGroup.FG G`, then `AddGroup.FG H` and
     `HasNoNonzeroInfDiv H`.
   - Extensions of finitely generated groups (modeling `0 → K → G → Q → 0` with `K, Q` f.g.):
     if `f : G →+ Q` is surjective with `AddGroup.FG f.ker` and `AddGroup.FG Q`, then
     `AddGroup.FG G` and `HasNoNonzeroInfDiv G`.
   - Preservation of `IsInfDivisible` under arbitrary `AddMonoidHom`s.
3. Necessity of nonsingularity in codimension 1 (Jason Starr's comment [0] and the torsion remark):
   - Cuspidal type: for every field `k` of characteristic `0` (in particular `ℚ`), every nonzero
     element `x : k` is infinitely divisible in `(k, +)`, so `¬ HasNoNonzeroInfDiv k`.
   - Nodal type over `ℂ`: every `z : ℂˣ` is infinitely divisible in `ℂˣ` (via `Complex.exp` and
     `Complex.log`), and `-1 : ℂˣ` is a nontrivial element of order `2` that is infinitely
     divisible (refuting even the torsion-free statement for singular curves).
   - Pure torsion witness: in `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` (i.e. `ℚ/ℤ`), the class of
     `1/2` is nonzero, `2`-torsion, and infinitely divisible, so
     `¬ HasNoNonzeroInfDivTorsion (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`.
4. Contrast: `HasNoNonzeroInfDiv ℤ` and `∀ d : ℕ, 1 ≤ d → HasNoNonzeroInfDiv (ZMod d)`, and
   for any field `k` with `[CharP k p]` (`p` prime), `HasNoNonzeroInfDivTorsion k` fails only via
   `0`? Actually in char `p`, `(k, +)` has no nonzero `p`-divisible element (`p • y = 0`), so
   `¬ IsInfDivisible (1 : k)` — proving characteristic `0` matters for the additive group `G_a`.

Not formalized: Voevodsky's Theorem 3.1 on etale topoi, resolution of singularities, or the
Mordell-Weil theorem showing `Pic(X')` is finitely generated for a smooth projective variety over
a finitely generated field over `ℚ`.

Credit: @yhay81
-/

namespace OMA.S_mo_461591

/-- An element of an additive abelian group is infinitely divisible if it is divisible by every `n ≥ 1`. -/
def IsInfDivisible {G : Type} [AddCommGroup G] (x : G) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ y : G, n • y = x

/-- An element of a multiplicative abelian group is infinitely divisible if it has an `n`-th root for every `n ≥ 1`. -/
def IsInfDivisibleMul {G : Type} [CommGroup G] (x : G) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ y : G, y ^ n = x

/-- No nonzero element of `G` is infinitely divisible. -/
def HasNoNonzeroInfDiv (G : Type) [AddCommGroup G] : Prop :=
  ∀ x : G, IsInfDivisible x → x = 0

/-- No nonzero torsion element of `G` is infinitely divisible. -/
def HasNoNonzeroInfDivTorsion (G : Type) [AddCommGroup G] : Prop :=
  ∀ x : G, IsInfDivisible x → (∃ m : ℕ, 1 ≤ m ∧ m • x = 0) → x = 0

/-- `ℚ/ℤ` as an additive quotient group. -/
abbrev QModZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

theorem main : (∀ (G : Type) [AddCommGroup G], AddGroup.FG G → HasNoNonzeroInfDiv G ∧ HasNoNonzeroInfDivTorsion G) ∧ (∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (f : G →+ H), Function.Injective f → HasNoNonzeroInfDiv H → HasNoNonzeroInfDiv G) ∧ (∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (f : G →+ H), Function.Surjective f → AddGroup.FG G → AddGroup.FG H ∧ HasNoNonzeroInfDiv H) ∧ (∀ (G Q : Type) [AddCommGroup G] [AddCommGroup Q] (f : G →+ Q), Function.Surjective f → AddGroup.FG f.ker → AddGroup.FG Q → AddGroup.FG G ∧ HasNoNonzeroInfDiv G) ∧ (∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (x : G), IsInfDivisible x → IsInfDivisible (f x)) ∧ (∀ (k : Type) [Field k] [CharZero k], (∀ x : k, IsInfDivisible x) ∧ ¬ HasNoNonzeroInfDiv k) ∧ ((∀ z : ℂˣ, IsInfDivisibleMul z) ∧ (-1 : ℂˣ) ≠ 1 ∧ (-1 : ℂˣ) ^ 2 = 1 ∧ IsInfDivisibleMul (-1 : ℂˣ)) ∧ (∃ x : QModZ, x ≠ 0 ∧ 2 • x = 0 ∧ IsInfDivisible x ∧ ¬ HasNoNonzeroInfDivTorsion QModZ) ∧ (HasNoNonzeroInfDiv ℤ ∧ (∀ d : ℕ, 1 ≤ d → HasNoNonzeroInfDiv (ZMod d)) ∧ (∀ (k : Type) [Field k] (p : ℕ), Nat.Prime p → CharP k p → ¬ IsInfDivisible (1 : k))) := by sorry

end OMA.S_mo_461591
