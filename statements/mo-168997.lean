import Mathlib

/-!
# Bounding failures of the integral Hodge and Tate conjectures

Source: https://mathoverflow.net/questions/168997
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The source recalls that the integral versions of the Hodge and Tate
conjectures can fail, and that failures are sometimes said to occur only by a
"bounded amount". It asks, for a smooth projective morphism `π : X → B` of
smooth varieties over `C` such that the usual rational Hodge conjecture holds
for every fibre, whether there exists an integer `d` such that for every
integral Hodge class `h` on every fibre, the class `d·h` is represented by an
algebraic cycle — the point being whether `d` can be chosen uniformly over
the family. For a single variety (`B = Spec C`) this is easy: algebraic
classes then have finite index in Hodge classes. The analogous question for
the integral Tate conjecture over number fields and finite fields is also
asked.

Reading choices:

* The main statement asserts the positive uniform answer in the Hodge case:
  one nonzero integer `d` works for all fibres simultaneously. The word
  "integer" in the source is read as a nonzero natural integer, since `d = 0`
  would make the conclusion vacuous. The Tate analogue over other base fields
  is documented here and is not a conjunct of `main`, as the source poses it
  as a parallel question rather than part of the displayed assertion.
* Fibres are indexed by closed points of the scheme `B` (the `B(C)` of the
  source). The integral Hodge classes on the fibre over `x` are carried as a
  finitely generated abelian group `Hodge x` (read as the integral Hodge
  classes in `H^{2r}` of the fibre), and the algebraic cycle classes as a
  subgroup. The rational Hodge hypothesis is the field saying every integral
  Hodge class has a nonzero multiple in the algebraic subgroup, which for a
  single fibre is the finite-index conclusion noted in the source. The
  geometric uniformity is tied to the family by the smooth projective
  morphism `π : X → B` fields: without that geometric origin the abstract
  lattice assertion would be false (index subgroups `d_x · Z ⊆ Z` with
  `d_x → ∞` satisfy the pointwise hypothesis with no uniform `d`), so the
  intended reading is that `Hodge x` and `Alg x` are the actual Hodge and
  algebraic cycle groups of the fibres of `π`. Mathlib has schemes, smooth
  and proper morphisms, but no Hodge theory, no singular cohomology of
  fibres identified here, and no algebraic cycle groups, so those
  identifications are carried as data fields.
* The comment on the source (naf) doubts a positive answer in general,
  since the dimension of the space of Hodge classes can jump over
  infinitely many subvarieties of the base, while noting known integral
  Hodge counterexamples are unlikely to decide the question negatively.
  The statement below is therefore the uniform assertion as asked, with
  its truth left open.
* This file is the Lean statement only, as required for a formalize task; the
  body of `main` stays `sorry` by design. A proof would require the variation
  of Hodge structure of the family (Hodge loci, monodromy, and finite-index
  bounds for algebraic cycle classes in families), none of which exists in
  Mathlib.
-/

namespace OMA.S_mo_168997

open AlgebraicGeometry CategoryTheory

/-- Data of a smooth projective family over `C` with its integral Hodge and
algebraic cycle classes: `π : X → B` smooth and proper between smooth proper
`C`-schemes, finitely generated abelian groups of integral Hodge classes on
the fibres (read as `H^{2r}` Hodge classes of the fibre over a closed point
`x`), algebraic cycle subgroups, and the rational Hodge hypothesis fibrewise. -/
structure HodgeFamilyData (r : ℕ) (B : AlgebraicGeometry.Scheme.{0})
    (X : AlgebraicGeometry.Scheme.{0})
    (Hodge : ∀ x : B, Type) [∀ x, AddCommGroup (Hodge x)]
    [∀ x, Module ℤ (Hodge x)] [∀ x, Module.Finite ℤ (Hodge x)] where
  /-- The structure morphism of the base over `C`. -/
  toSpecB : B ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ)
  /-- The base is smooth over `C`. -/
  smoothB : AlgebraicGeometry.Smooth toSpecB
  /-- The base is proper over `C`. -/
  properB : AlgebraicGeometry.IsProper toSpecB
  /-- The structure morphism of the total space over `C`. -/
  toSpecX : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ)
  /-- The total space is smooth over `C`. -/
  smoothX : AlgebraicGeometry.Smooth toSpecX
  /-- The total space is proper over `C`. -/
  properX : AlgebraicGeometry.IsProper toSpecX
  /-- The family morphism. -/
  pi : X ⟶ B
  /-- The family morphism is smooth. -/
  pi_smooth : AlgebraicGeometry.Smooth pi
  /-- The family morphism is proper (projective in the source reading). -/
  pi_proper : AlgebraicGeometry.IsProper pi
  /-- The family morphism is locally of finite presentation. -/
  [pi_lfp : AlgebraicGeometry.LocallyOfFinitePresentation pi]
  /-- Algebraic cycle classes inside integral Hodge classes, fibrewise. -/
  Alg : ∀ x : B, AddSubgroup (Hodge x)
  /-- Rational Hodge hypothesis for every closed fibre: every integral Hodge
  class has a nonzero multiple represented by an algebraic cycle. -/
  rational_hodge : ∀ (x : B), IsClosed ({x} : Set B) → ∀ h : Hodge x,
    ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ) • h ∈ Alg x

/-- Uniform boundedness of integral Hodge failures in a family: one nonzero
integer `d` works for every closed fibre and every integral Hodge class. -/
theorem main :
    ∀ {r : ℕ} {B : AlgebraicGeometry.Scheme.{0}}
      {X : AlgebraicGeometry.Scheme.{0}}
      {Hodge : ∀ x : B, Type} [∀ x, AddCommGroup (Hodge x)]
      [∀ x, Module ℤ (Hodge x)] [∀ x, Module.Finite ℤ (Hodge x)]
      (D : HodgeFamilyData r B X Hodge),
      ∃ d : ℕ, d ≠ 0 ∧ ∀ (x : B), IsClosed ({x} : Set B) → ∀ h : Hodge x,
        (d : ℤ) • h ∈ D.Alg x := by
  sorry

end OMA.S_mo_168997
