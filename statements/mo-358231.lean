import Mathlib

/-!
# Hecke correspondence and the trace map of differential forms

Source: https://mathoverflow.net/questions/358231
Credit: @TeranUpchurch

Let `k` be a field and `X`, `Y`, `Z` smooth geometrically connected
curves over `k`, with finite morphisms `f : Z -> X` (separable) and
`g : Z -> Y`. The source defines `f_*` on global differential forms
generically: at the generic points `xi` of `X` and `zeta` of `Z` one
has `Omega_{Z,zeta} = Omega_{X,xi} (x)_{k(X)} k(Z)`, and `f_*` is the
composite of restriction to the generic point with `1 (x) tr` for the
field trace `tr : k(Z) -> k(X)`. The source then asks two things, and
the precise assertions encoded here are exactly those two:

1. Why does this generically defined `f_*` factor through
   `Gamma(X, Omega_X)`, i.e. why is there a Hecke operator
   `f_* o g^* : Gamma(Y, Omega_Y) -> Gamma(X, Omega_X)` extending the
   generic formula? The source asks for an elementary proof using
   that the curves have dimension one, its reference being Zannier,
   A note on traces of differential forms.
2. Is this `f_*` the Serre dual of the pullback
   `H^1(X, O_X) -> H^1(Z, O_Z)`, and how does one show the two maps
   agree (adjointness for the Serre pairings)?

Reading choices, following the literature and the comments on the
source page:
* The MathOverflow page has no answers. Its comments record Jason
  Starr's correction that Zannier's article is incorrect in general:
  for singular `X`/higher-dimensional targets the generic trace need
  not be regular (counterexample in Stacks Project, Section 50.19,
  Example 50.19.1; de Jong-Starr erratum). Smoothness of `X` and `Z`
  is therefore essential and is encoded by taking the data below in
  the smooth case, where the trace on forms exists: for curves via
  Serre, Algebraic Groups and Class Fields, and in general for a
  finite syntomic morphism via the trace maps
  `Theta^p : f_* Omega^p_Z -> Omega^p_X` of Stacks Project, Section
  50.19 (Lemma 50.19.2, Proposition 50.19.3), whose degree-zero part
  is the ring trace and whose generic behaviour is `1 (x) tr`.
  The field `theta` below is the global-sections map of that
  `Theta^1`; `theta_generic` is its defining generic formula.
* For assertion 2, `f_*` being Serre dual to `H^1` pullback is the
  compatibility of Grothendieck's trace on dualizing sheaves with
  pullback on functions (e.g. Proposition 4.5 of Canonical integral
  structures on the de Rham cohomology of curves: the trace
  `rho_* omega_X -> omega_Y` is dual to `O_Y -> rho_* O_X`). The
  field `hpair` is that compatibility for `theta`, i.e. the
  adjointness of `f_*` and `H^1` pullback for the Serre pairings.
  The pairings are named data fields; in the intended (proper)
  reading they are the Serre cup-product-and-trace pairings
  `Gamma(curve, Omega) x H^1(curve, O) -> k`. The source is set in
  the Hecke/modular-forms context, where the curves are the usual
  proper modular curves; no perfectness/nondegeneracy of the
  pairings is asserted in the fields, only the adjointness identity
  that assertion 2 asks about.
* `D^-`-style restrictions are not needed here: `Gamma(-, Omega)`
  and `H^1(-, O)` are the named spaces `GZ`/`GX` and `H1Z`/`H1X`.
  The separability hypothesis on `f` is the finite separable field
  extension instance on function fields `KX = k(X)`, `KZ = k(Z)`;
  it is what makes `Omega_{Z,zeta} = Omega_{X,xi} (x)_{KX} KZ` and
  `1 (x) tr` available. The morphism `g` is not assumed separable,
  as in the source.
* Mathlib has no smooth curves, sheaves of differentials on curves,
  global sections into generic stalks as a packaged theory here, or
  Serre duality, so these are named data fields in `TraceFormData`
  with the intended reading stated on each field, following the
  style of the other formalizations. The conclusions are the two
  source assertions assembled for the Hecke composite
  `f_* o g^*`: it exists on global forms with the generic formula,
  and it is adjoint to `H^1` pullback along `f` (after `g^*`) for
  the Serre pairings.

Used below: `Algebra.trace KX KZ : KZ -> KX` is Mathlib's field
trace (RingTheory/Trace/Defs), and the source's `1 (x) tr` is
`TensorProduct.map LinearMap.id (Algebra.trace KX KZ)` followed by
`TensorProduct.rid`.
-/

namespace OMA.S_mo_358231

open TensorProduct

/-- The generic trace of the source: under the identification
`OmegaZ = OmegaX (x)_{KX} KZ`, the map `1 (x) tr` from `OmegaZ` to
`OmegaX`, where `tr` is the field trace of `KZ/KX`. -/
noncomputable def genTrace {KX KZ ΩX ΩZ : Type*} [Field KX] [Field KZ]
    [Algebra KX KZ] [AddCommGroup ΩX] [Module KX ΩX]
    [AddCommGroup ΩZ] [Module KX ΩZ]
    (genIso : ΩZ ≃ₗ[KX] ΩX ⊗[KX] KZ) : ΩZ →ₗ[KX] ΩX :=
  (TensorProduct.rid KX ΩX).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (Algebra.trace KX KZ)).comp
      genIso.toLinearMap)

/-- Data of the source question, in the intended reading: `k` is the
base field, `KX = k(X)` and `KZ = k(Z)` are function fields with
`KZ/KX` finite separable (the morphism `f` separable), `GX`, `GY`,
`GZ` are `Gamma(X, Omega_X)`, `Gamma(Y, Omega_Y)`,
`Gamma(Z, Omega_Z)`, `ΩX`, `ΩY`, `ΩZ` are the generic differentials
`Omega_{X,xi}`, `Omega_{Y,eta}`, `Omega_{Z,zeta}`, `H1X`, `H1Z` are
`H^1(X, O_X)` and `H^1(Z, O_Z)`. The module instances on the generic
spaces are the compatible ones of the intended reading. -/
structure TraceFormData
    (k KX KZ GX GY GZ ΩX ΩY ΩZ H1X H1Z : Type*)
    [Field k] [Field KX] [Field KZ]
    [Algebra k KX] [Algebra k KZ] [Algebra KX KZ] [IsScalarTower k KX KZ]
    [Algebra.IsSeparable KX KZ] [FiniteDimensional KX KZ]
    [AddCommGroup GX] [Module k GX]
    [AddCommGroup GY] [Module k GY]
    [AddCommGroup GZ] [Module k GZ]
    [AddCommGroup H1X] [Module k H1X]
    [AddCommGroup H1Z] [Module k H1Z]
    [AddCommGroup ΩX] [Module KX ΩX] [Module k ΩX] [IsScalarTower k KX ΩX]
    [AddCommGroup ΩY] [Module k ΩY]
    [AddCommGroup ΩZ] [Module KZ ΩZ] [Module KX ΩZ] [Module k ΩZ]
    [IsScalarTower KX KZ ΩZ] [IsScalarTower k KZ ΩZ] [IsScalarTower k KX ΩZ]
    where
  /-- Restriction of a global form on `X` to the generic point. -/
  inclX : GX →ₗ[k] ΩX
  /-- Restriction of a global form on `Y` to the generic point. -/
  inclY : GY →ₗ[k] ΩY
  /-- Restriction of a global form on `Z` to the generic point. -/
  inclZ : GZ →ₗ[k] ΩZ
  /-- The identification `Omega_{Z,zeta} = Omega_{X,xi} (x)_{k(X)} k(Z)`
  at the generic points, using separability of `f`. -/
  genIso : ΩZ ≃ₗ[KX] ΩX ⊗[KX] KZ
  /-- Generic pullback of differentials along `g : Z -> Y`. -/
  gGen : ΩY →ₗ[k] ΩZ
  /-- Pullback `g^*` of global forms along `g`. -/
  gstar : GY →ₗ[k] GZ
  /-- The trace `f_*` on global forms: global sections of the
  finite-syntomic trace map `Theta^1 : f_* Omega_Z -> Omega_X`. -/
  theta : GZ →ₗ[k] GX
  /-- Pullback on `H^1` of structure sheaves along `f`, the map
  `H^1(X, O_X) -> H^1(Z, O_Z)` of assertion 2. -/
  fH1 : H1X →ₗ[k] H1Z
  /-- The Serre pairing `Gamma(X, Omega_X) x H^1(X, O_X) -> k`. -/
  pairX : GX →ₗ[k] H1X →ₗ[k] k
  /-- The Serre pairing `Gamma(Z, Omega_Z) x H^1(Z, O_Z) -> k`. -/
  pairZ : GZ →ₗ[k] H1Z →ₗ[k] k
  /-- `theta` extends the generic trace of the source: restricting
  `f_*` of a global form to the generic point of `X` is
  `(1 (x) tr)` of its generic form on `Z`. This is the factorization
  through `Gamma(X, Omega_X)` of assertion 1, at the level of the
  sheaf trace `Theta^1`. -/
  theta_generic : ∀ ω : GZ,
    inclX (theta ω) = genTrace genIso (inclZ ω)
  /-- Generic pullback is the restriction of global pullback by `g`. -/
  hgGen : ∀ η : GY, inclZ (gstar η) = gGen (inclY η)
  /-- `f_*` is Serre dual to `H^1` pullback along `f`: adjointness
  for the Serre pairings, the compatibility of Grothendieck's trace
  with pullback on functions. This is assertion 2 for `theta`. -/
  hpair : ∀ (ω : GZ) (α : H1X), pairX (theta ω) α = pairZ ω (fH1 α)

/-- The Hecke operator `f_* o g^*` exists on global differential
forms, extends the generic formula `(1 (x) tr)` composed with
generic pullback by `g`, and is adjoint to `H^1` pullback along `f`
after `g^*` for the Serre pairings. -/
theorem main :
    ∀ {k KX KZ GX GY GZ ΩX ΩY ΩZ H1X H1Z : Type*}
      [Field k] [Field KX] [Field KZ]
      [Algebra k KX] [Algebra k KZ] [Algebra KX KZ] [IsScalarTower k KX KZ]
      [Algebra.IsSeparable KX KZ] [FiniteDimensional KX KZ]
      [AddCommGroup GX] [Module k GX]
      [AddCommGroup GY] [Module k GY]
      [AddCommGroup GZ] [Module k GZ]
      [AddCommGroup H1X] [Module k H1X]
      [AddCommGroup H1Z] [Module k H1Z]
      [AddCommGroup ΩX] [Module KX ΩX] [Module k ΩX] [IsScalarTower k KX ΩX]
      [AddCommGroup ΩY] [Module k ΩY]
      [AddCommGroup ΩZ] [Module KZ ΩZ] [Module KX ΩZ] [Module k ΩZ]
      [IsScalarTower KX KZ ΩZ] [IsScalarTower k KZ ΩZ] [IsScalarTower k KX ΩZ]
      (D : TraceFormData k KX KZ GX GY GZ ΩX ΩY ΩZ H1X H1Z),
      ∃ H : GY →ₗ[k] GX,
        H = LinearMap.comp D.theta D.gstar ∧
        (∀ η : GY,
          D.inclX (H η) = genTrace D.genIso (D.gGen (D.inclY η))) ∧
        ∀ (η : GY) (α : H1X),
          D.pairX (H η) α = D.pairZ (D.gstar η) (D.fH1 α) := by
  sorry

end OMA.S_mo_358231
