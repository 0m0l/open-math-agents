import Mathlib

/-!
# Derived pullback of quasi-coherent complexes between algebraic stacks

Source: https://mathoverflow.net/questions/76583
Credit: @TeranUpchurch

The source asks, for Artin algebraic stacks `X` and `Y` and a morphism
`f : X -> Y`, whether a derived pullback functor
`Lf^* : D^-_{qcoh}(Y) -> D^-_{qcoh}(X)` exists on the bounded-above
derived categories themselves, or whether Olsson's construction on
categories of projective systems (built from the truncated functors
`tau_{>=a} Lf^*`, left adjoint to `Rf_*` on bounded-below pieces) is the
best possible. The source suggests replacing the lisse-etale site by
the big etale site, because `f` does induce a morphism of big etale
topoi.

Reading choices, following the literature that answers the question:
* The MathOverflow page has no answers and no comments. The affirmative
  answer is in the Stacks Project: Tag 07BD, Proposition 104.7.1, says
  derived pullback of complexes with quasi-coherent cohomology exists
  in general for a morphism of algebraic stacks, constructed on the
  big site; Tag 104.5, Lemma 104.5.3, says the resulting category
  `D_{QCoh}` agrees with Olsson's lisse-etale definition. The
  Stacks Project blog post of 2011-10-16 states the same construction
  and isolates the key input: a left adjoint `L^*` to the quotient
  functor `q_Y`, whence `Lf^* = q_X` after `f^*` after `L^*`.
  Hall-Rydh, Perfect complexes on algebraic stacks (arXiv:1405.1887),
  Section 1, gives the same functor `Lf^*_{qc}` by cohomological
  descent, with `H^0(Lf^*_{qc} M[0])` isomorphic to `f^* M` for a
  quasi-coherent sheaf `M`.
* Accordingly the precise assertion encoded is: for the big-site data
  of `(X, Y, f)` there is a functor on the bounded-above quasi-coherent
  derived categories themselves (not only on projective systems),
  equal to the composite `q_X` after the big-site pullback `f^*`
  after the colocalisation `L^*`, and restricting on quasi-coherent
  sheaves to `f^*` at the level of `H^0`.
* `D^-` is read as bounded above: cohomology vanishing in large
  positive degrees, the restriction of the unbounded categories of
  the references. The big fppf and big etale models are equivalent
  for this purpose (Stacks Tag 104.5, Lemma 104.5.2); the encoding
  uses the Stacks big-site model `D_{LQCoh^{fbc}}` and its Verdier
  quotient by parasitic complexes.
* Mathlib has no algebraic stacks, lisse-etale or big etale sites,
  quasi-coherent derived categories, or parasitic complexes, so the
  associated categories and functors for `(X, Y, f)` are named data
  fields in `BigSiteData`, with the intended reading in each field.
  The fields that only a stack can supply are exactly the cited
  inputs: the big-site pullback preserves locally quasi-coherent
  modules with flat base change (Cohomology of Stacks, Proposition
  103.8.1), the quotient functor has the left adjoint given by the
  flat/fppf comparison `Lg!` (Stacks Lemma 104.5.4, Remark 104.5.5),
  and the `H^0` computation for sheaves (Hall-Rydh Section 1).
  The conclusion is the assembly of those inputs into a functor
  defined on `D^-_{qcoh}` itself.
-/

namespace OMA.S_mo_76583

open CategoryTheory

/-- Big-site data of a morphism `f : X -> Y` of Artin algebraic stacks,
in the intended reading: `PreY` and `PreX` are the bounded-above derived
categories of locally quasi-coherent modules with flat base change on
the big sites of `Y` and `X`; `QY` and `QX` are their quotients by
parasitic complexes, identified with `D^-_{qcoh}(Y)` and `D^-_{qcoh}(X)`;
`qY` and `qX` are the quotient functors; `fstar` is the exact pullback
induced by the morphism of big sites; `colocal` of `Y` is a left adjoint
to `qY`; `QCohY` and `QCohX` are the abelian hearts of quasi-coherent
sheaves, with `inclY`, `inclX` embedding a sheaf as a complex in degree
zero, `pullSheaf` the pullback `f^*` of quasi-coherent sheaves, and
`HQY`, `HQX` the zeroth cohomology functors to the hearts. -/
structure BigSiteData
    (PreY PreX QY QX QCohY QCohX : Type*)
    [Category PreY] [Category PreX] [Category QY] [Category QX]
    [Category QCohY] [Category QCohX] where
  /-- The quotient functor for `Y`, from the big-site derived category
  to `D_{QCoh}` of `Y`. -/
  qY : PreY ⥤ QY
  /-- The quotient functor for `X`. -/
  qX : PreX ⥤ QX
  /-- Pullback along the morphism of big sites, preserving the
  subcategory of locally quasi-coherent modules with flat base change. -/
  fstar : PreY ⥤ PreX
  /-- The colocalisation: a left adjoint to the quotient functor for
  `Y`, from `D_{QCoh}(Y)` back to the big-site category. -/
  colocal : QY ⥤ PreY
  /-- The colocalisation is left adjoint to the quotient functor. -/
  adj : colocal ⊣ qY
  /-- The colocalisation is a section of the quotient, up to
  isomorphism: the quotient by parasitic complexes is a Bousfield
  colocalisation. -/
  sectionIso : (colocal ⋙ qY) ≅ 𝟭 QY
  /-- A quasi-coherent sheaf on `Y` as an object of the big-site
  derived category, placed in degree zero. -/
  inclY : QCohY ⥤ PreY
  /-- A quasi-coherent sheaf on `X` as an object of the big-site
  derived category, placed in degree zero. -/
  inclX : QCohX ⥤ PreX
  /-- Pullback of quasi-coherent sheaves along `f`. -/
  pullSheaf : QCohY ⥤ QCohX
  /-- Zeroth cohomology on `D_{QCoh}(Y)`, landing in quasi-coherent
  sheaves. -/
  HQY : QY ⥤ QCohY
  /-- Zeroth cohomology on `D_{QCoh}(X)`. -/
  HQX : QX ⥤ QCohX
  /-- Zeroth cohomology of a sheaf placed in degree zero is the sheaf. -/
  hH0inclY : ∀ M : QCohY, HQY.obj (qY.obj (inclY.obj M)) ≅ M
  /-- Zeroth cohomology of a sheaf on `X` placed in degree zero is the sheaf. -/
  hH0inclX : ∀ N : QCohX, HQX.obj (qX.obj (inclX.obj N)) ≅ N
  /-- The key computation on representatives: zeroth cohomology of the
  big-site pullback of a colocalised sheaf is the pullback sheaf. -/
  hH0colocal : ∀ M : QCohY,
    HQX.obj (qX.obj (fstar.obj (colocal.obj (qY.obj (inclY.obj M))))) ≅
      pullSheaf.obj M

/-- There is a derived pullback functor on the bounded-above
quasi-coherent derived categories themselves, namely the composite of
the colocalisation for `Y`, the big-site pullback, and the quotient
for `X`, and it pulls a quasi-coherent sheaf back to `f^*` of the sheaf
at the level of zeroth cohomology. -/
theorem main :
    ∀ {PreY PreX QY QX QCohY QCohX : Type*}
      [Category PreY] [Category PreX] [Category QY] [Category QX]
      [Category QCohY] [Category QCohX]
      (D : BigSiteData PreY PreX QY QX QCohY QCohX),
      ∃ F : QY ⥤ QX,
        F = D.colocal ⋙ D.fstar ⋙ D.qX ∧
        ∀ M : QCohY,
          Nonempty (D.HQX.obj (F.obj (D.qY.obj (D.inclY.obj M))) ≅ D.pullSheaf.obj M) := by
  sorry

end OMA.S_mo_76583
