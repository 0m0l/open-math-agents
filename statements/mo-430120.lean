import Mathlib

/-!
# Independence of rational resolutions from the choice of resolution

Source: https://mathoverflow.net/questions/430120
Location: Question body (Ein, *Lectures on singularities and adjoint linear systems*, Prop 1.12)
and answer by Karl Schwede (characteristic-zero proof via Grothendieck duality, common domination
of resolutions, and the fact that proper birational morphisms between smooth varieties satisfy
$Rg_* \omega_Z^\bullet \xrightarrow{\sim} \omega_Y^\bullet$).

Statement formalized:
In characteristic zero, define a morphism $f : Y \to X$ to be a *rational resolution* if $Y$ is
smooth, $f$ is proper and birational, and the canonical derived morphism
$\mathcal{O}_X \to Rf_* \mathcal{O}_Y$ is an isomorphism in $D(X)$ (equivalently
$f_* \mathcal{O}_Y \cong \mathcal{O}_X$ and $R^i f_* \mathcal{O}_Y = 0$ for all $i > 0$).
If $f : Y \to X$ is a rational resolution and $f' : Y' \to X$ is any other resolution of $X$,
then $f' : Y' \to X$ is also a rational resolution.

Conventions and limitations:
- Because Mathlib does not yet formalize algebraic varieties, coherent derived categories,
  Grothendieck duality, or Grauert-Riemenschneider vanishing, these ingredients are axiomatized
  via `RationalResContext`, keeping the exact functorial structure used in Karl Schwede's
  characteristic-zero proof: derived categories `D X`, structure sheaves `O X`, dualizing
  complexes `ω X`, derived push-forwards `Rpush f`, duality anti-equivalences `dual X`
  intertwining `unit f : O X ⟶ (Rpush f).obj (O Y)` with `(trace f).op`, common smooth
  domination of any two resolutions, and `IsIso (trace g)` for proper birational morphisms `g`
  between smooth varieties.
- Note that the question's characteristic-zero assumption enters through common domination of
  resolutions and `IsIso (trace g)` (Grauert-Riemenschneider vanishing + effectiveness of the
  relative canonical divisor over a smooth base).

Credit: @yhay81
-/

open CategoryTheory

namespace OMA.S_mo_430120

/-- Axiomatization of the derived-category, Grothendieck duality, and resolution-of-singularities
framework in characteristic zero used to prove independence of rational resolutions. -/
structure RationalResContext (Var : Type) (Hom : Var → Var → Type) where
  comp : ∀ {Z Y X : Var}, Hom Y X → Hom Z Y → Hom Z X
  IsSmooth : Var → Prop
  IsProperBirational : ∀ {Y X : Var}, Hom Y X → Prop
  D : Var → Type
  cat : ∀ X : Var, Category.{0} (D X)
  O : ∀ X : Var, D X
  ω : ∀ X : Var, D X
  Rpush : ∀ {Y X : Var}, Hom Y X → @Functor (D Y) (cat Y) (D X) (cat X)
  Rpush_comp : ∀ {Z Y X : Var} (g : Hom Z Y) (f : Hom Y X),
    letI := cat Z; letI := cat Y; letI := cat X
    Rpush (comp f g) ≅ Rpush g ⋙ Rpush f
  unit : ∀ {Y X : Var} (f : Hom Y X),
    letI := cat X
    O X ⟶ (Rpush f).obj (O Y)
  trace : ∀ {Y X : Var} (f : Hom Y X),
    letI := cat X
    (Rpush f).obj (ω Y) ⟶ ω X
  trace_comp : ∀ {Z Y X : Var} (g : Hom Z Y) (f : Hom Y X),
    letI := cat Z; letI := cat Y; letI := cat X
    trace (comp f g) =
      (Rpush_comp g f).hom.app (ω Z) ≫ (Rpush f).map (trace g) ≫ trace f
  duality_iso_iff : ∀ {Y X : Var} (f : Hom Y X),
    letI := cat X
    IsIso (unit f) ↔ IsIso (trace f)
  common_domination : ∀ {X Y Y' : Var} (f : Hom Y X) (f' : Hom Y' X),
    IsSmooth Y → IsProperBirational f →
    IsSmooth Y' → IsProperBirational f' →
      ∃ (Z : Var) (g : Hom Z Y) (g' : Hom Z Y'),
        IsSmooth Z ∧ IsProperBirational g ∧ IsProperBirational g' ∧
        comp f g = comp f' g'
  smooth_trace_iso : ∀ {Z Y : Var} (g : Hom Z Y),
    IsSmooth Z → IsSmooth Y → IsProperBirational g →
      letI := cat Y
      IsIso (trace g)

/-- `f : Y → X` is a resolution of `X` if `Y` is smooth and `f` is proper and birational. -/
def IsResolution {Var : Type} {Hom : Var → Var → Type}
    (C : RationalResContext Var Hom) {Y X : Var} (f : Hom Y X) : Prop :=
  C.IsSmooth Y ∧ C.IsProperBirational f

/-- `f : Y → X` is a rational resolution if it is a resolution and `𝒪_X → Rf_* 𝒪_Y` is an
isomorphism in `D(X)`. -/
def IsRationalResolution {Var : Type} {Hom : Var → Var → Type}
    (C : RationalResContext Var Hom) {Y X : Var} (f : Hom Y X) : Prop :=
  letI := C.cat X
  IsResolution C f ∧ IsIso (C.unit f)

theorem main :
    ∀ (Var : Type) (Hom : Var → Var → Type) (C : RationalResContext Var Hom)
      (X Y Y' : Var) (f : Hom Y X) (f' : Hom Y' X),
      IsRationalResolution C f → IsResolution C f' → IsRationalResolution C f' := by
  sorry

end OMA.S_mo_430120
