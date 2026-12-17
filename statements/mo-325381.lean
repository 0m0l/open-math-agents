import Mathlib

/-!
# Atiyah class and coboundary map

Source: https://mathoverflow.net/questions/325381

Let (L) be a line bundle on a smooth complex algebraic variety, with frames
`σ_j = uᵢⱼ σ_i`. For the first-order operator sequence with multiplication as
the kernel inclusion and the usual symbol as the quotient, the question asks
why the connecting map is minus cup product with the class of `duᵢⱼ/uᵢⱼ`,
whereas Atiyah's principal-bundle extension has the positive class.

We state the comparison on Čech representatives on a trivializing cover.
The algebra family gives functions on intersections, with restriction along
inclusions of index sets. The empty index set gives the whole space. A vector
field is a compatible family of complex derivations. This presentation uses
only the local algebra of the cover and applies in particular to a finite affine
trivializing cover of the variety. On a separated variety the affine
intersections compute the degree-one cohomology of the quasi-coherent
coefficients. The signs use the Čech difference `s_j - s_i`.

Atiyah's frame-bundle class `a(P)` is represented by the positive logarithmic
differential. The class `b(L)` of his section-jet extension is represented by its
negative. The infinitesimal action on the weight-minus-one functions that
represent sections of (L) sends a vertical coefficient to minus that
coefficient. Thus the frame-bundle extension and the operator sequence have
opposite signs under the respective kernel identifications. For every global
vector field, taking the difference of any local lifts in the operator sequence
has the class of the negative evaluation of the logarithmic differential.

References: Atiyah (1957), §§1, 3 and 4, especially Proposition 2 and Theorem 5.
Welters (1983), equations (1.10) and (1.18) and §§1.16 and 2.1.
-/

namespace OMA.S_mo_325381

universe u v

def single {I : Type u} (i : I) : Set I := {i}
def pair {I : Type u} (i j : I) : Set I := single i ∪ single j
def triple {I : Type u} (i j k : I) : Set I := pair i j ∪ single k

def singleLeft {I : Type u} (i j : I) : single i ⊆ pair i j :=
  Set.subset_union_left

def singleRight {I : Type u} (i j : I) : single j ⊆ pair i j :=
  Set.subset_union_right

def pairFirst {I : Type u} (i j k : I) : pair i j ⊆ triple i j k :=
  Set.subset_union_left

def pairMiddle {I : Type u} (i j k : I) : pair i k ⊆ triple i j k :=
  Set.union_subset ((singleLeft i j).trans (pairFirst i j k)) Set.subset_union_right

def pairLast {I : Type u} (i j k : I) : pair j k ⊆ triple i j k :=
  Set.union_subset ((singleRight i j).trans (pairFirst i j k)) Set.subset_union_right

structure IntersectionAlgebras (I : Type u) where
  ring : Set I → Type v
  commRing : ∀ U, CommRing (ring U)
  complexAlgebra : ∀ U, @Algebra ℂ (ring U) _ (commRing U).toSemiring
  restrict : ∀ {U V : Set I}, U ⊆ V →
    @AlgHom ℂ (ring U) (ring V) _ (commRing U).toSemiring (commRing V).toSemiring
      (complexAlgebra U) (complexAlgebra V)
  restrict_id : ∀ (U : Set I) (x : ring U), restrict (show U ⊆ U from le_rfl) x = x
  restrict_trans : ∀ {U V W : Set I} (h : U ⊆ V) (k : V ⊆ W) x,
    restrict k (restrict h x) = restrict (h.trans k) x

instance {I : Type u} (A : IntersectionAlgebras.{u,v} I) (U : Set I) :
    CommRing (A.ring U) := A.commRing U

instance {I : Type u} (A : IntersectionAlgebras.{u,v} I) (U : Set I) :
    Algebra ℂ (A.ring U) := A.complexAlgebra U

structure LineTransitions {I : Type u} (A : IntersectionAlgebras.{u,v} I) where
  unit : ∀ i j, (A.ring (pair i j))ˣ
  cocycle : ∀ i j k,
    Units.map (A.restrict (pairFirst i j k)).toRingHom.toMonoidHom (unit i j) *
      Units.map (A.restrict (pairLast i j k)).toRingHom.toMonoidHom (unit j k) =
    Units.map (A.restrict (pairMiddle i j k)).toRingHom.toMonoidHom (unit i k)

structure VectorField {I : Type u} (A : IntersectionAlgebras.{u,v} I) where
  on : ∀ U, Derivation ℂ (A.ring U) (A.ring U)
  compatible : ∀ {U V : Set I} (h : U ⊆ V) x,
    on V (A.restrict h x) = A.restrict h (on U x)

def logDerivative {R M : Type*} [CommRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    (d : Derivation ℂ R M) (g : Rˣ) : M :=
  (↑g⁻¹ : R) • d g

/-- Transport a local operator `f ↦ d f + f • a` from frame j to frame i,
where `σ_j = g σ_i`. For forms this also transports the flat connection
used to split Atiyah's section-jet extension. -/
def operatorTransport {R M : Type*} [CommRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    (d : Derivation ℂ R M) (g : Rˣ) (a : M) (f : R) : M :=
  (g : R) • (d ((↑g⁻¹ : R) * f) + ((↑g⁻¹ : R) * f) • a)

/-- Differentiate the change of fiber coordinate `t ↦ g t` on the frame
bundle. The input fiber velocity is `t a`; divide the output velocity by
the new fiber coordinate to express it in the invariant vertical basis. -/
def frameTransport {R M : Type*} [CommRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    (d : Derivation ℂ R M) (g t : Rˣ) (a : M) : M :=
  (↑(g * t)⁻¹ : R) • ((t : R) • d g + ((g : R) * t) • a)

noncomputable def omegaRestriction {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S) :
    KaehlerDifferential ℂ R →+ KaehlerDifferential ℂ S :=
  letI : Algebra R S := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  (KaehlerDifferential.map ℂ ℂ R S).toAddMonoidHom

/-- Restrictions for an additive coefficient system on the cover. -/
structure Coefficients (I : Type u) where
  obj : Set I → Type v
  group : ∀ U, AddCommGroup (obj U)
  restrict : ∀ {U V : Set I}, U ⊆ V → @AddMonoidHom (obj U) (obj V)
    (group U).toAddZeroClass.toAddZero (group V).toAddZeroClass.toAddZero

instance {I : Type u} (F : Coefficients.{u,v} I) (U : Set I) :
    AddCommGroup (F.obj U) := F.group U

abbrev functions {I : Type u} (A : IntersectionAlgebras.{u,v} I) : Coefficients I where
  obj := A.ring
  group U := inferInstance
  restrict h := (A.restrict h).toRingHom.toAddMonoidHom

noncomputable abbrev forms {I : Type u} (A : IntersectionAlgebras.{u,v} I) : Coefficients I where
  obj := fun U => KaehlerDifferential ℂ (A.ring U)
  group U := inferInstance
  restrict h := omegaRestriction (A.restrict h)

abbrev Cochain0 {I : Type u} (F : Coefficients.{u,v} I) :=
  ∀ i, F.obj (single i)

abbrev Cochain1 {I : Type u} (F : Coefficients.{u,v} I) :=
  ∀ i j, F.obj (pair i j)

def closed {I : Type u} (F : Coefficients.{u,v} I) (c : Cochain1 F) : Prop :=
  ∀ i j k, F.restrict (pairFirst i j k) (c i j) + F.restrict (pairLast i j k) (c j k) =
    F.restrict (pairMiddle i j k) (c i k)

def coboundary {I : Type u} (F : Coefficients.{u,v} I) (a : Cochain0 F) : Cochain1 F :=
  fun i j => F.restrict (singleRight i j) (a j) - F.restrict (singleLeft i j) (a i)

/-- Degree-one Čech classes: closed 1-cochains modulo differences of
0-cochains. -/
def H1 {I : Type u} (F : Coefficients.{u,v} I) :=
  Quot (fun c c' : {c : Cochain1 F // closed F c} =>
    ∃ a : Cochain0 F, ∀ i j, c'.val i j = c.val i j + coboundary F a i j)

def cechClass {I : Type u} (F : Coefficients.{u,v} I)
    (c : Cochain1 F) (hc : closed F c) : H1 F :=
  Quot.mk _ ⟨c, hc⟩

noncomputable def lineForm {I : Type u} {A : IntersectionAlgebras.{u,v} I}
    (g : LineTransitions A) : Cochain1 (forms A) :=
  fun i j => logDerivative (KaehlerDifferential.D ℂ (A.ring (pair i j))) (g.unit i j)

noncomputable def frameForm {I : Type u} {A : IntersectionAlgebras.{u,v} I}
    (g : LineTransitions A) : Cochain1 (forms A) :=
  fun i j => frameTransport (KaehlerDifferential.D ℂ (A.ring (pair i j))) (g.unit i j) 1 0

noncomputable def jetForm {I : Type u} {A : IntersectionAlgebras.{u,v} I}
    (g : LineTransitions A) : Cochain1 (forms A) :=
  fun i j =>
    let d := KaehlerDifferential.D ℂ (A.ring (pair i j))
    operatorTransport d (g.unit i j) 0 1 - d 1

noncomputable def cup {I : Type u} {A : IntersectionAlgebras.{u,v} I}
    (g : LineTransitions A) (v : VectorField A) : Cochain1 (functions A) :=
  fun i j => (v.on (pair i j)).liftKaehlerDifferential (lineForm g i j)

/-- The Čech difference of two operator lifts has symbol zero. Its scalar
coefficient is obtained by applying it to the local frame (input 1). The
0-cochain `a` gives the multiplication terms of the chosen lifts. -/
def operatorDelta {I : Type u} {A : IntersectionAlgebras.{u,v} I}
    (g : LineTransitions A) (v : VectorField A) (a : Cochain0 (functions A)) :
    Cochain1 (functions A) :=
  fun i j =>
    operatorTransport (v.on (pair i j)) (g.unit i j) (A.restrict (singleRight i j) (a j)) 1 -
      (v.on (pair i j) 1 + A.restrict (singleLeft i j) (a i))

theorem main : ∀ (I : Type u) (A : IntersectionAlgebras.{u,v} I) (g : LineTransitions A),
    closed (forms A) (lineForm g) ∧
    frameForm g = lineForm g ∧
    jetForm g = -lineForm g ∧
    (∀ i j (d : Derivation ℂ (A.ring (pair i j)) (A.ring (pair i j)))
        (a f : A.ring (pair i j)),
      operatorTransport d (g.unit i j) (-a) f =
        d f - f * frameTransport d (g.unit i j) 1 a) ∧
    ∀ (v : VectorField A) (a : Cochain0 (functions A)),
      ∃ (hc : closed (functions A) (-cup g v))
        (hδ : closed (functions A) (operatorDelta g v a)),
        operatorDelta g v a = -cup g v + coboundary (functions A) a ∧
        cechClass (functions A) (operatorDelta g v a) hδ =
          cechClass (functions A) (-cup g v) hc := by
  sorry

end OMA.S_mo_325381
