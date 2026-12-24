import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Complex.Basic

open AlgebraicGeometry CategoryTheory

/-!
# MathOverflow 286981: Equivariant Chow's lemma for Deligne-Mumford stacks

For a separated finite-type Deligne-Mumford stack `X` (over `ℂ`), Laumon and Moret-Bailly prove an
analogue of Chow's lemma: there exists a generically finite, proper, surjective morphism `Y -> X`
from a quasi-projective scheme `Y`. Assuming further that a connected linear algebraic group `G`
acts on `X`, does there always exist such a quasi-projective scheme `Y` equipped with a `G`-action
and a `G`-equivariant generically finite, proper, surjective morphism `Y -> X`?

Reference: https://mathoverflow.net/questions/286981
-/

namespace OMA.S_mo_286981

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev BaseScheme : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- The category of schemes over `Spec ℂ`. -/
abbrev ComplexScheme : Type 1 := Over BaseScheme

/-- Projective `n`-space over `Spec ℂ`. -/
noncomputable def projectiveSpaceC (n : ℕ) : ComplexScheme :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))

/-- A `ℂ`-scheme is quasi-projective if it is quasi-compact over `Spec ℂ` and admits a locally
closed immersion into `ℙ^n_ℂ` for some `n`. -/
def IsQuasiProjectiveC (Y : ComplexScheme) : Prop :=
  QuasiCompact Y.hom ∧
    ∃ (n : ℕ) (U : ComplexScheme) (j : U ⟶ projectiveSpaceC n) (i : Y ⟶ U),
      IsOpenImmersion j.left ∧ IsClosedImmersion i.left

/-- First generic `n x n` matrix of indeterminates for the coordinate ring of `GL_n`. -/
noncomputable def glMatA (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Bool × Fin n × Fin n) ℂ) :=
  fun i j => MvPolynomial.X (false, i, j)

/-- Second generic `n x n` matrix of indeterminates (inverse matrix) for `GL_n`. -/
noncomputable def glMatB (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Bool × Fin n × Fin n) ℂ) :=
  fun i j => MvPolynomial.X (true, i, j)

/-- Defining ideal `A * B = I, B * A = I` of `GL_{n,ℂ}`. -/
noncomputable def glIdeal (n : ℕ) :
    Ideal (MvPolynomial (Bool × Fin n × Fin n) ℂ) :=
  Ideal.span
    (Set.range (fun p : Fin n × Fin n => (glMatA n * glMatB n - 1) p.1 p.2) ∪
      Set.range (fun p : Fin n × Fin n => (glMatB n * glMatA n - 1) p.1 p.2))

/-- Coordinate ring of `GL_{n,ℂ}`. -/
abbrev glRing (n : ℕ) : Type :=
  MvPolynomial (Bool × Fin n × Fin n) ℂ ⧸ glIdeal n

/-- The general linear group scheme `GL_{n,ℂ}` over `Spec ℂ`. -/
noncomputable def glScheme (n : ℕ) : ComplexScheme :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (glRing n))))

/-- The `n x n` matrix of global sections associated to a `T`-point of `GL_{n,ℂ}`. -/
noncomputable def glMatrix {n : ℕ} {T : ComplexScheme} (h : T ⟶ glScheme n) :
    Matrix (Fin n) (Fin n) Γ(T.left, ⊤) :=
  fun i j =>
    h.left.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (glRing n))).inv.hom
        (Ideal.Quotient.mk (glIdeal n) (MvPolynomial.X (false, i, j))))

/-- A linear algebraic group over `ℂ`: a group scheme over `Spec ℂ` admitting a closed
subgroup-scheme immersion into `GL_{n,ℂ}` for some `n`. -/
structure LinearAlgebraicGroupC : Type 1 where
  carrier : ComplexScheme
  mul : ∀ {T : ComplexScheme}, (T ⟶ carrier) → (T ⟶ carrier) → (T ⟶ carrier)
  one : ∀ {T : ComplexScheme}, T ⟶ carrier
  inv : ∀ {T : ComplexScheme}, (T ⟶ carrier) → (T ⟶ carrier)
  mul_assoc : ∀ {T : ComplexScheme} (g₁ g₂ g₃ : T ⟶ carrier),
    mul (mul g₁ g₂) g₃ = mul g₁ (mul g₂ g₃)
  one_mul : ∀ {T : ComplexScheme} (g : T ⟶ carrier), mul one g = g
  mul_one : ∀ {T : ComplexScheme} (g : T ⟶ carrier), mul g one = g
  inv_mul_cancel : ∀ {T : ComplexScheme} (g : T ⟶ carrier), mul (inv g) g = one
  map_mul : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (g₁ g₂ : T₂ ⟶ carrier),
    f ≫ mul g₁ g₂ = mul (f ≫ g₁) (f ≫ g₂)
  map_one : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂), f ≫ one = one
  isLinear : ∃ (n : ℕ) (ι : carrier ⟶ glScheme n),
    IsClosedImmersion ι.left ∧
      (∀ {T : ComplexScheme} (g₁ g₂ : T ⟶ carrier),
        glMatrix (mul g₁ g₂ ≫ ι) = glMatrix (g₁ ≫ ι) * glMatrix (g₂ ≫ ι)) ∧
      (∀ (T : ComplexScheme), glMatrix (one (T := T) ≫ ι) = 1)

/-- Jointly surjective family of etale morphisms in `ComplexScheme`. -/
def IsEtaleCoverC {T : ComplexScheme} {ι : Type} (U : ι → ComplexScheme)
    (u : ∀ i, U i ⟶ T) : Prop :=
  (∀ i, Etale (u i).left) ∧ ∀ t : T.left, ∃ (i : ι) (s : (U i).left), (u i).left.base s = t

/-- A pseudofunctor of groupoids on `ComplexScheme`. -/
structure FiberedGroupoidC : Type 2 where
  Obj : ComplexScheme → Type 1
  objGroupoid : ∀ T : ComplexScheme, Groupoid.{0} (Obj T)
  pull : ∀ {T₁ T₂ : ComplexScheme}, (T₁ ⟶ T₂) →
    letI := objGroupoid T₂
    letI := objGroupoid T₁
    Obj T₂ ⥤ Obj T₁
  pullId : ∀ T : ComplexScheme,
    letI := objGroupoid T
    pull (𝟙 T) ≅ 𝟭 (Obj T)
  pullComp : ∀ {T₁ T₂ T₃ : ComplexScheme} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃),
    letI := objGroupoid T₁
    letI := objGroupoid T₂
    letI := objGroupoid T₃
    pull (f ≫ g) ≅ pull g ⋙ pull f
  pullComp_id_left : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (x : Obj T₂),
    letI := objGroupoid T₁
    letI := objGroupoid T₂
    (pullComp (𝟙 T₁) f).hom.app x ≫ (pullId T₁).hom.app ((pull f).obj x) =
      eqToHom (congrArg (fun k => (pull k).obj x) (Category.id_comp f))
  pullComp_id_right : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (x : Obj T₂),
    letI := objGroupoid T₁
    letI := objGroupoid T₂
    (pullComp f (𝟙 T₂)).hom.app x ≫ (pull f).map ((pullId T₂).hom.app x) =
      eqToHom (congrArg (fun k => (pull k).obj x) (Category.comp_id f))
  pullComp_assoc : ∀ {T₁ T₂ T₃ T₄ : ComplexScheme}
      (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) (h : T₃ ⟶ T₄) (x : Obj T₄),
    letI := objGroupoid T₁
    letI := objGroupoid T₂
    letI := objGroupoid T₃
    letI := objGroupoid T₄
    eqToHom (congrArg (fun k => (pull k).obj x) (Category.assoc f g h)) ≫
        (pullComp f (g ≫ h)).hom.app x ≫ (pull f).map ((pullComp g h).hom.app x) =
      (pullComp (f ≫ g) h).hom.app x ≫ (pullComp f g).hom.app ((pull h).obj x)

/-- Pullback of a morphism `α : f₁* x₁ -> f₂* x₂` along `h : W -> P` with `h ≫ f₁ = q₁` and
`h ≫ f₂ = q₂`. -/
noncomputable def reindexHom (X : FiberedGroupoidC) {W P T₁ T₂ : ComplexScheme}
    {f₁ : P ⟶ T₁} {f₂ : P ⟶ T₂} {q₁ : W ⟶ T₁} {q₂ : W ⟶ T₂}
    {x₁ : X.Obj T₁} {x₂ : X.Obj T₂} (h : W ⟶ P) (e₁ : h ≫ f₁ = q₁) (e₂ : h ≫ f₂ = q₂) :
    letI := X.objGroupoid W
    letI := X.objGroupoid P
    letI := X.objGroupoid T₁
    letI := X.objGroupoid T₂
    ((X.pull f₁).obj x₁ ⟶ (X.pull f₂).obj x₂) → ((X.pull q₁).obj x₁ ⟶ (X.pull q₂).obj x₂) :=
  letI := X.objGroupoid W
  letI := X.objGroupoid P
  letI := X.objGroupoid T₁
  letI := X.objGroupoid T₂
  fun α =>
    eqToHom (congrArg (fun k => (X.pull k).obj x₁) e₁.symm) ≫
      (X.pullComp h f₁).hom.app x₁ ≫
      (X.pull h).map α ≫
      (X.pullComp h f₂).inv.app x₂ ≫
      eqToHom (congrArg (fun k => (X.pull k).obj x₂) e₂)

/-- Universal property of a scheme `P` representing the 2-fiber product `T₁ x_X T₂` of
`x₁ : X.Obj T₁` and `x₂ : X.Obj T₂`. -/
def IsStackFiberProductC (X : FiberedGroupoidC) {T₁ T₂ : ComplexScheme}
    (x₁ : X.Obj T₁) (x₂ : X.Obj T₂) (P : ComplexScheme) (p₁ : P ⟶ T₁) (p₂ : P ⟶ T₂) :
    letI := X.objGroupoid P
    letI := X.objGroupoid T₁
    letI := X.objGroupoid T₂
    ((X.pull p₁).obj x₁ ⟶ (X.pull p₂).obj x₂) → Prop :=
  letI := X.objGroupoid P
  letI := X.objGroupoid T₁
  letI := X.objGroupoid T₂
  fun α =>
    ∀ (W : ComplexScheme) (q₁ : W ⟶ T₁) (q₂ : W ⟶ T₂),
      letI := X.objGroupoid W
      ∀ β : (X.pull q₁).obj x₁ ⟶ (X.pull q₂).obj x₂,
        ∃! h : W ⟶ P, ∃ (e₁ : h ≫ p₁ = q₁) (e₂ : h ≫ p₂ = q₂), reindexHom X h e₁ e₂ α = β

/-- Universal property of a `T`-scheme `(I, π)` representing the `Isom` sheaf of `x, y : X.Obj T`.
-/
def IsIsomSchemeC (X : FiberedGroupoidC) {T : ComplexScheme}
    (x y : X.Obj T) (I : ComplexScheme) (π : I ⟶ T) :
    letI := X.objGroupoid I
    letI := X.objGroupoid T
    ((X.pull π).obj x ⟶ (X.pull π).obj y) → Prop :=
  letI := X.objGroupoid I
  letI := X.objGroupoid T
  fun α =>
    ∀ (W : ComplexScheme) (q : W ⟶ T),
      letI := X.objGroupoid W
      ∀ β : (X.pull q).obj x ⟶ (X.pull q).obj y,
        ∃! h : W ⟶ I, ∃ e : h ≫ π = q, reindexHom X h e e α = β

/-- An etale descent datum of objects over an etale covering `u : U i -> T`. -/
structure EtaleDescentDatumC (X : FiberedGroupoidC) {T : ComplexScheme} {ι : Type}
    (U : ι → ComplexScheme) (u : ∀ i, U i ⟶ T) : Type 2 where
  obj : ∀ i : ι, X.Obj (U i)
  trans : ∀ {i j : ι} {W : ComplexScheme} (p₁ : W ⟶ U i) (p₂ : W ⟶ U j),
    p₁ ≫ u i = p₂ ≫ u j →
      letI := X.objGroupoid W
      letI := X.objGroupoid (U i)
      letI := X.objGroupoid (U j)
      (X.pull p₁).obj (obj i) ⟶ (X.pull p₂).obj (obj j)
  trans_natural : ∀ {i j : ι} {W' W : ComplexScheme} (k : W' ⟶ W)
      (p₁ : W ⟶ U i) (p₂ : W ⟶ U j) (e : p₁ ≫ u i = p₂ ≫ u j),
    letI := X.objGroupoid W'
    letI := X.objGroupoid W
    letI := X.objGroupoid (U i)
    letI := X.objGroupoid (U j)
    trans (k ≫ p₁) (k ≫ p₂)
        ((Category.assoc k p₁ (u i)).trans ((congrArg (k ≫ ·) e).trans
          (Category.assoc k p₂ (u j)).symm)) =
      reindexHom X k rfl rfl (trans p₁ p₂ e)
  trans_cocycle : ∀ {i j l : ι} {W : ComplexScheme}
      (p₁ : W ⟶ U i) (p₂ : W ⟶ U j) (p₃ : W ⟶ U l)
      (e₁₂ : p₁ ≫ u i = p₂ ≫ u j) (e₂₃ : p₂ ≫ u j = p₃ ≫ u l),
    letI := X.objGroupoid W
    letI := X.objGroupoid (U i)
    letI := X.objGroupoid (U j)
    letI := X.objGroupoid (U l)
    trans p₁ p₂ e₁₂ ≫ trans p₂ p₃ e₂₃ = trans p₁ p₃ (e₁₂.trans e₂₃)

/-- A morphism `u : U -> X` from a `ℂ`-scheme `U` is representable, etale, and surjective. -/
def IsEtaleSurjectiveAtlasC (X : FiberedGroupoidC) (U : ComplexScheme) (u : X.Obj U) : Prop :=
  ∀ (T : ComplexScheme) (x : X.Obj T),
    ∃ (P : ComplexScheme) (p₁ : P ⟶ T) (p₂ : P ⟶ U),
      letI := X.objGroupoid P
      letI := X.objGroupoid T
      letI := X.objGroupoid U
      ∃ α : (X.pull p₁).obj x ⟶ (X.pull p₂).obj u,
        IsStackFiberProductC X x u P p₁ p₂ α ∧ Etale p₁.left ∧ Surjective p₁.left

/-- A separated finite-type Deligne-Mumford stack over `Spec ℂ` (Laumon and Moret-Bailly,
Theorem 16.6): a stack in groupoids on `(Sch/ℂ)_et` with representable proper diagonal and an
etale surjective presentation from a finite-type `ℂ`-scheme. -/
structure DeligneMumfordStackC : Type 2 extends FiberedGroupoidC where
  hom_locality : ∀ {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme} {u : ∀ i, U i ⟶ T},
    IsEtaleCoverC U u → ∀ {x y : Obj T},
      letI := objGroupoid T
      ∀ (α β : x ⟶ y),
        (∀ i : ι,
          letI := objGroupoid (U i)
          (pull (u i)).map α = (pull (u i)).map β) → α = β
  hom_gluing : ∀ {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme} {u : ∀ i, U i ⟶ T},
    IsEtaleCoverC U u → ∀ (x y : Obj T)
      (α : ∀ i : ι,
        letI := objGroupoid T
        letI := objGroupoid (U i)
        (pull (u i)).obj x ⟶ (pull (u i)).obj y),
      (∀ (i j : ι) (W : ComplexScheme) (p₁ : W ⟶ U i) (p₂ : W ⟶ U j)
          (e : p₁ ≫ u i = p₂ ≫ u j),
        letI := objGroupoid W
        letI := objGroupoid T
        letI := objGroupoid (U i)
        letI := objGroupoid (U j)
        reindexHom toFiberedGroupoidC p₁ e e (α i) =
          reindexHom toFiberedGroupoidC p₂ rfl rfl (α j)) →
      letI := objGroupoid T
      ∃ β : x ⟶ y, ∀ i : ι,
        letI := objGroupoid (U i)
        (pull (u i)).map β = α i
  obj_descent : ∀ {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme} {u : ∀ i, U i ⟶ T},
    IsEtaleCoverC U u → ∀ (D : EtaleDescentDatumC toFiberedGroupoidC U u),
      ∃ (x : Obj T) (θ : ∀ i : ι,
        letI := objGroupoid T
        letI := objGroupoid (U i)
        (pull (u i)).obj x ⟶ D.obj i),
        ∀ {i j : ι} {W : ComplexScheme} (p₁ : W ⟶ U i) (p₂ : W ⟶ U j)
            (e : p₁ ≫ u i = p₂ ≫ u j),
          letI := objGroupoid W
          letI := objGroupoid T
          letI := objGroupoid (U i)
          letI := objGroupoid (U j)
          (pull p₁).map (θ i) ≫ D.trans p₁ p₂ e =
            (pullComp p₁ (u i)).inv.app x ≫
              eqToHom (congrArg (fun k => (pull k).obj x) e) ≫
              (pullComp p₂ (u j)).hom.app x ≫
              (pull p₂).map (θ j)
  fiberProduct_exists : ∀ (T₁ T₂ : ComplexScheme) (x₁ : Obj T₁) (x₂ : Obj T₂),
    ∃ (P : ComplexScheme) (p₁ : P ⟶ T₁) (p₂ : P ⟶ T₂),
      letI := objGroupoid P
      letI := objGroupoid T₁
      letI := objGroupoid T₂
      ∃ α : (pull p₁).obj x₁ ⟶ (pull p₂).obj x₂,
        IsStackFiberProductC toFiberedGroupoidC x₁ x₂ P p₁ p₂ α
  isom_proper : ∀ (T : ComplexScheme) (x y : Obj T),
    ∃ (I : ComplexScheme) (π : I ⟶ T),
      letI := objGroupoid I
      letI := objGroupoid T
      ∃ α : (pull π).obj x ⟶ (pull π).obj y,
        IsIsomSchemeC toFiberedGroupoidC x y I π α ∧ IsProper π.left
  etale_atlas : ∃ (U : ComplexScheme) (u : Obj U),
    LocallyOfFiniteType U.hom ∧ QuasiCompact U.hom ∧
      IsEtaleSurjectiveAtlasC toFiberedGroupoidC U u

/-- A left action of a linear algebraic group `G` on a Deligne-Mumford stack `X` (Romagny,
Definition 1.3). -/
structure StackGroupActionC (G : LinearAlgebraicGroupC) (X : DeligneMumfordStackC) : Type 2 where
  act : ∀ {T : ComplexScheme}, (T ⟶ G.carrier) →
    letI := X.objGroupoid T
    X.Obj T ⥤ X.Obj T
  actPull : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (g : T₂ ⟶ G.carrier),
    letI := X.objGroupoid T₁
    letI := X.objGroupoid T₂
    act g ⋙ X.pull f ≅ X.pull f ⋙ act (f ≫ g)
  actPull_id : ∀ {T : ComplexScheme} (g : T ⟶ G.carrier) (x : X.Obj T),
    letI := X.objGroupoid T
    (actPull (𝟙 T) g).hom.app x ≫
        (act (𝟙 T ≫ g)).map ((X.pullId T).hom.app x) ≫
        eqToHom (congrArg (fun k => (act k).obj x) (Category.id_comp g)) =
      (X.pullId T).hom.app ((act g).obj x)
  actPull_comp : ∀ {T₁ T₂ T₃ : ComplexScheme} (f₁ : T₁ ⟶ T₂) (f₂ : T₂ ⟶ T₃)
      (g : T₃ ⟶ G.carrier) (x : X.Obj T₃),
    letI := X.objGroupoid T₁
    letI := X.objGroupoid T₂
    letI := X.objGroupoid T₃
    (actPull (f₁ ≫ f₂) g).hom.app x ≫
        (act ((f₁ ≫ f₂) ≫ g)).map ((X.pullComp f₁ f₂).hom.app x) ≫
        eqToHom (congrArg (fun k => (act k).obj ((X.pull f₁).obj ((X.pull f₂).obj x)))
          (Category.assoc f₁ f₂ g)) =
      (X.pullComp f₁ f₂).hom.app ((act g).obj x) ≫
        (X.pull f₁).map ((actPull f₂ g).hom.app x) ≫
        (actPull f₁ (f₂ ≫ g)).hom.app ((X.pull f₂).obj x)
  actOne : ∀ T : ComplexScheme,
    letI := X.objGroupoid T
    act (G.one (T := T)) ≅ 𝟭 (X.Obj T)
  actOne_pull : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (x : X.Obj T₂),
    letI := X.objGroupoid T₁
    letI := X.objGroupoid T₂
    (actPull f G.one).hom.app x ≫
        eqToHom (congrArg (fun k => (act k).obj ((X.pull f).obj x)) (G.map_one f)) ≫
        (actOne T₁).hom.app ((X.pull f).obj x) =
      (X.pull f).map ((actOne T₂).hom.app x)
  actMul : ∀ {T : ComplexScheme} (g₁ g₂ : T ⟶ G.carrier),
    letI := X.objGroupoid T
    act (G.mul g₁ g₂) ≅ act g₂ ⋙ act g₁
  actMul_pull : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (g₁ g₂ : T₂ ⟶ G.carrier)
      (x : X.Obj T₂),
    letI := X.objGroupoid T₁
    letI := X.objGroupoid T₂
    (actPull f (G.mul g₁ g₂)).hom.app x ≫
        eqToHom (congrArg (fun k => (act k).obj ((X.pull f).obj x)) (G.map_mul f g₁ g₂)) ≫
        (actMul (f ≫ g₁) (f ≫ g₂)).hom.app ((X.pull f).obj x) =
      (X.pull f).map ((actMul g₁ g₂).hom.app x) ≫
        (actPull f g₁).hom.app ((act g₂).obj x) ≫
        (act (f ≫ g₁)).map ((actPull f g₂).hom.app x)
  actMul_assoc : ∀ {T : ComplexScheme} (g₁ g₂ g₃ : T ⟶ G.carrier) (x : X.Obj T),
    letI := X.objGroupoid T
    eqToHom (congrArg (fun k => (act k).obj x) (G.mul_assoc g₁ g₂ g₃)) ≫
        (actMul g₁ (G.mul g₂ g₃)).hom.app x ≫
        (act g₁).map ((actMul g₂ g₃).hom.app x) =
      (actMul (G.mul g₁ g₂) g₃).hom.app x ≫
        (actMul g₁ g₂).hom.app ((act g₃).obj x)
  actMul_one_left : ∀ {T : ComplexScheme} (g : T ⟶ G.carrier) (x : X.Obj T),
    letI := X.objGroupoid T
    (actMul G.one g).hom.app x ≫ (actOne T).hom.app ((act g).obj x) =
      eqToHom (congrArg (fun k => (act k).obj x) (G.one_mul g))
  actMul_one_right : ∀ {T : ComplexScheme} (g : T ⟶ G.carrier) (x : X.Obj T),
    letI := X.objGroupoid T
    (actMul g G.one).hom.app x ≫ (act g).map ((actOne T).hom.app x) =
      eqToHom (congrArg (fun k => (act k).obj x) (G.mul_one g))

/-- A left action of a linear algebraic group `G` on a `ℂ`-scheme `Y`. -/
structure SchemeGroupActionC (G : LinearAlgebraicGroupC) (Y : ComplexScheme) : Type 1 where
  smul : ∀ {T : ComplexScheme}, (T ⟶ G.carrier) → (T ⟶ Y) → (T ⟶ Y)
  one_smul : ∀ {T : ComplexScheme} (y : T ⟶ Y), smul G.one y = y
  mul_smul : ∀ {T : ComplexScheme} (g₁ g₂ : T ⟶ G.carrier) (y : T ⟶ Y),
    smul (G.mul g₁ g₂) y = smul g₁ (smul g₂ y)
  map_smul : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (g : T₂ ⟶ G.carrier) (y : T₂ ⟶ Y),
    f ≫ smul g y = smul (f ≫ g) (f ≫ y)

/-- A `G`-equivariant structure (Romagny, Definition 2.1) on the 1-morphism `Y -> X` classified
via the 2-Yoneda lemma by `yObj : X.Obj Y`. -/
structure EquivariantStructureC (G : LinearAlgebraicGroupC) (X : DeligneMumfordStackC)
    (actX : StackGroupActionC G X) (Y : ComplexScheme) (actY : SchemeGroupActionC G Y)
    (yObj : X.Obj Y) : Type 1 where
  equiv : ∀ {T : ComplexScheme} (g : T ⟶ G.carrier) (y : T ⟶ Y),
    letI := X.objGroupoid T
    letI := X.objGroupoid Y
    (X.pull (actY.smul g y)).obj yObj ⟶ (actX.act g).obj ((X.pull y).obj yObj)
  equiv_natural : ∀ {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (g : T₂ ⟶ G.carrier) (y : T₂ ⟶ Y),
    letI := X.objGroupoid T₁
    letI := X.objGroupoid T₂
    letI := X.objGroupoid Y
    (X.pullComp f (actY.smul g y)).hom.app yObj ≫
        (X.pull f).map (equiv g y) ≫
        (actX.actPull f g).hom.app ((X.pull y).obj yObj) =
      eqToHom (congrArg (fun k => (X.pull k).obj yObj) (actY.map_smul f g y)) ≫
        equiv (f ≫ g) (f ≫ y) ≫
        (actX.act (f ≫ g)).map ((X.pullComp f y).hom.app yObj)
  equiv_one : ∀ {T : ComplexScheme} (y : T ⟶ Y),
    letI := X.objGroupoid T
    letI := X.objGroupoid Y
    equiv G.one y ≫ (actX.actOne T).hom.app ((X.pull y).obj yObj) =
      eqToHom (congrArg (fun k => (X.pull k).obj yObj) (actY.one_smul y))
  equiv_mul : ∀ {T : ComplexScheme} (g₁ g₂ : T ⟶ G.carrier) (y : T ⟶ Y),
    letI := X.objGroupoid T
    letI := X.objGroupoid Y
    equiv (G.mul g₁ g₂) y ≫ (actX.actMul g₁ g₂).hom.app ((X.pull y).obj yObj) =
      eqToHom (congrArg (fun k => (X.pull k).obj yObj) (actY.mul_smul g₁ g₂ y)) ≫
        equiv g₁ (actY.smul g₂ y) ≫
        (actX.act g₁).map (equiv g₂ y)

/-- A 1-morphism `Y -> X` from a scheme `Y` is proper if every base change `T x_X Y -> T` from a
scheme `T` is proper. -/
def IsProperToStackC (X : FiberedGroupoidC) (Y : ComplexScheme) (yObj : X.Obj Y) : Prop :=
  ∀ (T : ComplexScheme) (x : X.Obj T) (P : ComplexScheme) (p₁ : P ⟶ T) (p₂ : P ⟶ Y),
    letI := X.objGroupoid P
    letI := X.objGroupoid T
    letI := X.objGroupoid Y
    ∀ α : (X.pull p₁).obj x ⟶ (X.pull p₂).obj yObj,
      IsStackFiberProductC X x yObj P p₁ p₂ α → IsProper p₁.left

/-- A 1-morphism `Y -> X` from a scheme `Y` is surjective if every base change `T x_X Y -> T` from
a scheme `T` is surjective. -/
def IsSurjectiveToStackC (X : FiberedGroupoidC) (Y : ComplexScheme) (yObj : X.Obj Y) : Prop :=
  ∀ (T : ComplexScheme) (x : X.Obj T) (P : ComplexScheme) (p₁ : P ⟶ T) (p₂ : P ⟶ Y),
    letI := X.objGroupoid P
    letI := X.objGroupoid T
    letI := X.objGroupoid Y
    ∀ α : (X.pull p₁).obj x ⟶ (X.pull p₂).obj yObj,
      IsStackFiberProductC X x yObj P p₁ p₂ α → Surjective p₁.left

/-- A 1-morphism `Y -> X` from a scheme `Y` is generically finite if over a dense open subscheme
`V` of an etale surjective scheme atlas `U -> X`, the base change `V x_X Y -> V` is finite. -/
def IsGenericallyFiniteToStackC (X : FiberedGroupoidC) (Y : ComplexScheme)
    (yObj : X.Obj Y) : Prop :=
  letI := X.objGroupoid Y
  ∃ (U : ComplexScheme) (u : X.Obj U) (V : ComplexScheme) (j : V ⟶ U),
    letI := X.objGroupoid U
    letI := X.objGroupoid V
    IsEtaleSurjectiveAtlasC X U u ∧
      IsOpenImmersion j.left ∧
      DenseRange j.left.base ∧
      ∀ (P : ComplexScheme) (p₁ : P ⟶ V) (p₂ : P ⟶ Y),
        letI := X.objGroupoid P
        ∀ α : (X.pull p₁).obj ((X.pull j).obj u) ⟶ (X.pull p₂).obj yObj,
          IsStackFiberProductC X ((X.pull j).obj u) yObj P p₁ p₂ α → IsFinite p₁.left

/-- Equivariant Chow's lemma question for Deligne-Mumford stacks: for every separated finite-type
Deligne-Mumford stack `X` over `ℂ` equipped with an action of a connected linear algebraic group
`G`, does there exist a quasi-projective `ℂ`-scheme `Y` with a `G`-action and a `G`-equivariant,
proper, surjective, generically finite morphism `Y -> X`? -/
theorem main :
    ∀ (X : DeligneMumfordStackC) (G : LinearAlgebraicGroupC),
      ConnectedSpace G.carrier.left →
      ∀ (actX : StackGroupActionC G X),
        ∃ (Y : ComplexScheme) (actY : SchemeGroupActionC G Y) (yObj : X.Obj Y),
          IsQuasiProjectiveC Y ∧
            Nonempty (EquivariantStructureC G X actX Y actY yObj) ∧
            IsProperToStackC X.toFiberedGroupoidC Y yObj ∧
            IsSurjectiveToStackC X.toFiberedGroupoidC Y yObj ∧
            IsGenericallyFiniteToStackC X.toFiberedGroupoidC Y yObj := by
  sorry

end OMA.S_mo_286981
