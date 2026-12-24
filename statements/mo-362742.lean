import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# MathOverflow 362742: Linear vs algebraic unipotent quotient stacks

Consider algebraic stacks over `ℂ` of the form `[ℂ^n / G]` where `G` is a unipotent algebraic
group acting on `ℂ^n = 𝔸^n_ℂ` via either:
* **Type 1**: affine linear transformations; or
* **Type 2**: triangular algebraic transformations
  `(x_1, …, x_n) ↦ (x_1', …, x_n')` with `x_i' = x_i + p_i(x_1, …, x_{i - 1})` for polynomials
  `p_i`.

Does every triangular algebraic unipotent quotient stack `[ℂ^n / G]` admit an equivalent affine
linear unipotent quotient stack `[ℂ^{n'} / G']`?
-/

namespace OMA.S_mo_362742

open CategoryTheory

/-- An affine algebraic group over `ℂ`, given by its finitely generated coordinate `ℂ`-algebra `O`
and functorial group structure on `R`-points `Hom_{ℂ-alg}(O, R)` for all commutative `ℂ`-algebras
`R`. -/
structure AffineAlgGroup where
  O : Type
  [commRing : CommRing O]
  [algebra : Algebra ℂ O]
  [finiteType : Algebra.FiniteType ℂ O]
  one : ∀ (R : Type) [CommRing R] [Algebra ℂ R], O →ₐ[ℂ] R
  mul : ∀ (R : Type) [CommRing R] [Algebra ℂ R], (O →ₐ[ℂ] R) → (O →ₐ[ℂ] R) → (O →ₐ[ℂ] R)
  inv : ∀ (R : Type) [CommRing R] [Algebra ℂ R], (O →ₐ[ℂ] R) → (O →ₐ[ℂ] R)
  one_mul : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : O →ₐ[ℂ] R), mul R (one R) g = g
  mul_one : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : O →ₐ[ℂ] R), mul R g (one R) = g
  mul_assoc : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g₁ g₂ g₃ : O →ₐ[ℂ] R),
    mul R (mul R g₁ g₂) g₃ = mul R g₁ (mul R g₂ g₃)
  inv_mul_cancel : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : O →ₐ[ℂ] R),
    mul R (inv R g) g = one R
  map_one : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S), φ.comp (one R) = one S
  map_mul : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (g h : O →ₐ[ℂ] R), φ.comp (mul R g h) = mul S (φ.comp g) (φ.comp h)
  map_inv : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (g : O →ₐ[ℂ] R), φ.comp (inv R g) = inv S (φ.comp g)

instance instAffineAlgGroupCommRing (G : AffineAlgGroup) : CommRing G.O := G.commRing

instance instAffineAlgGroupAlgebra (G : AffineAlgGroup) : Algebra ℂ G.O := G.algebra

instance instAffineAlgGroupFiniteType (G : AffineAlgGroup) : Algebra.FiniteType ℂ G.O :=
  G.finiteType

/-- An `N × N` matrix is upper-triangular unipotent if it has `1` on the diagonal and `0` strictly
below the diagonal. -/
def IsUpperUnipotent {A : Type} [CommRing A] {N : ℕ} (M : Matrix (Fin N) (Fin N) A) : Prop :=
  (∀ i : Fin N, M i i = 1) ∧ ∀ i j : Fin N, j < i → M i j = 0

/-- Entrywise evaluation of a matrix over `A` along a `ℂ`-algebra homomorphism `g : A →ₐ[ℂ] R`. -/
def evalMatrix {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] {N : ℕ}
    (g : A →ₐ[ℂ] R) (M : Matrix (Fin N) (Fin N) A) : Matrix (Fin N) (Fin N) R :=
  fun i j => g (M i j)

/-- An affine algebraic group `G` over `ℂ` is unipotent (Kolchin's theorem) if it embeds as a
closed subgroup scheme of the upper-triangular unipotent matrix group `U_N ⊆ GL_N` for some
`N : ℕ`. -/
def IsUnipotent (G : AffineAlgGroup) : Prop :=
  ∃ (N : ℕ) (ρ : Matrix (Fin N) (Fin N) G.O),
    IsUpperUnipotent ρ ∧
    (∀ (R : Type) [CommRing R] [Algebra ℂ R],
      evalMatrix (G.one R) ρ = 1 ∧
      ∀ g h : G.O →ₐ[ℂ] R, evalMatrix (G.mul R g h) ρ = evalMatrix g ρ * evalMatrix h ρ) ∧
    Algebra.adjoin ℂ {x : G.O | ∃ i j : Fin N, ρ i j = x} = ⊤

/-- Evaluate the polynomial map `G × 𝔸^n → 𝔸^n` defined by `coact` on `R`-points. -/
noncomputable def evalCoact {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    {n : ℕ} (coact : Fin n → MvPolynomial (Fin n) A) (g : A →ₐ[ℂ] R) (x : Fin n → R) :
    Fin n → R :=
  fun i => MvPolynomial.eval₂ g.toRingHom x (coact i)

/-- A left algebraic action of an affine algebraic group `G` on `𝔸^n_ℂ = ℂ^n`. -/
structure AlgAction (G : AffineAlgGroup) (n : ℕ) where
  coact : Fin n → MvPolynomial (Fin n) G.O
  one_act : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (x : Fin n → R),
    evalCoact coact (G.one R) x = x
  mul_act : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g h : G.O →ₐ[ℂ] R) (x : Fin n → R),
    evalCoact coact (G.mul R g h) x = evalCoact coact g (evalCoact coact h x)

/-- Type 1: `G` acts on `ℂ^n` via affine linear transformations (every coordinate polynomial has
total degree at most `1` in `x_1, …, x_n`). -/
def IsAffineLinear {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G n) : Prop :=
  ∀ i : Fin n, (α.coact i).totalDegree ≤ 1

/-- Type 2: `G` acts on `ℂ^n` via triangular algebraic transformations
`x_i' = x_i + p_i(x_1, …, x_{i - 1})` for polynomials `p_i` depending algebraically on `G`. -/
def IsTriangular {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G n) : Prop :=
  ∀ i : Fin n, ∃ p : MvPolynomial {j : Fin n // j < i} G.O,
    α.coact i = MvPolynomial.X i + MvPolynomial.rename Subtype.val p

/-- A standard fppf covering `{Spec T_i → Spec T}_{i < arity}` of an affine `ℂ`-scheme `Spec T`:
a finite family of flat, finitely presented `T`-algebras jointly surjective on `Spec`. -/
structure StandardFppfCover (T : Type) [CommRing T] [Algebra ℂ T] where
  arity : ℕ
  ring : Fin arity → Type
  [commRing : ∀ i, CommRing (ring i)]
  [algebraC : ∀ i, Algebra ℂ (ring i)]
  [algebraT : ∀ i, Algebra T (ring i)]
  [scalarTower : ∀ i, IsScalarTower ℂ T (ring i)]
  [flat : ∀ i, Module.Flat T (ring i)]
  [finitePresentation : ∀ i, Algebra.FinitePresentation T (ring i)]
  jointlySurjective : ∀ P : Ideal T, P.IsPrime →
    ∃ (i : Fin arity) (Q : Ideal (ring i)), Q.IsPrime ∧ Ideal.comap (algebraMap T (ring i)) Q = P

instance instFppfCoverCommRing {T : Type} [CommRing T] [Algebra ℂ T]
    (c : StandardFppfCover T) (i : Fin c.arity) : CommRing (c.ring i) := c.commRing i

instance instFppfCoverAlgebraC {T : Type} [CommRing T] [Algebra ℂ T]
    (c : StandardFppfCover T) (i : Fin c.arity) : Algebra ℂ (c.ring i) := c.algebraC i

instance instFppfCoverAlgebraT {T : Type} [CommRing T] [Algebra ℂ T]
    (c : StandardFppfCover T) (i : Fin c.arity) : Algebra T (c.ring i) := c.algebraT i

instance instFppfCoverTower {T : Type} [CommRing T] [Algebra ℂ T]
    (c : StandardFppfCover T) (i : Fin c.arity) : IsScalarTower ℂ T (c.ring i) := c.scalarTower i

instance instFppfCoverFlat {T : Type} [CommRing T] [Algebra ℂ T]
    (c : StandardFppfCover T) (i : Fin c.arity) : Module.Flat T (c.ring i) := c.flat i

instance instFppfCoverFP {T : Type} [CommRing T] [Algebra ℂ T]
    (c : StandardFppfCover T) (i : Fin c.arity) : Algebra.FinitePresentation T (c.ring i) :=
  c.finitePresentation i

/-- The `i`-th leg `T →ₐ[ℂ] T_i` of a standard fppf covering. -/
def coverMap {T : Type} [CommRing T] [Algebra ℂ T] (c : StandardFppfCover T) (i : Fin c.arity) :
    T →ₐ[ℂ] c.ring i :=
  IsScalarTower.toAlgHom ℂ T (c.ring i)

/-- Left canonical `ℂ`-algebra map `T_i →ₐ[ℂ] T_i ⊗_T T_j` into the overlap fiber product. -/
noncomputable def coverInl {T : Type} [CommRing T] [Algebra ℂ T] (c : StandardFppfCover T)
    (i j : Fin c.arity) : c.ring i →ₐ[ℂ] TensorProduct T (c.ring i) (c.ring j) :=
  Algebra.TensorProduct.includeLeft

/-- Right canonical `ℂ`-algebra map `T_j →ₐ[ℂ] T_i ⊗_T T_j` into the overlap fiber product. -/
noncomputable def coverInr {T : Type} [CommRing T] [Algebra ℂ T] (c : StandardFppfCover T)
    (i j : Fin c.arity) : c.ring j →ₐ[ℂ] TensorProduct T (c.ring i) (c.ring j) :=
  Algebra.TensorProduct.includeRight.restrictScalars ℂ

/-- An object of the algebraic quotient stack `[ℂ^n / G]` over an affine `ℂ`-scheme `Spec R`:
an fppf `G`-torsor `P → Spec R` equipped with a `G`-equivariant morphism `P → 𝔸^n_{Spec R}`. -/
structure QuotientStackObj {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G n)
    (R : Type) [CommRing R] [Algebra ℂ R] where
  sec : ∀ (T : Type) [CommRing T] [Algebra ℂ T], (R →ₐ[ℂ] T) → Type
  res : ∀ {T₁ T₂ : Type} [CommRing T₁] [Algebra ℂ T₁] [CommRing T₂] [Algebra ℂ T₂]
    (s : R →ₐ[ℂ] T₁) (φ : T₁ →ₐ[ℂ] T₂), sec T₁ s → sec T₂ (φ.comp s)
  res_id : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T) (p : sec T s),
    res s (AlgHom.id ℂ T) p = p
  res_comp : ∀ {T₁ T₂ T₃ : Type} [CommRing T₁] [Algebra ℂ T₁] [CommRing T₂] [Algebra ℂ T₂]
    [CommRing T₃] [Algebra ℂ T₃] (s : R →ₐ[ℂ] T₁) (φ : T₁ →ₐ[ℂ] T₂) (ψ : T₂ →ₐ[ℂ] T₃)
    (p : sec T₁ s), res (φ.comp s) ψ (res s φ p) = res s (ψ.comp φ) p
  sheaf_sep : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T)
    (c : StandardFppfCover T) (p₁ p₂ : sec T s),
    (∀ i : Fin c.arity, res s (coverMap c i) p₁ = res s (coverMap c i) p₂) → p₁ = p₂
  sheaf_glue : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T)
    (c : StandardFppfCover T) (ps : ∀ i : Fin c.arity, sec (c.ring i) ((coverMap c i).comp s)),
    (∀ (i j : Fin c.arity)
      (hcomm : (coverInl c i j).comp (coverMap c i) = (coverInr c i j).comp (coverMap c j)),
      @Eq.rec _ ((coverInl c i j).comp (coverMap c i))
          (fun g _ => sec (TensorProduct T (c.ring i) (c.ring j)) (g.comp s))
          (res ((coverMap c i).comp s) (coverInl c i j) (ps i))
          ((coverInr c i j).comp (coverMap c j)) hcomm =
        res ((coverMap c j).comp s) (coverInr c i j) (ps j)) →
    ∃ p : sec T s, ∀ i : Fin c.arity, res s (coverMap c i) p = ps i
  smul : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T),
    (G.O →ₐ[ℂ] T) → sec T s → sec T s
  one_smul : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T) (p : sec T s),
    smul s (G.one T) p = p
  mul_smul : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T) (g h : G.O →ₐ[ℂ] T)
    (p : sec T s), smul s (G.mul T g h) p = smul s g (smul s h p)
  res_smul : ∀ {T₁ T₂ : Type} [CommRing T₁] [Algebra ℂ T₁] [CommRing T₂] [Algebra ℂ T₂]
    (s : R →ₐ[ℂ] T₁) (φ : T₁ →ₐ[ℂ] T₂) (g : G.O →ₐ[ℂ] T₁) (p : sec T₁ s),
    res s φ (smul s g p) = smul (φ.comp s) (φ.comp g) (res s φ p)
  simply_transitive : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T)
    (p₁ p₂ : sec T s), ∃! g : G.O →ₐ[ℂ] T, smul s g p₁ = p₂
  locally_nonempty : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T),
    ∃ c : StandardFppfCover T, ∀ i : Fin c.arity,
      Nonempty (sec (c.ring i) ((coverMap c i).comp s))
  toSpace : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T), sec T s → (Fin n → T)
  toSpace_res : ∀ {T₁ T₂ : Type} [CommRing T₁] [Algebra ℂ T₁] [CommRing T₂] [Algebra ℂ T₂]
    (s : R →ₐ[ℂ] T₁) (φ : T₁ →ₐ[ℂ] T₂) (p : sec T₁ s) (i : Fin n),
    toSpace (φ.comp s) (res s φ p) i = φ (toSpace s p i)
  toSpace_smul : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T) (g : G.O →ₐ[ℂ] T)
    (p : sec T s), toSpace s (smul s g p) = evalCoact α.coact g (toSpace s p)

/-- A morphism in `[ℂ^n / G](Spec R)`: a `G`-equivariant morphism of torsors over `𝔸^n_{Spec R}`. -/
structure QuotientStackHom {G : AffineAlgGroup} {n : ℕ} {α : AlgAction G n}
    {R : Type} [CommRing R] [Algebra ℂ R] (P Q : QuotientStackObj α R) where
  app : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T), P.sec T s → Q.sec T s
  naturality : ∀ {T₁ T₂ : Type} [CommRing T₁] [Algebra ℂ T₁] [CommRing T₂] [Algebra ℂ T₂]
    (s : R →ₐ[ℂ] T₁) (φ : T₁ →ₐ[ℂ] T₂) (p : P.sec T₁ s),
    app (φ.comp s) (P.res s φ p) = Q.res s φ (app s p)
  map_smul : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T) (g : G.O →ₐ[ℂ] T)
    (p : P.sec T s), app s (P.smul s g p) = Q.smul s g (app s p)
  map_toSpace : ∀ {T : Type} [CommRing T] [Algebra ℂ T] (s : R →ₐ[ℂ] T) (p : P.sec T s),
    Q.toSpace s (app s p) = P.toSpace s p

instance instCategoryQuotientStack {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G n)
    (R : Type) [CommRing R] [Algebra ℂ R] : Category (QuotientStackObj α R) where
  Hom P Q := QuotientStackHom P Q
  id _ :=
    { app := fun _ p => p
      naturality := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_toSpace := fun _ _ => rfl }
  comp f g :=
    { app := fun s p => g.app s (f.app s p)
      naturality := fun s φ p =>
        (congrArg (g.app (φ.comp s)) (f.naturality s φ p)).trans (g.naturality s φ (f.app s p))
      map_smul := fun s g₀ p =>
        (congrArg (g.app s) (f.map_smul s g₀ p)).trans (g.map_smul s g₀ (f.app s p))
      map_toSpace := fun s p => (g.map_toSpace s (f.app s p)).trans (f.map_toSpace s p) }
  id_comp := fun ⟨_, _, _, _⟩ => rfl
  comp_id := fun ⟨_, _, _, _⟩ => rfl
  assoc _ _ _ := rfl

/-- Pullback functor `[ℂ^n / G](Spec R₁) ⥤ [ℂ^n / G](Spec R₂)` along `ψ : R₁ →ₐ[ℂ] R₂`. -/
def stackPullback {G : AffineAlgGroup} {n : ℕ} (α : AlgAction G n)
    {R₁ R₂ : Type} [CommRing R₁] [Algebra ℂ R₁] [CommRing R₂] [Algebra ℂ R₂]
    (ψ : R₁ →ₐ[ℂ] R₂) : QuotientStackObj α R₁ ⥤ QuotientStackObj α R₂ where
  obj P :=
    { sec := fun T _ _ s => P.sec T (s.comp ψ)
      res := fun s φ p => P.res (s.comp ψ) φ p
      res_id := fun s p => P.res_id (s.comp ψ) p
      res_comp := fun s φ χ p => P.res_comp (s.comp ψ) φ χ p
      sheaf_sep := fun s c p₁ p₂ h => P.sheaf_sep (s.comp ψ) c p₁ p₂ h
      sheaf_glue := fun s c ps h => P.sheaf_glue (s.comp ψ) c ps h
      smul := fun s g p => P.smul (s.comp ψ) g p
      one_smul := fun s p => P.one_smul (s.comp ψ) p
      mul_smul := fun s g h p => P.mul_smul (s.comp ψ) g h p
      res_smul := fun s φ g p => P.res_smul (s.comp ψ) φ g p
      simply_transitive := fun s p₁ p₂ => P.simply_transitive (s.comp ψ) p₁ p₂
      locally_nonempty := fun s => P.locally_nonempty (s.comp ψ)
      toSpace := fun s p => P.toSpace (s.comp ψ) p
      toSpace_res := fun s φ p i => P.toSpace_res (s.comp ψ) φ p i
      toSpace_smul := fun s g p => P.toSpace_smul (s.comp ψ) g p }
  map f :=
    { app := fun s p => f.app (s.comp ψ) p
      naturality := fun s φ p => f.naturality (s.comp ψ) φ p
      map_smul := fun s g p => f.map_smul (s.comp ψ) g p
      map_toSpace := fun s p => f.map_toSpace (s.comp ψ) p }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An equivalence of algebraic quotient stacks `[ℂ^n / G] ≃ [ℂ^{n'} / G']` over `ℂ`: a
pseudonatural equivalence of fibered groupoids over affine `ℂ`-schemes, satisfying the identity
and composition cocycle coherences. -/
structure QuotientStackEquiv {G₁ G₂ : AffineAlgGroup} {n₁ n₂ : ℕ}
    (α₁ : AlgAction G₁ n₁) (α₂ : AlgAction G₂ n₂) where
  equiv : ∀ (R : Type) [CommRing R] [Algebra ℂ R],
    QuotientStackObj α₁ R ≌ QuotientStackObj α₂ R
  baseChangeIso : ∀ {R₁ R₂ : Type} [CommRing R₁] [Algebra ℂ R₁] [CommRing R₂] [Algebra ℂ R₂]
    (ψ : R₁ →ₐ[ℂ] R₂),
    (equiv R₁).functor ⋙ stackPullback α₂ ψ ≅ stackPullback α₁ ψ ⋙ (equiv R₂).functor
  baseChangeIso_id : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (P : QuotientStackObj α₁ R),
    (baseChangeIso (AlgHom.id ℂ R)).hom.app P = 𝟙 ((equiv R).functor.obj P)
  baseChangeIso_comp : ∀ {R₁ R₂ R₃ : Type} [CommRing R₁] [Algebra ℂ R₁]
    [CommRing R₂] [Algebra ℂ R₂] [CommRing R₃] [Algebra ℂ R₃]
    (ψ₁ : R₁ →ₐ[ℂ] R₂) (ψ₂ : R₂ →ₐ[ℂ] R₃) (P : QuotientStackObj α₁ R₁),
    (baseChangeIso (ψ₂.comp ψ₁)).hom.app P =
      (stackPullback α₂ ψ₂).map ((baseChangeIso ψ₁).hom.app P) ≫
        (baseChangeIso ψ₂).hom.app ((stackPullback α₁ ψ₁).obj P)

/-- Every triangular algebraic unipotent quotient stack `[ℂ^n / G]` is equivalent as an algebraic
stack over `ℂ` to an affine linear unipotent quotient stack `[ℂ^{n'} / G']`. -/
theorem main :
    ∀ (n : ℕ) (G : AffineAlgGroup), IsUnipotent G →
      ∀ (α : AlgAction G n), IsTriangular α →
        ∃ (n' : ℕ) (G' : AffineAlgGroup), IsUnipotent G' ∧
          ∃ (α' : AlgAction G' n'), IsAffineLinear α' ∧
            Nonempty (QuotientStackEquiv α α') := by
  sorry

end OMA.S_mo_362742
