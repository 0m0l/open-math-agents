import Mathlib

/-!
# T-Equivariant trivialization of a principal G-bundle (mo-64852)

Source: https://mathoverflow.net/questions/64852
-/

namespace OMA.S_mo_64852

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

/-- The spectrum of a field `k`. -/
abbrev SpecK (k : Type) [Field k] : Scheme :=
  Spec (CommRingCat.of k)

/-- The one-dimensional algebraic torus `T = Spec k[x, x⁻¹]` over `k`. -/
abbrev Torus1 (k : Type) [Field k] : Scheme :=
  Spec (CommRingCat.of (LaurentPolynomial k))

/-- The structure morphism `T → Spec k`. -/
abbrev torus1Hom (k : Type) [Field k] : Torus1 k ⟶ SpecK k :=
  Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))

/-- The monoid homomorphism `Multiplicative ℤ →* k[x, x⁻¹] ⊗_k k[x, x⁻¹]` sending `x^n` to
`x^n ⊗ x^n`. -/
def torus1MulMonHom (k : Type) [Field k] :
    Multiplicative ℤ →* TensorProduct k (LaurentPolynomial k) (LaurentPolynomial k) where
  toFun n :=
    TensorProduct.tmul k
      (LaurentPolynomial.T (Multiplicative.toAdd n))
      (LaurentPolynomial.T (Multiplicative.toAdd n))
  map_one' :=
    Eq.trans
      (congrArg₂ (TensorProduct.tmul k)
        (Eq.trans (congrArg LaurentPolynomial.T toAdd_one) LaurentPolynomial.T_zero)
        (Eq.trans (congrArg LaurentPolynomial.T toAdd_one) LaurentPolynomial.T_zero))
      Algebra.TensorProduct.one_def.symm
  map_mul' a b :=
    Eq.trans
      (congrArg₂ (TensorProduct.tmul k)
        (Eq.trans (congrArg LaurentPolynomial.T (toAdd_mul a b))
          (LaurentPolynomial.T_add (Multiplicative.toAdd a) (Multiplicative.toAdd b)))
        (Eq.trans (congrArg LaurentPolynomial.T (toAdd_mul a b))
          (LaurentPolynomial.T_add (Multiplicative.toAdd a) (Multiplicative.toAdd b))))
      (Algebra.TensorProduct.tmul_mul_tmul
        (LaurentPolynomial.T (Multiplicative.toAdd a))
        (LaurentPolynomial.T (Multiplicative.toAdd b))
        (LaurentPolynomial.T (Multiplicative.toAdd a))
        (LaurentPolynomial.T (Multiplicative.toAdd b))).symm

/-- The comultiplication `k[x, x⁻¹] →ₐ[k] k[x, x⁻¹] ⊗_k k[x, x⁻¹]` of `T`. -/
def torus1MulAlgHom (k : Type) [Field k] :
    LaurentPolynomial k →ₐ[k] TensorProduct k (LaurentPolynomial k) (LaurentPolynomial k) :=
  AddMonoidAlgebra.lift k
    (TensorProduct k (LaurentPolynomial k) (LaurentPolynomial k)) ℤ (torus1MulMonHom k)

/-- The multiplication morphism `T ×_k T → T`. -/
def torus1Mul (k : Type) [Field k] :
    pullback (torus1Hom k) (torus1Hom k) ⟶ Torus1 k :=
  (pullbackSpecIso k (LaurentPolynomial k) (LaurentPolynomial k)).hom ≫
    Spec.map (CommRingCat.ofHom (torus1MulAlgHom k).toRingHom)

/-- The counit `k[x, x⁻¹] →ₐ[k] k` sending `x^n ↦ 1`. -/
def torus1OneAlgHom (k : Type) [Field k] : LaurentPolynomial k →ₐ[k] k :=
  AddMonoidAlgebra.lift k k ℤ (1 : Multiplicative ℤ →* k)

/-- The identity section `Spec k → T`. -/
def torus1One (k : Type) [Field k] : SpecK k ⟶ Torus1 k :=
  Spec.map (CommRingCat.ofHom (torus1OneAlgHom k).toRingHom)

/-- The monoid homomorphism `Multiplicative ℤ →* k[x, x⁻¹]` sending `x^n` to `x^(-n)`. -/
def torus1InvMonHom (k : Type) [Field k] :
    Multiplicative ℤ →* LaurentPolynomial k where
  toFun n := LaurentPolynomial.T (-(Multiplicative.toAdd n))
  map_one' :=
    Eq.trans (congrArg (fun m => LaurentPolynomial.T (-m)) toAdd_one)
      (Eq.trans (congrArg LaurentPolynomial.T neg_zero) LaurentPolynomial.T_zero)
  map_mul' a b :=
    Eq.trans (congrArg (fun m => LaurentPolynomial.T (-m)) (toAdd_mul a b))
      (Eq.trans
        (congrArg LaurentPolynomial.T (neg_add (Multiplicative.toAdd a) (Multiplicative.toAdd b)))
        (LaurentPolynomial.T_add (-(Multiplicative.toAdd a)) (-(Multiplicative.toAdd b))))

/-- The antipode `k[x, x⁻¹] →ₐ[k] k[x, x⁻¹]` of `T`. -/
def torus1InvAlgHom (k : Type) [Field k] :
    LaurentPolynomial k →ₐ[k] LaurentPolynomial k :=
  AddMonoidAlgebra.lift k (LaurentPolynomial k) ℤ (torus1InvMonHom k)

/-- The inversion morphism `T → T`. -/
def torus1Inv (k : Type) [Field k] : Torus1 k ⟶ Torus1 k :=
  Spec.map (CommRingCat.ofHom (torus1InvAlgHom k).toRingHom)

/-- An fppf morphism of schemes: faithfully flat (`Flat` and `Surjective`) and of finite
presentation (`LocallyOfFinitePresentation`, `QuasiCompact`, and `QuasiSeparated`). -/
def IsFppf {U X : Scheme} (f : U ⟶ X) : Prop :=
  Flat f ∧ Surjective f ∧ LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f

/-- An algebraic group scheme over a field `k` (a group object in `k`-schemes of finite type). -/
structure AlgGroupScheme (k : Type) [Field k] where
  obj : Scheme
  hom : obj ⟶ SpecK k
  locallyOfFiniteType : LocallyOfFiniteType hom
  quasiCompact : QuasiCompact hom
  mul : pullback hom hom ⟶ obj
  mul_hom : mul ≫ hom = pullback.fst hom hom ≫ hom
  one : SpecK k ⟶ obj
  one_hom : one ≫ hom = 𝟙 (SpecK k)
  inv : obj ⟶ obj
  inv_hom : inv ≫ hom = hom
  mul_assoc :
    ∀ (Z : Scheme) (a b c : Z ⟶ obj)
      (hab : a ≫ hom = b ≫ hom) (hbc : b ≫ hom = c ≫ hom)
      (h1 : (pullback.lift a b hab ≫ mul) ≫ hom = c ≫ hom)
      (h2 : a ≫ hom = (pullback.lift b c hbc ≫ mul) ≫ hom),
      pullback.lift (pullback.lift a b hab ≫ mul) c h1 ≫ mul =
        pullback.lift a (pullback.lift b c hbc ≫ mul) h2 ≫ mul
  one_mul :
    ∀ (Z : Scheme) (a : Z ⟶ obj) (h : (a ≫ hom ≫ one) ≫ hom = a ≫ hom),
      pullback.lift (a ≫ hom ≫ one) a h ≫ mul = a
  mul_one :
    ∀ (Z : Scheme) (a : Z ⟶ obj) (h : a ≫ hom = (a ≫ hom ≫ one) ≫ hom),
      pullback.lift a (a ≫ hom ≫ one) h ≫ mul = a
  inv_mul :
    ∀ (Z : Scheme) (a : Z ⟶ obj) (h : (a ≫ inv) ≫ hom = a ≫ hom),
      pullback.lift (a ≫ inv) a h ≫ mul = a ≫ hom ≫ one
  mul_inv :
    ∀ (Z : Scheme) (a : Z ⟶ obj) (h : a ≫ hom = (a ≫ inv) ≫ hom),
      pullback.lift a (a ≫ inv) h ≫ mul = a ≫ hom ≫ one

/-- An algebraic left action of the one-dimensional torus `T` on a `k`-scheme `(X, pX)`. -/
structure Torus1Action (k : Type) [Field k] (X : Scheme) (pX : X ⟶ SpecK k) where
  act : pullback (torus1Hom k) pX ⟶ X
  act_hom : act ≫ pX = pullback.snd (torus1Hom k) pX ≫ pX
  one_act :
    ∀ (Z : Scheme) (x : Z ⟶ X) (h : (x ≫ pX ≫ torus1One k) ≫ torus1Hom k = x ≫ pX),
      pullback.lift (x ≫ pX ≫ torus1One k) x h ≫ act = x
  mul_act :
    ∀ (Z : Scheme) (t1 t2 : Z ⟶ Torus1 k) (x : Z ⟶ X)
      (ht : t1 ≫ torus1Hom k = t2 ≫ torus1Hom k)
      (hx : t2 ≫ torus1Hom k = x ≫ pX)
      (h1 : (pullback.lift t1 t2 ht ≫ torus1Mul k) ≫ torus1Hom k = x ≫ pX)
      (h2 : t1 ≫ torus1Hom k = (pullback.lift t2 x hx ≫ act) ≫ pX),
      pullback.lift (pullback.lift t1 t2 ht ≫ torus1Mul k) x h1 ≫ act =
        pullback.lift t1 (pullback.lift t2 x hx ≫ act) h2 ≫ act

/-- `T`-equivariance of a `k`-morphism `f : U → X` between `T`-schemes. -/
def IsTorus1Equivariant (k : Type) [Field k] {U X : Scheme}
    {pU : U ⟶ SpecK k} {pX : X ⟶ SpecK k}
    (actU : Torus1Action k U pU) (actX : Torus1Action k X pX)
    (f : U ⟶ X) (_hf : f ≫ pX = pU) : Prop :=
  ∀ (Z : Scheme) (t : Z ⟶ Torus1 k) (u : Z ⟶ U)
    (hu : t ≫ torus1Hom k = u ≫ pU) (hx : t ≫ torus1Hom k = (u ≫ f) ≫ pX),
    pullback.lift t u hu ≫ actU.act ≫ f = pullback.lift t (u ≫ f) hx ≫ actX.act

/-- A principal `G`-bundle (fppf `G`-torsor) over a `k`-scheme `(X, pX)`. -/
structure PrincipalGBundle (k : Type) [Field k] (G : AlgGroupScheme k)
    (X : Scheme) (pX : X ⟶ SpecK k) where
  P : Scheme
  pP : P ⟶ SpecK k
  proj : P ⟶ X
  proj_hom : proj ≫ pX = pP
  proj_fppf : IsFppf proj
  rAct : pullback pP G.hom ⟶ P
  rAct_proj : rAct ≫ proj = pullback.fst pP G.hom ≫ proj
  rAct_one :
    ∀ (Z : Scheme) (p : Z ⟶ P) (h : p ≫ pP = (p ≫ pP ≫ G.one) ≫ G.hom),
      pullback.lift p (p ≫ pP ≫ G.one) h ≫ rAct = p
  rAct_mul :
    ∀ (Z : Scheme) (p : Z ⟶ P) (g1 g2 : Z ⟶ G.obj)
      (hp : p ≫ pP = g1 ≫ G.hom) (hg : g1 ≫ G.hom = g2 ≫ G.hom)
      (h1 : (pullback.lift p g1 hp ≫ rAct) ≫ pP = g2 ≫ G.hom)
      (h2 : p ≫ pP = (pullback.lift g1 g2 hg ≫ G.mul) ≫ G.hom),
      pullback.lift (pullback.lift p g1 hp ≫ rAct) g2 h1 ≫ rAct =
        pullback.lift p (pullback.lift g1 g2 hg ≫ G.mul) h2 ≫ rAct
  isIso_shear :
    IsIso (pullback.lift (pullback.fst pP G.hom) rAct rAct_proj.symm)

/-- The pullback bundle `P ×_X U → U` is trivial as a principal `G`-bundle over `U`. -/
def IsTrivialPullback (k : Type) [Field k] (G : AlgGroupScheme k)
    {X U : Scheme} {pX : X ⟶ SpecK k} (P : PrincipalGBundle k G X pX)
    (pU : U ⟶ SpecK k) (f : U ⟶ X) : Prop :=
  ∃ e : pullback P.proj f ≅ pullback pU G.hom,
    e.hom ≫ pullback.fst pU G.hom = pullback.snd P.proj f ∧
    ∀ (Z : Scheme) (q : Z ⟶ pullback P.proj f) (g : Z ⟶ G.obj)
      (hq : (q ≫ pullback.fst P.proj f) ≫ P.pP = g ≫ G.hom)
      (hp : (pullback.lift (q ≫ pullback.fst P.proj f) g hq ≫ P.rAct) ≫ P.proj =
        (q ≫ pullback.snd P.proj f) ≫ f)
      (he : (q ≫ e.hom ≫ pullback.snd pU G.hom) ≫ G.hom = g ≫ G.hom)
      (hu : (q ≫ e.hom ≫ pullback.fst pU G.hom) ≫ pU =
        (pullback.lift (q ≫ e.hom ≫ pullback.snd pU G.hom) g he ≫ G.mul) ≫ G.hom),
      pullback.lift (pullback.lift (q ≫ pullback.fst P.proj f) g hq ≫ P.rAct)
        (q ≫ pullback.snd P.proj f) hp ≫ e.hom =
      pullback.lift (q ≫ e.hom ≫ pullback.fst pU G.hom)
        (pullback.lift (q ≫ e.hom ≫ pullback.snd pU G.hom) g he ≫ G.mul) hu

/-- Over every field `k`, there exist an algebraic group scheme `G` over `k`, a `k`-scheme `X`
with an algebraic `T`-action, and a principal `G`-bundle `P → X` which cannot be
`T`-equivariantly trivialized in the fppf topology. -/
theorem main :
    ∀ (k : Type) [Field k],
      ∃ (G : AlgGroupScheme k) (X : Scheme) (pX : X ⟶ SpecK k)
        (actX : Torus1Action k X pX) (P : PrincipalGBundle k G X pX),
        ¬ ∃ (U : Scheme) (pU : U ⟶ SpecK k) (actU : Torus1Action k U pU)
            (f : U ⟶ X) (hf : f ≫ pX = pU),
            IsTorus1Equivariant k actU actX f hf ∧
            IsFppf f ∧
            IsTrivialPullback k G P pU f := by
  sorry

end

end OMA.S_mo_64852
