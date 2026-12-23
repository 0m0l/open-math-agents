import Mathlib.Logic.Basic

/-!
# MathOverflow 56197: Explicit Internal Hom of Bicommutative Hopf Algebras

Formalization of the explicit construction and universal properties of internal hom objects
in the category $\mathcal{H} = \mathrm{Ab}(\mathcal{C})$ of bicommutative Hopf algebras
(i.e. abelian group objects in the Cartesian closed category $\mathcal{C} = \mathrm{CoAlg}_k$
of cocommutative coalgebras over a field $k$, equipped with Sweedler's measuring coalgebra
as exponential object and equalizers).

We formalize from first principles:
1. A Cartesian closed category with equalizers (`CartClosedEqCat`), modeling $\mathrm{CoAlg}_k$
   with product $\otimes_k$, terminal object $k$, exponential $[A, B]_{\mathrm{CoAlg}}$
   (Sweedler measuring coalgebra), and equalizers.
2. Abelian group objects (`AbObj C`, modeling bicommutative Hopf algebras) and their morphisms
   (`AbHom A B`, Hopf algebra homomorphisms), with the convolution product `convAbHom` and
   grouplike elements `Grouplike A := C.Hom C.term A.carrier`.
3. Goerss bilinear maps (`BilinMap A B D`), i.e. coalgebra morphisms $A \times B \to D$ that
   are homomorphisms in each variable separately, representing morphisms out of Goerss's
   tensor product $A \boxtimes B$.
4. The explicit construction of the internal hom object as the equalizer subobject of the
   exponential `C.exp A.carrier B.carrier` cutting out multiplicativity
   ($f(a_1 a_2) = f(a_1) f(a_2)$), together with its induced pointwise/convolution abelian
   group object structure.
5. Free group-ring unit `GroupRingUnit C` (representing the grouplike functor, i.e. $k[\mathbb{Z}]$).

Main theorem (`main`):
For every Cartesian closed category with equalizers `C` and all `A B : AbObj C`:
1. The equalizer `H.carrier = C.eqObj (mulPresLhs A B) (mulPresRhs A B)` inside the
   exponential `C.exp A.carrier B.carrier` (Sweedler measuring coalgebra) carries an abelian
   group object structure `H : AbObj C`.
2. **Goerss tensor-hom adjunction**: For every `D : AbObj C`, `AbHom D H` is in explicit
   convolution-preserving bijection with `BilinMap D A B`.
3. **Grouplike elements**: The grouplike elements `Grouplike H` are in explicit bijection with
   `AbHom A B`, sending multiplication of grouplikes in `H` to convolution in `AbHom A B`.
4. **Unit property for $k[\mathbb{Z}]$**: Given a grouplike-representing unit `U : GroupRingUnit C`,
   both `BilinMap U.obj A B` and `AbHom U.obj H` are in explicit convolution-preserving bijection
   with `AbHom A B`.
-/

namespace OMA.S_mo_56197

/-- A Cartesian closed category with equalizers (modeling the category `CoAlg_k` of
    cocommutative coalgebras over a field `k` with Sweedler's measuring coalgebra). -/
structure CartClosedEqCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  term : Obj
  toTerm : ∀ X : Obj, Hom X term
  toTerm_unique : ∀ {X : Obj} (f g : Hom X term), f = g
  prod : Obj → Obj → Obj
  fst : ∀ {X Y : Obj}, Hom (prod X Y) X
  snd : ∀ {X Y : Obj}, Hom (prod X Y) Y
  pair : ∀ {W X Y : Obj}, Hom W X → Hom W Y → Hom W (prod X Y)
  fst_pair : ∀ {W X Y : Obj} (f : Hom W X) (g : Hom W Y), comp fst (pair f g) = f
  snd_pair : ∀ {W X Y : Obj} (f : Hom W X) (g : Hom W Y), comp snd (pair f g) = g
  pair_unique : ∀ {W X Y : Obj} (h : Hom W (prod X Y)),
    pair (comp fst h) (comp snd h) = h
  exp : Obj → Obj → Obj
  eval : ∀ {X Y : Obj}, Hom (prod (exp X Y) X) Y
  curry : ∀ {Z X Y : Obj}, Hom (prod Z X) Y → Hom Z (exp X Y)
  eval_curry : ∀ {Z X Y : Obj} (f : Hom (prod Z X) Y),
    comp eval (pair (comp (curry f) fst) snd) = f
  curry_unique : ∀ {Z X Y : Obj} (g : Hom Z (exp X Y)),
    curry (comp eval (pair (comp g fst) snd)) = g
  eqObj : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Obj
  eqIncl : ∀ {X Y : Obj} (f g : Hom X Y), Hom (eqObj f g) X
  eq_cond : ∀ {X Y : Obj} (f g : Hom X Y), comp f (eqIncl f g) = comp g (eqIncl f g)
  eqLift : ∀ {W X Y : Obj} (f g : Hom X Y) (h : Hom W X),
    comp f h = comp g h → Hom W (eqObj f g)
  eqIncl_eqLift : ∀ {W X Y : Obj} (f g : Hom X Y) (h : Hom W X) (heq : comp f h = comp g h),
    comp (eqIncl f g) (eqLift f g h heq) = h
  eqLift_unique : ∀ {W X Y : Obj} (f g : Hom X Y) (u v : Hom W (eqObj f g)),
    comp (eqIncl f g) u = comp (eqIncl f g) v → u = v

/-- Product of two morphisms `f × g` in `C`. -/
def prodMap {C : CartClosedEqCat} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) : C.Hom (C.prod X₁ X₂) (C.prod Y₁ Y₂) :=
  C.pair (C.comp f C.fst) (C.comp g C.snd)

/-- Swap morphism `X × Y → Y × X` in `C`. -/
def swap {C : CartClosedEqCat} (X Y : C.Obj) : C.Hom (C.prod X Y) (C.prod Y X) :=
  C.pair C.snd C.fst

/-- Associator `(X × Y) × Z → X × (Y × Z)` in `C`. -/
def assocProd {C : CartClosedEqCat} (X Y Z : C.Obj) :
    C.Hom (C.prod (C.prod X Y) Z) (C.prod X (C.prod Y Z)) :=
  C.pair (C.comp C.fst C.fst) (C.pair (C.comp C.snd C.fst) C.snd)

/-- An abelian group object in `C` (when `C = CoAlg_k`, this is a bicommutative Hopf algebra). -/
structure AbObj (C : CartClosedEqCat) where
  carrier : C.Obj
  mul : C.Hom (C.prod carrier carrier) carrier
  unit : C.Hom C.term carrier
  inv : C.Hom carrier carrier
  mul_assoc : C.comp mul (prodMap mul (C.id carrier)) =
    C.comp mul (C.comp (prodMap (C.id carrier) mul) (assocProd carrier carrier carrier))
  mul_comm : C.comp mul (swap carrier carrier) = mul
  mul_unit_left : C.comp mul (C.pair (C.comp unit (C.toTerm carrier)) (C.id carrier)) = C.id carrier
  mul_inv_left : C.comp mul (C.pair inv (C.id carrier)) = C.comp unit (C.toTerm carrier)

/-- Pointwise (convolution) multiplication of two morphisms `X → B` into an abelian group object. -/
def convMor {C : CartClosedEqCat} {X : C.Obj} (B : AbObj C)
    (f g : C.Hom X B.carrier) : C.Hom X B.carrier :=
  C.comp B.mul (C.pair f g)

/-- A morphism of abelian group objects in `C` (i.e. a bicommutative Hopf algebra homomorphism). -/
structure AbHom {C : CartClosedEqCat} (A B : AbObj C) where
  toHom : C.Hom A.carrier B.carrier
  map_mul : C.comp toHom A.mul = C.comp B.mul (prodMap toHom toHom)

/-- A Goerss bilinear map `A × B → D` between abelian group objects in `C`:
    a morphism in `C` that is a homomorphism in each variable separately. -/
structure BilinMap {C : CartClosedEqCat} (A B D : AbObj C) where
  toHom : C.Hom (C.prod A.carrier B.carrier) D.carrier
  bilin_left :
    C.comp toHom (prodMap A.mul (C.id B.carrier)) =
      convMor D
        (C.comp toHom (C.pair (C.comp C.fst C.fst) C.snd))
        (C.comp toHom (C.pair (C.comp C.snd C.fst) C.snd))
  bilin_right :
    C.comp toHom (prodMap (C.id A.carrier) B.mul) =
      convMor D
        (C.comp toHom (C.pair C.fst (C.comp C.fst C.snd)))
        (C.comp toHom (C.pair C.fst (C.comp C.snd C.snd)))

/-- Grouplike elements of an abelian group object `A` (global elements `1 → A`, i.e.
    coalgebra maps `k → A`). -/
abbrev Grouplike {C : CartClosedEqCat} (A : AbObj C) : Type :=
  C.Hom C.term A.carrier

/-- Multiplication of two grouplike elements in `A`. -/
def grouplikeMul {C : CartClosedEqCat} (A : AbObj C) (x y : Grouplike A) : Grouplike A :=
  convMor A x y

/-- Left-hand morphism `B^A → B^{A × A}` sending `f` to `(a₁, a₂) ↦ f(a₁ · a₂)`. -/
def mulPresLhs {C : CartClosedEqCat} (A B : AbObj C) :
    C.Hom (C.exp A.carrier B.carrier) (C.exp (C.prod A.carrier A.carrier) B.carrier) :=
  C.curry (C.comp C.eval (prodMap (C.id (C.exp A.carrier B.carrier)) A.mul))

/-- Right-hand morphism `B^A → B^{A × A}` sending `f` to `(a₁, a₂) ↦ f(a₁) · f(a₂)`. -/
def mulPresRhs {C : CartClosedEqCat} (A B : AbObj C) :
    C.Hom (C.exp A.carrier B.carrier) (C.exp (C.prod A.carrier A.carrier) B.carrier) :=
  C.curry (convMor B
    (C.comp C.eval (C.pair C.fst (C.comp C.fst C.snd)))
    (C.comp C.eval (C.pair C.fst (C.comp C.snd C.snd))))

/-- A grouplike-representing object `U` in `AbObj C` (modeling the group ring `k[ℤ]`,
    whose morphisms into any `A` are naturally in bijection with `Grouplike A`). -/
structure GroupRingUnit (C : CartClosedEqCat) where
  obj : AbObj C
  gen : Grouplike obj
  toGrouplike : ∀ {A : AbObj C}, AbHom obj A → Grouplike A
  fromGrouplike : ∀ {A : AbObj C}, Grouplike A → AbHom obj A
  toGrouplike_def : ∀ {A : AbObj C} (f : AbHom obj A), toGrouplike f = C.comp f.toHom gen
  left_inv : ∀ {A : AbObj C} (f : AbHom obj A), fromGrouplike (toGrouplike f) = f
  right_inv : ∀ {A : AbObj C} (g : Grouplike A), toGrouplike (fromGrouplike g) = g

/-- **Main Theorem (MathOverflow 56197)**:
    In every Cartesian closed category `C` with equalizers (in particular `CoAlg_k`), for any
    two abelian group objects `A, B : AbObj C` (bicommutative Hopf algebras):
    1. The equalizer `H.carrier = C.eqObj (mulPresLhs A B) (mulPresRhs A B)` inside the
       exponential `C.exp A.carrier B.carrier` (Sweedler measuring coalgebra) carries an
       abelian group object structure `H : AbObj C`.
    2. **Goerss tensor-hom adjunction**: For every `D : AbObj C`, there are mutual inverses
       `toBilin : AbHom D H → BilinMap D A B` and `ofBilin : BilinMap D A B → AbHom D H`
       preserving convolution multiplication (for any `f₁, f₂, f₁₂ : AbHom D H` with
       `f₁₂.toHom = convMor H f₁.toHom f₂.toHom`, `(toBilin f₁₂).toHom = convMor B ...`).
    3. **Grouplike elements**: There are mutual inverses
       `glToHom : Grouplike H → AbHom A B` and `homToGl : AbHom A B → Grouplike H`
       sending multiplication of grouplike elements in `H` to convolution of Hopf algebra
       morphisms in `AbHom A B`.
    4. **Group-ring unit `k[ℤ]`**: For any grouplike-representing unit `U : GroupRingUnit C`,
       both `BilinMap U.obj A B` and `AbHom U.obj H` are in explicit convolution-preserving
       bijection with `AbHom A B`. -/
theorem main :
    ∀ (C : CartClosedEqCat) (A B : AbObj C),
      ∃ H : AbObj C,
        H.carrier = C.eqObj (mulPresLhs A B) (mulPresRhs A B) ∧
        (∀ D : AbObj C,
          ∃ (toBilin : AbHom D H → BilinMap D A B) (ofBilin : BilinMap D A B → AbHom D H),
            (∀ f : AbHom D H, ofBilin (toBilin f) = f) ∧
            (∀ φ : BilinMap D A B, toBilin (ofBilin φ) = φ) ∧
            (∀ (f₁ f₂ f₁₂ : AbHom D H),
              f₁₂.toHom = convMor H f₁.toHom f₂.toHom →
              (toBilin f₁₂).toHom = convMor B (toBilin f₁).toHom (toBilin f₂).toHom)) ∧
        (∃ (glToHom : Grouplike H → AbHom A B) (homToGl : AbHom A B → Grouplike H),
          (∀ g : Grouplike H, homToGl (glToHom g) = g) ∧
          (∀ f : AbHom A B, glToHom (homToGl f) = f) ∧
          (∀ g₁ g₂ : Grouplike H,
            (glToHom (grouplikeMul H g₁ g₂)).toHom =
              convMor B (glToHom g₁).toHom (glToHom g₂).toHom)) ∧
        (∀ U : GroupRingUnit C,
          (∃ (uToHom : BilinMap U.obj A B → AbHom A B) (homToU : AbHom A B → BilinMap U.obj A B),
            (∀ φ : BilinMap U.obj A B, homToU (uToHom φ) = φ) ∧
            (∀ f : AbHom A B, uToHom (homToU f) = f) ∧
            (∀ (φ₁ φ₂ φ₁₂ : BilinMap U.obj A B),
              φ₁₂.toHom = convMor B φ₁.toHom φ₂.toHom →
              (uToHom φ₁₂).toHom = convMor B (uToHom φ₁).toHom (uToHom φ₂).toHom)) ∧
          (∃ (uHToHom : AbHom U.obj H → AbHom A B) (homToUH : AbHom A B → AbHom U.obj H),
            (∀ u : AbHom U.obj H, homToUH (uHToHom u) = u) ∧
            (∀ f : AbHom A B, uHToHom (homToUH f) = f) ∧
            (∀ (u₁ u₂ u₁₂ : AbHom U.obj H),
              u₁₂.toHom = convMor H u₁.toHom u₂.toHom →
              (uHToHom u₁₂).toHom = convMor B (uHToHom u₁).toHom (uHToHom u₂).toHom))) := by
  sorry

end OMA.S_mo_56197
