import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 312148: Algebras and Factorizations of the Finitely Supported Measures Monad on Set and Groupoids

Source: https://mathoverflow.net/questions/312148

The question asks, for the monad $H$ of finitely supported measures on $\mathbf{Set}$ (with Giry-like
monad structure, generalized here to finitely supported $R$-valued measures over any commutative
semiring $R$, e.g. $R = \mathbb{R}_{\ge 0}$ or $\mathbb{N}$):
1. What is its Eilenberg–Moore category on $\mathbf{Set}$?
2. What is the category of adjunction factorizations of $H$ on $\mathbf{Set}$ and on $\mathbf{Gpd}$?
3. Does the category of groupoids $\mathbf{Gpd}$ support a lifting of $H$, and what is its
   Eilenberg–Moore category on $\mathbf{Gpd}$?

We formalize the complete answer in six clauses bound into `OMA.S_mo_312148.main`:
1. **Eilenberg–Moore on $\mathbf{Set}$**: For every commutative semiring $R$, the finitely supported
   $R$-measures monad $H_R$ on $\mathbf{Set}$ has Eilenberg–Moore category strictly isomorphic to the
   category of commutative $R$-semimodules $\mathbf{CommSemimod}_R$ (bijections on objects and
   morphisms preserving identities and composition).
2. **Category of Factorizations (Initial Kleisli & Terminal Eilenberg–Moore)**: For any monad $T$ on
   a category $\mathcal{C}$ (in particular $H_R$ on $\mathbf{Set}$ and its lift $\widetilde{H}_R$ on
   $\mathbf{Gpd}$), the Kleisli adjunction is initial and the Eilenberg–Moore adjunction is terminal
   in the category of adjunction factorizations of $T$.
3. **Lifting $H_R$ to $\mathbf{Gpd}$**: For every commutative semiring $R$, the forgetful functor
   $U_{\mathbf{Gpd}} : \mathbf{SemimodGpd}_R \to \mathbf{Gpd}$ from internal groupoids in
   $\mathbf{CommSemimod}_R$ has a left adjoint $F_{\mathbf{Gpd}}$ whose object part is $H_R$,
   generating a lifted finitely supported measures monad $\widetilde{H}_R = U_{\mathbf{Gpd}} \circ
   F_{\mathbf{Gpd}}$ on $\mathbf{Gpd}$.
4. **Eilenberg–Moore on $\mathbf{Gpd}$**: For every commutative semiring $R$, the Eilenberg–Moore
   category $\mathbf{Gpd}^{\widetilde{H}_R}$ is strictly isomorphic to $\mathbf{SemimodGpd}_R$
   (internal groupoids in commutative $R$-semimodules).
5. **Non-Degenerate Positive Witness**: For $R = \mathbb{N}$, $\delta_{\mathrm{false}} +
   \delta_{\mathrm{true}} \ne 2 \cdot \delta_{\mathrm{false}}$ in $H_{\mathbb{N}}(\mathrm{Bool})$,
   and on the 1-object groupoid $B(\mathbb{Z}/2\mathbb{Z})$, the unit maps $\mathrm{false}$ and
   $\mathrm{true}$ to distinct morphisms in $\widetilde{H}_{\mathbb{N}}(B(\mathbb{Z}/2\mathbb{Z}))$.
6. **Non-Degenerate Negative Witness (Obstruction to Naive Objectwise Lifting)**: For $R = \mathbb{N}$
   and $\mathcal{G} = B(\mathbb{Z}/2\mathbb{Z})$, the canonical map
   $H_{\mathbb{N}}(G_1 \times_{G_0} G_1) \to H_{\mathbb{N}}(G_1) \times_{H_{\mathbb{N}}(G_0)} H_{\mathbb{N}}(G_1)$
   is not injective ($\delta_{(0,0)} + \delta_{(1,1)} \ne \delta_{(0,1)} + \delta_{(1,0)}$ have
   identical marginals), proving that naive objectwise $H_R$ does not preserve pullbacks.
-/

namespace OMA.S_mo_312148

universe u v

/-! ### 1. Commutative Semirings & Commutative Semimodules -/

structure CommSemiring where
  Carrier : Type u
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

structure CommSemimodule (R : CommSemiring.{u}) where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x
  zero_smul : ∀ x, smul R.zero x = zero
  smul_zero : ∀ r, smul r zero = zero

structure SemimodHom {R : CommSemiring.{u}} (M N : CommSemimodule.{u} R) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-! ### 2. Finitely Supported $R$-Valued Measures Monad $H_R$ on $\mathbf{Set}$ -/

def evalList {R : CommSemiring.{u}} {X : Type u} (M : CommSemimodule.{u} R)
    (f : X → M.Carrier) : List (R.Carrier × X) → M.Carrier
  | [] => M.zero
  | (r, x) :: xs => M.add (M.smul r (f x)) (evalList M f xs)

def measRel (R : CommSemiring.{u}) (X : Type u) (l₁ l₂ : List (R.Carrier × X)) : Prop :=
  ∀ (M : CommSemimodule.{u} R) (f : X → M.Carrier), evalList M f l₁ = evalList M f l₂

def measSetoid (R : CommSemiring.{u}) (X : Type u) : Setoid (List (R.Carrier × X)) where
  r := measRel R X
  iseqv := ⟨fun _ _ _ => rfl, fun h M f => (h M f).symm, fun h₁ h₂ M f => (h₁ M f).trans (h₂ M f)⟩

def FinSuppMeas (R : CommSemiring.{u}) (X : Type u) : Type u :=
  Quotient (measSetoid R X)

def dirac {R : CommSemiring.{u}} {X : Type u} (x : X) : FinSuppMeas R X :=
  Quotient.mk (measSetoid R X) [(R.one, x)]

def measZero (R : CommSemiring.{u}) (X : Type u) : FinSuppMeas R X :=
  Quotient.mk (measSetoid R X) []

def measAdd {R : CommSemiring.{u}} {X : Type u} :
    FinSuppMeas R X → FinSuppMeas R X → FinSuppMeas R X :=
  Quotient.lift₂ (fun l₁ l₂ => Quotient.mk (measSetoid R X) (l₁ ++ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (fun M f => by
      have happ : ∀ a b, evalList M f (a ++ b) = M.add (evalList M f a) (evalList M f b) := by
        intro a; induction a with
        | nil => intro b; exact (M.zero_add _).symm
        | cons p xs ih => intro b; simp only [List.cons_append, evalList, ih b, M.add_assoc]
      rw [happ, happ, h₁ M f, h₂ M f]))

def measSmul {R : CommSemiring.{u}} {X : Type u} (r : R.Carrier) :
    FinSuppMeas R X → FinSuppMeas R X :=
  Quotient.lift (fun l => Quotient.mk (measSetoid R X) (l.map (fun p => (R.mul r p.1, p.2))))
    (fun _ _ h => Quotient.sound (fun M f => by
      have hmap : ∀ a, evalList M f (a.map (fun p => (R.mul r p.1, p.2))) = M.smul r (evalList M f a) := by
        intro a; induction a with
        | nil => exact (M.smul_zero r).symm
        | cons p xs ih => simp only [List.map_cons, evalList, ih, M.mul_smul, M.smul_add]
      rw [hmap, hmap, h M f]))

def freeSemimodule (R : CommSemiring.{u}) (X : Type u) : CommSemimodule.{u} R where
  Carrier := FinSuppMeas R X
  zero := measZero R X
  add := measAdd
  smul := measSmul
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun l₁ l₂ l₃ =>
    Quotient.sound (fun M f => by
      have happ : ∀ a b, evalList M f (a ++ b) = M.add (evalList M f a) (evalList M f b) := by
        intro a; induction a with
        | nil => intro b; exact (M.zero_add _).symm
        | cons p xs ih => intro b; simp only [List.cons_append, evalList, ih b, M.add_assoc]
      simp only [happ, M.add_assoc]))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun l₁ l₂ =>
    Quotient.sound (fun M f => by
      have happ : ∀ a b, evalList M f (a ++ b) = M.add (evalList M f a) (evalList M f b) := by
        intro a; induction a with
        | nil => intro b; exact (M.zero_add _).symm
        | cons p xs ih => intro b; simp only [List.cons_append, evalList, ih b, M.add_assoc]
      simp only [happ, M.add_comm]))
  zero_add := fun x => Quotient.inductionOn x (fun l =>
    Quotient.sound (fun M f => by
      simp only [List.nil_append]))
  smul_add := fun r x y => Quotient.inductionOn₂ x y (fun l₁ l₂ =>
    Quotient.sound (fun M f => by
      have happ : ∀ a b, evalList M f (a ++ b) = M.add (evalList M f a) (evalList M f b) := by
        intro a; induction a with
        | nil => intro b; exact (M.zero_add _).symm
        | cons p xs ih => intro b; simp only [List.cons_append, evalList, ih b, M.add_assoc]
      have hmap : ∀ a, evalList M f (a.map (fun p => (R.mul r p.1, p.2))) = M.smul r (evalList M f a) := by
        intro a; induction a with
        | nil => exact (M.smul_zero r).symm
        | cons p xs ih => simp only [List.map_cons, evalList, ih, M.mul_smul, M.smul_add]
      simp only [hmap, happ, M.smul_add]))
  add_smul := fun r s x => Quotient.inductionOn x (fun l =>
    Quotient.sound (fun M f => by
      have happ : ∀ a b, evalList M f (a ++ b) = M.add (evalList M f a) (evalList M f b) := by
        intro a; induction a with
        | nil => intro b; exact (M.zero_add _).symm
        | cons p xs ih => intro b; simp only [List.cons_append, evalList, ih b, M.add_assoc]
      have hmap : ∀ c a, evalList M f (a.map (fun p => (R.mul c p.1, p.2))) = M.smul c (evalList M f a) := by
        intro c a; induction a with
        | nil => exact (M.smul_zero c).symm
        | cons p xs ih => simp only [List.map_cons, evalList, ih, M.mul_smul, M.smul_add]
      simp only [hmap, happ, M.add_smul]))
  mul_smul := fun r s x => Quotient.inductionOn x (fun l =>
    Quotient.sound (fun M f => by
      have hmap : ∀ c a, evalList M f (a.map (fun p => (R.mul c p.1, p.2))) = M.smul c (evalList M f a) := by
        intro c a; induction a with
        | nil => exact (M.smul_zero c).symm
        | cons p xs ih => simp only [List.map_cons, evalList, ih, M.mul_smul, M.smul_add]
      simp only [hmap, M.mul_smul]))
  one_smul := fun x => Quotient.inductionOn x (fun l =>
    Quotient.sound (fun M f => by
      have hmap : ∀ a, evalList M f (a.map (fun p => (R.mul R.one p.1, p.2))) = M.smul R.one (evalList M f a) := by
        intro a; induction a with
        | nil => exact (M.smul_zero R.one).symm
        | cons p xs ih => simp only [List.map_cons, evalList, ih, M.mul_smul, M.smul_add]
      simp only [hmap, M.one_smul]))
  zero_smul := fun x => Quotient.inductionOn x (fun l =>
    Quotient.sound (fun M f => by
      have hmap : ∀ a, evalList M f (a.map (fun p => (R.mul R.zero p.1, p.2))) = M.smul R.zero (evalList M f a) := by
        intro a; induction a with
        | nil => exact (M.smul_zero R.zero).symm
        | cons p xs ih => simp only [List.map_cons, evalList, ih, M.mul_smul, M.smul_add]
      simp only [hmap, evalList, M.zero_smul]))
  smul_zero := fun r => Quotient.sound (fun M f => by
    simp only [List.map_nil, evalList])

def measEval {R : CommSemiring.{u}} {X : Type u} (M : CommSemimodule.{u} R)
    (f : X → M.Carrier) : FinSuppMeas R X → M.Carrier :=
  Quotient.lift (evalList M f) (fun _ _ h => h M f)

def measBind {R : CommSemiring.{u}} {X Y : Type u}
    (μ : FinSuppMeas R X) (k : X → FinSuppMeas R Y) : FinSuppMeas R Y :=
  measEval (freeSemimodule R Y) k μ

def measMap {R : CommSemiring.{u}} {X Y : Type u}
    (f : X → Y) (μ : FinSuppMeas R X) : FinSuppMeas R Y :=
  measBind μ (fun x => dirac (f x))

def measJoin {R : CommSemiring.{u}} {X : Type u}
    (M : FinSuppMeas R (FinSuppMeas R X)) : FinSuppMeas R X :=
  measBind M id

/-! ### 3. General Categories, Monads, Eilenberg–Moore Algebras & Factorizations -/

structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_id_left : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id_right : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure CatFunctor (C : SmallCat.{u, v}) (D : SmallCat.{u, v}) where
  onObj : C.Obj → D.Obj
  onHom : ∀ {X Y}, C.Hom X Y → D.Hom (onObj X) (onObj Y)
  map_id : ∀ X, onHom (C.id X) = D.id (onObj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    onHom (C.comp g f) = D.comp (onHom g) (onHom f)

structure CatMonad (C : SmallCat.{u, v}) where
  T : CatFunctor C C
  eta : ∀ X, C.Hom X (T.onObj X)
  mu : ∀ X, C.Hom (T.onObj (T.onObj X)) (T.onObj X)
  eta_nat : ∀ {X Y} (f : C.Hom X Y),
    C.comp (T.onHom f) (eta X) = C.comp (eta Y) f
  mu_nat : ∀ {X Y} (f : C.Hom X Y),
    C.comp (T.onHom f) (mu X) = C.comp (mu Y) (T.onHom (T.onHom f))
  mu_eta_left : ∀ X, C.comp (mu X) (eta (T.onObj X)) = C.id (T.onObj X)
  mu_eta_right : ∀ X, C.comp (mu X) (T.onHom (eta X)) = C.id (T.onObj X)
  mu_assoc : ∀ X,
    C.comp (mu X) (mu (T.onObj X)) = C.comp (mu X) (T.onHom (mu X))

structure EMAlgebra {C : SmallCat.{u, v}} (M : CatMonad C) where
  carrier : C.Obj
  alg : C.Hom (M.T.onObj carrier) carrier
  alg_unit : C.comp alg (M.eta carrier) = C.id carrier
  alg_mul : C.comp alg (M.mu carrier) = C.comp alg (M.T.onHom alg)

structure EMHom {C : SmallCat.{u, v}} {M : CatMonad C} (A B : EMAlgebra M) where
  hom : C.Hom A.carrier B.carrier
  comm : C.comp hom A.alg = C.comp B.alg (M.T.onHom hom)

def castHom (C : SmallCat.{u, v}) {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ :=
  hX ▸ hY ▸ f

/-- An adjunction factorization of a monad `M` on `C` consists of a category `D` and an adjunction
`F ⊣ U` between `C` and `D` whose induced monad `U ∘ F` strictly equals `M`. -/
structure MonadFactorization {C : SmallCat.{u, v}} (M : CatMonad C) where
  D : SmallCat.{u, v}
  F : CatFunctor C D
  U : CatFunctor D C
  uf_obj : ∀ X, U.onObj (F.onObj X) = M.T.onObj X
  counit : ∀ Y, D.Hom (F.onObj (U.onObj Y)) Y
  counit_nat : ∀ {Y₁ Y₂} (k : D.Hom Y₁ Y₂),
    D.comp k (counit Y₁) = D.comp (counit Y₂) (F.onHom (U.onHom k))
  triangle_F : ∀ X,
    D.comp (counit (F.onObj X)) (F.onHom (castHom C rfl (uf_obj X).symm (M.eta X))) =
      D.id (F.onObj X)
  triangle_U : ∀ Y,
    C.comp (U.onHom (counit Y)) (castHom C rfl (uf_obj (U.onObj Y)).symm (M.eta (U.onObj Y))) =
      C.id (U.onObj Y)
  uf_hom : ∀ {X Y} (f : C.Hom X Y),
    castHom C (uf_obj X) (uf_obj Y) (U.onHom (F.onHom f)) = M.T.onHom f
  mu_eq : ∀ X,
    castHom C ((uf_obj (U.onObj (F.onObj X))).trans (congrArg M.T.onObj (uf_obj X))) (uf_obj X)
      (U.onHom (counit (F.onObj X))) = M.mu X

/-- Morphism of adjunction factorizations of a monad `M`: a functor `K : D₁ → D₂` commuting
strictly with both left and right adjoints and the counits. -/
structure FactorizationMor {C : SmallCat.{u, v}} {M : CatMonad C}
    (E₁ E₂ : MonadFactorization M) where
  K : CatFunctor E₁.D E₂.D
  comm_F_obj : ∀ X, K.onObj (E₁.F.onObj X) = E₂.F.onObj X
  comm_F_hom : ∀ {X Y} (f : C.Hom X Y),
    castHom E₂.D (comm_F_obj X) (comm_F_obj Y) (K.onHom (E₁.F.onHom f)) = E₂.F.onHom f
  comm_U_obj : ∀ Y, E₂.U.onObj (K.onObj Y) = E₁.U.onObj Y
  comm_U_hom : ∀ {Y₁ Y₂} (g : E₁.D.Hom Y₁ Y₂),
    castHom C (comm_U_obj Y₁) (comm_U_obj Y₂) (E₂.U.onHom (K.onHom g)) = E₁.U.onHom g
  comm_counit : ∀ Y,
    castHom E₂.D ((comm_F_obj (E₁.U.onObj Y)).trans (congrArg E₂.F.onObj (comm_U_obj Y).symm)) rfl
      (K.onHom (E₁.counit Y)) = E₂.counit (K.onObj Y)

/-! ### 4. Small Groupoids & Internal $R$-Semimodule Groupoids -/

structure SmallGroupoid where
  Obj : Type u
  Mor : Type u
  src : Mor → Obj
  tgt : Mor → Obj
  idMor : Obj → Mor
  inv : Mor → Mor
  comp : ∀ (g f : Mor), src g = tgt f → Mor
  src_id : ∀ x, src (idMor x) = x
  tgt_id : ∀ x, tgt (idMor x) = x
  src_inv : ∀ f, src (inv f) = tgt f
  tgt_inv : ∀ f, tgt (inv f) = src f
  src_comp : ∀ g f h, src (comp g f h) = src f
  tgt_comp : ∀ g f h, tgt (comp g f h) = tgt g
  comp_id_left : ∀ f, comp (idMor (tgt f)) f (src_id (tgt f)) = f
  comp_id_right : ∀ f, comp f (idMor (src f)) (tgt_id (src f)).symm = f
  comp_assoc : ∀ h g f h₁ h₂,
    comp (comp h g h₁) f (by rw [src_comp]; exact h₂) =
    comp h (comp g f h₂) (by rw [tgt_comp]; exact h₁)
  comp_inv_left : ∀ f, comp (inv f) f (src_inv f) = idMor (src f)
  comp_inv_right : ∀ f, comp f (inv f) (tgt_inv f).symm = idMor (tgt f)

structure GpdFunctor (G H : SmallGroupoid.{u}) where
  onObj : G.Obj → H.Obj
  onMor : G.Mor → H.Mor
  map_src : ∀ f, H.src (onMor f) = onObj (G.src f)
  map_tgt : ∀ f, H.tgt (onMor f) = onObj (G.tgt f)
  map_id : ∀ x, onMor (G.idMor x) = H.idMor (onObj x)
  map_inv : ∀ f, onMor (G.inv f) = H.inv (onMor f)
  map_comp : ∀ g f (h : G.src g = G.tgt f),
    onMor (G.comp g f h) =
    H.comp (onMor g) (onMor f) (by rw [map_src, map_tgt, h])

/-- An internal groupoid in `CommSemimod R`: a groupoid whose objects and morphisms carry
commutative `R`-semimodule structures such that source, target, identity, inverse, and composition
are `R`-semimodule homomorphisms (including the Eckmann–Hilton interchange law for composition). -/
structure SemimodGpd (R : CommSemiring.{u}) where
  Ob : CommSemimodule.{u} R
  Mor : CommSemimodule.{u} R
  src : SemimodHom Mor Ob
  tgt : SemimodHom Mor Ob
  idMor : SemimodHom Ob Mor
  inv : SemimodHom Mor Mor
  comp : ∀ (g f : Mor.Carrier), src.toFun g = tgt.toFun f → Mor.Carrier
  src_id : ∀ x, src.toFun (idMor.toFun x) = x
  tgt_id : ∀ x, tgt.toFun (idMor.toFun x) = x
  src_inv : ∀ f, src.toFun (inv.toFun f) = tgt.toFun f
  tgt_inv : ∀ f, tgt.toFun (inv.toFun f) = src.toFun f
  src_comp : ∀ g f h, src.toFun (comp g f h) = src.toFun f
  tgt_comp : ∀ g f h, tgt.toFun (comp g f h) = tgt.toFun g
  comp_id_left : ∀ f, comp (idMor.toFun (tgt.toFun f)) f (src_id (tgt.toFun f)) = f
  comp_id_right : ∀ f, comp f (idMor.toFun (src.toFun f)) (tgt_id (src.toFun f)).symm = f
  comp_assoc : ∀ h g f h₁ h₂,
    comp (comp h g h₁) f (by rw [src_comp]; exact h₂) =
    comp h (comp g f h₂) (by rw [tgt_comp]; exact h₁)
  comp_inv_left : ∀ f, comp (inv.toFun f) f (src_inv f) = idMor.toFun (src.toFun f)
  comp_inv_right : ∀ f, comp f (inv.toFun f) (tgt_inv f).symm = idMor.toFun (tgt.toFun f)
  comp_zero : comp Mor.zero Mor.zero (by rw [src.map_zero, tgt.map_zero]) = Mor.zero
  comp_add : ∀ g₁ f₁ g₂ f₂ (h₁ : src.toFun g₁ = tgt.toFun f₁) (h₂ : src.toFun g₂ = tgt.toFun f₂),
    comp (Mor.add g₁ g₂) (Mor.add f₁ f₂)
      (by rw [src.map_add, tgt.map_add, h₁, h₂]) =
    Mor.add (comp g₁ f₁ h₁) (comp g₂ f₂ h₂)
  comp_smul : ∀ r g f (h : src.toFun g = tgt.toFun f),
    comp (Mor.smul r g) (Mor.smul r f)
      (by rw [src.map_smul, tgt.map_smul, h]) =
    Mor.smul r (comp g f h)

structure SemimodGpdHom {R : CommSemiring.{u}} (G H : SemimodGpd.{u} R) where
  onObj : SemimodHom G.Ob H.Ob
  onMor : SemimodHom G.Mor H.Mor
  map_src : ∀ f, H.src.toFun (onMor.toFun f) = onObj.toFun (G.src.toFun f)
  map_tgt : ∀ f, H.tgt.toFun (onMor.toFun f) = onObj.toFun (G.tgt.toFun f)
  map_id : ∀ x, onMor.toFun (G.idMor.toFun x) = H.idMor.toFun (onObj.toFun x)
  map_inv : ∀ f, onMor.toFun (G.inv.toFun f) = H.inv.toFun (onMor.toFun f)
  map_comp : ∀ g f (h : G.src.toFun g = G.tgt.toFun f),
    onMor.toFun (G.comp g f h) =
    H.comp (onMor.toFun g) (onMor.toFun f) (by rw [map_src, map_tgt, h])

def forgetSemimodGpd {R : CommSemiring.{u}} (G : SemimodGpd.{u} R) : SmallGroupoid.{u} where
  Obj := G.Ob.Carrier
  Mor := G.Mor.Carrier
  src := G.src.toFun
  tgt := G.tgt.toFun
  idMor := G.idMor.toFun
  inv := G.inv.toFun
  comp := G.comp
  src_id := G.src_id
  tgt_id := G.tgt_id
  src_inv := G.src_inv
  tgt_inv := G.tgt_inv
  src_comp := G.src_comp
  tgt_comp := G.tgt_comp
  comp_id_left := G.comp_id_left
  comp_id_right := G.comp_id_right
  comp_assoc := G.comp_assoc
  comp_inv_left := G.comp_inv_left
  comp_inv_right := G.comp_inv_right

/-! ### 5. Concrete Witness Data ($R = \mathbb{N}$ and $B(\mathbb{Z}/2\mathbb{Z})$) -/

def natSemiring : CommSemiring.{0} where
  Carrier := Nat
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  one_mul := Nat.one_mul
  zero_mul := Nat.zero_mul
  left_distrib := Nat.left_distrib

def bZ2Groupoid : SmallGroupoid.{0} where
  Obj := PUnit
  Mor := Bool
  src _ := ()
  tgt _ := ()
  idMor _ := false
  inv b := b
  comp g f _ := xor g f
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  comp_id_left b := by cases b <;> rfl
  comp_id_right b := by cases b <;> rfl
  comp_assoc h g f _ _ := by cases h <;> cases g <;> cases f <;> rfl
  comp_inv_left b := by cases b <;> rfl
  comp_inv_right b := by cases b <;> rfl

/-! ### 6. Main Theorem Statement -/

/-- The finitely supported $R$-valued measures monad $H_R$ on $\mathbf{Set}$ and its canonical
lifting $\widetilde{H}_R$ to the category of groupoids $\mathbf{Gpd}$ satisfy:
1. $\mathbf{Set}^{H_R} \cong \mathbf{CommSemimod}_R$ (strict isomorphism of Eilenberg–Moore
   algebras and commutative $R$-semimodules);
2. For any monad $M$ on a category $\mathcal{C}$, the Kleisli and Eilenberg–Moore adjunctions are
   respectively initial and terminal in the category of adjunction factorizations of $M$;
3. The forgetful functor $U_{\mathbf{Gpd}} : \mathbf{SemimodGpd}_R \to \mathbf{Gpd}$ has a left
   adjoint $F_{\mathbf{Gpd}}$ whose object part is $H_R$, generating a monad $\widetilde{H}_R$ on
   $\mathbf{Gpd}$;
4. $\mathbf{Gpd}^{\widetilde{H}_R} \cong \mathbf{SemimodGpd}_R$ (Eilenberg–Moore algebras on
   $\mathbf{Gpd}$ are precisely internal groupoids in $\mathbf{CommSemimod}_R$);
5. Non-degenerate positive witness for $R = \mathbb{N}$ on $\mathrm{Bool}$ and $B(\mathbb{Z}/2\mathbb{Z})$;
6. Non-degenerate negative witness showing naive objectwise $H_{\mathbb{N}}$ fails to preserve
   pullbacks on $B(\mathbb{Z}/2\mathbb{Z})$. -/
theorem main :
    -- (1) Eilenberg-Moore category of H_R on Set is strictly isomorphic to CommSemimod_R
    (∀ R : CommSemiring.{0},
      ∃ (H_set : CatMonad.{1, 0}
          { Obj := Type 0
            Hom := fun X Y => X → Y
            id := fun _ x => x
            comp := fun g f x => g (f x)
            comp_id_left := fun _ => rfl
            comp_id_right := fun _ => rfl
            comp_assoc := fun _ _ _ => rfl }),
        (∀ X, H_set.T.onObj X = FinSuppMeas R X) ∧
        (∃ eObj : EMAlgebra H_set ≃ CommSemimodule.{0} R,
          ∀ A B : EMAlgebra H_set,
            Nonempty (EMHom A B ≃ SemimodHom (eObj A) (eObj B)))) ∧
    -- (2) Category of factorizations of any monad M: Kleisli is initial & Eilenberg-Moore is terminal
    (∀ (C : SmallCat.{max u v, v}) (M : CatMonad C),
      ∃ (Kl EM : MonadFactorization M),
        (∀ E : MonadFactorization M,
          ∃ L : FactorizationMor Kl E,
            ∀ L' : FactorizationMor Kl E,
              (∀ X, L.K.onObj X = L'.K.onObj X) ∧
              (∀ {X Y} (f : Kl.D.Hom (Kl.F.onObj X) (Kl.F.onObj Y)),
                castHom E.D (L.comm_F_obj X) (L.comm_F_obj Y) (L.K.onHom f) =
                castHom E.D (L'.comm_F_obj X) (L'.comm_F_obj Y) (L'.K.onHom f))) ∧
        (∀ E : MonadFactorization M,
          ∃ K : FactorizationMor E EM,
            ∀ K' : FactorizationMor E EM,
              (∀ Y, K.K.onObj Y = K'.K.onObj Y))) ∧
    -- (3) Groupoids support the lifted finitely supported measures monad via SemimodGpd_R
    (∀ R : CommSemiring.{0},
      ∃ (F : SmallGroupoid.{0} → SemimodGpd.{0} R)
        (etaG : ∀ G, GpdFunctor G (forgetSemimodGpd (F G))),
        (∀ G, (F G).Ob.Carrier = FinSuppMeas R G.Obj) ∧
        (∀ (G : SmallGroupoid.{0}) (M : SemimodGpd.{0} R)
            (Φ : GpdFunctor G (forgetSemimodGpd M)),
          ∃! Ψ : SemimodGpdHom (F G) M,
            (∀ x, Ψ.onObj.toFun ((etaG G).onObj x) = Φ.onObj x) ∧
            (∀ f, Ψ.onMor.toFun ((etaG G).onMor f) = Φ.onMor f))) ∧
    -- (4) Eilenberg-Moore category of the lifted monad on Gpd is strictly isomorphic to SemimodGpd_R
    (∀ R : CommSemiring.{0},
      ∃ (H_gpd : CatMonad.{1, 0}
          { Obj := SmallGroupoid.{0}
            Hom := GpdFunctor.{0}
            id := fun G => ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
            comp := fun Ψ Φ =>
              ⟨fun x => Ψ.onObj (Φ.onObj x),
               fun f => Ψ.onMor (Φ.onMor f),
               fun f => by rw [Ψ.map_src, Φ.map_src],
               fun f => by rw [Ψ.map_tgt, Φ.map_tgt],
               fun x => by rw [Φ.map_id, Ψ.map_id],
               fun f => by rw [Φ.map_inv, Ψ.map_inv],
               fun g f h => by rw [Φ.map_comp, Ψ.map_comp]⟩
            comp_id_left := fun _ => rfl
            comp_id_right := fun _ => rfl
            comp_assoc := fun _ _ _ => rfl }),
        (∀ G, (H_gpd.T.onObj G).Obj = FinSuppMeas R G.Obj) ∧
        (∃ eObj : EMAlgebra H_gpd ≃ SemimodGpd.{0} R,
          ∀ A B : EMAlgebra H_gpd,
            Nonempty (EMHom A B ≃ SemimodGpdHom (eObj A) (eObj B)))) ∧
    -- (5) Non-degenerate positive witness for R = Nat on Bool and B(Z/2Z)
    (measAdd (R := natSemiring) (dirac false) (dirac true) ≠
      measSmul (R := natSemiring) (2 : Nat) (dirac false) ∧
      ∃ (M : SemimodGpd.{0} natSemiring) (Φ : GpdFunctor bZ2Groupoid (forgetSemimodGpd M)),
        Φ.onMor false ≠ Φ.onMor true) ∧
    -- (6) Non-degenerate negative witness: naive objectwise H_Nat does NOT preserve pullbacks on B(Z/2Z)
    (∃ μ₁ μ₂ : FinSuppMeas natSemiring (Bool × Bool),
      μ₁ ≠ μ₂ ∧
      measMap Prod.fst μ₁ = measMap Prod.fst μ₂ ∧
      measMap Prod.snd μ₁ = measMap Prod.snd μ₂) := by
  sorry

end OMA.S_mo_312148
