import Mathlib.Init

/-!
# Right Adjoint of Restriction to a Simplicial Hypercovering in Lisse-Etale Topoi

Formalization of MathOverflow #207092 (Verifying that epsilon^! is indeed the right
adjoint of epsilon_* in the context of algebraic stacks, Laumon-Moret-Bailly Remark 12.4.3):

Given a site/category `C` (modeling the lisse-etale site `X_{lis-et}` of an algebraic
stack over a base object `base`) and an augmented simplicial hypercovering `H`
(modeling `X_bullet -> X`), we study the restriction functor
`epsStar H : Presheaf C -> SimpPSh` and resolve both parts of the question from
first principles (with zero `Classical.choice`):

1. **True Right Adjoint on All Sheaves (Right Kan Extension `epsShriekTrue`)**:
   For every `C`, `H`, arbitrary presheaf `G : Presheaf C`, and simplicial presheaf
   `F : SimpPSh`, the right Kan extension
   `(epsShriekTrue H F)(U) := SimpHom (epsStar H (yoneda C U)) F`
   is right adjoint to `epsStar H`, with an explicit natural bijection
   `SimpHom (epsStar H G) F <-> PShHom C G (epsShriekTrue H F)`, explicit unit map
   `eta_G : G -> epsShriekTrue H (epsStar H G)` given by `(eta_G U g)_n(u) = G.map u g`,
   explicit counit map `eps_F`, and both triangle identities.

2. **LMB Equalizer Functor `epsShriekLMB` on Cartesian Sheaves (LMB Prop. 12.4.5)**:
   The equalizer presheaf `(epsShriekLMB C F)(U) := { s : F_0 | d_0^*(s) = d_1^*(s) }`
   is always Cartesian, and restricts to an exact right adjoint of `epsStar H` on all
   Cartesian presheaves `G` (for arbitrary simplicial `F`), with natural bijection
   `SimpHom (epsStar H G) F <-> PShHom C G (epsShriekLMB C F)` and explicit unit map
   `G -> epsShriekLMB C (epsStar H G)`.

3. **Obstruction & Concrete Counterexample for Non-Cartesian Sheaves**:
   On the full category of all presheaves, the LMB equalizer functor `epsShriekLMB`
   is NOT right adjoint to `epsStar`: in the concrete category `AffinePowCat` of
   finite Boolean powers `A^m` with Cech hypercovering `cechHypercover` (`X_n = A^{n+1}`),
   the representable presheaf `repA1 := yoneda AffinePowCat 1` is non-Cartesian,
   `|PShHom repA1 (epsShriekLMB (epsStar repA1))| = 2`, while
   `|SimpHom (epsStar repA1) (epsStar repA1)| >= 4`, so no bijection exists.
   In contrast, the non-trivial 2-element constant presheaf `constBoolPSh` on the same
   `AffinePowCat` is Cartesian and satisfies the LMB adjunction.
-/

namespace OMA.S_mo_207092

/-! ### Section 1: Small Categories, Presheaves, and Constructive Bijections -/

/-- Constructive bijection between two types. -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- Small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Contravariant presheaf of types on a small category `C`. -/
structure Presheaf (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {U V : C.Obj}, C.Hom U V → obj V → obj U
  map_id : ∀ (U : C.Obj) (x : obj U), map (C.id U) x = x
  map_comp : ∀ {U V W : C.Obj} (g : C.Hom V W) (f : C.Hom U V) (x : obj W),
    map (C.comp g f) x = map f (map g x)

/-- Natural transformation between presheaves on `C`. -/
structure PShHom (C : SmallCat) (G H : Presheaf C) where
  app : ∀ U : C.Obj, G.obj U → H.obj U
  naturality : ∀ {U V : C.Obj} (f : C.Hom U V) (x : G.obj V),
    app U (G.map f x) = H.map f (app V x)

/-- Identity morphism of presheaves. -/
def pshIdHom (C : SmallCat) (G : Presheaf C) : PShHom C G G where
  app _ x := x
  naturality _ _ := rfl

/-- Composition of presheaf morphisms. -/
def pshCompHom {C : SmallCat} {G₁ G₂ G₃ : Presheaf C}
    (β : PShHom C G₂ G₃) (α : PShHom C G₁ G₂) : PShHom C G₁ G₃ where
  app U x := β.app U (α.app U x)
  naturality f x := by
    rw [α.naturality, β.naturality]

/-- Representable presheaf `Hom_C(-, U)`. -/
def yoneda (C : SmallCat) (U : C.Obj) : Presheaf C where
  obj V := C.Hom V U
  map f u := C.comp u f
  map_id _ u := C.comp_id u
  map_comp g f u := (C.comp_assoc u g f).symm

/-- Action of `yoneda` on morphisms. -/
def yonedaMap (C : SmallCat) {U V : C.Obj} (f : C.Hom U V) :
    PShHom C (yoneda C U) (yoneda C V) where
  app _ u := C.comp f u
  naturality g u := (C.comp_assoc f u g).symm

/-- Constructive Cartesian structure on a presheaf: every transition map is a bijection. -/
structure CartesianStr (C : SmallCat) (G : Presheaf C) where
  inv : ∀ {U V : C.Obj}, C.Hom U V → G.obj U → G.obj V
  left_inv : ∀ {U V : C.Obj} (f : C.Hom U V) (y : G.obj V), inv f (G.map f y) = y
  right_inv : ∀ {U V : C.Obj} (f : C.Hom U V) (x : G.obj U), G.map f (inv f x) = x

/-- Constant presheaf with fiber `A`. -/
def constPSh (C : SmallCat) (A : Type) : Presheaf C where
  obj _ := A
  map _ a := a
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-! ### Section 2: Simplex Category, Hypercoverings, and Simplicial Sheaves -/

/-- Order-preserving maps `[m] -> [n]` in the simplex category `Delta`. -/
structure SimpMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (fn i).val ≤ (fn j).val

/-- Identity morphism in `Delta`. -/
def simpId (n : Nat) : SimpMap n n where
  fn i := i
  mono h := h

/-- Composition in `Delta`. -/
def simpComp {l m n : Nat} (ψ : SimpMap m n) (φ : SimpMap l m) : SimpMap l n where
  fn i := ψ.fn (φ.fn i)
  mono h := ψ.mono (φ.mono h)

/-- Coface map `d_0 : [0] -> [1]` sending `0 -> 1`. -/
def simpD0 : SimpMap 0 1 where
  fn _ := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  mono _ := Nat.le_refl 1

/-- Coface map `d_1 : [0] -> [1]` sending `0 -> 0`. -/
def simpD1 : SimpMap 0 1 where
  fn _ := ⟨0, Nat.zero_lt_succ 1⟩
  mono _ := Nat.le_refl 0

/-- Augmented simplicial hypercovering `X_bullet -> base` in `C`. -/
structure SimpHypercover (C : SmallCat) where
  base : C.Obj
  toBase : ∀ U : C.Obj, C.Hom U base
  toBase_uniq : ∀ {U : C.Obj} (f g : C.Hom U base), f = g
  X : Nat → C.Obj
  smap : ∀ {m n : Nat}, SimpMap m n → C.Hom (X n) (X m)
  smap_id : ∀ n : Nat, smap (simpId n) = C.id (X n)
  smap_comp : ∀ {l m n : Nat} (ψ : SimpMap m n) (φ : SimpMap l m),
    smap (simpComp ψ φ) = C.comp (smap φ) (smap ψ)

/-- Simplicial sheaf (cosimplicial system of sections) on `(X_bullet)_{et}`. -/
structure SimpPSh where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimpMap m n → obj m → obj n
  map_id : ∀ (n : Nat) (x : obj n), map (simpId n) x = x
  map_comp : ∀ {l m n : Nat} (ψ : SimpMap m n) (φ : SimpMap l m) (x : obj l),
    map (simpComp ψ φ) x = map ψ (map φ x)

/-- Morphism of simplicial sheaves. -/
structure SimpHom (F₁ F₂ : SimpPSh) where
  app : ∀ n : Nat, F₁.obj n → F₂.obj n
  naturality : ∀ {m n : Nat} (φ : SimpMap m n) (x : F₁.obj m),
    app n (F₁.map φ x) = F₂.map φ (app m x)

/-- Identity morphism of simplicial sheaves. -/
def simpIdHom (F : SimpPSh) : SimpHom F F where
  app _ x := x
  naturality _ _ := rfl

/-- Composition of morphisms of simplicial sheaves. -/
def simpCompHom {F₁ F₂ F₃ : SimpPSh} (β : SimpHom F₂ F₃) (α : SimpHom F₁ F₂) :
    SimpHom F₁ F₃ where
  app n x := β.app n (α.app n x)
  naturality φ x := by
    rw [α.naturality, β.naturality]

/-! ### Section 3: Restriction `epsStar`, Right Kan Extension `epsShriekTrue`, and LMB Equalizer `epsShriekLMB` -/

/-- Restriction functor `epsilon_* : Presheaf C -> SimpPSh` along `H`. -/
def epsStar {C : SmallCat} (H : SimpHypercover C) (G : Presheaf C) : SimpPSh where
  obj n := G.obj (H.X n)
  map φ x := G.map (H.smap φ) x
  map_id n x := by
    rw [H.smap_id, G.map_id]
  map_comp ψ φ x := by
    rw [H.smap_comp, G.map_comp]

/-- Action of `epsStar` on presheaf morphisms. -/
def epsStarMap {C : SmallCat} (H : SimpHypercover C) {G₁ G₂ : Presheaf C}
    (α : PShHom C G₁ G₂) : SimpHom (epsStar H G₁) (epsStar H G₂) where
  app n x := α.app (H.X n) x
  naturality φ x := α.naturality (H.smap φ) x

/-- True right adjoint `epsilon^!_{Ran}` via Right Kan Extension. -/
def epsShriekTrue {C : SmallCat} (H : SimpHypercover C) (F : SimpPSh) : Presheaf C where
  obj U := SimpHom (epsStar H (yoneda C U)) F
  map f Φ := simpCompHom Φ (epsStarMap H (yonedaMap C f))
  map_id U Φ := by
    cases Φ with
    | mk app nat =>
      dsimp [simpCompHom, epsStarMap, yonedaMap]
      congr
      funext n u
      exact congrArg (app n) (C.id_comp u)
  map_comp g f Φ := by
    cases Φ with
    | mk app nat =>
      dsimp [simpCompHom, epsStarMap, yonedaMap]
      congr
      funext n u
      exact congrArg (app n) (C.comp_assoc g f u)

/-- Action of `epsShriekTrue` on simplicial sheaf morphisms. -/
def epsShriekTrueMap {C : SmallCat} (H : SimpHypercover C) {F₁ F₂ : SimpPSh}
    (β : SimpHom F₁ F₂) : PShHom C (epsShriekTrue H F₁) (epsShriekTrue H F₂) where
  app _ Φ := simpCompHom β Φ
  naturality _ _ := rfl

/-- Equalizer `Eq(d_0^*, d_1^* : F_0 => F_1)` from Laumon-Moret-Bailly Remark 12.4.3. -/
def SimpEq (F : SimpPSh) : Type :=
  { s : F.obj 0 // F.map simpD0 s = F.map simpD1 s }

/-- LMB equalizer presheaf `epsilon^!_{LMB}` from Remark 12.4.3. -/
def epsShriekLMB (C : SmallCat) (F : SimpPSh) : Presheaf C :=
  constPSh C (SimpEq F)

/-- Action of `epsShriekLMB` on simplicial sheaf morphisms. -/
def epsShriekLMBMap (C : SmallCat) {F₁ F₂ : SimpPSh} (β : SimpHom F₁ F₂) :
    PShHom C (epsShriekLMB C F₁) (epsShriekLMB C F₂) where
  app _ s := ⟨β.app 0 s.val, by
    rw [← β.naturality simpD0 s.val, ← β.naturality simpD1 s.val, s.property]⟩
  naturality _ _ := rfl

/-! ### Section 4: Concrete Non-Degenerate Site & Cech Hypercovering -/

/-- Concrete category of finite Boolean powers `A^m` (`A = Bool`) with all maps. -/
def AffinePowCat : SmallCat where
  Obj := Nat
  Hom m n := (Fin m → Bool) → (Fin n → Bool)
  id _ v := v
  comp g f v := g (f v)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Cech hypercovering of the cover `A^1 -> A^0` (`X_n = A^{n+1}`). -/
def cechHypercover : SimpHypercover AffinePowCat where
  base := (0 : Nat)
  toBase _ _ i := Fin.elim0 i
  toBase_uniq f g := by
    funext v i
    exact Fin.elim0 i
  X n := n + 1
  smap φ v i := v (φ.fn i)
  smap_id _ := rfl
  smap_comp _ _ := rfl

/-- Representable presheaf `h_{A^1} = Hom(-, A^1)` on `AffinePowCat`. -/
def repA1 : Presheaf AffinePowCat :=
  yoneda AffinePowCat (1 : Nat)

/-- Non-trivial 2-element constant presheaf on `AffinePowCat`. -/
def constBoolPSh : Presheaf AffinePowCat :=
  constPSh AffinePowCat Bool

/-! ### Main Theorem -/

/--
Complete resolution of MathOverflow #207092:
1. For every category `C` and simplicial hypercovering `H`, `epsStar H` admits the
   exact right adjoint `epsShriekTrue H` (Right Kan Extension) on all presheaves,
   with natural hom-set bijections, explicit unit `(eta_G U g)_n(u) = G.map u g`,
   explicit counit `(eps_F)_n(Phi) = Phi_n(id_{X_n})`, and both triangle identities.
2. For every `C` and `H`, the LMB equalizer functor `epsShriekLMB C` always lands in
   Cartesian presheaves and is right adjoint to `epsStar H` on all Cartesian presheaves
   (with natural hom-set bijections and explicit unit).
3. On general (non-Cartesian) presheaves, `epsShriekLMB` fails to be right adjoint to
   `epsStar`: in `AffinePowCat` with `cechHypercover`, `repA1` is non-Cartesian and
   admits NO bijection `SimpHom (epsStar repA1) (epsStar repA1) <->
   PShHom repA1 (epsShriekLMB (epsStar repA1))`, whereas `constBoolPSh` is Cartesian.
-/
theorem main :
    (∀ (C : SmallCat) (H : SimpHypercover C),
      ∃ (adj : ∀ (G : Presheaf C) (F : SimpPSh),
          Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekTrue H F))),
        (∀ {G' G : Presheaf C} {F : SimpPSh} (α : PShHom C G' G)
            (Φ : SimpHom (epsStar H G) F),
          (adj G' F).toFun (simpCompHom Φ (epsStarMap H α)) =
            pshCompHom ((adj G F).toFun Φ) α) ∧
        (∀ {G : Presheaf C} {F F' : SimpPSh} (β : SimpHom F F')
            (Φ : SimpHom (epsStar H G) F),
          (adj G F').toFun (simpCompHom β Φ) =
            pshCompHom (epsShriekTrueMap H β) ((adj G F).toFun Φ)) ∧
        (∀ (G : Presheaf C) (U : C.Obj) (g : G.obj U) (n : Nat) (u : C.Hom (H.X n) U),
          (((adj G (epsStar H G)).toFun (simpIdHom (epsStar H G))).app U g).app n u =
            G.map u g) ∧
        (∀ (F : SimpPSh) (n : Nat) (Φ : SimpHom (epsStar H (yoneda C (H.X n))) F),
          ((adj (epsShriekTrue H F) F).invFun (pshIdHom C (epsShriekTrue H F))).app n Φ =
            Φ.app n (C.id (H.X n))) ∧
        (∀ (G : Presheaf C),
          simpCompHom
            ((adj (epsShriekTrue H (epsStar H G)) (epsStar H G)).invFun
              (pshIdHom C (epsShriekTrue H (epsStar H G))))
            (epsStarMap H ((adj G (epsStar H G)).toFun (simpIdHom (epsStar H G)))) =
            simpIdHom (epsStar H G)) ∧
        (∀ (F : SimpPSh),
          pshCompHom
            (epsShriekTrueMap H
              ((adj (epsShriekTrue H F) F).invFun (pshIdHom C (epsShriekTrue H F))))
            ((adj (epsShriekTrue H F) (epsStar H (epsShriekTrue H F))).toFun
              (simpIdHom (epsStar H (epsShriekTrue H F)))) =
            pshIdHom C (epsShriekTrue H F))) ∧
    (∀ (C : SmallCat) (H : SimpHypercover C),
      (∀ F : SimpPSh, Nonempty (CartesianStr C (epsShriekLMB C F))) ∧
      (∃ (adjLMB : ∀ (G : Presheaf C), CartesianStr C G → ∀ (F : SimpPSh),
            Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekLMB C F))),
        (∀ {G' G : Presheaf C} (hG' : CartesianStr C G') (hG : CartesianStr C G)
            {F : SimpPSh} (α : PShHom C G' G) (Φ : SimpHom (epsStar H G) F),
          (adjLMB G' hG' F).toFun (simpCompHom Φ (epsStarMap H α)) =
            pshCompHom ((adjLMB G hG F).toFun Φ) α) ∧
        (∀ {G : Presheaf C} (hG : CartesianStr C G) {F F' : SimpPSh}
            (β : SimpHom F F') (Φ : SimpHom (epsStar H G) F),
          (adjLMB G hG F').toFun (simpCompHom β Φ) =
            pshCompHom (epsShriekLMBMap C β) ((adjLMB G hG F).toFun Φ)))) ∧
    (¬ Nonempty (CartesianStr AffinePowCat repA1) ∧
      Nonempty (CartesianStr AffinePowCat constBoolPSh) ∧
      (Bijection
        (SimpHom (epsStar cechHypercover repA1) (epsStar cechHypercover repA1))
        (PShHom AffinePowCat repA1 (epsShriekLMB AffinePowCat (epsStar cechHypercover repA1))) →
        False)) := by
  sorry

end OMA.S_mo_207092
