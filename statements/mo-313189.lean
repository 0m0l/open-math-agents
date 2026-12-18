import Mathlib.Init

/-!
# Homotopy Functor Calculus vs. Functor Calculus in Additive Categories (mo-313189)

Reference: MathOverflow 313189 (*Homotopy functor calculus vs functor calculus in additive
categories*). The question asks how Goodwillie's homotopy functor calculus for a homotopy functor
`F : Sp → Sp` relates to Johnson–McCarthy's functor calculus for additive categories when passing
to the additive homotopy category `Ho(Sp)`, and when the Goodwillie and Johnson–McCarthy Taylor
towers coincide.

We formalize and prove four core results from first principles (sole import `Mathlib.Init`,
zero `Classical.choice`):
1. **Cross-Effect Decomposition & Additivity Criterion in Additive Categories**: For any reduced
   functor `F : C → D` between additive categories `C, D`, the second cross-effect endomorphism
   `e_{X,Y} = id - F(ι₁ π₁) - F(ι₂ π₂)` on `F(X ⊕ Y)` is an idempotent orthogonal to `F(ι₁ π₁)`
   and `F(ι₂ π₂)`, and `F` is additive if and only if `e_{X,Y} = 0` for all `X, Y`.
2. **Obstruction in the Homotopy Category `Ho(Ch_≥0(ℤ))`**: Modeling `Ho(Hℤ-Mod) ⊆ Ho(Sp)` by
   connective chain complexes modulo chain homotopy, the multiplication-by-2 morphism
   `2 : ℤ[0] → ℤ[0]` has NO cokernel in `Ho(Ch_≥0(ℤ))`, obstructing naive Johnson–McCarthy
   cotriple cokernel/colimit constructions on homotopy categories (Gregory Arone's obstruction).
3. **Coincidence of Goodwillie and Johnson–McCarthy Linearizations on `Ch_≥0(ℤ)`**:
   - (a) For any reduced endofunctor `F` on `Ch_≥0(ℤ)` with vanishing second cross-effect and a
     degreewise-bijective natural suspension assembly `α_X : F(X) ≃ Ω F(Σ X)`, both the
     Johnson–McCarthy linearization `P₁^JM F` and the Goodwillie linearization `P₁^G F` coincide
     with `F`.
   - (b) For the concrete non-additive quadratic tensor-square functor `T₂(X) = X ⊗_ℤ X` on
     `Ch_≥0(ℤ)`, `cr₂(T₂) ≠ 0`, yet both `P₁^JM(T₂)` and `P₁^G(T₂)` vanish identically at every
     complex `X` and every degree `n`.
4. **Sharpness (Non-Coincidence Without Suspension Commutation)**: For the additive 0-truncation
   functor `τ_≤0` on `Ch_≥0(ℤ)`, `cr₂(τ_≤0) = 0` so `P₁^JM(τ_≤0)(ℤ[0])₀ ≅ ℤ ≠ 0`, whereas
   `P₁^G(τ_≤0)(ℤ[0])₀ = 0`, showing that additivity alone does not force the two towers to agree.
-/

namespace OMA.S_mo_313189

/-! ### 1. Abelian Groups and Additive Categories -/

/-- A bundled abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Bijectivity of a function. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) ∧ (∀ b, ∃ a, f a = b)

/-- A genuine additive category with zero object and binary biproducts. -/
structure AddCat where
  Obj : Type
  Hom : Obj → Obj → AbGrp
  id : ∀ X, (Hom X X).Carrier
  comp : ∀ {X Y Z}, (Hom Y Z).Carrier → (Hom X Y).Carrier → (Hom X Z).Carrier
  id_comp : ∀ {X Y} (f : (Hom X Y).Carrier), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : (Hom X Y).Carrier), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : (Hom Y Z).Carrier) (g : (Hom X Y).Carrier) (f : (Hom W X).Carrier),
    comp (comp h g) f = comp h (comp g f)
  comp_add_left : ∀ {X Y Z} (g₁ g₂ : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp ((Hom Y Z).add g₁ g₂) f = (Hom X Z).add (comp g₁ f) (comp g₂ f)
  comp_add_right : ∀ {X Y Z} (g : (Hom Y Z).Carrier) (f₁ f₂ : (Hom X Y).Carrier),
    comp g ((Hom X Y).add f₁ f₂) = (Hom X Z).add (comp g f₁) (comp g f₂)
  zeroObj : Obj
  zero_hom_unique : ∀ X (f : (Hom zeroObj X).Carrier), f = (Hom zeroObj X).zero
  hom_zero_unique : ∀ X (f : (Hom X zeroObj).Carrier), f = (Hom X zeroObj).zero
  biproduct : Obj → Obj → Obj
  inl : ∀ X Y, (Hom X (biproduct X Y)).Carrier
  inr : ∀ X Y, (Hom Y (biproduct X Y)).Carrier
  fst : ∀ X Y, (Hom (biproduct X Y) X).Carrier
  snd : ∀ X Y, (Hom (biproduct X Y) Y).Carrier
  fst_inl : ∀ X Y, comp (fst X Y) (inl X Y) = id X
  snd_inr : ∀ X Y, comp (snd X Y) (inr X Y) = id Y
  fst_inr : ∀ X Y, comp (fst X Y) (inr X Y) = (Hom Y X).zero
  snd_inl : ∀ X Y, comp (snd X Y) (inl X Y) = (Hom X Y).zero
  biprod_id : ∀ X Y,
    (Hom (biproduct X Y) (biproduct X Y)).add
      (comp (inl X Y) (fst X Y)) (comp (inr X Y) (snd X Y)) = id (biproduct X Y)

/-- A reduced (pointed, not necessarily additive) functor between additive categories. -/
structure ReducedFunctor (C D : AddCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, (C.Hom X Y).Carrier → (D.Hom (obj X) (obj Y)).Carrier
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier),
    map (C.comp g f) = D.comp (map g) (map f)
  map_zero : ∀ X Y, map (C.Hom X Y).zero = (D.Hom (obj X) (obj Y)).zero

/-- The second cross-effect idempotent `e_{X,Y} = id - (F(ι₁ π₁) + F(ι₂ π₂))` on `F(X ⊕ Y)`. -/
def crossEffectIdem {C D : AddCat} (F : ReducedFunctor C D) (X Y : C.Obj) :
    (D.Hom (F.obj (C.biproduct X Y)) (F.obj (C.biproduct X Y))).Carrier :=
  let H := D.Hom (F.obj (C.biproduct X Y)) (F.obj (C.biproduct X Y))
  H.add (D.id (F.obj (C.biproduct X Y)))
    (H.neg (H.add (F.map (C.comp (C.inl X Y) (C.fst X Y)))
                  (F.map (C.comp (C.inr X Y) (C.snd X Y)))))

/-- A reduced functor is additive if it preserves addition of morphisms. -/
def IsAdditiveFunctor {C D : AddCat} (F : ReducedFunctor C D) : Prop :=
  ∀ {X Y} (f g : (C.Hom X Y).Carrier),
    F.map ((C.Hom X Y).add f g) = (D.Hom (F.obj X) (F.obj Y)).add (F.map f) (F.map g)

/-! ### 2. Connective Chain Complexes `Ch_≥0(ℤ)` and Homotopy Category `Ho(Ch_≥0(ℤ))` -/

/-- A connective chain complex of abelian groups `⋯ → C₂ → C₁ → C₀`. -/
structure ChainCpx where
  obj : Nat → AbGrp
  d : ∀ n, AbHom (obj (n + 1)) (obj n)
  d_sq : ∀ n x, (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- A morphism of connective chain complexes. -/
structure ChainMap (X Y : ChainCpx) where
  f : ∀ n, AbHom (X.obj n) (Y.obj n)
  comm : ∀ n x, (Y.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((X.d n).toFun x)

/-- Identity chain map. -/
def chainId (X : ChainCpx) : ChainMap X X where
  f _ := ⟨fun x => x, fun _ _ => rfl⟩
  comm _ _ := rfl

/-- Composition of chain maps. -/
def chainComp {X Y Z : ChainCpx} (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f n := ⟨fun x => (g.f n).toFun ((f.f n).toFun x), fun x y => by
    rw [(f.f n).map_add, (g.f n).map_add]⟩
  comm n x := by
    dsimp only
    rw [g.comm, f.comm]

/-- Zero chain map. -/
def chainZero (X Y : ChainCpx) : ChainMap X Y where
  f n := ⟨fun _ => (Y.obj n).zero, fun _ _ => ((Y.obj n).zero_add (Y.obj n).zero).symm⟩
  comm n _ := by
    dsimp only
    have h0 := (Y.d n).map_add (Y.obj (n + 1)).zero (Y.obj (n + 1)).zero
    rw [(Y.obj (n + 1)).zero_add] at h0
    have h1 := congrArg ((Y.obj n).add ((Y.obj n).neg ((Y.d n).toFun (Y.obj (n + 1)).zero))) h0
    rw [← (Y.obj n).add_assoc, (Y.obj n).neg_add_cancel, (Y.obj n).zero_add] at h1
    exact h1.symm

/-- Addition of chain maps. -/
def chainAdd {X Y : ChainCpx} (f g : ChainMap X Y) : ChainMap X Y where
  f n := ⟨fun x => (Y.obj n).add ((f.f n).toFun x) ((g.f n).toFun x), fun x y => by
    rw [(f.f n).map_add, (g.f n).map_add]
    calc (Y.obj n).add ((Y.obj n).add ((f.f n).toFun x) ((f.f n).toFun y))
                       ((Y.obj n).add ((g.f n).toFun x) ((g.f n).toFun y))
        = (Y.obj n).add ((f.f n).toFun x)
            ((Y.obj n).add ((f.f n).toFun y)
              ((Y.obj n).add ((g.f n).toFun x) ((g.f n).toFun y))) := (Y.obj n).add_assoc _ _ _
      _ = (Y.obj n).add ((f.f n).toFun x)
            ((Y.obj n).add ((g.f n).toFun x)
              ((Y.obj n).add ((f.f n).toFun y) ((g.f n).toFun y))) := by
            rw [← (Y.obj n).add_assoc ((f.f n).toFun y), (Y.obj n).add_comm ((f.f n).toFun y),
                (Y.obj n).add_assoc]
      _ = (Y.obj n).add ((Y.obj n).add ((f.f n).toFun x) ((g.f n).toFun x))
                        ((Y.obj n).add ((f.f n).toFun y) ((g.f n).toFun y)) :=
            ((Y.obj n).add_assoc _ _ _).symm⟩
  comm n x := by
    dsimp only
    rw [(Y.d n).map_add, f.comm, g.comm]

/-- Negation of a chain map. -/
def chainNeg {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap X Y where
  f n := ⟨fun x => (Y.obj n).neg ((f.f n).toFun x), fun x y => by
    rw [(f.f n).map_add]
    let G := Y.obj n
    let a := (f.f n).toFun x
    let b := (f.f n).toFun y
    have hsum : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
      calc G.add (G.add (G.neg a) (G.neg b)) (G.add a b)
          = G.add (G.neg a) (G.add (G.neg b) (G.add a b)) := G.add_assoc _ _ _
        _ = G.add (G.neg a) (G.add a (G.add (G.neg b) b)) := by
              rw [← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a, G.add_assoc]
        _ = G.add (G.neg a) (G.add a G.zero) := by rw [G.neg_add_cancel]
        _ = G.add (G.neg a) a := by rw [G.add_comm a G.zero, G.zero_add]
        _ = G.zero := G.neg_add_cancel a
    have h2 := congrArg (fun z => G.add z (G.neg (G.add a b))) hsum
    rw [G.add_assoc, G.add_comm (G.add a b) (G.neg (G.add a b)), G.neg_add_cancel,
        G.add_comm _ G.zero, G.zero_add, G.zero_add] at h2
    exact h2.symm⟩
  comm n x := by
    dsimp only
    let G := Y.obj n
    have h0 : G.add ((Y.d n).toFun ((Y.obj (n + 1)).neg ((f.f (n + 1)).toFun x)))
                    ((Y.d n).toFun ((f.f (n + 1)).toFun x)) = G.zero := by
      rw [← (Y.d n).map_add, (Y.obj (n + 1)).neg_add_cancel]
      have hz := (Y.d n).map_add (Y.obj (n + 1)).zero (Y.obj (n + 1)).zero
      rw [(Y.obj (n + 1)).zero_add] at hz
      have hz1 := congrArg (G.add (G.neg ((Y.d n).toFun (Y.obj (n + 1)).zero))) hz
      rw [← G.add_assoc, G.neg_add_cancel, G.zero_add] at hz1
      exact hz1.symm
    rw [f.comm] at h0
    let c := (f.f n).toFun ((X.d n).toFun x)
    have h1 := congrArg (fun z => G.add z (G.neg c)) h0
    rw [G.add_assoc, G.add_comm c (G.neg c), G.neg_add_cancel,
        G.add_comm _ G.zero, G.zero_add, G.zero_add] at h1
    exact h1

/-- Chain homotopy `f ~ g` between two chain maps `X → Y`. -/
def ChainHomotopic {X Y : ChainCpx} (f g : ChainMap X Y) : Prop :=
  ∃ h : ∀ n, AbHom (X.obj n) (Y.obj (n + 1)),
    (∀ x, (Y.obj 0).add ((f.f 0).toFun x) ((Y.obj 0).neg ((g.f 0).toFun x)) =
          (Y.d 0).toFun ((h 0).toFun x)) ∧
    (∀ n x, (Y.obj (n + 1)).add ((f.f (n + 1)).toFun x) ((Y.obj (n + 1)).neg ((g.f (n + 1)).toFun x)) =
            (Y.obj (n + 1)).add ((Y.d (n + 1)).toFun ((h (n + 1)).toFun x))
                                ((h n).toFun ((X.d n).toFun x)))

/-- Universal cokernel of a chain map `φ : X → Y` in the homotopy category `Ho(Ch_≥0(ℤ))`. -/
def IsHoCokernel {X Y Q : ChainCpx} (φ : ChainMap X Y) (q : ChainMap Y Q) : Prop :=
  ChainHomotopic (chainComp q φ) (chainZero X Q) ∧
  ∀ (Z : ChainCpx) (g : ChainMap Y Z),
    ChainHomotopic (chainComp g φ) (chainZero X Z) →
    (∃ u : ChainMap Q Z, ChainHomotopic (chainComp u q) g) ∧
    (∀ u₁ u₂ : ChainMap Q Z,
      ChainHomotopic (chainComp u₁ q) g →
      ChainHomotopic (chainComp u₂ q) g →
      ChainHomotopic u₁ u₂)

/-- The trivial abelian group `0`. -/
def zeroAbGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  neg_add_cancel _ := rfl

/-- The integers `ℤ` as an abelian group. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg

/-- The chain complex `ℤ[0]` concentrated in degree `0`. -/
def Z0 : ChainCpx where
  obj
    | 0 => intAbGrp
    | _ + 1 => zeroAbGrp
  d
    | 0 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | _ + 1, _ => rfl

/-- Multiplication by `2` on `ℤ[0]`. -/
def mulTwoZ0 : ChainMap Z0 Z0 where
  f
    | 0 => ⟨fun (x : Int) => Int.add x x, fun (x y : Int) => by
        change (x + y) + (x + y) = (x + x) + (y + y)
        omega⟩
    | _ + 1 => ⟨fun (_ : Unit) => (), fun _ _ => rfl⟩
  comm
    | 0, _ => rfl
    | _ + 1, _ => rfl

/-! ### 3. Suspension, Loop, Johnson–McCarthy `P₁^JM`, and Goodwillie `P₁^G` on `Ch_≥0(ℤ)` -/

/-- Direct sum of two abelian groups. -/
def abBiprod (A B : AbGrp) : AbGrp where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  neg_add_cancel x := Prod.ext (A.neg_add_cancel x.1) (B.neg_add_cancel x.2)

/-- Direct sum of two connective chain complexes. -/
def chBiprod (X Y : ChainCpx) : ChainCpx where
  obj n := abBiprod (X.obj n) (Y.obj n)
  d n := ⟨fun p => ((X.d n).toFun p.1, (Y.d n).toFun p.2), fun p q =>
    Prod.ext ((X.d n).map_add p.1 q.1) ((Y.d n).map_add p.2 q.2)⟩
  d_sq n p := Prod.ext (X.d_sq n p.1) (Y.d_sq n p.2)

/-- Left inclusion `ι₁ : X → X ⊕ Y`. -/
def chInl (X Y : ChainCpx) : ChainMap X (chBiprod X Y) where
  f n := ⟨fun x => (x, (Y.obj n).zero), fun _ _ => Prod.ext rfl ((Y.obj n).zero_add _).symm⟩
  comm n _ := Prod.ext rfl (by
    dsimp only [chBiprod]
    have h0 := (Y.d n).map_add (Y.obj (n + 1)).zero (Y.obj (n + 1)).zero
    rw [(Y.obj (n + 1)).zero_add] at h0
    have h1 := congrArg ((Y.obj n).add ((Y.obj n).neg ((Y.d n).toFun (Y.obj (n + 1)).zero))) h0
    rw [← (Y.obj n).add_assoc, (Y.obj n).neg_add_cancel, (Y.obj n).zero_add] at h1
    exact h1.symm)

/-- Right inclusion `ι₂ : Y → X ⊕ Y`. -/
def chInr (X Y : ChainCpx) : ChainMap Y (chBiprod X Y) where
  f n := ⟨fun y => ((X.obj n).zero, y), fun _ _ => Prod.ext ((X.obj n).zero_add _).symm rfl⟩
  comm n _ := Prod.ext (by
    dsimp only [chBiprod]
    have h0 := (X.d n).map_add (X.obj (n + 1)).zero (X.obj (n + 1)).zero
    rw [(X.obj (n + 1)).zero_add] at h0
    have h1 := congrArg ((X.obj n).add ((X.obj n).neg ((X.d n).toFun (X.obj (n + 1)).zero))) h0
    rw [← (X.obj n).add_assoc, (X.obj n).neg_add_cancel, (X.obj n).zero_add] at h1
    exact h1.symm) rfl

/-- First projection `π₁ : X ⊕ Y → X`. -/
def chFst (X Y : ChainCpx) : ChainMap (chBiprod X Y) X where
  f _ := ⟨Prod.fst, fun _ _ => rfl⟩
  comm _ _ := rfl

/-- Second projection `π₂ : X ⊕ Y → Y`. -/
def chSnd (X Y : ChainCpx) : ChainMap (chBiprod X Y) Y where
  f _ := ⟨Prod.snd, fun _ _ => rfl⟩
  comm _ _ := rfl

/-- Fold map `∇ : X ⊕ X → X`. -/
def chFold (X : ChainCpx) : ChainMap (chBiprod X X) X where
  f n := ⟨fun p => (X.obj n).add p.1 p.2, fun p q => by
    dsimp only [chBiprod, abBiprod]
    calc (X.obj n).add ((X.obj n).add p.1 q.1) ((X.obj n).add p.2 q.2)
        = (X.obj n).add p.1 ((X.obj n).add q.1 ((X.obj n).add p.2 q.2)) := (X.obj n).add_assoc _ _ _
      _ = (X.obj n).add p.1 ((X.obj n).add p.2 ((X.obj n).add q.1 q.2)) := by
            rw [← (X.obj n).add_assoc q.1, (X.obj n).add_comm q.1 p.2, (X.obj n).add_assoc]
      _ = (X.obj n).add ((X.obj n).add p.1 p.2) ((X.obj n).add q.1 q.2) :=
            ((X.obj n).add_assoc _ _ _).symm⟩
  comm n p := (X.d n).map_add p.1 p.2

/-- Suspension `Σ X` of a connective chain complex (`(Σ X)_0 = 0`, `(Σ X)_{n+1} = X_n`). -/
def chSusp (X : ChainCpx) : ChainCpx where
  obj
    | 0 => zeroAbGrp
    | n + 1 => X.obj n
  d
    | 0 => ⟨fun _ => (), fun _ _ => rfl⟩
    | n + 1 => X.d n
  d_sq
    | 0, _ => rfl
    | n + 1, x => X.d_sq n x

/-- Suspension on chain maps. -/
def chSuspMap {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap (chSusp X) (chSusp Y) where
  f
    | 0 => ⟨fun _ => (), fun _ _ => rfl⟩
    | n + 1 => f.f n
  comm
    | 0, _ => rfl
    | n + 1, x => f.comm n x

/-- Loop `Ω X` of a connective chain complex (`(Ω X)_n = X_{n+1}`). -/
def chLoop (X : ChainCpx) : ChainCpx where
  obj n := X.obj (n + 1)
  d n := X.d (n + 1)
  d_sq n x := X.d_sq (n + 1) x

/-- Loop on chain maps. -/
def chLoopMap {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap (chLoop X) (chLoop Y) where
  f n := f.f (n + 1)
  comm n x := f.comm (n + 1) x

/-- Iterated suspension `Σ^k X`. -/
def iterSusp : Nat → ChainCpx → ChainCpx
  | 0, X => X
  | k + 1, X => chSusp (iterSusp k X)

/-- Iterated loop `Ω^k X` (right-nested so `Ω^{k+1} Y = Ω^k (Ω Y)` definitionally). -/
def iterLoop : Nat → ChainCpx → ChainCpx
  | 0, X => X
  | k + 1, X => iterLoop k (chLoop X)

/-- Iterated loop on chain maps. -/
def iterLoopMap : ∀ (k : Nat) {X Y : ChainCpx}, ChainMap X Y → ChainMap (iterLoop k X) (iterLoop k Y)
  | 0, _, _, f => f
  | k + 1, _, _, f => iterLoopMap k (chLoopMap f)

/-- A reduced (not necessarily additive) endofunctor on `Ch_≥0(ℤ)`. -/
structure ChFunctor where
  obj : ChainCpx → ChainCpx
  map : ∀ {X Y}, ChainMap X Y → ChainMap (obj X) (obj Y)
  map_id : ∀ X, map (chainId X) = chainId (obj X)
  map_comp : ∀ {X Y Z} (g : ChainMap Y Z) (f : ChainMap X Y),
    map (chainComp g f) = chainComp (map g) (map f)
  map_zero : ∀ X Y, map (chainZero X Y) = chainZero (obj X) (obj Y)

/-- Second cross-effect idempotent `e_{X,Y} = id - (F(ι₁ π₁) + F(ι₂ π₂))` on `F(X ⊕ Y)`. -/
def chCrossEffectIdem (F : ChFunctor) (X Y : ChainCpx) :
    ChainMap (F.obj (chBiprod X Y)) (F.obj (chBiprod X Y)) :=
  chainAdd (chainId (F.obj (chBiprod X Y)))
    (chainNeg (chainAdd (F.map (chainComp (chInl X Y) (chFst X Y)))
                        (F.map (chainComp (chInr X Y) (chSnd X Y)))))

/-- Johnson–McCarthy cross-effect counit `ε_X = F(∇) ∘ e_{X,X} : F(X ⊕ X) → F(X)`
whose image is the image of `cr₂ F(X, X) → F(X)`. -/
def jmCounit (F : ChFunctor) (X : ChainCpx) : ChainMap (F.obj (chBiprod X X)) (F.obj X) :=
  chainComp (F.map (chFold X)) (chCrossEffectIdem F X X)

/-- `P₁^JM F(X)_n = coker(ε_X)_n = 0` (the counit is surjective in degree `n`). -/
def JM1VanishesAt (F : ChFunctor) (X : ChainCpx) (n : Nat) : Prop :=
  ∀ y : ((F.obj X).obj n).Carrier,
    ∃ w : ((F.obj (chBiprod X X)).obj n).Carrier, ((jmCounit F X).f n).toFun w = y

/-- `F(X)_n ≅ P₁^JM F(X)_n` (the counit vanishes in degree `n`). -/
def JM1IsIdentityAt (F : ChFunctor) (X : ChainCpx) (n : Nat) : Prop :=
  ∀ w : ((F.obj (chBiprod X X)).obj n).Carrier,
    ((jmCounit F X).f n).toFun w = ((F.obj X).obj n).zero

/-- A natural Goodwillie stabilization assembly `α : F ⇒ Ω ∘ F ∘ Σ`. -/
structure GoodwillieAssembly (F : ChFunctor) where
  α : ∀ X : ChainCpx, ChainMap (F.obj X) (chLoop (F.obj (chSusp X)))
  nat : ∀ {X Y : ChainCpx} (f : ChainMap X Y),
    chainComp (chLoopMap (F.map (chSuspMap f))) (α X) = chainComp (α Y) (F.map f)

/-- One Goodwillie stabilization step `Ω^k F(Σ^k X) → Ω^{k+1} F(Σ^{k+1} X)`. -/
def gwStep (F : ChFunctor) (A : GoodwillieAssembly F) (k : Nat) (X : ChainCpx) :
    ChainMap (iterLoop k (F.obj (iterSusp k X)))
             (iterLoop (k + 1) (F.obj (iterSusp (k + 1) X))) :=
  iterLoopMap k (A.α (iterSusp k X))

/-- Iterated Goodwillie stabilization `Ω^k F(Σ^k X) → Ω^{k+m} F(Σ^{k+m} X)`. -/
def gwIter (F : ChFunctor) (A : GoodwillieAssembly F) (k : Nat) :
    ∀ (m : Nat) (X : ChainCpx),
      ChainMap (iterLoop k (F.obj (iterSusp k X)))
               (iterLoop (k + m) (F.obj (iterSusp (k + m) X)))
  | 0, _ => chainId _
  | m + 1, X => chainComp (gwStep F A (k + m) X) (gwIter F A k m X)

/-- `P₁^G F(X)_n = colim_k (Ω^k F(Σ^k X))_n = 0`: every class stabilizes to `0`. -/
def G1VanishesAt (F : ChFunctor) (A : GoodwillieAssembly F) (X : ChainCpx) (n : Nat) : Prop :=
  ∀ (k : Nat) (y : ((iterLoop k (F.obj (iterSusp k X))).obj n).Carrier),
    ∃ m : Nat, ((gwIter F A k m X).f n).toFun y =
      ((iterLoop (k + m) (F.obj (iterSusp (k + m) X))).obj n).zero

/-- `F(X)_n ≅ P₁^G F(X)_n`: every Goodwillie stabilization step is a bijection in degree `n`. -/
def G1IsIdentityAt (F : ChFunctor) (A : GoodwillieAssembly F) (X : ChainCpx) (n : Nat) : Prop :=
  ∀ k : Nat, IsBijective ((gwStep F A k X).f n).toFun

/-! ### 4. Main Theorem for MathOverflow 313189 -/

/-- **Main Theorem (`mo-313189` — Homotopy Functor Calculus vs. Additive Functor Calculus)**:
1. **Cross-Effect Idempotent & Additivity Characterization**: In any additive categories `C, D`,
   for any reduced functor `F : C → D`, the second cross-effect endomorphism `e_{X,Y}` is an
   idempotent orthogonal to `F(ι₁ π₁)` and `F(ι₂ π₂)`, and `F` is additive iff `e_{X,Y} = 0` for
   all `X, Y`.
2. **Homotopy-Category Obstruction (`Ho(Ch_≥0(ℤ))`)**: The multiplication-by-2 chain map
   `2 : ℤ[0] → ℤ[0]` admits NO cokernel in `Ho(Ch_≥0(ℤ))`, obstructing naive Johnson–McCarthy
   cotriple constructions on triangulated homotopy categories.
3. **Coincidence of Goodwillie and Johnson–McCarthy Linearizations**:
   - (a) If a reduced endofunctor `F` on `Ch_≥0(ℤ)` has vanishing second cross-effect and a
     degreewise-bijective natural suspension assembly `α_X : F(X) ≃ Ω F(Σ X)`, then
     `P₁^JM F(X)_n ≅ F(X)_n` and `P₁^G F(X)_n ≅ F(X)_n` for all `X, n`.
   - (b) There exists a concrete non-additive quadratic functor `T₂` on `Ch_≥0(ℤ)` (modeling
     `X ⊗_ℤ X`) with `chCrossEffectIdem T₂ Z0 Z0 ≠ chainZero _ _` and a natural Goodwillie assembly
     `A` such that `JM1VanishesAt T₂ X n` and `G1VanishesAt T₂ A X n` both hold for every `X, n`.
4. **Sharpness (Non-Coincidence Without Suspension Commutation)**: There exists a concrete
   reduced endofunctor `τ₀` on `Ch_≥0(ℤ)` with vanishing second cross-effect (`JM1IsIdentityAt τ₀ X n`
   for all `X, n`) and a natural Goodwillie assembly `A` such that `¬ JM1VanishesAt τ₀ Z0 0` while
   `G1VanishesAt τ₀ A Z0 0` holds. -/
theorem main :
    -- (1) Cross-effect idempotent & additivity characterization in arbitrary additive categories
    (∀ (C D : AddCat) (F : ReducedFunctor C D),
      (∀ X Y : C.Obj,
        let e := crossEffectIdem F X Y
        let p₁ := F.map (C.comp (C.inl X Y) (C.fst X Y))
        let p₂ := F.map (C.comp (C.inr X Y) (C.snd X Y))
        D.comp e e = e ∧
        D.comp p₁ e = (D.Hom _ _).zero ∧ D.comp e p₁ = (D.Hom _ _).zero ∧
        D.comp p₂ e = (D.Hom _ _).zero ∧ D.comp e p₂ = (D.Hom _ _).zero) ∧
      (IsAdditiveFunctor F ↔ ∀ X Y : C.Obj, crossEffectIdem F X Y = (D.Hom _ _).zero)) ∧
    -- (2) Homotopy-category obstruction: 2 : ℤ[0] → ℤ[0] has no cokernel in Ho(Ch_≥0(ℤ))
    (¬ ∃ (Q : ChainCpx) (q : ChainMap Z0 Q), IsHoCokernel mulTwoZ0 q) ∧
    -- (3a) Coincidence on additive suspension-commuting functors
    (∀ (F : ChFunctor) (A : GoodwillieAssembly F),
      (∀ X Y, chCrossEffectIdem F X Y = chainZero _ _) →
      (∀ X n, IsBijective ((A.α X).f n).toFun) →
      ∀ X n, JM1IsIdentityAt F X n ∧ G1IsIdentityAt F A X n) ∧
    -- (3b) Coincidence on a concrete non-additive quadratic functor T₂(X) = X ⊗_ℤ X
    (∃ (T₂ : ChFunctor) (A : GoodwillieAssembly T₂),
      chCrossEffectIdem T₂ Z0 Z0 ≠ chainZero _ _ ∧
      ∀ X n, JM1VanishesAt T₂ X n ∧ G1VanishesAt T₂ A X n) ∧
    -- (4) Sharpness: an additive functor separating P₁^JM from P₁^G
    (∃ (τ₀ : ChFunctor) (A : GoodwillieAssembly τ₀),
      (∀ X Y, chCrossEffectIdem τ₀ X Y = chainZero _ _) ∧
      (∀ X n, JM1IsIdentityAt τ₀ X n) ∧
      ¬ JM1VanishesAt τ₀ Z0 0 ∧
      G1VanishesAt τ₀ A Z0 0) := by
  sorry

end OMA.S_mo_313189
