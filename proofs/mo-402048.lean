import OMAStatements.S_mo_402048
import Mathlib.Init

/-!
# Complete First-Principles Proof for MO-402048 (Definition of the `E_n`-Operad in `dgCat`)

Proves all four parts of `OMA.S_mo_402048.main` using only `Mathlib.Init`:
1. Symmetric monoidal linearization `linDgCat A ⊣ dgZeroCat A`, unit isomorphism
   `linDgCat A catUnit ≅ dgUnit A`, and monoidal isomorphism
   `linDgCat A (catProd G₁ G₂) ≅ dgTensorZero A (linDgCat A G₁) (linDgCat A G₂)`.
2. Operad transfer along `linDgCat A` turning every `O : CatOperad` into a `P : DgOperad A`
   with `P.arity k = linDgCat A (O.arity k)` together with a canonical algebra
   `DgOperadAlg A P (dgUnit A)` on the monoidal unit.
3. Concrete rational little `n`-cubes operad `LittleCubes n`: partial composition closure,
   `cubesUnit n` unitality, `Σ_k`-action laws, and for `n = 1` realization of every permutation
   `σ : Perm k` with straight-line rational isotopy `(1 - t) c₁ + t c₂`.
4. Exact degree/homotopy separation of `E_1^{dg}(2)`, `E_2^{dg}(2)`, `E_n^{dg}(2)` (`n ≥ 3`),
   and `E_∞^{dg}(2) = dgUnit A` over every nontrivial commutative ring `A` (`A.one ≠ A.zero`).
-/

open OMA.S_mo_402048

/-! ### 1. Basic Linear Algebra, Free Module & Tensor Product Lemmas -/

private theorem ring_mul_zero (A : CRing) (a : A.Carrier) : A.mul a A.zero = A.zero := by
  have h0 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  have h1 := congrArg (A.add (A.neg (A.mul a A.zero))) h0
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
  exact h1

private theorem mod_smul_zero (A : CRing) (M : AMod A) (a : A.Carrier) :
    M.smul a M.zero = M.zero := by
  have h0 : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
    rw [← M.smul_add, M.zero_add]
  have h1 := congrArg (M.add (M.neg (M.smul a M.zero))) h0
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
  exact h1

private theorem freeLift_basis (A : CRing) {α : Type} {M : AMod A}
    (f : α → M.Carrier) (x : α) :
    (freeLift A f).toFun (freeBasis A x) = f x := by
  change M.add (M.smul A.one (f x)) M.zero = f x
  rw [M.one_smul, M.add_comm, M.zero_add]

private theorem freeMod_cons (A : CRing) {α : Type} (p : A.Carrier × α) (t : List (A.Carrier × α)) :
    (Quot.mk (FreeRel A α) (p :: t) : (freeMod A α).Carrier) =
    (freeMod A α).add ((freeMod A α).smul p.1 (freeBasis A p.2))
      (Quot.mk (FreeRel A α) t : (freeMod A α).Carrier) := by
  change Quot.mk (FreeRel A α) (p :: t) =
    Quot.mk (FreeRel A α) (((A.mul p.1 A.one, p.2) :: []) ++ t)
  rw [A.mul_comm p.1 A.one, A.one_mul]
  rfl

private theorem alin_ext (A : CRing) {M N : AMod A} {L₁ L₂ : ALin A M N}
    (h : ∀ x, L₁.toFun x = L₂.toFun x) : L₁ = L₂ := by
  cases L₁ with
  | mk f₁ _ _ _ =>
    cases L₂ with
    | mk f₂ _ _ _ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      rfl

private theorem freeLift_unique (A : CRing) {α : Type} {M : AMod A}
    (L₁ L₂ : ALin A (freeMod A α) M)
    (h : ∀ x, L₁.toFun (freeBasis A x) = L₂.toFun (freeBasis A x)) : L₁ = L₂ := by
  apply alin_ext
  intro u
  revert u; refine Quot.ind fun l => ?_
  induction l with
  | nil => exact L₁.map_zero.trans L₂.map_zero.symm
  | cons p t ih =>
    let qt : (freeMod A α).Carrier := Quot.mk (FreeRel A α) t
    have hcons : (Quot.mk (FreeRel A α) (p :: t) : (freeMod A α).Carrier) =
        (freeMod A α).add ((freeMod A α).smul p.1 (freeBasis A p.2)) qt := freeMod_cons A p t
    change L₁.toFun (Quot.mk (FreeRel A α) (p :: t) : (freeMod A α).Carrier) =
      L₂.toFun (Quot.mk (FreeRel A α) (p :: t) : (freeMod A α).Carrier)
    rw [hcons, L₁.map_add, L₁.map_smul, L₂.map_add, L₂.map_smul, h p.2]
    exact congrArg (M.add (M.smul p.1 (L₂.toFun (freeBasis A p.2)))) ih

private theorem tensorLift_pure (A : CRing) {M N P : AMod A}
    (B : ABilin A M N P) (m : M.Carrier) (n : N.Carrier) :
    (tensorLift A B).toFun (pureTensor A m n) = B.toFun m n := by
  change P.add (B.toFun m n) P.zero = B.toFun m n
  rw [P.add_comm, P.zero_add]

private theorem tensorLift_unique (A : CRing) {M N P : AMod A}
    (L₁ L₂ : ALin A (tensorMod A M N) P)
    (h : ∀ m n, L₁.toFun (pureTensor A m n) = L₂.toFun (pureTensor A m n)) : L₁ = L₂ := by
  apply alin_ext
  intro u
  revert u; refine Quot.ind fun l => ?_
  induction l with
  | nil => exact L₁.map_zero.trans L₂.map_zero.symm
  | cons p t ih =>
    let qt : (tensorMod A M N).Carrier := Quot.mk (TensorRel A M N) t
    have hcons : (Quot.mk (TensorRel A M N) (p :: t) : (tensorMod A M N).Carrier) =
        (tensorMod A M N).add (pureTensor A p.1 p.2) qt := rfl
    change L₁.toFun (Quot.mk (TensorRel A M N) (p :: t) : (tensorMod A M N).Carrier) =
      L₂.toFun (Quot.mk (TensorRel A M N) (p :: t) : (tensorMod A M N).Carrier)
    rw [hcons, L₁.map_add, L₂.map_add, h p.1 p.2]
    exact congrArg (P.add (L₂.toFun (pureTensor A p.1 p.2))) ih

private theorem alin_from_zero_eq (A : CRing) {N : AMod A}
    (L₁ L₂ : ALin A (zeroMod A) N) : L₁ = L₂ := by
  apply alin_ext
  intro x
  cases x
  exact L₁.map_zero.trans L₂.map_zero.symm

private theorem chMap_deg0_ext (A : CRing) {M : AMod A} {D : Ch A}
    {f g : ChMap A (chDeg0 A M) D} (h0 : f.toFun 0 = g.toFun 0) : f = g := by
  cases f with
  | mk tf _ =>
    cases g with
    | mk tg _ =>
      have ht : tf = tg := by
        funext n
        cases n with
        | zero => exact h0
        | succ k => exact alin_from_zero_eq A (tf (k + 1)) (tg (k + 1))
      subst ht
      rfl

private theorem dgFun_ext (A : CRing) {T₁ T₂ : DgCat A} {F₁ F₂ : DgFun A T₁ T₂}
    (hobj : F₁.obj = F₂.obj)
    (hmap : ∀ X Y, Eq.mp (congrArg (fun fn => ChMap A (T₁.Hom X Y) (T₂.Hom (fn X) (fn Y))) hobj)
      (@DgFun.map A T₁ T₂ F₁ X Y) = @DgFun.map A T₁ T₂ F₂ X Y) : F₁ = F₂ := by
  cases F₁ with
  | mk o₁ m₁ _ _ =>
    cases F₂ with
    | mk o₂ m₂ _ _ =>
      dsimp only at hobj
      subst hobj
      have hm : @m₁ = @m₂ := by
        funext X Y
        exact hmap X Y
      subst hm
      rfl

private theorem catFun_ext {G H : SmallCat} {Φ₁ Φ₂ : CatFun G H}
    (hobj : Φ₁.obj = Φ₂.obj)
    (hmap : ∀ X Y (f : G.Hom X Y),
      Eq.mp (congrArg (fun fn => H.Hom (fn X) (fn Y)) hobj) (Φ₁.map f) = Φ₂.map f) : Φ₁ = Φ₂ := by
  cases Φ₁ with
  | mk o₁ m₁ _ _ =>
    cases Φ₂ with
    | mk o₂ m₂ _ _ =>
      dsimp only at hobj
      subst hobj
      have hm : @m₁ = @m₂ := by
        funext X Y f
        exact hmap X Y f
      subst hm
      rfl

private theorem linDgCat_comp_basis (A : CRing) (G : SmallCat) {X Y Z : G.Obj}
    (g : G.Hom Y Z) (f : G.Hom X Y) :
    ((linDgCat A G).comp.toFun 0 0).toFun (freeBasis A g) (freeBasis A f) =
    freeBasis A (G.comp g f) := by
  change (freeMod A (G.Hom X Z)).add
    ((freeMod A (G.Hom X Z)).smul A.one ((freeLift A (fun m => freeBasis A (G.comp g m))).toFun (freeBasis A f)))
    (freeMod A (G.Hom X Z)).zero = freeBasis A (G.comp g f)
  rw [freeLift_basis, (freeMod A (G.Hom X Z)).one_smul,
    (freeMod A (G.Hom X Z)).add_comm, (freeMod A (G.Hom X Z)).zero_add]

private theorem dgTensorZero_comp_pure (A : CRing) (T₁ T₂ : DgCat A)
    {X₁ Y₁ Z₁ : T₁.Obj} {X₂ Y₂ Z₂ : T₂.Obj}
    (g₁ : ((T₁.Hom Y₁ Z₁).deg 0).Carrier) (g₂ : ((T₂.Hom Y₂ Z₂).deg 0).Carrier)
    (f₁ : ((T₁.Hom X₁ Y₁).deg 0).Carrier) (f₂ : ((T₂.Hom X₂ Y₂).deg 0).Carrier) :
    ((@DgCat.comp A (dgTensorZero A T₁ T₂) (X₁, X₂) (Y₁, Y₂) (Z₁, Z₂)).toFun 0 0).toFun
      (pureTensor A g₁ g₂) (pureTensor A f₁ f₂) =
    pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ f₁) ((T₂.comp.toFun 0 0).toFun g₂ f₂) := by
  let M := tensorMod A ((T₁.Hom X₁ Z₁).deg 0) ((T₂.Hom X₂ Z₂).deg 0)
  change M.add (M.add (pureTensor A ((T₁.comp.toFun 0 0).toFun g₁ f₁) ((T₂.comp.toFun 0 0).toFun g₂ f₂))
    M.zero) M.zero = _
  rw [M.add_comm _ M.zero, M.zero_add, M.add_comm _ M.zero, M.zero_add]

private def chMapFromDeg0 (A : CRing) (M : AMod A) (D : Ch A) (L : ALin A M (D.deg 0)) :
    ChMap A (chDeg0 A M) D where
  toFun
    | 0 => L
    | n + 1 =>
      { toFun := fun _ => (D.deg (n + 1)).zero
        map_zero := rfl
        map_add := fun _ _ => ((D.deg (n + 1)).zero_add _).symm
        map_smul := fun a _ => (mod_smul_zero A (D.deg (n + 1)) a).symm }
  comm_d n x := by
    cases n with
    | zero =>
      dsimp only [chDeg0]
      rw [(D.d 0).map_zero, L.map_zero]
    | succ k =>
      dsimp only [chDeg0]
      exact (D.d (k + 1)).map_zero

/-! ### 2. Part 1: Adjunction `linDgCat A ⊣ dgZeroCat A` & Monoidal Isomorphisms -/

private def adjToCat (A : CRing) (G : SmallCat) (D : DgCat A)
    (F : DgFun A (linDgCat A G) D) : CatFun G (dgZeroCat A D) where
  obj := F.obj
  map f := (F.map.toFun 0).toFun (freeBasis A f)
  map_id X := F.map_id X
  map_comp {X Y Z} g f := by
    dsimp only [dgZeroCat]
    have hcomp := @DgFun.map_comp A (linDgCat A G) D F X Y Z 0 0 (freeBasis A g) (freeBasis A f)
    rw [← hcomp]
    exact congrArg (F.map.toFun 0).toFun (linDgCat_comp_basis A G g f).symm

private def adjToDg (A : CRing) (G : SmallCat) (D : DgCat A)
    (Φ : CatFun G (dgZeroCat A D)) : DgFun A (linDgCat A G) D where
  obj := Φ.obj
  map {X Y} := chMapFromDeg0 A (freeMod A (G.Hom X Y)) (D.Hom (Φ.obj X) (Φ.obj Y))
    (freeLift A (fun f => Φ.map f))
  map_id X :=
    (freeLift_basis A (M := (D.Hom (Φ.obj X) (Φ.obj X)).deg 0) (fun f => Φ.map f) (G.id X)).trans (Φ.map_id X)
  map_comp {X Y Z p q} g f := by
    let xG : G.Obj := X
    let yG : G.Obj := Y
    let zG : G.Obj := Z
    let xD : D.Obj := Φ.obj xG
    let yD : D.Obj := Φ.obj yG
    let zD : D.Obj := Φ.obj zG
    let LXZ : ALin A (freeMod A (G.Hom xG zG)) ((D.Hom xD zD).deg 0) :=
      freeLift A (fun m => Φ.map m)
    let LYZ : ALin A (freeMod A (G.Hom yG zG)) ((D.Hom yD zD).deg 0) :=
      freeLift A (fun m => Φ.map m)
    let LXY : ALin A (freeMod A (G.Hom xG yG)) ((D.Hom xD yD).deg 0) :=
      freeLift A (fun m => Φ.map m)
    cases p with
    | zero =>
      cases q with
      | zero =>
        let Bcomp : ABilin A (freeMod A (G.Hom yG zG)) (freeMod A (G.Hom xG yG)) (freeMod A (G.Hom xG zG)) :=
          (@DgCat.comp A (linDgCat A G) X Y Z).toFun 0 0
        let Dcomp : ABilin A ((D.Hom yD zD).deg 0) ((D.Hom xD yD).deg 0) ((D.Hom xD zD).deg 0) :=
          (@DgCat.comp A D xD yD zD).toFun 0 0
        have hmain : ∀ (g0 : (freeMod A (G.Hom yG zG)).Carrier) (f0 : (freeMod A (G.Hom xG yG)).Carrier),
            LXZ.toFun (Bcomp.toFun g0 f0) = Dcomp.toFun (LYZ.toFun g0) (LXY.toFun f0) := by
          intro g0 f0
          revert g0; refine Quot.ind fun lg => ?_
          induction lg with
          | nil =>
            change LXZ.toFun (Bcomp.toFun (freeMod A (G.Hom yG zG)).zero f0) =
              Dcomp.toFun (LYZ.toFun (freeMod A (G.Hom yG zG)).zero) (LXY.toFun f0)
            rw [Bcomp.map_zero_left, LXZ.map_zero, LYZ.map_zero, Dcomp.map_zero_left]
          | cons pg tg ihg =>
            let qtg : (freeMod A (G.Hom yG zG)).Carrier := Quot.mk (FreeRel A (G.Hom yG zG)) tg
            have hcg : (Quot.mk (FreeRel A (G.Hom yG zG)) (pg :: tg) : (freeMod A (G.Hom yG zG)).Carrier) =
                (freeMod A (G.Hom yG zG)).add ((freeMod A (G.Hom yG zG)).smul pg.1 (freeBasis A pg.2)) qtg :=
              freeMod_cons A pg tg
            change LXZ.toFun (Bcomp.toFun
                (Quot.mk (FreeRel A (G.Hom yG zG)) (pg :: tg) : (freeMod A (G.Hom yG zG)).Carrier) f0) =
              Dcomp.toFun
                (LYZ.toFun (Quot.mk (FreeRel A (G.Hom yG zG)) (pg :: tg) : (freeMod A (G.Hom yG zG)).Carrier))
                (LXY.toFun f0)
            rw [hcg, Bcomp.map_add_left, Bcomp.map_smul_left,
              LXZ.map_add, LXZ.map_smul, LYZ.map_add, LYZ.map_smul,
              Dcomp.map_add_left, Dcomp.map_smul_left]
            let mpg : ((D.Hom yD zD).deg 0).Carrier := Φ.map pg.2
            have hbg : LYZ.toFun (freeBasis A pg.2) = mpg := freeLift_basis A _ pg.2
            rw [hbg, ihg]
            apply congrArg (fun z => ((D.Hom xD zD).deg 0).add (((D.Hom xD zD).deg 0).smul pg.1 z) _)
            clear ihg hcg qtg hbg
            revert f0; refine Quot.ind fun lf => ?_
            induction lf with
            | nil =>
              change LXZ.toFun (Bcomp.toFun (freeBasis A pg.2) (freeMod A (G.Hom xG yG)).zero) =
                Dcomp.toFun mpg (LXY.toFun (freeMod A (G.Hom xG yG)).zero)
              rw [Bcomp.map_zero_right, LXZ.map_zero, LXY.map_zero, Dcomp.map_zero_right]
            | cons pf tf ihf =>
              let qtf : (freeMod A (G.Hom xG yG)).Carrier := Quot.mk (FreeRel A (G.Hom xG yG)) tf
              have hcf : (Quot.mk (FreeRel A (G.Hom xG yG)) (pf :: tf) : (freeMod A (G.Hom xG yG)).Carrier) =
                  (freeMod A (G.Hom xG yG)).add ((freeMod A (G.Hom xG yG)).smul pf.1 (freeBasis A pf.2)) qtf :=
                freeMod_cons A pf tf
              change LXZ.toFun (Bcomp.toFun (freeBasis A pg.2)
                  (Quot.mk (FreeRel A (G.Hom xG yG)) (pf :: tf) : (freeMod A (G.Hom xG yG)).Carrier)) =
                Dcomp.toFun mpg
                  (LXY.toFun (Quot.mk (FreeRel A (G.Hom xG yG)) (pf :: tf) : (freeMod A (G.Hom xG yG)).Carrier))
              have hbb : Bcomp.toFun (freeBasis A pg.2) (freeBasis A pf.2) = freeBasis A (G.comp pg.2 pf.2) :=
                linDgCat_comp_basis A G pg.2 pf.2
              rw [hcf, Bcomp.map_add_right, Bcomp.map_smul_right,
                LXZ.map_add, LXZ.map_smul, LXY.map_add, LXY.map_smul,
                Dcomp.map_add_right, Dcomp.map_smul_right, hbb, ihf]
              have hb1 : LXZ.toFun (freeBasis A (G.comp pg.2 pf.2)) = Φ.map (G.comp pg.2 pf.2) :=
                freeLift_basis A _ (G.comp pg.2 pf.2)
              have hb2 : LXY.toFun (freeBasis A pf.2) = Φ.map pf.2 := freeLift_basis A _ pf.2
              rw [hb1, hb2]
              exact congrArg (fun z => ((D.Hom xD zD).deg 0).add (((D.Hom xD zD).deg 0).smul pf.1 z) _)
                (Φ.map_comp pg.2 pf.2)
        exact hmain g f
      | succ q' =>
        dsimp only [chMapFromDeg0]
        exact ((D.comp.toFun 0 (q' + 1)).map_zero_right _).symm
    | succ p' =>
      have h0 : ∀ (m : Nat) (hm : 1 ≤ m) (u : ((chDeg0 A (freeMod A (G.Hom X Z))).deg m).Carrier),
          ((chMapFromDeg0 A (freeMod A (G.Hom X Z)) (D.Hom xD zD) LXZ).toFun m).toFun u =
          ((D.Hom xD zD).deg m).zero := by
        intro m hm u
        cases m with
        | zero => omega
        | succ _ => rfl
      exact (h0 (p' + 1 + q) (by omega) _).trans
        (((@DgCat.comp A D xD yD zD).toFun (p' + 1) q).map_zero_left _).symm

private theorem adj_left_inv (A : CRing) (G : SmallCat) (D : DgCat A)
    (F : DgFun A (linDgCat A G) D) : adjToDg A G D (adjToCat A G D F) = F := by
  refine dgFun_ext A rfl ?_
  intro X Y
  apply chMap_deg0_ext A
  apply freeLift_unique A
  intro f
  exact freeLift_basis A (fun m => (F.map.toFun 0).toFun (freeBasis A m)) f

private theorem adj_right_inv (A : CRing) (G : SmallCat) (D : DgCat A)
    (Φ : CatFun G (dgZeroCat A D)) : adjToCat A G D (adjToDg A G D Φ) = Φ := by
  refine catFun_ext rfl ?_
  intro X Y f
  exact freeLift_basis A (fun m => Φ.map m) f

private theorem linUnitIso (A : CRing) : DgIso A (linDgCat A catUnit) (dgUnit A) := by
  let toFun : DgFun A (linDgCat A catUnit) (dgUnit A) := adjToDg A catUnit (dgUnit A)
    { obj := fun x => x
      map := fun _ => A.one
      map_id := fun _ => rfl
      map_comp := fun _ _ => (A.one_mul A.one).symm }
  let invFun : DgFun A (dgUnit A) (linDgCat A catUnit) :=
    { obj := fun x => x
      map := chMapFromDeg0 A (selfMod A) (chDeg0 A (freeMod A Unit))
        { toFun := fun a => (freeMod A Unit).smul a (freeBasis A ())
          map_zero := by
            have h0 : (freeMod A Unit).add
                ((freeMod A Unit).smul A.zero (freeBasis A ()))
                ((freeMod A Unit).smul A.zero (freeBasis A ())) =
                (freeMod A Unit).smul A.zero (freeBasis A ()) := by
              rw [← (freeMod A Unit).add_smul, A.zero_add]
            have h1 := congrArg ((freeMod A Unit).add ((freeMod A Unit).neg
              ((freeMod A Unit).smul A.zero (freeBasis A ())))) h0
            rw [← (freeMod A Unit).add_assoc, (freeMod A Unit).neg_add_cancel,
              (freeMod A Unit).zero_add] at h1
            exact h1
          map_add := fun a b => (freeMod A Unit).add_smul a b (freeBasis A ())
          map_smul := fun a b => (freeMod A Unit).mul_smul a b (freeBasis A ()) }
      map_id := fun _ => (freeMod A Unit).one_smul (freeBasis A ())
      map_comp := fun {X Y Z p q} g f => by
        cases p with
        | zero =>
          cases q with
          | zero =>
            dsimp only [chMapFromDeg0, dgUnit, chDeg0, chDeg0Bilin, selfMod] at g f ⊢
            let Bcomp : ABilin A (freeMod A Unit) (freeMod A Unit) (freeMod A Unit) :=
              (@DgCat.comp A (linDgCat A catUnit) X Y Z).toFun 0 0
            change (freeMod A Unit).smul (A.mul g f) (freeBasis A ()) =
              Bcomp.toFun ((freeMod A Unit).smul g (freeBasis A ()))
                ((freeMod A Unit).smul f (freeBasis A ()))
            have hbb : Bcomp.toFun (freeBasis A ()) (freeBasis A ()) = freeBasis A () :=
              linDgCat_comp_basis A catUnit (X := X) (Y := Y) (Z := Z) () ()
            rw [Bcomp.map_smul_left, Bcomp.map_smul_right, hbb, (freeMod A Unit).mul_smul]
          | succ q' =>
            dsimp only [chMapFromDeg0, linDgCat]
            cases f; rfl
        | succ p' =>
          have hu : ∀ (k : Nat) (hk : 1 ≤ k) (u v : ((chDeg0 A (freeMod A Unit)).deg k).Carrier), u = v := by
            intro k hk u v
            cases k with
            | zero => omega
            | succ _ => cases u; cases v; rfl
          exact hu _ (by omega) _ _ }
  refine ⟨toFun, invFun, ?_, ?_⟩
  · refine dgFun_ext A rfl ?_
    intro X Y
    apply chMap_deg0_ext A
    apply freeLift_unique A
    intro u
    cases u
    let oneM : (selfMod A).Carrier := A.one
    let L1 : ALin A (freeMod A Unit) (selfMod A) := freeLift A (fun _ : Unit => oneM)
    change (freeMod A Unit).smul (L1.toFun (freeBasis A ())) (freeBasis A ()) = freeBasis A ()
    have hb : L1.toFun (freeBasis A ()) = oneM := freeLift_basis A (fun _ : Unit => oneM) ()
    rw [hb, (freeMod A Unit).one_smul]
  · refine dgFun_ext A rfl ?_
    intro X Y
    apply chMap_deg0_ext A
    apply alin_ext A
    intro a
    let a0 : A.Carrier := a
    let oneM : (selfMod A).Carrier := A.one
    let L1 : ALin A (freeMod A Unit) (selfMod A) := freeLift A (fun _ : Unit => oneM)
    change L1.toFun ((freeMod A Unit).smul a0 (freeBasis A ())) = a0
    have hb : L1.toFun (freeBasis A ()) = oneM := freeLift_basis A (fun _ : Unit => oneM) ()
    rw [L1.map_smul, hb]
    dsimp only [selfMod]
    rw [A.mul_comm, A.one_mul]

private def linProdTo (A : CRing) (G₁ G₂ : SmallCat) :
    DgFun A (linDgCat A (catProd G₁ G₂))
      (dgTensorZero A (linDgCat A G₁) (linDgCat A G₂)) :=
  adjToDg A (catProd G₁ G₂) (dgTensorZero A (linDgCat A G₁) (linDgCat A G₂))
    { obj := fun X => X
      map := fun f => pureTensor A (freeBasis A f.1) (freeBasis A f.2)
      map_id := fun _ => rfl
      map_comp := fun {X Y Z} g f => by
        dsimp only [dgZeroCat, catProd] at X Y Z g f ⊢
        have h := dgTensorZero_comp_pure A (linDgCat A G₁) (linDgCat A G₂)
          (X₁ := X.1) (Y₁ := Y.1) (Z₁ := Z.1) (X₂ := X.2) (Y₂ := Y.2) (Z₂ := Z.2)
          (freeBasis A g.1) (freeBasis A g.2) (freeBasis A f.1) (freeBasis A f.2)
        rw [linDgCat_comp_basis, linDgCat_comp_basis] at h
        exact h.symm }

private def linProdInv (A : CRing) (G₁ G₂ : SmallCat) :
    DgFun A (dgTensorZero A (linDgCat A G₁) (linDgCat A G₂))
      (linDgCat A (catProd G₁ G₂)) :=
    let map0 (X Y : G₁.Obj × G₂.Obj) :
        ALin A (tensorMod A (freeMod A (G₁.Hom X.1 Y.1)) (freeMod A (G₂.Hom X.2 Y.2)))
          (freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2)) :=
      tensorLift A
        { toFun := fun u₁ u₂ =>
            (freeLift A (fun f₁ => (freeLift A (fun f₂ => freeBasis A (f₁, f₂))).toFun u₂)).toFun u₁
          map_zero_left := fun _ => (freeLift A _).map_zero
          map_zero_right := fun u₁ => by
            revert u₁; refine Quot.ind fun l => ?_
            induction l with
            | nil => rfl
            | cons p t ih =>
              let qt : (freeMod A (G₁.Hom X.1 Y.1)).Carrier := Quot.mk (FreeRel A _) t
              have hc : (Quot.mk (FreeRel A (G₁.Hom X.1 Y.1)) (p :: t) : (freeMod A _).Carrier) =
                  (freeMod A _).add ((freeMod A _).smul p.1 (freeBasis A p.2)) qt := freeMod_cons A p t
              change (freeLift A _).toFun (Quot.mk (FreeRel A _) (p :: t) : (freeMod A _).Carrier) = _
              rw [hc, (freeLift A _).map_add, (freeLift A _).map_smul, freeLift_basis,
                (freeLift A _).map_zero, mod_smul_zero, (freeMod A _).zero_add]
              exact ih
          map_add_left := fun u₁ v₁ _ => (freeLift A _).map_add u₁ v₁
          map_add_right := fun u₁ u₂ v₂ => by
            revert u₁; refine Quot.ind fun l => ?_
            induction l with
            | nil => exact ((freeMod A _).zero_add _).symm
            | cons p t ih =>
              let qt : (freeMod A (G₁.Hom X.1 Y.1)).Carrier := Quot.mk (FreeRel A _) t
              have hc : (Quot.mk (FreeRel A (G₁.Hom X.1 Y.1)) (p :: t) : (freeMod A _).Carrier) =
                  (freeMod A _).add ((freeMod A _).smul p.1 (freeBasis A p.2)) qt := freeMod_cons A p t
              let L12 := freeLift A (M := freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2))
                (fun f₁ => (freeLift A (fun f₂ => freeBasis A (f₁, f₂))).toFun ((freeMod A (G₂.Hom X.2 Y.2)).add u₂ v₂))
              let L1 := freeLift A (M := freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2))
                (fun f₁ => (freeLift A (fun f₂ => freeBasis A (f₁, f₂))).toFun u₂)
              let L2 := freeLift A (M := freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2))
                (fun f₁ => (freeLift A (fun f₂ => freeBasis A (f₁, f₂))).toFun v₂)
              change L12.toFun (Quot.mk (FreeRel A _) (p :: t) : (freeMod A _).Carrier) =
                (freeMod A _).add (L1.toFun (Quot.mk (FreeRel A _) (p :: t) : (freeMod A _).Carrier))
                  (L2.toFun (Quot.mk (FreeRel A _) (p :: t) : (freeMod A _).Carrier))
              rw [hc, L12.map_add, L12.map_smul, freeLift_basis,
                L1.map_add, L1.map_smul, freeLift_basis,
                L2.map_add, L2.map_smul, freeLift_basis,
                (freeLift A _).map_add, (freeMod A _).smul_add, ih]
              let M := freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2)
              have h4 : ∀ a b c d : M.Carrier,
                  M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
                intro a b c d
                rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]
              exact h4 _ _ _ _
          map_smul_left := fun a u₁ _ => (freeLift A _).map_smul a u₁
          map_smul_right := fun a u₁ u₂ => by
            revert u₁; refine Quot.ind fun l => ?_
            induction l with
            | nil => exact (mod_smul_zero A (freeMod A _) a).symm
            | cons p t ih =>
              let qt : (freeMod A (G₁.Hom X.1 Y.1)).Carrier := Quot.mk (FreeRel A _) t
              have hc : (Quot.mk (FreeRel A (G₁.Hom X.1 Y.1)) (p :: t) : (freeMod A _).Carrier) =
                  (freeMod A _).add ((freeMod A _).smul p.1 (freeBasis A p.2)) qt := freeMod_cons A p t
              let Ls := freeLift A (M := freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2))
                (fun f₁ => (freeLift A (fun f₂ => freeBasis A (f₁, f₂))).toFun ((freeMod A (G₂.Hom X.2 Y.2)).smul a u₂))
              let L0 := freeLift A (M := freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2))
                (fun f₁ => (freeLift A (fun f₂ => freeBasis A (f₁, f₂))).toFun u₂)
              change Ls.toFun (Quot.mk (FreeRel A _) (p :: t) : (freeMod A _).Carrier) =
                (freeMod A _).smul a (L0.toFun (Quot.mk (FreeRel A _) (p :: t) : (freeMod A _).Carrier))
              rw [hc, Ls.map_add, Ls.map_smul, freeLift_basis,
                L0.map_add, L0.map_smul, freeLift_basis,
                (freeLift A _).map_smul, ← (freeMod A _).mul_smul, A.mul_comm p.1 a,
                (freeMod A _).mul_smul, ih, ← (freeMod A _).smul_add] }
    have hmap0_pure : ∀ (X Y : G₁.Obj × G₂.Obj) (f₁ : G₁.Hom X.1 Y.1) (f₂ : G₂.Hom X.2 Y.2),
        (map0 X Y).toFun (pureTensor A (freeBasis A f₁) (freeBasis A f₂)) = freeBasis A (f₁, f₂) := by
      intro X Y f₁ f₂
      have h1 : (map0 X Y).toFun (pureTensor A (freeBasis A f₁) (freeBasis A f₂)) =
          (freeLift A (fun g₁ => (freeLift A (fun g₂ => freeBasis A (g₁, g₂))).toFun (freeBasis A f₂))).toFun
            (freeBasis A f₁) := tensorLift_pure A _ (freeBasis A f₁) (freeBasis A f₂)
      exact h1.trans ((freeLift_basis A _ f₁).trans (freeLift_basis A _ f₂))
    { obj := fun X => X
      map := fun {X Y} => chMapFromDeg0 A _ (chDeg0 A (freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2))) (map0 X Y)
      map_id := fun X => hmap0_pure X X (G₁.id X.1) (G₂.id X.2)
      map_comp := fun {X Y Z p q} g f => by
        dsimp only [dgTensorZero, linDgCat] at X Y Z
        cases p with
        | zero =>
          cases q with
          | zero =>
            dsimp only [chMapFromDeg0, dgTensorZero, linDgCat, chDeg0, chDeg0Bilin] at g f ⊢
            let Bten : ABilin A
                (tensorMod A (freeMod A (G₁.Hom Y.1 Z.1)) (freeMod A (G₂.Hom Y.2 Z.2)))
                (tensorMod A (freeMod A (G₁.Hom X.1 Y.1)) (freeMod A (G₂.Hom X.2 Y.2)))
                (tensorMod A (freeMod A (G₁.Hom X.1 Z.1)) (freeMod A (G₂.Hom X.2 Z.2))) :=
              dgTensorZeroBilin A (linDgCat A G₁) (linDgCat A G₂)
            let Bprod : ABilin A
                (freeMod A (G₁.Hom Y.1 Z.1 × G₂.Hom Y.2 Z.2))
                (freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2))
                (freeMod A (G₁.Hom X.1 Z.1 × G₂.Hom X.2 Z.2)) :=
              (@DgCat.comp A (linDgCat A (catProd G₁ G₂)) X Y Z).toFun 0 0
            change (map0 X Z).toFun (Bten.toFun g f) = Bprod.toFun ((map0 Y Z).toFun g) ((map0 X Y).toFun f)
            revert g; refine Quot.ind fun lg => ?_
            induction lg with
            | nil =>
              change (map0 X Z).toFun (Bten.toFun (tensorMod A _ _).zero f) =
                Bprod.toFun ((map0 Y Z).toFun (tensorMod A _ _).zero) ((map0 X Y).toFun f)
              rw [Bten.map_zero_left, (map0 X Z).map_zero,
                (map0 Y Z).map_zero, Bprod.map_zero_left]
            | cons pg tg ihg =>
              let qtg : (tensorMod A (freeMod A (G₁.Hom Y.1 Z.1)) (freeMod A (G₂.Hom Y.2 Z.2))).Carrier :=
                Quot.mk (TensorRel A _ _) tg
              have hcg : (Quot.mk (TensorRel A (freeMod A (G₁.Hom Y.1 Z.1)) (freeMod A (G₂.Hom Y.2 Z.2))) (pg :: tg) :
                    (tensorMod A _ _).Carrier) =
                  (tensorMod A _ _).add (pureTensor A pg.1 pg.2) qtg := rfl
              change (map0 X Z).toFun (Bten.toFun
                  (Quot.mk (TensorRel A _ _) (pg :: tg) : (tensorMod A _ _).Carrier) f) =
                Bprod.toFun
                  ((map0 Y Z).toFun (Quot.mk (TensorRel A _ _) (pg :: tg) : (tensorMod A _ _).Carrier))
                  ((map0 X Y).toFun f)
              rw [hcg, Bten.map_add_left, (map0 X Z).map_add,
                (map0 Y Z).map_add, Bprod.map_add_left, ihg]
              apply congrArg (fun z => (freeMod A _).add z _)
              clear ihg hcg qtg
              revert f; refine Quot.ind fun lf => ?_
              induction lf with
              | nil =>
                change (map0 X Z).toFun (Bten.toFun (pureTensor A pg.1 pg.2) (tensorMod A _ _).zero) =
                  Bprod.toFun ((map0 Y Z).toFun (pureTensor A pg.1 pg.2))
                    ((map0 X Y).toFun (tensorMod A _ _).zero)
                rw [Bten.map_zero_right, (map0 X Z).map_zero,
                  (map0 X Y).map_zero, Bprod.map_zero_right]
              | cons pf tf ihf =>
                let qtf : (tensorMod A (freeMod A (G₁.Hom X.1 Y.1)) (freeMod A (G₂.Hom X.2 Y.2))).Carrier :=
                  Quot.mk (TensorRel A _ _) tf
                have hcf : (Quot.mk (TensorRel A (freeMod A (G₁.Hom X.1 Y.1)) (freeMod A (G₂.Hom X.2 Y.2))) (pf :: tf) :
                      (tensorMod A _ _).Carrier) =
                    (tensorMod A _ _).add (pureTensor A pf.1 pf.2) qtf := rfl
                change (map0 X Z).toFun (Bten.toFun
                    (pureTensor A pg.1 pg.2) (Quot.mk (TensorRel A _ _) (pf :: tf) : (tensorMod A _ _).Carrier)) =
                  Bprod.toFun
                    ((map0 Y Z).toFun (pureTensor A pg.1 pg.2))
                    ((map0 X Y).toFun (Quot.mk (TensorRel A _ _) (pf :: tf) : (tensorMod A _ _).Carrier))
                rw [hcf, Bten.map_add_right, (map0 X Z).map_add,
                  (map0 X Y).map_add, Bprod.map_add_right, ihf]
                apply congrArg (fun z => (freeMod A _).add z _)
                clear ihf hcf qtf
                have hp : ∀ (u₁ : (freeMod A (G₁.Hom Y.1 Z.1)).Carrier)
                    (u₂ : (freeMod A (G₂.Hom Y.2 Z.2)).Carrier)
                    (v₁ : (freeMod A (G₁.Hom X.1 Y.1)).Carrier)
                    (v₂ : (freeMod A (G₂.Hom X.2 Y.2)).Carrier),
                    (map0 X Z).toFun ((dgTensorZeroBilin A (linDgCat A G₁) (linDgCat A G₂)).toFun
                      (pureTensor A u₁ u₂) (pureTensor A v₁ v₂)) =
                    ((linDgCat A (catProd G₁ G₂)).comp.toFun 0 0).toFun
                      ((map0 Y Z).toFun (pureTensor A u₁ u₂))
                      ((map0 X Y).toFun (pureTensor A v₁ v₂)) := by
                  intro u₁ u₂ v₁ v₂
                  let B1 : ABilin A (freeMod A (G₁.Hom Y.1 Z.1)) (freeMod A (G₁.Hom X.1 Y.1)) (freeMod A (G₁.Hom X.1 Z.1)) :=
                    (@DgCat.comp A (linDgCat A G₁) X.1 Y.1 Z.1).toFun 0 0
                  let B2 : ABilin A (freeMod A (G₂.Hom Y.2 Z.2)) (freeMod A (G₂.Hom X.2 Y.2)) (freeMod A (G₂.Hom X.2 Z.2)) :=
                    (@DgCat.comp A (linDgCat A G₂) X.2 Y.2 Z.2).toFun 0 0
                  refine (congrArg (map0 X Z).toFun
                    (dgTensorZero_comp_pure A (linDgCat A G₁) (linDgCat A G₂)
                      (X₁ := X.1) (Y₁ := Y.1) (Z₁ := Z.1) (X₂ := X.2) (Y₂ := Y.2) (Z₂ := Z.2)
                      u₁ u₂ v₁ v₂)).trans ?_
                  change (map0 X Z).toFun (pureTensor A (B1.toFun u₁ v₁) (B2.toFun u₂ v₂)) =
                    Bprod.toFun ((map0 Y Z).toFun (pureTensor A u₁ u₂)) ((map0 X Y).toFun (pureTensor A v₁ v₂))
                  revert u₁; refine Quot.ind fun lu₁ => ?_
                  induction lu₁ with
                  | nil =>
                    have hz : pureTensor A (freeMod A (G₁.Hom Y.1 Z.1)).zero u₂ =
                        (tensorMod A (freeMod A (G₁.Hom Y.1 Z.1)) (freeMod A (G₂.Hom Y.2 Z.2))).zero :=
                      Quot.sound (TensorRel.zero_left u₂ [])
                    have hz2 : pureTensor A (freeMod A (G₁.Hom X.1 Z.1)).zero
                        (B2.toFun u₂ v₂) =
                        (tensorMod A (freeMod A (G₁.Hom X.1 Z.1)) (freeMod A (G₂.Hom X.2 Z.2))).zero :=
                      Quot.sound (TensorRel.zero_left _ [])
                    change (map0 X Z).toFun (pureTensor A (B1.toFun
                        (freeMod A (G₁.Hom Y.1 Z.1)).zero v₁) _) =
                      Bprod.toFun
                        ((map0 Y Z).toFun (pureTensor A (freeMod A (G₁.Hom Y.1 Z.1)).zero u₂)) _
                    rw [B1.map_zero_left, hz, hz2,
                      (map0 X Z).map_zero, (map0 Y Z).map_zero,
                      Bprod.map_zero_left]
                  | cons pu₁ tu₁ ihu₁ =>
                    let qtu₁ : (freeMod A (G₁.Hom Y.1 Z.1)).Carrier := Quot.mk (FreeRel A _) tu₁
                    have hcu₁ : (Quot.mk (FreeRel A (G₁.Hom Y.1 Z.1)) (pu₁ :: tu₁) : (freeMod A _).Carrier) =
                        (freeMod A _).add ((freeMod A _).smul pu₁.1 (freeBasis A pu₁.2)) qtu₁ :=
                      freeMod_cons A pu₁ tu₁
                    have hadd1 : ∀ (a b : (freeMod A (G₁.Hom X.1 Z.1)).Carrier) (c : (freeMod A (G₂.Hom X.2 Z.2)).Carrier),
                        pureTensor A ((freeMod A _).add a b) c =
                        (tensorMod A _ _).add (pureTensor A a c) (pureTensor A b c) := fun a b c =>
                      Quot.sound (TensorRel.add_left a b c [])
                    have hadd2 : ∀ (a b : (freeMod A (G₁.Hom Y.1 Z.1)).Carrier) (c : (freeMod A (G₂.Hom Y.2 Z.2)).Carrier),
                        pureTensor A ((freeMod A _).add a b) c =
                        (tensorMod A _ _).add (pureTensor A a c) (pureTensor A b c) := fun a b c =>
                      Quot.sound (TensorRel.add_left a b c [])
                    change (map0 X Z).toFun (pureTensor A (B1.toFun
                        (Quot.mk (FreeRel A _) (pu₁ :: tu₁) : (freeMod A _).Carrier) v₁) _) =
                      Bprod.toFun
                        ((map0 Y Z).toFun (pureTensor A (Quot.mk (FreeRel A _) (pu₁ :: tu₁) : (freeMod A _).Carrier) u₂)) _
                    rw [hcu₁, B1.map_add_left,
                      B1.map_smul_left,
                      hadd1, hadd2, (map0 X Z).map_add, (map0 Y Z).map_add,
                      Bprod.map_add_left, ihu₁]
                    have hsm1 : ∀ (a : A.Carrier) (x : (freeMod A (G₁.Hom X.1 Z.1)).Carrier) (c : (freeMod A (G₂.Hom X.2 Z.2)).Carrier),
                        pureTensor A ((freeMod A _).smul a x) c = (tensorMod A _ _).smul a (pureTensor A x c) :=
                      fun _ _ _ => rfl
                    have hsm2 : ∀ (a : A.Carrier) (x : (freeMod A (G₁.Hom Y.1 Z.1)).Carrier) (c : (freeMod A (G₂.Hom Y.2 Z.2)).Carrier),
                        pureTensor A ((freeMod A _).smul a x) c = (tensorMod A _ _).smul a (pureTensor A x c) :=
                      fun _ _ _ => rfl
                    rw [hsm1, hsm2, (map0 X Z).map_smul, (map0 Y Z).map_smul,
                      Bprod.map_smul_left]
                    apply congrArg (fun z => (freeMod A _).add ((freeMod A _).smul pu₁.1 z) _)
                    clear ihu₁ hcu₁ qtu₁
                    revert u₂; refine Quot.ind fun lu₂ => ?_
                    induction lu₂ with
                    | nil =>
                      have hz : pureTensor A (freeBasis A pu₁.2) (freeMod A (G₂.Hom Y.2 Z.2)).zero =
                          (tensorMod A (freeMod A (G₁.Hom Y.1 Z.1)) (freeMod A (G₂.Hom Y.2 Z.2))).zero :=
                        Quot.sound (TensorRel.zero_right _ [])
                      have hz2 : pureTensor A (B1.toFun (freeBasis A pu₁.2) v₁)
                          (freeMod A (G₂.Hom X.2 Z.2)).zero =
                          (tensorMod A (freeMod A (G₁.Hom X.1 Z.1)) (freeMod A (G₂.Hom X.2 Z.2))).zero :=
                        Quot.sound (TensorRel.zero_right _ [])
                      change (map0 X Z).toFun (pureTensor A _ (B2.toFun
                          (freeMod A (G₂.Hom Y.2 Z.2)).zero v₂)) =
                        Bprod.toFun
                          ((map0 Y Z).toFun (pureTensor A (freeBasis A pu₁.2) (freeMod A (G₂.Hom Y.2 Z.2)).zero)) _
                      rw [B2.map_zero_left, hz, hz2,
                        (map0 X Z).map_zero, (map0 Y Z).map_zero,
                        Bprod.map_zero_left]
                    | cons pu₂ tu₂ ihu₂ =>
                      let qtu₂ : (freeMod A (G₂.Hom Y.2 Z.2)).Carrier := Quot.mk (FreeRel A _) tu₂
                      have hcu₂ : (Quot.mk (FreeRel A (G₂.Hom Y.2 Z.2)) (pu₂ :: tu₂) : (freeMod A _).Carrier) =
                          (freeMod A _).add ((freeMod A _).smul pu₂.1 (freeBasis A pu₂.2)) qtu₂ :=
                        freeMod_cons A pu₂ tu₂
                      have haddr1 : ∀ (a : (freeMod A (G₁.Hom X.1 Z.1)).Carrier) (b c : (freeMod A (G₂.Hom X.2 Z.2)).Carrier),
                          pureTensor A a ((freeMod A _).add b c) =
                          (tensorMod A _ _).add (pureTensor A a b) (pureTensor A a c) := fun a b c =>
                        Quot.sound (TensorRel.add_right a b c [])
                      have haddr2 : ∀ (a : (freeMod A (G₁.Hom Y.1 Z.1)).Carrier) (b c : (freeMod A (G₂.Hom Y.2 Z.2)).Carrier),
                          pureTensor A a ((freeMod A _).add b c) =
                          (tensorMod A _ _).add (pureTensor A a b) (pureTensor A a c) := fun a b c =>
                        Quot.sound (TensorRel.add_right a b c [])
                      have hsmr1 : ∀ (a : A.Carrier) (x : (freeMod A (G₁.Hom X.1 Z.1)).Carrier) (c : (freeMod A (G₂.Hom X.2 Z.2)).Carrier),
                          pureTensor A x ((freeMod A _).smul a c) = (tensorMod A _ _).smul a (pureTensor A x c) :=
                        fun a x c => (Quot.sound (TensorRel.smul_mid a x c [])).symm
                      have hsmr2 : ∀ (a : A.Carrier) (x : (freeMod A (G₁.Hom Y.1 Z.1)).Carrier) (c : (freeMod A (G₂.Hom Y.2 Z.2)).Carrier),
                          pureTensor A x ((freeMod A _).smul a c) = (tensorMod A _ _).smul a (pureTensor A x c) :=
                        fun a x c => (Quot.sound (TensorRel.smul_mid a x c [])).symm
                      change (map0 X Z).toFun (pureTensor A _ (B2.toFun
                          (Quot.mk (FreeRel A _) (pu₂ :: tu₂) : (freeMod A _).Carrier) v₂)) =
                        Bprod.toFun
                          ((map0 Y Z).toFun (pureTensor A _ (Quot.mk (FreeRel A _) (pu₂ :: tu₂) : (freeMod A _).Carrier))) _
                      rw [hcu₂, B2.map_add_left,
                        B2.map_smul_left,
                        haddr1, haddr2, hsmr1, hsmr2,
                        (map0 X Z).map_add, (map0 X Z).map_smul,
                        (map0 Y Z).map_add, (map0 Y Z).map_smul,
                        Bprod.map_add_left,
                        Bprod.map_smul_left, ihu₂]
                      apply congrArg (fun z => (freeMod A _).add ((freeMod A _).smul pu₂.1 z) _)
                      clear ihu₂ hcu₂ qtu₂
                      revert v₁; refine Quot.ind fun lv₁ => ?_
                      induction lv₁ with
                      | nil =>
                        have hz : pureTensor A (freeMod A (G₁.Hom X.1 Y.1)).zero v₂ =
                            (tensorMod A (freeMod A (G₁.Hom X.1 Y.1)) (freeMod A (G₂.Hom X.2 Y.2))).zero :=
                          Quot.sound (TensorRel.zero_left _ [])
                        have hz2 : pureTensor A (freeMod A (G₁.Hom X.1 Z.1)).zero
                            (B2.toFun (freeBasis A pu₂.2) v₂) =
                            (tensorMod A (freeMod A (G₁.Hom X.1 Z.1)) (freeMod A (G₂.Hom X.2 Z.2))).zero :=
                          Quot.sound (TensorRel.zero_left _ [])
                        change (map0 X Z).toFun (pureTensor A (B1.toFun
                            (freeBasis A pu₁.2) (freeMod A (G₁.Hom X.1 Y.1)).zero) _) =
                          Bprod.toFun _
                            ((map0 X Y).toFun (pureTensor A (freeMod A (G₁.Hom X.1 Y.1)).zero v₂))
                        rw [B1.map_zero_right, hz, hz2,
                          (map0 X Z).map_zero, (map0 X Y).map_zero,
                          Bprod.map_zero_right]
                      | cons pv₁ tv₁ ihv₁ =>
                        let qtv₁ : (freeMod A (G₁.Hom X.1 Y.1)).Carrier := Quot.mk (FreeRel A _) tv₁
                        have hcv₁ : (Quot.mk (FreeRel A (G₁.Hom X.1 Y.1)) (pv₁ :: tv₁) : (freeMod A _).Carrier) =
                            (freeMod A _).add ((freeMod A _).smul pv₁.1 (freeBasis A pv₁.2)) qtv₁ :=
                          freeMod_cons A pv₁ tv₁
                        have haddv : ∀ (a b : (freeMod A (G₁.Hom X.1 Y.1)).Carrier) (c : (freeMod A (G₂.Hom X.2 Y.2)).Carrier),
                            pureTensor A ((freeMod A _).add a b) c =
                            (tensorMod A _ _).add (pureTensor A a c) (pureTensor A b c) := fun a b c =>
                          Quot.sound (TensorRel.add_left a b c [])
                        have hsmv : ∀ (a : A.Carrier) (x : (freeMod A (G₁.Hom X.1 Y.1)).Carrier) (c : (freeMod A (G₂.Hom X.2 Y.2)).Carrier),
                            pureTensor A ((freeMod A _).smul a x) c = (tensorMod A _ _).smul a (pureTensor A x c) :=
                          fun _ _ _ => rfl
                        change (map0 X Z).toFun (pureTensor A (B1.toFun
                            (freeBasis A pu₁.2) (Quot.mk (FreeRel A _) (pv₁ :: tv₁) : (freeMod A _).Carrier)) _) =
                          Bprod.toFun _
                            ((map0 X Y).toFun (pureTensor A (Quot.mk (FreeRel A _) (pv₁ :: tv₁) : (freeMod A _).Carrier) v₂))
                        rw [hcv₁, B1.map_add_right,
                          B1.map_smul_right,
                          hadd1, haddv, hsm1, hsmv,
                          (map0 X Z).map_add, (map0 X Z).map_smul,
                          (map0 X Y).map_add, (map0 X Y).map_smul,
                          Bprod.map_add_right,
                          Bprod.map_smul_right, ihv₁]
                        apply congrArg (fun z => (freeMod A _).add ((freeMod A _).smul pv₁.1 z) _)
                        clear ihv₁ hcv₁ qtv₁
                        revert v₂; refine Quot.ind fun lv₂ => ?_
                        induction lv₂ with
                        | nil =>
                          have hz : pureTensor A (freeBasis A pv₁.2) (freeMod A (G₂.Hom X.2 Y.2)).zero =
                              (tensorMod A (freeMod A (G₁.Hom X.1 Y.1)) (freeMod A (G₂.Hom X.2 Y.2))).zero :=
                            Quot.sound (TensorRel.zero_right _ [])
                          have hz2 : pureTensor A (B1.toFun (freeBasis A pu₁.2) (freeBasis A pv₁.2))
                              (freeMod A (G₂.Hom X.2 Z.2)).zero =
                              (tensorMod A (freeMod A (G₁.Hom X.1 Z.1)) (freeMod A (G₂.Hom X.2 Z.2))).zero :=
                            Quot.sound (TensorRel.zero_right _ [])
                          change (map0 X Z).toFun (pureTensor A _ (B2.toFun
                              (freeBasis A pu₂.2) (freeMod A (G₂.Hom X.2 Y.2)).zero)) =
                            Bprod.toFun _
                              ((map0 X Y).toFun (pureTensor A (freeBasis A pv₁.2) (freeMod A (G₂.Hom X.2 Y.2)).zero))
                          rw [B2.map_zero_right, hz, hz2,
                            (map0 X Z).map_zero, (map0 X Y).map_zero,
                            Bprod.map_zero_right]
                        | cons pv₂ tv₂ ihv₂ =>
                          let qtv₂ : (freeMod A (G₂.Hom X.2 Y.2)).Carrier := Quot.mk (FreeRel A _) tv₂
                          have hcv₂ : (Quot.mk (FreeRel A (G₂.Hom X.2 Y.2)) (pv₂ :: tv₂) : (freeMod A _).Carrier) =
                              (freeMod A _).add ((freeMod A _).smul pv₂.1 (freeBasis A pv₂.2)) qtv₂ :=
                            freeMod_cons A pv₂ tv₂
                          have haddvr : ∀ (a : (freeMod A (G₁.Hom X.1 Y.1)).Carrier) (b c : (freeMod A (G₂.Hom X.2 Y.2)).Carrier),
                              pureTensor A a ((freeMod A _).add b c) =
                              (tensorMod A _ _).add (pureTensor A a b) (pureTensor A a c) := fun a b c =>
                            Quot.sound (TensorRel.add_right a b c [])
                          have hsmvr : ∀ (a : A.Carrier) (x : (freeMod A (G₁.Hom X.1 Y.1)).Carrier) (c : (freeMod A (G₂.Hom X.2 Y.2)).Carrier),
                              pureTensor A x ((freeMod A _).smul a c) = (tensorMod A _ _).smul a (pureTensor A x c) :=
                            fun a x c => (Quot.sound (TensorRel.smul_mid a x c [])).symm
                          change (map0 X Z).toFun (pureTensor A _ (B2.toFun
                              (freeBasis A pu₂.2) (Quot.mk (FreeRel A _) (pv₂ :: tv₂) : (freeMod A _).Carrier))) =
                            Bprod.toFun _
                              ((map0 X Y).toFun (pureTensor A _ (Quot.mk (FreeRel A _) (pv₂ :: tv₂) : (freeMod A _).Carrier)))
                          rw [hcv₂, B2.map_add_right,
                            B2.map_smul_right,
                            haddr1, haddvr, hsmr1, hsmvr,
                            (map0 X Z).map_add, (map0 X Z).map_smul,
                            (map0 X Y).map_add, (map0 X Y).map_smul,
                            Bprod.map_add_right,
                            Bprod.map_smul_right, ihv₂]
                          apply congrArg (fun z => (freeMod A _).add ((freeMod A _).smul pv₂.1 z) _)
                          have hb1 : B1.toFun (freeBasis A pu₁.2) (freeBasis A pv₁.2) =
                              freeBasis A (G₁.comp pu₁.2 pv₁.2) := linDgCat_comp_basis A G₁ pu₁.2 pv₁.2
                          have hb2 : B2.toFun (freeBasis A pu₂.2) (freeBasis A pv₂.2) =
                              freeBasis A (G₂.comp pu₂.2 pv₂.2) := linDgCat_comp_basis A G₂ pu₂.2 pv₂.2
                          have hbp : Bprod.toFun (freeBasis A (pu₁.2, pu₂.2)) (freeBasis A (pv₁.2, pv₂.2)) =
                              freeBasis A (G₁.comp pu₁.2 pv₁.2, G₂.comp pu₂.2 pv₂.2) :=
                            linDgCat_comp_basis A (catProd G₁ G₂) (pu₁.2, pu₂.2) (pv₁.2, pv₂.2)
                          rw [hb1, hb2, hmap0_pure, hmap0_pure, hmap0_pure, hbp]
                exact hp pg.1 pg.2 pf.1 pf.2
          | succ q' => cases f; rfl
        | succ p' =>
          have hu : ∀ (k : Nat) (hk : 1 ≤ k)
              (u v : ((chDeg0 A (freeMod A (G₁.Hom X.1 Z.1 × G₂.Hom X.2 Z.2))).deg k).Carrier), u = v := by
            intro k hk u v
            cases k with
            | zero => omega
            | succ _ => cases u; cases v; rfl
          exact hu _ (by omega) _ _ }
private theorem linProdIso (A : CRing) (G₁ G₂ : SmallCat) :
    DgIso A (linDgCat A (catProd G₁ G₂))
      (dgTensorZero A (linDgCat A G₁) (linDgCat A G₂)) := by
  refine ⟨linProdTo A G₁ G₂, linProdInv A G₁ G₂, ?_, ?_⟩
  · refine dgFun_ext A rfl ?_
    intro X Y
    apply chMap_deg0_ext A
    apply freeLift_unique A
    intro f
    let Lto : ALin A (freeMod A (G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2))
        (tensorMod A (freeMod A (G₁.Hom X.1 Y.1)) (freeMod A (G₂.Hom X.2 Y.2))) :=
      freeLift A (fun p : G₁.Hom X.1 Y.1 × G₂.Hom X.2 Y.2 => pureTensor A (freeBasis A p.1) (freeBasis A p.2))
    have hto : Lto.toFun (freeBasis A f) = pureTensor A (freeBasis A f.1) (freeBasis A f.2) :=
      freeLift_basis A _ f
    have hinv : ((linProdInv A G₁ G₂).map.toFun 0).toFun
        (pureTensor A (freeBasis A f.1) (freeBasis A f.2)) = freeBasis A f := by
      have h1 : ((linProdInv A G₁ G₂).map.toFun 0).toFun (pureTensor A (freeBasis A f.1) (freeBasis A f.2)) =
          (freeLift A (fun g₁ => (freeLift A (fun g₂ => freeBasis A (g₁, g₂))).toFun (freeBasis A f.2))).toFun
            (freeBasis A f.1) := tensorLift_pure A _ (freeBasis A f.1) (freeBasis A f.2)
      exact h1.trans ((freeLift_basis A _ f.1).trans (freeLift_basis A _ f.2))
    change ((linProdInv A G₁ G₂).map.toFun 0).toFun (Lto.toFun (freeBasis A f)) = freeBasis A f
    rw [hto]
    exact hinv
  · refine dgFun_ext A rfl ?_
    intro X Y
    apply chMap_deg0_ext A
    apply tensorLift_unique A
    intro u₁ u₂
    let xP : G₁.Obj × G₂.Obj := X
    let yP : G₁.Obj × G₂.Obj := Y
    let Lto : ALin A (freeMod A (G₁.Hom xP.1 yP.1 × G₂.Hom xP.2 yP.2))
        (tensorMod A (freeMod A (G₁.Hom xP.1 yP.1)) (freeMod A (G₂.Hom xP.2 yP.2))) :=
      freeLift A (fun f : G₁.Hom xP.1 yP.1 × G₂.Hom xP.2 yP.2 => pureTensor A (freeBasis A f.1) (freeBasis A f.2))
    have hinv_pure : ((linProdInv A G₁ G₂).map.toFun 0).toFun (pureTensor A u₁ u₂) =
        (freeLift A (fun f₁ => (freeLift A (fun f₂ => freeBasis A (f₁, f₂))).toFun u₂)).toFun u₁ :=
      tensorLift_pure A _ u₁ u₂
    change Lto.toFun (((linProdInv A G₁ G₂).map.toFun 0).toFun (pureTensor A u₁ u₂)) = pureTensor A u₁ u₂
    rw [hinv_pure]
    have hmain : ∀ (a₁ : (freeMod A (G₁.Hom xP.1 yP.1)).Carrier) (a₂ : (freeMod A (G₂.Hom xP.2 yP.2)).Carrier),
        Lto.toFun ((freeLift A (fun f₁ => (freeLift A (fun f₂ => freeBasis A (f₁, f₂))).toFun a₂)).toFun a₁) =
          pureTensor A a₁ a₂ := by
      intro a₁ a₂
      revert a₁; refine Quot.ind fun lu₁ => ?_
      induction lu₁ with
      | nil =>
        have hz : pureTensor A (freeMod A (G₁.Hom xP.1 yP.1)).zero a₂ =
            (tensorMod A (freeMod A (G₁.Hom xP.1 yP.1)) (freeMod A (G₂.Hom xP.2 yP.2))).zero :=
          Quot.sound (TensorRel.zero_left a₂ [])
        change Lto.toFun ((freeLift A _).toFun (freeMod A (G₁.Hom xP.1 yP.1)).zero) =
          pureTensor A (freeMod A (G₁.Hom xP.1 yP.1)).zero a₂
        rw [(freeLift A _).map_zero, Lto.map_zero, hz]
      | cons p₁ t₁ ih₁ =>
        let qt₁ : (freeMod A (G₁.Hom xP.1 yP.1)).Carrier := Quot.mk (FreeRel A (G₁.Hom xP.1 yP.1)) t₁
        have hc₁ : (Quot.mk (FreeRel A (G₁.Hom xP.1 yP.1)) (p₁ :: t₁) : (freeMod A (G₁.Hom xP.1 yP.1)).Carrier) =
            (freeMod A (G₁.Hom xP.1 yP.1)).add ((freeMod A (G₁.Hom xP.1 yP.1)).smul p₁.1 (freeBasis A p₁.2)) qt₁ :=
          freeMod_cons A p₁ t₁
        have hadd1 : ∀ (a b : (freeMod A (G₁.Hom xP.1 yP.1)).Carrier),
            pureTensor A ((freeMod A (G₁.Hom xP.1 yP.1)).add a b) a₂ =
            (tensorMod A (freeMod A (G₁.Hom xP.1 yP.1)) (freeMod A (G₂.Hom xP.2 yP.2))).add
              (pureTensor A a a₂) (pureTensor A b a₂) := fun a b =>
          Quot.sound (TensorRel.add_left a b a₂ [])
        have hsm1 : ∀ (c : A.Carrier) (x : (freeMod A (G₁.Hom xP.1 yP.1)).Carrier),
            pureTensor A ((freeMod A (G₁.Hom xP.1 yP.1)).smul c x) a₂ =
            (tensorMod A (freeMod A (G₁.Hom xP.1 yP.1)) (freeMod A (G₂.Hom xP.2 yP.2))).smul c (pureTensor A x a₂) :=
          fun _ _ => rfl
        let q1 : (freeMod A (G₁.Hom xP.1 yP.1)).Carrier := Quot.mk (FreeRel A (G₁.Hom xP.1 yP.1)) (p₁ :: t₁)
        change Lto.toFun ((freeLift A _).toFun q1) = pureTensor A q1 a₂
        rw [show q1 = (freeMod A (G₁.Hom xP.1 yP.1)).add
            ((freeMod A (G₁.Hom xP.1 yP.1)).smul p₁.1 (freeBasis A p₁.2)) qt₁ from hc₁,
          (freeLift A _).map_add, (freeLift A _).map_smul, freeLift_basis,
          Lto.map_add, Lto.map_smul, hadd1, hsm1, ih₁]
        apply congrArg (fun z => (tensorMod A _ _).add ((tensorMod A _ _).smul p₁.1 z) _)
        clear ih₁ hc₁ qt₁ q1 hadd1 hsm1
        revert a₂; refine Quot.ind fun lu₂ => ?_
        induction lu₂ with
        | nil =>
          have hz : pureTensor A (freeBasis A p₁.2) (freeMod A (G₂.Hom xP.2 yP.2)).zero =
              (tensorMod A (freeMod A (G₁.Hom xP.1 yP.1)) (freeMod A (G₂.Hom xP.2 yP.2))).zero :=
            Quot.sound (TensorRel.zero_right _ [])
          change Lto.toFun ((freeLift A _).toFun (freeMod A (G₂.Hom xP.2 yP.2)).zero) =
            pureTensor A (freeBasis A p₁.2) (freeMod A (G₂.Hom xP.2 yP.2)).zero
          rw [(freeLift A _).map_zero, Lto.map_zero, hz]
        | cons p₂ t₂ ih₂ =>
          let qt₂ : (freeMod A (G₂.Hom xP.2 yP.2)).Carrier := Quot.mk (FreeRel A (G₂.Hom xP.2 yP.2)) t₂
          have hc₂ : (Quot.mk (FreeRel A (G₂.Hom xP.2 yP.2)) (p₂ :: t₂) : (freeMod A (G₂.Hom xP.2 yP.2)).Carrier) =
              (freeMod A (G₂.Hom xP.2 yP.2)).add ((freeMod A (G₂.Hom xP.2 yP.2)).smul p₂.1 (freeBasis A p₂.2)) qt₂ :=
            freeMod_cons A p₂ t₂
          have hadd2 : ∀ (b c : (freeMod A (G₂.Hom xP.2 yP.2)).Carrier),
              pureTensor A (freeBasis A p₁.2) ((freeMod A (G₂.Hom xP.2 yP.2)).add b c) =
              (tensorMod A (freeMod A (G₁.Hom xP.1 yP.1)) (freeMod A (G₂.Hom xP.2 yP.2))).add
                (pureTensor A (freeBasis A p₁.2) b) (pureTensor A (freeBasis A p₁.2) c) :=
            fun b c => Quot.sound (TensorRel.add_right _ b c [])
          have hsm2 : ∀ (c : A.Carrier) (y : (freeMod A (G₂.Hom xP.2 yP.2)).Carrier),
              pureTensor A (freeBasis A p₁.2) ((freeMod A (G₂.Hom xP.2 yP.2)).smul c y) =
              (tensorMod A (freeMod A (G₁.Hom xP.1 yP.1)) (freeMod A (G₂.Hom xP.2 yP.2))).smul c
                (pureTensor A (freeBasis A p₁.2) y) :=
            fun c y => (Quot.sound (TensorRel.smul_mid c _ y [])).symm
          let q2 : (freeMod A (G₂.Hom xP.2 yP.2)).Carrier := Quot.mk (FreeRel A (G₂.Hom xP.2 yP.2)) (p₂ :: t₂)
          change Lto.toFun ((freeLift A _).toFun q2) = pureTensor A (freeBasis A p₁.2) q2
          have hb_to : Lto.toFun (freeBasis A (p₁.2, p₂.2)) = pureTensor A (freeBasis A p₁.2) (freeBasis A p₂.2) :=
            freeLift_basis A _ (p₁.2, p₂.2)
          rw [show q2 = (freeMod A (G₂.Hom xP.2 yP.2)).add
              ((freeMod A (G₂.Hom xP.2 yP.2)).smul p₂.1 (freeBasis A p₂.2)) qt₂ from hc₂,
            (freeLift A _).map_add, (freeLift A _).map_smul, freeLift_basis,
            Lto.map_add, Lto.map_smul, hb_to, hadd2, hsm2, ih₂]
    exact hmain u₁ u₂
private theorem part1 (A : CRing) :
    (∀ (G : SmallCat) (D : DgCat A),
      ∃ (toCat : DgFun A (linDgCat A G) D → CatFun G (dgZeroCat A D))
        (toDg : CatFun G (dgZeroCat A D) → DgFun A (linDgCat A G) D),
        (∀ F, toDg (toCat F) = F) ∧ (∀ Φ, toCat (toDg Φ) = Φ)) ∧
    DgIso A (linDgCat A catUnit) (dgUnit A) ∧
    (∀ (G₁ G₂ : SmallCat),
      DgIso A (linDgCat A (catProd G₁ G₂))
        (dgTensorZero A (linDgCat A G₁) (linDgCat A G₂))) :=
  ⟨fun G D => ⟨adjToCat A G D, adjToDg A G D, adj_left_inv A G D, adj_right_inv A G D⟩,
   linUnitIso A,
   fun G₁ G₂ => linProdIso A G₁ G₂⟩

/-! ### 3. Part 2: Operad Transfer & Canonical Algebra on `dgUnit A` -/

private def linDgFun (A : CRing) {G H : SmallCat} (Φ : CatFun G H) :
    DgFun A (linDgCat A G) (linDgCat A H) :=
  adjToDg A G (linDgCat A H)
    { obj := Φ.obj
      map := fun f => freeBasis A (Φ.map f)
      map_id := fun X => congrArg (freeBasis A) (Φ.map_id X)
      map_comp := fun g f => by
        dsimp only [dgZeroCat]
        rw [linDgCat_comp_basis, Φ.map_comp] }

private def dgTensorZeroFun (A : CRing) {T₁ T₂ S₁ S₂ : DgCat A}
    (F₁ : DgFun A T₁ S₁) (F₂ : DgFun A T₂ S₂) :
    DgFun A (dgTensorZero A T₁ T₂) (dgTensorZero A S₁ S₂) :=
  let map0 (X Y : T₁.Obj × T₂.Obj) :
      ALin A (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0))
        (tensorMod A ((S₁.Hom (F₁.obj X.1) (F₁.obj Y.1)).deg 0)
          ((S₂.Hom (F₂.obj X.2) (F₂.obj Y.2)).deg 0)) :=
    tensorLift A
      { toFun := fun m₁ m₂ => pureTensor A ((F₁.map.toFun 0).toFun m₁) ((F₂.map.toFun 0).toFun m₂)
        map_zero_left := fun m₂ => by
          rw [(F₁.map.toFun 0).map_zero]; exact Quot.sound (TensorRel.zero_left _ [])
        map_zero_right := fun m₁ => by
          rw [(F₂.map.toFun 0).map_zero]; exact Quot.sound (TensorRel.zero_right _ [])
        map_add_left := fun m₁ a₁ m₂ => by
          rw [(F₁.map.toFun 0).map_add]; exact Quot.sound (TensorRel.add_left _ _ _ [])
        map_add_right := fun m₁ m₂ b₂ => by
          rw [(F₂.map.toFun 0).map_add]; exact Quot.sound (TensorRel.add_right _ _ _ [])
        map_smul_left := fun a m₁ m₂ => by
          rw [(F₁.map.toFun 0).map_smul]; rfl
        map_smul_right := fun a m₁ m₂ => by
          rw [(F₂.map.toFun 0).map_smul]; exact (Quot.sound (TensorRel.smul_mid a _ _ [])).symm }
  { obj := fun X => (F₁.obj X.1, F₂.obj X.2)
    map := fun {X Y} => chMapFromDeg0 A _ _ (map0 X Y)
    map_id := fun X => by
      dsimp only [dgTensorZero] at X
      dsimp only [chMapFromDeg0, dgTensorZero, map0]
      rw [tensorLift_pure]
      dsimp only
      rw [F₁.map_id, F₂.map_id]
    map_comp := fun {X Y Z p q} g f => by
      cases p with
      | zero =>
        cases q with
        | zero =>
          dsimp only [chMapFromDeg0, dgTensorZero, chDeg0, chDeg0Bilin] at g f ⊢
          revert g; refine Quot.ind fun lg => ?_
          induction lg with
          | nil =>
            change (map0 X Z).toFun ((dgTensorZeroBilin A T₁ T₂).toFun (tensorMod A _ _).zero f) =
              (dgTensorZeroBilin A S₁ S₂).toFun ((map0 Y Z).toFun (tensorMod A _ _).zero) _
            rw [(dgTensorZeroBilin A T₁ T₂).map_zero_left, (map0 X Z).map_zero,
              (map0 Y Z).map_zero, (dgTensorZeroBilin A S₁ S₂).map_zero_left]
          | cons pg tg ihg =>
            let qtg : (tensorMod A ((T₁.Hom Y.1 Z.1).deg 0) ((T₂.Hom Y.2 Z.2).deg 0)).Carrier :=
              Quot.mk (TensorRel A _ _) tg
            have hcg : (Quot.mk (TensorRel A ((T₁.Hom Y.1 Z.1).deg 0) ((T₂.Hom Y.2 Z.2).deg 0)) (pg :: tg) :
                  (tensorMod A _ _).Carrier) =
                (tensorMod A _ _).add (pureTensor A pg.1 pg.2) qtg := rfl
            change (map0 X Z).toFun ((dgTensorZeroBilin A T₁ T₂).toFun
                (Quot.mk (TensorRel A _ _) (pg :: tg) : (tensorMod A _ _).Carrier) f) =
              (dgTensorZeroBilin A S₁ S₂).toFun
                ((map0 Y Z).toFun (Quot.mk (TensorRel A _ _) (pg :: tg) : (tensorMod A _ _).Carrier))
                ((map0 X Y).toFun f)
            rw [hcg, (dgTensorZeroBilin A T₁ T₂).map_add_left, (map0 X Z).map_add,
              (map0 Y Z).map_add, (dgTensorZeroBilin A S₁ S₂).map_add_left, ihg]
            apply congrArg (fun z => (tensorMod A _ _).add z _)
            clear ihg hcg qtg
            revert f; refine Quot.ind fun lf => ?_
            induction lf with
            | nil =>
              change (map0 X Z).toFun ((dgTensorZeroBilin A T₁ T₂).toFun
                (pureTensor A pg.1 pg.2) (tensorMod A _ _).zero) =
                (dgTensorZeroBilin A S₁ S₂).toFun _ ((map0 X Y).toFun (tensorMod A _ _).zero)
              rw [(dgTensorZeroBilin A T₁ T₂).map_zero_right, (map0 X Z).map_zero,
                (map0 X Y).map_zero, (dgTensorZeroBilin A S₁ S₂).map_zero_right]
            | cons pf tf ihf =>
              let qtf : (tensorMod A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)).Carrier :=
                Quot.mk (TensorRel A _ _) tf
              have hcf : (Quot.mk (TensorRel A ((T₁.Hom X.1 Y.1).deg 0) ((T₂.Hom X.2 Y.2).deg 0)) (pf :: tf) :
                    (tensorMod A _ _).Carrier) =
                  (tensorMod A _ _).add (pureTensor A pf.1 pf.2) qtf := rfl
              change (map0 X Z).toFun ((dgTensorZeroBilin A T₁ T₂).toFun
                  (pureTensor A pg.1 pg.2) (Quot.mk (TensorRel A _ _) (pf :: tf) : (tensorMod A _ _).Carrier)) =
                (dgTensorZeroBilin A S₁ S₂).toFun
                  ((map0 Y Z).toFun (pureTensor A pg.1 pg.2))
                  ((map0 X Y).toFun (Quot.mk (TensorRel A _ _) (pf :: tf) : (tensorMod A _ _).Carrier))
              rw [hcf, (dgTensorZeroBilin A T₁ T₂).map_add_right, (map0 X Z).map_add,
                (map0 X Y).map_add, (dgTensorZeroBilin A S₁ S₂).map_add_right, ihf]
              apply congrArg (fun z => (tensorMod A _ _).add z _)
              dsimp only [dgTensorZero] at X Y Z
              change (map0 X Z).toFun (((@DgCat.comp A (dgTensorZero A T₁ T₂) X Y Z).toFun 0 0).toFun
                (pureTensor A pg.1 pg.2) (pureTensor A pf.1 pf.2)) =
                ((@DgCat.comp A (dgTensorZero A S₁ S₂) (F₁.obj X.1, F₂.obj X.2) (F₁.obj Y.1, F₂.obj Y.2) (F₁.obj Z.1, F₂.obj Z.2)).toFun 0 0).toFun
                  ((map0 Y Z).toFun (pureTensor A pg.1 pg.2))
                  ((map0 X Y).toFun (pureTensor A pf.1 pf.2))
              rw [dgTensorZero_comp_pure]
              dsimp only [map0]
              rw [tensorLift_pure, tensorLift_pure, tensorLift_pure]
              dsimp only
              rw [dgTensorZero_comp_pure, F₁.map_comp (p := 0) (q := 0), F₂.map_comp (p := 0) (q := 0)]
        | succ q' => cases f; rfl
      | succ p' =>
        have hu : ∀ (k : Nat) (hk : 1 ≤ k)
            (u v : ((chDeg0 A (tensorMod A ((S₁.Hom (F₁.obj X.1) (F₁.obj Z.1)).deg 0)
              ((S₂.Hom (F₂.obj X.2) (F₂.obj Z.2)).deg 0))).deg k).Carrier), u = v := by
          intro k hk u v
          cases k with
          | zero => omega
          | succ _ => cases u; cases v; rfl
        exact hu _ (by omega) _ _ }

private def unitTensorMul (A : CRing) :
    DgFun A (dgTensorZero A (dgUnit A) (dgUnit A)) (dgUnit A) :=
  let mulBilin : ABilin A (selfMod A) (selfMod A) (selfMod A) :=
    { toFun := fun a b => A.mul a b
      map_zero_left := fun b => by dsimp only [selfMod] at b ⊢; rw [A.mul_comm]; exact ring_mul_zero A b
      map_zero_right := fun a => ring_mul_zero A a
      map_add_left := fun a₁ a₂ b => by
        dsimp only [selfMod] at a₁ a₂ b ⊢
        rw [A.mul_comm (A.add a₁ a₂) b, A.left_distrib, A.mul_comm b a₁, A.mul_comm b a₂]
      map_add_right := fun a b₁ b₂ => A.left_distrib a b₁ b₂
      map_smul_left := fun c a b => A.mul_assoc c a b
      map_smul_right := fun c a b => by
        dsimp only [selfMod] at a b ⊢
        rw [← A.mul_assoc, A.mul_comm a c, A.mul_assoc] }
  let mulMap : ALin A (tensorMod A (selfMod A) (selfMod A)) (selfMod A) :=
    tensorLift A mulBilin
  { obj := fun _ => ()
    map := chMapFromDeg0 A _ _ mulMap
    map_id := fun _ =>
      (tensorLift_pure A mulBilin A.one A.one).trans (A.one_mul A.one)
    map_comp := fun {X Y Z p q} g f => by
      dsimp only [dgTensorZero] at X Y Z
      cases p with
      | zero =>
        cases q with
        | zero =>
          dsimp only [chMapFromDeg0, dgTensorZero, chDeg0, chDeg0Bilin] at g f ⊢
          let Bunit : ABilin A (tensorMod A (selfMod A) (selfMod A))
              (tensorMod A (selfMod A) (selfMod A)) (tensorMod A (selfMod A) (selfMod A)) :=
            @dgTensorZeroBilin A (dgUnit A) (dgUnit A) X.1 Y.1 Z.1 X.2 Y.2 Z.2
          have hmain : ∀ (g0 f0 : (tensorMod A (selfMod A) (selfMod A)).Carrier),
              mulMap.toFun (Bunit.toFun g0 f0) = mulBilin.toFun (mulMap.toFun g0) (mulMap.toFun f0) := by
            intro g0 f0
            revert g0; refine Quot.ind fun lg => ?_
            induction lg with
            | nil =>
              change mulMap.toFun (Bunit.toFun (tensorMod A (selfMod A) (selfMod A)).zero f0) =
                mulBilin.toFun (mulMap.toFun (tensorMod A (selfMod A) (selfMod A)).zero) (mulMap.toFun f0)
              rw [Bunit.map_zero_left, mulMap.map_zero, mulBilin.map_zero_left]
            | cons pg tg ihg =>
              let qtg : (tensorMod A (selfMod A) (selfMod A)).Carrier := Quot.mk (TensorRel A _ _) tg
              have hcg : (Quot.mk (TensorRel A (selfMod A) (selfMod A)) (pg :: tg) :
                    (tensorMod A (selfMod A) (selfMod A)).Carrier) =
                  (tensorMod A (selfMod A) (selfMod A)).add (pureTensor A pg.1 pg.2) qtg := rfl
              change mulMap.toFun (Bunit.toFun
                  (Quot.mk (TensorRel A _ _) (pg :: tg) : (tensorMod A _ _).Carrier) f0) =
                mulBilin.toFun (mulMap.toFun (Quot.mk (TensorRel A _ _) (pg :: tg) : (tensorMod A _ _).Carrier))
                  (mulMap.toFun f0)
              rw [hcg, Bunit.map_add_left, mulMap.map_add, mulMap.map_add, mulBilin.map_add_left, ihg]
              apply congrArg (fun z => (selfMod A).add z _)
              clear ihg hcg qtg
              revert f0; refine Quot.ind fun lf => ?_
              induction lf with
              | nil =>
                change mulMap.toFun (Bunit.toFun
                  (pureTensor A pg.1 pg.2) (tensorMod A (selfMod A) (selfMod A)).zero) =
                  mulBilin.toFun (mulMap.toFun (pureTensor A pg.1 pg.2))
                    (mulMap.toFun (tensorMod A (selfMod A) (selfMod A)).zero)
                rw [Bunit.map_zero_right, mulMap.map_zero, mulBilin.map_zero_right]
              | cons pf tf ihf =>
                let qtf : (tensorMod A (selfMod A) (selfMod A)).Carrier := Quot.mk (TensorRel A _ _) tf
                have hcf : (Quot.mk (TensorRel A (selfMod A) (selfMod A)) (pf :: tf) :
                      (tensorMod A (selfMod A) (selfMod A)).Carrier) =
                    (tensorMod A (selfMod A) (selfMod A)).add (pureTensor A pf.1 pf.2) qtf := rfl
                change mulMap.toFun (Bunit.toFun
                    (pureTensor A pg.1 pg.2) (Quot.mk (TensorRel A _ _) (pf :: tf) : (tensorMod A _ _).Carrier)) =
                  mulBilin.toFun (mulMap.toFun (pureTensor A pg.1 pg.2))
                    (mulMap.toFun (Quot.mk (TensorRel A _ _) (pf :: tf) : (tensorMod A _ _).Carrier))
                rw [hcf, Bunit.map_add_right, mulMap.map_add, mulMap.map_add,
                  mulBilin.map_add_right, ihf]
                apply congrArg (fun z => (selfMod A).add z _)
                clear ihf hcf qtf
                have hpp : Bunit.toFun (pureTensor A pg.1 pg.2) (pureTensor A pf.1 pf.2) =
                    pureTensor A (mulBilin.toFun pg.1 pf.1) (mulBilin.toFun pg.2 pf.2) :=
                  dgTensorZero_comp_pure A (dgUnit A) (dgUnit A)
                    (X₁ := X.1) (Y₁ := Y.1) (Z₁ := Z.1) (X₂ := X.2) (Y₂ := Y.2) (Z₂ := Z.2)
                    pg.1 pg.2 pf.1 pf.2
                rw [hpp, tensorLift_pure, tensorLift_pure, tensorLift_pure]
                let g1 : A.Carrier := pg.1
                let g2 : A.Carrier := pg.2
                let f1 : A.Carrier := pf.1
                let f2 : A.Carrier := pf.2
                change A.mul (A.mul g1 f1) (A.mul g2 f2) = A.mul (A.mul g1 g2) (A.mul f1 f2)
                rw [A.mul_assoc, ← A.mul_assoc f1 g2 f2, A.mul_comm f1 g2,
                  A.mul_assoc g2 f1 f2, ← A.mul_assoc, ← A.mul_assoc]
          exact hmain g f
        | succ q' => cases f; rfl
      | succ p' =>
        have hu : ∀ (k : Nat) (hk : 1 ≤ k) (u v : ((chDeg0 A (selfMod A)).deg k).Carrier), u = v := by
          intro k hk u v
          cases k with
          | zero => omega
          | succ _ => cases u; cases v; rfl
        exact hu _ (by omega) _ _ }

private def unitPowMul (A : CRing) : ∀ k, DgFun A (dgPow A (dgUnit A) k) (dgUnit A)
  | 0 => dgFunId A (dgUnit A)
  | k + 1 => dgFunComp A (unitTensorMul A) (dgTensorZeroFun A (unitPowMul A k) (dgFunId A (dgUnit A)))

private def linAug (A : CRing) (G : SmallCat) : DgFun A (linDgCat A G) (dgUnit A) :=
  adjToDg A G (dgUnit A)
    { obj := fun _ => ()
      map := fun _ => A.one
      map_id := fun _ => rfl
      map_comp := fun _ _ => (A.one_mul A.one).symm }

private theorem part2 (A : CRing) (O : CatOperad) :
    ∃ (P : DgOperad A),
      (∀ k, P.arity k = linDgCat A (O.arity k)) ∧
      Nonempty (DgOperadAlg A P (dgUnit A)) := by
  let P : DgOperad A :=
    { arity := fun k => linDgCat A (O.arity k)
      unit := O.unit
      act := fun σ => linDgFun A (O.act σ)
      act_id := fun X => O.act_id X
      comp_i := fun {k m} i =>
        dgFunComp A (linDgFun A (O.comp_i i)) (linProdInv A (O.arity k) (O.arity m)) }
  refine ⟨P, fun _ => rfl, ⟨?_⟩⟩
  exact
    { act := fun k =>
        dgFunComp A (unitTensorMul A)
          (dgTensorZeroFun A (linAug A (O.arity k)) (unitPowMul A k))
      unit_obj := fun X => by cases X; rfl }

/-! ### 4. Part 3: Concrete Rational Little `n`-Cubes Operad `LittleCubes n` -/

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := by
  have h1' : a + c ≤ b + c := by
    rw [Rat.add_comm a c, Rat.add_comm b c]
    exact Rat.add_le_add_left.mpr h1
  have h2' : b + c ≤ b + d := Rat.add_le_add_left.mpr h2
  exact Rat.le_trans h1' h2'

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr hab (Rat.le_trans hbc hca))

private theorem rat_add_lt_add_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  have h1' : a + c < b + c := by
    rw [Rat.add_comm a c, Rat.add_comm b c]
    exact Rat.add_lt_add_left.mpr h1
  have h2' : b + c ≤ b + d := Rat.add_le_add_left.mpr h2
  exact rat_lt_of_lt_of_le h1' h2'

private theorem rat_add_lt_add_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d := by
  rw [Rat.add_comm a c, Rat.add_comm b d]
  exact rat_add_lt_add_of_lt_of_le h2 h1

private theorem rescaleBox_lo_ge {n : Nat} (B B' : Box n) (d : Fin n) :
    B.lo d ≤ (rescaleBox B B').lo d := by
  dsimp only [rescaleBox]
  have h2 : 0 ≤ B.hi d - B.lo d := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt (B.lo_lt_hi d))
  have h4 : 0 ≤ (B.hi d - B.lo d) * B'.lo d := Rat.mul_nonneg h2 (B'.lo_nonneg d)
  have h5 : B.lo d + 0 ≤ B.lo d + (B.hi d - B.lo d) * B'.lo d := Rat.add_le_add_left.mpr h4
  rw [Rat.add_zero] at h5
  exact h5

private theorem rescaleBox_hi_le {n : Nat} (B B' : Box n) (d : Fin n) :
    (rescaleBox B B').hi d ≤ B.hi d := by
  dsimp only [rescaleBox]
  have h2 : 0 ≤ B.hi d - B.lo d := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt (B.lo_lt_hi d))
  have h4 : (B.hi d - B.lo d) * B'.hi d ≤ (B.hi d - B.lo d) * 1 :=
    Rat.mul_le_mul_of_nonneg_left (B'.hi_le_one d) h2
  rw [Rat.mul_one] at h4
  have h5 : B.lo d + (B.hi d - B.lo d) * B'.hi d ≤ B.lo d + (B.hi d - B.lo d) :=
    Rat.add_le_add_left.mpr h4
  have h6 : B.lo d + (B.hi d - B.lo d) = B.hi d := by
    rw [Rat.add_comm, Rat.sub_add_cancel]
  rw [h6] at h5
  exact h5

private theorem rescaleBox_disjoint {n : Nat} (B B₁' B₂' : Box n)
    (h : DisjointBox n B₁' B₂') : DisjointBox n (rescaleBox B B₁') (rescaleBox B B₂') := by
  rcases h with ⟨d, h1 | h2⟩
  · refine ⟨d, Or.inl ?_⟩
    have hpos : 0 ≤ B.hi d - B.lo d := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt (B.lo_lt_hi d))
    exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left h1 hpos)
  · refine ⟨d, Or.inr ?_⟩
    have hpos : 0 ≤ B.hi d - B.lo d := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt (B.lo_lt_hi d))
    exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left h2 hpos)

private theorem disjointBox_rescale_left {n : Nat} (B B' C : Box n)
    (h : DisjointBox n B C) : DisjointBox n (rescaleBox B B') C := by
  rcases h with ⟨d, h1 | h2⟩
  · exact ⟨d, Or.inl (Rat.le_trans (rescaleBox_hi_le B B' d) h1)⟩
  · exact ⟨d, Or.inr (Rat.le_trans h2 (rescaleBox_lo_ge B B' d))⟩

private theorem disjointBox_rescale_right {n : Nat} (B C C' : Box n)
    (h : DisjointBox n B C) : DisjointBox n B (rescaleBox C C') := by
  rcases h with ⟨d, h1 | h2⟩
  · exact ⟨d, Or.inl (Rat.le_trans h1 (rescaleBox_lo_ge C C' d))⟩
  · exact ⟨d, Or.inr (Rat.le_trans (rescaleBox_hi_le C C' d) h2)⟩

private theorem part3_comp (n k m : Nat) (i : Fin k)
    (c₁ : LittleCubes n k) (c₂ : LittleCubes n m) :
    ∃ (c : LittleCubes n (k + m - 1)),
      (∀ (j : Fin m),
        c.boxes ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ =
          rescaleBox (c₁.boxes i) (c₂.boxes j)) ∧
      (∀ (j : Fin k) (hj : j.val < i.val),
        c.boxes ⟨j.val, by have := i.isLt; omega⟩ = c₁.boxes j) := by
  let f : Fin (k + m - 1) → Box n := fun j =>
    if h1 : j.val < i.val then
      c₁.boxes ⟨j.val, by have := i.isLt; omega⟩
    else if h2 : j.val < i.val + m then
      rescaleBox (c₁.boxes i) (c₂.boxes ⟨j.val - i.val, by omega⟩)
    else
      c₁.boxes ⟨j.val - m + 1, by have := j.isLt; have := i.isLt; omega⟩
  have hdisj : ∀ a b : Fin (k + m - 1), a ≠ b → DisjointBox n (f a) (f b) := by
    intro a b hab
    have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
    dsimp only [f]
    split
    · next ha1 =>
      split
      · next hb1 =>
        exact c₁.pairwise_disjoint ⟨a.val, by have := i.isLt; omega⟩
          ⟨b.val, by have := i.isLt; omega⟩ (fun h => hval (by have := congrArg Fin.val h; dsimp only at this; exact this))
      · next hb1 =>
        split
        · next hb2 =>
          exact disjointBox_rescale_right (c₁.boxes ⟨a.val, by have := i.isLt; omega⟩)
            (c₁.boxes i) (c₂.boxes ⟨b.val - i.val, by omega⟩)
            (c₁.pairwise_disjoint _ i (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
        · next hb2 =>
          exact c₁.pairwise_disjoint ⟨a.val, by have := i.isLt; omega⟩
            ⟨b.val - m + 1, by have := b.isLt; have := i.isLt; omega⟩
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    · next ha1 =>
      split
      · next ha2 =>
        split
        · next hb1 =>
          exact disjointBox_rescale_left (c₁.boxes i) (c₂.boxes ⟨a.val - i.val, by omega⟩)
            (c₁.boxes ⟨b.val, by have := i.isLt; omega⟩)
            (c₁.pairwise_disjoint i _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
        · next hb1 =>
          split
          · next hb2 =>
            exact rescaleBox_disjoint (c₁.boxes i)
              (c₂.boxes ⟨a.val - i.val, by omega⟩)
              (c₂.boxes ⟨b.val - i.val, by omega⟩)
              (c₂.pairwise_disjoint _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
          · next hb2 =>
            exact disjointBox_rescale_left (c₁.boxes i) (c₂.boxes ⟨a.val - i.val, by omega⟩)
              (c₁.boxes ⟨b.val - m + 1, by have := b.isLt; have := i.isLt; omega⟩)
              (c₁.pairwise_disjoint i _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
      · next ha2 =>
        split
        · next hb1 =>
          exact c₁.pairwise_disjoint ⟨a.val - m + 1, by have := a.isLt; have := i.isLt; omega⟩
            ⟨b.val, by have := i.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        · next hb1 =>
          split
          · next hb2 =>
            exact disjointBox_rescale_right
              (c₁.boxes ⟨a.val - m + 1, by have := a.isLt; have := i.isLt; omega⟩)
              (c₁.boxes i) (c₂.boxes ⟨b.val - i.val, by omega⟩)
              (c₁.pairwise_disjoint _ i (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
          · next hb2 =>
            exact c₁.pairwise_disjoint
              ⟨a.val - m + 1, by have := a.isLt; have := i.isLt; omega⟩
              ⟨b.val - m + 1, by have := b.isLt; have := i.isLt; omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
  refine ⟨⟨f, hdisj⟩, ?_, ?_⟩
  · intro j
    dsimp only [f]
    have h1 : ¬ (i.val + j.val < i.val) := by omega
    have h2 : i.val + j.val < i.val + m := by have := j.isLt; omega
    rw [dif_neg h1, dif_pos h2]
    have hsub : (⟨i.val + j.val - i.val, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
    rw [hsub]
  · intro j hj
    dsimp only [f]
    rw [dif_pos hj]

private theorem part3_unit (n : Nat) (c : LittleCubes n 1) :
    rescaleBox ((cubesUnit n).boxes ⟨0, by omega⟩) (c.boxes ⟨0, by omega⟩) =
      c.boxes ⟨0, by omega⟩ := by
  cases h : c.boxes ⟨0, by omega⟩ with
  | mk lo hi _ _ _ =>
    dsimp only [rescaleBox, cubesUnit]
    have h1 : (1 : Rat) - 0 = 1 := by rw [Rat.sub_eq_add_neg, show -(0 : Rat) = 0 from by decide, Rat.add_zero]
    congr
    · funext d
      rw [h1, Rat.one_mul, Rat.zero_add]
    · funext d
      rw [h1, Rat.one_mul, Rat.zero_add]

private theorem nat_cast_rat_nonneg (m : Nat) : (0 : Rat) ≤ (m : Rat) := by
  induction m with
  | zero => exact Rat.le_refl
  | succ m ih =>
    have h01 : (0 : Rat) ≤ 1 := by decide
    have hstep : (0 : Rat) + 0 ≤ (m : Rat) + 1 := rat_add_le_add ih h01
    rw [Rat.add_zero] at hstep
    rw [Rat.natCast_add]
    exact hstep

private theorem nat_cast_rat_pos (m : Nat) : (0 : Rat) < ((m + 1 : Nat) : Rat) := by
  have h1 : (0 : Rat) < 1 := by decide
  have hstep : (0 : Rat) + 0 < (m : Rat) + 1 :=
    rat_add_lt_add_of_le_of_lt (nat_cast_rat_nonneg m) h1
  rw [Rat.add_zero] at hstep
  rw [Rat.natCast_add]
  exact hstep

private theorem nat_cast_rat_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    have h1 : (0 : Rat) ≤ 1 := by decide
    have hs := rat_add_le_add ih h1
    rw [Rat.add_zero] at hs
    change (a : Rat) ≤ ((m + 1 : Nat) : Rat)
    rw [Rat.natCast_add]
    exact hs

private theorem nat_cast_rat_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  have hle : (a + 1 : Nat) ≤ b := h
  have h1 : (0 : Rat) < 1 := by decide
  have hlt : (a : Rat) < ((a + 1 : Nat) : Rat) := by
    have hs := rat_add_lt_add_of_le_of_lt (Rat.le_refl (a := (a : Rat))) h1
    rw [Rat.add_zero] at hs
    rw [Rat.natCast_add]
    exact hs
  exact rat_lt_of_lt_of_le hlt (nat_cast_rat_le hle)

private theorem part3_realize_and_isotopy (k : Nat) (σ : Perm k) :
    (∃ c : LittleCubes 1 k, RealizesOrder c σ) ∧
    (∀ (c₁ c₂ : LittleCubes 1 k), RealizesOrder c₁ σ → RealizesOrder c₂ σ →
      ∀ (t : Rat), 0 ≤ t → t ≤ 1 →
        ∃ c_t : LittleCubes 1 k,
          RealizesOrder c_t σ ∧
          ∀ (j : Fin k),
            (c_t.boxes j).lo ⟨0, by omega⟩ =
              (1 - t) * (c₁.boxes j).lo ⟨0, by omega⟩ + t * (c₂.boxes j).lo ⟨0, by omega⟩ ∧
            (c_t.boxes j).hi ⟨0, by omega⟩ =
              (1 - t) * (c₁.boxes j).hi ⟨0, by omega⟩ + t * (c₂.boxes j).hi ⟨0, by omega⟩) := by
  constructor
  · let D : Rat := ((k + 1 : Nat) : Rat)
    have hDpos : (0 : Rat) < D := nat_cast_rat_pos k
    have hDinv_pos : (0 : Rat) < D⁻¹ := Rat.inv_pos.mpr hDpos
    have hDinv_nonneg : (0 : Rat) ≤ D⁻¹ := Rat.le_of_lt hDinv_pos
    have hDne : D ≠ 0 := fun h => by
      rw [h] at hDpos
      exact absurd hDpos (by decide)
    let boxOf (j : Fin k) : Box 1 :=
      { lo := fun _ => ((σ.invFun j).val : Rat) * D⁻¹
        hi := fun _ => (((σ.invFun j).val + 1 : Nat) : Rat) * D⁻¹
        lo_nonneg := fun _ => Rat.mul_nonneg (nat_cast_rat_nonneg _) hDinv_nonneg
        lo_lt_hi := fun _ =>
          Rat.mul_lt_mul_of_pos_right (nat_cast_rat_lt (Nat.lt_succ_self _)) hDinv_pos
        hi_le_one := fun _ => by
          have hle : (σ.invFun j).val + 1 ≤ k + 1 := by
            have := (σ.invFun j).isLt; omega
          have hm := Rat.mul_le_mul_of_nonneg_right (nat_cast_rat_le hle) hDinv_nonneg
          rw [Rat.mul_inv_cancel D hDne] at hm
          exact hm }
    have hord : ∀ i j : Fin k, i.val < j.val →
        (boxOf (σ.toFun i)).hi ⟨0, by omega⟩ ≤ (boxOf (σ.toFun j)).lo ⟨0, by omega⟩ := by
      intro i j hij
      dsimp only [boxOf]
      rw [σ.left_inv, σ.left_inv]
      have hle : i.val + 1 ≤ j.val := hij
      exact Rat.mul_le_mul_of_nonneg_right (nat_cast_rat_le hle) hDinv_nonneg
    have hdisj : ∀ a b : Fin k, a ≠ b → DisjointBox 1 (boxOf a) (boxOf b) := by
      intro a b hab
      have hinv : (σ.invFun a).val ≠ (σ.invFun b).val := fun h => hab (by
        have h1 : σ.invFun a = σ.invFun b := Fin.ext h
        have h2 := congrArg σ.toFun h1
        rw [σ.right_inv, σ.right_inv] at h2
        exact h2)
      by_cases hlt : (σ.invFun a).val < (σ.invFun b).val
      · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
        have h := hord (σ.invFun a) (σ.invFun b) hlt
        rw [σ.right_inv, σ.right_inv] at h
        exact h
      · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
        have hgt : (σ.invFun b).val < (σ.invFun a).val := by omega
        have h := hord (σ.invFun b) (σ.invFun a) hgt
        rw [σ.right_inv, σ.right_inv] at h
        exact h
    exact ⟨⟨boxOf, hdisj⟩, hord⟩
  · intro c₁ c₂ h₁ h₂ t ht0 ht1
    have h1mt : (0 : Rat) ≤ 1 - t := (Rat.le_iff_sub_nonneg _ _).mp ht1
    let boxOf (j : Fin k) : Box 1 :=
      { lo := fun _ => (1 - t) * (c₁.boxes j).lo ⟨0, by omega⟩ + t * (c₂.boxes j).lo ⟨0, by omega⟩
        hi := fun _ => (1 - t) * (c₁.boxes j).hi ⟨0, by omega⟩ + t * (c₂.boxes j).hi ⟨0, by omega⟩
        lo_nonneg := fun _ =>
          Rat.add_nonneg (Rat.mul_nonneg h1mt ((c₁.boxes j).lo_nonneg _))
            (Rat.mul_nonneg ht0 ((c₂.boxes j).lo_nonneg _))
        lo_lt_hi := fun _ => by
          by_cases ht : t = 0
          · subst ht
            have h10 : (1 : Rat) - 0 = 1 := by rw [Rat.sub_eq_add_neg, show -(0 : Rat) = 0 from by decide, Rat.add_zero]
            rw [h10, Rat.one_mul, Rat.one_mul, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
            exact (c₁.boxes j).lo_lt_hi _
          · have htpos : (0 : Rat) < t := by
              cases Rat.le_iff_lt_or_eq.mp ht0 with
              | inl h => exact h
              | inr h => exact absurd h.symm ht
            exact rat_add_lt_add_of_le_of_lt
              (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt ((c₁.boxes j).lo_lt_hi _)) h1mt)
              (Rat.mul_lt_mul_of_pos_left ((c₂.boxes j).lo_lt_hi _) htpos)
        hi_le_one := fun _ => by
          have ha : (1 - t) * (c₁.boxes j).hi ⟨0, by omega⟩ ≤ (1 - t) * 1 :=
            Rat.mul_le_mul_of_nonneg_left ((c₁.boxes j).hi_le_one _) h1mt
          have hb : t * (c₂.boxes j).hi ⟨0, by omega⟩ ≤ t * 1 :=
            Rat.mul_le_mul_of_nonneg_left ((c₂.boxes j).hi_le_one _) ht0
          rw [Rat.mul_one] at ha hb
          have hs := rat_add_le_add ha hb
          rw [Rat.sub_add_cancel] at hs
          exact hs }
    have hord : ∀ i j : Fin k, i.val < j.val →
        (boxOf (σ.toFun i)).hi ⟨0, by omega⟩ ≤ (boxOf (σ.toFun j)).lo ⟨0, by omega⟩ := by
      intro i j hij
      exact rat_add_le_add
        (Rat.mul_le_mul_of_nonneg_left (h₁ i j hij) h1mt)
        (Rat.mul_le_mul_of_nonneg_left (h₂ i j hij) ht0)
    have hdisj : ∀ a b : Fin k, a ≠ b → DisjointBox 1 (boxOf a) (boxOf b) := by
      intro a b hab
      have hinv : (σ.invFun a).val ≠ (σ.invFun b).val := fun h => hab (by
        have h1 : σ.invFun a = σ.invFun b := Fin.ext h
        have h2 := congrArg σ.toFun h1
        rw [σ.right_inv, σ.right_inv] at h2
        exact h2)
      by_cases hlt : (σ.invFun a).val < (σ.invFun b).val
      · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
        have h := hord (σ.invFun a) (σ.invFun b) hlt
        rw [σ.right_inv, σ.right_inv] at h
        exact h
      · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
        have hgt : (σ.invFun b).val < (σ.invFun a).val := by omega
        have h := hord (σ.invFun b) (σ.invFun a) hgt
        rw [σ.right_inv, σ.right_inv] at h
        exact h
    exact ⟨⟨boxOf, hdisj⟩, hord, fun _ => ⟨rfl, rfl⟩⟩

private theorem part3 :
    (∀ (n k m : Nat) (i : Fin k) (c₁ : LittleCubes n k) (c₂ : LittleCubes n m),
      ∃ (c : LittleCubes n (k + m - 1)),
        (∀ (j : Fin m),
          c.boxes ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ =
            rescaleBox (c₁.boxes i) (c₂.boxes j)) ∧
        (∀ (j : Fin k) (hj : j.val < i.val),
          c.boxes ⟨j.val, by have := i.isLt; omega⟩ = c₁.boxes j)) ∧
    (∀ (n : Nat) (c : LittleCubes n 1),
      rescaleBox ((cubesUnit n).boxes ⟨0, by omega⟩) (c.boxes ⟨0, by omega⟩) =
        c.boxes ⟨0, by omega⟩) ∧
    (∀ (n k : Nat) (c : LittleCubes n k),
      cubesPerm (permId k) c = c ∧
      (∀ (σ τ : Perm k), cubesPerm τ (cubesPerm σ c) = cubesPerm (permComp σ τ) c)) ∧
    (∀ (k : Nat) (σ : Perm k),
      (∃ c : LittleCubes 1 k, RealizesOrder c σ) ∧
      (∀ (c₁ c₂ : LittleCubes 1 k), RealizesOrder c₁ σ → RealizesOrder c₂ σ →
        ∀ (t : Rat), 0 ≤ t → t ≤ 1 →
          ∃ c_t : LittleCubes 1 k,
            RealizesOrder c_t σ ∧
            ∀ (j : Fin k),
              (c_t.boxes j).lo ⟨0, by omega⟩ =
                (1 - t) * (c₁.boxes j).lo ⟨0, by omega⟩ + t * (c₂.boxes j).lo ⟨0, by omega⟩ ∧
              (c_t.boxes j).hi ⟨0, by omega⟩ =
                (1 - t) * (c₁.boxes j).hi ⟨0, by omega⟩ + t * (c₂.boxes j).hi ⟨0, by omega⟩)) :=
  ⟨part3_comp,
   part3_unit,
   fun _ _ c => ⟨by cases c; rfl, fun _ _ => by cases c; rfl⟩,
   part3_realize_and_isotopy⟩

/-! ### 5. Part 4: Exact Degree/Homotopy Separation of `E_1^{dg}(2)`, `E_2^{dg}(2)`, `E_n^{dg}(2)` (`n ≥ 3`), and `E_∞^{dg}(2)` -/

private def swap2 : Perm 2 where
  toFun i := ⟨1 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨1 - i.val, by have := i.isLt; omega⟩
  left_inv i := Fin.ext (by dsimp only; have := i.isLt; omega)
  right_inv i := Fin.ext (by dsimp only; have := i.isLt; omega)

private theorem dgIso_left_inv_app (A : CRing) {T₁ T₂ : DgCat A}
    (F : DgFun A T₁ T₂) (G : DgFun A T₂ T₁) (hGF : dgFunComp A G F = dgFunId A T₁)
    {X Y : T₁.Obj} {k : Nat} (f : ((T₁.Hom X Y).deg k).Carrier) :
    (G.map.toFun k).toFun ((F.map.toFun k).toFun f) =
      Eq.mp (congrArg (fun fn => ((T₁.Hom (fn X) (fn Y)).deg k).Carrier)
        (congrArg DgFun.obj hGF.symm)) f := by
  have h : ∀ (H₁ H₂ : DgFun A T₁ T₁) (heq : H₁ = H₂),
      (H₁.map.toFun k).toFun f =
      Eq.mp (congrArg (fun fn => ((T₁.Hom (fn X) (fn Y)).deg k).Carrier)
        (congrArg DgFun.obj heq.symm)) ((H₂.map.toFun k).toFun f) := by
    intro H₁ H₂ heq; subst heq; rfl
  exact h (dgFunComp A G F) (dgFunId A T₁) hGF

private theorem part4 (A : CRing) (hnt : A.one ≠ A.zero) :
    (∃ (x y : (linDgCat A (discCat (Perm 2))).Obj),
      x ≠ y ∧
      ∀ (f : (((linDgCat A (discCat (Perm 2))).Hom x y).deg 0).Carrier),
        f = (((linDgCat A (discCat (Perm 2))).Hom x y).deg 0).zero) ∧
    (∃ (t tinv : (((linDgCat A BZCat).Hom () ()).deg 0).Carrier),
      (((linDgCat A BZCat).comp.toFun 0 0).toFun t tinv = (linDgCat A BZCat).id ()) ∧
      (((linDgCat A BZCat).comp.toFun 0 0).toFun tinv t = (linDgCat A BZCat).id ()) ∧
      (∀ a : A.Carrier, t ≠ (((linDgCat A BZCat).Hom () ()).deg 0).smul a ((linDgCat A BZCat).id ())) ∧
      ¬ DgIso A (linDgCat A BZCat) (dgUnit A)) ∧
    (∀ (n : Nat) (hn : 3 ≤ n),
      (∃ (u : (((loopSphereDgCat A (n - 2) (by omega)).Hom () ()).deg (n - 2)).Carrier),
        u ≠ (((loopSphereDgCat A (n - 2) (by omega)).Hom () ()).deg (n - 2)).zero) ∧
      ¬ DgIso A (loopSphereDgCat A (n - 2) (by omega)) (linDgCat A BZCat) ∧
      ¬ DgIso A (loopSphereDgCat A (n - 2) (by omega)) (dgUnit A)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨permId 2, swap2, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun p => (p.toFun ⟨0, by omega⟩).val) h
      dsimp only [permId, swap2] at h0
      omega
    · intro f
      revert f; refine Quot.ind fun l => ?_
      cases l with
      | nil => rfl
      | cons p _ =>
        have h0 := congrArg (fun q => (q.toFun ⟨0, by omega⟩).val) p.2.down
        dsimp only [permId, swap2] at h0
        omega
  · let t : (((linDgCat A BZCat).Hom () ()).deg 0).Carrier := freeBasis A (1 : Int)
    let tinv : (((linDgCat A BZCat).Hom () ()).deg 0).Carrier := freeBasis A (-1 : Int)
    have hnotspan : ∀ a : A.Carrier,
        t ≠ (((linDgCat A BZCat).Hom () ()).deg 0).smul a ((linDgCat A BZCat).id ()) := by
      intro a heq
      let eval1 : ALin A (freeMod A Int) (selfMod A) :=
        freeLift A (fun z : Int => if z = 1 then A.one else A.zero)
      have h1 := congrArg eval1.toFun heq
      dsimp only [t, linDgCat, chDeg0, BZCat] at h1
      rw [eval1.map_smul, freeLift_basis, freeLift_basis] at h1
      have h1eq : ((1 : Int) = 1) := rfl
      have h0ne : ¬ ((0 : Int) = 1) := by decide
      change (if (1 : Int) = 1 then A.one else A.zero) = A.mul a (if (0 : Int) = 1 then A.one else A.zero) at h1
      rw [if_pos h1eq, if_neg h0ne, ring_mul_zero] at h1
      exact hnt h1
    refine ⟨t, tinv, ?_, ?_, hnotspan, ?_⟩
    · exact (linDgCat_comp_basis A BZCat (1 : Int) (-1 : Int)).trans rfl
    · exact (linDgCat_comp_basis A BZCat (-1 : Int) (1 : Int)).trans rfl
    · rintro ⟨F, G, hGF, _⟩
      let a : A.Carrier := (F.map.toFun 0).toFun t
      have ha : (F.map.toFun 0).toFun t =
          (((dgUnit A).Hom (F.obj ()) (F.obj ())).deg 0).smul a
            ((F.map.toFun 0).toFun ((linDgCat A BZCat).id ())) := by
        have hfid := F.map_id (() : (linDgCat A BZCat).Obj)
        rw [hfid]
        dsimp only [a, dgUnit, chDeg0, selfMod]
        rw [A.mul_comm, A.one_mul]
      have happ := congrArg (G.map.toFun 0).toFun ha
      rw [(G.map.toFun 0).map_smul] at happ
      have hcast_eq : ∀ (x : (((linDgCat A BZCat).Hom () ()).deg 0).Carrier),
          (G.map.toFun 0).toFun ((F.map.toFun 0).toFun x) = x := by
        intro x
        have hx := dgIso_left_inv_app A F G hGF x
        have hu : ∀ (fn : Unit → Unit) (hfn : (dgFunId A (linDgCat A BZCat)).obj = fn),
            Eq.mp (congrArg (fun g => (((linDgCat A BZCat).Hom (g ()) (g ())).deg 0).Carrier) hfn) x = x := by
          intro fn hfn; subst hfn; rfl
        exact hx.trans (hu _ (congrArg DgFun.obj hGF.symm))
      rw [hcast_eq t, hcast_eq ((linDgCat A BZCat).id ())] at happ
      exact hnotspan a happ
  · intro n hn
    let u : (((loopSphereDgCat A (n - 2) (by omega)).Hom () ()).deg (n - 2)).Carrier :=
      ⟨A.one, Or.inl (Nat.mod_self (n - 2))⟩
    have hu_ne : u ≠ (((loopSphereDgCat A (n - 2) (by omega)).Hom () ()).deg (n - 2)).zero := by
      intro h
      exact hnt (congrArg Subtype.val h)
    have hno_deg0 : ∀ (D : DgCat A),
        (∀ (X Y : D.Obj), ((D.Hom X Y).deg (n - 2)).Carrier = Unit) →
        ¬ DgIso A (loopSphereDgCat A (n - 2) (by omega)) D := by
      rintro D hD ⟨F, G, hGF, _⟩
      have hsub : (F.map.toFun (n - 2)).toFun u =
          (F.map.toFun (n - 2)).toFun
            (((loopSphereDgCat A (n - 2) (by omega)).Hom () ()).deg (n - 2)).zero := by
        have hU := hD (F.obj ()) (F.obj ())
        have heq : ∀ (α : Type) (h : α = Unit) (a b : α), a = b := by
          intro α h a b; subst h; cases a; cases b; rfl
        exact heq _ hU _ _
      have happ := congrArg (G.map.toFun (n - 2)).toFun hsub
      have hcast_eq : ∀ (x : (((loopSphereDgCat A (n - 2) (by omega)).Hom () ()).deg (n - 2)).Carrier),
          (G.map.toFun (n - 2)).toFun ((F.map.toFun (n - 2)).toFun x) = x := by
        intro x
        have hx := dgIso_left_inv_app A F G hGF x
        have hu : ∀ (fn : Unit → Unit) (hfn : (dgFunId A (loopSphereDgCat A (n - 2) (by omega))).obj = fn),
            Eq.mp (congrArg (fun g =>
              (((loopSphereDgCat A (n - 2) (by omega)).Hom (g ()) (g ())).deg (n - 2)).Carrier) hfn) x = x := by
          intro fn hfn; subst hfn; rfl
        exact hx.trans (hu _ (congrArg DgFun.obj hGF.symm))
      rw [hcast_eq u, hcast_eq _] at happ
      exact hu_ne happ
    have hsucc : ∃ m, n - 2 = m + 1 := ⟨n - 3, by omega⟩
    refine ⟨⟨u, hu_ne⟩, ?_, ?_⟩
    · apply hno_deg0
      intro _ _
      rcases hsucc with ⟨m, hm⟩
      rw [hm]
      rfl
    · apply hno_deg0
      intro _ _
      rcases hsucc with ⟨m, hm⟩
      rw [hm]
      rfl

/-! ### 6. Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_402048.main :=
  ⟨part1, part2, part3, part4⟩
