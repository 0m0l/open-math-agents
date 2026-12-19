import OMAStatements.S_mo_298614

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Opposite
open scoped MonObj MonoidalCategory
open OMA.S_mo_298614

namespace OMA_Helpers

noncomputable section

universe u

structure Plane (A : Type u) where
  x : A
  y : A

private theorem Plane.ext {A : Type*} {a b : Plane A} (hx : a.x = b.x) (hy : a.y = b.y) :
    a = b := by
  cases a
  cases b
  simp_all

private theorem two_zero (A : Type*) [CommRing A] [Fact ((2 : A) = 0)] :
    (2 : A) = 0 := Fact.out

-- This cocycle gives the commutative group law on the affine plane.
private def cocycle {A : Type*} [CommRing A] (x y : A) : A := x * y + (x * y)^2

private theorem cocycle_add {A : Type*} [CommRing A] [Fact ((2 : A) = 0)] (a b c : A) :
    cocycle (a+b) c = cocycle a c + cocycle b c := by
  unfold cocycle
  rw [add_mul, add_sq, two_zero A]
  ring

private theorem cocycle_comm {A : Type*} [CommRing A] (a b : A) : cocycle a b = cocycle b a := by
  rw [cocycle, cocycle, mul_comm a b]

private instance planeZero {A : Type*} [CommRing A] : Zero (Plane A) := ⟨⟨0, 0⟩⟩
private instance planeAdd {A : Type*} [CommRing A] : Add (Plane A) :=
  ⟨fun a b => ⟨a.x+b.x, a.y+b.y+cocycle a.x b.x⟩⟩
private instance planeNeg {A : Type*} [CommRing A] : Neg (Plane A) :=
  ⟨fun a => ⟨a.x, -(a.y+cocycle a.x a.x)⟩⟩

instance planeGroup {A : Type*} [CommRing A] [Fact ((2 : A) = 0)] :
    AddCommGroup (Plane A) where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  sub a b := a + -b
  sub_eq_add_neg := by intros; rfl
  nsmul := nsmulRec
  nsmul_zero := by intro; rfl
  nsmul_succ := by intros; rfl
  zsmul := zsmulRec
  zsmul_zero' := by intro; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  add_assoc a b c := by
    apply Plane.ext
    · exact add_assoc _ _ _
    · change (a.y+b.y+cocycle a.x b.x)+c.y+cocycle (a.x+b.x) c.x =
        a.y+(b.y+c.y+cocycle b.x c.x)+cocycle a.x (b.x+c.x)
      rw [cocycle_add, cocycle_comm a.x (b.x+c.x), cocycle_add, cocycle_comm b.x a.x, cocycle_comm c.x a.x]
      ring
  zero_add a := by
    cases a with
    | mk x y =>
      change Plane.mk (0 + x) (0 + y + cocycle 0 x) = _
      simp [cocycle]
  add_zero a := by
    cases a with
    | mk x y =>
      change Plane.mk (x + 0) (y + 0 + cocycle x 0) = _
      simp [cocycle]
  neg_add_cancel a := by
    apply Plane.ext
    · change a.x + a.x = 0
      rw [← two_mul, two_zero A, zero_mul]
    · change -(a.y+cocycle a.x a.x)+a.y+cocycle a.x a.x = 0
      abel
  add_comm a b := by
    apply Plane.ext
    · exact add_comm _ _
    · change a.y + b.y + cocycle a.x b.x = b.y + a.y + cocycle b.x a.x
      rw [add_comm a.y b.y, cocycle_comm a.x b.x]

@[simp] theorem plane_zero_x {A : Type*} [CommRing A] [Fact ((2 : A) = 0)] :
    (0 : Plane A).x = 0 := rfl
@[simp] theorem plane_zero_y {A : Type*} [CommRing A] [Fact ((2 : A) = 0)] :
    (0 : Plane A).y = 0 := rfl
@[simp] theorem plane_add_x {A : Type*} [CommRing A] [Fact ((2 : A) = 0)] (a b : Plane A) :
    (a+b).x = a.x+b.x := rfl
@[simp] theorem plane_add_y {A : Type*} [CommRing A] [Fact ((2 : A) = 0)] (a b : Plane A) :
    (a+b).y = a.y+b.y+cocycle a.x b.x := rfl

private def planeMap {A B : Type u} [CommRing A] [CommRing B]
    [Fact ((2 : A) = 0)] [Fact ((2 : B) = 0)] (f : A →+* B) :
    Plane A →+ Plane B where
  toFun a := ⟨f a.x, f a.y⟩
  map_zero' := by apply Plane.ext <;> simp
  map_add' a b := by apply Plane.ext <;> simp [cocycle]

variable {K : Type u} [Field K] [CharP K 2]

private abbrev Base (K : Type u) [Field K] := Over (Spec (.of K))

private def scalars (T : Base K) : K →+* Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop).hom

local instance fieldTwo : Fact ((2 : K) = 0) := ⟨CharP.cast_eq_zero K 2⟩

local instance sectionsTwo (T : Base K) : Fact ((2 : Γ(T.left, ⊤)) = 0) :=
  ⟨by simpa only [map_ofNat, map_zero] using congrArg (scalars T) (two_zero K)⟩

private def points (K : Type u) [Field K] [CharP K 2] : (Base K)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := CommGrpCat.of (Multiplicative (Plane Γ(T.unop.left, ⊤)))
  map f := CommGrpCat.ofHom (planeMap f.unop.left.appTop.hom).toMultiplicative
  map_id T := by
    ext1
    apply MonoidHom.ext
    intro a
    apply Plane.ext <;> rfl
  map_comp f g := by
    ext1
    apply MonoidHom.ext
    intro a
    apply Plane.ext <;> rfl

private abbrev Indices := ULift.{u} (Fin 2)

private def aff (K : Type u) [Field K] : Base K :=
  (𝔸(Indices.{u}; Spec (.of K))).asOver _

private def vectorEquiv (A : Type u) : (Indices.{u} → A) ≃ Plane A where
  toFun v := ⟨v ⟨0⟩, v ⟨1⟩⟩
  invFun a i := (![a.x, a.y] : Fin 2 → A) i.down
  left_inv v := by
    funext ⟨i⟩
    fin_cases i <;> rfl
  right_inv a := by cases a; rfl

private def overVector (T : Base K) : (T ⟶ aff K) ≃ (Indices.{u} → Γ(T.left, ⊤)) := by
  letI : T.left.Over (Spec (.of K)) := ⟨T.hom⟩
  let e : (T ⟶ aff K) ≃ { f : T.left ⟶ (aff K).left // f.IsOver (Spec (.of K)) } :=
    { toFun := fun f => ⟨f.left, ⟨Over.w f⟩⟩
      invFun := fun f => Over.homMk f.val (f.property.1)
      left_inv := fun f => by ext; rfl
      right_inv := fun f => rfl }
  exact e.trans (AffineSpace.homOverEquiv _)

private def pointsRepresentable (K : Type u) [Field K] [CharP K 2] :
    (points K ⋙ forget CommGrpCat).RepresentableBy (aff K) where
  homEquiv {T} := (overVector T).trans (vectorEquiv _)
  homEquiv_comp f g := by
    apply Plane.ext <;> rfl

private def group (K : Type u) [Field K] [CharP K 2] : CommGrp (Base K) := by
  letI := CommGrpObj.ofRepresentableBy (aff K) (points K) (pointsRepresentable K)
  exact CommGrp.mk (aff K)

private abbrev pointIso (T : Base K) :
    (yonedaGrpObj (group K).X).obj (op T) ≅
      ((points K ⋙ forget₂ CommGrpCat GrpCat).obj (op T)) :=
  (yonedaGrpObjIsoOfRepresentableBy (aff K)
    (points K ⋙ forget₂ CommGrpCat GrpCat) (pointsRepresentable K)).app (op T)

local instance homGroup (T : Base K) : Group (T ⟶ (group K).X) :=
  inferInstanceAs (Group ((yonedaGrpObj (group K).X).obj (op T)))

private def coords {T : Base K} :
    Additive (T ⟶ (group K).X) ≃+ Plane Γ(T.left, ⊤) :=
  { toEquiv := (pointsRepresentable K).homEquiv
    map_add' := fun a b => (pointIso T).hom.hom.map_mul a b }

private theorem coords_comp {T U : Base K} (f : T ⟶ U) (g : U ⟶ (group K).X) :
    coords (Additive.ofMul (f ≫ g)) =
      planeMap f.left.appTop.hom (coords (Additive.ofMul g)) :=
  (pointsRepresentable K).homEquiv_comp f g

private abbrev obj (K : Type u) [Field K] [CharP K 2] := (group K).X

omit [CharP K 2] in
private theorem scalars_comp {T U : Base K} (f : T ⟶ U) (c : K) :
    f.left.appTop (scalars U c) = scalars T c := by
  have he := congrArg Scheme.Hom.appTop (Over.w f)
  rw [Scheme.Hom.comp_appTop] at he
  exact congrArg (fun m : Γ(Spec (.of K), ⊤) ⟶ Γ(T.left, ⊤) =>
    m ((Scheme.ΓSpecIso (.of K)).inv c)) he

private def shearHom (c : K) : obj K ⟶ obj K :=
  Additive.toMul (coords.symm ⟨0, scalars (obj K) c * (coords (Additive.ofMul (𝟙 (obj K)))).x⟩)

private theorem shear_coords {T : Base K} (f : T ⟶ obj K) (c : K) :
    coords (Additive.ofMul (f ≫ shearHom c)) =
      ⟨0, scalars T c * (coords (Additive.ofMul f)).x⟩ := by
  have he := coords_comp f (𝟙 (obj K))
  rw [Category.comp_id] at he
  rw [coords_comp]
  change planeMap f.left.appTop.hom (coords (coords.symm _)) = _
  rw [AddEquiv.apply_symm_apply]
  apply Plane.ext
  · exact map_zero f.left.appTop.hom
  · change f.left.appTop.hom (scalars (obj K) c * (coords (Additive.ofMul (𝟙 (obj K)))).x) = _
    rw [map_mul, scalars_comp, he]
    rfl

private theorem one_eq_unit : (1 : (𝟙_ (Base K)) ⟶ obj K) = η[obj K] := by
  rw [CategoryTheory.Hom.one_def]
  have he : toUnit (𝟙_ (Base K)) = 𝟙 _ := toUnit_unique _ _
  rw [he, Category.id_comp]

private theorem mul_eq_prod : (fst (obj K) (obj K) * snd (obj K) (obj K)) = μ[obj K] := by
  rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]

private theorem shear_isMonHom (c : K) : IsMonHom (shearHom c) where
  one_hom := by
    have h := shear_coords (1 : (𝟙_ (Base K)) ⟶ obj K) c
    change coords (Additive.ofMul (_ ≫ _)) =
      Plane.mk 0 (scalars (𝟙_ (Base K)) c * (coords 0).x) at h
    rw [map_zero] at h
    simp only [plane_zero_x, mul_zero] at h
    rw [← one_eq_unit]
    apply (coords (K := K)).injective
    change coords (Additive.ofMul (_ ≫ _)) = coords 0
    rw [map_zero]
    exact h
  mul_hom := by
    let B := obj K
    have hh : (shearHom c ⊗ₘ shearHom c) ≫ μ[B] =
        (fst B B ≫ shearHom c) * (snd B B ≫ shearHom c) := by
      rw [← mul_eq_prod, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
    apply (coords (K := K)).injective
    change coords (Additive.ofMul (μ[B] ≫ shearHom c)) =
      coords (Additive.ofMul ((shearHom c ⊗ₘ shearHom c) ≫ μ[B]))
    rw [hh, ← mul_eq_prod, shear_coords]
    change Plane.mk 0 (scalars _ c * (coords (Additive.ofMul (fst B B) + Additive.ofMul (snd B B))).x) =
      coords (Additive.ofMul (fst B B ≫ shearHom c) + Additive.ofMul (snd B B ≫ shearHom c))
    simp only [map_add, plane_add_x, shear_coords]
    apply Plane.ext
    · exact (zero_add _).symm
    · change _ = _ + cocycle (0 : Γ((B ⊗ B).left, ⊤)) 0
      simp [cocycle, mul_add]

private def shear (c : K) : EndAdd (group K) :=
  letI := shear_isMonHom c
  Additive.ofMul (Grp.ofHom (shearHom c))

private abbrev basePt (K : Type u) [Field K] : Base K :=
  Over.mk (𝟙 (Spec (.of K)))

local instance specSectionsTwo : Fact ((2 : Γ(Spec (.of K), ⊤)) = 0) :=
  sectionsTwo (basePt K)

private def fieldCoords :
    Additive (basePt K ⟶ obj K) ≃+ Plane K :=
  coords.trans
    { toFun := planeMap (Scheme.ΓSpecIso (.of K)).hom.hom
      invFun := planeMap (Scheme.ΓSpecIso (.of K)).inv.hom
      left_inv := by
        intro a
        apply Plane.ext <;> simp [planeMap]
      right_inv := by
        intro a
        apply Plane.ext <;> simp [planeMap]
      map_add' := (planeMap (Scheme.ΓSpecIso (.of K)).hom.hom).map_add }

private abbrev EndRing (K : Type u) [Field K] [CharP K 2] := EndAdd (group K)

private def act (f : EndRing K) (q : Plane K) : Plane K :=
  fieldCoords (Additive.ofMul (Additive.toMul (fieldCoords.symm q) ≫ (Additive.toMul f).hom.hom))

private theorem act_add_point (f : EndRing K) (q r : Plane K) :
    act f (q+r) = act f q + act f r := by
  unfold act
  rw [map_add fieldCoords.symm, ← map_add fieldCoords]
  congr 1
  apply Additive.toMul.injective
  exact MonObj.mul_comp (Additive.toMul (fieldCoords.symm q))
    (Additive.toMul (fieldCoords.symm r)) (Additive.toMul f).hom.hom

private theorem act_zero_point (f : EndRing K) : act f 0 = 0 := by
  unfold act
  rw [map_zero, ← map_zero fieldCoords]
  congr 1
  apply Additive.toMul.injective
  exact MonObj.one_comp (X := basePt K) (Additive.toMul f).hom.hom

private theorem act_add (f g : EndRing K) (q : Plane K) :
    act (f+g) q = act f q + act g q := by
  unfold act
  rw [← map_add]
  congr 1
  apply Additive.toMul.injective
  exact MonObj.comp_mul (Additive.toMul (fieldCoords.symm q))
    (Additive.toMul f).hom.hom (Additive.toMul g).hom.hom

private theorem act_zero (q : Plane K) : act (0 : EndRing K) q = 0 := by
  unfold act
  rw [← map_zero fieldCoords]
  congr 1
  apply Additive.toMul.injective
  exact MonObj.comp_one (M := obj K) (Additive.toMul (fieldCoords.symm q))

private theorem act_mul (f g : EndRing K) (q : Plane K) :
    act (f*g) q = act f (act g q) := by
  unfold act
  rw [AddEquiv.symm_apply_apply]
  change fieldCoords (Additive.ofMul (_ ≫ _ ≫ _)) =
      fieldCoords (Additive.ofMul ((_ ≫ _) ≫ _))
  rw [Category.assoc]

private theorem act_shear (c : K) (q : Plane K) :
    act (shear c) q = ⟨0, c*q.x⟩ := by
  unfold act
  change planeMap (Scheme.ΓSpecIso (.of K)).hom.hom
      (coords (Additive.ofMul (Additive.toMul (fieldCoords.symm q) ≫ shearHom c))) = _
  rw [shear_coords]
  have he := fieldCoords.apply_symm_apply q
  change planeMap (Scheme.ΓSpecIso (.of K)).hom.hom (coords (fieldCoords.symm q)) = q at he
  have hscalar : (Scheme.ΓSpecIso (.of K)).hom (scalars (basePt K) c) = c := by
    change (Scheme.ΓSpecIso (.of K)).hom
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (𝟙 (Spec (.of K)) : Spec (.of K) ⟶ Spec (.of K)).appTop) c) = c
    simp
  apply Plane.ext
  · exact map_zero (Scheme.ΓSpecIso (.of K)).hom.hom
  · change (Scheme.ΓSpecIso (.of K)).hom.hom
      (scalars (basePt K) c * (coords (fieldCoords.symm q)).x) = c * q.x
    rw [map_mul]
    exact congrArg₂ (· * ·) hscalar (congrArg Plane.x he)

private def torsionPoint : Plane K := ⟨1, 0⟩

private theorem double_plane (q : Plane K) : q+q = ⟨0, cocycle q.x q.x⟩ := by
  apply Plane.ext
  · rw [plane_add_x, ← two_mul, two_zero K, zero_mul]
  · rw [plane_add_y, ← two_mul, two_zero K, zero_mul, zero_add]

private theorem torsionPoint_double : (torsionPoint : Plane K) + torsionPoint = 0 := by
  rw [double_plane]
  apply Plane.ext
  · rfl
  · change cocycle (1 : K) 1 = 0
    rw [cocycle, mul_one, one_pow, one_add_one_eq_two, two_zero K]

private theorem torsion_x {q : Plane K} (h : q+q = 0) : q.x = 0 ∨ q.x = 1 := by
  have he := congrArg Plane.y ((double_plane q).symm.trans h)
  change cocycle q.x q.x = 0 at he
  have hp : (q.x * (q.x + 1))^2 = 0 := by
    unfold cocycle at he
    linear_combination he + q.x^3 * two_zero K
  have hz : q.x * (q.x + 1) = 0 := by
    by_contra hn
    exact pow_ne_zero 2 hn hp
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl h0
  · right
    calc
      q.x = (q.x + 1) + 1 := by rw [add_assoc, one_add_one_eq_two, two_zero K, add_zero]
      _ = 1 := by rw [h1, zero_add]

private theorem vertical_double [IsAlgClosed K] (y : K) :
    ∃ q : Plane K, q+q = ⟨0,y⟩ := by
  open Polynomial in
  let f : K[X] := X^4 + (X^2 - C y)
  have hd : (Polynomial.X^2 - Polynomial.C y : Polynomial K).degree < (4 : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (Polynomial.degree_X_pow_le _) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  have hnd : f.degree = 4 := by
    unfold f
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · simp
    · simpa using hd
  have hne : f.degree ≠ 0 := by rw [hnd]; norm_num
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hne
  refine ⟨⟨x,0⟩, ?_⟩
  rw [double_plane]
  apply Plane.ext
  · rfl
  · change cocycle x x = y
    have he : x^4 + (x^2 - y) = 0 := by
      simpa [f, Polynomial.IsRoot.def] using hx
    unfold cocycle
    linear_combination he

-- Modulo doubled points, the points killed by doubling have two classes.
private theorem act_torsion_cases [IsAlgClosed K] (f : EndRing K) (q : Plane K)
    (hf : ∀ r : Plane K, act f (r+r) = 0) (hq : q+q = 0) :
    act f q = 0 ∨ act f q = act f torsionPoint := by
  obtain ⟨r, hr⟩ := vertical_double q.y
  rcases torsion_x hq with h | h
  · left
    have he : q = r+r := hr.trans (Plane.ext h.symm rfl) |>.symm
    rw [he, hf]
  · right
    have he : q = torsionPoint + (r+r) := by
      rw [hr]
      apply Plane.ext
      · change q.x = 1+0
        simpa using h
      · change q.y = 0 + q.y + cocycle (1 : K) 0
        simp [cocycle]
    rw [he, act_add_point, hf, add_zero]

local instance primeAlgebra : Algebra (ZMod 2) K := ZMod.algebra K 2

private def evalCondition (W : Submodule (ZMod 2) K) (f : EndRing K) : Prop :=
  (∀ q : Plane K, act f (q+q) = 0) ∧ (act f torsionPoint).x = 0 ∧ (act f torsionPoint).y ∈ W

private def evalIdeal [IsAlgClosed K] (W : Submodule (ZMod 2) K) : Ideal (EndRing K)ᵐᵒᵖ where
  carrier := {f | evalCondition W f.unop}
  zero_mem' := by
    change evalCondition W 0
    simp [evalCondition, act_zero]
  add_mem' {f g} hf hg := by
    change evalCondition W f.unop at hf
    change evalCondition W g.unop at hg
    change evalCondition W (f.unop+g.unop)
    unfold evalCondition at hf hg ⊢
    refine ⟨fun q => by rw [act_add, hf.1, hg.1, add_zero], ?_, ?_⟩
    · rw [act_add, plane_add_x, hf.2.1, hg.2.1, add_zero]
    · rw [act_add, plane_add_y, hf.2.1, hg.2.1]
      simpa [cocycle] using W.add_mem hf.2.2 hg.2.2
  smul_mem' g f hf := by
    change evalCondition W f.unop at hf
    change evalCondition W (f.unop*g.unop)
    unfold evalCondition at hf ⊢
    refine ⟨fun q => by rw [act_mul, act_add_point, hf.1], ?_⟩
    have h : act g.unop (torsionPoint : Plane K) + act g.unop torsionPoint = 0 := by
      rw [← act_add_point, torsionPoint_double, act_zero_point]
    rw [act_mul]
    rcases act_torsion_cases f.unop _ hf.1 h with h | h
    · simp [h]
    · rw [h]
      exact hf.2

private theorem shear_mem [IsAlgClosed K] (W : Submodule (ZMod 2) K) (c : K) (hc : c ∈ W) :
    MulOpposite.op (shear c) ∈ evalIdeal W := by
  change evalCondition W (shear c)
  unfold evalCondition
  refine ⟨?_, ?_, ?_⟩
  · intro q
    rw [double_plane, act_shear]
    change Plane.mk 0 (c * 0) = 0
    rw [mul_zero]
    rfl
  · rw [act_shear]
  · simpa [act_shear, torsionPoint] using hc

-- The evaluation of any finite generating set spans a finite subspace over ZMod 2.
private theorem end_not_noetherian [IsAlgClosed K] : ¬ IsNoetherianRing (EndRing K)ᵐᵒᵖ := by
  intro inst
  let I := evalIdeal (⊤ : Submodule (ZMod 2) K)
  obtain ⟨S, hS, hspan⟩ := Submodule.fg_def.mp I.fg_of_isNoetherianRing
  let value := fun f : (EndRing K)ᵐᵒᵖ => (act f.unop torsionPoint).y
  let W := Submodule.span (ZMod 2) (value '' S)
  have hle : I ≤ evalIdeal W := by
    rw [← hspan]
    apply Ideal.span_le.mpr
    intro f hf
    have hmem : f ∈ I := hspan ▸ Submodule.subset_span hf
    exact ⟨hmem.1, hmem.2.1, Submodule.subset_span ⟨f, hf, rfl⟩⟩
  have hw (c : K) : c ∈ W := by
    have hh := hle (shear_mem (⊤ : Submodule (ZMod 2) K) c (by simp))
    change evalCondition W (shear c) at hh
    simpa [act_shear, torsionPoint] using hh.2.2
  have hfg : W.FG := Submodule.fg_span (hS.image value)
  let : Module.Finite (ZMod 2) W := Module.Finite.of_fg hfg
  let : Finite W := Module.finite_of_finite (ZMod 2)
  let : Finite K := Finite.of_injective (fun c : K => (⟨c, hw c⟩ : W))
    (fun _ _ h => congrArg Subtype.val h)
  exact not_finite K

omit [CharP K 2] in
open CategoryTheory.Limits in
private theorem affSmooth : Smooth (aff K).hom := by
  let R := ULift.{u} ℤ
  let A := MvPolynomial (Indices.{u}) R
  let c : CommRingCat.of R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  let e := specULiftZIsTerminal.{u}.uniqueUpToIso (terminalIsTerminal (C := Scheme.{u}))
  let P : MorphismProperty Scheme.{u} := @Smooth
  let : P.IsStableUnderBaseChange := smooth_isStableUnderBaseChange
  have hc : P (Spec.map c) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    apply RingHom.smooth_algebraMap.mpr
    change Algebra.Smooth R (MvPolynomial (Indices.{u}) R)
    exact ⟨inferInstance, Algebra.FinitePresentation.mvPolynomial R R _⟩
  have ht : terminal.from (Spec (.of A)) = Spec.map c ≫ e.hom :=
    terminalIsTerminal.hom_ext _ _
  have hs : P (terminal.from (Spec (.of A))) := by
    rw [ht]
    exact (MorphismProperty.cancel_right_of_respectsIso (P := P) _ _).mpr hc
  change P (pullback.fst (terminal.from (Spec (.of K))) (terminal.from (Spec (.of A))))
  exact MorphismProperty.pullback_fst _ _ hs

omit [CharP K 2] in
private theorem affConnected : ConnectedSpace (aff K).left := by
  let : IrreducibleSpace (Spec (.of K)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum K))
  change ConnectedSpace 𝔸(Indices.{u}; Spec (.of K))
  apply IrreducibleSpace.connectedSpace

end
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298614.main) := by
  intro h
  let K := AlgebraicClosure (ULift (ZMod 2))
  let G := OMA_Helpers.group K
  have hs : Smooth G.X.hom := OMA_Helpers.affSmooth
  let : Smooth G.X.hom := hs
  have hf : LocallyOfFiniteType G.X.hom := inferInstance
  have hq : QuasiCompact G.X.hom := by
    change QuasiCompact (𝔸(OMA_Helpers.Indices; Spec (.of K)) ↘ Spec (.of K))
    infer_instance
  have hc : ConnectedSpace G.X.left := OMA_Helpers.affConnected
  exact OMA_Helpers.end_not_noetherian (h K G hf hq hs hc).2
