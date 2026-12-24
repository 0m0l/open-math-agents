import OMAStatements.S_mo_279010

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_mo_279010

namespace OMA.Mo279010

universe u

abbrev D := ZMod 2
abbrev V (n : SimplexCategory) := Fin (n.len + 1)

def labels (n : SimplexCategory) : AddSubgroup (V n → D) where
  carrier := {f | f 0 = 0}
  zero_mem' := rfl
  add_mem' := by intro a b ha hb; change a 0 + b 0 = 0; rw [ha, hb, add_zero]
  neg_mem' := by intro a ha; change -a 0 = 0; rw [ha, neg_zero]

abbrev T (n : SimplexCategory) := ULift.{u} (Multiplicative (labels n))

def val {n : SimplexCategory} (x : T.{u} n) (i : V n) : D := x.down.toAdd.val i

def mk {n : SimplexCategory} (f : V n → D) : T.{u} n :=
  ULift.up (Multiplicative.ofAdd ⟨fun i => f i - f 0, sub_self _⟩)

theorem val_zero {n} (x : T.{u} n) : val x 0 = 0 := x.down.toAdd.property
theorem val_one {n} (i : V n) : val (1 : T.{u} n) i = 0 := rfl
theorem val_mul {n} (x y : T.{u} n) (i : V n) : val (x * y) i = val x i + val y i := rfl
theorem val_inv {n} (x : T.{u} n) (i : V n) : val x⁻¹ i = -val x i := rfl
theorem val_mk {n} (f : V n → D) (i : V n) : val (mk f) i = f i - f 0 := rfl

theorem val_ext {n} {x y : T.{u} n} (h : ∀ i, val x i = val y i) : x = y :=
  ULift.ext _ _ (Subtype.ext (funext h))

def restrict {n m : SimplexCategory} (f : n ⟶ m) : T.{u} m →* T.{u} n where
  toFun x := mk fun i => val x (f.toOrderHom i)
  map_one' := by apply val_ext; intro i; simp [val_mk, val_one]
  map_mul' x y := by
    apply val_ext
    intro i
    change val x _ + val y _ - (val x _ + val y _) =
      (val x _ - val x _) + (val y _ - val y _)
    ring

def A : SAb.{u} where
  obj n := CommGrpCat.of (T.{u} n.unop)
  map f := CommGrpCat.ofHom (restrict f.unop)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    apply val_ext
    intro i
    simp [restrict, SimplexCategory.id_toOrderHom, val_mk, val_zero]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply val_ext
    intro i
    change val x (f.unop.toOrderHom (g.unop.toOrderHom i)) -
      val x (f.unop.toOrderHom (g.unop.toOrderHom 0)) =
      (val x (f.unop.toOrderHom (g.unop.toOrderHom i)) - val x (f.unop.toOrderHom 0)) -
      (val x (f.unop.toOrderHom (g.unop.toOrderHom 0)) - val x (f.unop.toOrderHom 0))
    abel

abbrev H : SGrp.{u} := (Functor.const _).obj (GrpCat.of (ULift.{u} (Multiplicative D)))

def point {n : SimplexCategory} (a : V n) : SimplexCategory.mk 0 ⟶ n :=
  SimplexCategory.Hom.mk (OrderHom.const _ a)

def pair {n : SimplexCategory} (a b : V n) (h : a ≤ b) : SimplexCategory.mk 1 ⟶ n :=
  SimplexCategory.Hom.mk
    ⟨fun i => if i = 0 then a else b, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩

def edge {n} (x : BarSimplex H.{u} n) (a b : V n) (h : a ≤ b) : D :=
  (x.1 _ ⟨point b, a, b, h, le_rfl⟩).down.toAdd

theorem edge_at {n p} (x : BarSimplex H.{u} n) (α : p ⟶ n)
    (a b : V n) (h : a ≤ b) (hb : b ≤ α.toOrderHom 0) :
    (x.1 p ⟨α, a, b, h, hb⟩).down.toAdd = edge x a b h := by
  let β := pair b (α.toOrderHom 0) hb
  have h₀ := x.2.naturality (point (0 : V (SimplexCategory.mk 1))) β a b h (by
    change b ≤ if (0 : Fin 2) = 0 then b else α.toOrderHom 0
    simp)
  have h₁ := x.2.naturality (point (1 : V (SimplexCategory.mk 1))) β a b h (by
    change b ≤ if (0 : Fin 2) = 0 then b else α.toOrderHom 0
    simp)
  have hα := x.2.naturality (point (0 : V p)) α a b h hb
  exact congrArg (fun z : ULift.{u} (Multiplicative D) => z.down.toAdd)
    (hα.trans (h₁.symm.trans h₀))

theorem edge_id {n} (x : BarSimplex H.{u} n) (a : V n) : edge x a a le_rfl = 0 :=
  congrArg (fun z : ULift.{u} (Multiplicative D) => z.down.toAdd)
    (x.2.identity _ (point a) a le_rfl)

theorem edge_add {n} (x : BarSimplex H.{u} n) (a b c : V n) (h : a ≤ b) (k : b ≤ c) :
    edge x a b h + edge x b c k = edge x a c (h.trans k) := by
  rw [← edge_at x (point c) a b h k]
  exact congrArg (fun z : ULift.{u} (Multiplicative D) => z.down.toAdd)
    (x.2.composition _ (point c) a b c h k le_rfl)

def simplex {n : SimplexCategory} (v : V n → D) : BarSimplex H.{u} n :=
  ⟨fun _ i => ULift.up (Multiplicative.ofAdd (v i.right - v i.left)), by
    constructor
    · intro p α a ha
      exact ULift.ext _ _ (sub_self (v a))
    · intro p α a b c hab hbc hc
      apply ULift.ext
      change (v b - v a) + (v c - v b) = v c - v a
      abel
    · intros
      rfl⟩


def inner {n p : SimplexCategory} (x : BarSimplex H.{u} n) (i : EdgeIndex n p) :
    barSubgroup A.{u} p := by
  refine ⟨fun q j => mk (fun k => edge x i.left i.right i.ordered *
    edge x (i.tail.toOrderHom j.left) (i.tail.toOrderHom j.right)
      (i.tail.toOrderHom.monotone j.ordered) *
    edge x (i.tail.toOrderHom (j.tail.toOrderHom 0))
      (i.tail.toOrderHom (j.tail.toOrderHom k))
      ((j.tail ≫ i.tail).toOrderHom.monotone (Fin.zero_le k))), ?_⟩
  constructor
  · intro q β a ha
    apply val_ext
    intro k
    change val (mk _) k = val (1 : T.{u} q) k
    simp [edge_id, val_mk, val_one]
  · intro q β a b c hab hbc hc
    change (mk _ * mk _ : T.{u} q) = mk _
    apply val_ext
    intro k
    change val (mk _) k + val (mk _) k = val (mk _) k
    simp only [val_mk, edge_id, mul_zero, sub_zero]
    rw [← edge_add x _ (i.tail.toOrderHom b) _ (i.tail.toOrderHom.monotone hab)
      (i.tail.toOrderHom.monotone hbc)]
    ring
  · intro q r θ β a b hab hb
    apply val_ext
    intro k
    change val (restrict θ (mk _)) k = val (mk _) k
    simp only [restrict, MonoidHom.coe_mk, OneHom.coe_mk, val_mk, edge_id,
      mul_zero, sub_zero, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      Function.comp_apply]
    have h := edge_add x (i.tail.toOrderHom (β.toOrderHom 0))
      (i.tail.toOrderHom (β.toOrderHom (θ.toOrderHom 0)))
      (i.tail.toOrderHom (β.toOrderHom (θ.toOrderHom k)))
      ((β ≫ i.tail).toOrderHom.monotone (Fin.zero_le _))
      ((θ ≫ β ≫ i.tail).toOrderHom.monotone (Fin.zero_le _))
    rw [← h]
    ring

def outer {n : SimplexCategory} (x : BarSimplex H.{u} n) :
    BarSimplex (asGroups (barAb A.{u})) n := by
  refine ⟨fun p i => inner x i, ?_⟩
  constructor
  · intro p α a ha
    apply Subtype.ext
    funext q j
    apply val_ext
    intro k
    change val (mk _) k = val (1 : T.{u} q) k
    simp [edge_id, val_mk, val_one]
  · intro p α a b c hab hbc hc
    apply Subtype.ext
    funext q j
    apply val_ext
    intro k
    change val (mk _ * mk _) k = val (mk _) k
    simp only [val_mul, val_mk, edge_id, mul_zero, sub_zero]
    rw [← edge_add x _ b _ hab hbc]
    ring
  · intro p q θ α a b hab hb
    rfl

def w : bar H.{u} ⟶ bar (asGroups (barAb A.{u})) where
  app n := ↾outer
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext p i
    apply Subtype.ext
    funext q j
    rfl

theorem trivial₀ (x : T.{u} (SimplexCategory.mk 0)) : x = 1 := by
  apply val_ext
  intro i
  fin_cases i
  exact val_zero x

def gen : T.{u} (SimplexCategory.mk 1) := mk fun i => if i = 0 then 0 else 1

theorem gen_val : val gen.{u} 1 = 1 := by decide


def collapse (p : SimplexCategory) : p ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.Hom.mk (OrderHom.const _ 0)

theorem bar_trivial₁ (x : barSubgroup A.{u} (SimplexCategory.mk 1)) : x = 1 := by
  apply Subtype.ext
  funext p i
  obtain ⟨α, a, b, hab, hb⟩ := i
  by_cases h : a = b
  · subst b
    exact x.2.identity _ _ _ _
  · have hb' : b = 1 := by
      fin_cases a <;> fin_cases b <;> simp_all
    subst b
    have hc : α = collapse p ≫ point (1 : Fin 2) := by
      ext k
      exact le_antisymm (Fin.le_last _) (hb.trans (α.toOrderHom.monotone (Fin.zero_le k)))
    subst α
    rw [← x.2.naturality (collapse p) (point (1 : Fin 2)) a 1 hab le_rfl]
    change restrict (collapse p) (x.1 _ _) = (1 : T.{u} p)
    rw [trivial₀ (x.1 _ _), map_one]

def bundleLift {n} (x : barSubgroup A.{u} n) : bundleSubgroup A.{u} n :=
  ⟨fun p i => x.1 p ⟨i.tail, 0, i.vertex, Fin.zero_le _, i.beforeTail⟩, by
    intro p q θ α a ha
    exact x.2.naturality θ α 0 a (Fin.zero_le _) ha⟩

theorem bundleLift_edges {n} (x : barSubgroup A.{u} n) : bundleEdges (bundleLift x) = x := by
  apply Subtype.ext
  funext p i
  obtain ⟨α, a, b, hab, hb⟩ := i
  change (x.1 p ⟨α, 0, a, Fin.zero_le _, hab.trans hb⟩)⁻¹ *
    x.1 p ⟨α, 0, b, Fin.zero_le _, hb⟩ = x.1 p ⟨α, a, b, hab, hb⟩
  rw [← x.2.composition p α 0 a b (Fin.zero_le _) hab hb, inv_mul_cancel_left]

theorem bundle₁ (z : bundleSubgroup A.{u} (SimplexCategory.mk 1)) :
    z = (bundleInclusion A.{u}).app _ (z.1 _ ⟨𝟙 _, 0, Fin.zero_le _⟩) := by
  apply Subtype.ext
  funext p i
  obtain ⟨α, a, ha⟩ := i
  change z.1 p ⟨α, a, ha⟩ = A.{u}.map α.op (z.1 _ ⟨𝟙 _, 0, Fin.zero_le _⟩)
  rw [z.2 α (𝟙 _) 0 (Fin.zero_le _)]
  simp only [Category.comp_id]
  have h := congrArg (fun x : barSubgroup A.{u} (SimplexCategory.mk 1) =>
    x.1 p ⟨α, 0, a, Fin.zero_le _, ha⟩) (bar_trivial₁ (bundleEdges z))
  change (z.1 p ⟨α, 0, Fin.zero_le _⟩)⁻¹ * z.1 p ⟨α, a, ha⟩ = 1 at h
  exact (inv_mul_eq_one.mp h).symm

section Split

variable {E : SGrp.{u}} {i : asGroups A.{u} ⟶ E} {p : E ⟶ H.{u}}
  (he : degreewiseCentral i p)

include he in
theorem p_inj₀ : Function.Injective (p.app (op (SimplexCategory.mk 0))) := by
  intro x y h
  have hk : x * y⁻¹ ∈ (p.app _).hom.ker := by
    change (p.app _) (x * y⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rw [← (he (op (SimplexCategory.mk 0))).2.2.1] at hk
  obtain ⟨a, ha⟩ := hk
  change i.app _ a = _ at ha
  have ha₀ : a = (1 : (asGroups A.{u}).obj (op (SimplexCategory.mk 0))) := trivial₀ a
  rw [ha₀, map_one] at ha
  exact mul_inv_eq_one.mp ha.symm

theorem collapse_comp {n m : SimplexCategory} (f : n ⟶ m) :
    f ≫ collapse m = collapse n := by ext k; rfl


noncomputable def splitSection : H.{u} ⟶ E where
  app n := GrpCat.ofHom (MulEquiv.ofBijective (p.app (op (SimplexCategory.mk 0))).hom
    ⟨p_inj₀ he, (he _).2.1⟩).symm.toMonoidHom ≫ E.map (collapse n.unop).op
  naturality n m f := by
    change _ = (_ ≫ E.map (collapse n.unop).op) ≫ E.map f
    rw [Category.assoc, ← E.map_comp]
    have hf : (collapse n.unop).op ≫ f = (collapse m.unop).op := by
      apply Quiver.Hom.unop_inj
      exact collapse_comp f.unop
    rw [hf]
    rfl

theorem section_app (n : SimplexCategoryᵒᵖ) (x : H.{u}.obj n) :
    p.app n ((splitSection he).app n x) = x := by
  let c := (collapse n.unop).op
  have hh := ConcreteCategory.congr_hom (p.naturality c)
    ((MulEquiv.ofBijective (p.app (op (SimplexCategory.mk 0))).hom
      ⟨p_inj₀ he, (he _).2.1⟩).symm x)
  let eqv := MulEquiv.ofBijective (p.app (op (SimplexCategory.mk 0))).hom
    ⟨p_inj₀ he, (he _).2.1⟩
  exact hh.trans (eqv.apply_symm_apply x)

include he in
theorem p_i (n : SimplexCategoryᵒᵖ) (x : (asGroups A.{u}).obj n) :
    p.app n (i.app n x) = 1 := by
  have h : i.app n x ∈ (i.app n).hom.range := ⟨x, rfl⟩
  rw [(he n).2.2.1] at h
  exact h

noncomputable def splitEquiv (n : SimplexCategoryᵒᵖ) :
    (asGroups A.{u}).obj n × H.{u}.obj n ≃* E.obj n := by
  let F : (asGroups A.{u}).obj n × H.{u}.obj n →* E.obj n :=
    { toFun := fun x => i.app n x.1 * (splitSection he).app n x.2
      map_one' := by change i.app n 1 * (splitSection he).app n 1 = 1; simp
      map_mul' := by
        intro x y
        change i.app n (x.1 * y.1) * (splitSection he).app n (x.2 * y.2) = _
        rw [map_mul, map_mul]
        have c := Subgroup.mem_center_iff.mp
          ((he n).2.2.2 (show i.app n y.1 ∈ (i.app n).hom.range from ⟨y.1, rfl⟩))
          ((splitSection he).app n x.2)
        change _ = (i.app n x.1 * (splitSection he).app n x.2) *
          (i.app n y.1 * (splitSection he).app n y.2)
        simpa only [mul_assoc] using congrArg (fun z => i.app n x.1 * (z * (splitSection he).app n y.2)) c.symm }
  have hF (x : (asGroups A.{u}).obj n × H.{u}.obj n) : p.app n (F x) = x.2 := by
    change p.app n (_ * _) = _
    rw [map_mul, p_i he, section_app, one_mul]
  apply MulEquiv.ofBijective F
  constructor
  · intro x y h
    have hh : x.2 = y.2 := (hF x).symm.trans ((congrArg (p.app n) h).trans (hF y))
    apply Prod.ext _ hh
    apply (he n).1
    change i.app n x.1 * (splitSection he).app n x.2 =
      i.app n y.1 * (splitSection he).app n y.2 at h
    rw [hh] at h
    exact mul_right_cancel h
  · intro z
    let h := p.app n z
    have hk : z * ((splitSection he).app n h)⁻¹ ∈ (p.app n).hom.ker := by
      change p.app n (_ * _⁻¹) = 1
      rw [map_mul, map_inv, section_app, mul_inv_cancel]
    rw [← (he n).2.2.1] at hk
    obtain ⟨a, ha⟩ := hk
    exact ⟨(a, h), by change i.app n a * _ = z; rw [ha, inv_mul_cancel_right]⟩

theorem splitEquiv_apply (n) (x : (asGroups A.{u}).obj n × H.{u}.obj n) :
    splitEquiv he n x = i.app n x.1 * (splitSection he).app n x.2 := rfl

noncomputable def retract : E ⟶ asGroups A.{u} where
  app n := GrpCat.ofHom ((MonoidHom.fst _ _).comp (splitEquiv he n).symm.toMonoidHom)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    let y := (splitEquiv he n).symm x
    have h : (splitEquiv he m).symm (E.map f x) = ((asGroups A.{u}).map f y.1, y.2) := by
      apply (splitEquiv he m).injective
      rw [MulEquiv.apply_symm_apply, splitEquiv_apply]
      have h₁ := ConcreteCategory.congr_hom (i.naturality f) y.1
      have h₂ := ConcreteCategory.congr_hom ((splitSection he).naturality f) y.2
      change i.app m ((asGroups A.{u}).map f y.1) = E.map f (i.app n y.1) at h₁
      change (splitSection he).app m y.2 = E.map f ((splitSection he).app n y.2) at h₂
      rw [h₁, h₂, ← map_mul, ← splitEquiv_apply, MulEquiv.apply_symm_apply]
    exact congrArg Prod.fst h

theorem retract_i (n : SimplexCategoryᵒᵖ) (x : (asGroups A.{u}).obj n) :
    (retract he).app n (i.app n x) = x := by
  change ((splitEquiv he n).symm (i.app n x)).1 = x
  have h : (splitEquiv he n).symm (i.app n x) = (x, 1) := by
    apply (splitEquiv he n).injective
    rw [MulEquiv.apply_symm_apply, splitEquiv_apply, map_one, mul_one]
  exact congrArg Prod.fst h

end Split

section Pairs

variable {B : SGrp.{u}} (g : B ⟶ asGroups (barAb A.{u}))

def pairs (n : SimplexCategoryᵒᵖ) : Subgroup (B.obj n × (bundleTotal A.{u}).obj n) where
  carrier := {x | g.app n x.1 = (bundleProj A.{u}).app n x.2}
  one_mem' := by change g.app n 1 = (bundleProj A.{u}).app n 1; simp
  mul_mem' := by
    intro x y hx hy
    change g.app n x.1 = (bundleProj A.{u}).app n x.2 at hx
    change g.app n y.1 = (bundleProj A.{u}).app n y.2 at hy
    change g.app n (x.1 * y.1) = (bundleProj A.{u}).app n (x.2 * y.2)
    rw [map_mul, map_mul, hx, hy]
  inv_mem' := by
    intro x hx
    change g.app n x.1 = (bundleProj A.{u}).app n x.2 at hx
    change g.app n x.1⁻¹ = (bundleProj A.{u}).app n x.2⁻¹
    rw [map_inv, map_inv, hx]

def pairsMapHom {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) : pairs g n →* pairs g m where
  toFun x := ⟨(B.map f x.1.1, (bundleTotal A.{u}).map f x.1.2), by
    change g.app m (B.map f x.1.1) = (bundleProj A.{u}).app m ((bundleTotal A.{u}).map f x.1.2)
    have h₁ := ConcreteCategory.congr_hom (g.naturality f) x.1.1
    have h₂ := ConcreteCategory.congr_hom ((bundleProj A.{u}).naturality f) x.1.2
    exact h₁.trans ((congrArg ((asGroups (barAb A.{u})).map f) x.2).trans h₂.symm)⟩
  map_one' := by apply Subtype.ext; exact Prod.ext (map_one _) (map_one _)
  map_mul' x y := by apply Subtype.ext; exact Prod.ext (map_mul _ _ _) (map_mul _ _ _)

def P : SGrp.{u} where
  obj n := GrpCat.of (pairs g n)
  map f := GrpCat.ofHom (pairsMapHom g f)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (B.map_id n) x.1.1
    · exact ConcreteCategory.congr_hom ((bundleTotal A.{u}).map_id n) x.1.2
  map_comp f k := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (B.map_comp f k) x.1.1
    · exact ConcreteCategory.congr_hom ((bundleTotal A.{u}).map_comp f k) x.1.2

def pFst : P g ⟶ B where
  app n := GrpCat.ofHom ((MonoidHom.fst _ _).comp (pairs g n).subtype)
  naturality _ _ _ := rfl

def pSnd : P g ⟶ bundleTotal A.{u} where
  app n := GrpCat.ofHom ((MonoidHom.snd _ _).comp (pairs g n).subtype)
  naturality _ _ _ := rfl

noncomputable def pMap : P g ⟶ pullback g (bundleProj A.{u}) :=
  pullback.lift (pFst g) (pSnd g) (by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro x
    exact x.2)

def pInc : asGroups A.{u} ⟶ P g where
  app n := GrpCat.ofHom
    { toFun := fun x => ⟨(1, (bundleInclusion A.{u}).app n x), by
        change g.app n 1 = bundleEdges ((bundleInclusion A.{u}).app n x)
        rw [map_one]
        symm
        apply Subtype.ext
        funext q j
        exact inv_mul_cancel _⟩
      map_one' := by apply Subtype.ext; exact Prod.ext rfl (map_one _)
      map_mul' a b := by apply Subtype.ext; exact Prod.ext (one_mul _).symm (map_mul _ _ _) }
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (map_one _).symm (ConcreteCategory.congr_hom ((bundleInclusion A.{u}).naturality f) x)

theorem pInc_pMap : pInc g ≫ pMap g = pullbackInclusion A.{u} g := by
  apply pullback.hom_ext <;> simp only [pMap, pullbackInclusion, Category.assoc,
    pullback.lift_fst, pullback.lift_snd] <;> rfl

def plift {n : SimplexCategoryᵒᵖ} (x : B.obj n) : (P g).obj n :=
  ⟨(x, bundleLift (g.app n x)), bundleLift_edges _ |>.symm⟩

def plift₁ (x : B.obj (op (SimplexCategory.mk 1))) :
    (P g).obj (op (SimplexCategory.mk 1)) :=
  ⟨(x, 1), by
    change g.app _ x = (bundleProj A.{u}).app (op (SimplexCategory.mk 1)) 1
    exact (bar_trivial₁ _).trans (map_one ((bundleProj A.{u}).app _).hom).symm⟩

def plift₁Hom : B.obj (op (SimplexCategory.mk 1)) →*
    (P g).obj (op (SimplexCategory.mk 1)) where
  toFun := plift₁ g
  map_one' := rfl
  map_mul' _ _ := by apply Subtype.ext; exact Prod.ext rfl (one_mul _).symm

theorem face_plift {n : SimplexCategory} (f : SimplexCategory.mk 1 ⟶ n)
    (x : B.obj (op n)) :
    (P g).map f.op (plift g x) =
    plift₁ g (B.map f.op x) * (pInc g).app _ (bundleLift (g.app (op n) x) |>.1 _
      ⟨f, f.toOrderHom 0, le_rfl⟩) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (mul_one _).symm
  · change bundleRestrict f (bundleLift (g.app _ x)) =
      1 * (bundleInclusion A.{u}).app _ _
    have h := bundle₁ (bundleRestrict f (bundleLift (g.app _ x)))
    refine h.trans (Eq.trans (congrArg ((bundleInclusion A.{u}).app _) ?_)
      (one_mul (M := bundleSubgroup A.{u} (SimplexCategory.mk 1)) _).symm)
    simp only [bundleRestrict, MonoidHom.coe_mk, OneHom.coe_mk, Category.id_comp]

end Pairs

abbrev N (n : ℕ) := SimplexCategory.mk n
abbrev O (n : ℕ) := op (N n)
abbrev d (j : Fin 3) : N 1 ⟶ N 2 := SimplexCategory.δ j
abbrev dt (j : Fin 4) : N 2 ⟶ N 3 := SimplexCategory.δ j

def parity {n : SimplexCategory} (k : V n) : D := if k.val % 2 = 0 then 0 else 1

def x₁ : BarSimplex H.{u} (N 1) := simplex parity
def x₂ : BarSimplex H.{u} (N 2) := simplex parity
def x₃ : BarSimplex H.{u} (N 3) := simplex parity

theorem simplex_ext {n : SimplexCategory} {v z : V n → D}
    (h : ∀ a b, v b - v a = z b - z a) : simplex.{u} v = simplex.{u} z := by
  apply Subtype.ext
  funext p j
  exact ULift.ext _ _ (h j.left j.right)

theorem face₀ : barRestrict (dt 0) x₃.{u} = x₂.{u} := by
  apply Subtype.ext
  funext p j
  obtain ⟨α, a, b, hab, hb⟩ := j
  apply ULift.ext
  change parity ((dt 0).toOrderHom b) - parity ((dt 0).toOrderHom a) = parity b - parity a
  fin_cases a <;> fin_cases b <;> decide

theorem face₃ : barRestrict (dt 3) x₃.{u} = x₂.{u} := by
  apply Subtype.ext
  funext p j
  obtain ⟨α, a, b, hab, hb⟩ := j
  apply ULift.ext
  change parity ((dt 3).toOrderHom b) - parity ((dt 3).toOrderHom a) = parity b - parity a
  fin_cases a <;> fin_cases b <;> decide

theorem face₁ : barRestrict (dt 1) x₃.{u} = barRestrict (SimplexCategory.σ (0 : Fin 2)) x₁.{u} := by
  apply Subtype.ext
  funext p j
  obtain ⟨α, a, b, hab, hb⟩ := j
  apply ULift.ext
  change parity ((dt 1).toOrderHom b) - parity ((dt 1).toOrderHom a) = parity ((SimplexCategory.σ (0 : Fin 2)).toOrderHom b) - parity ((SimplexCategory.σ (0 : Fin 2)).toOrderHom a)
  fin_cases a <;> fin_cases b <;> decide

theorem face₂ : barRestrict (dt 2) x₃.{u} = barRestrict (SimplexCategory.σ (1 : Fin 2)) x₁.{u} := by
  apply Subtype.ext
  funext p j
  obtain ⟨α, a, b, hab, hb⟩ := j
  apply ULift.ext
  change parity ((dt 2).toOrderHom b) - parity ((dt 2).toOrderHom a) = parity ((SimplexCategory.σ (1 : Fin 2)).toOrderHom b) - parity ((SimplexCategory.σ (1 : Fin 2)).toOrderHom a)
  fin_cases a <;> fin_cases b <;> decide

def y (L : LoopRepresentative (bar H.{u})) : L.group.obj (O 2) :=
  (L.unit.app (O 3) x₃).1 _ ⟨dt 0, 0, 1, by decide, by decide⟩

def t (L : LoopRepresentative (bar H.{u})) (x : BarSimplex H.{u} (N 2)) :
    L.group.obj (O 1) :=
  (L.unit.app (O 2) x).1 _ ⟨d 0, 0, 1, by decide, by decide⟩

theorem unit_nat (L : LoopRepresentative (bar H.{u})) {n m : SimplexCategory}
    (f : n ⟶ m) (x : BarSimplex H.{u} m) :
    L.unit.app (op n) (barRestrict f x) = barRestrict f (L.unit.app (op m) x) :=
  ConcreteCategory.congr_hom (L.unit.naturality f.op) x

theorem y_face₀ (L : LoopRepresentative (bar H.{u})) :
    L.group.map (d 0).op (y L) =
      t L (barRestrict (dt 1) x₃) * (t L x₂)⁻¹ := by
  rw [← face₀, t, t, unit_nat, unit_nat]
  let z := L.unit.app (O 3) x₃
  have hn := z.2.naturality (d 0) (dt 0) 0 1 (by decide) (by decide)
  change L.group.map (d 0).op (y L) = _
  refine hn.trans ?_
  have hc := z.2.composition (N 1) (d 0 ≫ dt 0) 0 1 2 (by decide) (by decide) (by decide)
  have ht : d 0 ≫ dt 1 = d 0 ≫ dt 0 := by
    ext k
    fin_cases k <;> rfl
  change _ = z.1 _ ⟨d 0 ≫ dt 1, 0, 2, by decide, by decide⟩ *
    (z.1 _ ⟨d 0 ≫ dt 0, 1, 2, by decide, by decide⟩)⁻¹
  convert (eq_mul_inv_of_mul_eq hc) using 2
  exact congrArg (z.1 _) (by congr 1)

theorem y_face₁ (L : LoopRepresentative (bar H.{u})) :
    L.group.map (d 1).op (y L) = t L (barRestrict (dt 2) x₃) := by
  rw [t, unit_nat]
  have he : d 1 ≫ dt 0 = d 0 ≫ dt 2 := by ext k; fin_cases k <;> rfl
  let z := L.unit.app (O 3) x₃
  have hn := z.2.naturality (d 1) (dt 0) 0 1 (by decide) (by decide)
  refine hn.trans ?_
  change z.1 _ _ = z.1 _ ⟨d 0 ≫ dt 2, 0, 1, by decide, by decide⟩
  exact congrArg (z.1 _) (by congr 1)

theorem y_face₂ (L : LoopRepresentative (bar H.{u})) :
    L.group.map (d 2).op (y L) = t L x₂ := by
  rw [← face₃, t, unit_nat]
  have he : d 2 ≫ dt 0 = d 0 ≫ dt 3 := by ext k; fin_cases k <;> rfl
  let z := L.unit.app (O 3) x₃
  have hn := z.2.naturality (d 2) (dt 0) 0 1 (by decide) (by decide)
  refine hn.trans ?_
  change z.1 _ _ = z.1 _ ⟨d 0 ≫ dt 3, 0, 1, by decide, by decide⟩
  exact congrArg (z.1 _) (by congr 1)

theorem t_deg₀ (L : LoopRepresentative (bar H.{u})) :
    t L (barRestrict (dt 1) x₃) = 1 := by
  rw [face₁, t, unit_nat]
  exact (L.unit.app (O 1) x₁).2.identity _ _ 0 (by decide)

theorem t_deg₁ (L : LoopRepresentative (bar H.{u})) :
    t L (barRestrict (dt 2) x₃) =
      L.group.map (collapse (N 1)).op
        ((L.unit.app (O 1) x₁).1 _ ⟨point 1, 0, 1, by decide, by decide⟩) := by
  rw [face₂, t, unit_nat]
  symm
  have he : collapse (N 1) ≫ point (1 : Fin 2) = d 0 ≫ SimplexCategory.σ (1 : Fin 2) := by
    ext k
    fin_cases k <;> rfl
  let z := L.unit.app (O 1) x₁
  refine (z.2.naturality (collapse (N 1)) (point 1) 0 1 (by decide) (by decide)).trans ?_
  change z.1 _ _ = z.1 _ ⟨d 0 ≫ SimplexCategory.σ (1 : Fin 2), 0, 1, by decide, by decide⟩
  exact congrArg (z.1 _) (by congr 1)

theorem face_sum (z : T.{u} (N 2)) :
    val (restrict (d 0) z) 1 + val (restrict (d 2) z) 1 = val (restrict (d 1) z) 1 := by
  change (val z 2 - val z 1) + (val z 1 - val z 0) = val z 2 - val z 0
  abel

theorem coeff₀ (L : LoopRepresentative (bar H.{u})) :
    (bundleLift ((L.adjoint w).app (O 2) (y L))).1 (N 1)
      ⟨d 0, 1, by decide⟩ = gen.{u} := by
  let g := L.adjoint w
  have hg : L.unit ≫ barMap g = w := (L.universal _ w).exists.choose_spec
  have hh := ConcreteCategory.congr_hom (NatTrans.congr_app hg (O 3)) x₃
  have hh' := congrArg (fun z : BarSimplex (asGroups (barAb A.{u})) (N 3) =>
     (z.1 (N 2) ⟨dt 0, 0, 1, by decide, by decide⟩).1 (N 1)
        ⟨d 0, 0, 1, by decide, by decide⟩) hh
  change _ = gen.{u}
  refine hh'.trans ?_
  apply val_ext
  intro k
  fin_cases k <;> decide

theorem obstruction (L : LoopRepresentative (bar H.{u}))
    (F : P (L.adjoint w) ⟶ asGroups A.{u}) :
    val (F.app (O 1) ((pInc (L.adjoint w)).app (O 1) gen)) 1 = 0 := by
  let g := L.adjoint w
  let ψ : L.group.obj (O 1) →* T.{u} (N 1) := (F.app (O 1)).hom.comp (plift₁Hom g)
  have hn (j : Fin 3) :
      val (restrict (d j) (F.app (O 2) (plift g (y L)))) 1 =
        val (ψ (L.group.map (d j).op (y L))) 1 +
          val (F.app (O 1) ((pInc g).app (O 1)
            ((bundleLift (g.app (O 2) (y L))).1 _
              ⟨d j, (d j).toOrderHom 0, le_rfl⟩))) 1 := by
    have hh := ConcreteCategory.congr_hom (F.naturality (d j).op) (plift g (y L))
    change F.app (O 1) ((P g).map (d j).op (plift g (y L))) =
      restrict (d j) (F.app (O 2) (plift g (y L))) at hh
    rw [← hh, face_plift, map_mul]
    rfl
  have hzero (j : Fin 3) (hj : (d j).toOrderHom 0 = 0) :
      (bundleLift (g.app (O 2) (y L))).1 (N 1)
        ⟨d j, (d j).toOrderHom 0, le_rfl⟩ = (1 : T.{u} (N 1)) := by
    simp only [hj]
    exact (g.app (O 2) (y L)).2.identity _ _ _ _
  have hdeg : ψ (t L (barRestrict (dt 2) x₃)) = 1 := by
    rw [t_deg₁]
    let a := (L.unit.app (O 1) x₁).1 (N 0) ⟨point 1, 0, 1, by decide, by decide⟩
    have hh := ConcreteCategory.congr_hom (F.naturality (collapse (N 1)).op) (plift g a)
    have hmap : (P g).map (collapse (N 1)).op (plift g a) =
        plift₁ g (L.group.map (collapse (N 1)).op a) := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        funext q j
        exact (g.app (O 0) a).2.identity _ _ _ _
    change F.app (O 1) _ = restrict (collapse (N 1)) (F.app (O 0) (plift g a)) at hh
    erw [hmap] at hh
    exact hh.trans (by rw [trivial₀ (F.app (O 0) (plift g a)), map_one])
  have hs := face_sum (F.app (O 2) (plift g (y L)))
  rw [hn 0, hn 2, hn 1, y_face₀, y_face₁, y_face₂, t_deg₀, hdeg, one_mul, map_inv] at hs
  have h0 : (bundleLift (g.app (O 2) (y L))).1 (N 1)
      ⟨d 0, (d 0).toOrderHom 0, le_rfl⟩ = gen := coeff₀ L
  erw [h0, hzero 1 rfl, hzero 2 rfl] at hs
  change -val (ψ (t L x₂)) 1 + val (F.app (O 1) ((pInc g).app (O 1) gen)) 1 +
    (val (ψ (t L x₂)) 1 + val (F.app (O 1) ((pInc g).app (O 1) 1)) 1) =
    val (1 : T.{u} (N 1)) 1 + val (F.app (O 1) ((pInc g).app (O 1) 1)) 1 at hs
  simp only [val_one] at hs
  linear_combination hs

abbrev goalSet : SSet.{u} := underlying (asGroups A.{u})

def Homotopic {X : SSet.{u}} (f g : X ⟶ goalSet.{u}) : Prop :=
  Nonempty (SimplicialObject.Homotopy f g)

abbrev Classes (X : SSet.{u}) := Quot (@Homotopic.{u} X)

def pre {X Y : SSet.{u}} (f : X ⟶ Y) : Classes Y → Classes X :=
  Quot.map (fun g => f ≫ g) (fun _ _ ⟨h⟩ => ⟨h.precomp f⟩)

def forgetMap {X Y : SGrp.{u}} (f : X ⟶ Y) : underlying X ⟶ underlying Y :=
  Functor.whiskerRight f (forget GrpCat)

def detector : SGrp.{u} ⥤ (Type u)ᵒᵖ where
  obj X := op (Classes (underlying X))
  map f := (↾pre (forgetMap f)).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply ConcreteCategory.hom_ext
    intro a
    refine Quot.inductionOn a ?_
    intro k
    change Quot.mk _ (_ ≫ k) = Quot.mk _ k
    congr 1
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply ConcreteCategory.hom_ext
    intro a
    refine Quot.inductionOn a ?_
    intro k
    change Quot.mk _ ((forgetMap (f ≫ g)) ≫ k) =
      Quot.mk _ (forgetMap f ≫ forgetMap g ≫ k)
    congr 1

theorem pre_inverse {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : SSet.Homotopy (f ≫ g) (𝟙 X)) (k : Classes X) :
    pre f (pre g k) = k := by
  refine Quot.inductionOn k ?_
  intro a
  change Quot.mk _ (f ≫ g ≫ a) = Quot.mk _ a
  rw [← Category.assoc, ← Category.id_comp a]
  exact Quot.sound ⟨h.toSimplicialObjectHomotopy.postcomp a⟩

theorem detector_inv : weakEquivalences.IsInvertedBy detector.{u} := by
  intro X Y f hf
  obtain ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩ := hf
  let e : Classes (underlying Y) ≃ Classes (underlying X) :=
    ⟨pre (forgetMap f), pre g, pre_inverse h₂, pre_inverse h₁⟩
  let i : Classes (underlying Y) ≅ Classes (underlying X) := e.toIso
  exact i.op.isIso_hom

def evalLoop (f : goalSet.{u} ⟶ goalSet.{u}) : D := val (f.app (O 1) gen) 1

theorem eval_homotopic {f g : goalSet.{u} ⟶ goalSet.{u}} (h : SimplicialObject.Homotopy f g) :
    evalLoop f = evalLoop g := by
  let a := h.h (0 : Fin 2) gen
  let b := h.h (1 : Fin 2) gen
  have ha := ConcreteCategory.congr_hom (h.h_zero_comp_δ_zero 1) gen
  have hb := ConcreteCategory.congr_hom (h.h_last_comp_δ_last 1) gen
  have hc := ConcreteCategory.congr_hom (h.h_succ_comp_δ_castSucc_succ (0 : Fin 1)) gen
  have hd := ConcreteCategory.congr_hom (h.h_succ_comp_δ_castSucc_of_lt (0 : Fin 2)
    (0 : Fin 1) (by decide)) gen
  have he := ConcreteCategory.congr_hom (h.h_castSucc_comp_δ_succ_of_lt (1 : Fin 2)
    (0 : Fin 1) (by decide)) gen
  change restrict (d 0) a = g.app (O 1) gen at ha
  change restrict (d 2) b = f.app (O 1) gen at hb
  change restrict (d 1) b = restrict (d 1) a at hc
  change restrict (d 0) b = h.h (0 : Fin 1) (restrict (SimplexCategory.δ (0 : Fin 2)) gen) at hd
  change restrict (d 2) a = h.h (0 : Fin 1) (restrict (SimplexCategory.δ (1 : Fin 2)) gen) at he
  rw [trivial₀ (restrict _ gen)] at hd he
  have h₀ := face_sum a
  have h₁ := face_sum b
  rw [ha, he, ← hc] at h₀
  rw [hd, hb] at h₁
  unfold evalLoop
  linear_combination h₁ - h₀

def evalClass : Classes goalSet.{u} → D :=
  Quot.lift evalLoop (fun _ _ ⟨h⟩ => eval_homotopic h)

theorem eval_of_Q_eq {f g : asGroups A.{u} ⟶ asGroups A.{u}}
    (h : weakEquivalences.Q.map f = weakEquivalences.Q.map g) :
    evalLoop (forgetMap f) = evalLoop (forgetMap g) := by
  let F := Localization.Construction.lift detector.{u} detector_inv.{u}
  have h' := congrArg (fun m => F.map m) h
  have hf : weakEquivalences.Q ⋙ F = detector.{u} :=
    Localization.Construction.fac detector.{u} detector_inv.{u}
  change (weakEquivalences.Q ⋙ F).map f = (weakEquivalences.Q ⋙ F).map g at h'
  rw [hf] at h'
  have hu := ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h')
    (Quot.mk Homotopic (𝟙 goalSet.{u}))
  have hr := congrArg evalClass hu
  change evalLoop (forgetMap f ≫ 𝟙 _) = evalLoop (forgetMap g ≫ 𝟙 _) at hr
  simpa only [Category.comp_id] using hr

end OMA.Mo279010

open OMA.Mo279010

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279010.main) := by
  intro h
  obtain ⟨L, E, i, p, r, e, hcent, hr, hinc, hp⟩ := h A H w
  let g := L.adjoint w
  let F : P g ⟶ asGroups A := pMap g ≫ e ≫ retract hcent
  have hQ : weakEquivalences.Q.map (pInc g ≫ F) =
      weakEquivalences.Q.map (i ≫ retract hcent) := by
    change weakEquivalences.Q.map (pInc g ≫ pMap g ≫ e ≫ retract hcent) = _
    rw [← Category.assoc (pInc g) (pMap g), pInc_pMap,
      ← Category.assoc (pullbackInclusion A g) e, Functor.map_comp, hinc, ← Functor.map_comp]
  have hh := eval_of_Q_eq hQ
  change val (F.app (O 1) ((pInc g).app (O 1) gen)) 1 =
    val ((retract hcent).app (O 1) (i.app (O 1) gen)) 1 at hh
  have hri := retract_i hcent (O 1) (gen : (asGroups A).obj (O 1))
  rw [obstruction L F, hri, gen_val] at hh
  exact zero_ne_one hh
