import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial BigOperators
open Opposite

noncomputable section

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1

private abbrev F := ModuleCat.of (ZMod 2) (ZMod 2)
private abbrev K (X : SSet.{0}) := X.chainComplex (op F)
private abbrev C (X : SSet.{0}) := (K X).unop
private abbrev H (d : ℕ) := (SSet.homologyFunctor (op F) d).leftOp

private def removeParity {m : ℕ} (s : Finset (Fin m)) (p : ℕ) : Finset (Fin m) :=
  s.filter fun v => (v.val + (s.sort (· ≤ ·)).idxOf v) % 2 = p

private def face {d m : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = d + 1) :
    ⦋d⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom (s.orderEmbOfFin h).toOrderHom

private def faceValue {X : SSet.{0}} {d m : ℕ} (c : X _⦋d⦌ → ZMod 2)
    (s : Finset (Fin (m + 1))) (x : X _⦋m⦌) : ZMod 2 :=
  if h : s.card = d + 1 then c (X.map (face s h).op x) else 0

/-- The parity-split face formula for the cup of index r + s - m. -/
private def cupValue {X : SSet.{0}} {r s m : ℕ} (a : X _⦋r⦌ → ZMod 2)
    (b : X _⦋s⦌ → ZMod 2) (x : X _⦋m⦌) : ZMod 2 :=
  if m ≤ r + s then
    ∑ u ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (m + m - (r + s)),
      faceValue a (Finset.univ \ removeParity u 0) x *
        faceValue b (Finset.univ \ removeParity u 1) x
  else 0

lemma cupValue_pullback {X Y : SSet.{0}} (f : X ⟶ Y) {r s m : ℕ}
    (a : Y _⦋r⦌ → ZMod 2) (b : Y _⦋s⦌ → ZMod 2) (x : X _⦋m⦌) :
    cupValue (fun y => a (f.app _ y)) (fun y => b (f.app _ y)) x =
      cupValue a b (f.app _ x) := by
  unfold cupValue
  split
  · apply Finset.sum_congr rfl
    intro u _
    congr 1 <;> unfold faceValue <;> split <;> rename_i h
    all_goals first | rfl | exact congrArg _ (ConcreteCategory.congr_hom (f.naturality (face _ h).op) x)
  · rfl

private def eval {X : SSet.{0}} {d : ℕ} (c : C X |>.X d)
    (x : X _⦋d⦌) : ZMod 2 :=
  (X.ιChainComplex (R := op F) x).unop c

private def ofValues {X : SSet.{0}} {d : ℕ} (v : X _⦋d⦌ → ZMod 2) : C X |>.X d :=
  ((X.isColimitChainComplexXCofan (op F) d).desc
    (Cofan.mk (op F) fun x => (ModuleCat.ofHom
      (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x))).op)).unop (1 : ZMod 2)

@[simp] lemma eval_ofValues {X : SSet.{0}} {d : ℕ} (v : X _⦋d⦌ → ZMod 2)
    (x : X _⦋d⦌) : eval (ofValues v) x = v x := by
  let t := X.isColimitChainComplexXCofan (op F) d
  let s := Cofan.mk (op F) fun x => (ModuleCat.ofHom
    (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x))).op
  have h := t.fac s ⟨x⟩
  change X.ιChainComplex (R := op F) x ≫ t.desc s = _ at h
  have e := ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h) (1 : ZMod 2)
  change eval (ofValues v) x =
    LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (v x) 1 at e
  exact e.trans (LinearMap.toSpanSingleton_apply_one _ _ _)

lemma cochain_ext {X : SSet.{0}} {d : ℕ} {c c' : C X |>.X d}
    (h : ∀ x, eval c x = eval c' x) : c = c' := by
  let k (y : C X |>.X d) : F ⟶ (C X).X d :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ y)
  have h₁ : (k c).op = (k c').op := by
    apply SSet.chainComplex_hom_ext
    intro x
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ((k c) ≫ (X.ιChainComplex x).unop).hom r =
      ((k c') ≫ (X.ιChainComplex x).unop).hom r
    let l : (C X).X d ⟶ F := (X.ιChainComplex (R := op F) x).unop
    change l.hom (r • c) = l.hom (r • c')
    rw [map_smul, map_smul]
    exact congrArg (r • ·) (h x)
  have e := congrArg (fun f : op ((C X).X d) ⟶ op F => f.unop.hom (1 : ZMod 2)) h₁
  change (1 : ZMod 2) • c = (1 : ZMod 2) • c' at e
  simpa only [one_smul] using e

private def cup {X : SSet.{0}} {r s : ℕ} (m : ℕ)
    (a : (C X).X r) (b : (C X).X s) : (C X).X m :=
  ofValues (cupValue (eval a) (eval b))

private def sqCochain {X : SSet.{0}} {d : ℕ} (c : (C X).X d) : (C X).X (d + 2) :=
  cup (d + 2) c c

private def pullback {X Y : SSet.{0}} (f : X ⟶ Y) : C Y ⟶ C X :=
  (HomologicalComplex.unopFunctor _ _).map (SSet.chainComplexMap f (op F)).op

lemma eval_pullback {X Y : SSet.{0}} (f : X ⟶ Y) {d : ℕ}
    (c : C Y |>.X d) (x : X _⦋d⦌) :
    eval ((pullback f).f d c) x = eval c (f.app _ x) := by
  exact ConcreteCategory.congr_hom
    (congrArg Quiver.Hom.unop (SSet.ι_chainComplexMap_f X Y f (op F) x)) c

lemma sqCochain_pullback {X Y : SSet.{0}} (f : X ⟶ Y) {d : ℕ}
    (c : C Y |>.X d) :
    sqCochain ((pullback f).f d c) = (pullback f).f (d + 2) (sqCochain c) := by
  apply cochain_ext
  intro x
  rw [eval_pullback]
  simp only [sqCochain, cup, eval_ofValues]
  rw [show eval ((pullback f).f d c) = fun x => eval c (f.app _ x) from
    funext (eval_pullback f c), cupValue_pullback]

private abbrev sc (X : SSet.{0}) (d : ℕ) := (C X).sc d

private abbrev Z (X : SSet.{0}) (d : ℕ) := LinearMap.ker (sc X d).g.hom

private abbrev B (X : SSet.{0}) (d : ℕ) := LinearMap.range (sc X d).moduleCatToCycles

private def classIso (X : SSet.{0}) (d : ℕ) :
    ModuleCat.of (ZMod 2) (Z X d ⧸ B X d) ≅ (H d).obj (op X) :=
  (sc X d).moduleCatHomologyIso.symm ≪≫ (K X).homologyUnop d

private def classOf (X : SSet.{0}) (d : ℕ) : ModuleCat.of (ZMod 2) (Z X d) ⟶ (H d).obj (op X) :=
  ModuleCat.ofHom (B X d).mkQ ≫ (classIso X d).hom

lemma classOf_surjective (X : SSet.{0}) (d : ℕ) : Function.Surjective (classOf X d) := by
  apply (ModuleCat.epi_iff_surjective _).mp
  dsimp only [classOf]
  let : Epi (ModuleCat.ofHom (B X d).mkQ) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  infer_instance

lemma classOf_zero_iff (X : SSet.{0}) (d : ℕ) (a : Z X d) :
    classOf X d a = 0 ↔ a ∈ B X d := by
  let e := classIso X d
  have hinj : Function.Injective e.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  change e.hom.hom ((B X d).mkQ a) = 0 ↔ _
  rw [← map_zero e.hom.hom, hinj.eq_iff]
  exact Submodule.Quotient.mk_eq_zero _

private def cyclesPullback {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) :
    ModuleCat.of (ZMod 2) (Z Y d) ⟶ ModuleCat.of (ZMod 2) (Z X d) :=
  (sc Y d).moduleCatCyclesIso.inv ≫ HomologicalComplex.cyclesMap (pullback f) d ≫
    (sc X d).moduleCatCyclesIso.hom

lemma cyclesPullback_val {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) (a : Z Y d) :
    (cyclesPullback f d a).val = (pullback f).f d a.val := by
  let i (T : SSet.{0}) : ModuleCat.of (ZMod 2) (Z T d) ⟶ (C T).X d :=
    (sc T d).moduleCatLeftHomologyData.i
  have e : cyclesPullback f d ≫ i X = i Y ≫ (pullback f).f d := by
    unfold cyclesPullback i
    erw [Category.assoc, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i]
    change (sc Y d).moduleCatCyclesIso.inv ≫
        HomologicalComplex.cyclesMap (pullback f) d ≫ (C X).iCycles d = _
    erw [HomologicalComplex.cyclesMap_i, ← Category.assoc]
    change ((sc Y d).moduleCatCyclesIso.inv ≫ (sc Y d).iCycles) ≫ _ = _
    rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  exact ConcreteCategory.congr_hom e a

lemma homologyUnop_natural {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) :
    HomologicalComplex.homologyMap (pullback f) d ≫ ((K X).homologyUnop d).hom =
    ((K Y).homologyUnop d).hom ≫ (H d).map f.op := by
  have e := congrArg Quiver.Hom.unop
    (HomologicalComplex.homologyOp_hom_naturality (pullback f) d)
  erw [unop_comp, unop_comp, Quiver.Hom.unop_op] at e
  have hm : (HomologicalComplex.opFunctor _ _).map (pullback f).op =
      SSet.chainComplexMap f (op F) := by
    ext i
    rfl
  rw [hm] at e
  exact e.symm

lemma classOf_natural {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) :
    cyclesPullback f d ≫ classOf X d = classOf Y d ≫ (H d).map f.op := by
  have q (T : SSet.{0}) : classOf T d =
      (sc T d).moduleCatCyclesIso.inv ≫ (C T).homologyπ d ≫ ((K T).homologyUnop d).hom := by
    have he := ShortComplex.moduleCatCyclesIso_inv_π (sc T d)
    change (sc T d).moduleCatLeftHomologyData.π ≫ (sc T d).moduleCatHomologyIso.inv ≫
        ((K T).homologyUnop d).hom = (sc T d).moduleCatCyclesIso.inv ≫
        (sc T d).homologyπ ≫ ((K T).homologyUnop d).hom
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ ((K T).homologyUnop d).hom) he.symm).trans
        (Category.assoc _ _ _))
  rw [q, q]
  unfold cyclesPullback
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← HomologicalComplex.homologyπ_naturality_assoc, homologyUnop_natural]
  change (sc Y d).moduleCatCyclesIso.inv ≫ (C Y).homologyπ d ≫
      ((K Y).homologyUnop d).hom ≫ (H d).map f.op = _
  exact (congrArg (fun k => (sc Y d).moduleCatCyclesIso.inv ≫ k)
    (Category.assoc ((C Y).homologyπ d) ((K Y).homologyUnop d).hom ((H d).map f.op))).symm.trans
      (Category.assoc _ _ _).symm

private def CocycleLaw (X : SSet.{0}) (d : ℕ) : Prop :=
  ∀ a : Z X d, sqCochain a.val ∈ Z X (d + 2)

private def sqCycle {X : SSet.{0}} {d : ℕ} (h : CocycleLaw X d) (a : Z X d) : Z X (d + 2) :=
  ⟨sqCochain a.val, h a⟩

private def AddLaw (X : SSet.{0}) (d : ℕ) (h : CocycleLaw X d) : Prop :=
  (∀ a b : Z X d, sqCycle h (a + b) - sqCycle h a - sqCycle h b ∈ B X (d + 2)) ∧
    ∀ a : Z X d, a ∈ B X d → sqCycle h a ∈ B X (d + 2)

lemma sqCycle_pullback {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ)
    (hx : CocycleLaw X d) (hy : CocycleLaw Y d) (a : Z Y d) :
    sqCycle hx (cyclesPullback f d a) = cyclesPullback f (d + 2) (sqCycle hy a) := by
  apply Subtype.ext
  change sqCochain (cyclesPullback f d a).val =
    (cyclesPullback f (d + 2) (sqCycle hy a)).val
  rw [cyclesPullback_val, cyclesPullback_val]
  exact sqCochain_pullback f a.val

private def sqClass {X : SSet.{0}} {d : ℕ} (h : CocycleLaw X d) (ha : AddLaw X d h) :
    (H d).obj (op X) ⟶ (H (d + 2)).obj (op X) := by
  let e := classIso X d
  let v (a : Z X d) := classOf X (d + 2) (sqCycle h a)
  have hadd (a b : Z X d) : v (a + b) = v a + v b := by
    have he := (classOf_zero_iff _ _ _).2 (ha.1 a b)
    change classOf X (d + 2) _ = 0 at he
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at he
    exact he.trans (add_comm _ _)
  let φ : Z X d →+ (H (d + 2)).obj (op X) := AddMonoidHom.mk'
    v hadd
  let ψ : Z X d →ₗ[ZMod 2] (H (d + 2)).obj (op X) := φ.toZModLinearMap 2
  exact e.inv ≫ ModuleCat.ofHom ((B X d).liftQ ψ
    fun a hb => (classOf_zero_iff _ _ _).2 (ha.2 a hb))

lemma sqClass_apply {X : SSet.{0}} {d : ℕ} (h : CocycleLaw X d) (ha : AddLaw X d h)
    (a : Z X d) :
    sqClass h ha (classOf X d a) = classOf X (d + 2) (sqCycle h a) := by
  have he : (classIso X d).inv (classOf X d a) = (B X d).mkQ a := by
    change (classIso X d).inv ((classIso X d).hom ((B X d).mkQ a)) = _
    exact ModuleCat.inv_hom_apply (classIso X d) _
  unfold sqClass
  rw [ModuleCat.comp_apply, he]
  rfl

private def squareNat (d : ℕ) (hc : ∀ X, CocycleLaw X d)
    (ha : ∀ X, AddLaw X d (hc X)) : H d ⟶ H (d + 2) where
  app X := sqClass (hc (unop X)) (ha (unop X))
  naturality {Y X} f := by
    apply ModuleCat.hom_ext
    ext a
    obtain ⟨b, rfl⟩ := classOf_surjective (unop Y) d a
    let g : unop X ⟶ unop Y := f.unop
    change sqClass (hc (unop X)) (ha (unop X)) ((H d).map g.op (classOf _ d b)) =
      (H (d + 2)).map g.op (sqClass (hc (unop Y)) (ha (unop Y)) (classOf _ d b))
    have natural (k : ℕ) (c : Z (unop Y) k) :
        (H k).map g.op (classOf _ k c) = classOf _ k (cyclesPullback g k c) :=
      (ConcreteCategory.congr_hom (classOf_natural g k) c).symm
    rw [natural d, sqClass_apply, sqClass_apply, natural (d + 2), sqCycle_pullback]

lemma eval_add {X : SSet.{0}} {d : ℕ} (a b : (C X).X d) (x : X _⦋d⦌) :
    eval (a + b) x = eval a x + eval b x :=
  map_add ((X.ιChainComplex (R := op F) x).unop.hom) a b

lemma faceValue_add {X : SSet.{0}} {d m : ℕ} (a b : X _⦋d⦌ → ZMod 2)
    (s : Finset (Fin (m + 1))) (x : X _⦋m⦌) :
    faceValue (fun y => a y + b y) s x = faceValue a s x + faceValue b s x := by
  by_cases h : s.card = d + 1 <;> simp [faceValue, h]

lemma cup_add_left {X : SSet.{0}} {r s : ℕ} (m : ℕ)
    (a a' : (C X).X r) (b : (C X).X s) :
    cup m (a + a') b = cup m a b + cup m a' b := by
  apply cochain_ext
  intro x
  simp only [eval_add, cup, eval_ofValues]
  rw [show eval (a + a') = fun y => eval a y + eval a' y from funext (eval_add a a')]
  by_cases h : m ≤ r + s <;> simp [cupValue, h, faceValue_add, add_mul, Finset.sum_add_distrib]

lemma cup_add_right {X : SSet.{0}} {r s : ℕ} (m : ℕ)
    (a : (C X).X r) (b b' : (C X).X s) :
    cup m a (b + b') = cup m a b + cup m a b' := by
  apply cochain_ext
  intro x
  simp only [eval_add, cup, eval_ofValues]
  rw [show eval (b + b') = fun y => eval b y + eval b' y from funext (eval_add b b')]
  by_cases h : m ≤ r + s <;> simp [cupValue, h, faceValue_add, mul_add, Finset.sum_add_distrib]

lemma cup_zero_left {X : SSet.{0}} {r s : ℕ} (m : ℕ) (b : (C X).X s) :
    cup m (0 : (C X).X r) b = 0 := by
  have e := cup_add_left m (0 : (C X).X r) 0 b
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma cup_zero_right {X : SSet.{0}} {r s : ℕ} (m : ℕ) (a : (C X).X r) :
    cup m a (0 : (C X).X s) = 0 := by
  have e := cup_add_right m a (0 : (C X).X s) 0
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

private abbrev delta {X : SSet.{0}} {d : ℕ} (a : (C X).X d) : (C X).X (d + 1) :=
  (C X).d d (d + 1) a

private def CupIdentity (X : SSet.{0}) : Prop :=
  ∀ r s m : ℕ, r ≤ m → s ≤ m → m ≤ r + s →
    ∀ (a : (C X).X r) (b : (C X).X s),
      delta (cup m a b) =
        cup (m + 1) (delta a) b + cup (m + 1) a (delta b) +
          (cup (m + 1) a b + cup (m + 1) b a)

lemma add_self_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have e : (1 + 1 : ZMod 2) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, e, zero_smul]

lemma neg_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zero x)

lemma mem_cycles_iff {X : SSet.{0}} {d : ℕ} (a : (C X).X d) :
    a ∈ Z X d ↔ delta a = 0 := by
  change (C X).d d ((ComplexShape.down ℕ).symm.next d) a = 0 ↔ _
  rw [(ComplexShape.down ℕ).symm.next_eq' (show (ComplexShape.down ℕ).symm.Rel d (d + 1) from rfl)]

lemma delta_zero {X : SSet.{0}} {d : ℕ} (a : Z X d) : delta a.val = 0 :=
  (mem_cycles_iff a.val).1 a.property

lemma cup_cocycle {X : SSet.{0}} (h : CupIdentity X) (d : ℕ) (hd : 2 ≤ d) :
    CocycleLaw X d := by
  intro a
  apply (mem_cycles_iff _).2
  change delta (cup (d + 2) a.val a.val) = 0
  erw [h d d (d + 2) (by omega) (by omega) (by omega)]
  have h0 := delta_zero a
  let v : (C X).X d := a.val
  change delta v = 0 at h0
  change cup (d + 3) (delta v) v + cup (d + 3) v (delta v) +
    (cup (d + 3) v v + cup (d + 3) v v) = 0
  simp only [h0, cup_zero_left, cup_zero_right, add_self_zero]

lemma mem_boundary_iff {X : SSet.{0}} {d : ℕ} (a : Z X (d + 1)) :
    a ∈ B X (d + 1) ↔ ∃ b : (C X).X d, delta b = a.val := by
  have e : (ComplexShape.down ℕ).symm.prev (d + 1) = d :=
    (ComplexShape.down ℕ).symm.prev_eq' (show (ComplexShape.down ℕ).symm.Rel d (d + 1) from rfl)
  constructor
  · rintro ⟨b, hb⟩
    have lift (i : ℕ) (c : (C X).X i) (hi : i = d)
        (hc : (C X).d i (d + 1) c = a.val) : ∃ b : (C X).X d, delta b = a.val := by
      subst i
      exact ⟨c, hc⟩
    exact lift _ b e (congrArg Subtype.val hb)
  · have lift (b : (C X).X ((ComplexShape.down ℕ).symm.prev (d + 1)))
        (h : (C X).d _ (d + 1) b = a.val) : a ∈ B X (d + 1) :=
      ⟨b, Subtype.ext h⟩
    rw [e] at lift
    rintro ⟨b, hb⟩
    exact lift b hb

lemma delta_add {X : SSet.{0}} {d : ℕ} (a b : (C X).X d) :
    delta (a + b) = delta a + delta b :=
  map_add ((C X).d d (d + 1)).hom a b

lemma delta_delta {X : SSet.{0}} {d : ℕ} (b : (C X).X d) :
    delta (delta b) = 0 := by
  exact ConcreteCategory.congr_hom ((C X).d_comp_d d (d + 1) (d + 2)) b

lemma cup_add_law {X : SSet.{0}} (h : CupIdentity X) (d : ℕ) (hd : 3 ≤ d) :
    AddLaw X d (cup_cocycle h d (by omega)) := by
  constructor
  · intro a b
    apply (mem_boundary_iff _).2
    refine ⟨cup (d + 1) a.val b.val, ?_⟩
    erw [h d d (d + 1) (by omega) (by omega) (by omega)]
    let u : (C X).X d := a.val
    let v : (C X).X d := b.val
    have hu : delta u = 0 := delta_zero a
    have hv : delta v = 0 := delta_zero b
    change cup (d + 2) (delta u) v + cup (d + 2) u (delta v) +
      (cup (d + 2) u v + cup (d + 2) v u) =
      cup (d + 2) (u + v) (u + v) - cup (d + 2) u u - cup (d + 2) v v
    simp only [hu, hv, cup_zero_left, cup_zero_right, zero_add]
    rw [cup_add_left, cup_add_right, cup_add_right]
    abel
  · cases d with
    | zero => omega
    | succ d =>
      intro a ha
      obtain ⟨b, hb⟩ := (mem_boundary_iff a).1 ha
      apply (mem_boundary_iff _).2
      refine ⟨cup (d + 2) b a.val + cup (d + 2) b b, ?_⟩
      change delta (_ + _) = cup (d + 3) a.val a.val
      erw [delta_add, h d (d + 1) (d + 2) (by omega) (by omega) (by omega),
        h d d (d + 2) (by omega) (by omega) (by omega)]
      simp only [hb, delta_zero, cup_zero_right, add_zero, add_self_zero]
      rw [show cup (d + 3) a.val b + cup (d + 3) b a.val =
        cup (d + 3) b a.val + cup (d + 3) a.val b from add_comm _ _]
      let u : (C X).X (d + 3) := cup (d + 3) a.val a.val
      let v : (C X).X (d + 3) := cup (d + 3) b a.val + cup (d + 3) a.val b
      change u + v + v = u
      rw [add_assoc, add_self_zero, add_zero]

/-- The bar simplicial set of the additive group of order two, written as
vertex labels modulo common translation with the first label fixed at zero. -/
private def bar : SSet.{0} where
  obj Δ := {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
  map f := ↾fun v => ⟨fun i =>
    v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
  map_id A := by
    ext v i
    change v.val i - v.val 0 = v.val i
    rw [v.property, sub_zero]
  map_comp f g := by
    ext v i
    dsimp
    abel

private def generator (d : ℕ) : bar _⦋d⦌ :=
  ⟨fun j => (j.val : ZMod 2), by simp⟩

lemma generator_succ_ne (d : ℕ) (i : Fin d) :
    (generator d).val i.castSucc ≠ (generator d).val i.succ := by
  change (i.val : ZMod 2) ≠ ((i.val + 1 : ℕ) : ZMod 2)
  simp

lemma eq_generator_of_adjacent (d : ℕ) (v : bar _⦋d⦌)
    (h : ∀ i : Fin d, v.val i.castSucc ≠ v.val i.succ) : v = generator d := by
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact v.property
  | succ i hi =>
    have hne := h i
    have hg := generator_succ_ne d i
    change v.val i.castSucc = (generator d).val i.castSucc at hi
    rw [hi] at hne
    exact (show ∀ x y z : ZMod 2, x ≠ y → x ≠ z → y = z by decide) _ _ _ hne hg

lemma bar_degenerate_iff_adjacent (d : ℕ) (v : bar _⦋d + 1⦌) :
    v ∈ bar.degenerate (d + 1) ↔ ∃ i : Fin (d + 1), v.val i.castSucc = v.val i.succ := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  constructor
  · rintro ⟨i, u, rfl⟩
    refine ⟨i, ?_⟩
    change u.val (i.predAbove i.castSucc) - _ = u.val (i.predAbove i.succ) - _
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  · rintro ⟨i, hi⟩
    refine ⟨i, bar.δ i.castSucc v, ?_⟩
    apply Subtype.ext
    funext j
    change (v.val (i.castSucc.succAbove (i.predAbove j)) - _) -
      (v.val (i.castSucc.succAbove (i.predAbove 0)) - _) = v.val j
    rw [sub_sub_sub_cancel_right]
    have h0 : v.val (i.castSucc.succAbove (i.predAbove 0)) = 0 := by
      by_cases hz : (0 : Fin (d + 2)) = i.castSucc
      · have hz' := congrArg (fun j => i.castSucc.succAbove (i.predAbove j)) hz
        rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self] at hz'
        rw [hz', ← hi]
        exact (congrArg v.val hz.symm).trans v.property
      · rw [Fin.succAbove_predAbove hz]
        exact v.property
    rw [h0, sub_zero]
    by_cases h₁ : j = i.castSucc
    · subst j
      rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, hi]
    · rw [Fin.succAbove_predAbove h₁]

lemma generator_nondegenerate (d : ℕ) : generator d ∈ bar.nonDegenerate d := by
  cases d with
  | zero => simp
  | succ d =>
    by_contra h
    obtain ⟨i, hi⟩ := (bar_degenerate_iff_adjacent d _).1
      ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 h)
    exact generator_succ_ne _ i hi

lemma eq_generator_of_nondegenerate {d : ℕ} {v : bar _⦋d⦌} (h : v ∈ bar.nonDegenerate d) :
    v = generator d := by
  apply eq_generator_of_adjacent
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d =>
    intro i hi
    exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1
      ((bar_degenerate_iff_adjacent d v).2 ⟨i, hi⟩) h

lemma generator_δ_val (d : ℕ) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (bar.δ i (generator (d + 1))).val j =
      ((i.succAbove j).val : ZMod 2) - ((i.succAbove 0).val : ZMod 2) := rfl

lemma generator_face_left (d : ℕ) : bar.δ 0 (generator (d + 1)) = generator d := by
  apply Subtype.ext
  funext j
  rw [generator_δ_val, Fin.succAbove_zero_apply, Fin.succAbove_zero_apply]
  change ((j.val + 1 : ℕ) : ZMod 2) - 1 = (j.val : ZMod 2)
  simp

lemma generator_face_right (d : ℕ) :
    bar.δ (Fin.last (d + 1)) (generator (d + 1)) = generator d := by
  apply Subtype.ext
  funext j
  rw [generator_δ_val, Fin.succAbove_last_apply, Fin.succAbove_last_apply]
  change (j.val : ZMod 2) - 0 = _
  simp [generator]

lemma generator_face_inner (d : ℕ) (i : Fin (d + 2))
    (h0 : i ≠ 0) (hN : i ≠ Fin.last (d + 1)) :
    bar.δ i (generator (d + 1)) ∈ bar.degenerate d := by
  cases d with
  | zero => fin_cases i <;> contradiction
  | succ d =>
    let j : Fin (d + 1) := ⟨i.val - 1, by
      have hi : i.val < d + 2 := by
        have h := Fin.val_ne_of_ne hN
        simp at h
        omega
      omega⟩
    apply (bar_degenerate_iff_adjacent d _).2
    refine ⟨j, ?_⟩
    have hpos : 0 < i.val := Fin.pos_iff_ne_zero.2 h0
    have hj : j.val + 1 = i.val := by dsimp [j]; omega
    rw [generator_δ_val, generator_δ_val,
      Fin.succAbove_of_castSucc_lt i j.castSucc (by change j.val < i.val; omega),
      Fin.succAbove_of_le_castSucc i j.succ (by change i.val ≤ j.val + 1; omega)]
    change (j.val : ZMod 2) - _ = ((j.val + 1 + 1 : ℕ) : ZMod 2) - _
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, add_self_zero, add_zero]

private abbrev barN := bar.normalizedChainComplex (op F)

lemma signedF2 {M N : (ModuleCat (ZMod 2))ᵒᵖ} (a : M ⟶ N) (j : ℕ) :
    (-1 : ℤ) ^ j • a = a := by
  have hneg : -a = a := by
    apply Quiver.Hom.unop_inj
    rw [unop_neg]
    apply ModuleCat.hom_ext
    ext x
    exact neg_self (a.unop x)
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, ih, neg_one_zsmul, hneg]

lemma bar_d_zero (d : ℕ) : barN.d (d + 1) d = 0 := by
  apply SSet.normalizedChainComplex_hom_ext bar
  intro x hx
  rw [eq_generator_of_nondegenerate hx, comp_zero, SSet.ιNormalizedChainComplex_d]
  have hsub : ({0, Fin.last (d + 1)} : Finset (Fin (d + 2))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun i _ hi => by
    have h0 : i ≠ 0 := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have hN : i ≠ Fin.last (d + 1) := fun h => hi (h ▸ Finset.mem_insert_of_mem (by simp))
    rw [SSet.ιNormalizedChainComplex_eq_zero bar _ (generator_face_inner d i h0 hN), smul_zero])]
  rw [Finset.sum_pair (by simp), generator_face_left, generator_face_right,
    signedF2, signedF2]
  apply Quiver.Hom.unop_inj
  rw [unop_add, unop_zero]
  apply ModuleCat.hom_ext
  ext y
  exact add_self_zero _

lemma bar_d_zero_all (i j : ℕ) : barN.d i j = 0 := by
  by_cases hj : (ComplexShape.down ℕ).Rel i j
  · change j + 1 = i at hj
    subst i
    exact bar_d_zero j
  · exact barN.shape i j hj

private def barProjection (d : ℕ) : barN.X d ⟶ op F :=
  (bar.isColimitCofanNormalizedChainComplex (op F) d).desc
    (Cofan.mk (op F) fun _ => 𝟙 (op F))

lemma bar_incl_projection (d : ℕ) (x : bar _⦋d⦌) (hx : x ∈ bar.nonDegenerate d) :
    bar.ιNormalizedChainComplex x ≫ barProjection d = 𝟙 _ :=
  (bar.isColimitCofanNormalizedChainComplex (op F) d).fac _ ⟨⟨x, hx⟩⟩

private def barDegreeIso (d : ℕ) : barN.X d ≅ op F where
  hom := barProjection d
  inv := bar.ιNormalizedChainComplex (generator d)
  hom_inv_id := by
    apply SSet.normalizedChainComplex_hom_ext bar
    intro x hx
    rw [← Category.assoc, bar_incl_projection d x hx, Category.id_comp, Category.comp_id,
      eq_generator_of_nondegenerate hx]
  inv_hom_id := bar_incl_projection d _ (generator_nondegenerate d)

private def barHLine (d : ℕ) : (H d).obj (op bar) ≅ F := by
  let S := barN.sc d
  have hS₁ : S.f = 0 := bar_d_zero_all _ _
  have hS₂ : S.g = 0 := bar_d_zero_all _ _
  let e : barN.homology d ≅ barN.X d :=
    (S.asIsoHomologyπ hS₁).symm ≪≫ S.cyclesIsoX₂ hS₂
  exact (((bar.homotopyEquivNormalizedChainComplex (op F)).toHomologyIso d) ≪≫
    e ≪≫ barDegreeIso d).symm.unop

private def barValues (d : ℕ) (x : bar _⦋d⦌) : ZMod 2 := by
  classical
  exact if x = generator d then 1 else 0

private def barCochain (d : ℕ) : (C bar).X d :=
  ((bar.toNormalizedChainComplex (op F)).f d).unop ((barProjection d).unop (1 : ZMod 2))

lemma barCochain_eval (d : ℕ) (x : bar _⦋d⦌) :
    eval (barCochain d) x = barValues d x := by
  have he : eval (barCochain d) x =
      (bar.ιNormalizedChainComplex x ≫ barProjection d).unop (1 : ZMod 2) := rfl
  rw [he, barValues]
  by_cases hx : x ∈ bar.nonDegenerate d
  · rw [bar_incl_projection d x hx, if_pos (eq_generator_of_nondegenerate hx)]
    rfl
  · have HD := (SSet.mem_degenerate_iff_notMem_nonDegenerate bar x).2 hx
    rw [SSet.ιNormalizedChainComplex_eq_zero bar x HD, zero_comp,
      if_neg (fun (e : x = generator d) => hx (e.symm ▸ generator_nondegenerate d))]
    rfl

lemma barCochain_cycle (d : ℕ) : barCochain d ∈ Z bar d := by
  apply (mem_cycles_iff _).2
  let q := bar.toNormalizedChainComplex (op F)
  have he : (K bar).d (d + 1) d ≫ q.f d = 0 := by
    rw [← q.comm, bar_d_zero, comp_zero]
  have hf := congrArg Quiver.Hom.unop he
  rw [unop_comp, unop_zero] at hf
  exact ConcreteCategory.congr_hom hf ((barProjection d).unop (1 : ZMod 2))

lemma barCochain_not_boundary (d : ℕ) :
    (⟨barCochain (d + 1), barCochain_cycle (d + 1)⟩ : Z bar (d + 1)) ∉ B bar (d + 1) := by
  intro h
  obtain ⟨b, hb⟩ := (mem_boundary_iff _).1 h
  change delta b = barCochain (d + 1) at hb
  let j := bar.fromNormalizedChainComplex (op F)
  let q := bar.toNormalizedChainComplex (op F)
  have h₀ : j.f (d + 1) ≫ (K bar).d (d + 1) d = 0 := by
    rw [j.comm, bar_d_zero, zero_comp]
  have hf := congrArg Quiver.Hom.unop h₀
  rw [unop_comp, unop_zero] at hf
  have h₁ : (j.f (d + 1)).unop (delta b) = 0 := ConcreteCategory.congr_hom hf b
  have h₂ := congrArg Quiver.Hom.unop
    (bar.fromNormalizedChainComplex_f_toNormalizedChainComplex_f (op F) (d + 1))
  rw [unop_comp, unop_id] at h₂
  rw [hb] at h₁
  have h₃ : (barProjection (d + 1)).unop (1 : ZMod 2) = 0 := by
    rw [← h₁]
    exact (ConcreteCategory.congr_hom h₂ ((barProjection (d + 1)).unop (1 : ZMod 2))).symm
  have h₄ := ConcreteCategory.congr_hom
    (congrArg Quiver.Hom.unop
      (bar_incl_projection (d + 1) _ (generator_nondegenerate (d + 1)))) (1 : ZMod 2)
  change (bar.ιNormalizedChainComplex (R := op F) (generator (d + 1))).unop
    ((barProjection (d + 1)).unop (1 : ZMod 2)) = 1 at h₄
  rw [h₃, map_zero] at h₄
  exact zero_ne_one h₄

/-- The parity-split cup formula satisfies its differential identity. -/
def H1 : Prop := ∀ X : SSet.{0}, CupIdentity X

/-- The bar square has zero value on degenerate simplices. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ x : bar _⦋d + 2⦌, x ≠ generator (d + 2) →
    cupValue (barValues d) (barValues d) x = 0

/-- The coefficient of the alternating simplex in the bar square. -/
def H3 : Prop :=
  ∀ d : ℕ, 3 ≤ d → cupValue (barValues d) (barValues d) (generator (d + 2)) =
    ((d.choose 2 : ℕ) : ZMod 2)

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ d hd hodd
  let h := cup_cocycle (h₁ bar) d (by omega)
  let a : Z bar d := ⟨barCochain d, barCochain_cycle d⟩
  let s := squareNat d (fun X => cup_cocycle (h₁ X) d (by omega))
    (fun X => cup_add_law (h₁ X) d hd)
  refine ⟨s, ?_⟩
  change s.app (op bar) ≠ 0
  intro hz
  have hz' := ConcreteCategory.congr_hom hz (classOf bar d a)
  change sqClass h (cup_add_law (h₁ bar) d hd) (classOf bar d a) = 0 at hz'
  rw [sqClass_apply] at hz'
  apply barCochain_not_boundary (d + 1)
  have e : sqCycle h a = ⟨barCochain (d + 2), barCochain_cycle (d + 2)⟩ := by
    apply Subtype.ext
    apply cochain_ext
    intro x
    change eval (sqCochain (barCochain d)) x = eval (barCochain (d + 2)) x
    unfold sqCochain cup
    simp only [eval_ofValues, funext (barCochain_eval d), barCochain_eval]
    classical
    by_cases hx : x = generator (d + 2)
    · subst x
      rw [h₃ d hd]
      change ((d.choose 2 : ℕ) : ZMod 2) = ite _ _ _
      rw [if_pos rfl, ← ZMod.natCast_mod, hodd, Nat.cast_one]
    · rw [h₂ d x hx]
      simp only [barValues, if_neg hx]
  rw [← e]
  exact (classOf_zero_iff _ _ _).1 hz'

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1
