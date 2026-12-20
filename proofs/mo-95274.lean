import OMAStatements.S_mo_95274
import Mathlib

-- Problem: mo-95274
-- Upstream: https://mathoverflow.net/questions/95274
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_95274
open OMA.S_mo_95274
local instance (G : Grp) : Group G.Carrier :=
  letI : Mul G.Carrier := ⟨G.mul⟩
  letI : One G.Carrier := ⟨G.one⟩
  letI : Inv G.Carrier := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.inv_mul_cancel

variable {G : Grp} {H : SubGrp G} {S : Type} (A : LeftAction G H S)

lemma ceq (G : Grp) (H : SubGrp G) : Equivalence (CosetRel G H) := by
  change Equivalence (fun x y : G.Carrier => H.mem (y⁻¹ * x))
  constructor
  · intro x
    simpa using (show H.mem (1 : G.Carrier) from H.one_mem)
  · intro x y h
    simpa using (show H.mem ((y⁻¹ * x)⁻¹) from H.inv_mem _ h)
  · intro x y z h k
    simpa [mul_assoc] using (show H.mem (z⁻¹ * y * (y⁻¹ * x)) from H.mul_mem _ _ k h)

lemma beq : Equivalence (Rel G H S A) := by
  constructor
  · intro p
    exact ⟨1, H.one_mem, (by change p.1 = p.1 * (1 : G.Carrier)⁻¹; simp), (A.act_one _).symm⟩
  · rintro ⟨x,s⟩ ⟨y,t⟩ ⟨h,hh,hy,ht⟩
    change y = x * h⁻¹ at hy
    change t = A.act h hh s at ht
    subst y t
    refine ⟨h⁻¹,H.inv_mem h hh,?_,?_⟩
    · change x = x * h⁻¹ * h⁻¹⁻¹
      simp
    · change s = A.act h⁻¹ _ (A.act h hh s)
      rw [← A.act_mul]
      exact (A.act_one s).symm.trans (by congr 1; exact (G.inv_mul_cancel h).symm)
  · rintro ⟨x,s⟩ ⟨y,t⟩ ⟨z,u⟩ ⟨h,hh,hy,ht⟩ ⟨k,hk,hz,hu⟩
    refine ⟨k*h,H.mul_mem _ _ hk hh,?_,?_⟩
    · change y = x * h⁻¹ at hy
      change z = y * k⁻¹ at hz
      change z = x * (k*h)⁻¹
      rw [hz, hy, mul_assoc, mul_inv_rev]
    · exact hu.trans ((congrArg (A.act k hk) ht).trans (A.act_mul _ _ hk hh _).symm)

lemma exactQ {X : Type} {r : X → X → Prop} (e : Equivalence r) {x y : X}
    (h : Quot.mk r x = Quot.mk r y) : r x y :=
  @Quotient.exact X ⟨r,e⟩ x y h

lemma twist (g h : G.Carrier) (hh : H.mem h) (s : S) :
    mkBundle G H S A (g*h) s = mkBundle G H S A g (A.act h hh s) :=
  Quot.sound (show Rel G H S A (g*h,s) (g,A.act h hh s) from
    ⟨h,hh,by change g = g*h*h⁻¹; simp,rfl⟩)

lemma uniq (g : G.Carrier) : Function.Injective (mkBundle G H S A g) := by
  intro s t e
  obtain ⟨h,hh,hg,ht⟩ := exactQ (beq A) e
  change g = g * h⁻¹ at hg
  have he : h = 1 := inv_eq_one.mp (mul_left_cancel (hg.symm.trans (mul_one g).symm))
  subst h
  exact (ht.trans (A.act_one s)).symm

lemma coord (g : G.Carrier) (p : AssocBundle G H S A)
    (pr : AssocBundle G H S A → CosetSpace G H)
    (hp : ∀ x s, pr (mkBundle G H S A x s) = mkCoset G H x)
    (e : pr p = mkCoset G H g) : ∃ s, mkBundle G H S A g s = p := by
  induction p using Quot.inductionOn with
  | _ q =>
    obtain ⟨x,s⟩ := q
    have hh := exactQ (ceq G H) ((hp x s).symm.trans e)
    change H.mem (g⁻¹*x) at hh
    refine ⟨A.act (g⁻¹*x) hh s, (twist A g _ hh s).symm.trans ?_⟩
    simp [mkBundle]
    rfl

def liftB {Y : Type} (f : G.Carrier × S → Y)
    (hf : ∀ g s h hh, f (g * h⁻¹, A.act h hh s) = f (g,s)) :
    AssocBundle G H S A → Y :=
  Quot.lift f (by
    rintro ⟨x,s⟩ ⟨y,t⟩ ⟨h,hh,hy,ht⟩
    change y = x * h⁻¹ at hy
    change t = A.act h hh s at ht
    subst y t
    exact (hf x s h hh).symm)

def leftB : GroupAction G (AssocBundle G H S A) where
  act g := liftB A (fun p => mkBundle G H S A (g*p.1) p.2) (by
    intro x s h hh
    change mkBundle G H S A (g*(x*h⁻¹)) _ = _
    rw [← mul_assoc]
    exact (Quot.sound (show Rel G H S A (g*x,s) (g*x*h⁻¹,A.act h hh s) from
      ⟨h,hh,rfl,rfl⟩)).symm)
  act_one := by
    intro p
    induction p using Quot.inductionOn with
    | _ q =>
      change mkBundle G H S A (1*q.1) q.2 = _
      rw [one_mul]; rfl
  act_mul := by
    intro g k p
    induction p using Quot.inductionOn with
    | _ q =>
      change mkBundle G H S A (g*k*q.1) q.2 = _
      rw [mul_assoc]; rfl

def leftC (G : Grp) (H : SubGrp G) : GroupAction G (CosetSpace G H) where
  act g := Quot.lift (fun x => mkCoset G H (g*x)) (by
    intro x y h
    apply Quot.sound
    change H.mem ((g*y)⁻¹ * (g*x))
    change H.mem (y⁻¹*x) at h
    simpa [mul_assoc] using h)
  act_one := by
    intro p
    induction p using Quot.inductionOn with
    | _ x => exact congrArg (mkCoset G H) (one_mul x)
  act_mul := by
    intro g k p
    induction p using Quot.inductionOn with
    | _ x => exact congrArg (mkCoset G H) (mul_assoc g k x)

def base : AssocBundle G H S A → CosetSpace G H :=
  liftB A (fun p => mkCoset G H p.1) (by
    intro g s h hh
    apply Quot.sound
    change H.mem (g⁻¹*(g*h⁻¹))
    simpa using (show H.mem h⁻¹ from H.inv_mem h hh))

theorem part0 : ∀ (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S),
      Equivalence (Rel G H S act) ∧
      Equivalence (CosetRel G H) ∧
      (∀ (Y : Type) (f : G.Carrier × S → Y),
        (∀ g s h hh, f (G.mul g (G.inv h), act.act h hh s) = f (g, s)) →
        ∃ (fbar : AssocBundle G H S act → Y),
          (∀ g s, fbar (mkBundle G H S act g s) = f (g, s)) ∧
          (∀ (fbar' : AssocBundle G H S act → Y),
            (∀ g s, fbar' (mkBundle G H S act g s) = f (g, s)) → fbar' = fbar)) ∧
      (∃ (gAct : GroupAction G (AssocBundle G H S act))
         (cosetAct : GroupAction G (CosetSpace G H))
         (proj : AssocBundle G H S act → CosetSpace G H),
        (∀ g' g s, gAct.act g' (mkBundle G H S act g s) = mkBundle G H S act (G.mul g' g) s) ∧
        (∀ g' g, cosetAct.act g' (mkCoset G H g) = mkCoset G H (G.mul g' g)) ∧
        (∀ g s, proj (mkBundle G H S act g s) = mkCoset G H g) ∧
        (∀ g' p, proj (gAct.act g' p) = cosetAct.act g' (proj p)) ∧
        (∃ (fromFiber : { p : AssocBundle G H S act // proj p = mkCoset G H G.one } → S),
          (∀ s (hs : proj (mkBundle G H S act G.one s) = mkCoset G H G.one),
            fromFiber ⟨mkBundle G H S act G.one s, hs⟩ = s) ∧
          (∀ p, mkBundle G H S act G.one (fromFiber p) = p.1) ∧
          (∀ h hh p (hp : proj (gAct.act h p.1) = mkCoset G H G.one),
            fromFiber ⟨gAct.act h p.1, hp⟩ = act.act h hh (fromFiber p))) ∧
        (∀ (Y : Type) (yAct : GroupAction G Y) (φ : S → Y),
          (∀ h hh s, φ (act.act h hh s) = yAct.act h (φ s)) →
          ∃ (Φ : AssocBundle G H S act → Y),
            (∀ g p, Φ (gAct.act g p) = yAct.act g (Φ p)) ∧
            (∀ s, Φ (mkBundle G H S act G.one s) = φ s) ∧
            (∀ (Φ' : AssocBundle G H S act → Y),
              (∀ g p, Φ' (gAct.act g p) = yAct.act g (Φ' p)) →
              (∀ s, Φ' (mkBundle G H S act G.one s) = φ s) →
              Φ' = Φ)) ∧
        (∀ (atlas : LocalSectionAtlas G H),
          ∃ (h : (i j : atlas.Idx) → (x : CosetSpace G H) →
                atlas.openSet i x → atlas.openSet j x → { g : G.Carrier // H.mem g })
            (triv : (i : atlas.Idx) →
                { x : CosetSpace G H // atlas.openSet i x } × S →
                { p : AssocBundle G H S act // atlas.openSet i (proj p) })
            (invTriv : (i : atlas.Idx) →
                { p : AssocBundle G H S act // atlas.openSet i (proj p) } →
                { x : CosetSpace G H // atlas.openSet i x } × S),
            (∀ i j x hi hj,
              (h j i x hj hi).1 =
                G.mul (G.inv (atlas.sectionMap j ⟨x, hj⟩)) (atlas.sectionMap i ⟨x, hi⟩)) ∧
            (∀ i x hi, (h i i x hi hi).1 = G.one) ∧
            (∀ i j x hi hj, G.mul (h i j x hi hj).1 (h j i x hj hi).1 = G.one) ∧
            (∀ i j k x hi hj hk,
              G.mul (h k j x hk hj).1 (h j i x hj hi).1 = (h k i x hk hi).1) ∧
            (∀ i x s, (triv i (x, s)).1 = mkBundle G H S act (atlas.sectionMap i x) s) ∧
            (∀ i u, invTriv i (triv i u) = u) ∧
            (∀ i q, triv i (invTriv i q) = q) ∧
            (∀ i j x hi hj s (hq : atlas.openSet j (proj (triv i (⟨x, hi⟩, s)).1)),
              invTriv j ⟨(triv i (⟨x, hi⟩, s)).1, hq⟩ =
                (⟨x, hj⟩, act.act (h j i x hj hi).1 (h j i x hj hi).2 s)))) := by
  intro G H S A
  refine ⟨beq A, ceq G H, ?_, leftB A, leftC G H, base A, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro Y f hf
    refine ⟨liftB A f hf, fun _ _ => rfl, ?_⟩
    intro f' h
    funext p
    induction p using Quot.inductionOn with
    | _ q => exact h q.1 q.2
  · intro g p
    induction p using Quot.inductionOn
    rfl
  · let T := {p // base A p = mkCoset G H G.one}
    have ex (p : T) := coord A G.one p.val (base A) (fun _ _ => rfl) p.property
    choose f hf using ex
    refine ⟨f, fun s hs => uniq A G.one (hf ⟨_,hs⟩), hf, ?_⟩
    intro h hh p hp
    apply uniq A G.one
    rw [hf, ← twist A G.one h hh]
    change (leftB A).act h p.val = _
    rw [← hf p]
    change mkBundle G H S A (h*1) (f p) = mkBundle G H S A (1*h) (f p)
    simp
  · intro Y B φ hφ
    let f := fun p : G.Carrier × S => B.act p.1 (φ p.2)
    have hf : ∀ g s h hh, f (g*h⁻¹,A.act h hh s) = f (g,s) := by
      intro g s h hh
      change B.act (g*h⁻¹) (φ _) = B.act g (φ s)
      rw [hφ, ← B.act_mul]
      exact congrArg (fun x => B.act x (φ s)) (inv_mul_cancel_right g h)
    refine ⟨liftB A f hf, ?_, fun s => B.act_one _, ?_⟩
    · intro g p
      induction p using Quot.inductionOn with
      | _ q => exact B.act_mul g q.1 (φ q.2)
    · intro b hb he
      funext p
      induction p using Quot.inductionOn with
      | _ q =>
        have e := hb q.1 (mkBundle G H S A G.one q.2)
        rw [he] at e
        change b (mkBundle G H S A (q.1*1) q.2) = _ at e
        rw [mul_one] at e
        exact e
  · intro L
    let h := fun (i j : L.Idx) (x : CosetSpace G H) (hi : L.openSet i x)
        (hj : L.openSet j x) => (⟨(L.sectionMap i ⟨x,hi⟩)⁻¹ * L.sectionMap j ⟨x,hj⟩,
          exactQ (ceq G H) ((L.section_proj j ⟨x,hj⟩).trans
            (L.section_proj i ⟨x,hi⟩).symm)⟩ : {g // H.mem g})
    let T := fun i => {p // L.openSet i (base A p)}
    let X := fun i => {x // L.openSet i x}
    let t (i) (u : X i × S) : T i :=
      ⟨mkBundle G H S A (L.sectionMap i u.1) u.2,
        Eq.mpr (congrArg (L.openSet i) (L.section_proj i u.1)) u.1.property⟩
    have ex (i) (p : T i) := coord A (L.sectionMap i ⟨base A p.val,p.property⟩)
      p.val (base A) (fun _ _ => rfl) (L.section_proj i ⟨base A p.val,p.property⟩).symm
    choose f hf using ex
    let v (i) (p : T i) : X i × S := (⟨base A p.val,p.property⟩,f i p)
    have right (i) (p : T i) : t i (v i p) = p := Subtype.ext (hf i p)
    have inj (i) : Function.Injective (t i) := by
      rintro ⟨x,s⟩ ⟨y,r⟩ e
      have eq := congrArg (fun p : T i => base A p.val) e
      have xy : x = y := Subtype.ext (((L.section_proj i x).symm.trans eq).trans (L.section_proj i y))
      subst y
      exact congrArg (Prod.mk x) (uniq A (L.sectionMap i x) (congrArg Subtype.val e))
    refine ⟨h,t,v,fun _ _ _ _ _ => rfl,?_,?_,?_,fun _ _ _ => rfl,
      fun i u => inj i (right i (t i u)),right,?_⟩
    · intro i x hi
      exact inv_mul_cancel _
    · intro i j x hi hj
      change (_⁻¹ * _) * (_⁻¹ * _) = (1 : G.Carrier)
      simp [mul_assoc]
    · intro i j k x hi hj hk
      change (_⁻¹ * _) * (_⁻¹ * _) = (_⁻¹ * _ : G.Carrier)
      simp [mul_assoc]
    · intro i j x hi hj s hq
      apply inj j
      rw [right]
      apply Subtype.ext
      refine Eq.trans ?_ (twist A (L.sectionMap j ⟨x,hj⟩) _ (h j i x hj hi).property s)
      change mkBundle G H S A (L.sectionMap i ⟨x,hi⟩) s =
        mkBundle G H S A (L.sectionMap j ⟨x,hj⟩ *
          ((L.sectionMap j ⟨x,hj⟩)⁻¹ * L.sectionMap i ⟨x,hi⟩)) s
      simp

lemma homExt {R B : CRing} (f g : OMA.S_mo_95274.RingHom R B)
    (e : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext e

theorem part1 : ∀ (G : Grp) (H : SubGrp G) (A : CRing) (ract : RingAction G H A),
      ∃ (AH : CRing) (incl : RingHom AH A),
        (∀ x y, incl.toFun x = incl.toFun y → x = y) ∧
        (∀ a, (∃ x, incl.toFun x = a) ↔ ∀ h hh, ract.act h hh a = a) ∧
        (∀ (R : CRing) (f : RingHom R A),
          (∀ h hh r, ract.act h hh (f.toFun r) = f.toFun r) →
          ∃ (g : RingHom R AH),
            (∀ r, incl.toFun (g.toFun r) = f.toFun r) ∧
            (∀ (g' : RingHom R AH),
              (∀ r, incl.toFun (g'.toFun r) = f.toFun r) → g' = g)) := by
  intro G H B a
  let T := {x : B.Carrier // ∀ h hh, a.act h hh x = x}
  let C : CRing := {
    Carrier := T
    zero := ⟨_,a.act_zero⟩
    one := ⟨_,a.act_one_ring⟩
    add := fun x y => ⟨B.add x.val y.val, fun h hh => by
      rw [a.act_add,x.property h hh,y.property h hh]⟩
    neg := fun x => ⟨B.neg x.val, fun h hh => by rw [a.act_neg,x.property h hh]⟩
    mul := fun x y => ⟨B.mul x.val y.val, fun h hh => by
      rw [a.act_mul_ring,x.property h hh,y.property h hh]⟩
    add_assoc := fun x y z => Subtype.ext (B.add_assoc x.val y.val z.val)
    zero_add := fun x => Subtype.ext (B.zero_add x.val)
    add_neg := fun x => Subtype.ext (B.add_neg x.val)
    add_comm := fun x y => Subtype.ext (B.add_comm x.val y.val)
    mul_assoc := fun x y z => Subtype.ext (B.mul_assoc x.val y.val z.val)
    one_mul := fun x => Subtype.ext (B.one_mul x.val)
    mul_comm := fun x y => Subtype.ext (B.mul_comm x.val y.val)
    left_distrib := fun x y z => Subtype.ext (B.left_distrib x.val y.val z.val) }
  refine ⟨C, ⟨fun x : T => x.val,rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,
    fun _ _ e => Subtype.ext e, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨y,rfl⟩
      exact (show T from y).property
    · intro hx
      exact ⟨(⟨x,hx⟩ : T),rfl⟩
  · intro R f hf
    refine ⟨⟨fun x => (⟨f.toFun x, fun h hh => hf h hh x⟩ : T),
      Subtype.ext f.map_zero, Subtype.ext f.map_one,
      fun x y => Subtype.ext (f.map_add x y),fun x => Subtype.ext (f.map_neg x),
      fun x y => Subtype.ext (f.map_mul x y)⟩,fun _ => rfl,?_⟩
    exact fun g hg => homExt _ _ (fun x => Subtype.ext (hg x))

theorem part2 : ∀ (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S) (R : CRing),
      ∃ (toInv : (AssocBundle G H S act → R.Carrier) →
            { F : G.Carrier × S → R.Carrier //
              ∀ h hh g s, F (G.mul g (G.inv h), act.act h hh s) = F (g, s) })
        (fromInv : { F : G.Carrier × S → R.Carrier //
              ∀ h hh g s, F (G.mul g (G.inv h), act.act h hh s) = F (g, s) } →
            (AssocBundle G H S act → R.Carrier)),
        (∀ φ g s, (toInv φ).1 (g, s) = φ (mkBundle G H S act g s)) ∧
        (∀ φ, fromInv (toInv φ) = φ) ∧
        (∀ F, toInv (fromInv F) = F) ∧
        (∀ φ₁ φ₂ g s,
          (toInv (fun p => R.add (φ₁ p) (φ₂ p))).1 (g, s) =
            R.add ((toInv φ₁).1 (g, s)) ((toInv φ₂).1 (g, s))) ∧
        (∀ φ₁ φ₂ g s,
          (toInv (fun p => R.mul (φ₁ p) (φ₂ p))).1 (g, s) =
            R.mul ((toInv φ₁).1 (g, s)) ((toInv φ₂).1 (g, s))) := by
  intro G H S A R
  refine ⟨fun φ => ⟨fun p => φ (mkBundle G H S A p.1 p.2),?_⟩,
    fun F => liftB A F.val (fun g s h hh => F.property h hh g s),
    fun _ _ _ => rfl,?_,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  · intro h hh g s
    exact congrArg φ (Quot.sound (show Rel G H S A (g,s) (g*h⁻¹,A.act h hh s)
      from ⟨h,hh,rfl,rfl⟩)).symm
  · intro φ
    funext p
    induction p using Quot.inductionOn
    rfl

local instance (B : CRing) : CommRing B.Carrier :=
  letI : Add B.Carrier := ⟨B.add⟩
  letI : Mul B.Carrier := ⟨B.mul⟩
  letI : Neg B.Carrier := ⟨B.neg⟩
  letI : Zero B.Carrier := ⟨B.zero⟩
  letI : One B.Carrier := ⟨B.one⟩
  CommRing.ofMinimalAxioms B.add_assoc B.zero_add
    (fun x => (B.add_comm _ _).trans (B.add_neg x)) B.mul_assoc B.mul_comm B.one_mul B.left_distrib

lemma ra (B : CRing) (x y : B.Carrier) : B.add x y = x+y := rfl
lemma rm (B : CRing) (x y : B.Carrier) : B.mul x y = x*y := rfl
lemma rn (B : CRing) (x : B.Carrier) : B.neg x = -x := rfl
lemma rz (B : CRing) : B.zero = (0 : B.Carrier) := rfl
lemma ro (B : CRing) : B.one = (1 : B.Carrier) := rfl

variable (F : DiscreteField)

def adj (m : Mat2 F) : Mat2 F := ⟨m.d,-m.b,-m.c,m.a⟩

lemma dm (m n : Mat2 F) : det2 F (mul2 F m n) = det2 F m * det2 F n := by
  simp only [det2,mul2,ra,rm,rn]
  ring

lemma da (m : Mat2 F) : det2 F (adj F m) = det2 F m := by
  simp only [det2,adj,ra,rm,rn]
  ring

lemma ma (m n p : Mat2 F) : mul2 F (mul2 F m n) p = mul2 F m (mul2 F n p) := by
  simp only [mul2,ra,rm,Mat2.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma mi (m : SL2Carrier F) : mul2 F (adj F m.val) m.val = id2 F := by
  have e := m.property
  simp only [det2,ra,rm,rn,ro] at e
  simp only [mul2,adj,id2,ra,rm,ro,rz,Mat2.mk.injEq]
  exact ⟨by apply Eq.trans _ e; ring, by ring, by ring, by apply Eq.trans _ e; ring⟩

def sl : Grp where
  Carrier := SL2Carrier F
  one := ⟨id2 F, by simp [det2,id2,ra,rm,rn,ro,rz]⟩
  mul x y := ⟨mul2 F x.val y.val, by rw [dm,x.property,y.property,ro,one_mul]⟩
  inv x := ⟨adj F x.val,(da F _).trans x.property⟩
  mul_assoc x y z := Subtype.ext (ma F x.val y.val z.val)
  one_mul x := Subtype.ext (show mul2 F (id2 F) x.val = x.val by
    simp [mul2,id2,ra,rm,ro,rz])
  inv_mul_cancel x := Subtype.ext (mi F x)

def bor : SubGrp (sl F) where
  mem := BorelPred F
  one_mem := rfl
  mul_mem := by
    intro x y hx hy
    change (mul2 F (show SL2Carrier F from x).val (show SL2Carrier F from y).val).c = F.zero
    unfold BorelPred at hx hy
    simp [mul2,hx,hy,ra,rm,rz]
  inv_mem := by
    intro x hx
    change -(show SL2Carrier F from x).val.c = F.zero
    unfold BorelPred at hx
    rw [hx,rz,neg_zero]

abbrev cos (m : SL2Carrier F) := mkCoset (sl F) (bor F) m

lemma cross (m n : SL2Carrier F) :
    cos F m = cos F n ↔ n.val.a * m.val.c = n.val.c * m.val.a := by
  have e : cos F m = cos F n ↔ CosetRel (sl F) (bor F) m n :=
    ⟨exactQ (ceq _ _), Quot.sound⟩
  rw [e]
  change -n.val.c * m.val.a + n.val.a * m.val.c = 0 ↔ _
  rw [neg_mul,add_comm,← sub_eq_add_neg,sub_eq_zero]

def chart : Bool → F.Carrier → SL2Carrier F
  | false, z => ⟨⟨1,0,z,1⟩,by simp [det2,ra,rm,rn,ro]⟩
  | true, z => ⟨⟨z,-1,1,0⟩,by simp [det2,ra,rm,rn,ro]⟩

def domain (i : Bool) (x : CosetSpace (sl F) (bor F)) :=
  ∃ z, cos F (chart F i z) = x

lemma nonvanish (m : SL2Carrier F) (ha : m.val.a = 0) (hc : m.val.c = 0) : False := by
  apply F.zero_ne_one
  exact Eq.trans (by change (0 : F.Carrier) = det2 F m.val
                     simp [det2,ra,rm,rn,ha,hc]) m.property

lemma ratio (a c : F.Carrier) (ha : a ≠ 0) (z : F.Carrier) :
    a*z = c ↔ z = c * F.inv a := by
  have e : a * F.inv a = 1 := F.mul_inv_cancel a ha
  constructor
  · intro h
    rw [← h,mul_comm a z,mul_assoc,e,mul_one]
  · intro h
    rw [h,mul_comm c,← mul_assoc,e,one_mul]

lemma ch0 (m : SL2Carrier F) (z : F.Carrier) :
    cos F (chart F false z) = cos F m ↔ m.val.a*z = m.val.c := by
  rw [cross]
  change m.val.a*z = m.val.c*1 ↔ _
  rw [mul_one]

lemma ch1 (m : SL2Carrier F) (z : F.Carrier) :
    cos F (chart F true z) = cos F m ↔ m.val.c*z = m.val.a := by
  rw [cross]
  change m.val.a*1 = m.val.c*z ↔ _
  rw [mul_one,eq_comm]

lemma dom0 (m : SL2Carrier F) : domain F false (cos F m) ↔ m.val.a ≠ 0 := by
  constructor
  · rintro ⟨z,h⟩ e
    have k := (ch0 F m z).mp h
    rw [e,zero_mul] at k
    exact nonvanish F m e k.symm
  · intro h
    exact ⟨_,(ch0 F m _).mpr ((ratio F _ _ h _).mpr rfl)⟩

lemma dom1 (m : SL2Carrier F) : domain F true (cos F m) ↔ m.val.c ≠ 0 := by
  constructor
  · rintro ⟨z,h⟩ e
    have k := (ch1 F m z).mp h
    rw [e,zero_mul] at k
    exact nonvanish F m k.symm e
  · intro h
    exact ⟨_,(ch1 F m _).mpr ((ratio F _ _ h _).mpr rfl)⟩

noncomputable def atlasB : LocalSectionAtlas (sl F) (bor F) where
  Idx := Bool
  openSet := domain F
  cover := by
    intro x
    induction x using Quot.inductionOn with
    | _ g =>
      let m : SL2Carrier F := g
      by_cases h : m.val.a = 0
      · exact ⟨true,(dom1 F m).mpr (nonvanish F m h)⟩
      · exact ⟨false,(dom0 F m).mpr h⟩
  sectionMap i x := chart F i (Classical.choose x.property)
  section_proj _ x := Classical.choose_spec x.property

lemma sec0 (m : SL2Carrier F) (h : domain F false (cos F m)) :
    (atlasB F).sectionMap false ⟨cos F m,h⟩ =
      chart F false (m.val.c * F.inv m.val.a) :=
  congrArg (chart F false) ((ratio F _ _ ((dom0 F m).mp h) _).mp
    ((ch0 F m _).mp (Classical.choose_spec h)))

lemma sec1 (m : SL2Carrier F) (h : domain F true (cos F m)) :
    (atlasB F).sectionMap true ⟨cos F m,h⟩ =
      chart F true (m.val.a * F.inv m.val.c) :=
  congrArg (chart F true) ((ratio F _ _ ((dom1 F m).mp h) _).mp
    ((ch1 F m _).mp (Classical.choose_spec h)))

lemma overlap (x y : F.Carrier)
    (h : (bor F).mem ((sl F).mul ((sl F).inv (chart F true y)) (chart F false x))) :
    mul2 F (adj F (chart F true y).val) (chart F false x).val =
      ⟨x,1,0,y⟩ := by
  change - (1 : F.Carrier) * 1 + y*x = 0 at h
  simp only [chart,mul2,adj,ra,rm,Mat2.mk.injEq]
  exact ⟨by ring,by ring,h,by ring⟩

theorem part3 : ∀ (F : DiscreteField),
      ∃ (GSL : Grp) (B : SubGrp GSL) (atlas : LocalSectionAtlas GSL B)
        (toMat : GSL.Carrier → SL2Carrier F) (ofMat : SL2Carrier F → GSL.Carrier)
        (i0 i1 : atlas.Idx),
        (∀ g, ofMat (toMat g) = g) ∧
        (∀ m, toMat (ofMat m) = m) ∧
        (toMat GSL.one).1 = id2 F ∧
        (∀ x y, (toMat (GSL.mul x y)).1 = mul2 F (toMat x).1 (toMat y).1) ∧
        (∀ g, B.mem g ↔ BorelPred F (toMat g)) ∧
        i0 ≠ i1 ∧
        (∀ i, i = i0 ∨ i = i1) ∧
        (∀ (m : SL2Carrier F),
          (atlas.openSet i0 (mkCoset GSL B (ofMat m)) ↔ m.1.a ≠ F.zero) ∧
          (atlas.openSet i1 (mkCoset GSL B (ofMat m)) ↔ m.1.c ≠ F.zero) ∧
          (∀ (h0 : atlas.openSet i0 (mkCoset GSL B (ofMat m))),
            (toMat (atlas.sectionMap i0 ⟨mkCoset GSL B (ofMat m), h0⟩)).1 =
              ⟨F.one, F.zero, F.mul m.1.c (F.inv m.1.a), F.one⟩) ∧
          (∀ (h1 : atlas.openSet i1 (mkCoset GSL B (ofMat m))),
            (toMat (atlas.sectionMap i1 ⟨mkCoset GSL B (ofMat m), h1⟩)).1 =
              ⟨F.mul m.1.a (F.inv m.1.c), F.neg F.one, F.one, F.zero⟩) ∧
          (∀ (h0 : atlas.openSet i0 (mkCoset GSL B (ofMat m)))
             (h1 : atlas.openSet i1 (mkCoset GSL B (ofMat m))),
            let t := GSL.mul (GSL.inv (atlas.sectionMap i1 ⟨mkCoset GSL B (ofMat m), h1⟩))
                             (atlas.sectionMap i0 ⟨mkCoset GSL B (ofMat m), h0⟩)
            B.mem t ∧
            (toMat t).1 = ⟨F.mul m.1.c (F.inv m.1.a), F.one, F.zero, F.mul m.1.a (F.inv m.1.c)⟩)) := by
  intro F
  refine ⟨sl F,bor F,atlasB F,fun x => x,fun x => x,false,true,
    fun _ => rfl,fun _ => rfl,rfl,fun _ _ => rfl,fun _ => Iff.rfl,
    Bool.false_ne_true,?_,?_⟩
  · intro i
    change Bool at i
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro m
    refine ⟨dom0 F m,dom1 F m,?_,?_,?_⟩
    · intro h
      exact congrArg (fun x : SL2Carrier F => x.val) (sec0 F m h)
    · intro h
      exact congrArg (fun x : SL2Carrier F => x.val) (sec1 F m h)
    · intro h k
      dsimp only
      have e := exactQ (ceq (sl F) (bor F))
        (((atlasB F).section_proj false ⟨cos F m,h⟩).trans
          ((atlasB F).section_proj true ⟨cos F m,k⟩).symm)
      refine ⟨e,?_⟩
      rw [sec0 F m h,sec1 F m k] at e ⊢
      exact overlap F _ _ e

end OMA.Aux_mo_95274

open OMA.Aux_mo_95274
theorem OMA.solution : type_of% @OMA.S_mo_95274.main := by
  exact ⟨part0, part1, part2, part3⟩
