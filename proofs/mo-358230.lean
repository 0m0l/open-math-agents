import OMAStatements.S_mo_358230

open OMA.S_mo_358230
namespace Helpers
universe u

variable {G H : AbGroup.{u}}

lemma cancel (x y : G.carrier) : G.add (G.sub x y) y = x := by
  rw [AbGroup.sub, G.add_assoc, G.add_left_neg, G.add_zero]

lemma diff {x y z : G.carrier} (h : G.add z y = x) : G.sub x y = z := by
  rw [← h, AbGroup.sub, G.add_assoc, G.add_comm y, G.add_left_neg, G.add_zero]

lemma maps (f : G.carrier → H.carrier)
    (a : ∀ x y, f (G.add x y) = H.add (f x) (f y)) (x y : G.carrier) :
    f (G.sub x y) = H.sub (f x) (f y) :=
  (diff (by rw [← a, cancel])).symm

lemma exactRel {T : Type u} (v : T → G.carrier) (P : G.carrier → Prop)
    (hz : P G.zero) (ha : ∀ {x y}, P x → P y → P (G.add x y))
    (hn : ∀ {x}, P x → P (G.neg x)) {x y : T}
    (h : Quot.mk (fun a b => P (G.sub (v a) (v b))) x = Quot.mk _ y) :
    P (G.sub (v x) (v y)) := by
  let S : Setoid T := {
    r := fun a b => P (G.sub (v a) (v b))
    iseqv := by
      constructor
      · intro a
        rw [diff (G.zero_add _)]
        exact hz
      · intro a b hab
        rw [diff (show G.add (G.neg (G.sub (v a) (v b))) (v a) = v b by
          calc
            _ = G.add (G.neg (G.sub (v a) (v b))) (G.add (G.sub (v a) (v b)) (v b)) :=
              congrArg _ (cancel _ _).symm
            _ = _ := by rw [← G.add_assoc, G.add_left_neg, G.zero_add])]
        exact hn hab
      · intro a b c hab hbc
        rw [diff (show G.add (G.add (G.sub (v a) (v b)) (G.sub (v b) (v c))) (v c) = v a by
          rw [G.add_assoc, cancel, cancel])]
        exact ha hab hbc }
  exact @Quotient.exact _ S x y h

variable {C D : CochainComplex.{u}} {n : Int}

lemma bd (x : (C.group (n+1)).carrier) :
    IsCoboundary C (n+1) x ↔ ∃ y, C.d n y = x := by
  constructor
  · rintro ⟨m,h,w,e⟩
    have : m = n := by omega
    subst m
    exact ⟨w,e⟩
  · rintro ⟨y,e⟩
    exact ⟨n,rfl,y,e⟩

lemma ce {x y : Cocycle C n} (h : Quot.mk (CohomRel C n) x = Quot.mk _ y) :
    CohomRel C n x y := by
  obtain ⟨m,rfl⟩ : ∃ m : Int, n = m+1 := ⟨n-1, by omega⟩
  apply exactRel (G := C.group (m+1)) (fun z : Cocycle C (m+1) => z.val)
    (IsCoboundary C (m+1)) _ _ _ h
  · exact (bd _).2 ⟨_, C.d_zero m⟩
  · intro a b ha hb
    obtain ⟨u,rfl⟩ := (bd _).1 ha
    obtain ⟨v,rfl⟩ := (bd _).1 hb
    exact (bd _).2 ⟨_, C.d_add m u v⟩
  · intro a ha
    obtain ⟨u,rfl⟩ := (bd _).1 ha
    apply (bd _).2
    refine ⟨(C.group m).neg u, ?_⟩
    have e := maps (C.d m) (C.d_add m) (C.group m).zero u
    unfold AbGroup.sub at e
    rwa [AbGroup.zero_add, C.d_zero, AbGroup.zero_add] at e

lemma trivialClass {x : Cocycle C n} :
    Quot.mk (CohomRel C n) x = Cohom.zero C n ↔ IsCoboundary C n x.val := by
  have e : (C.group n).sub x.val (C.group n).zero = x.val := diff (AbGroup.add_zero _ _)
  constructor
  · intro h
    exact e ▸ (show IsCoboundary C n ((C.group n).sub x.val (C.group n).zero) from ce h)
  · intro h
    apply Quot.sound
    change IsCoboundary C n ((C.group n).sub x.val (C.group n).zero)
    rwa [e]

def onto (F : CochainMap C D) := ∀ n y, ∃ x, F.f n x = y

def ac (F : CochainMap C D) := ∀ n x, F.f (n+1) x = (D.group (n+1)).zero →
  IsCocycle C (n+1) x → ∃ w, F.f n w = (D.group n).zero ∧ C.d n w = x

lemma ss (x : G.carrier) : G.sub x x = G.zero := diff (G.zero_add _)

lemma quasi (F : CochainMap C D) (s : onto F) (a : ac F) : IsQuasiIso F := by
  intro k
  obtain ⟨n,rfl⟩ : ∃ n : Int, k = n+1 := ⟨k-1, by omega⟩
  constructor
  · intro x y
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    intro h
    let z := (C.group (n+1)).sub x.val y.val
    have dz : C.d (n+1) z = (C.group (n+1+1)).zero := by
      unfold z
      rw [maps _ (C.d_add _), x.property,y.property,ss]
    have b : IsCoboundary D (n+1) ((D.group (n+1)).sub (F.f _ x.val) (F.f _ y.val)) := ce h
    obtain ⟨v,hv⟩ := (bd _).1 b
    obtain ⟨w,rfl⟩ := s n v
    rw [← F.map_d, ← maps _ (F.map_add _)] at hv
    obtain ⟨u,_,hu⟩ := a n ((C.group _).sub z (C.d n w))
      (by rw [maps _ (F.map_add _),hv]; exact ss _)
      (by rw [IsCocycle,maps _ (C.d_add _),dz,C.d_comp,ss])
    apply Quot.sound
    exact (bd _).2 ⟨(C.group n).add u w, by rw [C.d_add,hu,cancel]⟩
  · intro y
    induction y using Quot.ind with | _ y =>
    obtain ⟨w,hw⟩ := s _ y.val
    obtain ⟨u,hu,e⟩ := a (n+1) (C.d _ w) (by rw [F.map_d,hw,y.property]) (C.d_comp _ w)
    refine ⟨Quot.mk _ ⟨(C.group _).sub w u, by rw [IsCocycle,maps _ (C.d_add _),e,ss]⟩, ?_⟩
    apply congrArg (Quot.mk (CohomRel D _))
    apply Subtype.ext
    change F.f _ ((C.group _).sub w u) = y.val
    rw [maps _ (F.map_add _),hu,hw,diff (AbGroup.add_zero _ _)]

variable (A : DGGerstenhaberAlg.{u})

lemma sur : onto (tauProj A).toCochainMap := by
  intro n y
  cases n with
  | negSucc _ => exact ⟨(tauGroup A _).zero,rfl⟩
  | ofNat k =>
    cases k with
    | succ _ => exact ⟨(tauGroup A _).zero,rfl⟩
    | zero =>
      induction y using Quot.ind with | _ y => exact ⟨y,rfl⟩

lemma kernel (h : IsCohomCoconnective A.toCochainComplex) : ac (tauProj A).toCochainMap := by
  intro n x hx dx
  cases n with
  | ofNat k => cases k <;> exact ⟨(tauGroup A _).zero,rfl,rfl⟩
  | negSucc k =>
    cases k with
    | zero =>
      obtain ⟨w,hw⟩ := (bd (n := -1) _).1 (trivialClass (C := A.toCochainComplex) (n := 0) (x := x) |>.1 hx)
      exact ⟨w,rfl,Subtype.ext hw⟩
    | succ k =>
      have d := (tauIncl A).map_d (Int.negSucc (k+1)+1) x
      rw [dx,(tauIncl A).map_zero] at d
      obtain ⟨w,hw⟩ := (bd _).1 (trivialClass.1 (h _ (by omega) (Quot.mk _ ⟨_,d.symm⟩)))
      exact ⟨w,rfl,hw⟩

lemma criterion : IsQuasiIso (tauProj A).toCochainMap ↔ IsCohomCoconnective A.toCochainComplex := by
  refine ⟨?_, fun h => quasi _ (sur A) (kernel A h)⟩
  intro hi n hn c
  induction c using Quot.ind with | _ x =>
  cases n with
  | ofNat k => exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg k) hn)
  | negSucc k =>
    let z : Cocycle (tauLeZero A).toCochainComplex (Int.negSucc k) :=
      ⟨x.val, by cases k with
        | zero => exact Subtype.ext x.property
        | succ _ => exact x.property⟩
    exact congrArg ((tauIncl A).toCochainMap.cohomMap (Int.negSucc k))
      ((hi _).1 (Quot.mk _ z) (Cohom.zero _ _) rfl)

lemma eqSub {x y : G.carrier} (h : G.sub x y = G.zero) : x = y := by
  rw [← cancel x y,h,G.zero_add]

lemma ce0 {x y : Cocycle C 0} (h : Quot.mk (CohomRel C 0) x = Quot.mk _ y) :
    ∃ w, C.d (-1) w = (C.group 0).sub x.val y.val :=
  by
    obtain ⟨m,e,w,hw⟩ := ce h
    have : m = -1 := by omega
    subst m
    exact ⟨w,hw⟩

lemma unique (φ : DGGerstenhaberHom (tauLeZero A) (discreteH0 A))
    (h : ∀ c, φ.toCochainMap.cohomMap 0 c = (tauProj A).toCochainMap.cohomMap 0 c)
    (n : Int) (x : ((tauLeZero A).group n).carrier) : φ.f n x = (tauProj A).f n x := by
  cases n with
  | negSucc _ => rfl
  | ofNat k =>
    cases k with
    | succ _ => rfl
    | zero =>
      obtain ⟨w,e⟩ := ce0 (C := (discreteH0 A).toCochainComplex) (x := ⟨φ.f 0 x,rfl⟩) (y := ⟨(tauProj A).f 0 x,rfl⟩) (h (Quot.mk _ ⟨x,rfl⟩))
      exact eqSub e.symm

lemma sectionExists (h : IsStrictlyCoconnective A.toCochainComplex) :
    ∃ ψ : DGGerstenhaberHom (discreteH0 A) A, ∀ n x,
      ψ.f n ((tauProj A).f n x) = (tauIncl A).f n x := by
  let f := fun n y => (tauIncl A).f n (Classical.choose (sur A n y))
  have e : ∀ n x, f n ((tauProj A).f n x) = (tauIncl A).f n x := by
    intro n x
    apply congrArg ((tauIncl A).f n)
    generalize hy : Classical.choose (sur A n ((tauProj A).f n x)) = y
    have t := Classical.choose_spec (sur A n ((tauProj A).f n x))
    rw [hy] at t
    cases n with
    | negSucc k => exact (h (Int.negSucc k) (by omega) y).trans (h _ (by omega) x).symm
    | ofNat k =>
      cases k with
      | succ _ => rfl
      | zero =>
        obtain ⟨w,hw⟩ := ce0 (C := A.toCochainComplex) (x := y) (y := x) t
        rw [h (-1) (by decide) w, A.d_zero] at hw
        exact Subtype.ext (eqSub hw.symm)
  refine ⟨{ f := f
            map_zero := ?_
            map_add := ?_
            map_d := ?_
            map_one := ?_
            map_mul := ?_
            map_bracket := ?_ }, e⟩
  · intro n
    rw [← (tauProj A).map_zero,e,(tauIncl A).map_zero]
  · intro n x y
    obtain ⟨u,rfl⟩ := sur A n x
    obtain ⟨v,rfl⟩ := sur A n y
    rw [← (tauProj A).map_add,e,e,e,(tauIncl A).map_add]
  · intro n x
    obtain ⟨u,rfl⟩ := sur A n x
    rw [← (tauProj A).map_d,e,e,(tauIncl A).map_d]
  · rw [← (tauProj A).map_one,e,(tauIncl A).map_one]
  · intro p q x y
    obtain ⟨u,rfl⟩ := sur A p x
    obtain ⟨v,rfl⟩ := sur A q y
    rw [← (tauProj A).map_mul,e,e,e,(tauIncl A).map_mul]
  · intro p q x y
    obtain ⟨u,rfl⟩ := sur A p x
    obtain ⟨v,rfl⟩ := sur A q y
    rw [← (tauProj A).map_bracket,e,e,e,(tauIncl A).map_bracket]

variable (B : DGCategory.{u}) (L : DGLinear (tauLeZero A) B)
variable {X Y Z : B.Obj} {p q r : Int}

abbrev π := (quotProj A B L).map (X := X) (Y := Y)

lemma qsur : onto (π A B L (X := X) (Y := Y)) := by
  intro n y
  induction y using Quot.ind with | _ a => exact ⟨a,rfl⟩

lemma kerQ (x : ((B.hom X Y).group n).carrier) :
    (π A B L).f n x = ((quotHomComplex A B L X Y).group n).zero ↔
      TruncIdealSub A B L X Y n x := by
  let G := (B.hom X Y).group n
  have e : G.sub x G.zero = x := diff (G.add_zero _)
  constructor
  · intro h
    have t := exactRel (G := G) id (TruncIdealSub A B L X Y n) (.zero n)
      (fun a b => .add a b) (fun a => .neg a) (x := x) (y := G.zero) h
    change TruncIdealSub A B L X Y n (G.sub x G.zero) at t
    rwa [e] at t
  · intro h
    apply Quot.sound
    change TruncIdealSub A B L X Y n (G.sub x G.zero)
    rwa [e]

lemma equivQ (h : HasAcyclicTruncIdeal A B L) : IsQuasiEquiv (quotProj A B L) := by
  refine ⟨⟨fun _ _ e => e,fun y => ⟨y,rfl⟩⟩, fun X Y => quasi _ (qsur A B L) ?_⟩
  intro n x hx dx
  obtain ⟨m,e,w,hw,dw⟩ := h X Y _ x ((kerQ A B L x).1 hx) dx
  have : m = n := by omega
  subst m
  exact ⟨w,(kerQ A B L w).2 hw,dw⟩

lemma transport (F : CochainMap C D) {m : Int} (h : n = m) (x : (C.group n).carrier) :
    h ▸ F.f n x = F.f m (h ▸ x) := by cases h; rfl

lemma scalar {b c : ((tauLeZero A).group p).carrier}
    (e : (tauProj A).f p b = (tauProj A).f p c) (x : ((B.hom X Y).group q).carrier) :
    (π A B L).f _ (L.act b x) = (π A B L).f _ (L.act c x) := by
  apply Quot.sound
  unfold TruncQuotRel
  rw [← maps (fun z => L.act z x) (fun u v => L.act_add_left u v x)]
  apply TruncIdealSub.gen
  rw [maps _ ((tauProj A).map_add _), e, ss]

lemma arg (b : ((tauLeZero A).group p).carrier) {x y : ((B.hom X Y).group q).carrier}
    (e : (π A B L).f _ x = (π A B L).f _ y) :
    (π A B L).f _ (L.act b x) = (π A B L).f _ (L.act b y) := by
  have t := congrArg (fun z => (quotBaseChange A B L).comp
    ((π A B L).f _ (L.act b (B.id Y))) z) e
  change (π A B L).f _ (B.comp (L.act b (B.id Y)) x) =
    (π A B L).f _ (B.comp (L.act b (B.id Y)) y) at t
  have u := congrArg (fun z => @Eq.rec Int (p+0+q)
    (fun k _ => ((quotHomComplex A B L X Y).group k).carrier) z _ (Int.add_assoc p 0 q)) t
  have aux (w : ((B.hom X Y).group q).carrier) :
      (Int.add_assoc p 0 q) ▸ (π A B L).f _ (B.comp (L.act b (B.id Y)) w) =
        (π A B L).f _ (L.act b (B.comp (B.id Y) w)) :=
    (transport _ _ _).trans (congrArg _ (L.act_comp_left b (B.id Y) w))
  have v := (aux x).symm.trans (u.trans (aux y))
  have liftEq {i j : Int} (h : i = j) (a c : ((B.hom X Y).group i).carrier)
      (ha : (π A B L).f _ (L.act b a) = (π A B L).f _ (L.act b c)) :
      (π A B L).f _ (L.act b (q := j) (h ▸ a)) = (π A B L).f _ (L.act b (q := j) (h ▸ c)) := by
    cases h
    exact ha
  have w := liftEq (Int.zero_add q) _ _ v
  rwa [B.id_comp,B.id_comp] at w

noncomputable def act (b : ((discreteH0 A).group p).carrier)
    (x : ((quotHomComplex A B L X Y).group q).carrier) :=
  (π A B L).f _ (L.act (Classical.choose (sur A p b))
    (Classical.choose (qsur A B L (X := X) (Y := Y) q x)))

lemma descend (b : ((tauLeZero A).group p).carrier) (x : ((B.hom X Y).group q).carrier) :
    act A B L ((tauProj A).f p b) ((π A B L).f q x) = (π A B L).f _ (L.act b x) :=
  (scalar A B L (Classical.choose_spec (sur A p ((tauProj A).f p b))) _).trans
    (arg A B L b (Classical.choose_spec (qsur A B L (X := X) (Y := Y) q ((π A B L).f q x))))

lemma sign (F : CochainMap C D) (k : Int) (x : (C.group n).carrier) :
    (D.group n).negPow k (F.f n x) = F.f n ((C.group n).negPow k x) := by
  unfold AbGroup.negPow
  split
  · rfl
  · have e := maps _ (F.map_add n) (C.group n).zero x
    unfold AbGroup.sub at e
    rw [AbGroup.zero_add,F.map_zero,AbGroup.zero_add] at e
    exact e.symm

lemma compQ (g : ((B.hom Y Z).group p).carrier) (f : ((B.hom X Y).group q).carrier) :
    (quotBaseChange A B L).comp ((π A B L).f _ g) ((π A B L).f _ f) =
      (π A B L).f _ (B.comp g f) := rfl

set_option maxHeartbeats 1500000 in
noncomputable def linear : DGLinear (discreteH0 A) (quotBaseChange A B L) where
  act := act A B L
  act_zero_left {X Y p q} f := by
    obtain ⟨x,rfl⟩ := qsur A B L (X := X) (Y := Y) q f
    erw [← (tauProj A).map_zero,descend,L.act_zero_left,CochainMap.map_zero]
    rfl
  act_zero_right {X Y p q} b := by
    obtain ⟨a,rfl⟩ := sur A p b
    erw [← (π A B L (X := X) (Y := Y)).map_zero q,descend,L.act_zero_right,CochainMap.map_zero]
    rfl
  act_add_left {X Y p q} b c f := by
    obtain ⟨a,rfl⟩ := sur A p b
    obtain ⟨d,rfl⟩ := sur A p c
    obtain ⟨x,rfl⟩ := qsur A B L (X := X) (Y := Y) q f
    erw [← (tauProj A).map_add,descend,descend,descend,L.act_add_left,CochainMap.map_add]
    rfl
  act_add_right {X Y p q} b f g := by
    obtain ⟨a,rfl⟩ := sur A p b
    obtain ⟨x,rfl⟩ := qsur A B L (X := X) (Y := Y) q f
    obtain ⟨y,rfl⟩ := qsur A B L (X := X) (Y := Y) q g
    erw [← (π A B L).map_add,descend,descend,descend,L.act_add_right,CochainMap.map_add]
    rfl
  one_act {X Y q} f := by
    obtain ⟨x,rfl⟩ := qsur A B L (X := X) (Y := Y) q f
    erw [← (tauProj A).map_one,descend,transport,L.one_act]
  mul_act {X Y p q r} b c f := by
    obtain ⟨a,rfl⟩ := sur A p b
    obtain ⟨d,rfl⟩ := sur A q c
    obtain ⟨x,rfl⟩ := qsur A B L (X := X) (Y := Y) r f
    erw [← (tauProj A).map_mul,descend A B L d x,descend,descend,transport,L.mul_act]
  d_act {X Y p q} b f := by
    obtain ⟨a,rfl⟩ := sur A p b
    obtain ⟨x,rfl⟩ := qsur A B L (X := X) (Y := Y) q f
    erw [← (tauProj A).map_d,descend A B L a x,← (π A B L).map_d q x,descend,descend,
      ← (π A B L).map_d (p+q) (L.act a x),transport,transport,sign,← CochainMap.map_add,L.d_act]
  act_comp_left {X Y Z p q r} b g f := by
    obtain ⟨a,rfl⟩ := sur A p b
    obtain ⟨x,rfl⟩ := qsur A B L (X := Y) (Y := Z) q g
    obtain ⟨y,rfl⟩ := qsur A B L (X := X) (Y := Y) r f
    erw [descend,compQ,compQ,descend,transport,L.act_comp_left]
  act_comp_right {X Y Z p q r} b g f := by
    obtain ⟨a,rfl⟩ := sur A p b
    obtain ⟨x,rfl⟩ := qsur A B L (X := Y) (Y := Z) q g
    obtain ⟨y,rfl⟩ := qsur A B L (X := X) (Y := Y) r f
    erw [descend,compQ,compQ,descend,transport,sign,L.act_comp_right]

lemma pos : IsCohomCoconnective posAlg.toCochainComplex := by
  intro n hn c
  induction c using Quot.ind with | _ x =>
  apply congrArg (Quot.mk (CohomRel _ _))
  apply Subtype.ext
  cases n with
  | ofNat k => exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg k) hn)
  | negSucc k =>
    cases k with
    | succ _ => rfl
    | zero => exact congrArg (@Prod.snd Int Int) x.property

lemma negative : ¬ IsCohomCoconnective negAlg.toCochainComplex := by
  intro h
  obtain ⟨m,e,w,hw⟩ := trivialClass.1
    (h (-1) (by decide) (Quot.mk _ ⟨by change Int; exact 1,rfl⟩))
  have : m = -2 := by omega
  subst m
  exact (by decide : (0 : Int) ≠ 1) hw

abbrev T := oneObjDG (tauLeZero posAlg)

lemma ideal {U V : T.Obj} {x : ((T.hom U V).group n).carrier} :
    TruncIdealSub posAlg T tauPosSelfLinear U V n x ↔
      (tauProj posAlg).f n x = ((discreteH0 posAlg).group n).zero := by
  let F := tauProj posAlg
  constructor
  · intro hx
    induction hx with
    | zero m => exact F.map_zero m
    | @gen i j b f hb =>
      exact (F.map_mul b f).trans (by rw [show F.f i b = _ from hb]; exact (discreteH0 posAlg).mul_zero_left _)
    | @add m u v _ _ hu hv =>
      exact (F.map_add m u v).trans (by unfold F; rw [hu,hv,AbGroup.zero_add])
    | @neg m u _ hu =>
      have t := F.map_add m (((tauLeZero posAlg).group m).neg u) u
      erw [AbGroup.add_left_neg,F.map_zero] at t
      unfold F at t
      rw [hu,AbGroup.add_zero] at t
      exact t.symm
  · intro hx
    have castI {i j : Int} (e : i = j) (w : ((tauLeZero posAlg).group i).carrier)
        (hw : TruncIdealSub posAlg T tauPosSelfLinear U V i w) :
        TruncIdealSub posAlg T tauPosSelfLinear U V j (e ▸ w) := by cases e; exact hw
    have t := castI (Int.add_zero n) ((tauLeZero posAlg).mul x (tauLeZero posAlg).one)
      (@TruncIdealSub.gen posAlg T tauPosSelfLinear U V n 0 x (T.id V) hx)
    erw [(tauLeZero posAlg).mul_one] at t
    exact t

lemma acPos : HasAcyclicTruncIdeal posAlg T tauPosSelfLinear := by
  intro U V n x hx dx
  obtain ⟨m,rfl⟩ : ∃ m : Int, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨w,hw,dw⟩ := kernel posAlg pos m x (ideal.mp hx) dx
  exact ⟨m,rfl,w,ideal.mpr hw,dw⟩

end Helpers

open Helpers

theorem OMA.solution : type_of% @OMA.S_mo_358230.main := by
  refine ⟨fun A => ⟨criterion A, Helpers.unique A, sectionExists A⟩, ?_,
    pos, ?_, (criterion posAlg).2 pos, acPos, negative, fun h => negative ((criterion negAlg).1 h)⟩
  · intro A B L h
    refine ⟨equivQ A B L h, linear A B L, ?_⟩
    intro X Y p q b f
    exact (descend A B L b f).symm
  · intro h
    exact (by decide : (1 : Int) ≠ 0) (h (-1) (by decide) (by change Int; exact 1))
