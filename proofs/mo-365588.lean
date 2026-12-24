import OMAStatements.S_mo_365588
import Mathlib

open OMA.S_mo_365588
namespace Transfer

def chain {C : Cat} {X Y Z : C.Obj} (i : CatIso C X Y) (j : CatIso C Y Z) :
    CatIso C X Z where
  hom := C.comp j.hom i.hom
  inv := C.comp i.inv j.inv
  hom_inv := by rw [← C.comp_assoc, C.comp_assoc i.hom, i.hom_inv, C.id_comp, j.hom_inv]
  inv_hom := by rw [← C.comp_assoc, C.comp_assoc j.inv, j.inv_hom, C.id_comp, i.inv_hom]

section
variable {C D : MonoidalCat} {F : StrongMonoidalFunctor C D}
  {X Y Z : C.Obj} {U V W : D.Obj}

abbrev Lift (F : StrongMonoidalFunctor C D) (X : C.Obj) (U : D.Obj) :=
  CatIso D.toCat (F.mapObj X) U

def pair (i : Lift F X U) (j : Lift F Y V) :
    Lift F (C.tensorObj X Y) (D.tensorObj U V) :=
  chain ⟨F.muInv X Y, F.mu X Y, F.inv_mu X Y, F.mu_inv X Y⟩
    ⟨D.tensorHom i.hom j.hom, D.tensorHom i.inv j.inv,
     by rw [← D.tensor_comp, i.hom_inv, j.hom_inv, D.tensor_id],
     by rw [← D.tensor_comp, i.inv_hom, j.inv_hom, D.tensor_id]⟩

def unitLift (F : StrongMonoidalFunctor C D) : Lift F C.unitObj D.unitObj :=
  ⟨F.epsInv, F.eps, F.inv_eps, F.eps_inv⟩

def Rel (i : Lift F X U) (j : Lift F Y V) (f : C.Hom X Y) (g : D.Hom U V) :=
  D.comp j.hom (F.mapHom f) = D.comp g i.hom

variable {i : Lift F X U} {j : Lift F Y V} {k : Lift F Z W}
  {f : C.Hom X Y} {g : D.Hom U V}

lemma liftMap (h : IsFull F.toCatFunctor) (i : Lift F X U) (j : Lift F Y V)
    (g : D.Hom U V) : ∃ f, Rel i j f g := by
  obtain ⟨f, hf⟩ := h (D.comp j.inv (D.comp g i.hom))
  exact ⟨f, by unfold Rel; rw [hf, D.comp_assoc, j.hom_inv, D.id_comp]⟩

lemma Rel.unique (p : Rel i j f g) {f' : C.Hom X Y} (q : Rel i j f' g)
    (h : IsFaithful F.toCatFunctor) : f = f' := by
  apply h
  have e := congrArg (D.comp j.inv) (Eq.trans p (Eq.symm q))
  simpa only [D.comp_assoc, j.inv_hom, D.id_comp] using e

lemma rid (i : Lift F X U) : Rel i i (C.id X) (D.id U) := by
  unfold Rel
  rw [F.map_id, D.id_comp, D.comp_id]

lemma Rel.seq {a : C.Hom Y Z} {b : D.Hom V W} (p : Rel j k a b) (q : Rel i j f g) :
    Rel i k (C.comp a f) (D.comp b g) := by
  unfold Rel at *
  rw [F.map_comp, D.comp_assoc, p, ← D.comp_assoc, q, D.comp_assoc]

lemma test {D : Cat} {A B T : D.Obj} {a b : D.Hom A B} (m : D.Hom T A) (n : D.Hom A T)
    (e : D.comp m n = D.id A) (h : D.comp a m = D.comp b m) : a = b := by
  simpa only [← D.comp_assoc, e, D.comp_id] using congrArg (fun r => D.comp r n) h

lemma pair_mu (i : Lift F X U) (j : Lift F Y V) :
    D.comp (pair i j).hom (F.mu X Y) = D.tensorHom i.hom j.hom := by
  dsimp [pair, chain]
  rw [← D.comp_assoc, F.inv_mu, D.comp_id]

lemma Rel.prod {X' Y' : C.Obj} {U' V' : D.Obj} {i' : Lift F X' U'} {j' : Lift F Y' V'}
    {a : C.Hom X' Y'} {b : D.Hom U' V'} (p : Rel i j f g) (q : Rel i' j' a b) :
    Rel (pair i i') (pair j j') (C.tensorHom f a) (D.tensorHom g b) := by
  unfold Rel at *
  apply test _ _ (F.mu_inv X X')
  rw [← D.comp_assoc, ← F.mu_nat, D.comp_assoc, pair_mu, ← D.tensor_comp, p, q,
    D.tensor_comp, ← D.comp_assoc (D.tensorHom g b), pair_mu]

lemma unitor (i : Lift F X U) :
    Rel (pair (unitLift F) i) i (C.leftUnitor X) (D.leftUnitor U) := by
  unfold Rel
  apply test _ _ (F.mu_inv C.unitObj X)
  apply test (D.tensorHom F.eps (D.id (F.mapObj X)))
    (D.tensorHom F.epsInv (D.id _)) (by rw [← D.tensor_comp, F.eps_inv, D.id_comp, D.tensor_id])
  rw [← D.comp_assoc (D.leftUnitor U), pair_mu, ← D.comp_assoc (D.leftUnitor U),
    ← D.tensor_comp, D.comp_id, ← D.comp_assoc, ← D.comp_assoc, F.mu_leftUnitor]
  dsimp [unitLift]
  rw [F.inv_eps, D.leftUnitor_nat]

lemma associator (i : Lift F X U) (j : Lift F Y V) (k : Lift F Z W) :
    Rel (pair (pair i j) k) (pair i (pair j k)) (C.assoc X Y Z) (D.assoc U V W) := by
  unfold Rel
  apply test _ _ (F.mu_inv (C.tensorObj X Y) Z)
  apply test (D.tensorHom (F.mu X Y) (D.id (F.mapObj Z)))
    (D.tensorHom (F.muInv X Y) (D.id _))
    (by rw [← D.tensor_comp, F.mu_inv, D.id_comp, D.tensor_id])
  rw [← D.comp_assoc (D.assoc U V W), pair_mu, ← D.comp_assoc (D.assoc U V W),
    ← D.tensor_comp, D.comp_id, pair_mu, D.assoc_nat,
    ← D.comp_assoc, ← D.comp_assoc, F.mu_assoc, D.comp_assoc, pair_mu,
    D.comp_assoc, ← D.tensor_comp, D.comp_id, pair_mu]

lemma laws (h : IsFaithful F.toCatFunctor)
    {m : C.Hom (C.tensorObj X X) X} {o : C.Hom C.unitObj X}
    {a : C.Hom (C.tensorObj X Y) Y} (B : AlgObj D) (N : ModObj D B)
    {s : Lift F X B.carrier} {t : Lift F Y N.carrier}
    (hm : Rel (pair s s) s m B.mul) (ho : Rel (unitLift F) s o B.one)
    (ha : Rel (pair s t) t a N.act) :
    C.comp a (C.tensorHom m (C.id Y)) =
      C.comp (C.comp a (C.tensorHom (C.id X) a)) (C.assoc X X Y) ∧
    C.comp a (C.tensorHom o (C.id Y)) = C.leftUnitor Y := by
  have p := ha.seq (hm.prod (rid t))
  have q := ha.seq (ho.prod (rid t))
  rw [N.act_assoc] at p
  rw [N.one_act] at q
  exact ⟨p.unique ((ha.seq ((rid s).prod ha)).seq (associator s s t)) h,
    q.unique (unitor t) h⟩

lemma square {a : C.Hom (C.tensorObj X Y) Z} {b : D.Hom (D.tensorObj U V) W}
    (p : Rel (pair i j) k a b) :
    D.comp k.hom (D.comp (F.mapHom a) (F.mu X Y)) =
      D.comp b (D.tensorHom i.hom j.hom) := by
  unfold Rel at p
  rw [D.comp_assoc, p, ← D.comp_assoc, pair_mu]

lemma algebra (h : IsEquiv F.toCatFunctor) (B : AlgObj D) :
    ∃ A, Nonempty (AlgIso D (pushAlg F A) B) := by
  obtain ⟨X, ⟨s⟩⟩ := h.2.2 B.carrier
  obtain ⟨m, hm⟩ := liftMap h.1 (pair s s) s B.mul
  obtain ⟨o, ho⟩ := liftMap h.1 (unitLift F) s B.one
  let N : ModObj D B := ⟨B.carrier, B.mul, B.mul_assoc, B.one_mul⟩
  have e := laws h.2.1 B N hm ho hm
  refine ⟨⟨X, m, o, e.1, e.2⟩, ⟨⟨s, square hm, ?_⟩⟩⟩
  change D.comp s.hom (D.comp (F.mapHom o) F.eps) = B.one
  unfold Rel at ho
  rw [D.comp_assoc, ho, ← D.comp_assoc]
  dsimp [unitLift]
  rw [F.inv_eps, D.comp_id]

def same (F : StrongMonoidalFunctor C D) (X : C.Obj) : Lift F X (F.mapObj X) :=
  ⟨D.id _, D.id _, D.id_comp _, D.id_comp _⟩

lemma moduleLift (h : IsEquiv F.toCatFunctor) (A : AlgObj C) (N : ModObj D (pushAlg F A)) :
    ∃ M, Nonempty (ModIso D (pushAlg F A) (pushMod F A M) N) := by
  obtain ⟨Y, ⟨t⟩⟩ := h.2.2 N.carrier
  let s := same F A.carrier
  obtain ⟨a, ha⟩ := liftMap h.1 (pair s t) t N.act
  have hm : Rel (pair s s) s A.mul (pushAlg F A).mul := by
    dsimp [Rel, s, same, pushAlg, pair, chain]
    rw [D.tensor_id, D.id_comp, D.id_comp, ← D.comp_assoc, F.mu_inv, D.comp_id]
  have ho : Rel (unitLift F) s A.one (pushAlg F A).one := by
    dsimp [Rel, s, same, pushAlg, unitLift]
    rw [D.id_comp, ← D.comp_assoc, F.eps_inv, D.comp_id]
  have e := laws h.2.1 (pushAlg F A) N hm ho ha
  exact ⟨⟨Y, a, e.1, e.2⟩, ⟨⟨t, square ha⟩⟩⟩

lemma extHom {A : AlgObj C} {M N : ModObj C A} {a b : ModHom C A M N}
    (h : a.hom = b.hom) : a = b := by
  cases a
  cases b
  congr

def toIso {A : AlgObj C} {M N : ModObj C A} (u : ModIso C A M N) :
    CatIso (modCat C A) M N where
  hom := ⟨u.iso.hom, u.hom_act⟩
  inv := ⟨u.iso.inv, by
    have e := congrArg (fun r => C.comp u.iso.inv
      (C.comp r (C.tensorHom (C.id A.carrier) u.iso.inv))) u.hom_act
    rw [← C.comp_assoc, C.comp_assoc u.iso.inv, u.iso.inv_hom, C.id_comp,
      ← C.comp_assoc N.act, ← C.tensor_comp, u.iso.hom_inv, C.id_comp,
      C.tensor_id, C.comp_id] at e
    exact e.symm⟩
  hom_inv := extHom u.iso.hom_inv
  inv_hom := extHom u.iso.inv_hom

lemma modules (h : IsEquiv F.toCatFunctor) (A : AlgObj C) :
    IsEquiv (pushModFunctor F A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N g
    change ModObj C A at M N
    change ModHom D _ (pushMod F A M) (pushMod F A N) at g
    obtain ⟨f, hf⟩ := h.1 (X := M.carrier) (Y := N.carrier) g.hom
    refine ⟨⟨f, ?_⟩, extHom hf⟩
    apply h.2.1
    apply test _ _ (F.mu_inv A.carrier M.carrier)
    rw [F.map_comp, F.map_comp, ← D.comp_assoc, ← D.comp_assoc, ← F.mu_nat,
      F.map_id, hf, D.comp_assoc (F.mapHom N.act)]
    exact g.hom_act
  · intro M N f g e
    apply extHom
    apply h.2.1
    exact congrArg (fun r : ModHom D _ (pushMod F A M) (pushMod F A N) => r.hom) e
  · intro N
    obtain ⟨M, ⟨u⟩⟩ := moduleLift h A N
    exact ⟨M, ⟨toIso u⟩⟩

end

section
variable {C D E : Cat}

def mapIso (G : CatFunctor D E) {X Y : D.Obj} (i : CatIso D X Y) :
    CatIso E (G.mapObj X) (G.mapObj Y) where
  hom := G.mapHom i.hom
  inv := G.mapHom i.inv
  hom_inv := by rw [← G.map_comp, i.hom_inv, G.map_id]
  inv_hom := by rw [← G.map_comp, i.inv_hom, G.map_id]

lemma compose {F : CatFunctor C D} {G : CatFunctor D E} (g : IsEquiv G) (f : IsEquiv F) :
    IsEquiv (compFunctor G F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y a
    obtain ⟨b, hb⟩ := g.1 (X := F.mapObj X) (Y := F.mapObj Y) a
    obtain ⟨c, hc⟩ := f.1 b
    exact ⟨c, by dsimp [compFunctor]; rw [hc, hb]⟩
  · exact fun _ _ e => f.2.1 _ _ (g.2.1 _ _ e)
  · intro Z
    obtain ⟨Y, ⟨j⟩⟩ := g.2.2 Z
    obtain ⟨X, ⟨i⟩⟩ := f.2.2 Y
    exact ⟨X, ⟨chain (mapIso G i) j⟩⟩

lemma transfer {F : CatFunctor C D} {G : CatFunctor D E} {H : CatFunctor C E}
    (u : NatIso (compFunctor G F) H) (g : IsEquiv G) (h : IsEquiv H) : IsEquiv F := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y a
    obtain ⟨b, hb⟩ := h.1 (E.comp (u.app Y).hom (E.comp (G.mapHom a) (u.app X).inv))
    refine ⟨b, g.2.1 _ _ ?_⟩
    have e := congrArg (E.comp (u.app Y).inv) (u.naturality b)
    erw [hb, E.comp_assoc (u.app Y).inv, (u.app Y).inv_hom, E.id_comp,
      ← E.comp_assoc (u.app Y).hom, ← E.comp_assoc (G.mapHom a),
      (u.app X).inv_hom, E.comp_id, E.comp_assoc, (u.app Y).inv_hom, E.id_comp] at e
    exact e
  · intro X Y a b e
    apply h.2.1
    apply test _ _ (u.app X).hom_inv
    rw [← u.naturality, ← u.naturality]
    dsimp [compFunctor]
    rw [e]
  · intro Y
    obtain ⟨X, ⟨i⟩⟩ := h.2.2 (G.mapObj Y)
    let j := chain (u.app X) i
    obtain ⟨a, ha⟩ := g.1 (X := F.mapObj X) (Y := Y) j.hom
    obtain ⟨b, hb⟩ := g.1 (X := Y) (Y := F.mapObj X) j.inv
    refine ⟨X, ⟨⟨a, b, g.2.1 _ _ ?_, g.2.1 _ _ ?_⟩⟩⟩
    · erw [G.map_comp, ha, hb, j.hom_inv, G.map_id]
    · erw [G.map_comp, ha, hb, j.inv_hom, G.map_id]
      rfl

end

lemma poly {d : Int} {p q : HomogPoly d}
    (h : ∀ k : Nat, (k : Int) ≤ d → p.coeff k = q.coeff k) : p = q := by
  have e : p.coeff = q.coeff := by
    funext k
    by_cases hk : (k : Int) ≤ d
    · exact h k hk
    · rw [p.vanish k (by omega), q.vanish k (by omega)]
  cases p
  cases q
  congr

lemma linear (φ : EllipticBundleEnd) (h : IsEllipticAlgLinear φ) :
    φ.u = 0 ∧ φ.v = 0 ∧ φ.c = φ.d := by
  have a := congrArg (fun p => p.coeff 0) h.1
  have b := congrArg (fun p => p.coeff 1) h.1
  have c := congrArg (fun p => p.coeff 0) h.2.2.1
  simp [hmul, sumRange, linearForm, ellipticFactorL, hzero, constPoly] at a b c
  exact ⟨a, b, c.symm⟩

end Transfer

open Transfer

theorem OMA.solution : type_of% @OMA.S_mo_365588.main := by
  refine ⟨fun _ _ _ h => algebra h, fun _ _ _ h => moduleLift h,
    fun _ _ _ h => modules h, fun S => transfer S.commIso S.pushAnEquiv
      (compose (modules S.baseEquiv S.algStruct) S.pushAlgEquiv), ?_⟩
  have l : hmul ellipticFactorL ellipticFactorR = ellipticQuartic := by
    apply poly
    intro k hk
    have : k ≤ 4 := by omega
    interval_cases k <;> rfl
  have r : hmul ellipticFactorR ellipticFactorL = ellipticQuartic := by
    apply poly
    intro k hk
    have : k ≤ 4 := by omega
    interval_cases k <;> rfl
  refine ⟨?_, ⟨l, r⟩, ?_, by intro k; omega, linear⟩
  · intro d hd p
    apply poly
    intro k hk
    omega
  · intro a b
    constructor
    · exact congrArg (fun p : HomogPoly 4 => hmul p a) r
    · exact congrArg (fun p : HomogPoly 4 => hmul p b) l
