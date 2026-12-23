import OMAStatements.S_mo_120550
import Mathlib

-- Problem: mo-120550
-- Upstream: https://mathoverflow.net/questions/120550
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_120550
namespace OMA.Aux_mo_120550

variable {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X)

lemma orb {x y : X.carrier} (h : Quot.mk (OrbitRel G X) x = Quot.mk (OrbitRel G X) y) :
    OrbitRel G X x y := by
  let s : Setoid X.carrier := ⟨OrbitRel G X,
    fun a => ⟨G.one, X.one_act a⟩,
    by
      rintro a b ⟨g, rfl⟩
      exact ⟨G.inv g, by rw [← X.mul_act, G.inv_mul_cancel, X.one_act]⟩,
    by
      rintro a b c ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨G.mul k g, X.mul_act ..⟩⟩
  exact @Quotient.exact _ s x y h

lemma faithful (a b : S.Y.carrier) (f g : ActionHom S.N S.Y a b)
    (h : mapHom S f = mapHom S g) : f = g :=
  Subtype.ext (S.incG_inj _ _ (congrArg Subtype.val h))

lemma criterion : IsGroupoidEquiv S ↔ IsBijective (orbitMap S) ∧ InertiaIso S := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, fun y => ⟨faithful S y y, h.2.1 y y⟩⟩
    · refine fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
      intro e
      obtain ⟨g,hg⟩ := orb (X := X) (x := S.incX x) (y := S.incX y) e
      obtain ⟨f,_⟩ := h.2.1 x y ⟨g,hg⟩
      exact Quot.sound ⟨f.val,f.property⟩
    · refine fun b => Quot.inductionOn b fun x => ?_
      obtain ⟨y,⟨g⟩⟩ := h.2.2 x
      exact ⟨Quot.mk _ y, Quot.sound (r := OrbitRel G X) ⟨g.val,g.property⟩⟩
  · rintro ⟨⟨hi,hs⟩,ht⟩
    refine ⟨faithful S, ?_, ?_⟩
    · intro a b g
      obtain ⟨n,hn⟩ := orb (X := S.Y) (x := a) (y := b)
        (hi (Quot.mk _ a) (Quot.mk _ b)
          (Quot.sound (r := OrbitRel G X) ⟨g.val,g.property⟩))
      let k := G.mul (S.incG (S.N.inv n)) g.val
      have hk : X.act k (S.incX a) = S.incX a := by
        unfold k
        rw [X.mul_act, g.property, ← S.equivar, ← hn, ← S.Y.mul_act,
          S.N.inv_mul_cancel, S.Y.one_act]
      obtain ⟨f,hf⟩ := (ht a).2 ⟨k,hk⟩
      have he : S.incG f.val = k := congrArg Subtype.val hf
      refine ⟨⟨S.N.mul n f.val, by rw [S.Y.mul_act, f.property, hn]⟩, Subtype.ext ?_⟩
      change S.incG (S.N.mul n f.val) = g.val
      rw [S.incG_mul, he]
      unfold k
      rw [← G.mul_assoc, ← S.incG_mul, S.N.mul_inv_cancel, S.incG_one, G.one_mul]
    · intro x
      obtain ⟨q,hq⟩ := hs (Quot.mk _ x)
      revert hq
      refine Quot.inductionOn q fun y e => ?_
      obtain ⟨g,hg⟩ := orb (X := X) (x := S.incX y) (y := x) e
      exact ⟨y,⟨⟨g,hg⟩⟩⟩

lemma balance : IsBijective (balActionMap S) ↔ IsGroupoidEquiv S := by
  constructor
  · intro h
    refine ⟨faithful S, ?_, ?_⟩
    · intro a b f
      let R : Setoid (G.carrier × S.Y.carrier) :=
        ⟨fun p q => ∃ n, p.1 = G.mul q.1 (S.incG n) ∧ S.Y.act n p.2 = q.2,
          fun p => ⟨S.N.one, by rw [S.incG_one, G.mul_one], S.Y.one_act _⟩,
          by
            rintro p q ⟨n,hg,hy⟩
            exact ⟨S.N.inv n, by rw [hg, G.mul_assoc, ← S.incG_mul, S.N.mul_inv_cancel,
              S.incG_one, G.mul_one], by rw [← hy, ← S.Y.mul_act, S.N.inv_mul_cancel, S.Y.one_act]⟩,
          by
            rintro p q r ⟨n,hg,hy⟩ ⟨m,kg,ky⟩
            exact ⟨S.N.mul m n, by rw [hg, kg, G.mul_assoc, S.incG_mul],
              by rw [S.Y.mul_act, hy, ky]⟩⟩
      let t : BalancedProd S → Quotient R := Quot.lift (Quotient.mk R) (by
        rintro p q ⟨n,hg,hy⟩
        apply Quotient.sound
        exact ⟨n, by rw [hg, G.mul_assoc, ← S.incG_mul, S.N.inv_mul_cancel,
          S.incG_one, G.mul_one], hy.symm⟩)
      have e := h.1 (Quot.mk _ (f.val,a)) (Quot.mk _ (G.one,b))
        (f.property.trans (X.one_act _).symm)
      obtain ⟨n,hg,hy⟩ := @Quotient.exact _ R (f.val,a) (G.one,b) (congrArg t e)
      exact ⟨⟨n,hy⟩, Subtype.ext (hg.trans (G.one_mul _)).symm⟩
    · intro x
      obtain ⟨q,hq⟩ := h.2 x
      revert hq
      exact Quot.inductionOn q fun p e => ⟨p.2,⟨⟨p.1,e⟩⟩⟩
  · intro h
    constructor
    · refine fun a b => Quot.inductionOn a fun p => Quot.inductionOn b fun q => ?_
      change X.act p.1 (S.incX p.2) = X.act q.1 (S.incX q.2) → _
      intro e
      obtain ⟨f,hf⟩ := h.2.1 p.2 q.2 ⟨G.mul (G.inv q.1) p.1, by
        rw [X.mul_act, e, ← X.mul_act, G.inv_mul_cancel, X.one_act]⟩
      have he : S.incG f.val = G.mul (G.inv q.1) p.1 := congrArg Subtype.val hf
      have hp : p.1 = G.mul q.1 (S.incG f.val) := by
        rw [he, ← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
      exact Quot.sound ⟨f.val, by rw [hp, G.mul_assoc, ← S.incG_mul, S.N.mul_inv_cancel,
        S.incG_one, G.mul_one], f.property.symm⟩
    · intro x
      obtain ⟨y,⟨g⟩⟩ := h.2.2 x
      exact ⟨Quot.mk _ (g.val,y),g.property⟩

variable (K : BaseField)

local instance cr (L : BaseField) : CommRing L.carrier :=
  letI : Add L.carrier := ⟨L.add⟩
  letI : Mul L.carrier := ⟨L.mul⟩
  letI : Neg L.carrier := ⟨L.neg⟩
  letI : Zero L.carrier := ⟨L.zero⟩
  letI : One L.carrier := ⟨L.one⟩
  CommRing.ofMinimalAxioms L.add_assoc L.zero_add L.add_left_neg L.mul_assoc
    L.mul_comm L.one_mul L.left_distrib

lemma ka (a b : K.carrier) : K.add a b = a + b := rfl
lemma km (a b : K.carrier) : K.mul a b = a * b := rfl
lemma kn (a : K.carrier) : K.neg a = -a := rfl
lemma kz : K.zero = 0 := rfl
lemma ko : K.one = 1 := rfl

lemma cancelK {a b c : K.carrier} (ha : a ≠ K.zero) (h : a * b = a * c) : b = c := by
  have e : K.inv a * a = 1 := (mul_comm ..).trans (K.mul_inv_cancel a ha)
  simpa only [← mul_assoc, e, one_mul] using congrArg (K.inv a * ·) h

lemma detM (A B : Mat2 K) :
    matDet K (matMul K A B) = matDet K A * matDet K B := by
  simp only [matDet,matMul,ka,km,kn]
  ring

lemma assocM (A B C : Mat2 K) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  simp only [matMul, Mat2.mk.injEq, ka, km]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

lemma leftM (A : Mat2 K) : matMul K (matOne K) A = A := by
  simp [matMul,matOne,ka,km,kz,ko]

lemma rightM (A : Mat2 K) : matMul K A (matOne K) = A := by
  simp [matMul,matOne,ka,km,kz,ko]

abbrev InvertM := {A : Mat2 K // matDet K A ≠ K.zero}

def unitM : InvertM K := ⟨matOne K, by
  have h : (1 : K.carrier) ≠ 0 := K.zero_ne_one.symm
  simpa [matDet,matOne,ka,km,kn,kz,ko] using h⟩

def prodM (A B : InvertM K) : InvertM K := ⟨matMul K A.val B.val, by
  rw [detM]
  intro e
  exact B.property (cancelK K A.property (e.trans (mul_zero _).symm))⟩

def adj (A : InvertM K) : Mat2 K :=
  let t := K.inv (matDet K A.val)
  ⟨A.val.d * t, -(A.val.b * t), -(A.val.c * t), A.val.a * t⟩

lemma invL (A : InvertM K) : matMul K (adj K A) A.val = matOne K := by
  have h : matDet K A.val * K.inv (matDet K A.val) = 1 := K.mul_inv_cancel _ A.property
  simp only [adj, matMul, matOne, Mat2.mk.injEq, ka,km,kz,ko,matDet,kn] at h ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> first | ring1 | linear_combination h

lemma invR (A : InvertM K) : matMul K A.val (adj K A) = matOne K := by
  have h : matDet K A.val * K.inv (matDet K A.val) = 1 := K.mul_inv_cancel _ A.property
  simp only [adj, matMul, matOne, Mat2.mk.injEq, ka,km,kz,ko,matDet,kn] at h ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> first | ring1 | linear_combination h

def inverseM (A : InvertM K) : InvertM K := ⟨adj K A, by
  intro e
  apply (unitM K).property
  change matDet K (matOne K) = K.zero
  rw [← invL K A, detM, e]
  exact zero_mul _⟩

def general : SimpleGroup where
  carrier := InvertM K
  one := unitM K
  mul := prodM K
  inv := inverseM K
  mul_assoc _ _ _ := Subtype.ext (assocM K ..)
  one_mul _ := Subtype.ext (leftM K _)
  mul_one _ := Subtype.ext (rightM K _)
  inv_mul_cancel _ := Subtype.ext (invL K _)
  mul_inv_cancel _ := Subtype.ext (invR K _)

abbrev Regular := {M : Mat2 K // ∃ (P : InvertM K) (a b : K.carrier),
  a ≠ b ∧ matMul K M P.val = matMul K P.val (matDiag K a b)}

lemma composeM {A B C P Q : Mat2 K}
    (h : matMul K A P = matMul K P B) (k : matMul K B Q = matMul K Q C) :
    matMul K A (matMul K P Q) = matMul K (matMul K P Q) C := by
  rw [← assocM, h, assocM, k, assocM]

lemma conjEq (P : InvertM K) (M : Mat2 K) :
    matMul K (matMul K (matMul K P.val M) (adj K P)) P.val = matMul K P.val M := by
  rw [assocM, invL, rightM]

def conjugate (P : InvertM K) (M : Regular K) : Regular K :=
  ⟨matMul K (matMul K P.val M.val) (adj K P), by
    obtain ⟨Q,a,b,h,e⟩ := M.property
    exact ⟨prodM K P Q,a,b,h,composeM K (conjEq K P _) e⟩⟩

lemma uniq (P : InvertM K) (M T : Regular K)
    (h : matMul K T.val P.val = matMul K P.val M.val) : conjugate K P M = T := by
  apply Subtype.ext
  change matMul K (matMul K P.val M.val) (adj K P) = T.val
  rw [← h, assocM, invR, rightM]

def ambient : GroupAction (general K) where
  carrier := Regular K
  act := conjugate K
  one_act M := uniq K (unitM K) M M ((rightM K _).trans (leftM K _).symm)
  mul_act P Q M := uniq K (prodM K P Q) M _
    (composeM K (conjEq K P (conjugate K Q M).val) (conjEq K Q M.val))

abbrev MonoM := {P : InvertM K // IsMonomial K P.val}

def monoGroup : SimpleGroup where
  carrier := MonoM K
  one := ⟨unitM K, Or.inl ⟨rfl,rfl⟩⟩
  mul P Q := ⟨prodM K P.val Q.val, by
    change IsMonomial K (matMul K P.val.val Q.val.val)
    rcases P.property with ⟨h,i⟩ | ⟨h,i⟩ <;> rcases Q.property with ⟨j,k⟩ | ⟨j,k⟩ <;>
      simp [IsMonomial,matMul,h,i,j,k,ka,km,kz]⟩
  inv P := ⟨inverseM K P.val, by
    change IsMonomial K (adj K P.val)
    rcases P.property with ⟨h,i⟩ | ⟨h,i⟩ <;> simp [IsMonomial,adj,h,i,kz]⟩
  mul_assoc _ _ _ := Subtype.ext (Subtype.ext (assocM K ..))
  one_mul _ := Subtype.ext (Subtype.ext (leftM K _))
  mul_one _ := Subtype.ext (Subtype.ext (rightM K _))
  inv_mul_cancel _ := Subtype.ext (Subtype.ext (invL K _))
  mul_inv_cancel _ := Subtype.ext (Subtype.ext (invR K _))

abbrev PairD := {p : K.carrier × K.carrier // p.1 ≠ p.2}

def diagM (p : PairD K) : Regular K :=
  ⟨matDiag K p.val.1 p.val.2, unitM K, p.val.1, p.val.2, p.property,
    (rightM K _).trans (leftM K _).symm⟩

lemma diagInj (p q : PairD K) (h : diagM K p = diagM K q) : p = q :=
  Subtype.ext (Prod.ext (congrArg (fun M : Regular K => M.val.a) h)
    (congrArg (fun M : Regular K => M.val.d) h))

lemma stable (P : MonoM K) (p : PairD K) :
    ∃ q, diagM K q = conjugate K P.val (diagM K p) := by
  rcases P.property with ⟨h,i⟩ | ⟨h,i⟩
  · refine ⟨p, (uniq K _ _ _ ?_).symm⟩
    simp [diagM,matDiag,matMul,h,i,ka,km,kz,mul_comm]
  · refine ⟨⟨(p.val.2,p.val.1), Ne.symm p.property⟩, (uniq K _ _ _ ?_).symm⟩
    simp [diagM,matDiag,matMul,h,i,ka,km,kz,mul_comm]

noncomputable def smallAct : GroupAction (monoGroup K) where
  carrier := PairD K
  act P p := Classical.choose (stable K P p)
  one_act p := diagInj K _ _ ((Classical.choose_spec (stable K (monoGroup K).one p)).trans
    ((ambient K).one_act (diagM K p)))
  mul_act P Q p := by
    apply diagInj K
    refine (Classical.choose_spec (stable K ((monoGroup K).mul P Q) p)).trans ?_
    refine Eq.trans ?_ (Classical.choose_spec (stable K P (Classical.choose (stable K Q p)))).symm
    refine Eq.trans ?_ (congrArg (conjugate K (P : MonoM K).val) (Classical.choose_spec (stable K Q p))).symm
    exact (ambient K).mul_act (P : MonoM K).val (Q : MonoM K).val (diagM K p)

noncomputable def inclusion : SubAction (general K) (ambient K) where
  N := monoGroup K
  Y := smallAct K
  incG := fun P : MonoM K => P.val
  incG_inj _ _ := Subtype.ext
  incG_one := rfl
  incG_mul _ _ := rfl
  incX := diagM K
  incX_inj := diagInj K
  equivar P p := Classical.choose_spec (stable K P p)

lemma transporter (P : InvertM K) (p q : PairD K)
    (h : conjugate K P (diagM K p) = diagM K q) : IsMonomial K P.val := by
  have e : matMul K (diagM K q).val P.val = matMul K P.val (diagM K p).val := by
    rw [← h]
    exact conjEq K P _
  simp [diagM,matDiag,matMul,ka,km,kz] at e
  obtain ⟨a,b,c,d⟩ := e
  by_cases ha : P.val.a = K.zero
  · by_cases hd : P.val.d = K.zero
    · exact Or.inr ⟨ha,hd⟩
    have ed := cancelK K hd ((mul_comm ..).trans d)
    left
    constructor
    · by_contra hb
      exact q.property ((cancelK K hb ((mul_comm ..).trans b)).trans ed.symm)
    · by_contra hc
      exact p.property ((cancelK K hc ((mul_comm ..).trans c)).symm.trans ed)
  · have ea := cancelK K ha ((mul_comm ..).trans a)
    left
    constructor
    · by_contra hb
      exact p.property (ea.symm.trans (cancelK K hb ((mul_comm ..).trans b)))
    · by_contra hc
      exact q.property (ea.trans (cancelK K hc ((mul_comm ..).trans c)).symm)

lemma exampleEquiv : IsGroupoidEquiv (inclusion K) := by
  refine ⟨faithful _, ?_, ?_⟩
  · intro p q g
    let P : MonoM K := ⟨g.val, transporter K g.val p q g.property⟩
    have e : (smallAct K).act P p = q :=
      diagInj K _ _ ((Classical.choose_spec (stable K P p)).trans g.property)
    exact ⟨⟨P,e⟩,rfl⟩
  · intro M
    obtain ⟨P,a,b,h,e⟩ := (M : Regular K).property
    let p : PairD K := ⟨(a,b),h⟩
    exact ⟨p,⟨⟨P,uniq K P (diagM K p) M e⟩⟩⟩

lemma identityBij (A : Type) : IsBijective (fun a : A => a) :=
  ⟨fun _ _ h => h, fun a => ⟨a,rfl⟩⟩

def trivialG : SimpleGroup where
  carrier := Unit
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel _ := rfl
  mul_inv_cancel _ := rfl

def twoG : SimpleGroup where
  carrier := Bool
  one := false
  mul := Bool.xor
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl

def fixedAct (H : SimpleGroup) (A : Type) : GroupAction H :=
  ⟨A, fun _ a => a, fun _ => rfl, fun _ _ _ => rfl⟩

def firstEx : SubAction twoG (fixedAct twoG Unit) :=
  ⟨trivialG, fixedAct trivialG Unit, fun _ => false, fun _ _ _ => rfl, rfl,
    fun _ _ => rfl, id, fun _ _ h => h, fun _ _ => rfl⟩

def secondEx : SubAction trivialG (fixedAct trivialG Bool) :=
  ⟨trivialG, fixedAct trivialG Unit, id, fun _ _ h => h, rfl,
    fun _ _ => rfl, fun _ => false, fun _ _ _ => rfl, fun _ _ => rfl⟩

lemma firstOrbit : IsBijective (orbitMap firstEx) := by
  constructor
  · exact fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ _ => rfl
  · exact fun a => Quot.inductionOn a fun _ => ⟨Quot.mk _ (),rfl⟩

lemma firstFail : ¬ InertiaIso firstEx := by
  intro h
  obtain ⟨f,hf⟩ := (h ()).2 ⟨true,rfl⟩
  have e : false = true := congrArg Subtype.val hf
  cases e

lemma secondInertia : InertiaIso secondEx := by
  intro y
  exact ⟨faithful _ _ _, fun g => ⟨⟨(),rfl⟩,Subtype.ext rfl⟩⟩

lemma secondFail : ¬ IsBijective (orbitMap secondEx) := by
  intro h
  obtain ⟨q,hq⟩ := h.2 (Quot.mk _ true)
  revert hq
  refine Quot.inductionOn q fun _ e => ?_
  obtain ⟨_,he⟩ := orb (X := fixedAct trivialG Bool) (x := false) (y := true) e
  change false = true at he
  cases he

end OMA.Aux_mo_120550

open OMA.Aux_mo_120550

theorem OMA.solution : type_of% @OMA.S_mo_120550.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro G X S
    refine ⟨criterion S, (balance S).trans (criterion S), ?_⟩
    exact fun h z => Quot.inductionOn z fun p => X.mul_act h p.1 (S.incX p.2)
  · intro G H X Y S T φ hs ht
    have a := (criterion S).mpr hs
    have b := (criterion T).mpr ht
    refine ⟨a,b,(balance S).mpr a,(balance T).mpr b,?_⟩
    refine fun z => Quot.inductionOn z fun p => ?_
    exact (φ.actX p.1 (S.incX p.2)).trans (congrArg (Y.act (φ.mapG p.1)) (φ.commX p.2))
  · intro K
    have h := exampleEquiv K
    have e := (criterion _).mp h
    exact ⟨general K,ambient K,inclusion K,fun P => P,fun M => M,fun P => P,fun p => p,
      identityBij _,identityBij _,identityBij _,identityBij _,rfl,fun _ _ => rfl,
      fun P M => conjEq K P (M : Regular K).val,fun _ => rfl,fun _ => rfl,
      e.1,e.2,h,(balance _).mpr h⟩
  · have h : ¬ IsGroupoidEquiv firstEx := fun e => firstFail ((criterion _).mp e).2
    exact ⟨_,_,firstEx,firstOrbit,firstFail,h,fun e => h ((balance _).mp e)⟩
  · have h : ¬ IsGroupoidEquiv secondEx := fun e => secondFail ((criterion _).mp e).1
    exact ⟨_,_,secondEx,secondInertia,secondFail,h,fun e => h ((balance _).mp e)⟩
