import OMAStatements.S_mo_417529
import Mathlib

-- Problem: mo-417529
-- Upstream: https://mathoverflow.net/questions/417529
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_417529
open OMA.S_mo_417529
variable {K : Type} [Field K] {q : K}

lemma equiv (hq : q ≠ 0) : IsBilinear (qBracket q) ∧ IsUqEquivariant q (qBracket q) := by
  unfold IsBilinear IsUqEquivariant
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [qBracket, vSmul, vAdd, actE, actF, actK, actKInv, Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> try ring1
  all_goals field_simp <;> ring

lemma scale {B : Vec3 K → Vec3 K → Vec3 K} (b : IsBilinear B)
    (e : IsUqEquivariant q B) (t : K) :
    IsBilinear (fun x y => vSmul t (B x y)) ∧
    IsUqEquivariant q (fun x y => vSmul t (B x y)) := by
  unfold IsBilinear IsUqEquivariant
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z; dsimp only; rw [b.1]
    simp [vAdd, vSmul, mul_add]
  · intro c x y; dsimp only; rw [b.2.1]
    simp [vSmul, mul_left_comm]
  · intro x y z; dsimp only; rw [b.2.2.1]
    simp [vAdd, vSmul, mul_add]
  · intro c x y; dsimp only; rw [b.2.2.2]
    simp [vSmul, mul_left_comm]
  · intro x y; dsimp only; rw [e.1]
    simp [vSmul, actK, mul_left_comm]
  · intro x y
    have h := congrArg (vSmul t) (e.2.1 x y)
    simpa [vAdd, vSmul, actE, mul_add, mul_left_comm] using h
  · intro x y
    have h := congrArg (vSmul t) (e.2.2 x y)
    simpa [vAdd, vSmul, actF, actKInv, mul_add, mul_left_comm] using h

lemma decomp (x : Vec3 K) :
    x = vAdd (vAdd (vSmul x.1 ePlus) (vSmul x.2.1 eCartan)) (vSmul x.2.2 eMinus) := by
  simp [vAdd, vSmul, ePlus, eCartan, eMinus]

lemma uniqueB (hq : q ≠ 0) (hs : q^2 + 1 ≠ 0) (hn : q^2 ≠ 1)
    (B : Vec3 K → Vec3 K → Vec3 K) (b : IsBilinear B) (e : IsUqEquivariant q B) :
    ∃ t : K, ∀ x y, B x y = vSmul t (qBracket q x y) := by
  have hd : q + q⁻¹ ≠ 0 := by
    intro h
    apply hs
    linear_combination q * h - (inv_mul_cancel₀ hq)
  have hk : actK q ePlus = vSmul (q^2) ePlus := by simp [actK, vSmul, ePlus]
  have hm : actK q eMinus = vSmul (q^2)⁻¹ eMinus := by simp [actK, vSmul, eMinus]
  have h := e.1 ePlus eMinus
  rw [hk, hm, b.2.1, b.2.2.2] at h
  simp [vSmul, actK, hq] at h
  let t := (B ePlus eMinus).2.1 / (-q^3)
  let C := fun x y => vSmul t (qBracket q x y)
  obtain ⟨c,f⟩ : IsBilinear C ∧ IsUqEquivariant q C :=
    scale (equiv hq).1 (equiv hq).2 t
  have fixpoint (r a : K) (nr : r ≠ 1) (ha : a = r * a) : a = 0 := by
    apply (mul_eq_zero.mp (show (r - 1) * a = 0 by linear_combination -ha)).resolve_left
    exact sub_ne_zero.mpr nr
  have pm : B ePlus eMinus = C ePlus eMinus := by
    apply Prod.ext
    · simpa [C,vSmul,qBracket,ePlus,eMinus] using fixpoint _ _ hn (congrArg Prod.fst h)
    apply Prod.ext
    · simp [C,vSmul,qBracket,ePlus,eMinus,t]
      field_simp
    · simpa [C,vSmul,qBracket,ePlus,eMinus] using
        fixpoint _ _ (show (q^2)⁻¹ ≠ 1 by simpa using hn) (congrArg (fun x => x.2.2) h)
  have stepE (y : Vec3 K) (hy : B ePlus y = C ePlus y) :
      B ePlus (actE q y) = C ePlus (actE q y) := by
    have z : actE q ePlus = vSmul 0 ePlus := by simp [actE,ePlus,vSmul]
    have a := e.2.1 ePlus y
    have d := f.2.1 ePlus y
    rw [z,b.2.1,hy] at a
    rw [z,c.2.1] at d
    simpa [vAdd,vSmul] using a.trans d.symm
  have ph := stepE _ pm
  rw [show actE q eMinus = eCartan by simp [actE,eMinus,eCartan]] at ph
  have cancel (u v : Vec3 K) (hu : vSmul (q + q⁻¹) u = vSmul (q + q⁻¹) v) : u = v := by
    simpa [vSmul, ← mul_assoc, hd] using congrArg (vSmul (q + q⁻¹)⁻¹) hu
  have pp := stepE _ ph
  rw [show actE q eCartan = vSmul (q + q⁻¹) ePlus by simp [actE,eCartan,ePlus,vSmul],
    b.2.2.2,c.2.2.2] at pp
  have row (y : Vec3 K) : B ePlus y = C ePlus y := by
    rw [decomp y]
    simp only [b.2.2.1,c.2.2.1,b.2.2.2,c.2.2.2, cancel _ _ pp,ph,pm]
  have stepF (x : Vec3 K) (r : K) (hx : actKInv q x = vSmul r x)
      (hr : ∀ y, B x y = C x y) (y : Vec3 K) :
      B (actF q x) y = C (actF q x) y := by
    have a := e.2.2 x y
    have d := f.2.2 x y
    rw [hx,b.2.1,hr,hr] at a
    rw [hx,c.2.1] at d
    have g := a.trans d.symm
    simp [vAdd] at g
    exact Prod.ext g.1 (Prod.ext g.2.1 g.2.2)
  have rh := stepF ePlus (q^2)⁻¹ (by simp [actKInv,ePlus,vSmul]) row
  rw [show actF q ePlus = eCartan by simp [actF,ePlus,eCartan]] at rh
  have rm (y : Vec3 K) : B eMinus y = C eMinus y := by
    have g := stepF eCartan 1 (by simp [actKInv,eCartan,vSmul]) rh y
    rw [show actF q eCartan = vSmul (q + q⁻¹) eMinus by simp [actF,eCartan,eMinus,vSmul],
      b.2.1,c.2.1] at g
    exact cancel _ _ g
  refine ⟨t, fun x y => ?_⟩
  change B x y = C x y
  rw [decomp x]
  simp only [b.1,c.1,b.2.1,c.2.1,row,rh,rm]

lemma coords (hs : q^2 + 1 ≠ 0) {x v : Vec3 K}
    (h : qBracket q x v = vZero) :
    x.2.1 * v.1 = q^2 * x.1 * v.2.1 ∧ x.2.2 * v.2.1 = q^2 * x.2.1 * v.2.2 ∧
    q^3 * x.2.2 * v.1 + (1 - q^4) * x.2.1 * v.2.1 - q^3 * x.1 * v.2.2 = 0 := by
  simp only [qBracket,vZero,Prod.mk.injEq] at h
  refine ⟨mul_left_cancel₀ hs ?_, mul_left_cancel₀ hs ?_, h.2.1⟩
  · linear_combination h.1
  · linear_combination h.2.2

open Classical in
lemma spanKer (hq : q ≠ 0) (hs : q^2 + 1 ≠ 0) {x v : Vec3 K}
    (hx : x ≠ vZero) (h : qBracket q x v = vZero) :
    ∃ t : K, v = vSmul t (if x.2.1 = 0 then x else twistedKerGen q x) := by
  obtain ⟨a,b,c⟩ := coords hs h
  split
  next hz =>
    rw [hz] at a b c
    have d : x.2.2 * v.1 = x.1 * v.2.2 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hq)
      linear_combination c
    by_cases ha : x.1 = 0
    · have hc : x.2.2 ≠ 0 := fun he => hx (Prod.ext ha (Prod.ext hz he))
      have hv : v.2.1 = 0 := by simpa [hc] using b
      have hw : v.1 = 0 := by simpa [ha,hc] using d
      exact ⟨v.2.2 / x.2.2, by simp [vSmul,ha,hz,hc]; exact Prod.ext hw (Prod.ext hv rfl)⟩
    · have hv : v.2.1 = 0 := by simpa [ha,hq] using a.symm
      refine ⟨v.1 / x.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · simp [vSmul,ha]
      · simp [vSmul,hz,hv]
      · dsimp [vSmul]; field_simp; linear_combination -d
  next hz =>
    refine ⟨v.2.1 / (x.2.1 * q^2), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · dsimp [vSmul,twistedKerGen]; field_simp; linear_combination a
    · simp [vSmul,twistedKerGen,hz,hq]
    · dsimp [vSmul,twistedKerGen]; field_simp; linear_combination -b

lemma wedge (hq : q ≠ 0) (hs : q^2 + 1 ≠ 0) {x u v : Vec3 K}
    (hx : x ≠ vZero) (hu : qBracket q x u = vZero) (hv : qBracket q x v = vZero) :
    WedgeZero u v := by
  obtain ⟨s,rfl⟩ := spanKer hq hs hx hu
  obtain ⟨t,rfl⟩ := spanKer hq hs hx hv
  simp only [WedgeZero,vSmul]
  exact ⟨by ring,by ring,by ring⟩

lemma selfB (q : K) (x : Vec3 K) :
    qBracket q x x = vSmul (-(q^4 - 1) * x.2.1) x := by
  simp only [qBracket,vSmul,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

lemma twist (q : K) (x : Vec3 K) :
    qBracket q x (twistedKerGen q x) =
      (0, (q^4 - 1) * q^2 * (x.1 * x.2.2 * q - x.2.1^2), 0) := by
  simp only [qBracket,twistedKerGen,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

open Classical in
lemma kerIff (hq : q ≠ 0) (hs : q^2 + 1 ≠ 0) {x g : Vec3 K}
    (hx : x ≠ vZero) (hg : (if x.2.1 = 0 then x else twistedKerGen q x) = g)
    (hz : qBracket q x g = vZero) (v : Vec3 K) :
    qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t g := by
  constructor
  · intro h
    rw [← hg]
    exact spanKer hq hs hx h
  · rintro ⟨t,rfl⟩
    rw [(equiv hq).1.2.2.2,hz]
    simp [vSmul,vZero]

lemma quantum (hq : q ≠ 0) (hn : q^2 ≠ 1) (hs : q^2 + 1 ≠ 0) :
    ∀ x : Vec3 K, (∀ v, qBracket q x v = vZero → v = vZero) ↔
      x.2.1 ≠ 0 ∧ x.1 * x.2.2 * q ≠ x.2.1^2 := by
  have hf : q^4 - 1 ≠ 0 := by
    rw [show q^4 - 1 = (q^2 - 1)*(q^2 + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hn) hs
  intro x
  constructor
  · intro h
    have hb : x.2.1 ≠ 0 := by
      intro hz
      have hx := h x (by rw [selfB]; simp [hz,vZero,vSmul])
      have he := h ePlus (by simp [hx,qBracket,vZero])
      simp [vZero,ePlus] at he
    refine ⟨hb, fun hc => ?_⟩
    have he := h (twistedKerGen q x) (by rw [twist,hc]; simp [vZero])
    exact mul_ne_zero hb (pow_ne_zero 2 hq) (congrArg (fun y => y.2.1) he)
  · rintro ⟨hb,hc⟩ v hv
    have hx : x ≠ vZero := fun he => hb (congrArg (fun y => y.2.1) he)
    obtain ⟨t,ht⟩ := spanKer hq hs hx hv
    rw [if_neg hb] at ht
    rw [ht,(equiv hq).1.2.2.2,twist] at hv
    have ht0 : t = 0 := (mul_eq_zero.mp (show
        t * ((q^4 - 1) * q^2 * (x.1 * x.2.2 * q - x.2.1^2)) = 0 from
          congrArg (fun y => y.2.1) hv)).resolve_right
            (mul_ne_zero (mul_ne_zero hf (pow_ne_zero 2 hq)) (sub_ne_zero.mpr hc))
    simp [ht,ht0,vSmul,vZero]

end OMA.Aux_mo_417529

open OMA.S_mo_417529 OMA.Aux_mo_417529

theorem OMA.solution : type_of% @OMA.S_mo_417529.main := by
  refine ⟨fun _ _ _ h => equiv h, fun _ _ _ B h s n _ _ b e => uniqueB h s n B b e,
    ?_, fun _ _ _ _ _ _ h s x u v => wedge h s x u v, ?_, ?_⟩
  · intros
    unfold detAd
    ring
  · intro K _ h
    refine ⟨?_,?_,?_,?_⟩
    · intros
      simp only [vAdd,qBracket,vZero,Prod.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    · intros
      simp only [vAdd,qBracket,vZero,Prod.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    · intro x; unfold detAd; ring
    · intro x hx
      apply kerIff one_ne_zero (by rw [one_pow, one_add_one_eq_two]; exact h) hx
      · simp [twistedKerGen]
      · rw [selfB]; simp [vSmul,vZero]
  · intro K _ q hq hn hs
    have plane (x : Vec3 K) (hx : x ≠ vZero) (hb : x.2.1 = 0) :
        ∀ v, qBracket q x v = vZero ↔ ∃ t, v = vSmul t x :=
      kerIff hq hs hx (if_pos hb) (by rw [selfB]; simp [hb,vSmul,vZero])
    have cone (x : Vec3 K) (hb : x.2.1 ≠ 0) (hc : x.1 * x.2.2 * q = x.2.1^2) :
        twistedKerGen q x ≠ vZero ∧ qBracket q x x ≠ vZero ∧
        ∀ v, qBracket q x v = vZero ↔ ∃ t, v = vSmul t (twistedKerGen q x) := by
      have hx : x ≠ vZero := fun he => hb (congrArg (fun y => y.2.1) he)
      refine ⟨?_,?_,kerIff hq hs hx (if_neg hb) (by rw [twist,hc]; simp [vZero])⟩
      · intro he
        exact mul_ne_zero hb (pow_ne_zero 2 hq) (congrArg (fun y => y.2.1) he)
      · rw [selfB, show q^4 - 1 = (q^2 - 1)*(q^2 + 1) by ring]
        intro he
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
          (mul_ne_zero (sub_ne_zero.mpr hn) hs)) hb) hb (congrArg (fun y => y.2.1) he)
    refine ⟨selfB q, ?_, quantum hq hn hs, plane, cone,
      (quantum hq hn hs eCartan).2 (by simp [eCartan]),
      plane ePlus (by simp [ePlus,vZero]) rfl,
      (cone (1,q,q) hq (by dsimp; ring)).2,
      plane eMinus (by simp [eMinus,vZero]) rfl⟩
    intro x
    constructor
    · intro h
      by_contra hx
      have w := (wedge hq hs hx (h ePlus) (h eCartan)).1
      simp [ePlus,eCartan] at w
    · rintro rfl v
      simp [qBracket,vZero]
