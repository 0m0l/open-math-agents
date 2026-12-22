import OMAStatements.S_mo_256078

namespace OMA.R256078
open OMA.S_mo_256078
abbrev Aut := MulAut F₂
abbrev X : F₂ := FreeGroup.of (0 : Fin 2)
abbrev Y : F₂ := FreeGroup.of (1 : Fin 2)

lemma homExt {G : Type*} [Group G] {f g : F₂ →* G} (hx : f X = g X) (hy : f Y = g Y) : f = g :=
  FreeGroup.ext_hom _ _ (by intro i; fin_cases i <;> assumption)

lemma autExt {a b : Aut} (hx : a X = b X) (hy : a Y = b Y) : a = b := by
  apply MulEquiv.toMonoidHom_injective
  exact homExt hx hy

def hom (x y : F₂) : F₂ →* F₂ := FreeGroup.lift ![x,y]
@[simp] lemma homX (x y : F₂) : hom x y X = x := by simp [hom]
@[simp] lemma homY (x y : F₂) : hom x y Y = y := by simp [hom]

def auto (x y x' y' : F₂)
    (h₀ : hom x' y' x = X) (h₁ : hom x' y' y = Y)
    (h₂ : hom x y x' = X) (h₃ : hom x y y' = Y) : Aut where
  toFun := hom x y
  invFun := hom x' y'
  left_inv w := DFunLike.congr_fun (homExt (f := (hom x' y').comp (hom x y)) (g := MonoidHom.id _) (by simpa using h₀) (by simpa using h₁)) w
  right_inv w := DFunLike.congr_fun (homExt (f := (hom x y).comp (hom x' y')) (g := MonoidHom.id _) (by simpa using h₂) (by simpa using h₃)) w
  map_mul' := _root_.map_mul (hom x y)

def I : Aut := auto X⁻¹ Y X⁻¹ Y (by simp) (by simp) (by simp) (by simp)
def J : Aut := auto Y⁻¹ X Y X⁻¹ (by simp) (by simp) (by simp) (by simp)
def T : Aut := auto X (X*Y) X (X⁻¹*Y) (by simp) (by simp) (by simp) (by simp)

@[simp] lemma IX : I X = X⁻¹ := by change hom X⁻¹ Y X = X⁻¹; simp
@[simp] lemma IY : I Y = Y := by change hom X⁻¹ Y Y = Y; simp
@[simp] lemma JX : J X = Y⁻¹ := by change hom Y⁻¹ X X = Y⁻¹; simp
@[simp] lemma JY : J Y = X := by change hom Y⁻¹ X Y = X; simp
@[simp] lemma TX : T X = X := by change hom X (X*Y) X = X; simp
@[simp] lemma TY : T Y = X*Y := by change hom X (X*Y) Y = X*Y; simp
@[simp] lemma applyMul (a b : Aut) (w : F₂) : (a*b) w = a (b w) := rfl
@[simp] lemma applyOne (w : F₂) : (1 : Aut) w = w := rfl
lemma I2 : I*I = 1 := by apply autExt <;> simp
lemma J4 : (J*J)*(J*J) = 1 := by apply autExt <;> simp
lemma JT3 : (J*T)*(J*T)*(J*T) = 1 := by apply autExt <;> simp [mul_assoc]
lemma ITI : I*(T*T)*I = (T*T)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply autExt <;> simp [mul_assoc]

lemma six {Q : Type} [Group Q] (j t : Q) (hJ : j*j=1) (hT : t*t=1) (hR : (j*t)*(j*t)*(j*t)=1) :
    ∀ q ∈ Subgroup.closure ({j,t} : Set Q), q = 1 ∨ q = j ∨ q = t ∨ q = j*t ∨ q = t*j ∨ q = j*t*j := by
  have hji : j⁻¹ = j := (eq_inv_of_mul_eq_one_left hJ).symm
  have hti : t⁻¹ = t := (eq_inv_of_mul_eq_one_left hT).symm
  have hB : t*j*t = j*t*j := by
    have hh := congrArg (fun x : Q => x*t) (eq_inv_of_mul_eq_one_left hR)
    simpa [mul_inv_rev,hji,hti,mul_assoc,hT] using hh.symm
  let p (q : Q) := q = 1 ∨ q = j ∨ q = t ∨ q = j*t ∨ q = t*j ∨ q = j*t*j
  have hstep (a b : Q) (ha : a ∈ ({j,t} : Set Q)) (hb : p b) : p (a*b) := by
    rcases (show a=j ∨ a=t by simpa using ha) with rfl|rfl
    · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inr (Or.inl (mul_one _))
      · exact Or.inl hJ
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · simp [p,←mul_assoc,hJ]
      · simp [p,←mul_assoc]
      · simp [p,←mul_assoc,hJ]
    · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
      · simp [p]
      · simp [p]
      · exact Or.inl hT
      · simp [p,←mul_assoc,hB]
      · simp [p,←mul_assoc,hT]
      · have he : a*(j*a*j) = j*a := by rw [← hB,← mul_assoc,←mul_assoc,hT,one_mul]
        simp [p,he]
  intro q hq
  refine Subgroup.closure_induction_left (p := fun q _ => p q) (Or.inl rfl) (fun a ha b _ => hstep a b ha) ?_ hq
  intro a ha b _ hb
  have he : a⁻¹ = a := by rcases (show a=j ∨ a=t by simpa using ha) with rfl|rfl <;> assumption
  rw [he]
  exact hstep a b ha hb

lemma noSquare (n : ℕ) (hn1 : n ≠ 1) (hn2 : n ≠ 2)
    (h : ∀ x : Multiplicative (ZMod n × ZMod n), x^2 = 1) : False := by
  have hh := congrArg (fun x => (Multiplicative.toAdd x).1) (h (Multiplicative.ofAdd (1,0)))
  simp only [pow_two] at hh
  change (1 : ZMod n) + 1 = 0 at hh
  rw [one_add_one_eq_two] at hh
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using hh)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hh|hh <;> contradiction

lemma square_two (x : Klein) : x*x=1 := by
  change Multiplicative.toAdd x + Multiplicative.toAdd x = (0 : ZMod 2 × ZMod 2)
  rcases x with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> rfl
lemma invert_two (x : Klein) : x⁻¹=x := (eq_inv_of_mul_eq_one_left (square_two x)).symm

lemma fixesI (b : F₂ →* Klein) : b.comp I.toMonoidHom = b := by
  apply homExt <;> simp [invert_two]
lemma fixesJJ (b : F₂ →* Klein) : b.comp (J*J).toMonoidHom = b := by
  apply homExt <;> simp [invert_two]
lemma fixesTT (b : F₂ →* Klein) : b.comp (T*T).toMonoidHom = b := by
  apply homExt <;> simp [← mul_assoc,square_two]

def baseHom : F₂ →* Klein := FreeGroup.lift ![Multiplicative.ofAdd (1,0), Multiplicative.ofAdd (0,1)]
@[simp] lemma baseX : baseHom X = Multiplicative.ofAdd (1,0) := by simp [baseHom]
@[simp] lemma baseY : baseHom Y = Multiplicative.ofAdd (0,1) := by simp [baseHom]
def base : SurjHom Klein := ⟨baseHom, by
  rintro ⟨a,b⟩
  fin_cases a <;> fin_cases b
  · exact ⟨1,rfl⟩
  · exact ⟨Y,baseY⟩
  · exact ⟨X,baseX⟩
  · exact ⟨X*Y,by rw [map_mul,baseX,baseY]; rfl⟩⟩

section
variable {G : Type} [Group G]
def cls (u : SurjHom G) : GenClasses G := Quotient.mk _ u

def pre (a : Aut) (u : SurjHom G) : SurjHom G :=
  ⟨u.val.comp a.toMonoidHom, u.property.comp a.surjective⟩

lemma orbit (H : Subgroup Aut) (hj : J ∈ H) (ht : T ∈ H)
    {u v : SurjHom G} (h : Relation.EqvGen generatorStep u v) :
    ∃ a ∈ H, cls (pre a u) = cls v := by
  induction h with
  | rel u v h =>
    change conjugate u v ∨ (v.val X = (u.val Y)⁻¹ ∧ v.val Y = u.val X) ∨
      (v.val X = u.val X ∧ v.val Y = u.val X * u.val Y) at h
    rcases h with h | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨1,H.one_mem,Quotient.sound h⟩
    · refine ⟨J,hj,congrArg cls (Subtype.ext (homExt ?_ ?_))⟩
      · simpa [pre] using hx.symm
      · simpa [pre] using hy.symm
    · refine ⟨T,ht,congrArg cls (Subtype.ext (homExt ?_ ?_))⟩
      · simpa [pre] using hx.symm
      · simpa [pre] using hy.symm
  | refl u => exact ⟨1,H.one_mem,rfl⟩
  | symm u v _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨g,hg⟩ : conjugate (pre a u) v := Quotient.exact he
    refine ⟨a⁻¹,H.inv_mem ha,(Quotient.sound ?_).symm⟩
    refine ⟨g,fun w => ?_⟩
    have hh := hg (a.symm w)
    change v.val (a.symm w) = g * u.val (a (a.symm w)) * g⁻¹ at hh
    change v.val (a.symm w) = g * u.val w * g⁻¹
    simpa only [MulEquiv.apply_symm_apply] using hh
  | trans u v w _ _ ih₁ ih₂ =>
    obtain ⟨a,ha,hea⟩ := ih₁
    obtain ⟨b,hb,heb⟩ := ih₂
    obtain ⟨g,hg⟩ : conjugate (pre a u) v := Quotient.exact hea
    refine ⟨a*b,H.mul_mem ha hb, (Quotient.sound ?_).trans heb⟩
    exact ⟨g,fun z => hg (b z)⟩

lemma lift_exists (f : G →* Klein) (hf : Function.Surjective f)
    (P : Subgroup (Outer G)) (ht : regularOnFibers f hf P)
    (u : SurjHom G) (a : Aut) (h : (f.comp u.val).comp a.toMonoidHom = f.comp u.val) :
    ∃ A : MulAut G, (QuotientGroup.mk A : Outer G) ∈ P ∧ ∀ w, A (u.val w) = u.val (a w) := by
  have hq : induced f hf (cls u) = induced f hf (cls (pre a u)) := Subtype.ext h.symm
  obtain ⟨p,⟨A,hA,he⟩,_⟩ := ht.2 _ _ hq
  obtain ⟨g,hg⟩ : conjugate (postcompose A.toMonoidHom A.surjective u) (pre a u) := Quotient.exact he
  have hg1 : (QuotientGroup.mk (MulAut.conj g) : Outer G) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨g,rfl⟩
  refine ⟨MulAut.conj g * A, ?_, fun w => (hg w).symm⟩
  rw [QuotientGroup.mk_mul,hg1,one_mul,hA]
  exact p.property

def Good (P : Subgroup (Outer G)) (hc : ∀ p q : P, p*q = q*p) : Subgroup Aut := by
  refine
    { carrier := {a | ∀ u : SurjHom G, ∃ A : MulAut G,
        (QuotientGroup.mk A : Outer G) ∈ P ∧ (QuotientGroup.mk A : Outer G)^2 = 1 ∧
          ∀ w, A (u.val w) = u.val (a w)}
      one_mem' := ?hone
      mul_mem' := ?hmul
      inv_mem' := ?hinv }
  case hone =>
    intro u
    exact ⟨1,by simp, by simp,fun _ => rfl⟩
  case hmul =>
    rintro a b ha hb u
    obtain ⟨A,hA,hsA,heA⟩ := ha u
    obtain ⟨B,hB,hsB,heB⟩ := hb u
    refine ⟨A*B,?_,?_,?_⟩
    · rw [QuotientGroup.mk_mul]; exact P.mul_mem hA hB
    · rw [QuotientGroup.mk_mul]
      have he := congrArg Subtype.val (hc ⟨_,hA⟩ ⟨_,hB⟩)
      change (QuotientGroup.mk A : Outer G) * QuotientGroup.mk B = QuotientGroup.mk B * QuotientGroup.mk A at he
      rw [(show Commute (QuotientGroup.mk A : Outer G) (QuotientGroup.mk B) from he).mul_pow,hsA,hsB,mul_one]
    · intro w
      change A (B (u.val w)) = u.val (a (b w))
      rw [heB,heA]
  case hinv =>
    rintro a ha u
    obtain ⟨A,hA,hsA,heA⟩ := ha u
    refine ⟨A⁻¹, ?_, ?_, ?_⟩
    · rw [QuotientGroup.mk_inv]; exact P.inv_mem hA
    · rw [QuotientGroup.mk_inv, inv_pow, hsA, inv_one]
    · intro w
      apply A.injective
      change A (A.symm (u.val w)) = A (u.val (a.symm w))
      rw [MulEquiv.apply_symm_apply,heA,MulEquiv.apply_symm_apply]

instance goodNormal (P : Subgroup (Outer G)) (hc : ∀ p q : P, p*q = q*p) : (Good P hc).Normal where
  conj_mem a ha b := by
    intro u
    obtain ⟨A,hA,hs,he⟩ := ha (pre b u)
    refine ⟨A,hA,hs,?_⟩
    intro w
    change A (u.val w) = u.val (b (a (b.symm w)))
    have hh := he (b.symm w)
    change A (u.val (b (b.symm w))) = u.val (b (a (b.symm w))) at hh
    simpa only [MulEquiv.apply_symm_apply] using hh

lemma goodInvol (P : Subgroup (Outer G)) (hc : ∀ p q : P, p*q = q*p)
    (f : G →* Klein) (hf : Function.Surjective f) (ht : regularOnFibers f hf P)
    (a : Aut) (ha : a*a = 1) (he : ∀ b : F₂ →* Klein, b.comp a.toMonoidHom = b) :
    a ∈ Good P hc := by
  intro u
  obtain ⟨A,hA,h⟩ := lift_exists f hf P ht u a (he (f.comp u.val))
  have eA : A*A = 1 := by
    apply MulEquiv.ext
    intro x
    obtain ⟨w,rfl⟩ := u.property x
    change A (A (u.val w)) = u.val w
    rw [h,h,← applyMul,ha,applyOne]
  refine ⟨A,hA,?_,h⟩
  rw [pow_two,← QuotientGroup.mk_mul,eA]
  rfl

lemma goodTwist (P : Subgroup (Outer G)) (hc : ∀ p q : P, p*q = q*p)
    (f : G →* Klein) (hf : Function.Surjective f) (ht : regularOnFibers f hf P)
    (hI : I ∈ Good P hc) : T*T ∈ Good P hc := by
  intro u
  obtain ⟨A,hA,h⟩ := lift_exists f hf P ht u (T*T) (fixesTT (f.comp u.val))
  obtain ⟨B,hB,hsB,hb⟩ := hI u
  have ee : B*A*B*A = 1 := by
    apply MulEquiv.ext
    intro x
    obtain ⟨w,rfl⟩ := u.property x
    change B (A (B (A (u.val w)))) = u.val w
    rw [h,hb,h,hb]
    have hh : I*(T*T)*I*(T*T)=1 := by rw [ITI,inv_mul_cancel]
    exact congrArg (fun c : Aut => u.val (c w)) hh
  let m := QuotientGroup.mk' (inner G)
  have hBA := congrArg Subtype.val (hc ⟨_,hB⟩ ⟨_,hA⟩)
  change m B * m A = m A * m B at hBA
  refine ⟨A,hA,?_,h⟩
  change (m A)^2 = 1
  calc
    (m A)^2 = (m B)^2*(m A)^2 := by rw [show (m B)^2 = 1 from hsB,one_mul]
    _ = m B * (m B * m A) * m A := by simp [pow_two,mul_assoc]
    _ = m B * (m A * m B) * m A := by rw [hBA]
    _ = m (B*A*B*A) := by simp [mul_assoc]
    _ = 1 := by rw [ee,map_one]

lemma classLift (u : SurjHom G) (a : Aut) (A : MulAut G)
    (h : ∀ w, A (u.val w) = u.val (a w)) : autOnClasses A (cls u) = cls (pre a u) :=
  congrArg cls (Subtype.ext (MonoidHom.ext h))
end

lemma levelTwo (N : Subgroup Aut) [N.Normal] (hJ : J*J ∈ N) (hT : T*T ∈ N)
    (hf : ∀ a ∈ N, baseHom.comp a.toMonoidHom = baseHom)
    (a : Aut) (ha : baseHom.comp a.toMonoidHom = baseHom)
    (horb : QuotientGroup.mk' N a ∈ Subgroup.closure ({QuotientGroup.mk' N J, QuotientGroup.mk' N T} : Set (Aut ⧸ N))) : a ∈ N := by
  let m := QuotientGroup.mk' N
  have hin (z : Aut) (hz : z ∈ N) : m z = 1 := (QuotientGroup.eq_one_iff z).2 hz
  have hj : m J*m J=1 := by rw [← map_mul]; exact hin _ hJ
  have ht : m T*m T=1 := by rw [← map_mul]; exact hin _ hT
  have hr : (m J*m T)*(m J*m T)*(m J*m T)=1 := by simp only [← map_mul,JT3,map_one]
  have hc (r : Aut) (he : m a = m r) (w : F₂) : baseHom (r w) = baseHom w := by
    have hmem : a*r⁻¹ ∈ N := by
      apply (QuotientGroup.eq_one_iff _).1
      change m (a*r⁻¹) = 1
      rw [map_mul,map_inv,he,mul_inv_cancel]
    have e := DFunLike.congr_fun (hf _ hmem) (r w)
    change baseHom (a (r.symm (r w))) = baseHom (r w) at e
    rw [MulEquiv.symm_apply_apply] at e
    exact e.symm.trans (DFunLike.congr_fun ha w)
  rcases six (m J) (m T) hj ht hr (m a) horb with he|he|he|he|he|he
  · exact (QuotientGroup.eq_one_iff _).1 he
  · exfalso
    have e := hc J he X
    simp only [JX,map_inv,invert_two,baseX,baseY] at e
    exact (by decide : Multiplicative.ofAdd ((0,1) : ZMod 2 × ZMod 2) ≠ Multiplicative.ofAdd (1,0)) e
  · exfalso
    have e := hc T he Y
    simp only [TY,map_mul,baseX,baseY] at e
    exact (by decide : Multiplicative.ofAdd ((1,0) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (0,1) ≠ Multiplicative.ofAdd (0,1)) e
  · exfalso
    have e := hc (J*T) (by simpa only [map_mul] using he) X
    simp only [applyMul,TX,JX,map_inv,invert_two,baseX,baseY] at e
    exact (by decide : Multiplicative.ofAdd ((0,1) : ZMod 2 × ZMod 2) ≠ Multiplicative.ofAdd (1,0)) e
  · exfalso
    have e := hc (T*J) (by simpa only [map_mul] using he) X
    simp only [applyMul,JX,TY,map_inv,map_mul,invert_two,baseX,baseY] at e
    exact (by decide : Multiplicative.ofAdd ((1,0) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (0,1) ≠ Multiplicative.ofAdd (1,0)) e
  · exfalso
    have e := hc (J*T*J) (by simpa only [map_mul] using he) X
    simp only [applyMul,JX,TY,JY,map_inv,map_mul,invert_two,baseX,baseY] at e
    exact (by decide : Multiplicative.ofAdd ((0,1) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (1,0) ≠ Multiplicative.ofAdd (1,0)) e
end OMA.R256078

open OMA.S_mo_256078 OMA.R256078

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256078.main) := by
  rintro ⟨G,gG,_,n,_,hn1,hn2,_,_,f,hf,hq,_,⟨P,⟨e⟩,ht⟩,htrans⟩
  letI : Group G := gG
  have hc (p q : P) : p*q = q*p := by
    apply e.injective
    rw [map_mul,map_mul]
    exact mul_comm _ _
  let N := Good P hc
  letI : N.Normal := goodNormal P hc
  have hI : I ∈ N := goodInvol P hc f hf ht I I2 fixesI
  have hJ : J*J ∈ N := goodInvol P hc f hf ht (J*J) J4 fixesJJ
  have hT : T*T ∈ N := goodTwist P hc f hf ht hI
  obtain ⟨x,hx⟩ := hq base
  obtain ⟨u,rfl⟩ : ∃ u : SurjHom G, cls u = x := Quotient.exists_rep x
  have hu : f.comp u.val = baseHom := congrArg Subtype.val hx
  have hN (a : Aut) (ha : a ∈ N) : baseHom.comp a.toMonoidHom = baseHom := by
    obtain ⟨B,hB,_,h⟩ := ha u
    have he := ht.1 B hB (cls u)
    rw [classLift u a B h] at he
    have hh : (f.comp u.val).comp a.toMonoidHom = f.comp u.val := congrArg Subtype.val he
    rwa [hu] at hh
  apply noSquare n hn1 hn2
  intro z
  let p := e.symm z
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective p.val
  let v := postcompose A.toMonoidHom A.surjective u
  have hv : induced f hf (cls v) = induced f hf (cls u) := ht.1 A (hA ▸ p.property) (cls u)
  let m := QuotientGroup.mk' N
  let S := Subgroup.closure ({m J,m T} : Set (Aut ⧸ N))
  obtain ⟨a,ha,he⟩ := orbit (S.comap m) (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)) (htrans u v)
  have hah : (f.comp u.val).comp a.toMonoidHom = f.comp u.val :=
    congrArg Subtype.val ((congrArg (induced f hf) he).trans hv)
  rw [hu] at hah
  have haN := levelTwo N hJ hT hN a hah ha
  obtain ⟨B,hB,hsB,hB'⟩ := haN u
  have hpb : autOnClasses B (cls u) = cls v := (classLift u a B hB').trans he
  have heq : (⟨_,hB⟩ : P) = p := (ht.2 _ _ hv.symm).unique ⟨B,rfl,hpb⟩ ⟨A,hA,rfl⟩
  have hsq : (⟨_,hB⟩ : P)^2 = 1 := Subtype.ext hsB
  rw [heq] at hsq
  have hsz := congrArg e hsq
  change e (p^2) = e 1 at hsz
  rwa [map_pow,map_one,show e p = z from e.apply_symm_apply z] at hsz
