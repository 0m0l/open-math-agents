import OMAStatements.S_mo_508012

open OMA.S_mo_508012
open scoped BigOperators

namespace OMA.P_mo_508012

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n ⊕ Fin n → F
abbrev B {n : ℕ} := symp F n

variable {n : ℕ}

lemma badd (x y z : V n) : B (x+y) z = B x z + B y z := by
  simp only [symp, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma bsmul (a : F) (x y : V n) : B (a • x) y = a * B x y := by
  simp only [symp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma bcomm (x y : V n) : B x y = B y x := by
  simp only [symp, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma baddR (x y z : V n) : B x (y+z) = B x y + B x z := by
  rw [bcomm x, badd, bcomm y, bcomm z]

lemma bsmulR (a : F) (x y : V n) : B x (a • y) = a * B x y := by
  rw [bcomm x, bsmul, bcomm y]

@[simp] lemma bzero (x : V n) : B 0 x = 0 := by simp [symp]
@[simp] lemma bzeroR (x : V n) : B x 0 = 0 := by rw [bcomm, bzero]
@[simp] lemma bself (x : V n) : B x x = 0 := by simp [symp, mul_comm]

lemma bsub (x y z : V n) : B (x-y) z = B x z - B y z := by
  rw [ZModModule.sub_eq_add, badd, ZModModule.sub_eq_add]

def dual (W : Submodule F (V n)) (x : V n) : Module.Dual F W where
  toFun y := B x (y : V n)
  map_add' y z := baddR x (y : V n) (z : V n)
  map_smul' a y := bsmulR a x (y : V n)

def dualW (W : Submodule F (V n)) : W →ₗ[F] Module.Dual F W where
  toFun x := dual W (x : V n)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact badd (x : V n) (y : V n) (z : V n)
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    exact bsmul a (x : V n) (z : V n)

lemma proj_spec (W : SympSub F n) (x : V n) :
    proj F n W.1 x ∈ W.1 ∧ ∀ y ∈ W.1, B (x - proj F n W.1 x) y = 0 := by
  classical
  have hi : Function.Injective (dualW W.1) := by
    intro u v h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply W.2.2 _ (W.1.sub_mem u.2 v.2)
    intro y hy
    change B ((u : V n) - (v : V n)) y = 0
    rw [bsub, sub_eq_zero]
    exact congrArg (fun f : Module.Dual F W.1 => f ⟨y,hy⟩) h
  have hs : Function.Surjective (dualW W.1) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq.symm)).mp hi
  obtain ⟨w,hw⟩ := hs (dual W.1 x)
  have h : ∃ w ∈ W.1, ∀ y ∈ W.1, B (x-w) y = 0 := by
    refine ⟨w,w.2,?_⟩
    intro y hy
    rw [bsub, sub_eq_zero]
    exact (congrArg (fun f : Module.Dual F W.1 => f ⟨y,hy⟩) hw).symm
  rw [proj, dif_pos h]
  exact h.choose_spec

lemma proj_unique (W : SympSub F n) (x w : V n) (hw : w ∈ W.1)
    (h : ∀ y ∈ W.1, B (x-w) y = 0) : proj F n W.1 x = w := by
  have hp := proj_spec W x
  apply sub_eq_zero.mp
  apply W.2.2 _ (W.1.sub_mem hp.1 hw)
  intro y hy
  have h1 := hp.2 y hy
  have h2 := h y hy
  change B (proj F n W.1 x - w) y = 0
  rw [bsub, sub_eq_zero] at h1 h2 ⊢
  exact h1.symm.trans h2

lemma orth_sum (W T U : SympSub F n)
    (h : ∀ x ∈ W.1, ∀ y ∈ T.1, B x y = 0) (hu : U.1 = W.1 ⊔ T.1) (x : V n) :
    proj F n U.1 x = proj F n W.1 x + proj F n T.1 x := by
  have hw := proj_spec W x
  have ht := proj_spec T x
  apply proj_unique
  · rw [hu]; exact Submodule.add_mem_sup hw.1 ht.1
  · intro y hy
    rw [hu, Submodule.mem_sup] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := hy
    have h1 := hw.2 a ha
    have h2 := ht.2 b hb
    rw [bsub, sub_eq_zero] at h1 h2
    rw [bsub, baddR, badd, baddR, baddR, h _ hw.1 _ hb, bcomm (proj F n T.1 x) a,
      h _ ha _ ht.1, ← h1, ← h2]
    simp

lemma form_sum (W T U : SympSub F n)
    (h : ∀ x ∈ W.1, ∀ y ∈ T.1, B x y = 0) (hu : U.1 = W.1 ⊔ T.1) :
    iForm F n U.1 = iForm F n W.1 + iForm F n T.1 := by
  ext x y
  change B (proj F n U.1 x) (proj F n U.1 y) = _
  rw [orth_sum W T U h hu, orth_sum W T U h hu, badd, baddR, baddR,
    h _ (proj_spec W x).1 _ (proj_spec T y).1, bcomm (proj F n T.1 x) (proj F n W.1 y),
    h _ (proj_spec W y).1 _ (proj_spec T x).1]
  simp [iForm]

def q (x : V n) : F := ∑ i, x (Sum.inl i) * x (Sum.inr i)

@[simp] lemma qzero : q (0 : V n) = 0 := by simp [q]

lemma qadd (x y : V n) : q (x+y) = q x + q y + B x y := by
  simp only [q, symp, Pi.add_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def ch (a : F) : ZMod 3 := if a = 0 then 1 else -1

lemma chadd (a b : F) : ch (a+b) = ch a * ch b := by
  fin_cases a <;> fin_cases b <;> decide

@[simp] lemma chzero : ch 0 = 1 := rfl
@[simp] lemma chone : ch 1 = -1 := rfl

lemma chsq (a : F) : ch a * ch a = 1 := by
  fin_cases a <;> decide

noncomputable instance subFintype (W : Submodule F (V n)) : Fintype W := Fintype.ofFinite W

noncomputable def gauss (W : Submodule F (V n)) : ZMod 3 :=
  ∑ x : W, ch (q (x : V n))

lemma gauss_ne (W : SympSub F n) : gauss W.1 ≠ 0 := by
  classical
  have hc (x : W.1) (hx : x ≠ 0) : (∑ y : W.1, ch (B (x : V n) y)) = 0 := by
    have he : ∃ z : W.1, B (x : V n) z ≠ 0 := by
      by_contra! h
      exact hx (Subtype.ext (W.2.2 x x.2 fun y hy => h ⟨y,hy⟩))
    obtain ⟨z,hz⟩ := he
    have hz' : B (x : V n) z = 1 := by
      generalize B (x : V n) z = a at hz ⊢
      fin_cases a <;> first | exact False.elim (hz rfl) | rfl
    have hh := Equiv.sum_comp (Equiv.addRight z) (fun y : W.1 => ch (B (x : V n) y))
    change (∑ y : W.1, ch (B (x : V n) ((y : V n) + z))) = _ at hh
    simp only [baddR, hz', chadd, chone, mul_neg, mul_one, Finset.sum_neg_distrib] at hh
    generalize (∑ y : W.1, ch (B (x : V n) y)) = a at hh ⊢
    have h2 : (2 : ZMod 3) * a = 0 := by linear_combination -hh
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  have hs : gauss W.1 * gauss W.1 = (Fintype.card W.1 : ZMod 3) := by
    rw [gauss, Finset.sum_mul]
    trans ∑ x : W.1, ∑ y : W.1, ch (q (x : V n)) * ch (q (y : V n))
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    trans ∑ x : W.1, ∑ y : W.1, ch (q (x : V n)) * ch (q ((y : V n) + (x : V n)))
    · apply Finset.sum_congr rfl
      intro x _
      exact (Equiv.sum_comp (Equiv.addRight x) (fun y : W.1 => ch (q (x : V n)) * ch (q (y : V n)))).symm
    trans ∑ y : W.1, ch (q (y : V n)) * ∑ x : W.1, ch (B (y : V n) x)
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [qadd, chadd, chadd]
      calc
        _ = (ch (q (x : V n)) * ch (q (x : V n))) * (ch (q (y : V n)) * ch (B (y : V n) x)) := by ring
        _ = _ := by rw [chsq, one_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx
      simp [hc x hx]
    · simp
  intro hz
  rw [hz, zero_mul, Module.card_eq_pow_finrank (K := F), ZMod.card, Nat.cast_pow] at hs
  exact (pow_ne_zero _ (by decide : (2 : ZMod 3) ≠ 0)) hs.symm

lemma gauss_sum (W T U : SympSub F n)
    (h : ∀ x ∈ W.1, ∀ y ∈ T.1, B x y = 0) (hu : U.1 = W.1 ⊔ T.1) :
    gauss U.1 = gauss W.1 * gauss T.1 := by
  classical
  let f : W.1 × T.1 → U.1 := fun p => ⟨p.1 + p.2, hu ▸ Submodule.add_mem_sup p.1.2 p.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he : (a.1 : V n) + a.2 = b.1 + b.2 := congrArg Subtype.val hab
      have he' : (a.1 : V n) - b.1 = b.2 - a.2 := by
        rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
        simpa [add_comm, add_left_comm, add_assoc] using he
      have h0 : (a.1 : V n) - b.1 = 0 := by
        apply W.2.2 _ (W.1.sub_mem a.1.2 b.1.2)
        intro y hy
        change B ((a.1 : V n) - (b.1 : V n)) y = 0
        rw [he']
        rw [bcomm]
        exact h y hy _ (T.1.sub_mem b.2.2 a.2.2)
      have h1 := sub_eq_zero.mp h0
      rw [h1] at he
      exact Prod.ext (Subtype.ext h1) (Subtype.ext (add_left_cancel he))
    · intro u
      have hat : (u : V n) ∈ W.1 ⊔ T.1 := hu ▸ u.2
      rw [Submodule.mem_sup] at hat
      obtain ⟨a,ha,b,hb,hab⟩ := hat
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext hab⟩
  rw [gauss, ← Equiv.sum_comp (Equiv.ofBijective f hf), Fintype.sum_prod_type, gauss, gauss, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change ch (q ((x : V n) + (y : V n))) = _
  rw [qadd, h _ x.2 _ y.2, add_zero, chadd]

def sign (a : ZMod 3) : F := if a = -1 then 1 else 0

lemma sign_mul (a b : ZMod 3) (ha : a ≠ 0) (hb : b ≠ 0) :
    sign (a*b) = sign a + sign b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

noncomputable def inv (n : ℕ) : (SympSub F n →₀ F) →ₗ[F] F :=
  Finsupp.linearCombination F (fun W => sign (gauss W.1))

lemma rel_inv (n : ℕ) : rel F n ≤ LinearMap.ker (inv n) := by
  apply Submodule.span_le.mpr
  rintro c ⟨W,T,U,h,hu,rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, inv, Finsupp.linearCombination_single, one_smul]
  rw [gauss_sum W T U h hu, sign_mul _ _ (gauss_ne W) (gauss_ne T), sub_self]

def planeMap (a b : V n) : (F × F) →ₗ[F] V n where
  toFun p := p.1 • a + p.2 • b
  map_add' p r := by simp [add_smul, add_assoc, add_left_comm, add_comm]
  map_smul' c p := by simp [smul_add, mul_smul]

lemma plane_mem_a (a b : V n) : a ∈ (planeMap a b).range :=
  ⟨(1,0),by simp [planeMap]⟩

lemma plane_mem_b (a b : V n) : b ∈ (planeMap a b).range :=
  ⟨(0,1),by simp [planeMap]⟩

def plane (a b : V n) (h : B a b = 1) : SympSub F n :=
  ⟨(planeMap a b).range, by
    constructor
    · intro he
      have ha := plane_mem_a a b
      rw [he, Submodule.mem_bot] at ha
      simp [ha] at h
    · intro x hx hz
      obtain ⟨p,rfl⟩ := hx
      have ha := hz a (plane_mem_a a b)
      have hb := hz b (plane_mem_b a b)
      change B (p.1 • a + p.2 • b) a = 0 at ha
      change B (p.1 • a + p.2 • b) b = 0 at hb
      rw [badd,bsmul,bsmul,bself,bcomm b a,h] at ha
      rw [badd,bsmul,bsmul,bself,h] at hb
      simp at ha hb
      simp [planeMap,ha,hb]⟩

lemma plane_proj (a b : V n) (h : B a b = 1) (x : V n) :
    proj F n (plane a b h).1 x = B x b • a + B x a • b := by
  apply proj_unique
  · exact ⟨(B x b,B x a),rfl⟩
  · intro y hy
    obtain ⟨p,rfl⟩ := hy
    change B (x - (B x b • a + B x a • b)) (p.1 • a + p.2 • b) = 0
    simp [bsub,badd,baddR,bsmul,bsmulR,bcomm b a,h]

lemma plane_form (a b : V n) (h : B a b = 1) (x y : V n) :
    iForm F n (plane a b h).1 x y = B x b * B y a + B x a * B y b := by
  simp [iForm, plane_proj, badd,baddR,bsmul,bsmulR,bcomm b a,h]
  ring

lemma sumF (g : F → ZMod 3) : (∑ x : F, g x) = g 0 + g 1 := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv, Fin.sum_univ_two]
  rfl

lemma plane_gauss (a b : V n) (h : B a b = 1) :
    gauss (plane a b h).1 = 1 + ch (q a) + ch (q b) + ch (q a + q b + 1) := by
  classical
  let f : F × F → (plane a b h).1 := fun p => ⟨planeMap a b p,⟨p,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p r hr
      have he : p.1 • a + p.2 • b = r.1 • a + r.2 • b := congrArg Subtype.val hr
      have h1 := congrArg (fun z => B z a) he
      have h2 := congrArg (fun z => B z b) he
      simp [badd,bsmul,bcomm b a,h] at h1 h2
      exact Prod.ext h2 h1
    · rintro ⟨x,p,rfl⟩
      exact ⟨p,rfl⟩
  rw [gauss, ← Equiv.sum_comp (Equiv.ofBijective f hf), Fintype.sum_prod_type]
  simp only [sumF, f, Equiv.ofBijective_apply, planeMap, LinearMap.coe_mk,
    AddHom.coe_mk, zero_smul, one_smul, zero_add, add_zero, qzero,chzero,qadd,h,bzero,bzeroR]
  ring

def e (i : Fin n) : V n := fun j => if j = Sum.inl i then 1 else 0
def f (i : Fin n) : V n := fun j => if j = Sum.inr i then 1 else 0

lemma bee (i j : Fin n) : B (e i) (e j) = 0 := by simp [symp,e]
lemma bff (i j : Fin n) : B (f i) (f j) = 0 := by simp [symp,f]
lemma bef (i j : Fin n) : B (e i) (f j) = if i=j then 1 else 0 := by
  classical
  simp [symp,e,f,Finset.sum_ite,eq_comm]
lemma qe (i : Fin n) : q (e i) = 0 := by simp [q,e]
lemma qf (i : Fin n) : q (f i) = 0 := by simp [q,f]

end OMA.P_mo_508012

open OMA.P_mo_508012

theorem OMA.solution : type_of% @OMA.S_mo_508012.main := by
  classical
  intro n hn
  constructor
  · apply Submodule.span_le.mpr
    rintro c ⟨W,T,U,h,hu,rfl⟩
    simp [phiFree, form_sum W T U h hu]
  · let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
    let a := e i + f i
    let b := e i
    let u := e j
    let v := f j
    have hab : B a b = 1 := by simp [a,b,badd,bee,bcomm (f i) (e i),bef]
    have hau : B a u = 0 := by simp [a,u,badd,bee,bcomm (f i) (e j),bef,hij,Ne.symm hij]
    have hav : B a v = 0 := by simp [a,v,badd,bff,bef,hij]
    let P := plane a b hab
    let Q := plane a (b+u) (by rw [baddR,hab,hau,add_zero])
    let R := plane a (b+v) (by rw [baddR,hab,hav,add_zero])
    let T := plane a (b+u+v) (by rw [baddR,baddR,hab,hau,hav,add_zero,add_zero])
    let c : SympSub F n →₀ F := Finsupp.single P 1 + Finsupp.single Q 1 + Finsupp.single R 1 + Finsupp.single T 1
    refine ⟨c,?_,?_⟩
    · ext x y
      simp only [c, map_add, phiFree, Finsupp.linearCombination_single, one_smul, Pi.add_apply,
        Pi.zero_apply, P,Q,R,T,plane_form,baddR]
      ring_nf
      simp [show (4 : F) = 0 by decide, show (2 : F) = 0 by decide]
    · intro hz
      have hc : c ∈ rel F n := (Submodule.Quotient.mk_eq_zero _).mp hz
      have hh := rel_inv n hc
      change inv n c = 0 at hh
      have hqa : q a = 1 := by simp [a,qadd,qe,qf,bef]
      have hqb : q b = 0 := qe i
      have hqu : q u = 0 := qe j
      have hqv : q v = 0 := qf j
      have hbu : B b u = 0 := bee i j
      have hbv : B b v = 0 := by simp [b,v,bef,hij]
      have huv : B u v = 1 := by simp [u,v,bef]
      simp only [c,map_add, inv, Finsupp.linearCombination_single, one_smul,P,Q,R,T,
        plane_gauss,qadd,badd,hqa,hqb,hqu,hqv,hbu,hbv,huv] at hh
      revert hh
      decide
