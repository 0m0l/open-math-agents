import OMAStatements.S_mo_132502
import Mathlib

-- Problem: mo-132502
-- Upstream: https://mathoverflow.net/questions/132502
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_132502
open OMA.S_mo_132502
noncomputable scoped instance fld (K : BaseField) : Field K.carrier := by
  classical
  letI : Add K.carrier := ⟨K.add⟩
  letI : Mul K.carrier := ⟨K.mul⟩
  letI : Neg K.carrier := ⟨K.neg⟩
  letI : Zero K.carrier := ⟨K.zero⟩
  letI : One K.carrier := ⟨K.one⟩
  letI : Inv K.carrier := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
  exact Field.ofMinimalAxioms _ K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul (fun x h => by
      change K.mul x (if x = K.zero then K.zero else K.inv x) = K.one
      rw [if_neg (show x ≠ K.zero from h), K.mul_inv_cancel x h])
    (if_pos rfl) K.left_distrib ⟨_, _, K.zero_ne_one⟩

variable {K : BaseField} {X : Type} {B C : X → K.carrier}
theorem normOps (K : BaseField) :
    K.zero = 0 ∧ K.one = 1 ∧ K.mul = (· * ·) ∧ K.add = (· + ·) ∧
    K.neg = (- ·) ∧ sub K = (· - ·) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem transfer {p q : HomPair K} (h : ProjEq K p q) {a b : K.carrier}
    (e : p.s0 * a = p.s1 * b) : q.s0 * a = q.s1 * b := by
  change p.s0 * q.s1 = p.s1 * q.s0 at h
  rcases p.nonzero with hp|hp
  · apply mul_left_cancel₀ (show p.s0 ≠ 0 from hp)
    linear_combination q.s0 * e - b * h
  · apply mul_left_cancel₀ (show p.s1 ≠ 0 from hp)
    linear_combination q.s1 * e - a * h

abbrev mk (p : HomPair K) : Proj1 K := Quot.mk _ p

theorem rel {p : HomPair K} {a b : K.carrier} :
    projRel K (mk p) a b ↔ p.s0 * a = p.s1 * b := by
  let F : Proj1 K → Prop := Quot.lift (fun q : HomPair K => q.s0 * a = q.s1 * b)
    (fun q r h => propext ⟨transfer h, transfer (p := r) (q := q) (by
      change q.s0 * r.s1 = q.s1 * r.s0 at h
      change r.s0 * q.s1 = r.s1 * q.s0
      rw [mul_comm, ← h, mul_comm])⟩)
  constructor
  · rintro ⟨q,h,e⟩
    change F (mk p)
    rw [← h]
    exact e
  · exact fun h => ⟨p,rfl,h⟩

theorem unique {r s : Proj1 K} {a b : K.carrier}
    (h : a ≠ 0 ∨ b ≠ 0) (u : projRel K r a b) (v : projRel K s a b) : r = s := by
  let p : HomPair K := ⟨b,a,h.symm⟩
  obtain ⟨q,rfl,e⟩ := u
  obtain ⟨z,rfl,f⟩ := v
  exact (Quot.sound (r := ProjEq K) (b := p) e).trans (Quot.sound (r := ProjEq K) (b := p) f).symm

theorem bij {A D : Type} (f : A → D) (h : ∀ d, ∃! a, f a = d) : IsBijection A D := by
  choose g hg using fun d => (h d).exists
  exact ⟨f,g,fun a => (h _).unique (hg _) rfl,hg⟩

theorem rev {A D : Type} (f : D → A) (h : ∀ d, ∃! a, f a = d) : IsBijection A D := by
  obtain ⟨g,i,l,r⟩ := bij f h
  exact ⟨i,g,r,l⟩

theorem te {q z : TotalPt K B C} (a : q.base = z.base) (b : q.t = z.t)
    (c : q.w = z.w) : q = z := by cases q; cases z; congr

theorem se {q z : SmallResPt K B C} (a : q.pt = z.pt) (b : q.proj = z.proj) :
    q = z := by cases q; cases z; congr

theorem fe {q z : FlopResPt K B C} (a : q.pt = z.pt) (b : q.proj = z.proj) :
    q = z := by cases q; cases z; congr

theorem be {q z : BlowUpPt K B C} (a : q.base = z.base) (b : q.proj = z.proj) :
    q = z := by cases q; cases z; congr

theorem factor (w t b c : K.carrier) :
    w*w = t*b - c*c ↔ (w + K.im*c)*(w - K.im*c) = t*b := by
  have h : K.im*K.im = -1 := K.im_sq
  have e : (w + K.im*c)*(w - K.im*c) = w*w + c*c := by
    linear_combination -c^2 * h
  rw [e, eq_sub_iff_add_eq]

theorem cov (q : TotalPt K B C) :
    (q.w + K.im*C q.base)*(q.w - K.im*C q.base) = q.t*B q.base :=
  (factor ..).mp q.eq_cover

theorem nz (K : BaseField) : (1+1 : K.carrier)*K.im ≠ 0 := by
  apply mul_ne_zero K.two_ne_zero
  intro h
  have e : K.im*K.im = -1 := K.im_sq
  simp [h] at e

theorem both {w c : K.carrier} (a : w + K.im*c = 0) (b : w - K.im*c = 0) : c = 0 := by
  apply (mul_eq_zero.mp (show (1+1)*K.im*c = 0 by linear_combination a - b)).resolve_left (nz K)

noncomputable def mult (d : K.carrier) (hd : d ≠ 0) (p : HomPair K) : HomPair K :=
  ⟨p.s0,p.s1*d,p.nonzero.imp_right (fun h => mul_ne_zero h hd)⟩

noncomputable def scale (d : K.carrier) (hd : d ≠ 0) : Proj1 K → Proj1 K :=
  Quot.lift (fun p => mk (mult d hd p)) (by
    intro p q h
    apply Quot.sound
    change p.s0*q.s1 = p.s1*q.s0 at h
    change p.s0*(q.s1*d) = p.s1*d*q.s0
    linear_combination d*h)

theorem scaleRel (d : K.carrier) (hd : d ≠ 0) (r : Proj1 K) (a b : K.carrier) :
    projRel K (scale d hd r) a b ↔ projRel K r a (d*b) := by
  induction r using Quot.ind with
  | _ p =>
    change projRel K (mk (mult d hd p)) a b ↔ projRel K (mk p) a _
    rw [rel,rel]
    exact (congrArg (p.s0*a = ·) (mul_assoc p.s1 d b)).to_iff

theorem undo (d : K.carrier) (hd : d ≠ 0) (r : Proj1 K) :
    scale d⁻¹ (inv_ne_zero hd) (scale d hd r) = r := by
  induction r using Quot.ind with
  | _ p =>
    apply Quot.sound
    change p.s0*p.s1 = p.s1*d*d⁻¹*p.s0
    rw [mul_assoc p.s1, mul_inv_cancel₀ hd,mul_one,mul_comm]

theorem onto (d : K.carrier) (hd : d ≠ 0) (r : Proj1 K) :
    scale d hd (scale d⁻¹ (inv_ne_zero hd) r) = r := by
  simpa using undo d⁻¹ (inv_ne_zero hd) r

abbrev localPt (K : BaseField) := SmallResPt K (Prod.fst : K.carrier × K.carrier → _) Prod.snd

abbrev chart0 (K : BaseField) := {r : localPt K //
  ∃ p : HomPair K, mk p = r.proj ∧ p.s0 ≠ K.zero}

noncomputable def param0 (a : K.carrier × K.carrier × K.carrier) : chart0 K := by
  let z := a.1
  let y := a.2.1
  let t := a.2.2
  let w := z*t - K.im*y
  let p : HomPair K := ⟨1,z,Or.inl one_ne_zero⟩
  refine ⟨⟨⟨(z*(w - K.im*y),y),t,w,?_⟩,mk p,?_,?_⟩,p,rfl,one_ne_zero⟩
  · apply (factor ..).mpr
    dsimp [w]
    ring
  · rw [rel]
    simp only [normOps]
    dsimp [p,w]
    ring
  · rw [rel]
    simp only [normOps]
    dsimp [p,w]
    ring

theorem chartBij0 (K : BaseField) :
    IsBijection (chart0 K) (K.carrier × K.carrier × K.carrier) := by
  apply rev param0
  rintro ⟨r,p,h,hp⟩
  let z := p.s1 / p.s0
  let q : HomPair K := ⟨1,z,Or.inl one_ne_zero⟩
  have eq : mk q = r.proj := by
    refine Eq.trans (Quot.sound (r := ProjEq K) (a := q) (b := p) ?_) h
    change 1*p.s1 = z*p.s0
    rw [one_mul,show z*p.s0 = p.s1 from div_mul_cancel₀ _ hp]
  have e := r.rel1
  have f := r.rel2
  rw [← eq,rel] at e f
  simp only [normOps,q,one_mul] at e f
  refine ⟨(z,r.pt.base.2,r.pt.t),?_,?_⟩
  · apply Subtype.ext
    apply se _ eq
    have hw : z*r.pt.t - K.im*r.pt.base.2 = r.pt.w := by
      linear_combination -e
    apply te
    · refine Prod.ext ?_ rfl
      change z*(_ - K.im*r.pt.base.2) = r.pt.base.1
      rw [hw,← f]
    · rfl
    · exact hw
  · rintro ⟨a,b,c⟩ ha
    have he := congrArg (fun s : chart0 K => s.val.proj) ha
    have hz : projRel K (mk q) a 1 := by
      rw [eq,← he]
      exact ⟨⟨1,a,Or.inl one_ne_zero⟩,rfl,(one_mul a).trans (mul_one a).symm⟩
    rw [rel] at hz
    simp only [q,one_mul,mul_one] at hz
    exact Prod.ext hz (Prod.ext
      (congrArg (fun s : chart0 K => s.val.pt.base.2) ha)
      (congrArg (fun s : chart0 K => s.val.pt.t) ha))

abbrev chart1 (K : BaseField) := {r : localPt K //
  ∃ p : HomPair K, mk p = r.proj ∧ p.s1 ≠ K.zero}

noncomputable def param1 (a : K.carrier × K.carrier × K.carrier) : chart1 K := by
  let z := a.1
  let y := a.2.1
  let x := a.2.2
  let w := z*x + K.im*y
  let p : HomPair K := ⟨z,1,Or.inr one_ne_zero⟩
  refine ⟨⟨⟨(x,y),z*(w + K.im*y),w,?_⟩,mk p,?_,?_⟩,p,rfl,one_ne_zero⟩
  · apply (factor ..).mpr
    dsimp [w]
    ring
  · rw [rel]
    simp only [normOps]
    dsimp [p,w]
    ring
  · rw [rel]
    simp only [normOps]
    dsimp [p,w]
    ring

theorem chartBij1 (K : BaseField) :
    IsBijection (chart1 K) (K.carrier × K.carrier × K.carrier) := by
  apply rev param1
  rintro ⟨r,p,h,hp⟩
  let z := p.s0 / p.s1
  let q : HomPair K := ⟨z,1,Or.inr one_ne_zero⟩
  have eq : mk q = r.proj := by
    refine Eq.trans (Quot.sound (r := ProjEq K) (a := q) (b := p) ?_) h
    change z*p.s1 = 1*p.s0
    rw [one_mul,show z*p.s1 = p.s0 from div_mul_cancel₀ _ hp]
  have e := r.rel1
  have f := r.rel2
  rw [← eq,rel] at e f
  simp only [normOps,q,one_mul] at e f
  refine ⟨(z,r.pt.base.2,r.pt.base.1),?_,?_⟩
  · apply Subtype.ext
    apply se _ eq
    have hw : z*r.pt.base.1 + K.im*r.pt.base.2 = r.pt.w := by
      linear_combination f
    apply te
    · rfl
    · change z*(_ + K.im*r.pt.base.2) = r.pt.t
      rw [hw,← e]
    · exact hw
  · rintro ⟨a,b,c⟩ ha
    have he := congrArg (fun s : chart1 K => s.val.proj) ha
    have hz : projRel K (mk q) 1 a := by
      rw [eq,← he]
      exact ⟨⟨a,1,Or.inr one_ne_zero⟩,rfl,(mul_one a).trans (one_mul a).symm⟩
    rw [rel] at hz
    simp only [q,one_mul,mul_one] at hz
    exact Prod.ext hz.symm (Prod.ext
      (congrArg (fun s : chart1 K => s.val.pt.base.2) ha)
      (congrArg (fun s : chart1 K => s.val.pt.base.1) ha))

theorem liftPt (q : TotalPt K B C)
    (h : q.t ≠ 0 ∨ B q.base ≠ 0 ∨ C q.base ≠ 0) :
    ∃ r : SmallResPt K B C, r.pt = q ∧ ∀ s : SmallResPt K B C, s.pt = q → s = r := by
  by_cases a : q.w + K.im*C q.base ≠ 0 ∨ q.t ≠ 0
  · let p : HomPair K := ⟨q.t,q.w + K.im*C q.base,a.symm⟩
    have e : projRel K (mk p) (q.w + K.im*C q.base) q.t := rel.mpr (mul_comm ..)
    refine ⟨⟨q,mk p,e,rel.mpr (cov q).symm⟩,rfl,?_⟩
    rintro ⟨s,r,u,_⟩ hs
    change s = q at hs
    subst s
    exact se rfl (unique a u e)
  · push Not at a
    have b : B q.base ≠ 0 ∨ q.w - K.im*C q.base ≠ 0 := by
      by_contra! hb
      exact h.elim (· a.2) (fun d => d.elim (· hb.1) (· (both a.1 hb.2)))
    let p : HomPair K := ⟨q.w - K.im*C q.base,B q.base,b.symm⟩
    have e : projRel K (mk p) (B q.base) (q.w - K.im*C q.base) := rel.mpr (mul_comm ..)
    refine ⟨⟨q,mk p,rel.mpr ?_,e⟩,rfl,?_⟩
    · simp [normOps,a.1,a.2]
    · rintro ⟨s,r,_,u⟩ hs
      change s = q at hs
      subst s
      exact se rfl (unique b u e)

theorem trivialRel (r : Proj1 K) : projRel K r 0 0 := by
  induction r using Quot.ind with
  | _ p => exact ⟨p,rfl,(mul_zero _).trans (mul_zero _).symm⟩

noncomputable abbrev infP (K : BaseField) : HomPair K := ⟨0,1,Or.inr one_ne_zero⟩
theorem infRel (K : BaseField) : projRel K (mk (infP K)) 1 0 :=
  rel.mpr (by simp)

theorem infZero {r : Proj1 K} {a b : K.carrier} (h : projRel K r 1 0)
    (e : projRel K r a b) : b = 0 := by
  rw [unique (Or.inl one_ne_zero) h (infRel K),rel] at e
  simpa [infP] using e.symm

theorem splitRel {r : Proj1 K} {a : K.carrier} (h : projRel K r a 0) :
    projRel K r 1 0 ∨ a = 0 := by
  obtain ⟨p,rfl,e⟩ := h
  change p.s0*a = p.s1*0 at e
  rw [mul_zero,mul_eq_zero] at e
  exact e.imp_left fun hp => ⟨p,rfl,by simp [normOps,hp]⟩

end OMA.Aux_mo_132502
open OMA.S_mo_132502 OMA.Aux_mo_132502

theorem OMA.solution : type_of% @OMA.S_mo_132502.main := by
  intro K
  refine ⟨?_,⟨?_,chartBij0 K,chartBij1 K⟩,?_⟩
  · intro x y t w
    simp only [normOps,neg_eq_zero,mul_eq_zero,show (1+1 : K.carrier) ≠ 0 from K.two_ne_zero]
    tauto
  · intro r
    obtain ⟨p,h⟩ := Quot.exists_rep r.proj
    exact p.nonzero.imp (fun a => ⟨p,h,a⟩) (fun a => ⟨p,h,a⟩)
  intro X B C
  simp only [normOps]
  refine ⟨⟨?_,?_,?_,?_⟩,⟨liftPt,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · intro q h
    exact mul_eq_zero.mp ((cov q).trans (by rw [h,zero_mul]))
  · apply bij (fun q => q.val.base)
    intro x
    refine ⟨⟨⟨x,0,-(K.im*C x),(factor ..).mpr (by simp)⟩,rfl,by simp⟩,rfl,?_⟩
    rintro ⟨q,t,e⟩ rfl
    exact Subtype.ext (te rfl t (eq_neg_of_add_eq_zero_left e))
  · apply bij (fun q => q.val.base)
    intro x
    refine ⟨⟨⟨x,0,(K.im*C x),(factor ..).mpr (by simp)⟩,rfl,by simp⟩,rfl,?_⟩
    rintro ⟨q,t,e⟩ rfl
    exact Subtype.ext (te rfl t (sub_eq_zero.mp e))
  · apply bij (fun q => ⟨q.val.base,both q.property.2.1 q.property.2.2⟩)
    rintro ⟨x,h⟩
    refine ⟨⟨⟨x,0,0,(factor ..).mpr (by simp [h])⟩,rfl,?_,?_⟩,rfl,?_⟩
    · simp only [h,mul_zero,add_zero]
    · simp only [h,mul_zero,sub_zero]
    · rintro ⟨q,t,e,_⟩ a
      have g : q.base = x := congrArg Subtype.val a
      exact Subtype.ext (te g t (by simpa [g,h] using e))
  · intro q t b c
    have w := cov q
    simp [t,c] at w
    apply bij (fun r => r.val.proj)
    intro p
    refine ⟨⟨⟨q,p,?_,?_⟩,rfl⟩,rfl,fun r h => Subtype.ext (se r.property h)⟩
    · simpa [normOps,w,c,t] using trivialRel p
    · simpa [normOps,w,c,b] using trivialRel p
  · intro r t
    have e := r.rel1
    rw [t] at e
    exact splitRel e
  · apply bij (fun r => r.val.pt.base)
    intro x
    refine ⟨⟨⟨⟨x,0,(K.im*C x),(factor ..).mpr (by simp)⟩,mk (infP K),
      rel.mpr ?_,rel.mpr ?_⟩,rfl,infRel K⟩,rfl,?_⟩
    · simp [normOps]
    · simp [normOps]
    · rintro ⟨r,t,e⟩ rfl
      have hw := infZero e r.rel2
      simp only [normOps] at hw
      exact Subtype.ext (se (te rfl t (sub_eq_zero.mp hw)) (unique (Or.inl one_ne_zero) e (infRel K)))
  · let d := -((1+1)*K.im)
    have hd : d ≠ 0 := neg_ne_zero.mpr (nz K)
    have ar (c : K.carrier) : d*c = -(K.im*c) - K.im*c := by unfold d; ring
    refine bij (fun r => ⟨r.val.pt.base,scale d hd r.val.proj,?_⟩) ?_
    · apply (scaleRel ..).mpr
      rw [ar,← eq_neg_of_add_eq_zero_left r.property.2]
      exact r.val.rel2
    · rintro ⟨x,p,h⟩
      let q := scale d⁻¹ (inv_ne_zero hd) p
      have hq : scale d hd q = p := onto d hd p
      refine ⟨⟨⟨⟨x,0,-(K.im*C x),(factor ..).mpr (by simp)⟩,q,?_,?_⟩,rfl,?_⟩,
        be rfl hq,?_⟩
      · simpa [normOps] using trivialRel q
      · change projRel K q (B x) (-(K.im*C x) - K.im*C x)
        rw [← ar,← scaleRel d hd,hq]
        exact h
      · simp
      · rintro ⟨r,t,e⟩ a
        have g : r.pt.base = x := congrArg (fun z : BlowUpPt K B C => z.base) a
        have j : scale d hd r.proj = p := congrArg (fun z : BlowUpPt K B C => z.proj) a
        apply Subtype.ext
        apply se
        · exact te g t (by simpa only [g] using eq_neg_of_add_eq_zero_left e)
        · exact (undo d hd r.proj).symm.trans (congrArg (scale d⁻¹ (inv_ne_zero hd)) j)
  · refine bij (fun r => ⟨r.val.pt.base,both r.property.2.2 (infZero r.property.2.1 r.val.rel2)⟩) ?_
    rintro ⟨x,h⟩
    refine ⟨⟨⟨⟨x,0,0,(factor ..).mpr (by simp [h])⟩,mk (infP K),
      rel.mpr ?_,rel.mpr ?_⟩,rfl,infRel K,?_⟩,rfl,?_⟩
    · simp [normOps]
    · simp [normOps,h]
    · simp [h]
    · rintro ⟨r,t,e,u⟩ a
      have g : r.pt.base = x := congrArg Subtype.val a
      exact Subtype.ext (se (te g t (by simpa [g,h] using u))
        (unique (Or.inl one_ne_zero) e (infRel K)))
  · intro r t
    have e := r.rel1
    rw [t] at e
    exact splitRel e
  · apply bij (fun r => r.val.pt.base)
    intro x
    refine ⟨⟨⟨⟨x,0,-(K.im*C x),(factor ..).mpr (by simp)⟩,mk (infP K),
      rel.mpr ?_,rel.mpr ?_⟩,rfl,infRel K⟩,rfl,?_⟩
    · simp [normOps]
    · simp [normOps]
    · rintro ⟨r,t,e⟩ rfl
      have hw := infZero e r.rel2
      simp only [normOps] at hw
      exact Subtype.ext (fe (te rfl t (eq_neg_of_add_eq_zero_left hw)) (unique (Or.inl one_ne_zero) e (infRel K)))
  · let d := ((1+1)*K.im)
    have hd : d ≠ 0 := nz K
    have ar (c : K.carrier) : d*c = (K.im*c) + K.im*c := by unfold d; ring
    refine bij (fun r => ⟨r.val.pt.base,scale d hd r.val.proj,?_⟩) ?_
    · apply (scaleRel ..).mpr
      rw [ar]
      nth_rw 1 [← sub_eq_zero.mp r.property.2]
      exact r.val.rel2
    · rintro ⟨x,p,h⟩
      let q := scale d⁻¹ (inv_ne_zero hd) p
      have hq : scale d hd q = p := onto d hd p
      refine ⟨⟨⟨⟨x,0,(K.im*C x),(factor ..).mpr (by simp)⟩,q,?_,?_⟩,rfl,?_⟩,
        be rfl hq,?_⟩
      · simpa [normOps] using trivialRel q
      · change projRel K q (B x) ((K.im*C x) + K.im*C x)
        rw [← ar,← scaleRel d hd,hq]
        exact h
      · simp
      · rintro ⟨r,t,e⟩ a
        have g : r.pt.base = x := congrArg (fun z : BlowUpPt K B C => z.base) a
        have j : scale d hd r.proj = p := congrArg (fun z : BlowUpPt K B C => z.proj) a
        apply Subtype.ext
        apply fe
        · exact te g t (by simpa only [g] using sub_eq_zero.mp e)
        · exact (undo d hd r.proj).symm.trans (congrArg (scale d⁻¹ (inv_ne_zero hd)) j)
  · refine bij (fun r => ⟨r.val.pt.base,both (infZero r.property.2.1 r.val.rel2) r.property.2.2⟩) ?_
    rintro ⟨x,h⟩
    refine ⟨⟨⟨⟨x,0,0,(factor ..).mpr (by simp [h])⟩,mk (infP K),
      rel.mpr ?_,rel.mpr ?_⟩,rfl,infRel K,?_⟩,rfl,?_⟩
    · simp [normOps]
    · simp [normOps,h]
    · simp [h]
    · rintro ⟨r,t,e,u⟩ a
      have g : r.pt.base = x := congrArg Subtype.val a
      exact Subtype.ext (fe (te g t (by simpa [g,h] using u))
        (unique (Or.inl one_ne_zero) e (infRel K)))
