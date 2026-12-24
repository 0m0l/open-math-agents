import OMAStatements.S_mo_386486
import Mathlib
namespace OMA_H_C
open OMA.S_mo_386486
variable {G : Type} [Group G]
lemma eqv (a b : CentExt2 G) (f : @MonoidHom a.E b.E a.grp.toMulOne b.grp.toMulOne)
    (i : ∀ z, f (a.ι z) = b.ι z) (p : ∀ x, b.π (f x) = a.π x) : ExtEquiv a b := by
  letI := a.grp
  letI := b.grp
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩, i, p⟩
  · intro x y h
    obtain ⟨z,hz⟩ := (a.exact (x / y)).mp (by rw [map_div, ← p, ← p, h, div_self'])
    have t := i z
    rw [hz,map_div,h,div_self',← map_one b.ι] at t
    rw [b.ι_inj t.symm,map_one] at hz
    exact div_eq_one.mp hz.symm
  · intro y
    obtain ⟨x,hx⟩ := a.π_surj (b.π y)
    obtain ⟨z,hz⟩ := (b.exact (y / f x)).mp (by rw [map_div,p,hx,div_self'])
    exact ⟨a.ι z * x, by rw [map_mul,i,hz,div_mul_cancel]⟩

lemma uniq {H : Type} [Group H] (a : CentExt2 H) (h : commutator G = ⊤)
    (s t : @MonoidHom G a.E _ a.grp.toMulOne) (p : ∀ x, a.π (s x) = a.π (t x)) : s = t := by
  letI := a.grp
  choose d hd using fun x => (a.exact (s x / t x)).mp (by rw [map_div,p,div_self'])
  let m : G →* mu2 := ⟨⟨d, a.ι_inj (by simp [hd])⟩, fun x y => a.ι_inj (by
    change a.ι (d (x*y)) = a.ι (d x * d y)
    rw [map_mul,hd,map_mul,map_mul,div_eq_iff_eq_mul,mul_assoc,← mul_assoc (a.ι (d y)),a.central (d y) (t x),mul_assoc,← mul_assoc]
    rw [show a.ι (d x) * t x = s x by rw [hd,div_mul_cancel], show a.ι (d y) * t y = s y by rw [hd,div_mul_cancel]]
    )⟩
  ext x
  have u := Abelianization.commutator_subset_ker m (show x ∈ commutator G by rw [h]; trivial)
  change d x = 1 at u
  exact div_eq_one.mp (by rw [← hd,u,map_one])

lemma bij (h : IsMu2SC (commutator G)) : Function.Bijective (pullExtQ (Abelianization.of : G →* Abelianization G)) := by
  let q : G →* Abelianization G := Abelianization.of
  have qs : Function.Surjective q := QuotientGroup.mk_surjective
  have k (x : G) : q x = 1 ↔ x ∈ commutator G := by
    change x ∈ q.ker ↔ _
    rw [show q.ker = commutator G from Abelianization.ker_of G]
  constructor
  · intro A B
    induction A using Quotient.inductionOn with
    | _ a =>
      induction B using Quotient.inductionOn with
      | _ b =>
        intro H
        obtain ⟨f,i,p⟩ : ExtEquiv (pullExt q a) (pullExt q b) := Quotient.exact H
        letI := a.grp
        letI := b.grp
        letI := (pullExt q a).grp
        letI := (pullExt q b).grp
        let r : (pullExt q a).E →* a.E := ⟨⟨fun x => x.1.1,rfl⟩,fun _ _ => rfl⟩
        let v : (pullExt q a).E →* b.E := ⟨⟨fun x => (f x).1.1, by rw [map_one]; rfl⟩,fun x y => by dsimp only; rw [map_mul]; rfl⟩
        have pv (x) : b.π (v x) = a.π (r x) := (f x).2.trans ((congrArg q (p x)).trans x.2.symm)
        let s : commutator G →* (pullExt q a).E :=
          ⟨⟨fun x => ⟨(1,x.val), (map_one a.π).trans ((k _).mpr x.property).symm⟩,by apply Subtype.ext; simp; rfl⟩,
            fun x y => by apply Subtype.ext; exact Prod.ext (one_mul _).symm rfl⟩
        have u : v.comp s = 1 := uniq b (G := commutator G) h.1 _ _ (fun x => (pv (s x)).trans ((map_one a.π).trans (map_one b.π).symm))
        have w : r.ker ≤ v.ker := by
          intro x hx
          change x.1.1 = 1 at hx
          let y : commutator G := ⟨x.1.2,(k _).mp (by rw [← x.2,hx,map_one])⟩
          have e : s y = x := Subtype.ext (Prod.ext hx.symm rfl)
          change v x = 1
          rw [← e]
          exact DFunLike.congr_fun u y
        have rs : Function.Surjective r := by
          intro x
          obtain ⟨g,hg⟩ := qs (a.π x)
          exact ⟨⟨(x,g),hg.symm⟩,rfl⟩
        let l := QuotientGroup.liftEquiv r.ker rs rfl
        let m := (QuotientGroup.lift r.ker v w).comp l.symm.toMonoidHom
        have mv (x) : m (r x) = v x := by
          change QuotientGroup.lift r.ker v w (l.symm (l (QuotientGroup.mk x))) = _
          rw [MulEquiv.symm_apply_apply]
          rfl
        apply Quotient.sound
        apply eqv a b m
        · intro z
          exact (mv ((pullExt q a).ι z)).trans (congrArg (fun x : (pullExt q b).E => x.1.1) (i z))
        · intro x
          obtain ⟨y,rfl⟩ := rs x
          rw [mv,pv]
  · intro A
    induction A using Quotient.inductionOn with
    | _ a =>
      letI := a.grp
      let C := commutator G
      obtain ⟨t,pt⟩ := h.2 (pullExt C.subtype a)
      letI := (pullExt C.subtype a).grp
      let s : C →* a.E := ⟨⟨fun x => (t x).1.1,by rw [map_one]; rfl⟩, fun x y => by dsimp only; rw [map_mul]; rfl⟩
      have ps (x : C) : a.π (s x) = x.val := (t x).2.trans (congrArg Subtype.val (pt x))
      let N := s.range
      have hn : N.Normal := by
        constructor
        rintro _ ⟨x,rfl⟩ g
        let c : C →* C := ⟨⟨fun y => ⟨a.π g * y.val * (a.π g)⁻¹, (k _).mp (by rw [map_mul,map_mul,map_inv,(k _).mpr y.property]; simp)⟩,by apply Subtype.ext; simp⟩,
          fun y z => by apply Subtype.ext; change _ * (y.val*z.val) * _ = (_ * y.val * _) * (_ * z.val * _); group⟩
        let d : C →* a.E := ⟨⟨fun y => g * s y * g⁻¹,by simp⟩,fun y z => by dsimp only; rw [map_mul]; group⟩
        have e : s.comp c = d := uniq a (G := C) h.1 _ _ (fun y => by
          change a.π (s (c y)) = a.π (g * s y * g⁻¹)
          rw [ps,map_mul,map_mul,map_inv,ps]; rfl)
        exact ⟨c x,DFunLike.congr_fun e x⟩
      letI := hn
      let r := QuotientGroup.mk' N
      let b := QuotientGroup.lift N (q.comp a.π) (by
        rintro _ ⟨x,rfl⟩
        change q (a.π (s x)) = 1
        rw [ps]; exact (k _).mpr x.property)
      have pb (x) : b (r x) = q (a.π x) := rfl
      let e : CentExt2 (Abelianization G) :=
        { E := a.E ⧸ N
          grp := inferInstance
          ι := r.comp a.ι
          π := b
          ι_inj := by
            intro x y he
            change r (a.ι x) = r (a.ι y) at he
            have mem : a.ι x / a.ι y ∈ N := (QuotientGroup.eq_one_iff _).mp (show r _ = 1 by rw [map_div,he,div_self'])
            obtain ⟨z,hz⟩ := mem
            have z1 : z = 1 := Subtype.ext (by rw [← ps,hz,map_div,(a.exact _).mpr ⟨x,rfl⟩,(a.exact _).mpr ⟨y,rfl⟩,div_self']; rfl)
            rw [z1,map_one] at hz
            exact a.ι_inj (div_eq_one.mp hz.symm)
          π_surj := by
            intro x
            obtain ⟨g,rfl⟩ := qs x
            obtain ⟨y,hy⟩ := a.π_surj g
            exact ⟨r y, by rw [pb,hy]⟩
          exact := by
            intro x
            obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
            change b (r y) = 1 ↔ ∃ z, r (a.ι z) = r y
            rw [pb]
            constructor
            · intro hy
              let z : C := ⟨a.π y,(k _).mp hy⟩
              obtain ⟨w,hw⟩ := (a.exact (y / s z)).mp (by rw [map_div,ps]; exact div_self' _)
              exact ⟨w,by rw [hw,map_div,show r (s z) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩,div_one]⟩
            · rintro ⟨w,hw⟩
              rw [← pb,← hw,pb,(a.exact _).mpr ⟨w,rfl⟩,map_one]
          central := by
            intro z x
            obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
            change r (a.ι z) * r y = r y * r (a.ι z)
            rw [← map_mul,← map_mul,a.central] }
      refine ⟨Quotient.mk _ e, Quotient.sound ?_⟩
      apply (extSetoid G).iseqv.symm
      letI := (pullExt q e).grp
      apply eqv a (pullExt q e) (⟨⟨fun x => ⟨(r x,a.π x),pb x⟩,by apply Subtype.ext; simp; rfl⟩,fun x y => by apply Subtype.ext; exact Prod.ext (map_mul r x y) (map_mul a.π x y)⟩)
      · intro z
        exact Subtype.ext (Prod.ext rfl ((a.exact _).mpr ⟨z,rfl⟩))
      · intro x
        rfl

lemma trivialHom (a : CentExt2 G) (h : ∀ x : a.E, ∃ y : a.E, @HMul.hMul a.E a.E a.E (@instHMul _ a.grp.toMul) y y = x)
    (f : @MonoidHom a.E mu2 a.grp.toMulOne _) (x : a.E) : f x = 1 := by
  letI := a.grp
  obtain ⟨y,rfl⟩ := h x
  rw [map_mul]
  exact (show ∀ z : mu2, z*z = 1 by decide) _
lemma neq (a : CentExt2 G) (h : ∀ x : a.E, ∃ y : a.E, @HMul.hMul a.E a.E a.E (@instHMul _ a.grp.toMul) y y = x) :
    ¬ ExtEquiv a (splitExt G) := by
  rintro ⟨f,i,p⟩
  letI := a.grp
  letI := (splitExt G).grp
  let m : a.E →* mu2 := (MonoidHom.fst mu2 G).comp f.toMonoidHom
  have u := trivialHom a h m (a.ι (Multiplicative.ofAdd 1))
  change (f _).1 = 1 at u
  rw [i] at u
  exact (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide) u
end OMA_H_C
open OMA_H_C OMA.S_mo_386486
theorem OMA.solution : type_of% @OMA.S_mo_386486.main := by
  letI := sqExtC.grp
  letI := sqExtU.grp
  have c := neq sqExtC (fun x => by obtain ⟨y,hy⟩ := sqExtC.π_surj x; exact ⟨y,(pow_two y).symm.trans hy⟩)
  have u := neq sqExtU (fun x => by obtain ⟨y,hy⟩ := sqExtU.π_surj x; exact ⟨y,(pow_two y).symm.trans hy⟩)
  refine ⟨fun G H _ _ f a b h => Quotient.exact (congrArg (pullExtQ f) (Quotient.sound h)),fun G _ h => bij h,?_,⟨c,fun e => c (Quotient.exact e)⟩,⟨u,fun e => u (Quotient.exact e)⟩,?_⟩
  · intro K _ n hn
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact ⟨Matrix.GeneralLinearGroup.det_surjective,fun _ => Iff.rfl⟩
  · intro f x
    exact trivialHom sqExtC (fun z => by obtain ⟨y,hy⟩ := sqExtC.π_surj z; exact ⟨y,(pow_two y).symm.trans hy⟩) f x
