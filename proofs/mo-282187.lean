import OMAStatements.S_mo_282187
import Mathlib
-- Credit: @pankajarm

namespace OMA.P282187
open OMA.S_mo_282187

universe u v u' v' u'' v''

section Generic

theorem adj_inj {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R : CatFunctor D C} (A : Adjunction L R) {x : C.Obj} {y : D.Obj}
    {g g' : D.Hom (L.obj x) y} (h : A.homEquiv x y g = A.homEquiv x y g') : g = g' :=
  (A.homEquiv x y).injective h

def counit {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R : CatFunctor D C} (A : Adjunction L R) (y : D.Obj) : D.Hom (L.obj (R.obj y)) y :=
  (A.homEquiv (R.obj y) y).symm (C.id (R.obj y))

theorem homEquiv_counit {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R : CatFunctor D C} (A : Adjunction L R) {x : C.Obj} {y : D.Obj}
    (k : C.Hom x (R.obj y)) : A.homEquiv x y (D.comp (counit A y) (L.map k)) = k := by
  rw [A.naturality_left, counit, Equiv.apply_symm_apply, C.id_left]

theorem counit_comp {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R : CatFunctor D C} (A : Adjunction L R) {x : C.Obj} {y : D.Obj}
    (g : D.Hom (L.obj x) y) : D.comp (counit A y) (L.map (A.homEquiv x y g)) = g :=
  adj_inj A (homEquiv_counit A _)

theorem homEquiv_counit_id {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R : CatFunctor D C} (A : Adjunction L R) (y : D.Obj) :
    A.homEquiv (R.obj y) y (counit A y) = C.id (R.obj y) := by
  rw [counit, Equiv.apply_symm_apply]

theorem counit_nat {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R : CatFunctor D C} (A : Adjunction L R) {y y' : D.Obj} (h : D.Hom y y') :
    D.comp h (counit A y) = D.comp (counit A y') (L.map (R.map h)) := by
  apply adj_inj A
  rw [homEquiv_counit, A.naturality_right, homEquiv_counit_id, C.id_right]

def uniqIso {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R₁ R₂ : CatFunctor D C} (A₁ : Adjunction L R₁) (A₂ : Adjunction L R₂) : NatIso R₁ R₂ where
  hom :=
    { app := fun y => A₂.homEquiv _ y (counit A₁ y)
      naturality := fun {y y'} h => by
        rw [← A₂.naturality_right, ← A₂.naturality_left, counit_nat A₁ h] }
  inv :=
    { app := fun y => A₁.homEquiv _ y (counit A₂ y)
      naturality := fun {y y'} h => by
        rw [← A₁.naturality_right, ← A₁.naturality_left, counit_nat A₂ h] }
  inv_hom_id := fun y => by
    rw [← A₁.naturality_left, counit_comp, homEquiv_counit_id]
  hom_inv_id := fun y => by
    rw [← A₂.naturality_left, counit_comp, homEquiv_counit_id]

def transAdj {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L L' : CatFunctor C D}
    {R : CatFunctor D C} (θ : NatIso L L') (A : Adjunction L R) : Adjunction L' R where
  homEquiv x y :=
    { toFun := fun g => A.homEquiv x y (D.comp g (θ.hom.app x))
      invFun := fun k => D.comp ((A.homEquiv x y).symm k) (θ.inv.app x)
      left_inv := fun g => by
        simp only [Equiv.symm_apply_apply]
        rw [D.assoc, θ.hom_inv_id, D.id_right]
      right_inv := fun k => by
        simp only
        rw [D.assoc, θ.inv_hom_id, D.id_right, Equiv.apply_symm_apply] }
  naturality_left := fun {x x' y} f g => by
    simp only [Equiv.coe_fn_mk]
    rw [D.assoc, θ.hom.naturality, ← D.assoc, A.naturality_left]
  naturality_right := fun {x y y'} g h => by
    simp only [Equiv.coe_fn_mk]
    rw [D.assoc, A.naturality_right]

def compAdj {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {E : SmallCat.{u'', v''}}
    {L1 : CatFunctor C D} {R1 : CatFunctor D C} {L2 : CatFunctor D E} {R2 : CatFunctor E D}
    (A1 : Adjunction L1 R1) (A2 : Adjunction L2 R2) :
    Adjunction (CatFunctor.comp L2 L1) (CatFunctor.comp R1 R2) where
  homEquiv x y := (A2.homEquiv (L1.obj x) y).trans (A1.homEquiv x (R2.obj y))
  naturality_left := fun {x x' y} f g => by
    exact (congrArg (A1.homEquiv x' (R2.obj y)) (A2.naturality_left (L1.map f) g)).trans
      (A1.naturality_left f _)
  naturality_right := fun {x y y'} g h => by
    exact (congrArg (A1.homEquiv x (R2.obj y')) (A2.naturality_right g h)).trans
      (A1.naturality_right _ (R2.map h))

def idAdj (C : SmallCat.{u, v}) : Adjunction (CatFunctor.id C) (CatFunctor.id C) where
  homEquiv x y := Equiv.refl _
  naturality_left := fun _ _ => rfl
  naturality_right := fun _ _ => rfl

def NatIso.refl' {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} (F : CatFunctor C D) :
    NatIso F F where
  hom := { app := fun x => D.id _, naturality := fun f => by rw [D.id_right, D.id_left] }
  inv := { app := fun x => D.id _, naturality := fun f => by rw [D.id_right, D.id_left] }
  inv_hom_id := fun x => D.id_left _
  hom_inv_id := fun x => D.id_left _

theorem adj_pres_zero {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R : CatFunctor D C} (A : Adjunction L R) (hC : HasZeroObj C) : PreservesZeroObj R := by
  intro z hz
  obtain ⟨z0, hz0⟩ := hC
  have term : ∀ x, ∃ f : C.Hom x (R.obj z), ∀ g, g = f := fun x => by
    obtain ⟨f, hf⟩ := hz.1 (L.obj x)
    refine ⟨A.homEquiv x z f, fun g => ?_⟩
    calc g = A.homEquiv x z ((A.homEquiv x z).symm g) := (Equiv.apply_symm_apply _ _).symm
      _ = _ := by rw [hf ((A.homEquiv x z).symm g)]
  refine ⟨term, fun x => ?_⟩
  obtain ⟨a, -⟩ := term z0
  obtain ⟨b, -⟩ := hz0.1 (R.obj z)
  obtain ⟨c, hc⟩ := hz0.2 x
  refine ⟨C.comp c b, fun g => ?_⟩
  have h1 : C.comp a b = C.id (R.obj z) := by
    obtain ⟨f, hf⟩ := term (R.obj z)
    rw [hf (C.comp a b), hf (C.id _)]
  calc g = C.comp g (C.id _) := (C.id_right g).symm
    _ = C.comp g (C.comp a b) := by rw [h1]
    _ = C.comp (C.comp g a) b := (C.assoc _ _ _).symm
    _ = C.comp c b := by rw [hc (C.comp g a)]

theorem adj_pres_prod {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {L : CatFunctor C D}
    {R : CatFunctor D C} (A : Adjunction L R) : PreservesBinaryProducts R := by
  intro x y p fst snd hp w f g
  obtain ⟨u0, h1, h2, h3⟩ := hp (L.obj w) ((A.homEquiv w x).symm f) ((A.homEquiv w y).symm g)
  refine ⟨A.homEquiv w p u0, ?_, ?_, ?_⟩
  · rw [← A.naturality_right, h1, Equiv.apply_symm_apply]
  · rw [← A.naturality_right, h2, Equiv.apply_symm_apply]
  · intro u' e1 e2
    have : (A.homEquiv w p).symm u' = u0 := h3 _
      (by apply adj_inj A; rw [A.naturality_right, Equiv.apply_symm_apply, e1,
            Equiv.apply_symm_apply])
      (by apply adj_inj A; rw [A.naturality_right, Equiv.apply_symm_apply, e2,
            Equiv.apply_symm_apply])
    rw [← this, Equiv.apply_symm_apply]

end Generic

/-! Pointed types. -/

structure PT : Type 1 where
  α : Type
  pt : α

abbrev PHom (X Y : PT) : Type := {f : X.α → Y.α // f X.pt = Y.pt}

abbrev PCat : SmallCat.{1, 0} where
  Obj := PT
  Hom := PHom
  id X := ⟨fun a => a, rfl⟩
  comp g f := ⟨fun a => g.1 (f.1 a), by simp only [f.2, g.2]⟩
  id_left _ := rfl
  id_right _ := rfl
  assoc _ _ _ := rfl

abbrev S0 : PT := ⟨Bool, false⟩

def elt (X : PT) (a : X.α) : PHom S0 X := ⟨fun b => bif b then a else X.pt, rfl⟩

theorem zero_sub {z : PT} (hz : IsZeroObj PCat z) (a : z.α) : a = z.pt := by
  obtain ⟨f, hf⟩ := hz.1 S0
  have h1 := hf (elt z a)
  have h2 := hf (elt z z.pt)
  have := congrArg (fun g : PHom S0 z => g.1 true) (h1.trans h2.symm)
  simpa [elt] using this

theorem zero_of {z : PT} (h : ∀ a : z.α, a = z.pt) : IsZeroObj PCat z :=
  ⟨fun x => ⟨⟨fun _ => z.pt, rfl⟩, fun g => Subtype.ext (funext fun a => h _)⟩,
   fun x => ⟨⟨fun _ => x.pt, rfl⟩, fun g => Subtype.ext (funext fun a => by
      show g.1 a = x.pt
      rw [h a]; exact g.2)⟩⟩

theorem zmorph_iff {z : PT} (hz : IsZeroObj PCat z) {X Y : PT} (f : PHom X Y) :
    IsZeroMorph PCat z f ↔ ∀ x, f.1 x = Y.pt := by
  constructor
  · rintro ⟨a, b, rfl⟩ x
    show b.1 (a.1 x) = Y.pt
    rw [zero_sub hz (a.1 x)]; exact b.2
  · intro h
    exact ⟨⟨fun _ => z.pt, rfl⟩, ⟨fun _ => Y.pt, rfl⟩, Subtype.ext (funext h)⟩

theorem ker_of {z : PT} (hz : IsZeroObj PCat z) {X Y : PT} (f : PHom X Y) (k : PT)
    (ι : PHom k X) (c1 : ∀ a, f.1 (ι.1 a) = Y.pt) (c2 : Function.Injective ι.1)
    (c3 : ∀ x, f.1 x = Y.pt → ∃ a, ι.1 a = x) : IsKernel PCat z f k ι := by
  refine ⟨(zmorph_iff hz _).2 c1, fun w h hh => ?_⟩
  have hh' : ∀ t, f.1 (h.1 t) = Y.pt := fun t => (zmorph_iff hz _).1 hh t
  refine ⟨⟨fun t => Classical.choose (c3 _ (hh' t)), ?_⟩, ?_, ?_⟩
  · apply c2
    show ι.1 (Classical.choose (c3 _ (hh' w.pt))) = ι.1 k.pt
    rw [Classical.choose_spec (c3 _ (hh' w.pt)), ι.2, h.2]
  · exact Subtype.ext (funext fun t => Classical.choose_spec (c3 _ (hh' t)))
  · intro u' hu'
    apply Subtype.ext; funext t; apply c2
    show ι.1 (u'.1 t) = ι.1 (Classical.choose (c3 _ (hh' t)))
    rw [Classical.choose_spec (c3 _ (hh' t))]
    exact congrFun (congrArg Subtype.val hu') t

theorem ker_to {z : PT} (hz : IsZeroObj PCat z) {X Y : PT} {f : PHom X Y} {k : PT}
    {ι : PHom k X} (hk : IsKernel PCat z f k ι) :
    (∀ a, f.1 (ι.1 a) = Y.pt) ∧ Function.Injective ι.1 ∧
      ∀ x, f.1 x = Y.pt → ∃ a, ι.1 a = x := by
  have c1 : ∀ a, f.1 (ι.1 a) = Y.pt := (zmorph_iff hz (PCat.comp f ι)).1 hk.1
  refine ⟨c1, fun a1 a2 he => ?_, fun x hx => ?_⟩
  · obtain ⟨u, -, hu⟩ := hk.2 S0 (PCat.comp ι (elt k a1))
      ((zmorph_iff hz _).2 (fun b => c1 _))
    have e1 := hu (elt k a1) rfl
    have e2 := hu (elt k a2) (Subtype.ext (funext fun b => by
      cases b
      · rfl
      · exact he.symm))
    have := congrArg (fun g : PHom S0 k => g.1 true) (e1.trans e2.symm)
    simpa [elt] using this
  · obtain ⟨u, hu, -⟩ := hk.2 S0 (elt X x) ((zmorph_iff hz _).2 (fun b => by
      cases b
      · exact f.2
      · exact hx))
    exact ⟨u.1 true, congrFun (congrArg Subtype.val hu) true⟩

theorem prod_of {x y p : PT} (fst : PHom p x) (snd : PHom p y)
    (p1 : ∀ a b, fst.1 a = fst.1 b → snd.1 a = snd.1 b → a = b)
    (p2 : ∀ s t, ∃ a, fst.1 a = s ∧ snd.1 a = t) : IsBinaryProduct PCat x y p fst snd := by
  intro w f g
  refine ⟨⟨fun t => Classical.choose (p2 (f.1 t) (g.1 t)), ?_⟩, ?_, ?_, ?_⟩
  · have hs := Classical.choose_spec (p2 (f.1 w.pt) (g.1 w.pt))
    show Classical.choose (p2 (f.1 w.pt) (g.1 w.pt)) = p.pt
    apply p1
    · rw [hs.1, f.2, fst.2]
    · rw [hs.2, g.2, snd.2]
  · exact Subtype.ext (funext fun t => (Classical.choose_spec (p2 (f.1 t) (g.1 t))).1)
  · exact Subtype.ext (funext fun t => (Classical.choose_spec (p2 (f.1 t) (g.1 t))).2)
  · intro u' h1 h2
    apply Subtype.ext; funext t
    have hs := Classical.choose_spec (p2 (f.1 t) (g.1 t))
    show u'.1 t = Classical.choose (p2 (f.1 t) (g.1 t))
    apply p1
    · rw [hs.1]; exact congrFun (congrArg Subtype.val h1) t
    · rw [hs.2]; exact congrFun (congrArg Subtype.val h2) t

theorem prod_to {x y p : PT} {fst : PHom p x} {snd : PHom p y}
    (hp : IsBinaryProduct PCat x y p fst snd) :
    (∀ a b, fst.1 a = fst.1 b → snd.1 a = snd.1 b → a = b) ∧
      (∀ s t, ∃ a, fst.1 a = s ∧ snd.1 a = t) := by
  refine ⟨fun a b ha hb => ?_, fun s t => ?_⟩
  · obtain ⟨u, -, -, hu⟩ := hp S0 (PCat.comp fst (elt p a)) (PCat.comp snd (elt p a))
    have e1 := hu (elt p a) rfl rfl
    have e2 := hu (elt p b)
      (Subtype.ext (funext fun c => by
        cases c
        · rfl
        · exact ha.symm))
      (Subtype.ext (funext fun c => by
        cases c
        · rfl
        · exact hb.symm))
    have := congrArg (fun g : PHom S0 p => g.1 true) (e1.trans e2.symm)
    simpa [elt] using this
  · obtain ⟨u, h1, h2, -⟩ := hp S0 (elt x s) (elt y t)
    exact ⟨u.1 true, congrFun (congrArg Subtype.val h1) true,
      congrFun (congrArg Subtype.val h2) true⟩

abbrev Z0 : PT := ⟨Unit, ()⟩

theorem z0_zero : IsZeroObj PCat Z0 := zero_of (fun _ => rfl)

theorem pcat_exact : HasExactZeroLimits PCat := by
  classical
  refine ⟨Z0, z0_zero, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨⟨x.α × y.α, (x.pt, y.pt)⟩, ⟨Prod.fst, rfl⟩, ⟨Prod.snd, rfl⟩,
      prod_of _ _ (fun a b h1 h2 => Prod.ext h1 h2) (fun s t => ⟨(s, t), rfl, rfl⟩)⟩
  · intro X Y f
    exact ⟨⟨{a // f.1 a = Y.pt}, ⟨X.pt, f.2⟩⟩, ⟨Subtype.val, rfl⟩,
      ker_of z0_zero f _ _ (fun a => a.2) Subtype.val_injective (fun x hx => ⟨⟨x, hx⟩, rfl⟩)⟩
  · intro X Y f
    let Q : PT := ⟨Option {y : Y.α // y ∉ Set.range f.1}, none⟩
    let π : PHom Y Q := ⟨fun y => if h : y ∈ Set.range f.1 then none else some ⟨y, h⟩, by
      exact dif_pos ⟨X.pt, f.2⟩⟩
    refine ⟨Q, π, ?_, ?_⟩
    · rw [zmorph_iff z0_zero]; intro x; exact dif_pos ⟨x, rfl⟩
    · intro W h hh
      have hh' : ∀ x, h.1 (f.1 x) = W.pt := (zmorph_iff z0_zero _).1 hh
      refine ⟨⟨fun q => Option.elim q W.pt (fun y => h.1 y.1), rfl⟩, ?_, ?_⟩
      · apply Subtype.ext; funext y
        show Option.elim (if h' : y ∈ Set.range f.1 then none else some (⟨y, h'⟩ : {y : Y.α // y ∉ Set.range f.1})) W.pt
          (fun y => h.1 y.1) = h.1 y
        split_ifs with h'
        · obtain ⟨x, rfl⟩ := h'; exact (hh' x).symm
        · rfl
      · intro u' hu'
        apply Subtype.ext; funext q
        rcases q with _ | ⟨y, hy⟩
        · exact u'.2
        · have := congrFun (congrArg Subtype.val hu') y
          show u'.1 (some ⟨y, hy⟩) = h.1 y
          rw [← this]
          show u'.1 (some ⟨y, hy⟩) =
            u'.1 (if h' : y ∈ Set.range f.1 then none else some (⟨y, h'⟩ : {y : Y.α // y ∉ Set.range f.1}))
          rw [dif_neg hy]

def Fsq : CatFunctor PCat PCat where
  obj X := ⟨X.α × X.α, (X.pt, X.pt)⟩
  map {X Y} f := ⟨fun p => (f.1 p.1, f.1 p.2), by
    show (f.1 X.pt, f.1 X.pt) = (Y.pt, Y.pt)
    rw [f.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def Gseq : CatFunctor PCat PCat where
  obj X := ⟨{s : ℕ → X.α // {n | s n ≠ X.pt}.Finite}, ⟨fun _ => X.pt, by simp⟩⟩
  map {X Y} f := ⟨fun s => ⟨fun n => f.1 (s.1 n),
      s.2.subset (fun n hn h => hn (by show f.1 (s.1 n) = Y.pt; rw [h]; exact f.2))⟩, by
    apply Subtype.ext; funext n; exact f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem fsq_zero : PreservesZeroObj Fsq := fun z hz =>
  zero_of (fun a => Prod.ext (zero_sub hz a.1) (zero_sub hz a.2))

theorem fsq_prod : PreservesBinaryProducts Fsq := by
  intro x y p fst snd hp
  obtain ⟨p1, p2⟩ := prod_to hp
  apply prod_of
  · intro a b h1 h2
    exact Prod.ext (p1 _ _ (congrArg Prod.fst h1) (congrArg Prod.fst h2))
      (p1 _ _ (congrArg Prod.snd h1) (congrArg Prod.snd h2))
  · intro s t
    obtain ⟨a, ha1, ha2⟩ := p2 s.1 t.1
    obtain ⟨b, hb1, hb2⟩ := p2 s.2 t.2
    exact ⟨(a, b), Prod.ext ha1 hb1, Prod.ext ha2 hb2⟩

theorem fsq_ker : PreservesKernels Fsq := by
  intro zC zD hzC hzD X Y f k ι hk
  obtain ⟨c1, c2, c3⟩ := ker_to hzC hk
  apply ker_of hzD
  · intro a; exact Prod.ext (c1 a.1) (c1 a.2)
  · intro a b h; exact Prod.ext (c2 (congrArg Prod.fst h)) (c2 (congrArg Prod.snd h))
  · intro x hx
    obtain ⟨a, ha⟩ := c3 x.1 (congrArg Prod.fst hx)
    obtain ⟨b, hb⟩ := c3 x.2 (congrArg Prod.snd hx)
    exact ⟨(a, b), Prod.ext ha hb⟩

theorem gseq_zero : PreservesZeroObj Gseq := fun z hz =>
  zero_of (fun a => Subtype.ext (funext fun n => zero_sub hz _))

theorem gseq_prod : PreservesBinaryProducts Gseq := by
  intro x y p fst snd hp
  obtain ⟨p1, p2⟩ := prod_to hp
  apply prod_of
  · intro a b h1 h2
    apply Subtype.ext; funext n
    exact p1 _ _ (congrFun (congrArg Subtype.val h1) n) (congrFun (congrArg Subtype.val h2) n)
  · intro s t
    let c : ℕ → p.α := fun n => Classical.choose (p2 (s.1 n) (t.1 n))
    have hc : ∀ n, fst.1 (c n) = s.1 n ∧ snd.1 (c n) = t.1 n := fun n =>
      Classical.choose_spec (p2 (s.1 n) (t.1 n))
    refine ⟨⟨c, (s.2.union t.2).subset ?_⟩, Subtype.ext (funext fun n => (hc n).1),
      Subtype.ext (funext fun n => (hc n).2)⟩
    intro n hn
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    apply hn
    apply p1
    · rw [(hc n).1, hcon.1, fst.2]
    · rw [(hc n).2, hcon.2, snd.2]

theorem gseq_ker : PreservesKernels Gseq := by
  intro zC zD hzC hzD X Y f k ι hk
  obtain ⟨c1, c2, c3⟩ := ker_to hzC hk
  apply ker_of hzD
  · intro a; apply Subtype.ext; funext n; exact c1 _
  · intro a b h; apply Subtype.ext; funext n; exact c2 (congrFun (congrArg Subtype.val h) n)
  · intro x hx
    have hx' : ∀ n, f.1 (x.1 n) = Y.pt := fun n => congrFun (congrArg Subtype.val hx) n
    let c : ℕ → k.α := fun n => Classical.choose (c3 _ (hx' n))
    have hc : ∀ n, ι.1 (c n) = x.1 n := fun n => Classical.choose_spec (c3 _ (hx' n))
    refine ⟨⟨c, x.2.subset ?_⟩, Subtype.ext (funext hc)⟩
    intro n hn h
    apply hn; apply c2; rw [hc n, h, ι.2]

theorem id_ker : PreservesKernels (CatFunctor.id PCat) := by
  intro zC zD hzC hzD X Y f k ι hk
  obtain ⟨c1, c2, c3⟩ := ker_to hzC hk
  exact ker_of hzD f k ι c1 c2 c3

def eltEquiv (Y : PT) : PHom S0 Y ≃ Y.α where
  toFun f := f.1 true
  invFun a := elt Y a
  left_inv f := Subtype.ext (funext fun b => by
    cases b
    · exact f.2.symm
    · rfl)
  right_inv a := rfl

theorem card_phom (X Y : PT) [Fintype X.α] [DecidableEq X.α] :
    Nat.card (PHom X Y) = Nat.card Y.α ^ (Fintype.card X.α - 1) := by
  classical
  let e : PHom X Y ≃ ({a // a ≠ X.pt} → Y.α) :=
    { toFun := fun f a => f.1 a.1
      invFun := fun g => ⟨fun a => if h : a = X.pt then Y.pt else g ⟨a, h⟩, dif_pos rfl⟩
      left_inv := fun f => Subtype.ext (funext fun a => by
        by_cases h : a = X.pt
        · subst h; simp [f.2]
        · simp [h])
      right_inv := fun g => funext fun a => by simp [a.2] }
  rw [Nat.card_congr e, Nat.card_fun]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

theorem fsq_noright (R : CatFunctor PCat PCat) (A : Adjunction Fsq R) : False := by
  classical
  let r := R.obj S0
  have e1 : PHom ⟨Bool × Bool, (false, false)⟩ S0 ≃ PHom S0 r := A.homEquiv S0 S0
  have e2 : PHom ⟨Option Bool × Option Bool, (none, none)⟩ S0 ≃ PHom ⟨Option Bool, none⟩ r := A.homEquiv ⟨Option Bool, none⟩ S0
  have h1 := card_phom ⟨Bool × Bool, (false, false)⟩ S0
  have h2 := card_phom ⟨Option Bool × Option Bool, (none, none)⟩ S0
  have hb : Nat.card Bool = 2 := by simp
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, hb] at h1 h2
  norm_num at h1 h2
  have hr : Nat.card r.α = 8 := by
    rw [← Nat.card_congr (eltEquiv r), ← Nat.card_congr e1, Nat.card_eq_fintype_card, h1]
  have hfin : Finite r.α := Nat.finite_of_card_ne_zero (by rw [hr]; norm_num)
  have : Fintype r.α := Fintype.ofFinite _
  have h3 := card_phom ⟨Option Bool, none⟩ r
  rw [hr] at h3
  simp only [Fintype.card_option, Fintype.card_bool] at h3
  have := Nat.card_congr e2
  rw [Nat.card_eq_fintype_card, h2, h3] at this
  norm_num at this

theorem gseq_noleft (Lf : CatFunctor PCat PCat) (A : Adjunction Lf Gseq) : False := by
  classical
  let c := Lf.obj S0
  let G0 := {s : ℕ → Bool // {n | s n ≠ false}.Finite}
  have e : PHom c S0 ≃ G0 := (A.homEquiv S0 S0).trans (eltEquiv (Gseq.obj S0))
  have hcount : Countable G0 := by
    apply Function.Injective.countable (f := fun s : G0 => s.2.toFinset)
    intro s t h
    apply Subtype.ext; funext n
    have h' : {n | s.1 n ≠ false} = {n | t.1 n ≠ false} := by
      simpa using h
    have := congrArg (fun S : Set ℕ => n ∈ S) h'
    simp only [Set.mem_ofPred_eq, eq_iff_iff] at this
    cases hs : s.1 n <;> cases ht : t.1 n <;> simp_all
  have hinf : Infinite G0 := by
    apply Infinite.of_injective (fun n : ℕ => (⟨fun m => decide (m = n),
      (Set.finite_singleton n).subset (fun m hm => by simpa using hm)⟩ : G0))
    intro a b h
    have := congrFun (congrArg Subtype.val h) a
    simpa using this
  have hTc : Countable (PHom c S0) := Function.Injective.countable e.injective
  have hTi : Infinite (PHom c S0) := Infinite.of_injective e.symm e.symm.injective
  have hci : Infinite c.α := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact not_finite (PHom c S0)
  have hs : (Set.univ \ {c.pt} : Set c.α).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton _)
  let emb := hs.natEmbedding
  let Φ : Set ℕ → PHom c S0 := fun S =>
    ⟨fun x => decide (∃ n ∈ S, (emb n).1 = x), by
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro n _ hn
      have := (emb n).2
      simp [hn] at this⟩
  have hΦ : Function.Injective Φ := by
    intro S S' h
    ext n
    have := congrFun (congrArg Subtype.val h) (emb n).1
    simp only [Φ, decide_eq_decide] at this
    have key : ∀ T : Set ℕ, (∃ m ∈ T, (emb m).1 = (emb n).1) ↔ n ∈ T := fun T =>
      ⟨fun ⟨m, hm, he⟩ => by
        have : m = n := emb.injective (Subtype.ext he)
        exact this ▸ hm, fun hn => ⟨n, hn, rfl⟩⟩
    rw [key, key] at this
    exact this
  have hc : Countable (Set ℕ) := hΦ.countable
  have := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_set, Cardinal.mk_nat] at this
  exact absurd this (not_le.2 (Cardinal.cantor _))

/-! Base categories and fibered categories. -/

def T1 : SmallCat.{1, 0} where
  Obj := PUnit.{2}
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_left _ := rfl
  id_right _ := rfl
  assoc _ _ _ := rfl

def isoT1 {C : SmallCat.{u, v}} (F G : CatFunctor C T1) : NatIso F G :=
  ⟨⟨fun _ => (), fun _ => rfl⟩, ⟨fun _ => (), fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

def adjT1 (F G : CatFunctor T1 T1) : Adjunction F G :=
  ⟨fun _ _ => Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩

def Bcat : SmallCat.{0, 0} where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_left _ := rfl
  id_right _ := rfl
  assoc _ _ _ := rfl

def allF (B : SmallCat.{u, v}) : MorphClass B :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial⟩

def X4 : FiberedCat.{0, 0, 1, 0} Bcat where
  fiber _ := T1
  pullback _ := CatFunctor.id T1
  pullback_id _ := isoT1 _ _
  pullback_comp _ _ := isoT1 _ _

theorem t1_exact : HasExactZeroLimits T1 :=
  ⟨PUnit.unit, ⟨fun _ => ⟨(), fun _ => rfl⟩, fun _ => ⟨(), fun _ => rfl⟩⟩,
    fun _ _ => ⟨PUnit.unit, (), (), fun _ _ _ => ⟨(), rfl, rfl, fun _ _ _ => rfl⟩⟩,
    fun _ => ⟨PUnit.unit, (), ⟨(), (), rfl⟩, fun _ _ _ => ⟨(), rfl, fun _ _ => rfl⟩⟩,
    fun _ => ⟨PUnit.unit, (), ⟨(), (), rfl⟩, fun _ _ _ => ⟨(), rfl, fun _ _ => rfl⟩⟩⟩

def B5 : SmallCat.{0, 0} where
  Obj := Bool
  Hom x y := PLift (x ≤ y)
  id x := ⟨le_refl x⟩
  comp g f := ⟨le_trans f.down g.down⟩
  id_left _ := rfl
  id_right _ := rfl
  assoc _ _ _ := rfl

def E0 : SmallCat.{0, 0} where
  Obj := Empty
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_left _ := rfl
  id_right _ := rfl
  assoc _ _ _ := rfl

def T0 : SmallCat.{0, 0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_left _ := rfl
  id_right _ := rfl
  assoc _ _ _ := rfl

def fiber5 : Bool → SmallCat.{0, 0}
  | false => E0
  | true => T0

def emptyF : CatFunctor E0 T0 where
  obj e := Empty.elim e
  map {x} _ := Empty.elim x
  map_id x := Empty.elim x
  map_comp {x} _ _ := Empty.elim x

def isoE {D : SmallCat.{u', v'}} (F G : CatFunctor E0 D) : NatIso F G :=
  ⟨⟨fun e => Empty.elim e, fun {x} _ => Empty.elim x⟩,
    ⟨fun e => Empty.elim e, fun {x} _ => Empty.elim x⟩,
    fun e => Empty.elim e, fun e => Empty.elim e⟩

def isoT0 {C : SmallCat.{u, v}} (F G : CatFunctor C T0) : NatIso F G :=
  ⟨⟨fun _ => (), fun _ => rfl⟩, ⟨fun _ => (), fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

def pullback5 : {K L : Bool} → PLift (K ≤ L) → CatFunctor (fiber5 K) (fiber5 L)
  | false, false, _ => CatFunctor.id _
  | true, true, _ => CatFunctor.id _
  | false, true, _ => emptyF
  | true, false, h => absurd h.down (by decide)

def X5 : FiberedCat.{0, 0, 0, 0} B5 where
  fiber := fiber5
  pullback := pullback5
  pullback_id := fun K => match K with
    | false => isoE _ _
    | true => isoT0 _ _
  pullback_comp := fun {K L M} v u => match K, L, M, v, u with
    | false, _, _, _, _ => isoE _ _
    | true, _, true, _, _ => isoT0 _ _
    | true, false, false, _, u => absurd u.down (by decide)
    | true, true, false, v, _ => absurd v.down (by decide)

def H6 : Bool → Bool → Type
  | false, false => Unit
  | true, true => Unit
  | false, true => Bool
  | true, false => Empty

def comp6 : {x y z : Bool} → H6 y z → H6 x y → H6 x z
  | false, false, false, _, _ => ()
  | false, false, true, g, _ => g
  | false, true, true, _, f => f
  | true, true, true, _, _ => ()
  | true, false, _, _, f => Empty.elim f
  | false, true, false, g, _ => Empty.elim g
  | true, true, false, g, _ => Empty.elim g

def id6 : (x : Bool) → H6 x x
  | false => ()
  | true => ()

def B6 : SmallCat.{0, 0} where
  Obj := Bool
  Hom := H6
  id := id6
  comp := comp6
  id_left := fun {x y} f => match x, y, f with
    | false, false, _ => rfl
    | false, true, _ => rfl
    | true, true, _ => rfl
    | true, false, f => Empty.elim f
  id_right := fun {x y} f => match x, y, f with
    | false, false, _ => rfl
    | false, true, _ => rfl
    | true, true, _ => rfl
    | true, false, f => Empty.elim f
  assoc := fun {w x y z} h g f => match w, x, y, z, h, g, f with
    | false, false, false, false, _, _, _ => rfl
    | false, false, false, true, _, _, _ => rfl
    | false, false, true, true, _, _, _ => rfl
    | false, true, true, true, _, _, _ => rfl
    | true, true, true, true, _, _, _ => rfl
    | true, false, _, _, _, _, f => Empty.elim f
    | _, true, false, _, _, g, _ => Empty.elim g
    | _, _, true, false, h, _, _ => Empty.elim h

def pullback6 : {K L : Bool} → H6 K L → CatFunctor PCat PCat
  | false, false, _ => CatFunctor.id PCat
  | true, true, _ => CatFunctor.id PCat
  | false, true, true => Fsq
  | false, true, false => Gseq
  | true, false, e => Empty.elim e

def X6 : FiberedCat.{0, 0, 1, 0} B6 where
  fiber _ := PCat
  pullback := pullback6
  pullback_id := fun K => match K with
    | false => NatIso.refl' _
    | true => NatIso.refl' _
  pullback_comp := fun {K L M} v u => match K, L, M, v, u with
    | false, false, false, _, _ => NatIso.refl' _
    | false, false, true, _, _ => NatIso.refl' _
    | false, true, true, _, _ => NatIso.refl' _
    | true, true, true, _, _ => NatIso.refl' _
    | true, false, _, _, u => Empty.elim u
    | false, true, false, v, _ => Empty.elim v
    | true, true, false, v, _ => Empty.elim v

theorem x6_pres : ∀ {K L : Bool} (u : H6 K L),
    PreservesZeroObj (X6.pullback u) ∧ PreservesBinaryProducts (X6.pullback u) ∧
      PreservesKernels (X6.pullback u)
  | false, false, _ => ⟨fun _ h => h, fun _ _ _ _ _ h => h, id_ker⟩
  | true, true, _ => ⟨fun _ h => h, fun _ _ _ _ _ h => h, id_ker⟩
  | false, true, true => ⟨fsq_zero, fsq_prod, fsq_ker⟩
  | false, true, false => ⟨gseq_zero, gseq_prod, gseq_ker⟩
  | true, false, e => Empty.elim e

theorem full : type_of% @OMA.S_mo_282187.main.{u, v, u', v'} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B X K L u R₁ R₂ ⟨A₁⟩ ⟨A₂⟩
    exact ⟨uniqIso A₁ A₂⟩
  · intro B X F _
    refine ⟨fun K R_id ⟨A⟩ => ⟨uniqIso (transAdj (X.pullback_id K) A) (idAdj _)⟩, ?_⟩
    intro K L M v u R_u R_v R_vu ⟨Au⟩ ⟨Av⟩ ⟨Avu⟩
    exact ⟨uniqIso (transAdj (X.pullback_comp v u) Avu) (compAdj Au Av)⟩
  · intro C D L R ⟨A⟩
    exact ⟨adj_pres_zero A, adj_pres_prod A⟩
  · refine ⟨Bcat, allF Bcat, X4, ⟨false, true, (), fun h => Bool.noConfusion h, trivial⟩, fun _ => t1_exact,
      fun u _ => ⟨CatFunctor.id T1, ⟨adjT1 _ _⟩⟩, fun u _ => ⟨CatFunctor.id T1, ⟨adjT1 _ _⟩⟩⟩
  · refine ⟨B5, allF B5, X5, ⟨false, true, ⟨by decide⟩, fun h => Bool.noConfusion h, trivial⟩, ?_⟩
    intro h
    obtain ⟨R, -⟩ := h (K := false) (L := true) ⟨by decide⟩ trivial
    exact Empty.elim (R.obj ())
  · refine ⟨B6, allF B6, X6, ⟨false, true, true, fun h => Bool.noConfusion h, trivial⟩, fun _ => pcat_exact,
      x6_pres, ?_, ?_⟩
    · intro h
      obtain ⟨R, ⟨A⟩⟩ := h (K := false) (L := true) true trivial
      exact fsq_noright R A
    · intro h
      obtain ⟨Lf, ⟨A⟩⟩ := h (K := false) (L := true) false trivial
      exact gseq_noleft Lf A

end OMA.P282187

theorem OMA.solution : type_of% @OMA.S_mo_282187.main := by
  exact OMA.P282187.full
