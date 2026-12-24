import OMAStatements.S_mo_106302
import Mathlib
-- Credit: @pankajarm
-- Proof written from scratch (Day reflection theorem; reflective subcategories of presheaf
-- categories via nerve/realization of a dense family).

namespace OMA.S_mo_106302

universe v

section Gen

theorem cassoc (K : Cat.{v}) {W X Y Z : K.Obj} (h : K.Hom Y Z) (g : K.Hom X Y) (f : K.Hom W X) :
    K.comp (K.comp h g) f = K.comp h (K.comp g f) := (K.comp_assoc h g f).symm

theorem bp_lift_comp {K : Cat.{v}} {X Y : K.Obj} (P : BinProd K X Y) {Z W : K.Obj}
    (f : K.Hom Z X) (g : K.Hom Z Y) (h : K.Hom W Z) :
    K.comp (P.lift f g) h = P.lift (K.comp f h) (K.comp g h) :=
  P.uniq _ _ (by rw [K.comp_assoc, P.fst_lift, P.fst_lift])
    (by rw [K.comp_assoc, P.snd_lift, P.snd_lift])

theorem bp_lift_id {K : Cat.{v}} {X Y : K.Obj} (P : BinProd K X Y) :
    P.lift P.fst P.snd = K.id P.obj :=
  P.uniq _ _ (by rw [P.fst_lift, K.comp_id]) (by rw [P.snd_lift, K.comp_id])

theorem bp_fst_lift_assoc {K : Cat.{v}} {X Y : K.Obj} (P : BinProd K X Y) {Z W : K.Obj}
    (f : K.Hom Z X) (g : K.Hom Z Y) (h : K.Hom W Z) :
    K.comp P.fst (K.comp (P.lift f g) h) = K.comp f h := by
  rw [K.comp_assoc, P.fst_lift]

theorem bp_snd_lift_assoc {K : Cat.{v}} {X Y : K.Obj} (P : BinProd K X Y) {Z W : K.Obj}
    (f : K.Hom Z X) (g : K.Hom Z Y) (h : K.Hom W Z) :
    K.comp P.snd (K.comp (P.lift f g) h) = K.comp g h := by
  rw [K.comp_assoc, P.snd_lift]

/-- product of maps -/
def pm {K : Cat.{v}} (fp : HasFiniteProducts K) {X X' Y Y' : K.Obj} (f : K.Hom X X')
    (g : K.Hom Y Y') : K.Hom (fp.prod X Y).obj (fp.prod X' Y').obj :=
  (fp.prod X' Y').lift (K.comp f (fp.prod X Y).fst) (K.comp g (fp.prod X Y).snd)

theorem pm_lift {K : Cat.{v}} (fp : HasFiniteProducts K) {X X' Y Y' Z : K.Obj}
    (f : K.Hom X X') (g : K.Hom Y Y') (a : K.Hom Z X) (b : K.Hom Z Y) :
    K.comp (pm fp f g) ((fp.prod X Y).lift a b) = (fp.prod X' Y').lift (K.comp f a) (K.comp g b) := by
  unfold pm
  rw [bp_lift_comp, cassoc, (fp.prod X Y).fst_lift, cassoc, (fp.prod X Y).snd_lift]

theorem pm_comp {K : Cat.{v}} (fp : HasFiniteProducts K) {X X' X'' Y Y' Y'' : K.Obj}
    (f : K.Hom X' X'') (g : K.Hom Y' Y'') (f' : K.Hom X X') (g' : K.Hom Y Y') :
    K.comp (pm fp f g) (pm fp f' g') = pm fp (K.comp f f') (K.comp g g') := by
  have e : pm fp f' g' = (fp.prod X' Y').lift (K.comp f' (fp.prod X Y).fst)
      (K.comp g' (fp.prod X Y).snd) := rfl
  rw [e, pm_lift, K.comp_assoc, K.comp_assoc]; rfl

theorem pm_id {K : Cat.{v}} (fp : HasFiniteProducts K) (X Y : K.Obj) :
    pm fp (K.id X) (K.id Y) = K.id (fp.prod X Y).obj := by
  unfold pm; rw [K.id_comp, K.id_comp, bp_lift_id]

theorem pm_comp_assoc {K : Cat.{v}} (fp : HasFiniteProducts K) {X X' X'' Y Y' Y'' W : K.Obj}
    (f : K.Hom X' X'') (g : K.Hom Y' Y'') (f' : K.Hom X X') (g' : K.Hom Y Y')
    (h : K.Hom (fp.prod X'' Y'').obj W) :
    K.comp (K.comp h (pm fp f g)) (pm fp f' g') = K.comp h (pm fp (K.comp f f') (K.comp g g')) := by
  rw [cassoc, pm_comp]

/-- swap -/
def sw {K : Cat.{v}} (fp : HasFiniteProducts K) (X Y : K.Obj) :
    K.Hom (fp.prod X Y).obj (fp.prod Y X).obj :=
  (fp.prod Y X).lift (fp.prod X Y).snd (fp.prod X Y).fst

theorem sw_sw {K : Cat.{v}} (fp : HasFiniteProducts K) (X Y : K.Obj) :
    K.comp (sw fp Y X) (sw fp X Y) = K.id _ := by
  conv_lhs => rw [sw]
  rw [bp_lift_comp, sw, (fp.prod Y X).snd_lift, (fp.prod Y X).fst_lift, bp_lift_id]

theorem sw_pm {K : Cat.{v}} (fp : HasFiniteProducts K) {X X' Y Y' : K.Obj}
    (f : K.Hom X X') (g : K.Hom Y Y') :
    K.comp (sw fp X' Y') (pm fp f g) = K.comp (pm fp g f) (sw fp X Y) := by
  conv_lhs => rw [sw]
  rw [bp_lift_comp, sw, pm_lift, pm, (fp.prod X' Y').snd_lift, (fp.prod X' Y').fst_lift]

section CCC
variable {K : Cat.{v}} (cc : CartesianClosed K)

/-- uncurry -/
def unc {X Y Z : K.Obj} (g : K.Hom Z (cc.exp X Y).obj) :
    K.Hom (cc.toHasFiniteProducts.prod Z X).obj Y :=
  K.comp (cc.exp X Y).eval (pm cc.toHasFiniteProducts g (K.id X))

theorem cc_beta {X Y Z : K.Obj} (f : K.Hom (cc.toHasFiniteProducts.prod Z X).obj Y) :
    unc cc ((cc.exp X Y).curry f) = f := by
  have := (cc.exp X Y).beta f
  unfold unc pm; rw [K.id_comp]; exact this

theorem cc_eta {X Y Z : K.Obj} (g : K.Hom Z (cc.exp X Y).obj) :
    (cc.exp X Y).curry (unc cc g) = g := by
  have := (cc.exp X Y).eta g
  unfold unc pm; rw [K.id_comp]; exact this

theorem curry_inj {X Y Z : K.Obj} {f f' : K.Hom (cc.toHasFiniteProducts.prod Z X).obj Y}
    (h : (cc.exp X Y).curry f = (cc.exp X Y).curry f') : f = f' := by
  rw [← cc_beta cc f, ← cc_beta cc f', h]

theorem curry_nat {X Y Z Z' : K.Obj} (f : K.Hom (cc.toHasFiniteProducts.prod Z X).obj Y)
    (h : K.Hom Z' Z) :
    (cc.exp X Y).curry (K.comp f (pm cc.toHasFiniteProducts h (K.id X))) =
      K.comp ((cc.exp X Y).curry f) h := by
  rw [← cc_eta cc (K.comp ((cc.exp X Y).curry f) h)]
  congr 1
  unfold unc
  rw [show pm cc.toHasFiniteProducts (K.comp ((cc.exp X Y).curry f) h) (K.id X) =
    K.comp (pm cc.toHasFiniteProducts ((cc.exp X Y).curry f) (K.id X))
      (pm cc.toHasFiniteProducts h (K.id X)) by rw [pm_comp, K.id_comp], K.comp_assoc]
  have := cc_beta cc f; unfold unc at this; rw [this]

theorem cp_ext {J : SmallCat.{v}} {Dg : Diagram J K} (A : ColimitCocone Dg) (X : K.Obj)
    {Z : K.Obj} (u w : K.Hom (cc.toHasFiniteProducts.prod A.apex X).obj Z)
    (h : ∀ j, K.comp u (pm cc.toHasFiniteProducts (A.inj j) (K.id X)) =
      K.comp w (pm cc.toHasFiniteProducts (A.inj j) (K.id X))) : u = w := by
  apply curry_inj cc
  apply A.uniq
  intro j
  rw [← curry_nat, ← curry_nat, h]

theorem cp_desc {J : SmallCat.{v}} {Dg : Diagram J K} (A : ColimitCocone Dg) (X : K.Obj)
    {Z : K.Obj} (t : ∀ j, K.Hom (cc.toHasFiniteProducts.prod (Dg.obj j) X).obj Z)
    (ht : ∀ {a b} (f : J.Hom a b),
      K.comp (t b) (pm cc.toHasFiniteProducts (Dg.map f) (K.id X)) = t a) :
    ∃ s : K.Hom (cc.toHasFiniteProducts.prod A.apex X).obj Z,
      ∀ j, K.comp s (pm cc.toHasFiniteProducts (A.inj j) (K.id X)) = t j := by
  refine ⟨unc cc (A.desc _ (fun j => (cc.exp X Z).curry (t j)) (fun f => by
    rw [← curry_nat, ht])), fun j => ?_⟩
  unfold unc
  rw [cassoc, pm_comp, K.id_comp, A.desc_inj]
  have := cc_beta cc (t j)
  unfold unc at this
  exact this

theorem cp_ext2 {J : SmallCat.{v}} {Dg : Diagram J K} (A : ColimitCocone Dg) (X : K.Obj)
    {Z : K.Obj} (u w : K.Hom (cc.toHasFiniteProducts.prod X A.apex).obj Z)
    (h : ∀ j, K.comp u (pm cc.toHasFiniteProducts (K.id X) (A.inj j)) =
      K.comp w (pm cc.toHasFiniteProducts (K.id X) (A.inj j))) : u = w := by
  have key : K.comp u (sw cc.toHasFiniteProducts A.apex X) =
      K.comp w (sw cc.toHasFiniteProducts A.apex X) := by
    apply cp_ext cc A X
    intro j
    rw [cassoc, cassoc, sw_pm, K.comp_assoc, K.comp_assoc, h j]
  have e : ∀ v : K.Hom (cc.toHasFiniteProducts.prod X A.apex).obj Z,
      v = K.comp (K.comp v (sw cc.toHasFiniteProducts A.apex X)) (sw cc.toHasFiniteProducts X A.apex) := by
    intro v; rw [cassoc, sw_sw, K.comp_id]
  rw [e u, e w, key]

theorem cp_desc2 {J : SmallCat.{v}} {Dg : Diagram J K} (A : ColimitCocone Dg) (X : K.Obj)
    {Z : K.Obj} (t : ∀ j, K.Hom (cc.toHasFiniteProducts.prod X (Dg.obj j)).obj Z)
    (ht : ∀ {a b} (f : J.Hom a b),
      K.comp (t b) (pm cc.toHasFiniteProducts (K.id X) (Dg.map f)) = t a) :
    ∃ s : K.Hom (cc.toHasFiniteProducts.prod X A.apex).obj Z,
      ∀ j, K.comp s (pm cc.toHasFiniteProducts (K.id X) (A.inj j)) = t j := by
  obtain ⟨s, hs⟩ := cp_desc cc A X (fun j => K.comp (t j) (sw cc.toHasFiniteProducts (Dg.obj j) X))
    (fun f => by rw [cassoc, sw_pm, K.comp_assoc, ht])
  refine ⟨K.comp s (sw cc.toHasFiniteProducts X A.apex), fun j => ?_⟩
  rw [cassoc, sw_pm, K.comp_assoc, hs, cassoc, sw_sw, K.comp_id]

end CCC

section Adj
variable {E D : Cat.{v}} (R : ReflectiveSubcat E D)

/-- unit -/
def eta (X : D.Obj) : D.Hom X (R.incl.obj (R.refl.obj X)) :=
  R.adj.homEquiv X _ (E.id _)

theorem phi_eq {X : D.Obj} {Y : E.Obj} (g : E.Hom (R.refl.obj X) Y) :
    R.adj.homEquiv X Y g = D.comp (R.incl.map g) (eta R X) := by
  have := R.adj.naturality_right g (E.id (R.refl.obj X))
  rw [E.comp_id] at this; exact this

theorem symm_spec {X : D.Obj} {Y : E.Obj} (f : D.Hom X (R.incl.obj Y)) :
    D.comp (R.incl.map ((R.adj.homEquiv X Y).symm f)) (eta R X) = f := by
  rw [← phi_eq, Equiv.apply_symm_apply]

theorem ext_unit {X : D.Obj} {Y : E.Obj} {g g' : E.Hom (R.refl.obj X) Y}
    (h : D.comp (R.incl.map g) (eta R X) = D.comp (R.incl.map g') (eta R X)) : g = g' :=
  (R.adj.homEquiv X Y).injective (by rw [phi_eq, phi_eq, h])

theorem eta_nat {X X' : D.Obj} (f : D.Hom X' X) :
    D.comp (eta R X) f = D.comp (R.incl.map (R.refl.map f)) (eta R X') := by
  have := R.adj.naturality_left f (E.id (R.refl.obj X))
  rw [E.id_comp, phi_eq] at this
  exact this.symm

theorem faithful {X Y : E.Obj} {f g : E.Hom X Y} (h : R.incl.map f = R.incl.map g) : f = g :=
  R.ff.1 f g h

/-- preimage -/
noncomputable def pre {X Y : E.Obj} (g : D.Hom (R.incl.obj X) (R.incl.obj Y)) : E.Hom X Y :=
  Classical.choose (R.ff.2 g)

theorem pre_spec {X Y : E.Obj} (g : D.Hom (R.incl.obj X) (R.incl.obj Y)) :
    R.incl.map (pre R g) = g := Classical.choose_spec (R.ff.2 g)

theorem uniq_i {A : D.Obj} {W : E.Obj} {a1 a2 : D.Hom (R.incl.obj (R.refl.obj A)) (R.incl.obj W)}
    (h : D.comp a1 (eta R A) = D.comp a2 (eta R A)) : a1 = a2 := by
  rw [← pre_spec R a1, ← pre_spec R a2] at h ⊢
  rw [ext_unit R h]

theorem ret_iso {X : D.Obj} (r : D.Hom (R.incl.obj (R.refl.obj X)) X)
    (hr : D.comp r (eta R X) = D.id X) : D.comp (eta R X) r = D.id _ := by
  apply uniq_i R
  rw [cassoc, hr, D.comp_id, D.id_comp]

theorem ret_essImage {X : D.Obj} (r : D.Hom (R.incl.obj (R.refl.obj X)) X)
    (hr : D.comp r (eta R X) = D.id X) : InEssentialImage R.incl X :=
  ⟨R.refl.obj X, ⟨⟨r, eta R X, hr, ret_iso R r hr⟩⟩⟩

theorem essImage_ret {X : D.Obj} (h : InEssentialImage R.incl X) :
    ∃ r : D.Hom (R.incl.obj (R.refl.obj X)) X, D.comp r (eta R X) = D.id X := by
  obtain ⟨Y, ⟨I⟩⟩ := h
  refine ⟨D.comp I.hom (R.incl.map ((R.adj.homEquiv X Y).symm I.inv)), ?_⟩
  rw [cassoc, symm_spec, I.hom_inv]

theorem local_uniq {A Z : D.Obj} (r : D.Hom (R.incl.obj (R.refl.obj Z)) Z)
    (hr : D.comp r (eta R Z) = D.id Z) {a1 a2 : D.Hom (R.incl.obj (R.refl.obj A)) Z}
    (h : D.comp a1 (eta R A) = D.comp a2 (eta R A)) : a1 = a2 := by
  have : D.comp (eta R Z) a1 = D.comp (eta R Z) a2 := by
    apply uniq_i R; rw [cassoc, cassoc, h]
  rw [← D.id_comp a1, ← D.id_comp a2, ← hr, cassoc, cassoc, this]

theorem local_fac {A Z : D.Obj} (r : D.Hom (R.incl.obj (R.refl.obj Z)) Z)
    (hr : D.comp r (eta R Z) = D.id Z) (c : D.Hom A Z) :
    D.comp (D.comp r (R.incl.map (R.refl.map c))) (eta R A) = c := by
  rw [cassoc, ← eta_nat, D.comp_assoc, hr, D.id_comp]

theorem pres_term (t : Terminal D) : PreservesTerminal R.refl t := by
  intro Z
  have hr : D.comp (t.toTerm _) (eta R t.obj) = D.id t.obj := t.uniq _ _
  refine ⟨pre R (D.comp (eta R t.obj) (t.toTerm (R.incl.obj Z))), fun f => ?_⟩
  apply faithful R
  rw [pre_spec, ← D.id_comp (R.incl.map f), ← ret_iso R _ hr, cassoc]
  congr 1
  exact t.uniq _ _

end Adj

end Gen

end OMA.S_mo_106302

namespace OMA.S_mo_106302

universe v

section Day
variable {E D : Cat.{v}} (R : ReflectiveSubcat E D) (cc : CartesianClosed D)

theorem factorL_ex (hEI : IsExponentialIdeal R cc) {A B : D.Obj} {W : E.Obj}
    (k : D.Hom (cc.prod A B).obj (R.incl.obj W)) :
    ∃ a : D.Hom (cc.prod (R.incl.obj (R.refl.obj A)) B).obj (R.incl.obj W),
      D.comp a (pm cc.toHasFiniteProducts (eta R A) (D.id B)) = k := by
  obtain ⟨r, hr⟩ := essImage_ret R (hEI B W)
  refine ⟨unc cc (D.comp r (R.incl.map (R.refl.map ((cc.exp B _).curry k)))), ?_⟩
  unfold unc
  rw [cassoc, pm_comp, D.id_comp, local_fac R r hr]
  have := cc_beta cc k
  unfold unc at this
  exact this

theorem factorL_uniq (hEI : IsExponentialIdeal R cc) {A B : D.Obj} {W : E.Obj}
    (a1 a2 : D.Hom (cc.prod (R.incl.obj (R.refl.obj A)) B).obj (R.incl.obj W))
    (h : D.comp a1 (pm cc.toHasFiniteProducts (eta R A) (D.id B)) =
      D.comp a2 (pm cc.toHasFiniteProducts (eta R A) (D.id B))) : a1 = a2 := by
  obtain ⟨r, hr⟩ := essImage_ret R (hEI B W)
  apply curry_inj cc
  apply local_uniq R r hr
  rw [← curry_nat, ← curry_nat, h]

theorem factorR_ex (hEI : IsExponentialIdeal R cc) {A B : D.Obj} {W : E.Obj}
    (k : D.Hom (cc.prod A B).obj (R.incl.obj W)) :
    ∃ b : D.Hom (cc.prod A (R.incl.obj (R.refl.obj B))).obj (R.incl.obj W),
      D.comp b (pm cc.toHasFiniteProducts (D.id A) (eta R B)) = k := by
  obtain ⟨a, ha⟩ := factorL_ex R cc hEI (D.comp k (sw cc.toHasFiniteProducts B A))
  exact ⟨D.comp a (sw cc.toHasFiniteProducts A _),
    by rw [cassoc, sw_pm, D.comp_assoc, ha, cassoc, sw_sw, D.comp_id]⟩

theorem factorR_uniq (hEI : IsExponentialIdeal R cc) {A B : D.Obj} {W : E.Obj}
    (b1 b2 : D.Hom (cc.prod A (R.incl.obj (R.refl.obj B))).obj (R.incl.obj W))
    (h : D.comp b1 (pm cc.toHasFiniteProducts (D.id A) (eta R B)) =
      D.comp b2 (pm cc.toHasFiniteProducts (D.id A) (eta R B))) : b1 = b2 := by
  have key : D.comp b1 (sw cc.toHasFiniteProducts _ A) = D.comp b2 (sw cc.toHasFiniteProducts _ A) :=
    factorL_uniq R cc hEI _ _ (by rw [cassoc, cassoc, sw_pm, D.comp_assoc, D.comp_assoc, h])
  have e : ∀ b : D.Hom (cc.prod A (R.incl.obj (R.refl.obj B))).obj (R.incl.obj W),
      b = D.comp (D.comp b (sw cc.toHasFiniteProducts _ A)) (sw cc.toHasFiniteProducts A _) := by
    intro b; rw [cassoc, sw_sw, D.comp_id]
  rw [e b1, e b2, key]

theorem pm_split {X Y X' Y' : D.Obj} (f : D.Hom X X') (g : D.Hom Y Y') :
    pm cc.toHasFiniteProducts f g =
      D.comp (pm cc.toHasFiniteProducts f (D.id Y')) (pm cc.toHasFiniteProducts (D.id X) g) := by
  rw [pm_comp, D.comp_id, D.id_comp]

theorem fac2_ex (hEI : IsExponentialIdeal R cc) {X Y : D.Obj} {W : E.Obj}
    (k : D.Hom (cc.prod X Y).obj (R.incl.obj W)) :
    ∃ a : D.Hom (cc.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))).obj (R.incl.obj W),
      D.comp a (pm cc.toHasFiniteProducts (eta R X) (eta R Y)) = k := by
  obtain ⟨b, hb⟩ := factorR_ex R cc hEI k
  obtain ⟨a, ha⟩ := factorL_ex R cc hEI b
  exact ⟨a, by rw [pm_split, D.comp_assoc, ha, hb]⟩

theorem fac2_uniq (hEI : IsExponentialIdeal R cc) {X Y : D.Obj} {W : E.Obj}
    (a1 a2 : D.Hom (cc.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))).obj (R.incl.obj W))
    (h : D.comp a1 (pm cc.toHasFiniteProducts (eta R X) (eta R Y)) =
      D.comp a2 (pm cc.toHasFiniteProducts (eta R X) (eta R Y))) : a1 = a2 := by
  apply factorL_uniq R cc hEI
  apply factorR_uniq R cc hEI
  rw [cassoc, cassoc, ← pm_split, h]

theorem pfp_of_ei (hEI : IsExponentialIdeal R cc) :
    PreservesBinProd R.refl cc.toHasFiniteProducts := by
  intro X Y Z f g
  have hθ : D.comp ((cc.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))).lift
      (R.incl.map (R.refl.map (cc.prod X Y).fst)) (R.incl.map (R.refl.map (cc.prod X Y).snd)))
      (eta R (cc.prod X Y).obj) = pm cc.toHasFiniteProducts (eta R X) (eta R Y) := by
    rw [bp_lift_comp, ← eta_nat, ← eta_nat]; rfl
  obtain ⟨ψ, hψ⟩ := fac2_ex R cc hEI (W := R.refl.obj (cc.prod X Y).obj) (eta R (cc.prod X Y).obj)
  have h1 : D.comp ψ ((cc.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))).lift
      (R.incl.map (R.refl.map (cc.prod X Y).fst)) (R.incl.map (R.refl.map (cc.prod X Y).snd))) =
      D.id _ := uniq_i R (by rw [cassoc, hθ, hψ, D.id_comp])
  have h2 : D.comp ((cc.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))).lift
      (R.incl.map (R.refl.map (cc.prod X Y).fst)) (R.incl.map (R.refl.map (cc.prod X Y).snd))) ψ =
      D.id _ := by
    apply (cc.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))).uniq
    · apply fac2_uniq R cc hEI
      rw [D.comp_id, cassoc, cassoc, hψ, hθ]
    · apply fac2_uniq R cc hEI
      rw [D.comp_id, cassoc, cassoc, hψ, hθ]
  refine ⟨pre R (D.comp ψ ((cc.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))).lift
    (R.incl.map f) (R.incl.map g))), ⟨?_, ?_⟩, ?_⟩
  · apply faithful R
    rw [R.incl.map_comp, pre_spec, ← (cc.prod (R.incl.obj (R.refl.obj X))
      (R.incl.obj (R.refl.obj Y))).fst_lift (R.incl.map (R.refl.map (cc.prod X Y).fst))
      (R.incl.map (R.refl.map (cc.prod X Y).snd)), cassoc, D.comp_assoc _ ψ, h2, D.id_comp,
      (cc.prod _ _).fst_lift]
  · apply faithful R
    rw [R.incl.map_comp, pre_spec, ← (cc.prod (R.incl.obj (R.refl.obj X))
      (R.incl.obj (R.refl.obj Y))).snd_lift (R.incl.map (R.refl.map (cc.prod X Y).fst))
      (R.incl.map (R.refl.map (cc.prod X Y).snd)), cassoc, D.comp_assoc _ ψ, h2, D.id_comp,
      (cc.prod _ _).snd_lift]
  · intro h' hf hg
    apply faithful R
    rw [pre_spec]
    have : D.comp ((cc.prod (R.incl.obj (R.refl.obj X)) (R.incl.obj (R.refl.obj Y))).lift
        (R.incl.map (R.refl.map (cc.prod X Y).fst)) (R.incl.map (R.refl.map (cc.prod X Y).snd)))
        (R.incl.map h') = (cc.prod _ _).lift (R.incl.map f) (R.incl.map g) := by
      apply (cc.prod _ _).uniq
      · rw [(cc.prod _ _).fst_lift, D.comp_assoc, (cc.prod _ _).fst_lift, ← R.incl.map_comp, hf]
      · rw [(cc.prod _ _).snd_lift, D.comp_assoc, (cc.prod _ _).snd_lift, ← R.incl.map_comp, hg]
    rw [← D.id_comp (R.incl.map h'), ← h1, cassoc, this]

theorem ei_of_pfp (hP : PreservesBinProd R.refl cc.toHasFiniteProducts) :
    IsExponentialIdeal R cc := by
  intro X Y
  obtain ⟨h, ⟨ha, hb⟩, -⟩ := hP (cc.exp X (R.incl.obj Y)).obj X
    (R.refl.obj (cc.prod (R.incl.obj (R.refl.obj (cc.exp X (R.incl.obj Y)).obj))
      (R.incl.obj (R.refl.obj X))).obj)
    ((R.adj.homEquiv _ _).symm (cc.prod _ _).fst) ((R.adj.homEquiv _ _).symm (cc.prod _ _).snd)
  obtain ⟨h0, -, huniq⟩ := hP (cc.exp X (R.incl.obj Y)).obj X
    (R.refl.obj (cc.prod (cc.exp X (R.incl.obj Y)).obj X).obj)
    (R.refl.map (cc.prod _ _).fst) (R.refl.map (cc.prod _ _).snd)
  have hm : E.comp h (R.refl.map (pm cc.toHasFiniteProducts (eta R (cc.exp X (R.incl.obj Y)).obj)
      (eta R X))) = E.id _ := by
    have e1 := huniq (E.comp h (R.refl.map (pm cc.toHasFiniteProducts
      (eta R (cc.exp X (R.incl.obj Y)).obj) (eta R X)))) (by
        rw [E.comp_assoc, ha]; apply ext_unit R
        rw [R.incl.map_comp, cassoc, ← eta_nat, D.comp_assoc, symm_spec, ← eta_nat, pm,
          (cc.prod _ _).fst_lift]) (by
        rw [E.comp_assoc, hb]; apply ext_unit R
        rw [R.incl.map_comp, cassoc, ← eta_nat, D.comp_assoc, symm_spec, ← eta_nat, pm,
          (cc.prod _ _).snd_lift])
    have e2 := huniq (E.id _) (E.comp_id _) (E.comp_id _)
    exact e1.trans e2.symm
  refine ret_essImage R ((cc.exp X (R.incl.obj Y)).curry
    (D.comp (D.comp (R.incl.map (E.comp ((R.adj.homEquiv _ _).symm (cc.exp X (R.incl.obj Y)).eval) h))
      (eta R _)) (pm cc.toHasFiniteProducts (D.id _) (eta R X)))) ?_
  rw [← curry_nat, ← cc_eta cc (D.id _)]
  congr 1
  rw [unc, pm_id, D.comp_id, cassoc, pm_comp, D.id_comp, D.comp_id, cassoc, eta_nat,
    D.comp_assoc, ← R.incl.map_comp, cassoc E, hm, E.comp_id, symm_spec]

theorem day (R : ReflectiveSubcat E D) (cc : CartesianClosed D) :
    PreservesFiniteProducts R.refl cc.toHasFiniteProducts ↔ IsExponentialIdeal R cc :=
  ⟨fun h => ei_of_pfp R cc h.2, fun h => ⟨pres_term R _, pfp_of_ei R cc h⟩⟩

end Day

end OMA.S_mo_106302

namespace OMA.S_mo_106302

section Ex3

/-- constant presheaf on the arrow -/
def constA (X : Type) : PshObj ArrowSmallCat :=
  ⟨fun _ => X, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩

def inclA : Functor SetCat.{0} (PshCat ArrowSmallCat) where
  obj X := constA X
  map f := ⟨fun _ x => f x, fun _ _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def reflA : Functor (PshCat ArrowSmallCat) SetCat.{0} where
  obj P := P.obj false
  map α := α.app false
  map_id _ := rfl
  map_comp _ _ := rfl

def homA (c : Bool) : ArrowSmallCat.Hom false c := ⟨Or.inl rfl⟩

def adjA : Adjunction reflA inclA where
  homEquiv P Y :=
    { toFun := fun g => ⟨fun c x => g (P.map (homA c) x), fun {a b} f x => by
        show g (P.map (homA a) (P.map f x)) = g (P.map (homA b) x)
        exact congrArg g (P.map_comp f (homA a) x).symm⟩
      invFun := fun α => α.app false
      left_inv := fun g => by
        funext x
        show g (P.map (ArrowSmallCat.id false) x) = g x
        exact congrArg g (P.map_id x)
      right_inv := fun α => natTrans_ext (fun c x => α.nat (homA c) x) }
  naturality_left f g := natTrans_ext (fun c x => congrArg g (f.nat (homA c) x))
  naturality_right _ _ := rfl

def RA : ReflectiveSubcat SetCat.{0} (PshCat ArrowSmallCat) where
  incl := inclA
  refl := reflA
  adj := adjA
  ff := ⟨fun f g h => funext (fun x => congrFun (congrFun (congrArg NatTrans.app h) false) x),
    fun g => ⟨g.app false, natTrans_ext (fun c x => by
      cases c
      · rfl
      · exact g.nat (homA true) x)⟩⟩

theorem conj3 : ∃ R : ReflectiveSubcat SetCat.{0} (PshCat ArrowSmallCat),
      PreservesFiniteProducts R.refl (PshCC ArrowSmallCat).toHasFiniteProducts ∧
      IsExponentialIdeal R (PshCC ArrowSmallCat) := by
  have hP : PreservesFiniteProducts RA.refl (PshCC ArrowSmallCat).toHasFiniteProducts := by
    refine ⟨pres_term RA _, ?_⟩
    intro X Y Z f g
    refine ⟨fun z => (f z, g z), ⟨rfl, rfl⟩, fun h' hf hg => ?_⟩
    funext z
    exact Prod.ext (congrFun hf z) (congrFun hg z)
  exact ⟨RA, hP, (day RA _).1 hP⟩

end Ex3

section Ex4

def trivZ (X : Type) : PshObj Z2SmallCat :=
  ⟨fun _ => X, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩

def inclZ : Functor SetCat.{0} (PshCat Z2SmallCat) where
  obj X := trivZ X
  map f := ⟨fun _ x => f x, fun _ _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def orb (P : PshObj Z2SmallCat) : Type :=
  Quot (fun x y : P.obj PUnit.unit => y = P.map (a := PUnit.unit) (b := PUnit.unit) true x)

def reflZ : Functor (PshCat Z2SmallCat) SetCat.{0} where
  obj P := orb P
  map {P Q} α := Quot.map (α.app PUnit.unit) (fun x y h => by
    subst h; exact α.nat true x)
  map_id P := by funext q; induction q using Quot.ind; rfl
  map_comp _ _ := by funext q; induction q using Quot.ind; rfl

theorem orb_eq (P : PshObj Z2SmallCat) (f : Bool) (x : P.obj PUnit.unit) :
    (Quot.mk _ (P.map (a := PUnit.unit) (b := PUnit.unit) f x) : orb P) = Quot.mk _ x := by
  cases f
  · exact congrArg _ (P.map_id x)
  · exact (Quot.sound (r := fun x y : P.obj PUnit.unit =>
      y = P.map (a := PUnit.unit) (b := PUnit.unit) true x) (a := x) rfl).symm

def adjZ : Adjunction reflZ inclZ where
  homEquiv P Y :=
    { toFun := fun g => ⟨fun _ x => g (Quot.mk _ x), fun f x => congrArg g (orb_eq P f x)⟩
      invFun := fun α => Quot.lift (α.app PUnit.unit) (fun x y h => by
        subst h; exact (α.nat true x).symm)
      left_inv := fun g => by funext q; induction q using Quot.ind; rfl
      right_inv := fun α => natTrans_ext (fun _ _ => rfl) }
  naturality_left _ _ := natTrans_ext (fun _ _ => rfl)
  naturality_right _ _ := rfl

def RZ : ReflectiveSubcat SetCat.{0} (PshCat Z2SmallCat) where
  incl := inclZ
  refl := reflZ
  adj := adjZ
  ff := ⟨fun f g h => funext (fun x =>
      congrFun (congrFun (congrArg NatTrans.app h) PUnit.unit) x),
    fun g => ⟨g.app PUnit.unit, natTrans_ext (fun _ _ => rfl)⟩⟩

def freeZ : PshObj Z2SmallCat :=
  ⟨fun _ => Bool, fun b x => xor b x, fun x => by cases x <;> rfl,
    fun g f x => by cases g <;> cases f <;> cases x <;> rfl⟩

theorem conj4 : ∃ R : ReflectiveSubcat SetCat.{0} (PshCat Z2SmallCat),
      ¬ PreservesFiniteProducts R.refl (PshCC Z2SmallCat).toHasFiniteProducts ∧
      ¬ IsExponentialIdeal R (PshCC Z2SmallCat) := by
  have hnP : ¬ PreservesFiniteProducts RZ.refl (PshCC Z2SmallCat).toHasFiniteProducts := by
    intro h
    obtain ⟨h0, -, hu⟩ := h.2 freeZ freeZ PUnit (fun _ => Quot.mk _ false) (fun _ => Quot.mk _ false)
    have hft : (Quot.mk _ true : orb freeZ) = Quot.mk _ false := (Quot.sound (r := fun x y : Bool =>
      y = freeZ.map (a := PUnit.unit) (b := PUnit.unit) true x) (a := false) (b := true) rfl).symm
    have e1 := hu (fun _ => Quot.mk _ (false, false)) rfl rfl
    have e2 := hu (fun _ => Quot.mk _ (false, true)) rfl (by funext _; exact hft)
    have e3 := congrFun (e1.trans e2.symm) PUnit.unit
    have e4 := congrArg (Quot.lift (fun p : Bool × Bool => xor p.1 p.2) (fun x y hxy => by
      subst hxy; cases x with | mk a b => cases a <;> cases b <;> rfl)) e3
    exact Bool.false_ne_true e4
  exact ⟨RZ, hnP, fun hEI => hnP ((day RZ _).2 hEI)⟩

end Ex4

end OMA.S_mo_106302

namespace OMA.S_mo_106302

universe v

section Fwd
variable {E : Cat.{v}} {C : SmallCat.{v}} (R : ReflectiveSubcat E (PshCat C))

/-- limit presheaf -/
def limP {J : SmallCat.{v}} (Dg : Diagram J E) : (PshCat C).Obj where
  obj c := {s : ∀ j, (R.incl.obj (Dg.obj j)).obj c //
    ∀ {a b} (f : J.Hom a b), (R.incl.map (Dg.map f)).app c (s a) = s b}
  map f s := ⟨fun j => (R.incl.obj (Dg.obj j)).map f (s.1 j), fun g => by
    rw [(R.incl.map (Dg.map g)).nat, s.2]⟩
  map_id s := Subtype.ext (funext fun j => (R.incl.obj (Dg.obj j)).map_id _)
  map_comp g f s := Subtype.ext (funext fun j => (R.incl.obj (Dg.obj j)).map_comp g f _)

/-- limit projections in presheaves -/
def limπ {J : SmallCat.{v}} (Dg : Diagram J E) (j : J.Obj) :
    (PshCat C).Hom (limP R Dg) (R.incl.obj (Dg.obj j)) :=
  ⟨fun _ s => s.1 j, fun _ _ => rfl⟩

/-- limit projections in E -/
noncomputable def limp {J : SmallCat.{v}} (Dg : Diagram J E) (j : J.Obj) :
    E.Hom (R.refl.obj (limP R Dg)) (Dg.obj j) :=
  (R.adj.homEquiv _ _).symm (limπ R Dg j)

theorem limp_comm {J : SmallCat.{v}} (Dg : Diagram J E) {a b : J.Obj} (f : J.Hom a b) :
    E.comp (Dg.map f) (limp R Dg a) = limp R Dg b := by
  apply ext_unit R
  rw [R.incl.map_comp, cassoc, limp, limp, symm_spec, symm_spec]
  exact natTrans_ext (fun c s => s.2 f)

/-- retraction for the limit -/
noncomputable def limr {J : SmallCat.{v}} (Dg : Diagram J E) :
    (PshCat C).Hom (R.incl.obj (R.refl.obj (limP R Dg))) (limP R Dg) :=
  ⟨fun c z => ⟨fun j => (R.incl.map (limp R Dg j)).app c z, fun f => by
    have := congrArg (fun α : (PshCat C).Hom _ _ => α.app c z)
      (congrArg R.incl.map (limp_comm R Dg f))
    rw [R.incl.map_comp] at this
    exact this⟩,
   fun f z => Subtype.ext (funext fun j => (R.incl.map (limp R Dg j)).nat f z)⟩

theorem limr_spec {J : SmallCat.{v}} (Dg : Diagram J E) :
    (PshCat C).comp (limr R Dg) (eta R _) = (PshCat C).id _ :=
  natTrans_ext fun c s => Subtype.ext (funext fun j =>
    congrArg (fun α : (PshCat C).Hom _ _ => α.app c s) (symm_spec R (limπ R Dg j)))

/-- limit lift in presheaves -/
def limℓ {J : SmallCat.{v}} (Dg : Diagram J E) (Z : E.Obj) (π : ∀ j, E.Hom Z (Dg.obj j))
    (hπ : ∀ {a b} (f : J.Hom a b), E.comp (Dg.map f) (π a) = π b) :
    (PshCat C).Hom (R.incl.obj Z) (limP R Dg) :=
  ⟨fun c z => ⟨fun j => (R.incl.map (π j)).app c z, fun f => by
      have := congrArg (fun α : (PshCat C).Hom _ _ => α.app c z) (congrArg R.incl.map (hπ f))
      rw [R.incl.map_comp] at this; exact this⟩,
    fun f z => Subtype.ext (funext fun j => (R.incl.map (π j)).nat f z)⟩

/-- the limit cone -/
noncomputable def limCone {J : SmallCat.{v}} (Dg : Diagram J E) : LimitCone Dg where
  apex := R.refl.obj (limP R Dg)
  proj := limp R Dg
  comm := limp_comm R Dg
  lift Z π hπ := pre R ((PshCat C).comp (eta R _) (limℓ R Dg Z π hπ))
  proj_lift Z π hπ j := by
    apply faithful R
    rw [R.incl.map_comp, pre_spec, (PshCat C).comp_assoc, limp, symm_spec]
    exact natTrans_ext fun _ _ => rfl
  uniq Z u w h := by
    apply faithful R
    rw [← (PshCat C).id_comp (R.incl.map u), ← (PshCat C).id_comp (R.incl.map w),
      ← ret_iso R _ (limr_spec R Dg), cassoc, cassoc]
    congr 1
    exact natTrans_ext fun c z => Subtype.ext (funext fun j => by
      have := congrArg (fun α : (PshCat C).Hom _ _ => α.app c z) (congrArg R.incl.map (h j))
      rw [R.incl.map_comp, R.incl.map_comp] at this; exact this)

/-- colimit relation -/
def colRel {J : SmallCat.{v}} (Dg : Diagram J E) (c : C.Obj)
    (a b : Σ j, (R.incl.obj (Dg.obj j)).obj c) : Prop :=
  ∃ f : J.Hom a.1 b.1, b.2 = (R.incl.map (Dg.map f)).app c a.2

/-- colimit presheaf -/
def colP {J : SmallCat.{v}} (Dg : Diagram J E) : (PshCat C).Obj where
  obj c := Quot (colRel R Dg c)
  map f := Quot.map (fun s => ⟨s.1, (R.incl.obj (Dg.obj s.1)).map f s.2⟩)
    (fun a b ⟨g, hg⟩ => ⟨g, by rw [hg, (R.incl.map (Dg.map g)).nat]⟩)
  map_id q := by
    induction q using Quot.ind with
    | mk s =>
      exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq ((R.incl.obj (Dg.obj s.1)).map_id s.2)))
  map_comp g f q := by
    induction q using Quot.ind with
    | mk s =>
      exact congrArg (Quot.mk _)
        (Sigma.ext rfl (heq_of_eq ((R.incl.obj (Dg.obj s.1)).map_comp g f s.2)))

/-- colimit injections in presheaves -/
def colι {J : SmallCat.{v}} (Dg : Diagram J E) (j : J.Obj) :
    (PshCat C).Hom (R.incl.obj (Dg.obj j)) (colP R Dg) :=
  ⟨fun c x => Quot.mk (colRel R Dg c) ⟨j, x⟩, fun _ _ => rfl⟩

/-- colimit descent in presheaves -/
def colt {J : SmallCat.{v}} (Dg : Diagram J E) (Z : E.Obj) (ι : ∀ j, E.Hom (Dg.obj j) Z)
    (hι : ∀ {a b} (f : J.Hom a b), E.comp (ι b) (Dg.map f) = ι a) :
    (PshCat C).Hom (colP R Dg) (R.incl.obj Z) :=
  ⟨fun c => Quot.lift (fun s => (R.incl.map (ι s.1)).app c s.2) (fun a b ⟨g, hg⟩ => by
    show (R.incl.map (ι a.1)).app c a.2 = (R.incl.map (ι b.1)).app c b.2
    rw [hg]
    have := congrArg (fun α : (PshCat C).Hom _ _ => α.app c a.2) (congrArg R.incl.map (hι g))
    rw [R.incl.map_comp] at this
    exact this.symm),
   fun f q => by
    induction q using Quot.ind with
    | mk s => exact (R.incl.map (ι s.1)).nat f s.2⟩

/-- the colimit cocone -/
noncomputable def colCocone {J : SmallCat.{v}} (Dg : Diagram J E) : ColimitCocone Dg where
  apex := R.refl.obj (colP R Dg)
  inj j := pre R ((PshCat C).comp (eta R _) (colι R Dg j))
  comm {j k} f := by
    apply faithful R
    rw [R.incl.map_comp, pre_spec, pre_spec, cassoc]
    congr 1
    exact natTrans_ext fun c x => (Quot.sound (r := colRel R Dg c) (a := ⟨j, x⟩) ⟨f, rfl⟩).symm
  desc Z ι hι := (R.adj.homEquiv _ _).symm (colt R Dg Z ι hι)
  desc_inj Z ι hι j := by
    apply faithful R
    rw [R.incl.map_comp, pre_spec, (PshCat C).comp_assoc, symm_spec]
    exact natTrans_ext fun _ _ => rfl
  uniq Z u w h := by
    apply ext_unit R
    exact natTrans_ext fun c q => by
      induction q using Quot.ind with
      | mk s =>
        have := congrArg (fun α : (PshCat C).Hom _ _ => α.app c s.2) (congrArg R.incl.map (h s.1))
        rw [R.incl.map_comp, R.incl.map_comp, pre_spec] at this
        exact this

end Fwd

end OMA.S_mo_106302

namespace OMA.S_mo_106302

universe v

section Fwd2
variable {E : Cat.{v}} {C : SmallCat.{v}} (R : ReflectiveSubcat E (PshCat C))

/-- terminal in E -/
noncomputable def termE : Terminal E where
  obj := R.refl.obj (PshTerm C).obj
  toTerm Z := Classical.choose (pres_term R (PshTerm C) Z)
  uniq {Z} f g := (Classical.choose_spec (pres_term R (PshTerm C) Z) f).trans
    (Classical.choose_spec (pres_term R (PshTerm C) Z) g).symm

/-- products in E -/
noncomputable abbrev prodE (X Y : E.Obj) : BinProd E X Y where
  obj := R.refl.obj ((PshCC C).prod (R.incl.obj X) (R.incl.obj Y)).obj
  fst := (R.adj.homEquiv _ _).symm ((PshCC C).prod _ _).fst
  snd := (R.adj.homEquiv _ _).symm ((PshCC C).prod _ _).snd
  lift f g := pre R ((PshCat C).comp (eta R _)
    (((PshCC C).prod _ _).lift (R.incl.map f) (R.incl.map g)))
  fst_lift f g := by
    apply faithful R
    rw [R.incl.map_comp, pre_spec, (PshCat C).comp_assoc, symm_spec, ((PshCC C).prod _ _).fst_lift]
  snd_lift f g := by
    apply faithful R
    rw [R.incl.map_comp, pre_spec, (PshCat C).comp_assoc, symm_spec, ((PshCC C).prod _ _).snd_lift]
  uniq h1 h2 e1 e2 := by
    apply faithful R
    have hr : (PshCat C).comp (((PshCC C).prod (R.incl.obj X) (R.incl.obj Y)).lift
        (R.incl.map ((R.adj.homEquiv _ _).symm ((PshCC C).prod (R.incl.obj X) (R.incl.obj Y)).fst))
        (R.incl.map ((R.adj.homEquiv _ _).symm ((PshCC C).prod (R.incl.obj X) (R.incl.obj Y)).snd)))
        (eta R _) = (PshCat C).id _ := by
      rw [bp_lift_comp, symm_spec, symm_spec, bp_lift_id]
    rw [← (PshCat C).id_comp (R.incl.map h1), ← (PshCat C).id_comp (R.incl.map h2),
      ← ret_iso R _ hr, cassoc, cassoc, bp_lift_comp, bp_lift_comp, ← R.incl.map_comp,
      ← R.incl.map_comp, ← R.incl.map_comp, ← R.incl.map_comp, e1, e2]

theorem prodE_lift {X Y W : E.Obj} (f : E.Hom W X) (g : E.Hom W Y) :
    R.incl.map ((prodE R X Y).lift f g) = (PshCat C).comp (eta R _)
      (((PshCC C).prod _ _).lift (R.incl.map f) (R.incl.map g)) := pre_spec R _

theorem prodE_fst (X Y : E.Obj) :
    (PshCat C).comp (R.incl.map (prodE R X Y).fst) (eta R _) = ((PshCC C).prod _ _).fst :=
  symm_spec R _

theorem prodE_snd (X Y : E.Obj) :
    (PshCat C).comp (R.incl.map (prodE R X Y).snd) (eta R _) = ((PshCC C).prod _ _).snd :=
  symm_spec R _

/-- finite products in E -/
noncomputable abbrev fpE : HasFiniteProducts E := ⟨termE R, prodE R⟩

variable (hEI : IsExponentialIdeal R (PshCC C))

/-- retraction onto the exponential -/
noncomputable def expR (X Y : E.Obj) :
    (PshCat C).Hom (R.incl.obj (R.refl.obj ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).obj))
      ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).obj :=
  Classical.choose (essImage_ret R (hEI (R.incl.obj X) Y))

theorem expR_spec (X Y : E.Obj) :
    (PshCat C).comp (expR R hEI X Y) (eta R _) = (PshCat C).id _ :=
  Classical.choose_spec (essImage_ret R (hEI (R.incl.obj X) Y))

/-- evaluation in E -/
noncomputable def evalE (X Y : E.Obj) :
    E.Hom (prodE R (R.refl.obj ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).obj) X).obj Y :=
  (R.adj.homEquiv _ _).symm ((PshCat C).comp ((PshCC C).exp _ _).eval
    (pm (PshCC C).toHasFiniteProducts (expR R hEI X Y) ((PshCat C).id _)))

/-- currying in E -/
noncomputable def curryE (X Y : E.Obj) {W : E.Obj} (f : E.Hom (prodE R W X).obj Y) :
    E.Hom W (R.refl.obj ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).obj) :=
  pre R ((PshCat C).comp (eta R _)
    (((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).curry ((PshCat C).comp (R.incl.map f) (eta R _))))

theorem ev_lift (X Y : E.Obj) {W : E.Obj}
    (a : E.Hom W (R.refl.obj ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).obj)) :
    (PshCat C).comp (R.incl.map (E.comp (evalE R hEI X Y)
      ((prodE R _ X).lift (E.comp a (prodE R W X).fst) (prodE R W X).snd))) (eta R _) =
    (PshCat C).comp ((PshCC C).exp _ _).eval (((PshCC C).prod _ _).lift
      ((PshCat C).comp ((PshCat C).comp (expR R hEI X Y) (R.incl.map a)) ((PshCC C).prod _ _).fst)
      ((PshCC C).prod _ _).snd) := by
  rw [R.incl.map_comp, prodE_lift, cassoc, cassoc, (PshCat C).comp_assoc (R.incl.map (evalE R hEI X Y)),
    evalE, symm_spec, cassoc, bp_lift_comp, pm_lift, R.incl.map_comp, cassoc, prodE_fst, prodE_snd,
    (PshCat C).id_comp, (PshCat C).comp_assoc]

/-- exponentials in E -/
noncomputable def expE (X Y : E.Obj) : Exponential E (fpE R) X Y where
  obj := R.refl.obj ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).obj
  eval := evalE R hEI X Y
  curry f := curryE R X Y f
  beta f := by
    apply ext_unit R
    have := ev_lift R hEI X Y (curryE R X Y f)
    have hc : (PshCat C).comp (expR R hEI X Y) (R.incl.map (curryE R X Y f)) =
        ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).curry
          ((PshCat C).comp (R.incl.map f) (eta R _)) := by
      rw [curryE, pre_spec, (PshCat C).comp_assoc, expR_spec, (PshCat C).id_comp]
    rw [hc, ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).beta] at this
    exact this
  eta g := by
    apply faithful R
    have := ev_lift R hEI X Y g
    show R.incl.map (curryE R X Y _) = _
    rw [curryE, pre_spec, this, ((PshCC C).exp (R.incl.obj X) (R.incl.obj Y)).eta,
      (PshCat C).comp_assoc, ret_iso R _ (expR_spec R hEI X Y), (PshCat C).id_comp]

/-- cartesian closed structure on E -/
noncomputable def cccE : CartesianClosed E where
  term := termE R
  prod := prodE R
  exp X Y := expE R hEI X Y

end Fwd2

end OMA.S_mo_106302

namespace OMA.S_mo_106302

universe v

section Dense
variable {E : Cat.{v}} {C : SmallCat.{v}} (R : ReflectiveSubcat E (PshCat C))

/-- Yoneda on morphisms -/
def yh {a b : C.Obj} (f : C.Hom a b) : (PshCat C).Hom (YonedaObj C a) (YonedaObj C b) :=
  ⟨fun _ k => C.comp f k, fun g k => C.comp_assoc f k g⟩

/-- Yoneda element -/
def xhat (X : (PshCat C).Obj) {c : C.Obj} (x : X.obj c) : (PshCat C).Hom (YonedaObj C c) X :=
  ⟨fun _ k => X.map k x, fun g k => X.map_comp k g x⟩

/-- dense family -/
def inclY (c : C.Obj) : E.Obj := R.refl.obj (YonedaObj C c)

theorem symm_xhat_map {a b : C.Obj} {X : E.Obj} (w : E.Hom (R.refl.obj (YonedaObj C b)) X)
    (f : C.Hom a b) :
    (R.adj.homEquiv _ _).symm (xhat (R.incl.obj X) ((R.adj.homEquiv _ _ w).app a f)) =
      E.comp w (R.refl.map (yh f)) := by
  refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (R.adj.naturality_left (yh f) w).symm)
  exact natTrans_ext fun d k => ((R.adj.homEquiv _ _ w).nat k f).symm

/-- the comparison function -/
noncomputable def bfun {X Y : E.Obj}
    (g : (PshCat (FullSubcat E (inclY R))).Hom ((NerveFunctor E (inclY R)).obj X)
      ((NerveFunctor E (inclY R)).obj Y)) (c : C.Obj) (x : (R.incl.obj X).obj c) :
    (R.incl.obj Y).obj c :=
  (R.adj.homEquiv _ _ (g.app c ((R.adj.homEquiv _ _).symm (xhat _ x)))).app c (C.id c)

theorem bfun_key {X Y : E.Obj}
    (g : (PshCat (FullSubcat E (inclY R))).Hom ((NerveFunctor E (inclY R)).obj X)
      ((NerveFunctor E (inclY R)).obj Y)) {a b : C.Obj}
    (w : E.Hom (R.refl.obj (YonedaObj C b)) X) (f : C.Hom a b) :
    bfun R g a ((R.adj.homEquiv _ _ w).app a f) = (R.adj.homEquiv _ _ (g.app b w)).app a f := by
  have hg : g.app a (E.comp w (R.refl.map (yh f))) = E.comp (g.app b w) (R.refl.map (yh f)) :=
    g.nat (R.refl.map (yh f)) w
  exact ((congrArg (fun t => (R.adj.homEquiv (YonedaObj C a) Y (g.app a t)).app a (C.id a))
    (symm_xhat_map R w f)).trans
    (congrArg (fun t => (R.adj.homEquiv (YonedaObj C a) Y t).app a (C.id a)) hg)).trans
    ((congrArg (fun t : (PshCat C).Hom _ _ => t.app a (C.id a))
      (R.adj.naturality_left (yh f) (g.app b w))).trans
      (congrArg (fun k => (R.adj.homEquiv (YonedaObj C b) Y (g.app b w)).app a k) (C.comp_id f)))

/-- the comparison natural transformation -/
noncomputable def betaN {X Y : E.Obj}
    (g : (PshCat (FullSubcat E (inclY R))).Hom ((NerveFunctor E (inclY R)).obj X)
      ((NerveFunctor E (inclY R)).obj Y)) : (PshCat C).Hom (R.incl.obj X) (R.incl.obj Y) :=
  ⟨bfun R g, fun {a b} f x => by
    have e : (R.incl.obj X).map f x =
        (R.adj.homEquiv _ _ ((R.adj.homEquiv (YonedaObj C b) X).symm (xhat _ x))).app a f :=
      (congrArg (fun α : (PshCat C).Hom (YonedaObj C b) (R.incl.obj X) => α.app a f)
        (Equiv.apply_symm_apply (R.adj.homEquiv (YonedaObj C b) X) (xhat (R.incl.obj X) x))).symm
    have h2 := (R.adj.homEquiv _ _ (g.app b ((R.adj.homEquiv _ _).symm (xhat _ x)))).nat f (C.id b)
    exact (congrArg (bfun R g a) e).trans ((bfun_key R g _ f).trans
      ((congrArg (fun k => (R.adj.homEquiv (YonedaObj C b) Y
        (g.app b ((R.adj.homEquiv _ _).symm (xhat _ x)))).app a k) (C.id_comp f)).symm.trans h2))⟩

/-- the dense subcategory -/
noncomputable def denseE : SmallDenseSubcat E where
  G := C.Obj
  incl := inclY R
  dense := ⟨fun {X Y} u w h => by
      apply faithful R
      apply natTrans_ext
      intro c x
      have h1 := congrFun (congrFun (congrArg NatTrans.app h) c)
        ((R.adj.homEquiv _ _).symm (xhat (R.incl.obj X) x))
      have e : ∀ t : E.Hom X Y, (R.adj.homEquiv _ _ (E.comp t
          ((R.adj.homEquiv _ _).symm (xhat (R.incl.obj X) x)))).app c (C.id c) =
          (R.incl.map t).app c x := by
        intro t
        exact ((congrArg (fun α : (PshCat C).Hom (YonedaObj C c) (R.incl.obj Y) => α.app c (C.id c))
          (R.adj.naturality_right t ((R.adj.homEquiv (YonedaObj C c) X).symm
            (xhat (R.incl.obj X) x)))).trans
          (congrArg (fun α : (PshCat C).Hom (YonedaObj C c) (R.incl.obj X) =>
              ((PshCat C).comp (R.incl.map t) α).app c (C.id c))
            (Equiv.apply_symm_apply (R.adj.homEquiv (YonedaObj C c) X) (xhat (R.incl.obj X) x)))).trans
          (congrArg ((R.incl.map t).app c) ((R.incl.obj X).map_id x))
      have h1' : E.comp u ((R.adj.homEquiv _ _).symm (xhat (R.incl.obj X) x)) =
          E.comp w ((R.adj.homEquiv _ _).symm (xhat (R.incl.obj X) x)) := h1
      exact (e u).symm.trans ((congrArg (fun t : E.Hom (R.refl.obj (YonedaObj C c)) Y =>
        (R.adj.homEquiv (YonedaObj C c) Y t).app c (C.id c)) h1').trans (e w)),
    fun {X Y} g => ⟨pre R (betaN R g), natTrans_ext fun c w => by
      apply (R.adj.homEquiv _ _).injective
      exact (R.adj.naturality_right _ _).trans
        ((congrArg (fun α : (PshCat C).Hom _ _ => (PshCat C).comp α (R.adj.homEquiv _ _ w))
          (pre_spec R (betaN R g))).trans (natTrans_ext fun d k => bfun_key R g w k))⟩⟩

theorem fwd (hP : PreservesFiniteProducts R.refl (PshCC C).toHasFiniteProducts) :
    Nonempty (HasSmallLimits E × HasSmallColimits E × CartesianClosed E × SmallDenseSubcat E) :=
  ⟨⟨fun _ Dg => limCone R Dg, fun _ Dg => colCocone R Dg, cccE R ((day R _).1 hP), denseE R⟩⟩

end Dense

end OMA.S_mo_106302

namespace OMA.S_mo_106302

universe v

section Bwd
variable {E : Cat.{v}} (cols : HasSmallColimits E) (dn : SmallDenseSubcat E)

/-- category of elements -/
def elCat (P : (PshCat (FullSubcat E dn.incl)).Obj) : SmallCat.{v} where
  Obj := Σ g : dn.G, P.obj g
  Hom a b := {f : E.Hom (dn.incl a.1) (dn.incl b.1) // P.map f b.2 = a.2}
  id a := ⟨E.id _, P.map_id a.2⟩
  comp g f := ⟨E.comp g.1 f.1, (P.map_comp g.1 f.1 _).trans ((congrArg (P.map f.1) g.2).trans f.2)⟩
  id_comp f := Subtype.ext (E.id_comp f.1)
  comp_id f := Subtype.ext (E.comp_id f.1)
  comp_assoc h g f := Subtype.ext (E.comp_assoc h.1 g.1 f.1)

/-- diagram of elements -/
def elD (P : (PshCat (FullSubcat E dn.incl)).Obj) : Diagram (elCat dn P) E where
  obj a := dn.incl a.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- realization colimit -/
noncomputable def colE (P : (PshCat (FullSubcat E dn.incl)).Obj) : ColimitCocone (elD dn P) :=
  cols _ (elD dn P)

theorem inj_comp (P : (PshCat (FullSubcat E dn.incl)).Obj) {a b : dn.G}
    (f : E.Hom (dn.incl a) (dn.incl b)) (y : P.obj b) :
    E.comp ((colE cols dn P).inj ⟨b, y⟩) f = (colE cols dn P).inj ⟨a, P.map f y⟩ :=
  (colE cols dn P).comm (a := ⟨a, P.map f y⟩) (b := ⟨b, y⟩) ⟨f, rfl⟩

theorem inj_congr (P : (PshCat (FullSubcat E dn.incl)).Obj) {g : dn.G} {y y' : P.obj g}
    (e : y = y') : (colE cols dn P).inj ⟨g, y⟩ = (colE cols dn P).inj ⟨g, y'⟩ := by
  subst e; rfl

theorem reflB_compat {P Q : (PshCat (FullSubcat E dn.incl)).Obj}
    (α : (PshCat (FullSubcat E dn.incl)).Hom P Q) : ∀ {a b : (elCat dn P).Obj}
    (f : (elCat dn P).Hom a b), E.comp ((colE cols dn Q).inj ⟨b.1, α.app b.1 b.2⟩)
      ((elD dn P).map f) = (colE cols dn Q).inj ⟨a.1, α.app a.1 a.2⟩ :=
  fun {a b} f => (inj_comp cols dn Q f.1 (α.app b.1 b.2)).trans
      (inj_congr cols dn Q ((α.nat f.1 b.2).symm.trans (congrArg (α.app a.1) f.2)))

/-- the reflector -/
noncomputable abbrev reflB : Functor (PshCat (FullSubcat E dn.incl)) E where
  obj P := (colE cols dn P).apex
  map {P Q} α := (colE cols dn P).desc _ (fun a => (colE cols dn Q).inj ⟨a.1, α.app a.1 a.2⟩)
    (reflB_compat cols dn α)
  map_id P := (colE cols dn P).uniq _ _ _ (fun j => ((colE cols dn P).desc_inj _ _ _ j).trans
    (E.id_comp _).symm)
  map_comp {P Q _} _ α := (colE cols dn P).uniq _ _ _ (fun j =>
    ((colE cols dn P).desc_inj _ _ _ j).trans <| Eq.symm <| (cassoc E _ _ _).trans <|
      (congrArg (E.comp _) ((colE cols dn P).desc_inj _ _ _ j)).trans
        ((colE cols dn Q).desc_inj _ _ _ ⟨j.1, α.app j.1 j.2⟩))

theorem reflB_inj {P Q : (PshCat (FullSubcat E dn.incl)).Obj}
    (α : (PshCat (FullSubcat E dn.incl)).Hom P Q) (j : (elCat dn P).Obj) :
    E.comp ((reflB cols dn).map α) ((colE cols dn P).inj j) =
      (colE cols dn Q).inj ⟨j.1, α.app j.1 j.2⟩ :=
  (colE cols dn P).desc_inj _ _ (reflB_compat cols dn α) j

/-- the adjunction -/
noncomputable def adjB : Adjunction (reflB cols dn) (NerveFunctor E dn.incl) where
  homEquiv P Y :=
    { toFun := fun h => ⟨fun g x => E.comp h ((colE cols dn P).inj ⟨g, x⟩), fun {a b} f x =>
        (congrArg (E.comp h) (inj_comp cols dn P f x).symm).trans (E.comp_assoc _ _ _)⟩
      invFun := fun α => (colE cols dn P).desc Y (fun a => α.app a.1 a.2) (fun {a b} f =>
        (α.nat f.1 b.2).symm.trans (congrArg (α.app a.1) f.2))
      left_inv := fun h => (colE cols dn P).uniq _ _ _ (fun j => (colE cols dn P).desc_inj _ _ _ j)
      right_inv := fun α => natTrans_ext fun g x => (colE cols dn P).desc_inj _ _ _ ⟨g, x⟩ }
  naturality_left {P P' Y} f h := natTrans_ext fun g x =>
    (cassoc E _ _ _).trans (congrArg (E.comp h) (reflB_inj cols dn f ⟨g, x⟩))
  naturality_right k h := natTrans_ext fun g x => cassoc E _ _ _

/-- the reflective subcategory -/
noncomputable def RB : ReflectiveSubcat E (PshCat (FullSubcat E dn.incl)) :=
  ⟨NerveFunctor E dn.incl, reflB cols dn, adjB cols dn, dn.dense⟩

theorem dext {A B : E.Obj} (u w : E.Hom A B)
    (h : ∀ g (t : E.Hom (dn.incl g) A), E.comp u t = E.comp w t) : u = w :=
  dn.dense.1 u w (natTrans_ext fun g t => h g t)

end Bwd

end OMA.S_mo_106302

namespace OMA.S_mo_106302

universe v

section Bwd2
variable {E : Cat.{v}} (cols : HasSmallColimits E) (dn : SmallDenseSubcat E) (cc : CartesianClosed E)

theorem lift_split {Z A B : E.Obj} (a : E.Hom Z A) (b : E.Hom Z B) :
    (cc.prod A B).lift a b = E.comp (E.comp (pm cc.toHasFiniteProducts a (E.id B))
      (pm cc.toHasFiniteProducts (E.id Z) b)) ((cc.prod Z Z).lift (E.id Z) (E.id Z)) := by
  rw [pm_comp, E.comp_id, E.id_comp, pm_lift, E.comp_id, E.comp_id]

theorem pm_w {Z A A' B B' T : E.Obj} (u : E.Hom (cc.prod A' B').obj T) (a : E.Hom A A')
    (b : E.Hom B B') (w : E.Hom Z (cc.prod A B).obj) :
    E.comp (E.comp (E.comp u (pm cc.toHasFiniteProducts a (E.id B')))
      (pm cc.toHasFiniteProducts (E.id A) b)) w =
    E.comp u ((cc.prod A' B').lift (E.comp a (E.comp (cc.prod A B).fst w))
      (E.comp b (E.comp (cc.prod A B).snd w))) := by
  rw [cassoc, cassoc, E.comp_assoc (pm cc.toHasFiniteProducts a (E.id B')), pm_comp, E.comp_id,
    E.id_comp]
  congr 1
  unfold pm
  rw [bp_lift_comp, cassoc, cassoc]

/-- the nerve transformation for pairs -/
noncomputable def alpha2 (P Q : (PshCat (FullSubcat E dn.incl)).Obj) (j : (elCat dn P).Obj)
    (j' : (elCat dn Q).Obj) :
    (PshCat (FullSubcat E dn.incl)).Hom
      ((NerveFunctor E dn.incl).obj (cc.prod (dn.incl j.1) (dn.incl j'.1)).obj)
      ((NerveFunctor E dn.incl).obj
        (colE cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj).apex) :=
  ⟨fun h w => (colE cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj).inj
      ⟨h, (P.map (E.comp (cc.prod _ _).fst w) j.2, Q.map (E.comp (cc.prod _ _).snd w) j'.2)⟩,
   fun {h' h} f w => by
    have e1 : P.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).fst (E.comp w f)) j.2 =
        P.map f (P.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).fst w) j.2) :=
      (congrArg (fun m : E.Hom (dn.incl h') (dn.incl j.1) => P.map m j.2)
        (E.comp_assoc _ _ _)).trans (P.map_comp _ _ _)
    have e2 : Q.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).snd (E.comp w f)) j'.2 =
        Q.map f (Q.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).snd w) j'.2) :=
      (congrArg (fun m : E.Hom (dn.incl h') (dn.incl j'.1) => Q.map m j'.2)
        (E.comp_assoc _ _ _)).trans (Q.map_comp _ _ _)
    have e3 : ((P.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).fst (E.comp w f)) j.2,
        Q.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).snd (E.comp w f)) j'.2) :
          P.obj h' × Q.obj h') =
        (P.map f (P.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).fst w) j.2),
          Q.map f (Q.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).snd w) j'.2)) :=
      Prod.ext e1 e2
    exact (inj_congr cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj e3).trans
      (inj_comp cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj f
        ((P.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).fst w) j.2,
          Q.map (E.comp (cc.prod (dn.incl j.1) (dn.incl j'.1)).snd w) j'.2) : P.obj h × Q.obj h)).symm⟩

/-- second-level map -/
noncomputable def T2 (P Q : (PshCat (FullSubcat E dn.incl)).Obj) (j : (elCat dn P).Obj)
    (j' : (elCat dn Q).Obj) : E.Hom (cc.prod (dn.incl j.1) (dn.incl j'.1)).obj
      (colE cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj).apex :=
  Classical.choose (dn.dense.2 (alpha2 cols dn cc P Q j j'))

theorem T2_spec (P Q : (PshCat (FullSubcat E dn.incl)).Obj) (j : (elCat dn P).Obj)
    (j' : (elCat dn Q).Obj) (h : dn.G) (w : E.Hom (dn.incl h) (cc.prod (dn.incl j.1) (dn.incl j'.1)).obj) :
    E.comp (T2 cols dn cc P Q j j') w = (alpha2 cols dn cc P Q j j').app h w :=
  congrFun (congrFun (congrArg (@NatTrans.app _ _ _)
    (Classical.choose_spec (dn.dense.2 (alpha2 cols dn cc P Q j j')))) h) w

theorem T2_pm (P Q : (PshCat (FullSubcat E dn.incl)).Obj) {a b : (elCat dn P).Obj}
    {a' b' : (elCat dn Q).Obj} (f : (elCat dn P).Hom a b) (f' : (elCat dn Q).Hom a' b') :
    E.comp (T2 cols dn cc P Q b b') (pm cc.toHasFiniteProducts f.1 f'.1) = T2 cols dn cc P Q a a' := by
  apply dext dn
  intro h w
  have m1 : E.comp (cc.prod _ _).fst (E.comp (pm cc.toHasFiniteProducts f.1 f'.1) w) =
      E.comp f.1 (E.comp (cc.prod (dn.incl a.1) (dn.incl a'.1)).fst w) := by
    rw [E.comp_assoc, pm, (cc.prod _ _).fst_lift, cassoc]
  have m2 : E.comp (cc.prod _ _).snd (E.comp (pm cc.toHasFiniteProducts f.1 f'.1) w) =
      E.comp f'.1 (E.comp (cc.prod (dn.incl a.1) (dn.incl a'.1)).snd w) := by
    rw [E.comp_assoc, pm, (cc.prod _ _).snd_lift, cassoc]
  have e1 : P.map (E.comp (cc.prod _ _).fst (E.comp (pm cc.toHasFiniteProducts f.1 f'.1) w)) b.2 =
      P.map (E.comp (cc.prod (dn.incl a.1) (dn.incl a'.1)).fst w) a.2 :=
    (congrArg (fun m : E.Hom (dn.incl h) (dn.incl b.1) => P.map m b.2) m1).trans
      ((P.map_comp _ _ _).trans (congrArg _ f.2))
  have e2 : Q.map (E.comp (cc.prod _ _).snd (E.comp (pm cc.toHasFiniteProducts f.1 f'.1) w)) b'.2 =
      Q.map (E.comp (cc.prod (dn.incl a.1) (dn.incl a'.1)).snd w) a'.2 :=
    (congrArg (fun m : E.Hom (dn.incl h) (dn.incl b'.1) => Q.map m b'.2) m2).trans
      ((Q.map_comp _ _ _).trans (congrArg _ f'.2))
  have e3 : ((P.map (E.comp (cc.prod _ _).fst (E.comp (pm cc.toHasFiniteProducts f.1 f'.1) w)) b.2,
      Q.map (E.comp (cc.prod _ _).snd (E.comp (pm cc.toHasFiniteProducts f.1 f'.1) w)) b'.2) :
        P.obj h × Q.obj h) =
      (P.map (E.comp (cc.prod (dn.incl a.1) (dn.incl a'.1)).fst w) a.2,
        Q.map (E.comp (cc.prod (dn.incl a.1) (dn.incl a'.1)).snd w) a'.2) := Prod.ext e1 e2
  exact (cassoc E _ _ _).trans ((T2_spec cols dn cc P Q b b' h _).trans
    ((inj_congr cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj e3).trans
      (T2_spec cols dn cc P Q a a' h w).symm))

/-- first-level map -/
noncomputable def T1 (P Q : (PshCat (FullSubcat E dn.incl)).Obj) (j : (elCat dn P).Obj) :
    E.Hom (cc.prod (dn.incl j.1) (colE cols dn Q).apex).obj
      (colE cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj).apex :=
  Classical.choose (cp_desc2 cc (colE cols dn Q) (dn.incl j.1) (fun j' => T2 cols dn cc P Q j j')
    (fun f' => T2_pm cols dn cc P Q ((elCat dn P).id j) f'))

theorem T1_spec (P Q : (PshCat (FullSubcat E dn.incl)).Obj) (j : (elCat dn P).Obj)
    (j' : (elCat dn Q).Obj) :
    E.comp (T1 cols dn cc P Q j) (pm cc.toHasFiniteProducts (E.id _) ((colE cols dn Q).inj j')) =
      T2 cols dn cc P Q j j' :=
  Classical.choose_spec (cp_desc2 cc (colE cols dn Q) (dn.incl j.1)
    (fun j' => T2 cols dn cc P Q j j') (fun f' => T2_pm cols dn cc P Q ((elCat dn P).id j) f')) j'

theorem T1_compat (P Q : (PshCat (FullSubcat E dn.incl)).Obj) {a b : (elCat dn P).Obj}
    (f : (elCat dn P).Hom a b) :
    E.comp (T1 cols dn cc P Q b) (pm cc.toHasFiniteProducts f.1 (E.id _)) = T1 cols dn cc P Q a := by
  apply cp_ext2 cc (colE cols dn Q) (dn.incl a.1)
  intro j'
  have : pm cc.toHasFiniteProducts f.1 ((colE cols dn Q).inj j') =
      E.comp (pm cc.toHasFiniteProducts (E.id _) ((colE cols dn Q).inj j'))
        (pm cc.toHasFiniteProducts f.1 (E.id _)) := by
    rw [pm_comp, E.id_comp, E.comp_id]
  rw [cassoc, pm_comp, E.comp_id, E.id_comp, T1_spec, this, E.comp_assoc, T1_spec]
  exact T2_pm cols dn cc P Q f ((elCat dn Q).id j')

/-- the comparison map -/
noncomputable def sigM (P Q : (PshCat (FullSubcat E dn.incl)).Obj) :
    E.Hom (cc.prod (colE cols dn P).apex (colE cols dn Q).apex).obj
      (colE cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj).apex :=
  Classical.choose (cp_desc cc (colE cols dn P) (colE cols dn Q).apex
    (fun j => T1 cols dn cc P Q j) (fun f => T1_compat cols dn cc P Q f))

theorem sigM_spec (P Q : (PshCat (FullSubcat E dn.incl)).Obj) (j : (elCat dn P).Obj) :
    E.comp (sigM cols dn cc P Q) (pm cc.toHasFiniteProducts ((colE cols dn P).inj j) (E.id _)) =
      T1 cols dn cc P Q j :=
  Classical.choose_spec (cp_desc cc (colE cols dn P) (colE cols dn Q).apex
    (fun j => T1 cols dn cc P Q j) (fun f => T1_compat cols dn cc P Q f)) j

theorem sigM_inj (P Q : (PshCat (FullSubcat E dn.incl)).Obj) (h : dn.G) (x : P.obj h)
    (y : Q.obj h) :
    E.comp (sigM cols dn cc P Q) ((cc.prod _ _).lift ((colE cols dn P).inj ⟨h, x⟩)
      ((colE cols dn Q).inj ⟨h, y⟩)) =
      (colE cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj).inj ⟨h, (x, y)⟩ := by
  have ex : P.map (E.comp (cc.prod (dn.incl h) (dn.incl h)).fst
      ((cc.prod _ _).lift (E.id (dn.incl h)) (E.id (dn.incl h)))) x = x :=
    (congrArg (fun m : E.Hom (dn.incl h) (dn.incl h) => P.map m x)
      ((cc.prod _ _).fst_lift _ _)).trans (P.map_id x)
  have ey : Q.map (E.comp (cc.prod (dn.incl h) (dn.incl h)).snd
      ((cc.prod _ _).lift (E.id (dn.incl h)) (E.id (dn.incl h)))) y = y :=
    (congrArg (fun m : E.Hom (dn.incl h) (dn.incl h) => Q.map m y)
      ((cc.prod _ _).snd_lift _ _)).trans (Q.map_id y)
  refine (congrArg (E.comp (sigM cols dn cc P Q)) (lift_split cc _ _)).trans ?_
  refine ((E.comp_assoc _ _ _).trans (congrArg (fun z => E.comp z _)
    ((E.comp_assoc _ _ _).trans (congrArg (fun z => E.comp z _)
      (sigM_spec cols dn cc P Q ⟨h, x⟩))))).trans ?_
  refine (congrArg (fun z => E.comp z _) (T1_spec cols dn cc P Q ⟨h, x⟩ ⟨h, y⟩)).trans ?_
  have e3 : ((P.map (E.comp (cc.prod (dn.incl h) (dn.incl h)).fst
      ((cc.prod _ _).lift (E.id (dn.incl h)) (E.id (dn.incl h)))) x,
      Q.map (E.comp (cc.prod (dn.incl h) (dn.incl h)).snd
      ((cc.prod _ _).lift (E.id (dn.incl h)) (E.id (dn.incl h)))) y) : P.obj h × Q.obj h) = (x, y) :=
    Prod.ext ex ey
  exact (T2_spec cols dn cc P Q ⟨h, x⟩ ⟨h, y⟩ h _).trans
    (inj_congr cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj e3)

theorem uqB (P Q : (PshCat (FullSubcat E dn.incl)).Obj) {Z : E.Obj}
    (u w : E.Hom (cc.prod (colE cols dn P).apex (colE cols dn Q).apex).obj Z)
    (hyp : ∀ (h : dn.G) (x : P.obj h) (y : Q.obj h),
      E.comp u ((cc.prod _ _).lift ((colE cols dn P).inj ⟨h, x⟩) ((colE cols dn Q).inj ⟨h, y⟩)) =
      E.comp w ((cc.prod _ _).lift ((colE cols dn P).inj ⟨h, x⟩) ((colE cols dn Q).inj ⟨h, y⟩))) :
    u = w := by
  apply cp_ext cc (colE cols dn P) _ u w
  intro j
  apply cp_ext2 cc (colE cols dn Q) (dn.incl j.1)
  intro j'
  apply dext dn
  intro h t
  have e : ∀ v : E.Hom (cc.prod (colE cols dn P).apex (colE cols dn Q).apex).obj Z,
      E.comp (E.comp (E.comp v (pm cc.toHasFiniteProducts ((colE cols dn P).inj j) (E.id _)))
        (pm cc.toHasFiniteProducts (E.id _) ((colE cols dn Q).inj j'))) t =
      E.comp v ((cc.prod _ _).lift
        ((colE cols dn P).inj ⟨h, P.map (E.comp (cc.prod _ _).fst t) j.2⟩)
        ((colE cols dn Q).inj ⟨h, Q.map (E.comp (cc.prod _ _).snd t) j'.2⟩)) := fun v =>
    (pm_w cc v _ _ t).trans (congrArg (E.comp v) (congrArg₂ (cc.prod _ _).lift
      (inj_comp cols dn P _ j.2) (inj_comp cols dn Q _ j'.2)))
  exact (e u).trans ((hyp h _ _).trans (e w).symm)

theorem pfpB (cc : CartesianClosed E) : PreservesBinProd (reflB cols dn) (PshCC (FullSubcat E dn.incl)).toHasFiniteProducts := by
  intro P Q W f g
  have hθ : ∀ j, E.comp ((cc.prod (colE cols dn P).apex (colE cols dn Q).apex).lift
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).fst)
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).snd))
      ((colE cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj).inj j) =
      (cc.prod _ _).lift ((colE cols dn P).inj ⟨j.1, j.2.1⟩) ((colE cols dn Q).inj ⟨j.1, j.2.2⟩) :=
    fun j => (bp_lift_comp _ _ _ _).trans (congrArg₂ (cc.prod _ _).lift
      (reflB_inj cols dn _ j) (reflB_inj cols dn _ j))
  have h1 : E.comp (sigM cols dn cc P Q) ((cc.prod (colE cols dn P).apex (colE cols dn Q).apex).lift
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).fst)
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).snd)) = E.id _ :=
    (colE cols dn ((PshCC (FullSubcat E dn.incl)).prod P Q).obj).uniq _ _ _ (fun j =>
      (cassoc E _ _ _).trans ((congrArg (E.comp _) (hθ j)).trans
        ((sigM_inj cols dn cc P Q j.1 j.2.1 j.2.2).trans (E.id_comp _).symm)))
  have h2 : E.comp ((cc.prod (colE cols dn P).apex (colE cols dn Q).apex).lift
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).fst)
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).snd)) (sigM cols dn cc P Q) =
      E.id _ :=
    uqB cols dn cc P Q _ _ (fun h x y => (cassoc E _ _ _).trans
      ((congrArg (E.comp _) (sigM_inj cols dn cc P Q h x y)).trans
        ((hθ ⟨h, (x, y)⟩).trans (E.id_comp _).symm)))
  refine ⟨E.comp (sigM cols dn cc P Q) ((cc.prod _ _).lift f g), ⟨?_, ?_⟩, ?_⟩
  · rw [← (cc.prod (colE cols dn P).apex (colE cols dn Q).apex).fst_lift
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).fst)
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).snd), cassoc,
      E.comp_assoc _ (sigM cols dn cc P Q), h2, E.id_comp, (cc.prod _ _).fst_lift]
  · rw [← (cc.prod (colE cols dn P).apex (colE cols dn Q).apex).snd_lift
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).fst)
      ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).snd), cassoc,
      E.comp_assoc _ (sigM cols dn cc P Q), h2, E.id_comp, (cc.prod _ _).snd_lift]
  · intro h' hf hg
    have : E.comp ((cc.prod (colE cols dn P).apex (colE cols dn Q).apex).lift
        ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).fst)
        ((reflB cols dn).map ((PshCC (FullSubcat E dn.incl)).prod P Q).snd)) h' =
        (cc.prod _ _).lift f g := by
      apply (cc.prod _ _).uniq
      · rw [(cc.prod _ _).fst_lift, E.comp_assoc, (cc.prod _ _).fst_lift, hf]
      · rw [(cc.prod _ _).snd_lift, E.comp_assoc, (cc.prod _ _).snd_lift, hg]
    rw [← E.id_comp h', ← h1, cassoc, this]

end Bwd2

theorem conj2 (E : Cat.{v}) :
    (∃ (C : SmallCat.{v}) (R : ReflectiveSubcat E (PshCat C)),
        PreservesFiniteProducts R.refl (PshCC C).toHasFiniteProducts) ↔
      Nonempty (HasSmallLimits E × HasSmallColimits E × CartesianClosed E × SmallDenseSubcat E) := by
  constructor
  · rintro ⟨C, R, hP⟩
    exact fwd R hP
  · rintro ⟨⟨_, cols, cc, dn⟩⟩
    exact ⟨FullSubcat E dn.incl, RB cols dn, pres_term (RB cols dn) _, pfpB cols dn cc⟩

end OMA.S_mo_106302

theorem OMA.solution : type_of% @OMA.S_mo_106302.main :=
  ⟨fun _ _ cc R => OMA.S_mo_106302.day R cc, fun E => OMA.S_mo_106302.conj2 E,
    OMA.S_mo_106302.conj3, OMA.S_mo_106302.conj4⟩

