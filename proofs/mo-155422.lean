import OMAStatements.S_mo_155422
import Mathlib

open OMA.S_mo_155422
open CategoryTheory

namespace OMA.P_mo_155422

abbrev SG := OMA.S_mo_155422.SmallGroupoid
abbrev Q := hoQuotient
abbrev q {G H : SG} (F : G.obj ⥤ H.obj) : (⟨G⟩ : HoGpd) ⟶ ⟨H⟩ := Quotient.mk (natIsoSetoid G H) F

theorem qi {G H : SG} {F E : G.obj ⥤ H.obj} :
    q F = q E ↔ Nonempty (F ≅ E) :=
  ⟨fun h => @Quotient.exact _ (natIsoSetoid G H) F E h, fun h => @Quotient.sound _ (natIsoSetoid G H) F E h⟩

theorem invert {G H : SG} (F : G.obj ⥤ H.obj) : F.IsEquivalence ↔ IsIso (q F) := by
  constructor
  · intro h
    let e := F.asEquivalence
    exact ⟨⟨q e.inverse, (qi).2 ⟨e.unitIso.symm⟩, (qi).2 ⟨e.counitIso⟩⟩⟩
  · intro h
    rcases Quotient.exists_rep (inv (q F)) with ⟨E, hE⟩
    have he : q (G := H) (H := G) E = inv (q F) := hE
    have h₁ : q F ≫ q (G := H) (H := G) E = 𝟙 _ :=
      (congrArg (fun k => q F ≫ k) he).trans (IsIso.hom_inv_id _)
    have h₂ : q (G := H) (H := G) E ≫ q F = 𝟙 _ :=
      (congrArg (fun k => k ≫ q F) he).trans (IsIso.inv_hom_id _)
    exact Functor.IsEquivalence.mk' E ((qi.mp h₁).some.symm) ((qi.mp h₂).some)

theorem respects {C : Type 1} [Category.{0,1} C] (Φ : SG ⥤ C)
    (hΦ : ∀ (G H : SG) (F : G.obj ⥤ H.obj), F.IsEquivalence → IsIso (Φ.map F))
    (G H : SG) (F E : G.obj ⥤ H.obj) (h : Nonempty (F ≅ E)) : Φ.map F = Φ.map E := by
  classical
  let I : SG := ⟨InducedCategory G.obj (Prod.fst : G.obj × Bool → G.obj)⟩
  let p : I.obj ⥤ G.obj := inducedFunctor _
  let i (b : Bool) : G.obj ⥤ I.obj :=
    { obj := fun x => (x,b), map := fun f => ⟨f⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  have hi (b : Bool) : i b ⋙ p = 𝟭 _ := rfl
  have hp : p.IsEquivalence := Functor.IsEquivalence.mk' (i false)
    (NatIso.ofComponents (fun x => InducedCategory.isoMk (Iso.refl x.1)) (by
      intro X Y f; ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)) (eqToIso (hi false))
  haveI := hΦ I G p hp
  have hh : Φ.map (show G ⟶ I from i false) = Φ.map (show G ⟶ I from i true) := by
    apply (cancel_mono (Φ.map (show I ⟶ G from p))).1
    rw [← Φ.map_comp, ← Φ.map_comp]
    exact congrArg (fun k : G ⟶ G => Φ.map k) ((hi false).trans (hi true).symm)
  let k (x : I.obj) := if x.2 then E.obj x.1 else F.obj x.1
  let α (x : I.obj) : F.obj x.1 ≅ k x :=
    if b : x.2 = true then h.some.app x.1 ≪≫ eqToIso (by simp [k,b])
    else eqToIso (by simp [k,b])
  let K : I.obj ⥤ H.obj :=
    { obj := k
      map := fun {x y} f => (α x).inv ≫ F.map f.hom ≫ (α y).hom
      map_id := by
        intro x
        change (α x).inv ≫ F.map (𝟙 x.1) ≫ (α x).hom = 𝟙 _
        simp
      map_comp := by
        intro x y z f g
        change (α x).inv ≫ F.map (f.hom ≫ g.hom) ≫ (α z).hom = _
        simp [Category.assoc,Functor.map_comp] }
  have hf : i false ⋙ K = F := by
    exact CategoryTheory.Functor.ext (F := i false ⋙ K) (G := F) (fun x => by simp [i,K,k]) (fun x y f => by simp [i,K,k,α])
  have he : i true ⋙ K = E := by
    exact CategoryTheory.Functor.ext (F := i true ⋙ K) (G := E) (fun x => by simp [i,K,k]) (fun x y f => by
      simp [i,K,k,α, Category.assoc] <;> rw [← h.some.hom.naturality f] <;> simp)
  calc
    Φ.map F = Φ.map (i false ⋙ K) := congrArg (fun f : G ⟶ H => Φ.map f) hf.symm
    _ = Φ.map (i true ⋙ K) := by
      change Φ.map ((show G ⟶ I from i false) ≫ (show I ⟶ H from K)) = _
      rw [Φ.map_comp, hh, ← Φ.map_comp] <;> rfl
    _ = Φ.map E := congrArg (fun f : G ⟶ H => Φ.map f) he

theorem factor {C : Type 1} [Category.{0,1} C] (Φ : SG ⥤ C)
    (h : ∀ (G H : SG) (F E : G.obj ⥤ H.obj), Nonempty (F ≅ E) → Φ.map F = Φ.map E) :
    ∃! Ψ : HoGpd ⥤ C, Q ⋙ Ψ = Φ := by
  let Ψ : HoGpd ⥤ C :=
    { obj := fun G => Φ.obj G.val
      map := fun {G H} => Quotient.lift (fun F => Φ.map (show G.val ⟶ H.val from F)) (h G.val H.val)
      map_id := fun G => Φ.map_id G.val
      map_comp := by intro G H K f g; induction f using Quotient.inductionOn; induction g using Quotient.inductionOn; exact Φ.map_comp _ _ }
  refine ⟨Ψ, rfl, ?_⟩
  intro Ψ' hΨ
  exact CategoryTheory.Functor.ext (F := Ψ') (G := Ψ) (fun X => Functor.congr_obj hΨ X.val) (fun X Y f => by
    induction f using Quotient.inductionOn with
    | _ F => exact Functor.congr_hom hΨ (show X.val ⟶ Y.val from F))

abbrev BG (M : Type) [Group M] : SG := ⟨SingleObj M⟩
abbrev T := BG PUnit
abbrev Z := BG (Multiplicative ℤ)
abbrev D := BG (Equiv.Perm ℤ)
abbrev atObj {G : SG} (x : G.obj) : T.obj ⥤ G.obj := (Functor.const T.obj).obj x
theorem point_eq {G : SG} (F : T.obj ⥤ G.obj) : F = atObj (F.obj ()) := by
  apply Functor.hext (fun x => by cases x; rfl)
  intro x y f; cases x; cases y
  have hf : f = (1 : PUnit) := @Subsingleton.elim PUnit inferInstance f 1
  rw [hf]
  exact heq_of_eq (F.map_id (PUnit.unit : T.obj))
theorem point_unique (M : Type) [Group M] (F E : T.obj ⥤ (BG M).obj) : q F = q E := by
  rw [point_eq F, point_eq E]
  rfl

theorem third : ∃ (G₁ G₂ H : SG) (F₁ : G₁.obj ⥤ H.obj) (F₂ : G₂.obj ⥤ H.obj),
    ¬ IsPullbackSquare (q F₁) (q F₂) (q (isoCommaFst F₁ F₂)) (q (isoCommaSnd F₁ F₂)) := by
  let F : T.obj ⥤ Z.obj := atObj ()
  refine ⟨T,T,Z,F,F,?_⟩
  intro h
  let X : IsoCommaObj F F := ⟨(),(),Iso.refl _⟩
  let Y : IsoCommaObj F F := ⟨(),(),asIso (Multiplicative.ofAdd (1 : ℤ))⟩
  obtain ⟨w,hw,hu⟩ := h.2 (Q.obj T) (q (𝟭 T.obj)) (q (𝟭 T.obj)) rfl
  have e : q (atObj X) = q (atObj Y) :=
    (hu _ ⟨point_unique PUnit _ _, point_unique PUnit _ _⟩).trans
      (hu _ ⟨point_unique PUnit _ _, point_unique PUnit _ _⟩).symm
  have f := ((qi.mp e).some.hom.app () : IsoCommaHom X Y).comm
  change (1 : Multiplicative ℤ) * (Multiplicative.ofAdd 1) = 1 at f
  have : (1 : ℤ) = 0 := by simpa using congrArg Multiplicative.toAdd f
  omega

def tr : Multiplicative ℤ →* Equiv.Perm ℤ where
  toFun a := Equiv.addLeft a.toAdd
  map_one' := by ext x; simp
  map_mul' a b := by ext x; change (a.toAdd + b.toAdd) + x = a.toAdd + (b.toAdd + x); omega

abbrev FZ : Z.obj ⥤ D.obj := tr.toFunctor
abbrev NZ : Z.obj ⥤ Z.obj := (MulEquiv.inv (Multiplicative ℤ)).toMonoidHom.toFunctor

theorem same_loop {G : SG} {F E : G.obj ⥤ Z.obj} (e : F ≅ E) {x : G.obj} (a : x ⟶ x) :
    F.map a = E.map a := by
  have t := e.hom.naturality a
  let b : Multiplicative ℤ := e.hom.app x
  let c : Multiplicative ℤ := F.map a
  let d : Multiplicative ℤ := E.map a
  change b * c = d * b at t
  change c = d
  exact mul_left_cancel (t.trans (mul_comm _ _))

theorem fourth : ∃ (A B D : HoGpd) (f : A ⟶ D) (g : B ⟶ D),
    ¬ ∃ (P : HoGpd) (p₁ : P ⟶ A) (p₂ : P ⟶ B), IsPullbackSquare f g p₁ p₂ := by
  refine ⟨Q.obj Z,Q.obj Z,Q.obj D,q FZ,q FZ,?_⟩
  rintro ⟨P,p₁,p₂,h⟩
  rcases P with ⟨P⟩
  rcases Quotient.exists_rep p₁ with ⟨A,rfl⟩
  rcases Quotient.exists_rep p₂ with ⟨B,rfl⟩
  have hc : q (NZ ⋙ FZ) = q ((𝟭 Z.obj) ⋙ FZ) := by
    apply qi.mpr
    refine ⟨NatIso.ofComponents (fun _ => asIso (Equiv.neg ℤ)) ?_⟩
    intro x y a
    change (Equiv.neg ℤ) * tr (a⁻¹ : Multiplicative ℤ) = tr a * Equiv.neg ℤ
    ext n
    change -( -a.toAdd + n) = a.toAdd + -n
    omega
  obtain ⟨u,hu,_⟩ := h.2 (Q.obj Z) (q (𝟭 Z.obj)) (q (𝟭 Z.obj)) rfl
  obtain ⟨v,hv,_⟩ := h.2 (Q.obj Z) (q (𝟭 Z.obj)) (q NZ) hc.symm
  rcases Quotient.exists_rep u with ⟨U,rfl⟩
  rcases Quotient.exists_rep v with ⟨V,rfl⟩
  let a := Multiplicative.ofAdd (1 : ℤ)
  let x := U.obj ()
  let y := V.obj ()
  let uL : x ⟶ x := U.map (X := ()) (Y := ()) a
  let vL : y ⟶ y := V.map (X := ()) (Y := ()) a
  have hx : A.map uL = a := same_loop (G := Z) (F := U ⋙ A) (E := 𝟭 Z.obj) (qi.mp hu.1).some (x := ()) a
  have hx' : B.map uL = a := same_loop (G := Z) (F := U ⋙ B) (E := 𝟭 Z.obj) (qi.mp hu.2).some (x := ()) a
  have hy : A.map vL = a := same_loop (G := Z) (F := V ⋙ A) (E := 𝟭 Z.obj) (qi.mp hv.1).some (x := ()) a
  have hy' : B.map vL = a⁻¹ := same_loop (G := Z) (F := V ⋙ B) (E := NZ) (qi.mp hv.2).some (x := ()) a
  obtain ⟨w,hw,hunique⟩ := h.2 (Q.obj T) (q (atObj ())) (q (atObj ())) rfl
  have e : q (atObj x) = q (atObj y) :=
    (hunique _ ⟨point_unique _ _ _, point_unique _ _ _⟩).trans
      (hunique _ ⟨point_unique _ _ _, point_unique _ _ _⟩).symm
  let j : x ≅ y := (qi.mp e).some.app ()
  let l := uL ≫ j.hom ≫ vL ≫ j.inv
  let ah : Multiplicative ℤ := A.map j.hom
  let ai : Multiplicative ℤ := A.map j.inv
  let bh : Multiplicative ℤ := B.map j.hom
  let bi : Multiplicative ℤ := B.map j.inv
  have ha := (A.mapIso j).hom_inv_id
  have hb := (B.mapIso j).hom_inv_id
  change ai * ah = 1 at ha
  change bi * bh = 1 at hb
  have la : A.map l = a * a := by
    simp only [l,Functor.map_comp,hx,hy]
    change (ai * a * ah) * a = a * a
    calc
      _ = (ai * ah) * (a * a) := by ac_rfl
      _ = _ := by rw [ha,one_mul]
  let bl : Multiplicative ℤ := B.map l
  have lb : bl = 1 := by
    simp only [bl,l,Functor.map_comp,hx',hy']
    change (bi * a⁻¹ * bh) * a = 1
    calc
      _ = (bi * bh) * (a⁻¹ * a) := by ac_rfl
      _ = _ := by rw [hb,inv_mul_cancel,one_mul]
  let i := (qi.mp h.1).some
  have t := i.hom.naturality l
  let k : Equiv.Perm ℤ := i.hom.app x
  change k * tr (A.map l) = tr bl * k at t
  rw [la,lb,tr.map_one,one_mul] at t
  have tt := congrArg (fun f : Equiv.Perm ℤ => f 0) (mul_left_cancel (t.trans (mul_one _).symm))
  change (2 : ℤ) + 0 = 0 at tt
  omega

end OMA.P_mo_155422

open OMA.P_mo_155422

theorem OMA.solution : type_of% @OMA.S_mo_155422.main := by
  refine ⟨fun G H F => invert (G := G) (H := H) F, ?_, third, fourth⟩
  intro C _ Φ h
  exact ⟨respects Φ h, factor Φ (respects Φ h)⟩
