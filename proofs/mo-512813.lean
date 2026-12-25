import OMAStatements.S_mo_512813

open OMA.S_mo_512813

namespace OMA_mo_512813_Proof

/-! ### Section 1: Part 1 (Colocalization & Direct Fix of the "if" Direction) -/

private theorem posetNat_ext {P : Poset} {F G : PosetFun P} {α β : PosetNat F G}
    (h : ∀ x a, α.app x a = β.app x a) : α = β := by
  cases α with | mk a1 n1 =>
  cases β with | mk a2 n2 =>
  have : a1 = a2 := by funext x a; exact h x a
  subst this; rfl

private theorem catNat_ext {J : SmallCat} {X Y : CatFun J} {α β : CatNat X Y}
    (h : ∀ j x, α.app j x = β.app j x) : α = β := by
  cases α with | mk a1 n1 =>
  cases β with | mk a2 n2 =>
  have : a1 = a2 := by funext j x; exact h j x
  subst this; rfl

private theorem funOmega_ext {P : Poset} {F G : FunOmega P} (h : F.toFun = G.toFun) : F = G := by
  cases F; cases G; dsimp only at h; subst h; rfl

private theorem part1 (C D : Poset) (F₀ : MonoMap C D) (G₀ : MonoMap D C)
    (hsec : GaloisSection F₀ G₀) (hG₀ : PreservesDirSup G₀) :
    let Gstar : FunOmega C → FunOmega D := precompOmega G₀ hG₀
    PreservesDirSup F₀ ∧
    ∀ (hF₀ : PreservesDirSup F₀),
    let Fstar : FunOmega D → FunOmega C := precompOmega F₀ hF₀
    (∀ S, Fstar (Gstar S) = S) ∧
    FunOmegaAdjunction Gstar (fun f => precompOmegaNat G₀ hG₀ f)
      Fstar (fun g => precompOmegaNat F₀ hF₀ g) ∧
    (∀ (J : SmallCat) (V : FunOmegaToTopos C J) (Vbar : FunOmegaToTopos D J),
      (∃ (e : ∀ S, CatNatIso (V.obj S) (Vbar.obj (Gstar S))),
        ∀ {A B : FunOmega C} (f : FunOmegaHom A B),
          catNatComp (V.map f) (e B).hom =
          catNatComp (e A).hom (Vbar.map (precompOmegaNat G₀ hG₀ f))) →
      IsLeftExactOmega Vbar → IsLeftExactOmega V) := by
  have hF₀_pres : PreservesDirSup F₀ := by
    intro S s _ hs
    refine ⟨?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      exact F₀.mono (hs.1 x hx)
    · intro u hu
      apply (hsec.1 s u).mpr
      apply hs.2
      intro x hx
      exact (hsec.1 x u).mp (hu (F₀.toFun x) ⟨x, hx, rfl⟩)
  refine ⟨hF₀_pres, fun hF₀ => ?_⟩
  let Gstar : FunOmega C → FunOmega D := precompOmega G₀ hG₀
  let Fstar : FunOmega D → FunOmega C := precompOmega F₀ hF₀
  have hFG : ∀ S : FunOmega C, Fstar (Gstar S) = S := by
    intro S
    apply funOmega_ext
    cases S with | mk F hF =>
    cases F with | mk obj map map_id map_comp =>
    have hcomp : ∀ c, G₀.toFun (F₀.toFun c) = c := hsec.2
    have haux : ∀ (g : C.Carrier → C.Carrier) (hg : g = id)
        (m : ∀ {x y : C.Carrier}, C.le x y → C.le (g x) (g y)),
        PosetFun.mk (fun c => obj (g c)) (fun h a => map (m h) a)
          (fun x a => by subst hg; exact map_id x a)
          (fun h₁ h₂ a => by subst hg; exact map_comp _ _ a) =
        PosetFun.mk obj map map_id map_comp := by
      intro g hg m
      subst hg; rfl
    exact haux (fun c => G₀.toFun (F₀.toFun c)) (funext hcomp) (fun h => G₀.mono (F₀.mono h))
  have hadj : FunOmegaAdjunction Gstar (fun f => precompOmegaNat G₀ hG₀ f)
      Fstar (fun g => precompOmegaNat F₀ hF₀ g) := by
    let unit : ∀ S : FunOmega C, FunOmegaHom S (Fstar (Gstar S)) := fun S =>
      { app := fun c a => cast (congrArg S.toFun.obj (hsec.2 c).symm) a
        naturality := fun {x y} h a => by
          have hcast : ∀ {x' y' : C.Carrier} (hx : x = x') (hy : y = y') (h' : C.le x' y'),
              cast (congrArg S.toFun.obj hy) (S.toFun.map h a) =
              S.toFun.map h' (cast (congrArg S.toFun.obj hx) a) := by
            rintro _ _ rfl rfl _; rfl
          exact hcast (hsec.2 x).symm (hsec.2 y).symm (G₀.mono (F₀.mono h)) }
    let counit : ∀ T : FunOmega D, FunOmegaHom (Gstar (Fstar T)) T := fun T =>
      { app := fun d a => T.toFun.map ((hsec.1 (G₀.toFun d) d).mpr (C.le_refl _)) a
        naturality := fun {x y} h a => by
          have h1 : D.le (F₀.toFun (G₀.toFun x)) x := (hsec.1 (G₀.toFun x) x).mpr (C.le_refl _)
          have h2 : D.le (F₀.toFun (G₀.toFun y)) y := (hsec.1 (G₀.toFun y) y).mpr (C.le_refl _)
          have h3 : D.le (F₀.toFun (G₀.toFun x)) (F₀.toFun (G₀.toFun y)) := F₀.mono (G₀.mono h)
          change T.toFun.map h2 (T.toFun.map h3 a) = T.toFun.map h (T.toFun.map h1 a)
          rw [← T.toFun.map_comp h3 h2 a, ← T.toFun.map_comp h1 h a] }
    refine ⟨unit, counit, ?_, ?_, ?_, ?_⟩
    · intro X₁ X₂ f
      apply posetNat_ext; intro c a
      have hcast : ∀ {c' : C.Carrier} (hc : c = c'),
          cast (congrArg X₂.toFun.obj hc) (f.app c a) =
          f.app c' (cast (congrArg X₁.toFun.obj hc) a) := by
        rintro _ rfl; rfl
      exact hcast (hsec.2 c).symm
    · intro Y₁ Y₂ g
      apply posetNat_ext; intro d a
      exact (g.naturality _ a).symm
    · intro X
      apply posetNat_ext; intro d a
      have hcast : ∀ {x y : C.Carrier} (heq : x = y) (h : C.le y x) (v : X.toFun.obj x),
          X.toFun.map h (cast (congrArg X.toFun.obj heq) v) = v := by
        rintro _ _ rfl _ _; exact X.toFun.map_id _ _
      exact hcast (hsec.2 (G₀.toFun d)).symm _ a
    · intro Y
      apply posetNat_ext; intro c a
      have hcast : ∀ {x y : C.Carrier} (heq : x = y) (h : D.le (F₀.toFun y) (F₀.toFun x))
          (v : Y.toFun.obj (F₀.toFun x)),
          Y.toFun.map h (cast (congrArg (fun z => Y.toFun.obj (F₀.toFun z)) heq) v) = v := by
        rintro _ _ rfl _ _; exact Y.toFun.map_id _ _
      exact hcast (hsec.2 c).symm _ a
  refine ⟨hFG, hadj, ?_⟩
  intro J V Vbar ⟨e, he⟩ hVbar
  refine ⟨?_, ?_⟩
  · intro T hT j
    have hGT : (Gstar T).toFun = termPosetFun D := by
      cases T with | mk fT hpres =>
      dsimp only at hT; subst hT; rfl
    obtain ⟨t, ht⟩ := hVbar.1 (Gstar T) hGT j
    refine ⟨(e T).inv.app j t, fun x => ?_⟩
    have hx := ht ((e T).hom.app j x)
    have := congrArg ((e T).inv.app j) hx
    rwa [(e T).hom_inv] at this
  · intro A B E α β Pb hPb p₁ p₂ hp₁ hp₂ j
    have hGPb : (Gstar Pb).toFun = pbPosetFun (precompOmegaNat G₀ hG₀ α) (precompOmegaNat G₀ hG₀ β) := by
      cases Pb with | mk fPb hpres =>
      dsimp only at hPb; subst hPb; rfl
    have hgp₁ : ∀ d (u : (Gstar Pb).toFun.obj d),
        (precompOmegaNat G₀ hG₀ p₁).app d u =
        (cast (congrArg (fun (F : PosetFun D) => F.obj d) hGPb) u).1.1 := by
      intro d u
      have := hp₁ (G₀.toFun d) u
      cases Pb with | mk fPb hpres =>
      dsimp only at hPb; subst hPb; exact this
    have hgp₂ : ∀ d (u : (Gstar Pb).toFun.obj d),
        (precompOmegaNat G₀ hG₀ p₂).app d u =
        (cast (congrArg (fun (F : PosetFun D) => F.obj d) hGPb) u).1.2 := by
      intro d u
      have := hp₂ (G₀.toFun d) u
      cases Pb with | mk fPb hpres =>
      dsimp only at hPb; subst hPb; exact this
    have hbij := hVbar.2 (Gstar A) (Gstar B) (Gstar E)
      (precompOmegaNat G₀ hG₀ α) (precompOmegaNat G₀ hG₀ β)
      (Gstar Pb) hGPb (precompOmegaNat G₀ hG₀ p₁) (precompOmegaNat G₀ hG₀ p₂) hgp₁ hgp₂ j
    have hnat1 : ∀ u, (e A).hom.app j ((V.map p₁).app j u) =
        (Vbar.map (precompOmegaNat G₀ hG₀ p₁)).app j ((e Pb).hom.app j u) :=
      fun u => congrArg (fun γ => γ.app j u) (he p₁)
    have hnat2 : ∀ u, (e B).hom.app j ((V.map p₂).app j u) =
        (Vbar.map (precompOmegaNat G₀ hG₀ p₂)).app j ((e Pb).hom.app j u) :=
      fun u => congrArg (fun γ => γ.app j u) (he p₂)
    have hnatα : ∀ a, (e E).hom.app j ((V.map α).app j a) =
        (Vbar.map (precompOmegaNat G₀ hG₀ α)).app j ((e A).hom.app j a) :=
      fun a => congrArg (fun γ => γ.app j a) (he α)
    have hnatβ : ∀ b, (e E).hom.app j ((V.map β).app j b) =
        (Vbar.map (precompOmegaNat G₀ hG₀ β)).app j ((e B).hom.app j b) :=
      fun b => congrArg (fun γ => γ.app j b) (he β)
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ hu
      have h1 : (V.map p₁).app j u₁ = (V.map p₁).app j u₂ := congrArg (fun p => p.1.1) hu
      have h2 : (V.map p₂).app j u₁ = (V.map p₂).app j u₂ := congrArg (fun p => p.1.2) hu
      have heq : (e Pb).hom.app j u₁ = (e Pb).hom.app j u₂ := by
        apply hbij.1
        apply Subtype.ext; apply Prod.ext
        · dsimp only; rw [← hnat1, ← hnat1, h1]
        · dsimp only; rw [← hnat2, ← hnat2, h2]
      have := congrArg ((e Pb).inv.app j) heq
      rwa [(e Pb).hom_inv, (e Pb).hom_inv] at this
    · rintro ⟨⟨a, b⟩, hab⟩
      have hab' : (Vbar.map (precompOmegaNat G₀ hG₀ α)).app j ((e A).hom.app j a) =
          (Vbar.map (precompOmegaNat G₀ hG₀ β)).app j ((e B).hom.app j b) := by
        rw [← hnatα, ← hnatβ, hab]
      obtain ⟨v, hv⟩ := hbij.2 ⟨((e A).hom.app j a, (e B).hom.app j b), hab'⟩
      refine ⟨(e Pb).inv.app j v, ?_⟩
      apply Subtype.ext; apply Prod.ext
      · have hv1 : (Vbar.map (precompOmegaNat G₀ hG₀ p₁)).app j v = (e A).hom.app j a :=
          congrArg (fun p => p.1.1) hv
        have := hnat1 ((e Pb).inv.app j v)
        rw [(e Pb).inv_hom, hv1] at this
        have := congrArg ((e A).inv.app j) this
        rwa [(e A).hom_inv, (e A).hom_inv] at this
      · have hv2 : (Vbar.map (precompOmegaNat G₀ hG₀ p₂)).app j v = (e B).hom.app j b :=
          congrArg (fun p => p.1.2) hv
        have := hnat2 ((e Pb).inv.app j v)
        rw [(e Pb).inv_hom, hv2] at this
        have := congrArg ((e B).inv.app j) this
        rwa [(e B).hom_inv, (e B).hom_inv] at this

/-! ### Section 2: Part 2 (Adjoint-Triple Duality `L ⊣ Q ⊣ R`) -/

private theorem part2 (B A : SmallCat) (L R : SmallFunctor B A) (Q : SmallFunctor A B)
    (adj1 : SmallAdjunction L Q) (adj2 : SmallAdjunction Q R) :
    IsFullyFaithful L ↔ IsFullyFaithful R := by
  let η1 : ∀ X : B.Obj, B.Hom X (Q.obj (L.obj X)) := fun X => adj1.unit.app X
  let ε1 : ∀ Y : A.Obj, A.Hom (L.obj (Q.obj Y)) Y := fun Y => adj1.counit.app Y
  let η2 : ∀ Y : A.Obj, A.Hom Y (R.obj (Q.obj Y)) := fun Y => adj2.unit.app Y
  let ε2 : ∀ X : B.Obj, B.Hom (Q.obj (R.obj X)) X := fun X => adj2.counit.app X
  have hη1_nat : ∀ {X Y} (f : B.Hom X Y), B.comp f (η1 Y) = B.comp (η1 X) (Q.map (L.map f)) :=
    fun f => adj1.unit.naturality f
  have hε1_nat : ∀ {X Y} (f : A.Hom X Y), A.comp (L.map (Q.map f)) (ε1 Y) = A.comp (ε1 X) f :=
    fun f => adj1.counit.naturality f
  have hη2_nat : ∀ {X Y} (f : A.Hom X Y), A.comp f (η2 Y) = A.comp (η2 X) (R.map (Q.map f)) :=
    fun f => adj2.unit.naturality f
  have hε2_nat : ∀ {X Y} (f : B.Hom X Y), B.comp (Q.map (R.map f)) (ε2 Y) = B.comp (ε2 X) f :=
    fun f => adj2.counit.naturality f
  have htri1L : ∀ X, A.comp (L.map (η1 X)) (ε1 (L.obj X)) = A.id (L.obj X) := adj1.left_triangle
  have htri1R : ∀ Y, B.comp (η1 (Q.obj Y)) (Q.map (ε1 Y)) = B.id (Q.obj Y) := adj1.right_triangle
  have htri2L : ∀ Y, B.comp (Q.map (η2 Y)) (ε2 (Q.obj Y)) = B.id (Q.obj Y) := adj2.left_triangle
  have htri2R : ∀ X, A.comp (η2 (R.obj X)) (R.map (ε2 X)) = A.id (R.obj X) := adj2.right_triangle
  constructor
  · intro hL
    have huInv : ∀ X : B.Obj, ∃ s : B.Hom (Q.obj (L.obj X)) X,
        B.comp (η1 X) s = B.id X ∧ B.comp s (η1 X) = B.id (Q.obj (L.obj X)) := by
      intro X
      obtain ⟨s, hs⟩ := (hL (Q.obj (L.obj X)) X).2 (ε1 (L.obj X))
      refine ⟨s, ?_, ?_⟩
      · apply (hL X X).1
        rw [L.map_comp, hs, htri1L, L.map_id]
      · rw [hη1_nat s, hs, htri1R]
    have hvInv : ∀ Y : B.Obj, ∃ t : B.Hom Y (Q.obj (R.obj Y)),
        B.comp t (ε2 Y) = B.id Y ∧ B.comp (ε2 Y) t = B.id (Q.obj (R.obj Y)) := by
      intro Y
      obtain ⟨s, hs1, _⟩ := huInv Y
      let t : B.Hom Y (Q.obj (R.obj Y)) := B.comp (η1 Y) (Q.map (A.comp (η2 (L.obj Y)) (R.map s)))
      refine ⟨t, ?_, ?_⟩
      · dsimp only [t]
        rw [B.comp_assoc, Q.map_comp, B.comp_assoc, hε2_nat s,
          ← B.comp_assoc (Q.map (η2 (L.obj Y))), htri2L, B.id_comp, hs1]
      · have h1 : B.comp (ε2 Y) t =
            B.comp (η1 (Q.obj (R.obj Y)))
              (Q.map (A.comp (L.map (ε2 Y)) (A.comp (η2 (L.obj Y)) (R.map s)))) := by
          dsimp only [t]
          rw [← B.comp_assoc, hη1_nat (ε2 Y), B.comp_assoc, ← Q.map_comp]
        rw [h1, ← A.comp_assoc, hη2_nat (L.map (ε2 Y)), A.comp_assoc, ← R.map_comp]
        have hsnat : B.comp (Q.map (L.map (ε2 Y))) s = B.comp (Q.map (ε1 (R.obj Y))) (ε2 Y) := by
          have ha : B.comp (η1 (Q.obj (R.obj Y))) (B.comp (Q.map (L.map (ε2 Y))) s) = ε2 Y := by
            rw [← B.comp_assoc, ← hη1_nat (ε2 Y), B.comp_assoc, hs1, B.comp_id]
          have hb : B.comp (η1 (Q.obj (R.obj Y))) (B.comp (Q.map (ε1 (R.obj Y))) (ε2 Y)) = ε2 Y := by
            rw [← B.comp_assoc, htri1R, B.id_comp]
          obtain ⟨s', _, hs'2⟩ := huInv (Q.obj (R.obj Y))
          have hc := congrArg (B.comp s') (ha.trans hb.symm)
          rw [← B.comp_assoc, hs'2, B.id_comp, ← B.comp_assoc, hs'2, B.id_comp] at hc
          exact hc
        rw [hsnat, R.map_comp, ← A.comp_assoc, ← hη2_nat (ε1 (R.obj Y)),
          A.comp_assoc, htri2R, A.comp_id, htri1R]
    intro X Y
    obtain ⟨tX, htX1, htX2⟩ := hvInv X
    refine ⟨?_, ?_⟩
    · intro f g hfg
      have h1 := congrArg (fun k => B.comp tX (B.comp (Q.map k) (ε2 Y))) hfg
      rw [hε2_nat f, hε2_nat g, ← B.comp_assoc, ← B.comp_assoc, htX1, B.id_comp, B.id_comp] at h1
      exact h1
    · intro h
      refine ⟨B.comp tX (B.comp (Q.map h) (ε2 Y)), ?_⟩
      rw [R.map_comp, R.map_comp]
      have htX_R : R.map tX = η2 (R.obj X) := by
        have := congrArg (fun k => A.comp (η2 (R.obj X)) (R.map k)) htX2
        rw [R.map_comp, ← A.comp_assoc, htri2R, A.id_comp, R.map_id, A.comp_id] at this
        exact this
      rw [htX_R, ← A.comp_assoc, ← hη2_nat h, A.comp_assoc, htri2R, A.comp_id]
  · intro hR
    have hvInv : ∀ Y : B.Obj, ∃ t : B.Hom Y (Q.obj (R.obj Y)),
        B.comp t (ε2 Y) = B.id Y ∧ B.comp (ε2 Y) t = B.id (Q.obj (R.obj Y)) := by
      intro Y
      obtain ⟨t, ht⟩ := (hR Y (Q.obj (R.obj Y))).2 (η2 (R.obj Y))
      refine ⟨t, ?_, ?_⟩
      · apply (hR Y Y).1
        rw [R.map_comp, ht, htri2R, R.map_id]
      · rw [← hε2_nat t, ht, htri2L]
    have huInv : ∀ X : B.Obj, ∃ s : B.Hom (Q.obj (L.obj X)) X,
        B.comp (η1 X) s = B.id X ∧ B.comp s (η1 X) = B.id (Q.obj (L.obj X)) := by
      intro X
      obtain ⟨t, ht1, _⟩ := hvInv X
      let s : B.Hom (Q.obj (L.obj X)) X := B.comp (Q.map (A.comp (L.map t) (ε1 (R.obj X)))) (ε2 X)
      refine ⟨s, ?_, ?_⟩
      · dsimp only [s]
        rw [← B.comp_assoc, Q.map_comp, ← B.comp_assoc, ← hη1_nat t,
          B.comp_assoc, B.comp_assoc, ← B.comp_assoc (η1 (Q.obj (R.obj X))), htri1R, B.id_comp, ht1]
      · have h1 : B.comp s (η1 X) =
            B.comp (Q.map (A.comp (L.map t) (A.comp (ε1 (R.obj X)) (R.map (η1 X))))) (ε2 (Q.obj (L.obj X))) := by
          dsimp only [s]
          rw [B.comp_assoc, ← hε2_nat (η1 X), ← B.comp_assoc, ← Q.map_comp, A.comp_assoc]
        rw [h1, ← hε1_nat (R.map (η1 X)), ← A.comp_assoc, ← L.map_comp]
        have htnat : B.comp t (Q.map (R.map (η1 X))) = B.comp (η1 X) (Q.map (η2 (L.obj X))) := by
          have ha : B.comp (B.comp t (Q.map (R.map (η1 X)))) (ε2 (Q.obj (L.obj X))) = η1 X := by
            rw [B.comp_assoc, hε2_nat (η1 X), ← B.comp_assoc, ht1, B.id_comp]
          have hb : B.comp (B.comp (η1 X) (Q.map (η2 (L.obj X)))) (ε2 (Q.obj (L.obj X))) = η1 X := by
            rw [B.comp_assoc, htri2L, B.comp_id]
          obtain ⟨t'', _, ht''2⟩ := hvInv (Q.obj (L.obj X))
          have hc := congrArg (fun k => B.comp k t'') (ha.trans hb.symm)
          rw [B.comp_assoc, ht''2, B.comp_id, B.comp_assoc, ht''2, B.comp_id] at hc
          exact hc
        rw [htnat, L.map_comp, A.comp_assoc, hε1_nat (η2 (L.obj X)),
          ← A.comp_assoc, htri1L, A.id_comp, htri2L]
    intro X Y
    obtain ⟨sY, hsY1, hsY2⟩ := huInv Y
    refine ⟨?_, ?_⟩
    · intro f g hfg
      have h1 := congrArg (fun k => B.comp (η1 X) (B.comp (Q.map k) sY)) hfg
      rw [← B.comp_assoc, ← B.comp_assoc, ← hη1_nat f, ← hη1_nat g,
        B.comp_assoc, B.comp_assoc, hsY1, B.comp_id, B.comp_id] at h1
      exact h1
    · intro h
      refine ⟨B.comp (η1 X) (B.comp (Q.map h) sY), ?_⟩
      rw [L.map_comp, L.map_comp]
      have hsY_L : L.map sY = ε1 (L.obj Y) := by
        have := congrArg (fun k => A.comp (L.map k) (ε1 (L.obj Y))) hsY2
        rw [L.map_comp, A.comp_assoc, htri1L, A.comp_id, L.map_id, A.id_comp] at this
        exact this
      rw [hsY_L, hε1_nat h, ← A.comp_assoc, htri1L, A.id_comp]

end OMA_mo_512813_Proof

namespace OMA_mo_512813_Proof

/-! ### Section 3: Part 3 (Refutation of Lurie's Localization Step on `NatInf` / `IdlNatInf`) -/

private theorem natInf_fin_dir : IsDirected natInfPoset (fun x => ∃ n, x = .fin n) :=
  ⟨⟨.fin 0, 0, rfl⟩, by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨.fin (max m n), ⟨max m n, rfl⟩, Nat.le_max_left m n, Nat.le_max_right m n⟩⟩

private theorem natInf_fin_sup : IsSup natInfPoset (fun x => ∃ n, x = .fin n) .infty :=
  ⟨by rintro _ ⟨n, rfl⟩; trivial,
   fun u hu => by
    cases u with
    | infty => trivial
    | fin m =>
      have hle : m + 1 ≤ m := hu (.fin (m + 1)) ⟨m + 1, rfl⟩
      omega⟩

private theorem galoisSection_F0_G0 : GaloisSection F0Map G0Map := by
  refine ⟨fun c d => ?_, fun c => by cases c <;> rfl⟩
  cases c <;> cases d <;> simp [F0Map, G0Map, natInfPoset, idlNatInfPoset, natInfLe, idlNatInfLe]

private theorem galoisAdj_G0_H0 : GaloisAdj G0Map H0Map := by
  intro d c
  cases d <;> cases c <;> simp [G0Map, H0Map, natInfPoset, idlNatInfPoset, natInfLe, idlNatInfLe]

private theorem preservesDirSup_G0 : PreservesDirSup G0Map := by
  intro S s hS hs
  refine ⟨by rintro _ ⟨d, hd, rfl⟩; exact G0Map.mono (hs.1 d hd), fun u hu => ?_⟩
  cases s with
  | prinFin n =>
    -- Every `d ∈ S` has `d ≤ prinFin n`, and `prinFin n` is compact so `prinFin n ∈ S`!
    have hmem : S (.prinFin n) := by
      -- Since `S` is directed and bounded by `prinFin n`, it has a max element `prinFin m`
      -- which must equal `prinFin n` by `hs.2`
      by_cases hex : S (.prinFin n)
      · exact hex
      · exfalso
        have hlt : ∀ d, S d → idlNatInfPoset.le d (.prinFin (n - 1)) := by
          intro d hd
          have hle := hs.1 d hd
          cases d with
          | prinFin m =>
            change m ≤ n at hle
            have hne : m ≠ n := fun h => hex (h ▸ hd)
            change m ≤ n - 1
            cases n with
            | zero => omega
            | succ n' => omega
          | natIdeal => exact False.elim hle
          | prinInfty => exact False.elim hle
        cases n with
        | zero =>
          obtain ⟨d, hd⟩ := hS.1
          have hle := hs.1 d hd
          cases d with
          | prinFin m =>
            have : m = 0 := Nat.le_zero.mp hle
            exact hex (this ▸ hd)
          | natIdeal => exact False.elim hle
          | prinInfty => exact False.elim hle
        | succ n' =>
          have := hs.2 (.prinFin n') hlt
          change n' + 1 ≤ n' at this
          omega
    exact hu (.fin n) ⟨.prinFin n, hmem, rfl⟩
  | natIdeal =>
    cases u with
    | infty => trivial
    | fin m =>
      -- Some `d ∈ S` cannot be `≤ prinFin m`, else `natIdeal ≤ prinFin m`, contradiction
      have hex : ∃ d, S d ∧ ¬ idlNatInfPoset.le d (.prinFin m) := by
        apply Classical.byContradiction
        intro h
        have hall : ∀ d, S d → idlNatInfPoset.le d (.prinFin m) := fun d hd =>
          Classical.byContradiction fun hn => h ⟨d, hd, hn⟩
        exact hs.2 (.prinFin m) hall
      obtain ⟨d, hd, hnot⟩ := hex
      have hle := hu (G0Map.toFun d) ⟨d, hd, rfl⟩
      cases d with
      | prinFin k => exact hnot hle
      | natIdeal => exact hle
      | prinInfty => exact hle
  | prinInfty =>
    have hmem : S .prinInfty := by
      apply Classical.byContradiction
      intro hn
      have hall : ∀ d, S d → idlNatInfPoset.le d .natIdeal := by
        intro d hd
        cases d with
        | prinFin _ => trivial
        | natIdeal => trivial
        | prinInfty => exact False.elim (hn hd)
      exact hs.2 .natIdeal hall
    exact hu .infty ⟨.prinInfty, hmem, rfl⟩

/-- Representable `y(fin n) ∈ Fun^ω(NatInf, Set)`. -/
private def repFin (n : Nat) : FunOmega natInfPoset where
  toFun :=
    { obj := fun x => PLift (natInfLe (.fin n) x)
      map := fun h a => ⟨natInfPoset.le_trans a.down h⟩
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  preserves := by
    intro S s hS hs
    refine ⟨?_, ?_⟩
    · intro a
      cases s with
      | fin m =>
        -- `fin m` is compact, so `S (.fin m)`
        have hmem : S (.fin m) := by
          by_cases h : S (.fin m)
          · exact h
          · exfalso
            cases m with
            | zero =>
              obtain ⟨x, hx⟩ := hS.1
              have hle := hs.1 x hx
              cases x with
              | fin k => have : k = 0 := Nat.le_zero.mp hle; exact h (this ▸ hx)
              | infty => exact False.elim hle
            | succ m' =>
              have hall : ∀ x, S x → natInfPoset.le x (.fin m') := by
                intro x hx
                have hle := hs.1 x hx
                cases x with
                | fin k =>
                  have hne : k ≠ m' + 1 := fun heq => h (heq ▸ hx)
                  change k ≤ m' + 1 at hle; change k ≤ m'; omega
                | infty => exact False.elim hle
              have := hs.2 (.fin m') hall
              change m' + 1 ≤ m' at this; omega
        exact ⟨.fin m, hmem, a, rfl⟩
      | infty =>
        have hex : ∃ x, S x ∧ natInfLe (.fin n) x := by
          cases n with
          | zero =>
            obtain ⟨x, hx⟩ := hS.1
            refine ⟨x, hx, ?_⟩
            cases x with
            | fin _ => exact Nat.zero_le _
            | infty => trivial
          | succ n' =>
            apply Classical.byContradiction
            intro h
            have hall : ∀ x, S x → natInfPoset.le x (.fin n') := by
              intro x hx
              cases x with
              | fin k =>
                change k ≤ n'
                apply Classical.byContradiction
                intro hgt
                exact h ⟨.fin k, hx, by change n' + 1 ≤ k; omega⟩
              | infty => exact False.elim (h ⟨.infty, hx, trivial⟩)
            exact hs.2 (.fin n') hall
        obtain ⟨x, hx, hle⟩ := hex
        exact ⟨x, hx, ⟨hle⟩, rfl⟩
    · intro x y hx hy _ _ _
      obtain ⟨z, hz, hxz, hyz⟩ := hS.2 x y hx hy
      exact ⟨z, hz, hxz, hyz, rfl⟩

/-- Empty functor `⊥ ∈ Fun^ω(P, Set)`. -/
private def emptyOmega (P : Poset) : FunOmega P where
  toFun :=
    { obj := fun _ => PEmpty
      map := fun _ a => PEmpty.elim a
      map_id := fun _ a => PEmpty.elim a
      map_comp := fun _ _ a => PEmpty.elim a }
  preserves := fun _ _ _ _ => ⟨fun a => PEmpty.elim a, fun _ _ _ _ a => PEmpty.elim a⟩

/-- Skyscraper functor at `.prinInfty` in `Fun^ω(IdlNatInf, Set)`. -/
private def skyPrinInfty : FunOmega idlNatInfPoset where
  toFun :=
    { obj := fun d => match d with | .prinFin _ => PEmpty | .natIdeal => PEmpty | .prinInfty => PUnit
      map := fun {x y} h a => by
        cases x <;> cases y
        · exact PEmpty.elim a
        · exact PEmpty.elim a
        · exact PEmpty.elim a
        · exact PEmpty.elim a
        · exact PEmpty.elim a
        · exact PEmpty.elim a
        · exact False.elim h
        · exact False.elim h
        · exact PUnit.unit
      map_id := fun x a => by
        cases x with
        | prinFin _ => exact PEmpty.elim a
        | natIdeal => exact PEmpty.elim a
        | prinInfty => rfl
      map_comp := fun {x y z} h₁ h₂ a => by
        cases x <;> cases y <;> cases z <;>
          first | exact PEmpty.elim a | exact False.elim h₁ | exact False.elim h₂ | rfl }
  preserves := by
    intro S s _ hs
    refine ⟨?_, ?_⟩
    · intro a
      cases s with
      | prinFin _ => exact PEmpty.elim a
      | natIdeal => exact PEmpty.elim a
      | prinInfty =>
        have hmem : S .prinInfty := by
          apply Classical.byContradiction
          intro hn
          have hall : ∀ d, S d → idlNatInfPoset.le d .natIdeal := by
            intro d hd
            cases d with
            | prinFin _ => trivial
            | natIdeal => trivial
            | prinInfty => exact False.elim (hn hd)
          exact hs.2 .natIdeal hall
        exact ⟨.prinInfty, hmem, PUnit.unit, rfl⟩
    · intro x y hx hy a b _
      cases x with
      | prinFin _ => exact PEmpty.elim a
      | natIdeal => exact PEmpty.elim a
      | prinInfty =>
        cases y with
        | prinFin _ => exact PEmpty.elim b
        | natIdeal => exact PEmpty.elim b
        | prinInfty => exact ⟨.prinInfty, hx, trivial, trivial, rfl⟩

private theorem part3 :
    ∃ (_ : GaloisSection F0Map G0Map) (hG₀ : PreservesDirSup G0Map),
      GaloisAdj G0Map H0Map ∧
      (∃ (S : Nat → FunOmega natInfPoset) (Pr : FunOmega natInfPoset)
         (π : ∀ n, FunOmegaHom Pr (S n)),
        IsCountableProd S Pr π ∧
        ¬ IsCountableProd (fun n => precompOmega G0Map hG₀ (S n))
            (precompOmega G0Map hG₀ Pr)
            (fun n => precompOmegaNat G0Map hG₀ (π n))) ∧
      (¬ ∃ (L : FunOmega idlNatInfPoset → FunOmega natInfPoset)
           (Lmap : ∀ {X Y}, FunOmegaHom X Y → FunOmegaHom (L X) (L Y)),
        FunOmegaAdjunction L Lmap (precompOmega G0Map hG₀)
          (fun f => precompOmegaNat G0Map hG₀ f)) := by
  refine ⟨galoisSection_F0_G0, preservesDirSup_G0, galoisAdj_G0_H0, ?_, ?_⟩
  · let S : Nat → FunOmega natInfPoset := repFin
    let Pr : FunOmega natInfPoset := emptyOmega natInfPoset
    let π : ∀ n, FunOmegaHom Pr (S n) := fun _ =>
      { app := fun _ a => PEmpty.elim a
        naturality := fun _ a => PEmpty.elim a }
    have hprod : IsCountableProd S Pr π := by
      intro T f
      have hT_empty : ∀ x : NatInf, T.toFun.obj x → False := by
        intro x a
        cases x with
        | fin k =>
          have h := (f (k + 1)).app (.fin k) a
          have hle : k + 1 ≤ k := h.down
          omega
        | infty =>
          obtain ⟨y, ⟨k, rfl⟩, b, _⟩ := (T.preserves _ .infty natInf_fin_dir natInf_fin_sup).1 a
          have h := (f (k + 1)).app (.fin k) b
          have hle : k + 1 ≤ k := h.down
          omega
      refine ⟨{ app := fun x a => False.elim (hT_empty x a)
                naturality := fun _ a => False.elim (hT_empty _ a) },
        fun n => posetNat_ext (fun x a => False.elim (hT_empty x a)),
        fun u' _ => posetNat_ext (fun x a => False.elim (hT_empty x a))⟩
    refine ⟨S, Pr, π, hprod, ?_⟩
    intro hprodG
    let f : ∀ n, FunOmegaHom skyPrinInfty (precompOmega G0Map preservesDirSup_G0 (S n)) := fun _ =>
      { app := fun d => match d with
          | .prinFin _ => fun a => PEmpty.elim a
          | .natIdeal => fun a => PEmpty.elim a
          | .prinInfty => fun _ => ⟨trivial⟩
        naturality := fun {x y} h a => by
          cases x with
          | prinFin _ => exact PEmpty.elim a
          | natIdeal => exact PEmpty.elim a
          | prinInfty =>
            cases y with
            | prinFin _ => exact False.elim h
            | natIdeal => exact False.elim h
            | prinInfty => rfl }
    obtain ⟨u, _, _⟩ := hprodG skyPrinInfty f
    exact PEmpty.elim (u.app .prinInfty PUnit.unit)
  · rintro ⟨L, Lmap, unit, counit, hunit_nat, hcounit_nat, htriL, htriR⟩
    -- Right adjoint `G0^*` would preserve countable products, contradicting the counterexample!
    let S : Nat → FunOmega natInfPoset := repFin
    let Pr : FunOmega natInfPoset := emptyOmega natInfPoset
    let f : ∀ n, FunOmegaHom skyPrinInfty (precompOmega G0Map preservesDirSup_G0 (S n)) := fun _ =>
      { app := fun d => match d with
          | .prinFin _ => fun a => PEmpty.elim a
          | .natIdeal => fun a => PEmpty.elim a
          | .prinInfty => fun _ => ⟨trivial⟩
        naturality := fun {x y} h a => by
          cases x with
          | prinFin _ => exact PEmpty.elim a
          | natIdeal => exact PEmpty.elim a
          | prinInfty =>
            cases y with
            | prinFin _ => exact False.elim h
            | natIdeal => exact False.elim h
            | prinInfty => rfl }
    -- Transpose `f n` across `L ⊣ G0^*` to `g n : L skyPrinInfty → S n`
    let g : ∀ n, FunOmegaHom (L skyPrinInfty) (S n) := fun n =>
      posetNatComp (Lmap (f n)) (counit (S n))
    -- Hence `(L skyPrinInfty).toFun.obj x` is empty for all `x`!
    have hL_empty : ∀ x : NatInf, (L skyPrinInfty).toFun.obj x → False := by
      intro x a
      cases x with
      | fin k =>
        have h := (g (k + 1)).app (.fin k) a
        have hle : k + 1 ≤ k := h.down
        omega
      | infty =>
        obtain ⟨y, ⟨k, rfl⟩, b, _⟩ := ((L skyPrinInfty).preserves _ .infty natInf_fin_dir natInf_fin_sup).1 a
        have h := (g (k + 1)).app (.fin k) b
        have hle : k + 1 ≤ k := h.down
        omega
    -- So `unit skyPrinInfty : skyPrinInfty → G0^* (L skyPrinInfty)` maps `PUnit.unit` at `.prinInfty` into empty!
    exact hL_empty .infty ((unit skyPrinInfty).app .prinInfty PUnit.unit)

/-! ### Section 4: Part 4 (Refutation of `H₀^*` Restriction and `V̄ ≅ V ∘ F₀^*`) -/

private theorem part4 :
    (¬ PreservesDirSup H0Map) ∧
    (∃ T : FunOmega idlNatInfPoset, ¬ PreservesDirColim natInfPoset (precompPosetFun H0Map T.toFun)) ∧
    (∀ (hF₀ : PreservesDirSup F0Map),
      ∃ T : FunOmega idlNatInfPoset,
        ¬ Nonempty (CatNatIso ((extVBar constUnitContra).obj T)
          ((extV constUnitContra).obj (precompOmega F0Map hF₀ T)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hH0
    have hsup := hH0 _ .infty natInf_fin_dir natInf_fin_sup
    have hle : idlNatInfPoset.le (H0Map.toFun .infty) .natIdeal := by
      apply hsup.2
      rintro y ⟨x, ⟨n, rfl⟩, rfl⟩
      trivial
    exact hle
  · refine ⟨skyPrinInfty, fun hpres => ?_⟩
    have h1 := (hpres _ .infty natInf_fin_dir natInf_fin_sup).1 PUnit.unit
    obtain ⟨x, ⟨n, rfl⟩, b, _⟩ := h1
    exact PEmpty.elim b
  · intro hF₀
    refine ⟨skyPrinInfty, fun ⟨iso⟩ => ?_⟩
    let x : ((extVBar constUnitContra).obj skyPrinInfty).obj PUnit.unit :=
      Quot.mk _ ⟨.infty, PUnit.unit, PUnit.unit⟩
    let y : ((extV constUnitContra).obj (precompOmega F0Map hF₀ skyPrinInfty)).obj PUnit.unit :=
      iso.hom.app PUnit.unit x
    exact Quot.lift (fun p => PEmpty.elim p.2.1) (fun _ _ _ => rfl) y

end OMA_mo_512813_Proof

namespace OMA_mo_512813_Proof

/-! ### Section 5: Part 5 (Corrected Proposition 21.1.4.1) and `OMA.solution` -/

private theorem extV_iso_extVBar {J : SmallCat} (U : ContraNatInfFun J)
    (hG₀ : PreservesDirSup G0Map) :
    ∃ (e : ∀ S, CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hG₀ S))),
      ∀ {A B : FunOmega natInfPoset} (f : FunOmegaHom A B),
        catNatComp ((extV U).map f) (e B).hom =
        catNatComp (e A).hom ((extVBar U).map (precompOmegaNat G0Map hG₀ f)) := by
  let homFun : ∀ S : FunOmega natInfPoset, CatNat ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hG₀ S)) :=
    fun S =>
      { app := fun j =>
          Quot.lift (fun p => Quot.mk (CoendFullRel U (precompOmega G0Map hG₀ S).toFun j) ⟨.fin p.1, p.2.1, p.2.2⟩) (by
            intro a b hab
            cases hab with
            | step h s u =>
              apply Quot.sound
              exact CoendFullRel.step (T := (precompOmega G0Map hG₀ S).toFun)
                (show natInfLe (.fin _) (.fin _) from h) s u)
        naturality := fun f x => by
          induction x using Quot.ind with
          | _ p => rfl }
  -- Helper: backward map on `⟨c, s, u⟩`
  let backElem : ∀ (S : FunOmega natInfPoset) (j : J.Obj)
      (p : Σ c : NatInf, (precompOmega G0Map hG₀ S).toFun.obj (H0Map.toFun c) × (U.obj c).obj j),
      ((extV U).obj S).obj j := fun S j p =>
    match p with
    | ⟨.fin n, s, u⟩ => Quot.mk (CoendNatRel U S.toFun j) ⟨n, s, u⟩
    | ⟨.infty, s, u⟩ =>
        let hex := (S.preserves _ .infty natInf_fin_dir natInf_fin_sup).1 s
        let x := Classical.choose hex
        let hx : ∃ n, x = .fin n := (Classical.choose_spec hex).1
        let n := Classical.choose hx
        let hn : x = .fin n := Classical.choose_spec hx
        let s' : S.toFun.obj (.fin n) := cast (congrArg S.toFun.obj hn) (Classical.choose (Classical.choose_spec hex).2)
        Quot.mk (CoendNatRel U S.toFun j) ⟨n, s', (U.map (show natInfLe (.fin n) .infty from True.intro)).app j u⟩
  have hback_infty : ∀ (S : FunOmega natInfPoset) (j : J.Obj) (n : Nat)
      (s' : S.toFun.obj (.fin n)) (s : S.toFun.obj .infty)
      (hs : S.toFun.map (show natInfPoset.le (.fin n) .infty from True.intro) s' = s)
      (u : (U.obj .infty).obj j),
      backElem S j ⟨.infty, s, u⟩ =
        Quot.mk (CoendNatRel U S.toFun j) ⟨n, s', (U.map (show natInfLe (.fin n) .infty from True.intro)).app j u⟩ := by
    intro S j n s' s hs u
    dsimp only [backElem]
    let hex := (S.preserves _ .infty natInf_fin_dir natInf_fin_sup).1 s
    let x := Classical.choose hex
    let hx : ∃ k, x = .fin k := (Classical.choose_spec hex).1
    let k := Classical.choose hx
    let hk : x = .fin k := Classical.choose_spec hx
    let b0 := Classical.choose (Classical.choose_spec hex).2
    have hb0 : S.toFun.map (natInf_fin_sup.1 x hx) b0 = s := Classical.choose_spec (Classical.choose_spec hex).2
    let sk : S.toFun.obj (.fin k) := cast (congrArg S.toFun.obj hk) b0
    have hsk : S.toFun.map (show natInfPoset.le (.fin k) .infty from True.intro) sk = s := by
      have hcast : ∀ {a b : NatInf} (hab : a = b) (ha : natInfPoset.le a .infty) (hb : natInfPoset.le b .infty)
          (v : S.toFun.obj a), S.toFun.map hb (cast (congrArg S.toFun.obj hab) v) = S.toFun.map ha v := by
        rintro _ _ rfl _ _ _; rfl
      exact (hcast hk (natInf_fin_sup.1 x hx) True.intro b0).trans hb0
    have hdir := (S.preserves _ .infty natInf_fin_dir natInf_fin_sup).2 (.fin k) (.fin n)
      ⟨k, rfl⟩ ⟨n, rfl⟩ sk s' (hsk.trans hs.symm)
    obtain ⟨z, ⟨m, rfl⟩, hkm, hnm, heq⟩ := hdir
    have h1 : Quot.mk (CoendNatRel U S.toFun j) ⟨k, sk, (U.map (show natInfLe (.fin k) .infty from True.intro)).app j u⟩ =
        Quot.mk (CoendNatRel U S.toFun j) ⟨m, S.toFun.map hkm sk, (U.map (show natInfLe (.fin m) .infty from True.intro)).app j u⟩ := by
      have hcomp := U.map_comp (show natInfLe (.fin k) (.fin m) from hkm) (show natInfLe (.fin m) .infty from True.intro) j u
      rw [hcomp]
      exact Quot.sound (CoendNatRel.step hkm sk ((U.map (show natInfLe (.fin m) .infty from True.intro)).app j u))
    have h2 : Quot.mk (CoendNatRel U S.toFun j) ⟨n, s', (U.map (show natInfLe (.fin n) .infty from True.intro)).app j u⟩ =
        Quot.mk (CoendNatRel U S.toFun j) ⟨m, S.toFun.map hnm s', (U.map (show natInfLe (.fin m) .infty from True.intro)).app j u⟩ := by
      have hcomp := U.map_comp (show natInfLe (.fin n) (.fin m) from hnm) (show natInfLe (.fin m) .infty from True.intro) j u
      rw [hcomp]
      exact Quot.sound (CoendNatRel.step hnm s' ((U.map (show natInfLe (.fin m) .infty from True.intro)).app j u))
    rw [h1, h2, heq]
  let invFun : ∀ S : FunOmega natInfPoset, CatNat ((extVBar U).obj (precompOmega G0Map hG₀ S)) ((extV U).obj S) :=
    fun S =>
      { app := fun j =>
          Quot.lift (backElem S j) (by
            intro a b hab
            cases hab with
            | @step c₁ c₂ h t u =>
              cases c₁ with
              | fin m =>
                cases c₂ with
                | fin n =>
                  exact Quot.sound (CoendNatRel.step h t u)
                | infty =>
                  exact (hback_infty S j m t (S.toFun.map (show natInfPoset.le (.fin m) .infty from True.intro) t) rfl u).symm
              | infty =>
                cases c₂ with
                | fin _ => exact False.elim h
                | infty =>
                  change backElem S j ⟨.infty, t, (U.map (show natInfLe .infty .infty from True.intro)).app j u⟩ =
                    backElem S j ⟨.infty, S.toFun.map (natInfPoset.le_refl .infty) t, u⟩
                  rw [U.map_id .infty j u]
                  exact congrArg (fun z => backElem S j ⟨.infty, z, u⟩) (S.toFun.map_id .infty t).symm)
        naturality := fun {j₁ j₂} f x => by
          induction x using Quot.ind with
          | _ p =>
            rcases p with ⟨c, t, u⟩
            cases c with
            | fin n => rfl
            | infty =>
              obtain ⟨y, ⟨n, rfl⟩, s', hs'⟩ := (S.preserves _ .infty natInf_fin_dir natInf_fin_sup).1 t
              change backElem S j₂ ⟨.infty, t, (U.obj .infty).map f u⟩ =
                ((extV U).obj S).map f (backElem S j₁ ⟨.infty, t, u⟩)
              rw [hback_infty S j₂ n s' t hs' ((U.obj .infty).map f u),
                  hback_infty S j₁ n s' t hs' u]
              change Quot.mk (CoendNatRel U S.toFun j₂) ⟨n, s', (U.map (show natInfLe (.fin n) .infty from True.intro)).app j₂ ((U.obj .infty).map f u)⟩ =
                Quot.mk (CoendNatRel U S.toFun j₂) ⟨n, s', (U.obj (.fin n)).map f ((U.map (show natInfLe (.fin n) .infty from True.intro)).app j₁ u)⟩
              rw [(U.map (show natInfLe (.fin n) .infty from True.intro)).naturality f u] }
  refine ⟨fun S => ⟨homFun S, invFun S, ?_, ?_⟩, ?_⟩
  · intro j x
    induction x using Quot.ind with
    | _ p => rfl
  · intro j y
    induction y using Quot.ind with
    | _ p =>
      rcases p with ⟨c, t, u⟩
      cases c with
      | fin n => rfl
      | infty =>
        obtain ⟨y, ⟨n, rfl⟩, s', hs'⟩ := (S.preserves _ .infty natInf_fin_dir natInf_fin_sup).1 t
        change (homFun S).app j (backElem S j ⟨.infty, t, u⟩) = Quot.mk _ ⟨.infty, t, u⟩
        rw [hback_infty S j n s' t hs' u]
        change Quot.mk (CoendFullRel U (precompOmega G0Map hG₀ S).toFun j)
            ⟨.fin n, s', (U.map (show natInfLe (.fin n) .infty from True.intro)).app j u⟩ =
          Quot.mk _ ⟨.infty, t, u⟩
        rw [← hs']
        exact Quot.sound (CoendFullRel.step (T := (precompOmega G0Map hG₀ S).toFun)
          (show natInfLe (.fin n) .infty from True.intro) s' u)
  · intro A B f
    apply catNat_ext; intro j x
    induction x using Quot.ind with
    | _ p => rfl

/-- Under `IsPointwiseFlat U`, two elements are equal in `Quot (CoendFullRel U T j)` iff
    they become equal at some common roof `c₃ ≥ c₁, c₂` with `u₃ : U(c₃)(j)`. -/
private theorem coendFull_eq_iff_roof {J : SmallCat} {U : ContraNatInfFun J}
    (hflat : IsPointwiseFlat U) (T : PosetFun idlNatInfPoset) (j : J.Obj)
    (p q : Σ c : NatInf, T.obj (H0Map.toFun c) × (U.obj c).obj j) :
    Quot.mk (CoendFullRel U T j) p = Quot.mk (CoendFullRel U T j) q ↔
      ∃ (c₃ : NatInf) (h₁ : natInfLe p.1 c₃) (h₂ : natInfLe q.1 c₃) (u₃ : (U.obj c₃).obj j),
        (U.map h₁).app j u₃ = p.2.2 ∧ (U.map h₂).app j u₃ = q.2.2 ∧
        T.map (H0Map.mono h₁) p.2.1 = T.map (H0Map.mono h₂) q.2.1 := by
  let R : (Σ c : NatInf, T.obj (H0Map.toFun c) × (U.obj c).obj j) →
          (Σ c : NatInf, T.obj (H0Map.toFun c) × (U.obj c).obj j) → Prop :=
    fun p q =>
      ∃ (c₃ : NatInf) (h₁ : natInfLe p.1 c₃) (h₂ : natInfLe q.1 c₃) (u₃ : (U.obj c₃).obj j),
        (U.map h₁).app j u₃ = p.2.2 ∧ (U.map h₂).app j u₃ = q.2.2 ∧
        T.map (H0Map.mono h₁) p.2.1 = T.map (H0Map.mono h₂) q.2.1
  have hR_refl : ∀ x, R x x := fun x =>
    ⟨x.1, natInfPoset.le_refl x.1, natInfPoset.le_refl x.1, x.2.2, U.map_id x.1 j x.2.2, U.map_id x.1 j x.2.2, rfl⟩
  have hR_symm : ∀ {x y}, R x y → R y x := fun ⟨c₃, h₁, h₂, u₃, hu₁, hu₂, ht⟩ =>
    ⟨c₃, h₂, h₁, u₃, hu₂, hu₁, ht.symm⟩
  have hR_trans : ∀ {x y z}, R x y → R y z → R x z := by
    rintro x y z ⟨c₁, hx₁, hy₁, u₁, hux₁, huy₁, htx₁⟩ ⟨c₂, hy₂, hz₂, u₂, huy₂, huz₂, htz₂⟩
    obtain ⟨c₃, hc₁, hc₂, u₃, hu₁, hu₂⟩ := (hflat j).2 c₁ c₂ u₁ u₂
    refine ⟨c₃, natInfPoset.le_trans hx₁ hc₁, natInfPoset.le_trans hz₂ hc₂, u₃, ?_, ?_, ?_⟩
    · rw [U.map_comp hx₁ hc₁, hu₁, hux₁]
    · rw [U.map_comp hz₂ hc₂, hu₂, huz₂]
    · rw [T.map_comp (H0Map.mono hx₁) (H0Map.mono hc₁), htx₁, ← T.map_comp,
        T.map_comp (H0Map.mono hy₂) (H0Map.mono hc₂), htz₂, ← T.map_comp]
  constructor
  · intro heq
    -- Lift `R` to `Quot (CoendFullRel U T j) → Quot (CoendFullRel U T j) → Prop`
    let liftR : Quot (CoendFullRel U T j) → Quot (CoendFullRel U T j) → Prop :=
      Quot.lift (fun a => Quot.lift (fun b => R a b) (by
        intro b₁ b₂ hb
        apply propext
        have hstep : R b₁ b₂ := by
          cases hb with
          | @step c₁ c₂ h t u =>
            exact ⟨c₂, h, natInfPoset.le_refl c₂, u, rfl, U.map_id c₂ j u, by rw [T.map_id]⟩
        exact ⟨fun h => hR_trans h hstep, fun h => hR_trans h (hR_symm hstep)⟩)) (by
        intro a₁ a₂ ha
        funext q'
        induction q' using Quot.ind with
        | _ b =>
          apply propext
          have hstep : R a₁ a₂ := by
            cases ha with
            | @step c₁ c₂ h t u =>
              exact ⟨c₂, h, natInfPoset.le_refl c₂, u, rfl, U.map_id c₂ j u, by rw [T.map_id]⟩
          exact ⟨fun h => hR_trans (hR_symm hstep) h, fun h => hR_trans hstep h⟩)
    exact Eq.mp (congrArg (liftR (Quot.mk _ p)) heq) (hR_refl p)
  · rintro ⟨c₃, h₁, h₂, u₃, hu₁, hu₂, ht⟩
    have hstep1 : Quot.mk (CoendFullRel U T j) p =
        Quot.mk (CoendFullRel U T j) ⟨c₃, T.map (H0Map.mono h₁) p.2.1, u₃⟩ := by
      have hp : p = ⟨p.1, p.2.1, (U.map h₁).app j u₃⟩ := by rw [hu₁]
      exact (congrArg (Quot.mk (CoendFullRel U T j)) hp).trans (Quot.sound (CoendFullRel.step h₁ p.2.1 u₃))
    have hstep2 : Quot.mk (CoendFullRel U T j) q =
        Quot.mk (CoendFullRel U T j) ⟨c₃, T.map (H0Map.mono h₂) q.2.1, u₃⟩ := by
      have hq : q = ⟨q.1, q.2.1, (U.map h₂).app j u₃⟩ := by rw [hu₂]
      exact (congrArg (Quot.mk (CoendFullRel U T j)) hq).trans (Quot.sound (CoendFullRel.step h₂ q.2.1 u₃))
    rw [hstep1, hstep2, ht]

private theorem flat_imp_lex_extVBar {J : SmallCat} {U : ContraNatInfFun J}
    (hflat : IsPointwiseFlat U) : IsLeftExactOmega (extVBar U) := by
  refine ⟨?_, ?_⟩
  · intro T hT j
    cases T with | mk fT hpres =>
    dsimp only at hT; subst hT
    obtain ⟨c₀, ⟨u₀⟩⟩ := (hflat j).1
    refine ⟨Quot.mk _ ⟨c₀, PUnit.unit, u₀⟩, fun x => ?_⟩
    induction x using Quot.ind with
    | _ p =>
      apply (coendFull_eq_iff_roof hflat (termPosetFun idlNatInfPoset) j p ⟨c₀, PUnit.unit, u₀⟩).mpr
      obtain ⟨c₃, h₁, h₂, u₃, hu₁, hu₂⟩ := (hflat j).2 p.1 c₀ p.2.2 u₀
      exact ⟨c₃, h₁, h₂, u₃, hu₁, hu₂, rfl⟩
  · intro A B E α β Pb hPb p₁ p₂ hp₁ hp₂ j
    cases Pb with | mk fPb hpres =>
    dsimp only at hPb; subst hPb
    have hp₁' : ∀ x u, p₁.app x u = u.1.1 := hp₁
    have hp₂' : ∀ x u, p₂.app x u = u.1.2 := hp₂
    refine ⟨?_, ?_⟩
    · intro x y hxy
      induction x using Quot.ind with
      | _ p =>
      induction y using Quot.ind with
      | _ q =>
        have h1 : Quot.mk (CoendFullRel U A.toFun j) ⟨p.1, p.2.1.1.1, p.2.2⟩ =
            Quot.mk (CoendFullRel U A.toFun j) ⟨q.1, q.2.1.1.1, q.2.2⟩ := by
          have := congrArg (fun z => z.1.1) hxy
          change Quot.mk (CoendFullRel U A.toFun j) ⟨p.1, p₁.app _ p.2.1, p.2.2⟩ =
            Quot.mk (CoendFullRel U A.toFun j) ⟨q.1, p₁.app _ q.2.1, q.2.2⟩ at this
          rwa [hp₁', hp₁'] at this
        have h2 : Quot.mk (CoendFullRel U B.toFun j) ⟨p.1, p.2.1.1.2, p.2.2⟩ =
            Quot.mk (CoendFullRel U B.toFun j) ⟨q.1, q.2.1.1.2, q.2.2⟩ := by
          have := congrArg (fun z => z.1.2) hxy
          change Quot.mk (CoendFullRel U B.toFun j) ⟨p.1, p₂.app _ p.2.1, p.2.2⟩ =
            Quot.mk (CoendFullRel U B.toFun j) ⟨q.1, p₂.app _ q.2.1, q.2.2⟩ at this
          rwa [hp₂', hp₂'] at this
        obtain ⟨c₃, h₁a, h₂a, u₃, hu₁a, hu₂a, ha⟩ := (coendFull_eq_iff_roof hflat A.toFun j _ _).mp h1
        obtain ⟨c₄, h₁b, h₂b, u₄, hu₁b, hu₂b, hb⟩ := (coendFull_eq_iff_roof hflat B.toFun j _ _).mp h2
        obtain ⟨c₅, hc₃, hc₄, u₅, hu₃, hu₄⟩ := (hflat j).2 c₃ c₄ u₃ u₄
        apply (coendFull_eq_iff_roof hflat (pbPosetFun α β) j p q).mpr
        refine ⟨c₅, natInfPoset.le_trans h₁a hc₃, natInfPoset.le_trans h₂a hc₃, u₅, ?_, ?_, ?_⟩
        · rw [U.map_comp h₁a hc₃, hu₃, hu₁a]
        · rw [U.map_comp h₂a hc₃, hu₃, hu₂a]
        · apply Subtype.ext; apply Prod.ext
          · change A.toFun.map _ p.2.1.1.1 = A.toFun.map _ q.2.1.1.1
            rw [A.toFun.map_comp (H0Map.mono h₁a) (H0Map.mono hc₃), ha, ← A.toFun.map_comp]
          · change B.toFun.map _ p.2.1.1.2 = B.toFun.map _ q.2.1.1.2
            rw [B.toFun.map_comp (H0Map.mono h₁b) (H0Map.mono hc₄), hb, ← B.toFun.map_comp]
    · rintro ⟨⟨x, y⟩, hxy⟩
      induction x using Quot.ind with
      | _ p =>
      induction y using Quot.ind with
      | _ q =>
        have hE : Quot.mk (CoendFullRel U E.toFun j) ⟨p.1, α.app (H0Map.toFun p.1) p.2.1, p.2.2⟩ =
            Quot.mk (CoendFullRel U E.toFun j) ⟨q.1, β.app (H0Map.toFun q.1) q.2.1, q.2.2⟩ := hxy
        obtain ⟨c₃, h₁, h₂, u₃, hu₁, hu₂, heq⟩ := (coendFull_eq_iff_roof hflat E.toFun j _ _).mp hE
        have hcompat : α.app (H0Map.toFun c₃) (A.toFun.map (H0Map.mono h₁) p.2.1) =
            β.app (H0Map.toFun c₃) (B.toFun.map (H0Map.mono h₂) q.2.1) := by
          rw [α.naturality, β.naturality, heq]
        let w : (pbPosetFun α β).obj (H0Map.toFun c₃) :=
          ⟨(A.toFun.map (H0Map.mono h₁) p.2.1, B.toFun.map (H0Map.mono h₂) q.2.1), hcompat⟩
        refine ⟨Quot.mk _ ⟨c₃, w, u₃⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · change Quot.mk (CoendFullRel U A.toFun j) ⟨c₃, p₁.app _ w, u₃⟩ = Quot.mk (CoendFullRel U A.toFun j) p
          rw [hp₁']
          apply (coendFull_eq_iff_roof hflat A.toFun j _ p).mpr
          exact ⟨c₃, natInfPoset.le_refl c₃, h₁, u₃, U.map_id c₃ j u₃, hu₁, by rw [A.toFun.map_id]⟩
        · change Quot.mk (CoendFullRel U B.toFun j) ⟨c₃, p₂.app _ w, u₃⟩ = Quot.mk (CoendFullRel U B.toFun j) q
          rw [hp₂']
          apply (coendFull_eq_iff_roof hflat B.toFun j _ q).mpr
          exact ⟨c₃, natInfPoset.le_refl c₃, h₂, u₃, U.map_id c₃ j u₃, hu₂, by rw [B.toFun.map_id]⟩

private theorem lex_extV_imp_flat {J : SmallCat} {U : ContraNatInfFun J}
    (hU : PreservesCofilteredLim U) (hlex : IsLeftExactOmega (extV U)) :
    IsPointwiseFlat U := by
  let termOmega : FunOmega natInfPoset :=
    ⟨termPosetFun natInfPoset, fun S s hS _ =>
      ⟨fun _ => let ⟨x, hx⟩ := hS.1; ⟨x, hx, PUnit.unit, rfl⟩,
       fun x y hx hy _ _ _ => let ⟨z, hz, hxz, hyz⟩ := hS.2 x y hx hy; ⟨z, hz, hxz, hyz, rfl⟩⟩⟩
  intro j
  obtain ⟨t, ht⟩ := hlex.1 termOmega rfl j
  -- Step 1: Nonempty
  have hne : ∃ c : NatInf, Nonempty ((U.obj c).obj j) := by
    induction t using Quot.ind with
    | _ p => exact ⟨.fin p.1, ⟨p.2.2⟩⟩
  -- Step 2: For any `n₁, n₂ : Nat`, `u₁ : U(fin n₁)(j)`, `u₂ : U(fin n₂)(j)`,
  -- there exists `k ≥ max n₁ n₂` and `u₃ : U(fin k)(j)` restricting to `u₁, u₂`.
  have hfin_roof : ∀ (n₁ n₂ : Nat) (u₁ : (U.obj (.fin n₁)).obj j) (u₂ : (U.obj (.fin n₂)).obj j),
      ∃ (k : Nat) (h₁ : n₁ ≤ k) (h₂ : n₂ ≤ k) (u₃ : (U.obj (.fin k)).obj j),
        (U.map (show natInfLe (.fin n₁) (.fin k) from h₁)).app j u₃ = u₁ ∧
        (U.map (show natInfLe (.fin n₂) (.fin k) from h₂)).app j u₃ = u₂ := by
    intro n₁ n₂ u₁ u₂
    let α : FunOmegaHom (repFin n₁) termOmega := ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩
    let β : FunOmegaHom (repFin n₂) termOmega := ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩
    let Pb : FunOmega natInfPoset :=
      ⟨pbPosetFun α β, by
        intro S s hS hs
        refine ⟨?_, ?_⟩
        · intro ⟨⟨a, b⟩, _⟩
          obtain ⟨x₁, hx₁, a', _⟩ := ((repFin n₁).preserves S s hS hs).1 a
          obtain ⟨x₂, hx₂, b', _⟩ := ((repFin n₂).preserves S s hS hs).1 b
          obtain ⟨z, hz, hx₁z, hx₂z⟩ := hS.2 x₁ x₂ hx₁ hx₂
          exact ⟨z, hz, ⟨((repFin n₁).toFun.map hx₁z a', (repFin n₂).toFun.map hx₂z b'), rfl⟩, rfl⟩
        · intro x y hx hy _ _ _
          obtain ⟨z, hz, hxz, hyz⟩ := hS.2 x y hx hy
          exact ⟨z, hz, hxz, hyz, rfl⟩⟩
    let p₁ : FunOmegaHom Pb (repFin n₁) := ⟨fun _ u => u.1.1, fun _ _ => rfl⟩
    let p₂ : FunOmegaHom Pb (repFin n₂) := ⟨fun _ u => u.1.2, fun _ _ => rfl⟩
    have hbij := hlex.2 (repFin n₁) (repFin n₂) termOmega α β Pb rfl p₁ p₂
      (fun _ _ => rfl) (fun _ _ => rfl) j
    let x₁ : ((extV U).obj (repFin n₁)).obj j := Quot.mk _ ⟨n₁, ⟨Nat.le_refl n₁⟩, u₁⟩
    let x₂ : ((extV U).obj (repFin n₂)).obj j := Quot.mk _ ⟨n₂, ⟨Nat.le_refl n₂⟩, u₂⟩
    have heqE : ((extV U).map α).app j x₁ = ((extV U).map β).app j x₂ :=
      (ht _).trans (ht _).symm
    obtain ⟨w, hw⟩ := hbij.2 ⟨(x₁, x₂), heqE⟩
    induction w using Quot.ind with
    | _ p =>
      rcases p with ⟨k, ⟨⟨hk₁, hk₂⟩, _⟩, u₃⟩
      have hw1 : Quot.mk (CoendNatRel U (repFin n₁).toFun j) ⟨k, hk₁, u₃⟩ = x₁ :=
        congrArg (fun z => z.1.1) hw
      have hw2 : Quot.mk (CoendNatRel U (repFin n₂).toFun j) ⟨k, hk₂, u₃⟩ = x₂ :=
        congrArg (fun z => z.1.2) hw
      -- Extract `U.map hk₁ u₃ = u₁` by lifting `⟨m, hm, u⟩ ↦ U.map hm u : U(fin n₁)(j)`!
      let eval1 : ((extV U).obj (repFin n₁)).obj j → (U.obj (.fin n₁)).obj j :=
        Quot.lift (fun q => (U.map (show natInfLe (.fin n₁) (.fin q.1) from q.2.1.down)).app j q.2.2) (by
          intro a b hab
          cases hab with
          | step h s u =>
            dsimp only
            exact (U.map_comp (show natInfLe (.fin n₁) (.fin _) from s.down)
              (show natInfLe (.fin _) (.fin _) from h) j u).symm)
      let eval2 : ((extV U).obj (repFin n₂)).obj j → (U.obj (.fin n₂)).obj j :=
        Quot.lift (fun q => (U.map (show natInfLe (.fin n₂) (.fin q.1) from q.2.1.down)).app j q.2.2) (by
          intro a b hab
          cases hab with
          | step h s u =>
            dsimp only
            exact (U.map_comp (show natInfLe (.fin n₂) (.fin _) from s.down)
              (show natInfLe (.fin _) (.fin _) from h) j u).symm)
      have hu1 : (U.map (show natInfLe (.fin n₁) (.fin k) from hk₁.down)).app j u₃ = u₁ := by
        have := congrArg eval1 hw1
        dsimp only [eval1, x₁] at this
        rwa [U.map_id] at this
      have hu2 : (U.map (show natInfLe (.fin n₂) (.fin k) from hk₂.down)).app j u₃ = u₂ := by
        have := congrArg eval2 hw2
        dsimp only [eval2, x₂] at this
        rwa [U.map_id] at this
      exact ⟨k, hk₁.down, hk₂.down, u₃, hu1, hu2⟩
  -- Step 3: From `hfin_roof`, `U(fin n)(j)` is a subsingleton for every `n`,
  -- and by `PreservesCofilteredLim U`, `U(.infty)(j)` is also a subsingleton!
  have hsub_fin : ∀ n (a b : (U.obj (.fin n)).obj j), a = b := by
    intro n a b
    obtain ⟨k, h₁, _, u₃, ha, hb⟩ := hfin_roof n n a b
    exact ha.symm.trans hb
  have hsub_infty : ∀ (a b : (U.obj .infty).obj j), a = b := by
    intro a b
    apply (hU j).1
    apply Subtype.ext; funext n
    exact hsub_fin n _ _
  refine ⟨hne, fun c₁ c₂ u₁ u₂ => ?_⟩
  cases c₁ with
  | fin n₁ =>
    cases c₂ with
    | fin n₂ =>
      obtain ⟨k, h₁, h₂, u₃, hu₁, hu₂⟩ := hfin_roof n₁ n₂ u₁ u₂
      exact ⟨.fin k, h₁, h₂, u₃, hu₁, hu₂⟩
    | infty =>
      exact ⟨.infty, trivial, trivial, u₂, hsub_fin n₁ _ _, U.map_id .infty j u₂⟩
  | infty =>
    cases c₂ with
    | fin n₂ =>
      exact ⟨.infty, trivial, trivial, u₁, U.map_id .infty j u₁, hsub_fin n₂ _ _⟩
    | infty =>
      exact ⟨.infty, trivial, trivial, u₁, U.map_id .infty j u₁, (U.map_id .infty j u₁).trans (hsub_infty u₁ u₂)⟩

private theorem part5 (J : SmallCat) (U : ContraNatInfFun J) (hU : PreservesCofilteredLim U) :
    (∀ (hG₀ : PreservesDirSup G0Map),
      ∃ (e : ∀ S, CatNatIso ((extV U).obj S) ((extVBar U).obj (precompOmega G0Map hG₀ S))),
        ∀ {A B : FunOmega natInfPoset} (f : FunOmegaHom A B),
          catNatComp ((extV U).map f) (e B).hom =
          catNatComp (e A).hom ((extVBar U).map (precompOmegaNat G0Map hG₀ f))) ∧
    (IsLeftExactOmega (extV U) ↔ IsLeftExactOmega (extVBar U)) ∧
    (IsLeftExactOmega (extVBar U) ↔ IsPointwiseFlat U) := by
  have hbar_to_v : IsLeftExactOmega (extVBar U) → IsLeftExactOmega (extV U) := by
    have hp1 := part1 natInfPoset idlNatInfPoset F0Map G0Map galoisSection_F0_G0 preservesDirSup_G0
    exact (hp1.2 hp1.1).2.2 J (extV U) (extVBar U) (extV_iso_extVBar U preservesDirSup_G0)
  have hv_to_flat : IsLeftExactOmega (extV U) → IsPointwiseFlat U := lex_extV_imp_flat hU
  have hflat_to_bar : IsPointwiseFlat U → IsLeftExactOmega (extVBar U) := flat_imp_lex_extVBar
  exact ⟨fun hG₀ => extV_iso_extVBar U hG₀,
    ⟨fun h => hflat_to_bar (hv_to_flat h), hbar_to_v⟩,
    ⟨fun h => hv_to_flat (hbar_to_v h), hflat_to_bar⟩⟩

end OMA_mo_512813_Proof

theorem OMA.solution : type_of% @OMA.S_mo_512813.main :=
  ⟨OMA_mo_512813_Proof.part1,
   OMA_mo_512813_Proof.part2,
   OMA_mo_512813_Proof.part3,
   OMA_mo_512813_Proof.part4,
   OMA_mo_512813_Proof.part5⟩
