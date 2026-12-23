import Mathlib.Logic.Equiv.Defs

/-!
# Recovering an S-indexed category from a cloven fibered category over S

Source: https://mathoverflow.net/questions/346833

Given a base category `S`, the Grothendieck construction associates to every `S`-indexed category
(pseudofunctor `S^op -> Cat`) a cloven fibered category (Grothendieck fibration with cleavage)
over `S`. Conversely, every cloven fibered category `E -> S` determines an `S`-indexed category
whose Grothendieck construction is fibered-equivalent to `E` over `S`.

Conventions:
* `Cat`, `Func`, `NatIso`, `IndexedCat`, and `ClovenFib` give a self-contained formulation of
  small categories, pseudofunctors `S^op -> Cat` (with full unit and associativity coherence laws),
  and cloven Grothendieck fibrations (with chosen Cartesian lifts and their universal property).
* `grothendieck` is the standard Grothendieck construction `IndexedCat S -> ClovenFib S`.
* `FibEquiv` is an equivalence of fibered categories over `S` with vertical unit and counit.
* `main` asserts both:
  1. Every cloven fibered category `E` over any base category `S` arises (up to fibered equivalence
     over `S`) as the Grothendieck construction of an `S`-indexed category `F`.
  2. Non-degeneracy: there exist a base category `S` with a morphism `u : I -> J` between distinct
     objects `I != J` and a cloven fibration `E` over `S` whose fibers over `I` and `J` have
     strictly different sizes (at least two distinct objects over `I`, a unique object over `J`).
-/

namespace OMA.S_mo_346833

/-- A small category (with standard composition order `comp g f = g ∘ f`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- Transport a morphism along equalities of its domain and codomain. -/
abbrev castHom (S : Cat) {I I' J J' : S.Obj} (hI : I = I') (hJ : J = J') (u : S.Hom I J) :
    S.Hom I' J' :=
  hI ▸ hJ ▸ u

/-- A functor between small categories. -/
structure Func (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor on `C`. -/
abbrev idFunc (C : Cat) : Func C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors `G ∘ F`. -/
abbrev compFunc {C D E : Cat} (G : Func D E) (F : Func C D) : Func C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural isomorphism between parallel functors `F, G : C -> D`. -/
structure NatIso {C D : Cat} (F G : Func C D) where
  hom : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  inv : ∀ X : C.Obj, D.Hom (G.obj X) (F.obj X)
  hom_inv : ∀ X : C.Obj, D.comp (hom X) (inv X) = D.id (G.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (inv X) (hom X) = D.id (F.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (hom Y) (F.map f) = D.comp (G.map f) (hom X)

/-- An `S`-indexed category (a pseudofunctor `S^op -> Cat` with full coherence laws). -/
structure IndexedCat (S : Cat) where
  fiber : S.Obj → Cat
  reindex : ∀ {I J : S.Obj}, S.Hom I J → Func (fiber J) (fiber I)
  idIso : ∀ I : S.Obj, NatIso (reindex (S.id I)) (idFunc (fiber I))
  compIso : ∀ {I J K : S.Obj} (v : S.Hom J K) (u : S.Hom I J),
    NatIso (reindex (S.comp v u)) (compFunc (reindex u) (reindex v))
  left_unit : ∀ {I J : S.Obj} (u : S.Hom I J) (y : (fiber J).Obj),
    Eq.ndrec (motive := fun u' => (fiber I).Hom ((reindex u).obj y) ((reindex u').obj y))
      ((fiber I).comp ((compIso (S.id J) u).inv y) ((reindex u).map ((idIso J).inv y)))
      (S.id_comp u) = (fiber I).id ((reindex u).obj y)
  right_unit : ∀ {I J : S.Obj} (u : S.Hom I J) (y : (fiber J).Obj),
    Eq.ndrec (motive := fun u' => (fiber I).Hom ((reindex u).obj y) ((reindex u').obj y))
      ((fiber I).comp ((compIso u (S.id I)).inv y) ((idIso I).inv ((reindex u).obj y)))
      (S.comp_id u) = (fiber I).id ((reindex u).obj y)
  assoc_coh : ∀ {I J K L : S.Obj} (w : S.Hom K L) (v : S.Hom J K) (u : S.Hom I J)
      (z : (fiber L).Obj),
    Eq.ndrec
      (motive := fun u' =>
        (fiber I).Hom ((reindex u).obj ((reindex v).obj ((reindex w).obj z))) ((reindex u').obj z))
      ((fiber I).comp ((compIso w (S.comp v u)).inv z) ((compIso v u).inv ((reindex w).obj z)))
      (S.assoc w v u) =
    (fiber I).comp ((compIso (S.comp w v) u).inv z) ((reindex u).map ((compIso w v).inv z))

/-- A cloven Grothendieck fibration over `S`. -/
structure ClovenFib (S : Cat) where
  tot : Cat
  proj : Func tot S
  liftObj : ∀ {I J : S.Obj}, S.Hom I J → (y : tot.Obj) → proj.obj y = J → tot.Obj
  liftObj_proj : ∀ {I J : S.Obj} (u : S.Hom I J) (y : tot.Obj) (hy : proj.obj y = J),
    proj.obj (liftObj u y hy) = I
  liftHom : ∀ {I J : S.Obj} (u : S.Hom I J) (y : tot.Obj) (hy : proj.obj y = J),
    tot.Hom (liftObj u y hy) y
  liftHom_proj : ∀ {I J : S.Obj} (u : S.Hom I J) (y : tot.Obj) (hy : proj.obj y = J),
    castHom S (liftObj_proj u y hy) hy (proj.map (liftHom u y hy)) = u
  lift_factor : ∀ {I J : S.Obj} (u : S.Hom I J) (y : tot.Obj) (hy : proj.obj y = J)
      (z : tot.Obj) (w : S.Hom (proj.obj z) I) (ψ : tot.Hom z y),
    castHom S rfl hy (proj.map ψ) = S.comp u w → tot.Hom z (liftObj u y hy)
  lift_factor_proj : ∀ {I J : S.Obj} (u : S.Hom I J) (y : tot.Obj) (hy : proj.obj y = J)
      (z : tot.Obj) (w : S.Hom (proj.obj z) I) (ψ : tot.Hom z y)
      (hψ : castHom S rfl hy (proj.map ψ) = S.comp u w),
    castHom S rfl (liftObj_proj u y hy) (proj.map (lift_factor u y hy z w ψ hψ)) = w
  lift_factor_comm : ∀ {I J : S.Obj} (u : S.Hom I J) (y : tot.Obj) (hy : proj.obj y = J)
      (z : tot.Obj) (w : S.Hom (proj.obj z) I) (ψ : tot.Hom z y)
      (hψ : castHom S rfl hy (proj.map ψ) = S.comp u w),
    tot.comp (liftHom u y hy) (lift_factor u y hy z w ψ hψ) = ψ
  lift_factor_uniq : ∀ {I J : S.Obj} (u : S.Hom I J) (y : tot.Obj) (hy : proj.obj y = J)
      (z : tot.Obj) (w : S.Hom (proj.obj z) I) (h₁ h₂ : tot.Hom z (liftObj u y hy)),
    castHom S rfl (liftObj_proj u y hy) (proj.map h₁) = w →
    castHom S rfl (liftObj_proj u y hy) (proj.map h₂) = w →
    tot.comp (liftHom u y hy) h₁ = tot.comp (liftHom u y hy) h₂ →
    h₁ = h₂

/-- The total category of the Grothendieck construction `∫_S F`. -/
def grothendieckTot (S : Cat) (F : IndexedCat S) : Cat where
  Obj := Σ I : S.Obj, (F.fiber I).Obj
  Hom A B := Σ u : S.Hom A.1 B.1, (F.fiber A.1).Hom A.2 ((F.reindex u).obj B.2)
  id A := ⟨S.id A.1, (F.idIso A.1).inv A.2⟩
  comp g f :=
    ⟨S.comp g.1 f.1,
      (F.fiber _).comp ((F.compIso g.1 f.1).inv _)
        ((F.fiber _).comp ((F.reindex f.1).map g.2) f.2)⟩
  id_comp {X Y} f := by
    dsimp only
    have hmk : ∀ {u₁ u₂ : S.Hom X.1 Y.1}
        {m₁ : (F.fiber X.1).Hom X.2 ((F.reindex u₁).obj Y.2)}
        {m₂ : (F.fiber X.1).Hom X.2 ((F.reindex u₂).obj Y.2)} (hu : u₁ = u₂),
        Eq.ndrec (motive := fun u' => (F.fiber X.1).Hom X.2 ((F.reindex u').obj Y.2)) m₁ hu = m₂ →
        (⟨u₁, m₁⟩ : Σ u : S.Hom X.1 Y.1, (F.fiber X.1).Hom X.2 ((F.reindex u).obj Y.2)) =
        ⟨u₂, m₂⟩ := by
      intro u₁ u₂ m₁ m₂ hu hm; cases hu; cases hm; rfl
    refine hmk (S.id_comp f.1) ?_
    have hcomp : ∀ {u₁ u₂ : S.Hom X.1 Y.1} (hu : u₁ = u₂)
        (c : (F.fiber X.1).Hom ((F.reindex f.1).obj Y.2) ((F.reindex u₁).obj Y.2)),
        Eq.ndrec (motive := fun u' => (F.fiber X.1).Hom X.2 ((F.reindex u').obj Y.2))
          ((F.fiber X.1).comp c f.2) hu =
        (F.fiber X.1).comp
          (Eq.ndrec (motive := fun u' =>
            (F.fiber X.1).Hom ((F.reindex f.1).obj Y.2) ((F.reindex u').obj Y.2)) c hu) f.2 := by
      intro u₁ u₂ hu c; cases hu; rfl
    rw [(F.fiber X.1).assoc, hcomp (S.id_comp f.1), F.left_unit, (F.fiber X.1).id_comp]
  comp_id {X Y} f := by
    dsimp only
    have hmk : ∀ {u₁ u₂ : S.Hom X.1 Y.1}
        {m₁ : (F.fiber X.1).Hom X.2 ((F.reindex u₁).obj Y.2)}
        {m₂ : (F.fiber X.1).Hom X.2 ((F.reindex u₂).obj Y.2)} (hu : u₁ = u₂),
        Eq.ndrec (motive := fun u' => (F.fiber X.1).Hom X.2 ((F.reindex u').obj Y.2)) m₁ hu = m₂ →
        (⟨u₁, m₁⟩ : Σ u : S.Hom X.1 Y.1, (F.fiber X.1).Hom X.2 ((F.reindex u).obj Y.2)) =
        ⟨u₂, m₂⟩ := by
      intro u₁ u₂ m₁ m₂ hu hm; cases hu; cases hm; rfl
    refine hmk (S.comp_id f.1) ?_
    have hnat : (F.fiber X.1).comp ((F.idIso X.1).inv ((F.reindex f.1).obj Y.2)) f.2 =
        (F.fiber X.1).comp ((F.reindex (S.id X.1)).map f.2) ((F.idIso X.1).inv X.2) := by
      have h1 := congrArg
        (fun t => (F.fiber X.1).comp ((F.idIso X.1).inv _)
          ((F.fiber X.1).comp t ((F.idIso X.1).inv X.2)))
        ((F.idIso X.1).naturality f.2)
      rw [(F.fiber X.1).assoc,
          (F.fiber X.1).assoc ((F.idIso X.1).inv _) ((F.idIso X.1).hom _),
          (F.idIso X.1).inv_hom, (F.fiber X.1).id_comp] at h1
      rw [← (F.fiber X.1).assoc f.2, (F.idIso X.1).hom_inv, (F.fiber X.1).comp_id] at h1
      exact h1.symm
    have hcomp : ∀ {u₁ u₂ : S.Hom X.1 Y.1} (hu : u₁ = u₂)
        (c : (F.fiber X.1).Hom ((F.reindex f.1).obj Y.2) ((F.reindex u₁).obj Y.2)),
        Eq.ndrec (motive := fun u' => (F.fiber X.1).Hom X.2 ((F.reindex u').obj Y.2))
          ((F.fiber X.1).comp c f.2) hu =
        (F.fiber X.1).comp
          (Eq.ndrec (motive := fun u' =>
            (F.fiber X.1).Hom ((F.reindex f.1).obj Y.2) ((F.reindex u').obj Y.2)) c hu) f.2 := by
      intro u₁ u₂ hu c; cases hu; rfl
    rw [← hnat, (F.fiber X.1).assoc, hcomp (S.comp_id f.1), F.right_unit, (F.fiber X.1).id_comp]
  assoc {W X Y Z} h g f := by
    dsimp only
    have hmk : ∀ {u₁ u₂ : S.Hom W.1 Z.1}
        {m₁ : (F.fiber W.1).Hom W.2 ((F.reindex u₁).obj Z.2)}
        {m₂ : (F.fiber W.1).Hom W.2 ((F.reindex u₂).obj Z.2)} (hu : u₁ = u₂),
        Eq.ndrec (motive := fun u' => (F.fiber W.1).Hom W.2 ((F.reindex u').obj Z.2)) m₁ hu = m₂ →
        (⟨u₁, m₁⟩ : Σ u : S.Hom W.1 Z.1, (F.fiber W.1).Hom W.2 ((F.reindex u).obj Z.2)) =
        ⟨u₂, m₂⟩ := by
      intro u₁ u₂ m₁ m₂ hu hm; cases hu; cases hm; rfl
    refine hmk (S.assoc h.1 g.1 f.1) ?_
    have hnat : (F.fiber W.1).comp ((F.compIso g.1 f.1).inv ((F.reindex h.1).obj Z.2))
        ((F.reindex f.1).map ((F.reindex g.1).map h.2)) =
        (F.fiber W.1).comp ((F.reindex (S.comp g.1 f.1)).map h.2)
          ((F.compIso g.1 f.1).inv Y.2) := by
      have h1 := congrArg
        (fun t => (F.fiber W.1).comp ((F.compIso g.1 f.1).inv _)
          ((F.fiber W.1).comp t ((F.compIso g.1 f.1).inv Y.2)))
        ((F.compIso g.1 f.1).naturality h.2)
      rw [(F.fiber W.1).assoc,
          (F.fiber W.1).assoc ((F.compIso g.1 f.1).inv _) ((F.compIso g.1 f.1).hom _),
          (F.compIso g.1 f.1).inv_hom, (F.fiber W.1).id_comp] at h1
      rw [← (F.fiber W.1).assoc ((F.reindex f.1).map ((F.reindex g.1).map h.2)),
          (F.compIso g.1 f.1).hom_inv, (F.fiber W.1).comp_id] at h1
      exact h1.symm
    have hcomp : ∀ {u₁ u₂ : S.Hom W.1 Z.1} (hu : u₁ = u₂)
        {x y : (F.fiber W.1).Obj} (c : (F.fiber W.1).Hom y ((F.reindex u₁).obj Z.2))
        (m : (F.fiber W.1).Hom x y),
        Eq.ndrec (motive := fun u' => (F.fiber W.1).Hom x ((F.reindex u').obj Z.2))
          ((F.fiber W.1).comp c m) hu =
        (F.fiber W.1).comp
          (Eq.ndrec (motive := fun u' => (F.fiber W.1).Hom y ((F.reindex u').obj Z.2)) c hu) m := by
      intro u₁ u₂ hu x y c m; cases hu; rfl
    rw [(F.fiber W.1).assoc ((F.reindex (S.comp g.1 f.1)).map h.2), ← hnat]
    rw [← (F.fiber W.1).assoc ((F.compIso g.1 f.1).inv ((F.reindex h.1).obj Z.2)),
        (F.fiber W.1).assoc ((F.compIso h.1 (S.comp g.1 f.1)).inv Z.2),
        hcomp (S.assoc h.1 g.1 f.1), F.assoc_coh]
    rw [(F.reindex f.1).map_comp, (F.reindex f.1).map_comp]
    rw [(F.fiber W.1).assoc, (F.fiber W.1).assoc, (F.fiber W.1).assoc, (F.fiber W.1).assoc,
        (F.fiber W.1).assoc]

/-- The standard Grothendieck construction `IndexedCat S -> ClovenFib S`. -/
def grothendieck (S : Cat) (F : IndexedCat S) : ClovenFib S where
  tot := grothendieckTot S F
  proj := {
    obj := fun A => A.1
    map := fun f => f.1
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  liftObj u y hy := ⟨_, (F.reindex (castHom S rfl hy.symm u)).obj y.2⟩
  liftObj_proj _ _ _ := rfl
  liftHom u y hy := ⟨castHom S rfl hy.symm u, (F.fiber _).id _⟩
  liftHom_proj u y hy := by
    cases hy
    rfl
  lift_factor u y hy z w ψ hψ := by
    cases hy
    have hψ' : ψ.1 = S.comp u w := hψ
    refine ⟨w, ?_⟩
    exact (F.fiber z.1).comp ((F.compIso u w).hom y.2)
      (Eq.ndrec (motive := fun t => (F.fiber z.1).Hom z.2 ((F.reindex t).obj y.2)) ψ.2 hψ')
  lift_factor_proj u y hy z w ψ hψ := by
    cases hy
    rfl
  lift_factor_comm u y hy z w ψ hψ := by
    cases hy
    have hψ' : ψ.1 = S.comp u w := hψ
    have hmk : ∀ {u₁ u₂ : S.Hom z.1 y.1}
        {m₁ : (F.fiber z.1).Hom z.2 ((F.reindex u₁).obj y.2)}
        {m₂ : (F.fiber z.1).Hom z.2 ((F.reindex u₂).obj y.2)} (hu : u₁ = u₂),
        Eq.ndrec (motive := fun u' => (F.fiber z.1).Hom z.2 ((F.reindex u').obj y.2)) m₁ hu = m₂ →
        (⟨u₁, m₁⟩ : Σ u : S.Hom z.1 y.1, (F.fiber z.1).Hom z.2 ((F.reindex u).obj y.2)) =
        ⟨u₂, m₂⟩ := by
      intro u₁ u₂ m₁ m₂ hu hm; cases hu; cases hm; rfl
    refine hmk hψ'.symm ?_
    dsimp only [grothendieckTot]
    rw [(F.reindex w).map_id, (F.fiber z.1).id_comp, (F.fiber z.1).assoc,
        (F.compIso u w).inv_hom, (F.fiber z.1).id_comp]
    have htr : ∀ {u₁ u₂ : S.Hom z.1 y.1} (hu : u₁ = u₂)
        (m : (F.fiber z.1).Hom z.2 ((F.reindex u₁).obj y.2)),
        Eq.ndrec (motive := fun u' => (F.fiber z.1).Hom z.2 ((F.reindex u').obj y.2))
          (Eq.ndrec (motive := fun t => (F.fiber z.1).Hom z.2 ((F.reindex t).obj y.2)) m hu)
          hu.symm = m := by
      intro _ _ hu _; cases hu; rfl
    exact htr hψ' ψ.2
  lift_factor_uniq u y hy z w h₁ h₂ hh₁ hh₂ hcomm := by
    cases hy
    have h1 : h₁.1 = w := hh₁
    have h2 : h₂.1 = w := hh₂
    cases h₁ with | mk u₁ f₁ =>
    cases h₂ with | mk u₂ f₂ =>
    dsimp only at h1 h2
    subst u₁
    subst u₂
    have h2nd : (F.fiber z.1).comp ((F.compIso u w).inv y.2) f₁ =
        (F.fiber z.1).comp ((F.compIso u w).inv y.2) f₂ := by
      dsimp only [grothendieckTot] at hcomm
      injection hcomm with _ hc
      rw [(F.reindex w).map_id, (F.fiber z.1).id_comp, (F.fiber z.1).id_comp] at hc
      exact hc
    have h3 := congrArg (fun t => (F.fiber z.1).comp ((F.compIso u w).hom y.2) t) h2nd
    rw [(F.fiber z.1).assoc, (F.fiber z.1).assoc, (F.compIso u w).hom_inv,
        (F.fiber z.1).id_comp, (F.fiber z.1).id_comp] at h3
    rw [h3]

/-- An equivalence of fibered categories over `S` with vertical unit and counit. -/
structure FibEquiv (S : Cat) (E₁ E₂ : ClovenFib S) where
  toFun : Func E₁.tot E₂.tot
  invFun : Func E₂.tot E₁.tot
  toFun_proj_obj : ∀ x : E₁.tot.Obj, E₂.proj.obj (toFun.obj x) = E₁.proj.obj x
  toFun_proj_map : ∀ {x y : E₁.tot.Obj} (f : E₁.tot.Hom x y),
    castHom S (toFun_proj_obj x) (toFun_proj_obj y) (E₂.proj.map (toFun.map f)) = E₁.proj.map f
  invFun_proj_obj : ∀ y : E₂.tot.Obj, E₁.proj.obj (invFun.obj y) = E₂.proj.obj y
  invFun_proj_map : ∀ {x y : E₂.tot.Obj} (g : E₂.tot.Hom x y),
    castHom S (invFun_proj_obj x) (invFun_proj_obj y) (E₁.proj.map (invFun.map g)) = E₂.proj.map g
  unit : NatIso (idFunc E₁.tot) (compFunc invFun toFun)
  counit : NatIso (compFunc toFun invFun) (idFunc E₂.tot)
  unit_vertical : ∀ x : E₁.tot.Obj,
    castHom S rfl ((invFun_proj_obj (toFun.obj x)).trans (toFun_proj_obj x))
      (E₁.proj.map (unit.hom x)) = S.id (E₁.proj.obj x)
  counit_vertical : ∀ y : E₂.tot.Obj,
    castHom S ((toFun_proj_obj (invFun.obj y)).trans (invFun_proj_obj y)) rfl
      (E₂.proj.map (counit.hom y)) = S.id (E₂.proj.obj y)

theorem main :
    (∀ (S : Cat) (E : ClovenFib S),
      ∃ F : IndexedCat S, Nonempty (FibEquiv S (grothendieck S F) E)) ∧
    (∃ (S : Cat) (E : ClovenFib S) (I J : S.Obj),
      I ≠ J ∧ Nonempty (S.Hom I J) ∧
      (∃ x₁ x₂ : E.tot.Obj, E.proj.obj x₁ = I ∧ E.proj.obj x₂ = I ∧ x₁ ≠ x₂) ∧
      (∃ y : E.tot.Obj, E.proj.obj y = J ∧ ∀ y' : E.tot.Obj, E.proj.obj y' = J → y' = y)) := by
  sorry

end OMA.S_mo_346833
